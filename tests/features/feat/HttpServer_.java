package feat;

import com.sun.net.httpserver.BasicAuthenticator;
import com.sun.net.httpserver.Filter;
import com.sun.net.httpserver.Headers;
import com.sun.net.httpserver.HttpContext;
import com.sun.net.httpserver.HttpExchange;
import com.sun.net.httpserver.HttpServer;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.HttpURLConnection;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.Socket;
import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.util.Base64;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

/** The JDK's own HTTP server (com.sun.net.httpserver), over the loopback interface: contexts,
 *  handlers, headers, bodies of a known length and in chunks, filters, authentication. */
public class HttpServer_ {
    static final InetAddress LOOP = InetAddress.getLoopbackAddress();

    private static HttpServer server() throws IOException {
        HttpServer s = HttpServer.create(new InetSocketAddress(LOOP, 0), 0);
        s.createContext("/echo", x -> {
            byte[] in = x.getRequestBody().readAllBytes();
            byte[] out = (x.getRequestMethod() + " " + x.getRequestURI() + " [" + new String(in, StandardCharsets.UTF_8) + "] "
                + x.getRequestHeaders().getFirst("X-Test") + " " + x.getProtocol()).getBytes(StandardCharsets.UTF_8);
            x.getResponseHeaders().add("X-Reply", "yes");
            x.getResponseHeaders().add("Content-Type", "text/plain; charset=utf-8");
            x.sendResponseHeaders(200, out.length);
            try (OutputStream o = x.getResponseBody()) {
                o.write(out);
            }
        });
        s.createContext("/chunks", x -> {
            x.sendResponseHeaders(200, 0);
            try (OutputStream o = x.getResponseBody()) {
                for (int i = 0; i < 3; i++) {
                    o.write(("part" + i + ";").getBytes(StandardCharsets.UTF_8));
                    o.flush();
                }
            }
        });
        s.createContext("/none", x -> {
            x.sendResponseHeaders(204, -1);
            x.close();
        });
        return s;
    }

    /** One request written by hand on a socket, and all of the answer but its date. */
    private static String raw(int port, String request) throws IOException {
        try (Socket c = new Socket(LOOP, port)) {
            c.getOutputStream().write(request.getBytes(StandardCharsets.ISO_8859_1));
            c.getOutputStream().flush();
            ByteArrayOutputStream all = new ByteArrayOutputStream();
            InputStream in = c.getInputStream();
            byte[] buf = new byte[512];
            for (int n; (n = in.read(buf)) > 0; ) all.write(buf, 0, n);
            StringBuilder sb = new StringBuilder();
            for (String line : all.toString(StandardCharsets.ISO_8859_1).split("\r\n", -1)) {
                if (line.startsWith("Date: ")) continue;
                sb.append(line).append('~');
            }
            return sb.toString();
        }
    }

    public static String rawGet(int a) throws Exception {
        HttpServer s = server();
        s.start();
        try {
            int port = s.getAddress().getPort();
            return raw(port, "GET /echo?q=" + a + " HTTP/1.1\r\nHost: localhost\r\nX-Test: t" + a + "\r\nConnection: close\r\n\r\n");
        } finally {
            s.stop(0);
        }
    }

    public static String rawPost(int a) throws Exception {
        HttpServer s = server();
        s.start();
        try {
            String body = "body " + a;
            return raw(s.getAddress().getPort(), "POST /echo HTTP/1.1\r\nHost: localhost\r\nContent-Length: " + body.length() + "\r\nConnection: close\r\n\r\n" + body);
        } finally {
            s.stop(0);
        }
    }

    public static String chunked(int a) throws Exception {
        HttpServer s = server();
        s.start();
        try {
            int port = s.getAddress().getPort();
            return raw(port, "GET /chunks HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n") + " | "
                + raw(port, "GET /none HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n") + " | "
                + raw(port, "GET /nowhere" + a + " HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n") + " | "
                + raw(port, "GET /chunks HTTP/1.0\r\n\r\n");
        } finally {
            s.stop(0);
        }
    }

    /** The JDK's own client (HttpURLConnection) against the JDK's own server. */
    public static String urlConnection(int a) throws Exception {
        HttpServer s = server();
        s.start();
        try {
            HttpURLConnection c = (HttpURLConnection) URI.create("http://127.0.0.1:" + s.getAddress().getPort() + "/echo?n=" + a).toURL().openConnection();
            c.setRequestMethod("POST");
            c.setRequestProperty("X-Test", "url" + a);
            c.setDoOutput(true);
            c.getOutputStream().write(("sent " + a).getBytes(StandardCharsets.UTF_8));
            String body = new String(c.getInputStream().readAllBytes(), StandardCharsets.UTF_8);
            String r = c.getResponseCode() + " " + c.getResponseMessage() + " " + body + " " + c.getHeaderField("X-Reply") + " " + c.getContentType() + " " + c.getContentLength();
            c.disconnect();
            return r;
        } finally {
            s.stop(0);
        }
    }

    /** A filter before the handler, and a context that wants a name and a password. */
    public static String filtered(int a) throws Exception {
        HttpServer s = HttpServer.create(new InetSocketAddress(LOOP, 0), 0);
        StringBuilder seen = new StringBuilder();
        HttpContext ctx = s.createContext("/in", x -> {
            byte[] out = ("hello " + x.getPrincipal().getUsername() + "@" + x.getPrincipal().getRealm() + " " + x.getAttribute("mark")).getBytes(StandardCharsets.UTF_8);
            x.sendResponseHeaders(200, out.length);
            x.getResponseBody().write(out);
            x.close();
        });
        ctx.getFilters().add(new Filter() {
            @Override public void doFilter(HttpExchange x, Chain chain) throws IOException {
                seen.append(x.getRequestURI().getPath()).append(';');
                x.setAttribute("mark", "m" + a);
                chain.doFilter(x);
            }
            @Override public String description() { return "marks"; }
        });
        ctx.setAuthenticator(new BasicAuthenticator("realm" + (a & 3)) {
            @Override public boolean checkCredentials(String user, String password) {
                return user.equals("u") && password.equals("p" + a);
            }
        });
        ExecutorService pool = Executors.newFixedThreadPool(2);
        s.setExecutor(pool);
        s.start();
        try {
            int port = s.getAddress().getPort();
            String good = Base64.getEncoder().encodeToString(("u:p" + a).getBytes(StandardCharsets.UTF_8));
            String bad = Base64.getEncoder().encodeToString("u:wrong".getBytes(StandardCharsets.UTF_8));
            String r = raw(port, "GET /in HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n") + " | "
                + raw(port, "GET /in HTTP/1.1\r\nHost: localhost\r\nAuthorization: Basic " + bad + "\r\nConnection: close\r\n\r\n") + " | "
                + raw(port, "GET /in HTTP/1.1\r\nHost: localhost\r\nAuthorization: Basic " + good + "\r\nConnection: close\r\n\r\n");
            return r + " | " + seen + " " + ctx.getPath() + " " + (ctx.getServer() == s) + " " + ctx.getFilters().size();
        } finally {
            s.stop(0);
            pool.shutdown();
        }
    }

    /** Headers as the server keeps them: names in one form, several values. */
    public static String headers(int a) {
        Headers h = new Headers();
        h.add("content-type", "a/" + a);
        h.add("Content-Type", "b");
        h.set("x-ONE", "1");
        return h.getFirst("CONTENT-TYPE") + " " + h.get("Content-type") + " " + h.keySet() + " " + h.containsKey("X-One") + " " + h.size();
    }
}
