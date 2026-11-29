package feat;

import com.sun.net.httpserver.HttpServer;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.URI;
import java.net.http.HttpClient;
import java.net.http.HttpRequest;
import java.net.http.HttpResponse;

/** java.net.http.HttpClient against the JDK's HttpServer, on the loopback interface.  (The
 *  methods take no arguments, so each is run once: a client and a server are a long run in the
 *  model.) */
public class Http_ {
    static HttpServer server() throws Exception {
        HttpServer server = HttpServer.create(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0), 0);
        server.createContext("/hello", ex -> {
            byte[] body = ("hi " + ex.getRequestMethod() + " " + ex.getRequestURI()).getBytes();
            ex.getResponseHeaders().add("X-Kind", "greeting");
            ex.sendResponseHeaders(200, body.length);
            try (var os = ex.getResponseBody()) { os.write(body); }
        });
        server.createContext("/echo", ex -> {
            byte[] in = ex.getRequestBody().readAllBytes();
            byte[] body = (ex.getRequestHeaders().getFirst("Content-type") + ":" + new String(in).toUpperCase()).getBytes();
            ex.sendResponseHeaders(201, body.length);
            try (var os = ex.getResponseBody()) { os.write(body); }
        });
        server.start();
        return server;
    }

    static URI uri(HttpServer s, String path) throws Exception {
        return new URI("http://127.0.0.1:" + s.getAddress().getPort() + path);
    }

    /** A request and its response: status, body, version, headers. */
    public static String get() throws Exception {
        HttpServer server = server();
        try (HttpClient c = HttpClient.newBuilder().version(HttpClient.Version.HTTP_1_1).build()) {
            HttpRequest q = HttpRequest.newBuilder(uri(server, "/hello?x=1")).header("Accept", "text/plain").build();
            HttpResponse<String> r = c.send(q, HttpResponse.BodyHandlers.ofString());
            return r.statusCode() + " " + r.body() + " " + r.version() + " " + r.headers().firstValue("x-kind").orElse("-") + " "
                + r.headers().firstValue("content-length").orElse("-") + " " + r.request().method();
        } finally {
            server.stop(0);
        }
    }

    /** A request with a body. */
    public static String post() throws Exception {
        HttpServer server = server();
        try (HttpClient c = HttpClient.newBuilder().version(HttpClient.Version.HTTP_1_1).build()) {
            HttpRequest q = HttpRequest.newBuilder(uri(server, "/echo")).header("Content-Type", "text/x-test")
                .POST(HttpRequest.BodyPublishers.ofString("payload of the request")).build();
            HttpResponse<String> r = c.send(q, HttpResponse.BodyHandlers.ofString());
            return r.statusCode() + " " + r.body();
        } finally {
            server.stop(0);
        }
    }

    /** Two requests of one client, the second without waiting for it; and a page that is not there. */
    public static String asyncAndMissing() throws Exception {
        HttpServer server = server();
        try (HttpClient c = HttpClient.newBuilder().version(HttpClient.Version.HTTP_1_1).build()) {
            HttpResponse<String> first = c.send(HttpRequest.newBuilder(uri(server, "/hello?x=1")).build(), HttpResponse.BodyHandlers.ofString());
            String second = c.sendAsync(HttpRequest.newBuilder(uri(server, "/hello?x=2")).build(), HttpResponse.BodyHandlers.ofString())
                .thenApply(r -> r.statusCode() + "/" + r.body()).get();
            HttpResponse<String> missing = c.send(HttpRequest.newBuilder(uri(server, "/nothing")).build(), HttpResponse.BodyHandlers.ofString());
            return first.body() + " | " + second + " | " + missing.statusCode() + " " + missing.body();
        } finally {
            server.stop(0);
        }
    }

    /** A client that would speak HTTP/2 asks the server to change the protocol; this server does not. */
    public static String upgrade() throws Exception {
        HttpServer server = server();
        try (HttpClient c = HttpClient.newHttpClient()) {
            HttpResponse<String> r = c.send(HttpRequest.newBuilder(uri(server, "/hello")).build(), HttpResponse.BodyHandlers.ofString());
            return c.version() + " " + r.statusCode() + " " + r.body() + " " + r.version();
        } finally {
            server.stop(0);
        }
    }
}
