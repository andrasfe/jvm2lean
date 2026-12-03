package jvm2lean;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * Exchanges with other machines, recorded once and replayed (issue #12).
 *
 * <p>For a connection to another machine the model takes the bytes that come back from its
 * environment (the question {@code "peer bytes"}, asked when the connection is made, by address
 * and port), and a host's addresses too ({@code "host addresses"}). A recording holds, for the
 * hosts and endpoints a program talks to, the real answers: the addresses of each host and, for
 * each endpoint, the bytes the program sent and the bytes that came back. The model's test
 * environments then give those answers (settings lines {@code host} and {@code peer}); on
 * HotSpot the harness serves them from the loopback interface: the hosts of the recording are
 * resolved to the loopback address (ReplayResolverProvider, on the class path only for such a
 * run) and a server on each recorded port answers a connection with the recorded bytes, if the
 * program sent the recorded request, and with nothing otherwise.
 *
 * <p>The format, one entry a line: {@code host <name> <address>...} (dotted IPv4 addresses) and
 * {@code exchange <address> <port> <request, hex> <response, hex>}; {@code #} starts a comment.
 *
 * <p>Limits: one exchange per endpoint (every connection to it gets the same reply, as in the
 * model, where the reply is fixed when the connection is made and does not depend on what the
 * program sends); plain bytes — a TLS session cannot be replayed as it is.
 */
public final class Recording {
    final Map<String, List<byte[]>> hosts = new LinkedHashMap<>();
    final List<Exchange> exchanges = new ArrayList<>();
    final List<String> comments = new ArrayList<>();

    record Exchange(byte[] address, int port, byte[] request, byte[] response) { }

    /** The recording a run replays (or records into), if any. */
    static volatile Recording active;
    static volatile boolean recordingMode;
    /** The system's resolver, as the replay resolver found it (set by ReplayResolverProvider):
     *  the recorder asks it, not InetAddress, whose cache would then keep the real address. */
    static volatile java.util.function.Function<String, List<InetAddress>> systemResolver;

    static Recording read(Path p) throws IOException {
        Recording r = new Recording();
        for (String raw : Files.readAllLines(p, StandardCharsets.UTF_8)) {
            if (raw.startsWith("#")) {
                r.comments.add(raw);
                continue;
            }
            String[] w = raw.strip().split("\\s+");
            if (w.length == 0 || w[0].isEmpty()) continue;
            switch (w[0]) {
                case "host" -> {
                    List<byte[]> as = new ArrayList<>();
                    for (int i = 2; i < w.length; i++) as.add(InetAddress.getByName(w[i]).getAddress());
                    r.hosts.put(w[1], as);
                }
                case "exchange" -> r.exchanges.add(new Exchange(InetAddress.getByName(w[1]).getAddress(),
                    Integer.parseInt(w[2]), unhex(w[3]), unhex(w[4])));
                default -> throw new IOException("bad line in " + p + ": " + raw);
            }
        }
        return r;
    }

    void write(Path p) throws IOException {
        StringBuilder sb = new StringBuilder();
        for (String c : comments) sb.append(c).append('\n');
        for (var e : hosts.entrySet()) {
            sb.append("host ").append(e.getKey());
            for (byte[] a : e.getValue()) sb.append(' ').append(InetAddress.getByAddress(a).getHostAddress());
            sb.append('\n');
        }
        for (Exchange x : exchanges) {
            sb.append("exchange ").append(InetAddress.getByAddress(x.address()).getHostAddress()).append(' ').append(x.port())
              .append(' ').append(hex(x.request())).append(' ').append(hex(x.response())).append('\n');
        }
        Files.writeString(p, sb.toString(), StandardCharsets.UTF_8);
    }

    /** The settings lines that give the model's test environments the recorded answers. */
    String settings() {
        StringBuilder sb = new StringBuilder();
        for (var e : hosts.entrySet()) {
            // the answer to "host addresses": the length of each address, then its bytes
            List<Integer> bs = new ArrayList<>();
            for (byte[] a : e.getValue()) {
                bs.add(a.length);
                for (byte b : a) bs.add(b & 255);
            }
            sb.append("host ").append(Ir.hex(e.getKey())).append(' ').append(hexInts(bs)).append('\n');
        }
        for (Exchange x : exchanges) {
            List<Integer> key = new ArrayList<>();
            for (byte b : x.address()) key.add(b & 255);
            key.add(x.port());
            sb.append("peer ").append(String.join(",", key.stream().map(String::valueOf).toList())).append(' ')
              .append(x.response().length == 0 ? "-" : hex(x.response())).append('\n');
        }
        return sb.toString();
    }

    // ---- HotSpot's side --------------------------------------------------------------

    private final List<ServerSocket> servers = new ArrayList<>();

    /** Serve the recorded replies: a server on each recorded port (on the wildcard address, so
     *  that a port below 1024 can be bound; connections from elsewhere than this machine are
     *  closed at once). */
    void serve() throws IOException {
        Map<Integer, Exchange> byPort = new LinkedHashMap<>();
        for (Exchange x : exchanges) byPort.putIfAbsent(x.port(), x);
        for (Exchange x : byPort.values()) {
            ServerSocket ss = new ServerSocket();
            ss.setReuseAddress(true);
            ss.bind(new InetSocketAddress(x.port()));
            servers.add(ss);
            Thread t = new Thread(() -> {
                while (!ss.isClosed()) {
                    try (Socket s = ss.accept()) {
                        if (!s.getInetAddress().isLoopbackAddress()) continue;
                        s.setSoTimeout(10000);
                        // the request: as many bytes as were recorded, and the reply only if they are those
                        byte[] got = s.getInputStream().readNBytes(x.request().length);
                        if (java.util.Arrays.equals(got, x.request())) s.getOutputStream().write(x.response());
                        s.shutdownOutput();
                    } catch (IOException e) {
                        // (a client that went away, or the server closed: the next connection, or the end)
                    }
                }
            }, "replay " + x.port());
            t.setDaemon(true);
            t.start();
        }
    }

    // ---- recording -------------------------------------------------------------------

    /**
     * Record what the program says to {@code host:port} and what comes back: a proxy on the
     * port (wildcard address) forwards each connection to the host's real address; the
     * resolver gives the program the loopback address for the host.
     */
    void record(String host, int port) throws IOException {
        InetAddress.getByName("localhost");      // (the resolver is made at the first lookup)
        if (systemResolver == null) throw new IOException("the replay resolver is not on the class path (out/tools-replay)");
        List<byte[]> as = new ArrayList<>();
        for (InetAddress a : systemResolver.apply(host)) if (a.getAddress().length == 4) as.add(a.getAddress());
        if (as.isEmpty()) throw new IOException("no IPv4 address for " + host);
        hosts.put(host, as);
        byte[] target = as.get(0);
        ServerSocket ss = new ServerSocket();
        ss.setReuseAddress(true);
        ss.bind(new InetSocketAddress(port));
        servers.add(ss);
        Thread t = new Thread(() -> {
            try (Socket c = ss.accept(); Socket r = new Socket(InetAddress.getByAddress(target), port)) {
                java.io.ByteArrayOutputStream req = new java.io.ByteArrayOutputStream();
                java.io.ByteArrayOutputStream resp = new java.io.ByteArrayOutputStream();
                Thread up = pump(c.getInputStream(), r.getOutputStream(), req, r);
                pump(r.getInputStream(), c.getOutputStream(), resp, c).join();
                up.join(2000);
                synchronized (exchanges) {
                    exchanges.add(new Exchange(target, port, req.toByteArray(), resp.toByteArray()));
                }
            } catch (IOException | InterruptedException e) {
                // (recorded as far as it went)
            }
        }, "record " + host + ":" + port);
        t.setDaemon(true);
        t.start();
    }

    private static Thread pump(InputStream in, OutputStream out, java.io.ByteArrayOutputStream copy, Socket to) {
        Thread t = new Thread(() -> {
            byte[] buf = new byte[8192];
            try {
                for (int n; (n = in.read(buf)) > 0; ) {
                    copy.write(buf, 0, n);
                    out.write(buf, 0, n);
                }
                to.shutdownOutput();
            } catch (IOException e) {
                // the end of the connection
            }
        });
        t.setDaemon(true);
        t.start();
        return t;
    }

    void close() {
        for (ServerSocket s : servers) {
            try {
                s.close();
            } catch (IOException e) {
                // closed already
            }
        }
    }

    /**
     * {@code jvm2lean record <classes-dir> <out.rec> <class> <static method> <host:port>...}: run
     * the method once on HotSpot with its connections to the endpoints going through recording
     * proxies, and write what was exchanged.  The classpath must hold the resolver
     * (out/tools-replay).
     */
    static void main(Path classes, Path out, String cls, String method, List<String> endpoints) throws Exception {
        Recording r = new Recording();
        r.comments.add("# recorded by jvm2lean record: " + cls + "." + method + " " + String.join(" ", endpoints));
        for (String e : endpoints) {
            int colon = e.lastIndexOf(':');
            r.record(e.substring(0, colon), Integer.parseInt(e.substring(colon + 1)));
        }
        active = r;
        recordingMode = true;
        try (java.net.URLClassLoader l = new java.net.URLClassLoader(new java.net.URL[] {classes.toUri().toURL()})) {
            Object result = Class.forName(cls, true, l).getMethod(method).invoke(null);
            System.out.println("recorded run returned: " + result);
        }
        Thread.sleep(1000);
        r.close();
        synchronized (r.exchanges) {
            r.write(out);
        }
        System.out.println("recording: " + r.hosts.size() + " host(s), " + r.exchanges.size() + " exchange(s) in " + out);
    }

    static String hex(byte[] bs) {
        StringBuilder sb = new StringBuilder();
        for (byte b : bs) sb.append(String.format("%02x", b & 255));
        return sb.toString();
    }

    static String hexInts(List<Integer> bs) {
        StringBuilder sb = new StringBuilder();
        for (int b : bs) sb.append(String.format("%02x", b));
        return sb.isEmpty() ? "-" : sb.toString();
    }

    static byte[] unhex(String s) {
        if (s.equals("-")) return new byte[0];
        byte[] out = new byte[s.length() / 2];
        for (int i = 0; i < out.length; i++) out[i] = (byte) Integer.parseInt(s.substring(2 * i, 2 * i + 2), 16);
        return out;
    }
}
