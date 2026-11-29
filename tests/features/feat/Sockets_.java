package feat;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.PrintWriter;
import java.io.UncheckedIOException;
import java.net.BindException;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.SocketException;

/** Stream sockets on the loopback address: connections between sockets of the program itself. */
public class Sockets_ {
    /** One thread: the connection waits in the listener's queue until it is accepted. */
    public static String oneThread(int a) throws Exception {
        try (ServerSocket server = new ServerSocket(0, 5, InetAddress.getLoopbackAddress())) {
            int port = server.getLocalPort();
            try (Socket client = new Socket(InetAddress.getLoopbackAddress(), port); Socket peer = server.accept()) {
                client.getOutputStream().write(("hello " + a).getBytes());
                client.shutdownOutput();
                String got = new String(peer.getInputStream().readAllBytes());
                peer.getOutputStream().write(got.toUpperCase().getBytes());
                peer.close();
                String back = new String(client.getInputStream().readAllBytes());
                return (port > 0) + " " + got + " " + back + " " + (client.getPort() == port) + (peer.getLocalPort() == port)
                    + (peer.getPort() == client.getLocalPort()) + " " + peer.getInetAddress() + " " + client.getInetAddress() + " "
                    + client.getLocalAddress() + " " + client.isConnected() + client.isOutputShutdown() + peer.isClosed();
            }
        }
    }

    /** A server thread that answers line by line. */
    public static String echo(int a) throws Exception {
        try (ServerSocket server = new ServerSocket(0, 50, InetAddress.getLoopbackAddress())) {
            Thread t = new Thread(() -> {
                try (Socket s = server.accept()) {
                    BufferedReader in = new BufferedReader(new InputStreamReader(s.getInputStream()));
                    PrintWriter out = new PrintWriter(s.getOutputStream(), true);
                    String line;
                    while ((line = in.readLine()) != null) out.println("echo:" + line);
                } catch (IOException e) {
                    throw new UncheckedIOException(e);
                }
            });
            t.start();
            try (Socket c = new Socket("127.0.0.1", server.getLocalPort())) {
                PrintWriter out = new PrintWriter(c.getOutputStream(), true);
                BufferedReader in = new BufferedReader(new InputStreamReader(c.getInputStream()));
                StringBuilder sb = new StringBuilder();
                for (int i = 0; i < 3; i++) {
                    out.println("m" + (a + i));
                    sb.append(in.readLine()).append(';');
                }
                c.shutdownOutput();
                sb.append(in.readLine());
                t.join();
                return sb.toString();
            }
        }
    }

    public static String conflict(int a) throws Exception {
        try (ServerSocket first = new ServerSocket(0, 5, InetAddress.getLoopbackAddress())) {
            try (ServerSocket second = new ServerSocket()) {
                second.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), first.getLocalPort()));
                return "bound twice";
            } catch (BindException e) {
                return e.getMessage() + " " + first.isBound() + first.isClosed() + " " + first.getInetAddress() + " " + a;
            }
        }
    }

    public static String options(int a) throws Exception {
        try (ServerSocket server = new ServerSocket(0, 5, InetAddress.getLoopbackAddress());
             Socket c = new Socket(InetAddress.getLoopbackAddress(), server.getLocalPort())) {
            c.setTcpNoDelay(a % 2 == 0);
            c.setKeepAlive(a % 3 == 0);
            c.setSoTimeout(1000 + a);
            c.setSoLinger(a % 2 == 1, 7);
            server.setReuseAddress(true);
            String r = c.getTcpNoDelay() + " " + c.getKeepAlive() + " " + c.getSoTimeout() + " " + c.getSoLinger() + " " + server.getReuseAddress()
                + " " + c.isBound() + " " + (c.getRemoteSocketAddress() instanceof InetSocketAddress);
            c.close();
            try {
                c.getOutputStream();
                return r + " open";
            } catch (SocketException e) {
                return r + " " + e.getMessage() + " " + c.isClosed();
            }
        }
    }

    /** Two clients, served one after the other by one thread. */
    public static String twoClients(int a) throws Exception {
        try (ServerSocket server = new ServerSocket(0, 50, InetAddress.getLoopbackAddress())) {
            int port = server.getLocalPort();
            int[] sum = new int[1];
            Thread t = new Thread(() -> {
                for (int k = 0; k < 2; k++) {
                    try (Socket s = server.accept()) {
                        int b;
                        while ((b = s.getInputStream().read()) >= 0) sum[0] += b;
                        s.getOutputStream().write(sum[0] & 0x7f);
                    } catch (IOException e) {
                        throw new UncheckedIOException(e);
                    }
                }
            });
            t.start();
            int r = 0;
            for (int k = 0; k < 2; k++) {
                try (Socket c = new Socket(InetAddress.getLoopbackAddress(), port)) {
                    c.getOutputStream().write(new byte[] {(byte) (a + k), 2, 3});
                    c.shutdownOutput();
                    r = r * 1000 + c.getInputStream().read();
                }
            }
            t.join();
            return r + " " + sum[0];
        }
    }

    /** A read with a time-out on a connection on which nothing comes. */
    public static String timeout(int a) throws Exception {
        try (ServerSocket server = new ServerSocket(0, 5, InetAddress.getLoopbackAddress());
             Socket c = new Socket(InetAddress.getLoopbackAddress(), server.getLocalPort()); Socket p = server.accept()) {
            p.setSoTimeout(1);
            try {
                return "read " + p.getInputStream().read();
            } catch (java.net.SocketTimeoutException e) {
                return e.getMessage() + " " + a + " " + p.isClosed() + c.isConnected();
            }
        }
    }

    /** The JDK's HTTP client for URLs, against a server thread of the program. */
    public static String http(int a) throws Exception {
        try (ServerSocket server = new ServerSocket(0, 5, InetAddress.getLoopbackAddress())) {
            Thread t = new Thread(() -> {
                try (Socket s = server.accept()) {
                    java.io.InputStream in = s.getInputStream();
                    StringBuilder request = new StringBuilder();
                    // (to the end of the headers, byte by byte: nothing is left unread)
                    while (!request.toString().endsWith("\r\n\r\n")) request.append((char) in.read());
                    byte[] body = ("you asked " + request.substring(0, request.indexOf("\r"))).getBytes();
                    java.io.OutputStream out = s.getOutputStream();
                    out.write(("HTTP/1.1 200 OK\r\nContent-Type: text/plain\r\nContent-Length: " + body.length + "\r\nConnection: close\r\n\r\n").getBytes());
                    out.write(body);
                    out.flush();
                } catch (IOException e) {
                    throw new UncheckedIOException(e);
                }
            });
            t.start();
            java.net.HttpURLConnection c = (java.net.HttpURLConnection)
                new java.net.URI("http://127.0.0.1:" + server.getLocalPort() + "/p" + a + "?q=1").toURL().openConnection();
            int code = c.getResponseCode();
            String body = new String(c.getInputStream().readAllBytes());
            t.join();
            return code + " " + c.getContentType() + " " + c.getContentLength() + " " + body;
        }
    }

    /** A server on a selector (channels that do not block), a client thread on a channel that does. */
    public static String selector(int a) throws Exception {
        try (java.nio.channels.ServerSocketChannel server = java.nio.channels.ServerSocketChannel.open(); java.nio.channels.Selector sel = java.nio.channels.Selector.open()) {
            server.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
            server.configureBlocking(false);
            server.register(sel, java.nio.channels.SelectionKey.OP_ACCEPT);
            int port = ((InetSocketAddress) server.getLocalAddress()).getPort();
            StringBuilder log = new StringBuilder();
            Thread client = new Thread(() -> {
                try (java.nio.channels.SocketChannel c = java.nio.channels.SocketChannel.open(new InetSocketAddress(InetAddress.getLoopbackAddress(), port))) {
                    c.write(java.nio.ByteBuffer.wrap(("ping" + a).getBytes()));
                    c.shutdownOutput();
                    java.nio.ByteBuffer back = java.nio.ByteBuffer.allocate(64);
                    while (c.read(back) >= 0) { }
                    synchronized (log) { log.append("client got ").append(new String(back.array(), 0, back.position())); }
                } catch (java.io.IOException e) { throw new java.io.UncheckedIOException(e); }
            });
            client.start();
            boolean done = false;
            StringBuilder got = new StringBuilder();
            while (!done) {
                sel.select();
                for (java.nio.channels.SelectionKey k : sel.selectedKeys()) {
                    if (k.isAcceptable()) {
                        java.nio.channels.SocketChannel ch = server.accept();
                        ch.configureBlocking(false);
                        ch.register(sel, java.nio.channels.SelectionKey.OP_READ);
                    } else if (k.isReadable()) {
                        java.nio.channels.SocketChannel ch = (java.nio.channels.SocketChannel) k.channel();
                        java.nio.ByteBuffer buf = java.nio.ByteBuffer.allocate(64);
                        int n = ch.read(buf);
                        if (n < 0) {
                            ch.write(java.nio.ByteBuffer.wrap(got.toString().toUpperCase().getBytes()));
                            ch.close();
                            done = true;
                        } else {
                            got.append(new String(buf.array(), 0, n));
                        }
                    }
                }
                sel.selectedKeys().clear();
            }
            client.join();
            return got + " / " + log + " " + sel.provider().getClass().getSimpleName();
        }
    }

    /** The JDK's HTTP server (selector and worker threads) and its HTTP client for URLs. */
    public static String httpServer(int a) throws Exception {
        com.sun.net.httpserver.HttpServer server = com.sun.net.httpserver.HttpServer.create(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0), 0);
        server.createContext("/hello", ex -> {
            byte[] body = ("hi " + ex.getRequestMethod() + " " + ex.getRequestURI()).getBytes();
            ex.sendResponseHeaders(200, body.length);
            try (var os = ex.getResponseBody()) { os.write(body); }
        });
        server.start();
        try {
            java.net.HttpURLConnection c = (java.net.HttpURLConnection)
                new java.net.URI("http://127.0.0.1:" + server.getAddress().getPort() + "/hello?x=" + a).toURL().openConnection();
            return c.getResponseCode() + " " + new String(c.getInputStream().readAllBytes());
        } finally {
            server.stop(0);
        }
    }

    /** Without blocking: what was sent is there when it has arrived, not before; so for a
     *  connection to accept, and for the end of the stream. */
    public static String nonBlocking(int a) throws Exception {
        try (java.nio.channels.ServerSocketChannel ss = java.nio.channels.ServerSocketChannel.open()) {
            ss.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
            ss.configureBlocking(false);
            java.nio.channels.SocketChannel none = ss.accept();
            try (java.nio.channels.SocketChannel c = java.nio.channels.SocketChannel.open(ss.getLocalAddress())) {
                java.nio.channels.SocketChannel accepted;
                long spins = 0;
                while ((accepted = ss.accept()) == null && ++spins < 100_000_000) Thread.onSpinWait();
                try (java.nio.channels.SocketChannel s = accepted) {
                    s.configureBlocking(false);
                    java.nio.ByteBuffer buf = java.nio.ByteBuffer.allocate(64);
                    int before = s.read(buf);
                    byte[] m = ("nb " + a).getBytes();
                    c.write(java.nio.ByteBuffer.wrap(m));
                    while (buf.position() < m.length && ++spins < 100_000_000) s.read(buf);
                    c.close();
                    int end;
                    while ((end = s.read(buf)) == 0 && ++spins < 100_000_000) Thread.onSpinWait();
                    buf.flip();
                    return (none == null) + " " + before + " " + new String(buf.array(), 0, buf.limit()) + " " + end;
                }
            }
        }
    }

    /** A connection made without blocking: the answer comes later, to finishConnect; so does
     *  a refusal. */
    public static String connectLater(int a) throws Exception {
        InetAddress loop = InetAddress.getLoopbackAddress();
        String made;
        try (java.nio.channels.ServerSocketChannel ss = java.nio.channels.ServerSocketChannel.open();
             java.nio.channels.SocketChannel c = java.nio.channels.SocketChannel.open()) {
            ss.bind(new InetSocketAddress(loop, 0));
            c.configureBlocking(false);
            boolean atOnce = c.connect(ss.getLocalAddress());
            boolean pending = c.isConnectionPending();
            long spins = 0;
            while (!c.finishConnect() && ++spins < 100_000_000) Thread.onSpinWait();
            try (java.nio.channels.SocketChannel s = ss.accept()) {
                c.configureBlocking(true);
                c.write(java.nio.ByteBuffer.wrap(("late " + a).getBytes()));
                c.shutdownOutput();
                java.nio.ByteBuffer buf = java.nio.ByteBuffer.allocate(32);
                while (s.read(buf) >= 0) { }
                made = atOnce + " " + pending + " " + c.isConnected() + " " + c.isConnectionPending() + " "
                    + new String(buf.array(), 0, buf.position());
            }
        }
        int dead;
        try (ServerSocket gone = new ServerSocket(0, 1, loop)) { dead = gone.getLocalPort(); }
        String refused = "connect:";
        try (java.nio.channels.SocketChannel r = java.nio.channels.SocketChannel.open()) {
            r.configureBlocking(false);
            try {
                refused += r.connect(new InetSocketAddress(loop, dead));
                refused += " finish:";
                long spins = 0;
                while (!r.finishConnect() && ++spins < 100_000_000) Thread.onSpinWait();
                refused += "connected";
            } catch (java.net.ConnectException e) {
                refused += e.getMessage();
            }
        }
        return made + " | " + refused;
    }

    /** A selector says when the connection is made. */
    public static String selectConnect(int a) throws Exception {
        try (java.nio.channels.ServerSocketChannel ss = java.nio.channels.ServerSocketChannel.open();
             java.nio.channels.Selector sel = java.nio.channels.Selector.open();
             java.nio.channels.SocketChannel c = java.nio.channels.SocketChannel.open()) {
            ss.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
            c.configureBlocking(false);
            boolean atOnce = c.connect(ss.getLocalAddress());
            java.nio.channels.SelectionKey key = c.register(sel, java.nio.channels.SelectionKey.OP_CONNECT);
            int n = sel.select();
            boolean connectable = key.isConnectable();
            boolean done = c.finishConnect();
            key.interestOps(java.nio.channels.SelectionKey.OP_WRITE);
            sel.selectedKeys().clear();
            int w = sel.select();
            return atOnce + " " + n + " " + connectable + " " + done + " " + c.isConnected() + " " + w + " " + key.isWritable() + " " + (a & 1);
        }
    }

    /** Several buffers in one write, and one read into several. */
    public static String gather(int a) throws Exception {
        try (java.nio.channels.ServerSocketChannel ss = java.nio.channels.ServerSocketChannel.open()) {
            ss.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
            try (java.nio.channels.SocketChannel c = java.nio.channels.SocketChannel.open(ss.getLocalAddress());
                 java.nio.channels.SocketChannel s = ss.accept()) {
                long w = c.write(new java.nio.ByteBuffer[] {java.nio.ByteBuffer.wrap("one,".getBytes()),
                    java.nio.ByteBuffer.wrap(("two" + a + ",").getBytes()), java.nio.ByteBuffer.wrap("three".getBytes())});
                c.shutdownOutput();
                java.nio.ByteBuffer x = java.nio.ByteBuffer.allocate(2), y = java.nio.ByteBuffer.allocate(5), z = java.nio.ByteBuffer.allocate(40);
                java.nio.ByteBuffer[] into = {x, y, z};
                long total = 0, r;
                while ((r = s.read(into)) >= 0) total += r;
                x.flip(); y.flip(); z.flip();
                return w + " " + total + " " + new String(x.array(), 0, x.limit()) + "|" + new String(y.array(), 0, y.limit()) + "|"
                    + new String(z.array(), 0, z.limit());
            }
        }
    }

    public static String names(int a) throws Exception {
        InetAddress lit = InetAddress.getByName("10.1.2." + (a & 255));
        InetAddress six = InetAddress.getByName("::1");
        InetAddress bytes = InetAddress.getByAddress("some.host", new byte[] {(byte) 192, (byte) 168, 0, (byte) a});
        return lit + " " + lit.isSiteLocalAddress() + " " + six + " " + six.isLoopbackAddress() + " " + bytes + " " + bytes.getHostName()
            + " " + InetAddress.getLoopbackAddress() + " " + new InetSocketAddress("127.0.0.1", 80 + a) + " "
            + InetSocketAddress.createUnresolved("example.org", 443).isUnresolved();
    }
}
