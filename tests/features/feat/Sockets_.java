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

    public static String names(int a) throws Exception {
        InetAddress lit = InetAddress.getByName("10.1.2." + (a & 255));
        InetAddress six = InetAddress.getByName("::1");
        InetAddress bytes = InetAddress.getByAddress("some.host", new byte[] {(byte) 192, (byte) 168, 0, (byte) a});
        return lit + " " + lit.isSiteLocalAddress() + " " + six + " " + six.isLoopbackAddress() + " " + bytes + " " + bytes.getHostName()
            + " " + InetAddress.getLoopbackAddress() + " " + new InetSocketAddress("127.0.0.1", 80 + a) + " "
            + InetSocketAddress.createUnresolved("example.org", 443).isUnresolved();
    }
}
