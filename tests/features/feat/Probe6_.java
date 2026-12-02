package feat;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.net.SocketAddress;
import java.net.SocketException;
import java.net.SocketTimeoutException;
import java.nio.ByteBuffer;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;

/**
 * Connections on the loopback interface, in the states a program seldom leaves them in:
 * closed twice, bound twice, used after they are closed, half closed, with urgent data,
 * waited for with a limit.
 */
public class Probe6_ {
    private static final InetAddress LOOP = InetAddress.getLoopbackAddress();

    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    /** What a socket says of itself before it is connected, while it is, and after it is closed. */
    public static String states(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (ServerSocket server = new ServerSocket(0, 5, LOOP)) {
            Socket s = new Socket();
            sb.append(s.isBound()).append(s.isConnected()).append(s.isClosed()).append(s.getLocalPort()).append(s.getPort())
              .append(s.getInetAddress() == null).append(s.getLocalAddress().isAnyLocalAddress()).append(s.getRemoteSocketAddress() == null);
            s.connect(server.getLocalSocketAddress());
            Socket peer = server.accept();
            sb.append(' ').append(s.isBound()).append(s.isConnected()).append(s.getPort() == server.getLocalPort())
              .append(peer.getPort() == s.getLocalPort()).append(peer.getLocalPort() == server.getLocalPort())
              .append(s.getInetAddress().isLoopbackAddress()).append(s.isInputShutdown()).append(s.isOutputShutdown());
            s.close();
            s.close();
            sb.append(' ').append(s.isBound()).append(s.isConnected()).append(s.isClosed()).append(s.getLocalPort()).append(s.getPort() == server.getLocalPort())
              .append(s.getLocalAddress().isAnyLocalAddress()).append(s.getRemoteSocketAddress() != null).append(s.getLocalSocketAddress() == null);
            String[] after = new String[6];
            try { s.getInputStream(); after[0] = "in"; } catch (IOException e) { after[0] = of(e); }
            try { s.getOutputStream(); after[1] = "out"; } catch (IOException e) { after[1] = of(e); }
            try { s.setSoTimeout(5); after[2] = "timeout"; } catch (IOException e) { after[2] = of(e); }
            try { s.connect(server.getLocalSocketAddress()); after[3] = "connect"; } catch (IOException e) { after[3] = of(e); }
            try { s.shutdownOutput(); after[4] = "shut"; } catch (IOException e) { after[4] = of(e); }
            try { s.bind(null); after[5] = "bind"; } catch (IOException e) { after[5] = of(e); }
            sb.append(' ').append(String.join(",", after));
            sb.append(' ').append(peer.getInputStream().read());
            peer.close();
        }
        return sb.toString();
    }

    /** A socket bound twice, connected twice, connected to nothing; a server bound twice. */
    public static String twice(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (ServerSocket server = new ServerSocket(0, 5, LOOP); Socket s = new Socket()) {
            s.bind(new InetSocketAddress(LOOP, 0));
            try { s.bind(new InetSocketAddress(LOOP, 0)); sb.append("bound twice"); } catch (IOException e) { sb.append(of(e)); }
            s.connect(server.getLocalSocketAddress(), 1000);
            try { s.connect(server.getLocalSocketAddress()); sb.append(" connected twice"); } catch (IOException e) { sb.append(' ').append(of(e)); }
            try { server.bind(new InetSocketAddress(LOOP, 0)); sb.append(" server bound twice"); } catch (IOException e) { sb.append(' ').append(of(e)); }
            try (Socket t = new Socket()) {
                t.connect(null);
                sb.append(" connected to null");
            } catch (IllegalArgumentException | IOException e) {
                sb.append(' ').append(of(e));
            }
            try (Socket t = new Socket()) {
                t.connect(InetSocketAddress.createUnresolved("nowhere.invalid", 80));
                sb.append(" connected to a name");
            } catch (IOException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            try (Socket t = new Socket()) {
                t.connect(new InetSocketAddress(LOOP, 0));
                sb.append(" connected to port 0");
            } catch (IOException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            try (ServerSocket unbound = new ServerSocket()) {
                sb.append(' ').append(unbound.isBound()).append(unbound.getLocalPort()).append(unbound.getLocalSocketAddress() == null);
                unbound.accept();
            } catch (IOException e) {
                sb.append(' ').append(of(e));
            }
            server.accept().close();
        }
        return sb.toString();
    }

    /** One direction of a connection closed: the other still carries bytes; what was sent
     *  before is read to its end. */
    public static String halves(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (ServerSocket server = new ServerSocket(0, 5, LOOP); Socket s = new Socket(LOOP, server.getLocalPort()); Socket peer = server.accept()) {
            OutputStream out = s.getOutputStream();
            out.write(("hello" + (a & 7)).getBytes());
            s.shutdownOutput();
            InputStream in = peer.getInputStream();
            sb.append(new String(in.readAllBytes())).append(in.read()).append(in.available());
            peer.getOutputStream().write("back".getBytes());
            peer.shutdownOutput();
            sb.append(' ').append(new String(s.getInputStream().readAllBytes()));
            try { out.write(1); sb.append(" wrote"); } catch (IOException e) { sb.append(' ').append(of(e)); }
            try { s.shutdownOutput(); sb.append(" shut twice"); } catch (IOException e) { sb.append(' ').append(of(e)); }
            s.shutdownInput();
            sb.append(' ').append(s.getInputStream().read()).append(s.isInputShutdown()).append(s.isOutputShutdown()).append(s.isClosed())
              .append(peer.isInputShutdown());
        }
        return sb.toString();
    }

    /** Waiting with a limit: for a connection nobody makes, for bytes nobody sends. */
    public static String limits(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (ServerSocket server = new ServerSocket(0, 5, LOOP)) {
            server.setSoTimeout(20 + (a & 15));
            try {
                server.accept();
                sb.append("accepted");
            } catch (SocketTimeoutException e) {
                sb.append(e.getMessage()).append(e.bytesTransferred);
            }
            try (Socket s = new Socket(LOOP, server.getLocalPort()); Socket peer = server.accept()) {
                peer.setSoTimeout(15);
                try {
                    peer.getInputStream().read();
                    sb.append(" read");
                } catch (SocketTimeoutException e) {
                    sb.append(' ').append(e.getMessage());
                }
                s.getOutputStream().write(7);
                sb.append(' ').append(peer.getInputStream().read()).append(peer.getSoTimeout()).append(server.getSoTimeout() == 20 + (a & 15));
                try {
                    peer.setSoTimeout(-1);
                } catch (IllegalArgumentException e) {
                    sb.append(' ').append(e.getMessage());
                }
            }
        }
        return sb.toString();
    }

    /** Channels in the same states: closed, not yet connected, connected twice. */
    public static String channels(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (ServerSocketChannel server = ServerSocketChannel.open()) {
            try { server.accept(); sb.append("accepted"); } catch (RuntimeException e) { sb.append(e.getClass().getSimpleName()); }
            server.bind(new InetSocketAddress(LOOP, 0));
            SocketAddress at = server.getLocalAddress();
            SocketChannel ch = SocketChannel.open();
            try { ch.read(ByteBuffer.allocate(1)); sb.append(" read"); } catch (RuntimeException e) { sb.append(' ').append(e.getClass().getSimpleName()); }
            try { ch.write(ByteBuffer.allocate(1)); sb.append(" wrote"); } catch (RuntimeException e) { sb.append(' ').append(e.getClass().getSimpleName()); }
            sb.append(' ').append(ch.connect(at)).append(ch.isConnected()).append(ch.isConnectionPending()).append(ch.finishConnect());
            try { ch.connect(at); sb.append(" twice"); } catch (RuntimeException e) { sb.append(' ').append(e.getClass().getSimpleName()); }
            SocketChannel peer = server.accept();
            ch.shutdownOutput();
            sb.append(' ').append(peer.read(ByteBuffer.allocate(4)));
            try { ch.write(ByteBuffer.wrap(new byte[] {1})); sb.append(" wrote"); } catch (IOException e) { sb.append(' ').append(e.getClass().getSimpleName()); }
            ch.close();
            try { ch.read(ByteBuffer.allocate(1)); sb.append(" read"); } catch (IOException e) { sb.append(' ').append(e.getClass().getSimpleName()); }
            try { ch.getRemoteAddress(); sb.append(" address"); } catch (IOException e) { sb.append(' ').append(e.getClass().getSimpleName()); }
            sb.append(' ').append(ch.isOpen()).append(ch.isConnected()).append(peer.read(ByteBuffer.allocate(4))).append(ch.socket().isClosed());
            peer.close();
            server.close();
            try { server.accept(); } catch (IOException e) { sb.append(' ').append(e.getClass().getSimpleName()); }
        }
        return sb.toString();
    }

    /** A byte sent out of turn ("urgent"): the other end reads it among the others if it asks to. */
    public static String urgent(int a) throws IOException {
        try (ServerSocket server = new ServerSocket(0, 5, LOOP); Socket s = new Socket(LOOP, server.getLocalPort()); Socket peer = server.accept()) {
            peer.setOOBInline(true);
            s.getOutputStream().write('a');
            s.sendUrgentData('u' + (a & 3));
            s.getOutputStream().write('b');
            s.shutdownOutput();
            byte[] all = peer.getInputStream().readAllBytes();
            return all.length + " " + peer.getOOBInline() + " " + s.getOOBInline();
        } catch (SocketException e) {
            return of(e);
        }
    }
}
