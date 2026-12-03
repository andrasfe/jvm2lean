package feat;

import java.io.IOException;
import java.io.InputStream;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.nio.ByteBuffer;
import java.nio.channels.AsynchronousCloseException;
import java.nio.channels.ClosedByInterruptException;
import java.nio.channels.FileChannel;
import java.nio.channels.Pipe;
import java.nio.channels.Selector;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;

/**
 * A thread that is interrupted and goes on to use channels: the channel is closed under it,
 * its interrupt status stays; streams of the older kind do not mind.
 */
public class Probe15_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName();
    }

    private interface Use {
        Object apply() throws Exception;
    }

    /** What `use` comes to on a thread that is interrupted, and whether it still is afterwards. */
    private static String interrupted(Use use) {
        Thread.currentThread().interrupt();
        String r;
        try {
            r = String.valueOf(use.apply());
        } catch (Exception e) {
            r = of(e);
        }
        return r + (Thread.interrupted() ? "!" : ".");
    }

    /** A file's channel, each of its operations on an interrupted thread. */
    public static String files(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("intr" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "0123456789" + (a & 7));
        StringBuilder sb = new StringBuilder();
        Use[] uses = new Use[12];
        FileChannel[] ch = new FileChannel[uses.length];
        for (int i = 0; i < uses.length; i++) ch[i] = FileChannel.open(f, StandardOpenOption.READ, StandardOpenOption.WRITE);
        uses[0] = () -> ch[0].read(ByteBuffer.allocate(4));
        uses[1] = () -> ch[1].write(ByteBuffer.wrap(new byte[] {1}));
        uses[2] = () -> ch[2].size();
        uses[3] = () -> ch[3].position();
        uses[4] = () -> ch[4].position(2).position();
        uses[5] = () -> ch[5].truncate(5).size();
        uses[6] = () -> { ch[6].force(true); return "forced"; };
        uses[7] = () -> ch[7].read(ByteBuffer.allocate(4), 2);
        uses[8] = () -> ch[8].lock().isValid();
        uses[9] = () -> ch[9].tryLock() != null;
        uses[10] = () -> ch[10].map(FileChannel.MapMode.READ_ONLY, 0, 4).capacity();
        uses[11] = () -> ch[11].transferTo(0, 4, ch[11]);
        for (int i = 0; i < uses.length; i++) {
            sb.append(interrupted(uses[i])).append(ch[i].isOpen() ? 'o' : 'c').append(' ');
            try {
                ch[i].size();
            } catch (IOException e) {
                sb.setLength(sb.length() - 1);
                sb.append('/').append(of(e)).append(' ');
            }
            ch[i].close();
        }
        // (the older streams are not closed by an interrupt; what is built on channels is)
        sb.append(interrupted(() -> { try (InputStream in = new java.io.FileInputStream(f.toFile())) { return in.read(); } })).append(' ');
        sb.append(interrupted(() -> Files.readString(f).length())).append(' ');
        sb.append(interrupted(() -> { try (InputStream in = Files.newInputStream(f)) { return in.read(); } })).append(' ');
        sb.append(interrupted(() -> Files.size(f))).append(' ');
        sb.append(interrupted(() -> Files.exists(f))).append(' ');
        sb.append(interrupted(() -> Files.writeString(base.resolve("g"), "x").getFileName())).append(Files.exists(base.resolve("g"))).append(' ');
        sb.append(interrupted(() -> { try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(f.toFile(), "r")) { return raf.read(); } }));
        return sb.toString();
    }

    /** Sockets, pipes and selectors on an interrupted thread. */
    public static String sockets(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (ServerSocketChannel server = ServerSocketChannel.open()) {
            server.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
            SocketChannel one = SocketChannel.open();
            sb.append(interrupted(() -> one.connect(server.getLocalAddress()))).append(one.isOpen()).append(' ');
            SocketChannel two = SocketChannel.open(server.getLocalAddress());
            SocketChannel peer = server.accept();
            sb.append(interrupted(() -> two.write(ByteBuffer.wrap(new byte[] {1, 2})))).append(two.isOpen()).append(' ');
            ByteBuffer in = ByteBuffer.allocate(4);
            int got = peer.read(in);
            sb.append(got).append(' ');
            sb.append(interrupted(() -> peer.read(ByteBuffer.allocate(4)))).append(peer.isOpen()).append(' ');
            sb.append(interrupted(() -> server.accept())).append(server.isOpen()).append(' ');
            one.close();
            two.close();
            peer.close();
        }
        Pipe pipe = Pipe.open();
        sb.append(interrupted(() -> pipe.sink().write(ByteBuffer.wrap(new byte[] {7})))).append(pipe.sink().isOpen()).append(' ');
        sb.append(interrupted(() -> pipe.source().read(ByteBuffer.allocate(1)))).append(pipe.source().isOpen()).append(' ');
        pipe.sink().close();
        pipe.source().close();
        try (Selector selector = Selector.open()) {
            sb.append(interrupted(() -> selector.select())).append(selector.isOpen()).append(' ');
            sb.append(interrupted(() -> selector.select(10000))).append(' ');
            sb.append(interrupted(() -> selector.selectNow())).append(' ');
            sb.append(selector.selectNow());
        }
        // (the older sockets: no channel is closed, the call is made)
        try (java.net.ServerSocket server = new java.net.ServerSocket(0, 5, InetAddress.getLoopbackAddress());
             java.net.Socket s = new java.net.Socket()) {
            sb.append(' ').append(interrupted(() -> { s.connect(server.getLocalSocketAddress()); return s.isConnected(); })).append(s.isClosed());
        }
        return sb.toString();
    }

    /** A thread that waits in a channel when it is interrupted, and one whose channel another
     *  thread closes. */
    public static String waiting(int a) throws Exception {
        StringBuilder sb = new StringBuilder();
        for (int how = 0; how < 2; how++) {
            Pipe pipe = Pipe.open();
            String[] seen = new String[1];
            Thread reader = new Thread(() -> {
                try {
                    seen[0] = "read " + pipe.source().read(ByteBuffer.allocate(1));
                } catch (ClosedByInterruptException e) {
                    seen[0] = "byInterrupt" + Thread.currentThread().isInterrupted();
                } catch (AsynchronousCloseException e) {
                    seen[0] = "byClose" + Thread.currentThread().isInterrupted();
                } catch (IOException e) {
                    seen[0] = of(e);
                }
            });
            reader.start();
            while (reader.getState() == Thread.State.NEW) Thread.onSpinWait();
            Thread.sleep(20 + (a & 3));
            if (how == 0) reader.interrupt(); else pipe.source().close();
            reader.join();
            sb.append(seen[0]).append(pipe.source().isOpen()).append(pipe.sink().isOpen()).append(' ');
            pipe.sink().close();
            pipe.source().close();
        }
        try (ServerSocketChannel server = ServerSocketChannel.open()) {
            server.bind(new InetSocketAddress(InetAddress.getLoopbackAddress(), 0));
            String[] seen = new String[1];
            Thread acceptor = new Thread(() -> {
                try {
                    seen[0] = "accepted " + (server.accept() != null);
                } catch (ClosedByInterruptException e) {
                    seen[0] = "byInterrupt" + Thread.currentThread().isInterrupted();
                } catch (IOException e) {
                    seen[0] = of(e);
                }
            });
            acceptor.start();
            Thread.sleep(20);
            acceptor.interrupt();
            acceptor.join();
            sb.append(seen[0]).append(server.isOpen());
        }
        return sb.toString();
    }
}
