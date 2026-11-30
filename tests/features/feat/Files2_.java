package feat;

import java.io.IOException;
import java.net.StandardProtocolFamily;
import java.net.UnixDomainSocketAddress;
import java.nio.ByteBuffer;
import java.nio.channels.ServerSocketChannel;
import java.nio.channels.SocketChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.attribute.BasicFileAttributes;
import java.nio.file.attribute.FileTime;
import java.nio.file.attribute.PosixFilePermission;
import java.nio.file.attribute.PosixFilePermissions;
import java.nio.file.attribute.UserDefinedFileAttributeView;
import java.util.TreeSet;

/** More of the file system: a second name for a file, times and permissions the program sets,
 *  attributes of the user's own, and sockets that have a file's name. */
public class Files2_ {
    private static void wipe(Path d) throws IOException {
        try (var st = Files.walk(d)) {
            for (Path p : st.sorted(java.util.Comparator.reverseOrder()).toList()) Files.delete(p);
        }
    }

    /** A hard link: two names, one file. */
    public static String links(int a) throws IOException {
        Path d = Files.createTempDirectory("jvm2lean");
        try {
            Path one = d.resolve("one.txt"), two = d.resolve("two.txt");
            Files.writeString(one, "first " + a);
            Files.createLink(two, one);
            Files.writeString(two, "second " + a);
            String r = Files.readString(one) + " " + Files.isSameFile(one, two) + " " + Files.getAttribute(one, "unix:nlink") + " "
                + Files.getAttribute(one, "unix:ino").equals(Files.getAttribute(two, "unix:ino")) + " " + Files.readAttributes(two, BasicFileAttributes.class).fileKey().equals(
                    Files.readAttributes(one, BasicFileAttributes.class).fileKey());
            Files.delete(one);
            String again;
            try {
                Files.createLink(two, d.resolve("none"));
                again = "linked";
            } catch (IOException e) {
                again = e.getClass().getSimpleName();
            }
            return r + " " + Files.exists(one) + " " + Files.readString(two) + " " + Files.getAttribute(two, "unix:nlink") + " " + again;
        } finally {
            wipe(d);
        }
    }

    /** Times and permissions the program sets are what it reads back. */
    public static String timesAndModes(int a) throws IOException {
        Path d = Files.createTempDirectory("jvm2lean");
        try {
            Path f = d.resolve("f");
            Files.writeString(f, "x");
            FileTime t = FileTime.fromMillis(1_000_000_000_000L + 1000L * (a & 0xffff));
            Files.setLastModifiedTime(f, t);
            Files.setPosixFilePermissions(f, PosixFilePermissions.fromString((a & 1) == 0 ? "rw-r-----" : "r-xr-xr-x"));
            BasicFileAttributes at = Files.readAttributes(f, BasicFileAttributes.class);
            String r = Files.getLastModifiedTime(f).toMillis() + " " + at.lastModifiedTime().equals(t) + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(f)) + " "
                + Files.isWritable(f) + " " + Files.isExecutable(f) + " " + Files.getOwner(f).equals(Files.getOwner(d)) + " " + f.toFile().setLastModified(86_400_000L * (a & 255) + 5000) + " "
                + f.toFile().lastModified() + " " + f.toFile().setReadOnly() + " " + f.toFile().canWrite();
            Files.setPosixFilePermissions(f, java.util.EnumSet.of(PosixFilePermission.OWNER_READ, PosixFilePermission.OWNER_WRITE));
            Files.setOwner(f, Files.getOwner(d));
            return r + " " + Files.isWritable(f);
        } finally {
            wipe(d);
        }
    }

    /** Attributes of the user's own on a file. */
    public static String userAttributes(int a) throws IOException {
        Path d = Files.createTempDirectory("jvm2lean");
        try {
            Path f = d.resolve("f");
            Files.writeString(f, "x");
            UserDefinedFileAttributeView v = Files.getFileAttributeView(f, UserDefinedFileAttributeView.class);
            if (v == null) return "no such attributes here";
            v.write("user.note", StandardCharsets.UTF_8.encode("note " + a));
            v.write("second", ByteBuffer.wrap(new byte[] {1, 2, (byte) a}));
            ByteBuffer buf = ByteBuffer.allocate(v.size("user.note"));
            v.read("user.note", buf);
            buf.flip();
            String r = new TreeSet<>(v.list()) + " " + StandardCharsets.UTF_8.decode(buf) + " " + v.size("second");
            v.delete("second");
            String gone;
            try {
                v.size("second");
                gone = "there";
            } catch (IOException e) {
                gone = e.getClass().getSimpleName();
            }
            return r + " " + v.list() + " " + gone + " " + Files.getFileStore(f).supportsFileAttributeView(UserDefinedFileAttributeView.class);
        } finally {
            wipe(d);
        }
    }

    /** A socket bound to the name of a file, and a connection to it. */
    public static String unixSockets(int a) throws Exception {
        Path d = Files.createTempDirectory("jvm2lean");
        try {
            UnixDomainSocketAddress addr = UnixDomainSocketAddress.of(d.resolve("s" + (a & 3)));
            try (ServerSocketChannel server = ServerSocketChannel.open(StandardProtocolFamily.UNIX)) {
                server.bind(addr);
                String[] got = new String[1];
                Thread t = new Thread(() -> {
                    try (SocketChannel c = server.accept()) {
                        ByteBuffer b = ByteBuffer.allocate(64);
                        c.read(b);
                        b.flip();
                        got[0] = StandardCharsets.UTF_8.decode(b).toString();
                        c.write(StandardCharsets.UTF_8.encode("re: " + got[0]));
                    } catch (IOException e) {
                        got[0] = e.toString();
                    }
                });
                t.start();
                String reply;
                try (SocketChannel c = SocketChannel.open(StandardProtocolFamily.UNIX)) {
                    c.connect(addr);
                    c.write(StandardCharsets.UTF_8.encode("hello " + a));
                    ByteBuffer b = ByteBuffer.allocate(64);
                    c.read(b);
                    b.flip();
                    reply = StandardCharsets.UTF_8.decode(b) + " " + (c.getRemoteAddress() instanceof UnixDomainSocketAddress) + " " + c.getLocalAddress();
                }
                t.join();
                return got[0] + " | " + reply + " | " + Files.exists(addr.getPath()) + " " + ((UnixDomainSocketAddress) server.getLocalAddress()).getPath().getFileName();
            }
        } finally {
            wipe(d);
        }
    }
}
