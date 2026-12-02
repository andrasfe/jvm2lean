package feat;

import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.SeekableByteChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.DirectoryNotEmptyException;
import java.nio.file.DirectoryStream;
import java.nio.file.FileStore;
import java.nio.file.FileSystemException;
import java.nio.file.FileVisitResult;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.NoSuchFileException;
import java.nio.file.NotDirectoryException;
import java.nio.file.Path;
import java.nio.file.SecureDirectoryStream;
import java.nio.file.SimpleFileVisitor;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.nio.file.attribute.BasicFileAttributeView;
import java.nio.file.attribute.BasicFileAttributes;
import java.nio.file.attribute.FileTime;
import java.nio.file.attribute.PosixFileAttributeView;
import java.nio.file.attribute.PosixFilePermissions;
import java.nio.file.attribute.UserDefinedFileAttributeView;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;

/**
 * Open directories: a directory stream of the default file system is a
 * {@code SecureDirectoryStream}, whose operations go by the descriptor of the directory and a
 * name in it (the system calls {@code openat}, {@code fstatat}, {@code unlinkat},
 * {@code renameat}); and what else the system says it can do (the time a file was made,
 * attributes of the user's own).
 */
public class Dirs_ {
    private static List<String> names(DirectoryStream<Path> ds) {
        List<String> l = new ArrayList<>();
        for (Path p : ds) l.add(p.toString());
        l.sort(null);
        return l;
    }

    private static String failed(IOException e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    public static String secure(int a) throws IOException {
        Path d = Files.createDirectory(Path.of("d"));
        int n = (a & 3) + 1;
        for (int i = 0; i < n; i++) Files.writeString(d.resolve("f" + i), "c" + i);
        StringBuilder sb = new StringBuilder();
        try (DirectoryStream<Path> ds = Files.newDirectoryStream(d)) {
            sb.append(ds instanceof SecureDirectoryStream).append('|').append(names(ds));
        }
        try (DirectoryStream<Path> ds = Files.newDirectoryStream(d, "f[0" + (a & 3) + "]")) {
            sb.append('|').append(names(ds));
        }
        try (DirectoryStream<Path> ds = Files.newDirectoryStream(Path.of("d/f0"))) {
            sb.append("|open");
        } catch (NotDirectoryException e) {
            sb.append('|').append(failed(e));
        }
        try (DirectoryStream<Path> ds = Files.newDirectoryStream(Path.of("absent"))) {
            sb.append("|open");
        } catch (NoSuchFileException e) {
            sb.append('|').append(failed(e));
        }
        return sb.toString();
    }

    public static String relative(int a) throws IOException {
        Files.createDirectories(Path.of("d/sub"));
        Files.writeString(Path.of("d/sub/in.txt"), "inner" + a);
        Files.writeString(Path.of("d/top.txt"), "top" + (a & 255));
        StringBuilder sb = new StringBuilder();
        try (DirectoryStream<Path> ds0 = Files.newDirectoryStream(Path.of("d"))) {
            SecureDirectoryStream<Path> ds = (SecureDirectoryStream<Path>) ds0;
            // a file of the directory, by its name
            try (SeekableByteChannel ch = ds.newByteChannel(Path.of("top.txt"), Set.of(StandardOpenOption.READ))) {
                ByteBuffer b = ByteBuffer.allocate(16);
                int k = ch.read(b);
                sb.append(k).append(new String(b.array(), 0, k, StandardCharsets.US_ASCII));
            }
            // a new one
            try (SeekableByteChannel ch = ds.newByteChannel(Path.of("made.txt"),
                    Set.of(StandardOpenOption.WRITE, StandardOpenOption.CREATE_NEW))) {
                ch.write(ByteBuffer.wrap(("made" + a).getBytes(StandardCharsets.US_ASCII)));
            }
            sb.append('|').append(Files.readString(Path.of("d/made.txt")));
            try (SeekableByteChannel ch = ds.newByteChannel(Path.of("made.txt"),
                    Set.of(StandardOpenOption.WRITE, StandardOpenOption.CREATE_NEW))) {
                sb.append("|made");
            } catch (IOException e) {
                sb.append('|').append(failed(e));
            }
            // the directory in it, and from there back up
            try (SecureDirectoryStream<Path> sub = ds.newDirectoryStream(Path.of("sub"))) {
                sb.append('|').append(names(sub));
                try (SeekableByteChannel ch = sub.newByteChannel(Path.of("../top.txt"), Set.of(StandardOpenOption.READ))) {
                    sb.append('|').append(ch.size());
                }
                // a name from the root has nothing to do with the directory
                try (SeekableByteChannel ch = sub.newByteChannel(Path.of("d/top.txt").toAbsolutePath(),
                        Set.of(StandardOpenOption.READ))) {
                    sb.append('|').append(ch.size());
                }
            }
            try (SecureDirectoryStream<Path> s = ds.newDirectoryStream(Path.of("top.txt"))) {
                sb.append("|open");
            } catch (IOException e) {
                sb.append('|').append(failed(e));
            }
            try (SecureDirectoryStream<Path> s = ds.newDirectoryStream(Path.of("absent"))) {
                sb.append("|open");
            } catch (IOException e) {
                sb.append('|').append(failed(e));
            }
            try (SeekableByteChannel ch = ds.newByteChannel(Path.of("absent.txt"), Set.of(StandardOpenOption.READ))) {
                sb.append("|open");
            } catch (IOException e) {
                sb.append('|').append(failed(e));
            }
            try (SeekableByteChannel ch = ds.newByteChannel(Path.of("sub"), Set.of(StandardOpenOption.WRITE))) {
                sb.append("|open");
            } catch (IOException e) {
                sb.append('|').append(failed(e));
            }
        }
        return sb.toString();
    }

    public static String deleting(int a) throws IOException {
        Files.createDirectories(Path.of("d/full"));
        Files.createDirectory(Path.of("d/empty"));
        Files.writeString(Path.of("d/full/x"), "x");
        Files.writeString(Path.of("d/f"), "f" + a);
        StringBuilder sb = new StringBuilder();
        try (DirectoryStream<Path> ds0 = Files.newDirectoryStream(Path.of("d"))) {
            SecureDirectoryStream<Path> ds = (SecureDirectoryStream<Path>) ds0;
            ds.deleteFile(Path.of("f"));
            sb.append(Files.exists(Path.of("d/f")));
            try {
                ds.deleteFile(Path.of("f"));
            } catch (NoSuchFileException e) {
                sb.append('|').append(failed(e));
            }
            try {
                ds.deleteDirectory(Path.of("full"));
            } catch (DirectoryNotEmptyException e) {
                sb.append('|').append(failed(e));
            }
            ds.deleteDirectory(Path.of("empty"));
            sb.append('|').append(Files.exists(Path.of("d/empty")));
            try {
                ds.deleteDirectory(Path.of("full/x"));
            } catch (FileSystemException e) {
                sb.append('|').append(failed(e));
            }
            try {
                ds.deleteDirectory(Path.of("empty"));
            } catch (NoSuchFileException e) {
                sb.append('|').append(failed(e));
            }
            ds.deleteFile(Path.of("full/x"));
            ds.deleteDirectory(Path.of("full"));
        }
        try (DirectoryStream<Path> ds = Files.newDirectoryStream(Path.of("d"))) {
            sb.append('|').append(names(ds));
        }
        return sb.toString();
    }

    public static String moving(int a) throws IOException {
        Files.createDirectory(Path.of("from"));
        Files.createDirectory(Path.of("to"));
        Files.writeString(Path.of("from/a.txt"), "A" + a);
        Files.writeString(Path.of("to/b.txt"), "B");
        StringBuilder sb = new StringBuilder();
        try (DirectoryStream<Path> f0 = Files.newDirectoryStream(Path.of("from"));
             DirectoryStream<Path> t0 = Files.newDirectoryStream(Path.of("to"))) {
            SecureDirectoryStream<Path> f = (SecureDirectoryStream<Path>) f0;
            SecureDirectoryStream<Path> t = (SecureDirectoryStream<Path>) t0;
            f.move(Path.of("a.txt"), t, Path.of("moved.txt"));
            sb.append(Files.exists(Path.of("from/a.txt"))).append(Files.readString(Path.of("to/moved.txt")));
            // onto a file that is there: it is replaced
            t.move(Path.of("moved.txt"), t, Path.of("b.txt"));
            sb.append('|').append(Files.readString(Path.of("to/b.txt")));
            try {
                f.move(Path.of("a.txt"), t, Path.of("c.txt"));
            } catch (NoSuchFileException e) {
                sb.append('|').append(failed(e));
            }
            // an empty directory moves as a file does
            Files.createDirectory(Path.of("from/e"));
            f.move(Path.of("e"), t, Path.of("e2"));
            sb.append('|').append(Files.isDirectory(Path.of("to/e2"))).append(Files.exists(Path.of("from/e")));
        }
        try (DirectoryStream<Path> t = Files.newDirectoryStream(Path.of("to"))) {
            sb.append('|').append(names(t));
        }
        return sb.toString();
    }

    public static String attributes(int a) throws IOException {
        Files.createDirectory(Path.of("d"));
        Files.writeString(Path.of("d/f"), "x".repeat(a & 15));
        Files.createSymbolicLink(Path.of("d/l"), Path.of("f"));
        StringBuilder sb = new StringBuilder();
        try (DirectoryStream<Path> ds0 = Files.newDirectoryStream(Path.of("d"))) {
            SecureDirectoryStream<Path> ds = (SecureDirectoryStream<Path>) ds0;
            BasicFileAttributes da = ds.getFileAttributeView(BasicFileAttributeView.class).readAttributes();
            sb.append(da.isDirectory()).append(da.isRegularFile());
            BasicFileAttributes fa = ds.getFileAttributeView(Path.of("f"), BasicFileAttributeView.class).readAttributes();
            sb.append('|').append(fa.isRegularFile()).append(fa.size());
            BasicFileAttributes la = ds.getFileAttributeView(Path.of("l"), BasicFileAttributeView.class,
                    LinkOption.NOFOLLOW_LINKS).readAttributes();
            sb.append('|').append(la.isSymbolicLink()).append(la.size());
            BasicFileAttributes ta = ds.getFileAttributeView(Path.of("l"), BasicFileAttributeView.class).readAttributes();
            sb.append('|').append(ta.isSymbolicLink()).append(ta.size());
            try {
                ds.getFileAttributeView(Path.of("none"), BasicFileAttributeView.class).readAttributes();
            } catch (NoSuchFileException e) {
                sb.append('|').append(failed(e));
            }
            // times: of a file in it, and of the directory itself
            BasicFileAttributeView fv = ds.getFileAttributeView(Path.of("f"), BasicFileAttributeView.class);
            fv.setTimes(FileTime.fromMillis(1_000_000_000L + a), FileTime.fromMillis(2_000_000_000L), null);
            sb.append('|').append(fv.readAttributes().lastModifiedTime().toMillis())
              .append(',').append(Files.getLastModifiedTime(Path.of("d/f")).toMillis());
            BasicFileAttributeView dv = ds.getFileAttributeView(BasicFileAttributeView.class);
            dv.setTimes(FileTime.fromMillis(3_000_000_000L), FileTime.fromMillis(4_000_000_000L), null);
            sb.append('|').append(dv.readAttributes().lastModifiedTime().toMillis())
              .append(',').append(Files.getLastModifiedTime(Path.of("d")).toMillis());
            // permissions
            PosixFileAttributeView pv = ds.getFileAttributeView(Path.of("f"), PosixFileAttributeView.class);
            pv.setPermissions(PosixFilePermissions.fromString("rw-r-----"));
            sb.append('|').append(PosixFilePermissions.toString(pv.readAttributes().permissions()))
              .append(PosixFilePermissions.toString(Files.getPosixFilePermissions(Path.of("d/f"))));
            PosixFileAttributeView dp = ds.getFileAttributeView(PosixFileAttributeView.class);
            dp.setPermissions(PosixFilePermissions.fromString("rwx--x---"));
            sb.append('|').append(PosixFilePermissions.toString(dp.readAttributes().permissions()))
              .append(PosixFilePermissions.toString(Files.getPosixFilePermissions(Path.of("d"))));
            sb.append('|').append(ds.getFileAttributeView(UserDefinedFileAttributeView.class));
        }
        return sb.toString();
    }

    /** A directory taken for a file: it can be opened to be read, and has a size — the
     *  system's own —, but reading it fails; it cannot be opened to be written. */
    public static String asFile(int a) throws IOException {
        Path d = Files.createDirectory(Path.of("d" + (a & 7)));
        StringBuilder sb = new StringBuilder();
        try (SeekableByteChannel ch = Files.newByteChannel(d)) {
            sb.append(ch.isOpen()).append(ch.size() >= 0);
            try {
                ch.read(ByteBuffer.allocate(8));
                sb.append(" read");
            } catch (IOException e) {
                sb.append(' ').append(e.getMessage());
            }
        }
        try {
            Files.readAllBytes(d);
            sb.append(" bytes");
        } catch (IOException e) {
            sb.append(' ').append(failed(e));
        }
        try {
            Files.readString(d);
            sb.append(" string");
        } catch (IOException e) {
            sb.append(' ').append(failed(e));
        }
        try {
            Files.newByteChannel(d, StandardOpenOption.WRITE).close();
            sb.append(" written");
        } catch (IOException e) {
            sb.append(' ').append(failed(e));
        }
        return sb.append(' ').append(Files.size(d) >= 0).append(d.toFile().length() >= 0).toString();
    }

    /** The owner: a file keeps the one it has. */
    public static String owners(int a) throws IOException {
        Files.createDirectory(Path.of("d"));
        Files.writeString(Path.of("d/f"), "x");
        try (DirectoryStream<Path> ds0 = Files.newDirectoryStream(Path.of("d"))) {
            SecureDirectoryStream<Path> ds = (SecureDirectoryStream<Path>) ds0;
            PosixFileAttributeView pv = ds.getFileAttributeView(Path.of("f"), PosixFileAttributeView.class);
            PosixFileAttributeView dp = ds.getFileAttributeView(PosixFileAttributeView.class);
            pv.setOwner(pv.getOwner());
            dp.setOwner(dp.getOwner());
            return pv.getOwner().equals(dp.getOwner()) + "|" + pv.getOwner().equals(Files.getOwner(Path.of("d/f")));
        }
    }

    public static String links(int a) throws IOException {
        Files.createDirectories(Path.of("d/real"));
        Files.writeString(Path.of("d/real/x"), "x");
        Files.writeString(Path.of("d/f"), "data" + a);
        Files.createSymbolicLink(Path.of("d/ld"), Path.of("real"));
        Files.createSymbolicLink(Path.of("d/lf"), Path.of("f"));
        StringBuilder sb = new StringBuilder();
        try (DirectoryStream<Path> ds0 = Files.newDirectoryStream(Path.of("d"))) {
            SecureDirectoryStream<Path> ds = (SecureDirectoryStream<Path>) ds0;
            try (SecureDirectoryStream<Path> s = ds.newDirectoryStream(Path.of("ld"))) {
                sb.append(names(s));
            }
            try (SecureDirectoryStream<Path> s = ds.newDirectoryStream(Path.of("ld"), LinkOption.NOFOLLOW_LINKS)) {
                sb.append("|followed");
            } catch (IOException e) {
                sb.append('|').append(failed(e));
            }
            try (SeekableByteChannel ch = ds.newByteChannel(Path.of("lf"), Set.of(StandardOpenOption.READ))) {
                sb.append('|').append(ch.size());
            }
            try (SeekableByteChannel ch = ds.newByteChannel(Path.of("lf"),
                    Set.of(StandardOpenOption.READ, LinkOption.NOFOLLOW_LINKS))) {
                sb.append("|followed");
            } catch (IOException e) {
                sb.append('|').append(failed(e));
            }
            // the link itself goes, not what it points to
            ds.deleteFile(Path.of("lf"));
            sb.append('|').append(Files.exists(Path.of("d/f"))).append(Files.exists(Path.of("d/lf"), LinkOption.NOFOLLOW_LINKS));
        }
        // the same without an open directory
        try (SeekableByteChannel ch = Files.newByteChannel(Path.of("d/ld/x"),
                Set.of(StandardOpenOption.READ, LinkOption.NOFOLLOW_LINKS))) {
            sb.append('|').append(ch.size());
        }
        Files.createSymbolicLink(Path.of("d/lx"), Path.of("real/x"));
        try (SeekableByteChannel ch = Files.newByteChannel(Path.of("d/lx"),
                Set.of(StandardOpenOption.READ, LinkOption.NOFOLLOW_LINKS))) {
            sb.append("|followed");
        } catch (IOException e) {
            sb.append('|').append(failed(e));
        }
        try (DirectoryStream<Path> s = Files.newDirectoryStream(Path.of("d/ld"))) {
            sb.append('|').append(names(s));
        }
        return sb.toString();
    }

    public static String tree(int a) throws IOException {
        int n = (a & 3) + 1;
        for (int i = 0; i < n; i++) {
            Files.createDirectories(Path.of("t/d" + i + "/e"));
            Files.writeString(Path.of("t/d" + i + "/e/f"), "" + i);
        }
        List<String> seen = new ArrayList<>();
        Files.walkFileTree(Path.of("t"), new SimpleFileVisitor<Path>() {
            @Override
            public FileVisitResult visitFile(Path f, BasicFileAttributes at) throws IOException {
                seen.add("f:" + f);
                Files.delete(f);
                return FileVisitResult.CONTINUE;
            }

            @Override
            public FileVisitResult postVisitDirectory(Path d, IOException e) throws IOException {
                seen.add("d:" + d);
                Files.delete(d);
                return FileVisitResult.CONTINUE;
            }
        });
        seen.sort(null);
        return seen + "|" + Files.exists(Path.of("t"));
    }

    /** The time a file was made is the system's own: not the time of its last change. */
    public static String born(int a) throws IOException {
        Path f = Files.writeString(Path.of("f"), "x");
        BasicFileAttributes at = Files.readAttributes(f, BasicFileAttributes.class);
        Files.setLastModifiedTime(f, FileTime.fromMillis(at.lastModifiedTime().toMillis() + 86_400_000L * (1 + (a & 7))));
        BasicFileAttributes after = Files.readAttributes(f, BasicFileAttributes.class);
        return String.valueOf(after.creationTime().equals(after.lastModifiedTime()));
    }

    /** What the place where a file is kept can hold. */
    public static String store(int a) throws IOException {
        Path f = Files.writeString(Path.of("f"), "x");
        Path d = Files.createDirectory(Path.of("d"));
        FileStore s = Files.getFileStore((a & 1) == 0 ? f : d);
        return s.supportsFileAttributeView(BasicFileAttributeView.class) + "|" + s.supportsFileAttributeView("posix")
            + "|" + s.supportsFileAttributeView(UserDefinedFileAttributeView.class) + "|" + s.supportsFileAttributeView("user");
    }

    /** How much the place where a file is kept holds: something, of which not more is free,
     *  of which not more can be used. */
    public static String space(int a) throws IOException {
        Path f = Files.writeString(Path.of("f" + (a & 3)), "x");
        FileStore s = Files.getFileStore(f);
        return (s.getTotalSpace() > 0) + " " + (s.getUsableSpace() <= s.getUnallocatedSpace()) + " "
            + (s.getUnallocatedSpace() <= s.getTotalSpace()) + " " + (s.getBlockSize() > 0) + " | "
            + (f.toFile().getTotalSpace() >= f.toFile().getFreeSpace()) + " " + (f.toFile().getFreeSpace() >= f.toFile().getUsableSpace());
    }

    /** Attributes of the user's own, on a file and on a directory. */
    public static String own(int a) throws IOException {
        Path f = Files.writeString(Path.of("f"), "x");
        Path d = Files.createDirectory(Path.of("d"));
        UserDefinedFileAttributeView fv = Files.getFileAttributeView(f, UserDefinedFileAttributeView.class);
        fv.write("k" + (a & 3), ByteBuffer.wrap(new byte[] {1, 2, (byte) a}));
        UserDefinedFileAttributeView dv = Files.getFileAttributeView(d, UserDefinedFileAttributeView.class);
        StringBuilder sb = new StringBuilder();
        sb.append(fv.list()).append('|').append(fv.size("k" + (a & 3))).append('|').append(dv.list());
        dv.write("note", ByteBuffer.wrap(new byte[] {(byte) a, 7}));
        ByteBuffer b = ByteBuffer.allocate(8);
        int n = dv.read("note", b);
        sb.append('|').append(dv.list()).append(n).append(b.get(0) == (byte) a).append(b.get(1));
        // they go with the directory
        Files.delete(d);
        Files.createDirectory(d);
        sb.append('|').append(Files.getFileAttributeView(d, UserDefinedFileAttributeView.class).list());
        return sb.toString();
    }

    /** The time a file was made, when the program sets it: the system keeps its seconds. */
    public static String made(int a) throws IOException {
        Path f = Files.writeString(Path.of("f"), "x");
        Path d = Files.createDirectory(Path.of("d"));
        long t = 1_500_000_000_123L + 1000L * (a & 1023);
        Files.setAttribute(f, "creationTime", FileTime.fromMillis(t));
        Files.setAttribute(d, "basic:creationTime", FileTime.fromMillis(t + 5000));
        long bf = Files.readAttributes(f, BasicFileAttributes.class).creationTime().toMillis();
        long bd = Files.readAttributes(d, BasicFileAttributes.class).creationTime().toMillis();
        // writing leaves it
        Files.writeString(f, "more");
        long after = Files.readAttributes(f, BasicFileAttributes.class).creationTime().toMillis();
        return bf + "|" + bd + "|" + after;
    }

    /** The times of a directory: what the program sets stays until the directory changes. */
    public static String dirTimes(int a) throws IOException {
        Path d = Files.createDirectory(Path.of("d"));
        long t = 1_400_000_000_789L + (a & 127);
        Files.setLastModifiedTime(d, FileTime.fromMillis(t));
        long m = Files.getLastModifiedTime(d).toMillis();
        long io = d.toFile().lastModified();
        Files.writeString(d.resolve("x"), "x");
        boolean kept = Files.getLastModifiedTime(d).toMillis() == t;
        Files.delete(d.resolve("x"));
        Files.setLastModifiedTime(d, FileTime.fromMillis(t));
        Files.delete(d);
        Files.createDirectory(d);
        return m + "|" + io + "|" + kept + "|" + (Files.getLastModifiedTime(d).toMillis() == t);
    }

    /** A file that must be new: a link with the name is in the way, wherever it points. */
    public static String fresh(int a) throws IOException {
        Path target = Path.of("target" + (a & 1));
        Files.createSymbolicLink(Path.of("dangling"), target);
        StringBuilder sb = new StringBuilder();
        try {
            Files.createFile(Path.of("dangling"));
            sb.append("made");
        } catch (IOException e) {
            sb.append(failed(e));
        }
        try {
            Files.newByteChannel(Path.of("dangling"),
                Set.of(StandardOpenOption.WRITE, StandardOpenOption.CREATE_NEW, LinkOption.NOFOLLOW_LINKS)).close();
            sb.append("|made");
        } catch (IOException e) {
            sb.append('|').append(failed(e));
        }
        sb.append('|').append(Files.exists(target));
        // otherwise the link is followed, and what it points to is made
        Files.writeString(Path.of("dangling"), "through");
        sb.append('|').append(Files.readString(target));
        return sb.toString();
    }

    /** Permissions, by a view that is told not to follow links. */
    public static String modes(int a) throws IOException {
        Path f = Files.writeString(Path.of("f"), "x");
        Path d = Files.createDirectory(Path.of("d"));
        Files.createSymbolicLink(Path.of("l"), f);
        PosixFileAttributeView v = Files.getFileAttributeView(Path.of("l"), PosixFileAttributeView.class, LinkOption.NOFOLLOW_LINKS);
        v.setPermissions(PosixFilePermissions.fromString((a & 1) == 0 ? "rw-------" : "rw-r-----"));
        PosixFileAttributeView dv = Files.getFileAttributeView(d, PosixFileAttributeView.class, LinkOption.NOFOLLOW_LINKS);
        dv.setPermissions(PosixFilePermissions.fromString("rwxr-x--x"));
        return PosixFilePermissions.toString(Files.getPosixFilePermissions(f)) + "|"
            + PosixFilePermissions.toString(Files.getPosixFilePermissions(d));
    }

    /** A copy with the attributes of the original. */
    public static String copied(int a) throws IOException {
        Path d = Files.createDirectory(Path.of("d"));
        Files.setPosixFilePermissions(d, PosixFilePermissions.fromString("rwx--x---"));
        Files.setLastModifiedTime(d, FileTime.fromMillis(1_300_000_000_000L + 1000L * (a & 255)));
        Path e = Files.copy(d, Path.of("e"), StandardCopyOption.COPY_ATTRIBUTES);
        Path f = Files.writeString(Path.of("f"), "data");
        Files.setPosixFilePermissions(f, PosixFilePermissions.fromString("rw-r-----"));
        Files.getFileAttributeView(f, UserDefinedFileAttributeView.class).write("k", ByteBuffer.wrap(new byte[] {1, (byte) a}));
        Files.getFileAttributeView(f, BasicFileAttributeView.class).setTimes(FileTime.fromMillis(1_200_000_000_111L),
            FileTime.fromMillis(1_100_000_000_222L), FileTime.fromMillis(1_000_000_000_333L));
        Path g = Files.copy(f, Path.of("g"), StandardCopyOption.COPY_ATTRIBUTES);
        BasicFileAttributes t = Files.readAttributes(g, BasicFileAttributes.class);
        // (the copy does not run as the owner of the original)
        Files.setAttribute(f, "unix:mode", (a & 1) == 0 ? 0104750 : 0102700);
        Path q = Files.copy(f, Path.of("q"), StandardCopyOption.COPY_ATTRIBUTES);
        return PosixFilePermissions.toString(Files.getPosixFilePermissions(e)) + Files.getLastModifiedTime(e).toMillis()
            + "|" + PosixFilePermissions.toString(Files.getPosixFilePermissions(g)) + t.lastModifiedTime().toMillis()
            + "," + t.lastAccessTime().toMillis() + "," + t.creationTime().toMillis()
            + Files.getFileAttributeView(g, UserDefinedFileAttributeView.class).list() + Files.readString(g)
            + "|" + Integer.toOctalString((Integer) Files.getAttribute(f, "unix:mode"))
            + "," + Integer.toOctalString((Integer) Files.getAttribute(q, "unix:mode"));
    }
}
