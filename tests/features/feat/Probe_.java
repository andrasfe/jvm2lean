package feat;

import java.io.File;
import java.io.IOException;
import java.io.RandomAccessFile;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;

/**
 * What a file system does that a program seldom asks for twice: one file under two names,
 * a file that is removed while it is open, a file made longer and shorter, writes past the
 * end, two writers at the end, directories that move, links that go up and round.
 */
public class Probe_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    /** One file under two names (a hard link): written through one, read through the other;
     *  one name removed, the file stays. */
    public static String twoNames(int a) throws IOException {
        Path dir = Files.createDirectory(Path.of("two" + (a & 7)));
        Path one = Files.writeString(dir.resolve("one"), "first" + (a & 7));
        Path two = Files.createLink(dir.resolve("two"), one);
        Files.writeString(two, "second", StandardOpenOption.APPEND);
        StringBuilder sb = new StringBuilder();
        sb.append(Files.readString(one)).append(' ').append(Files.isSameFile(one, two)).append(' ').append(Files.size(two))
          .append(' ').append(Files.getAttribute(one, "unix:nlink"));
        Files.delete(one);
        sb.append(' ').append(Files.exists(one)).append(Files.exists(two)).append(' ').append(Files.readString(two))
          .append(' ').append(Files.getAttribute(two, "unix:nlink"));
        try {
            Files.createLink(dir.resolve("three"), dir);
            sb.append(" linked a directory");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try {
            Files.createLink(two, two);
            sb.append(" linked onto itself");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        return sb.toString();
    }

    /** A file removed while it is open: what was open goes on reading and writing it. */
    public static String removedOpen(int a) throws IOException {
        Path p = Files.writeString(Path.of("open" + (a & 7)), "0123456789");
        StringBuilder sb = new StringBuilder();
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            Files.delete(p);
            ByteBuffer b = ByteBuffer.allocate(4);
            sb.append(Files.exists(p)).append(' ').append(ch.read(b)).append(new String(b.array()))
              .append(' ').append(ch.write(ByteBuffer.wrap("ab".getBytes()), 10 + (a & 3))).append(' ').append(ch.size());
            Files.writeString(p, "new");
            b.clear();
            sb.append(' ').append(ch.read(b, 8)).append(' ').append(Files.readString(p)).append(' ').append(ch.size());
        }
        return sb.toString();
    }

    /** A file made longer and shorter: what is new is zero, the position stays where it can. */
    public static String lengths(int a) throws IOException {
        File f = new File("lengths" + (a & 7));
        StringBuilder sb = new StringBuilder();
        try (RandomAccessFile raf = new RandomAccessFile(f, "rw")) {
            raf.write("abcdefgh".getBytes());
            raf.setLength(12 + (a & 3));
            sb.append(raf.length()).append(' ').append(raf.getFilePointer());
            raf.seek(10);
            sb.append(' ').append(raf.read()).append(' ');
            raf.setLength(3 + (a & 3));
            sb.append(raf.length()).append(' ').append(raf.getFilePointer()).append(' ').append(raf.read());
            raf.seek(20);
            sb.append(' ').append(raf.length()).append(' ').append(raf.read());
            raf.write('z');
            sb.append(' ').append(raf.length());
            raf.seek(0);
            byte[] all = new byte[21];
            raf.readFully(all);
            for (byte x : all) sb.append(x == 0 ? '.' : (char) x);
            try {
                raf.setLength(-1);
                sb.append(" negative");
            } catch (IOException | RuntimeException e) {
                sb.append(' ').append(of(e));
            }
            raf.setLength(0);
            sb.append(' ').append(raf.length()).append(raf.getFilePointer());
            raf.write("again".getBytes());
        }
        try (FileChannel ch = FileChannel.open(f.toPath(), StandardOpenOption.WRITE, StandardOpenOption.READ)) {
            ch.position(15);
            ch.truncate(30);
            sb.append(' ').append(ch.size()).append(' ').append(ch.position());
            ch.truncate(5 + (a & 3));
            sb.append(' ').append(ch.size()).append(' ').append(ch.position());
            ch.write(ByteBuffer.wrap(new byte[] {'q'}), 9);
            sb.append(' ').append(ch.size()).append(' ').append(ch.position());
        }
        return sb.append(' ').append(Files.size(f.toPath())).toString();
    }

    /** Two streams that write at the end of one file, and one that does not. */
    public static String appenders(int a) throws IOException {
        File f = new File("append" + (a & 7));
        try (java.io.FileOutputStream one = new java.io.FileOutputStream(f, true);
             java.io.FileOutputStream two = new java.io.FileOutputStream(f, true);
             RandomAccessFile plain = new RandomAccessFile(f, "rw")) {
            one.write("11".getBytes());
            two.write("222".getBytes());
            plain.write("x".getBytes());
            one.write("1".getBytes());
            plain.write("y".getBytes());
            two.getChannel().position(0);
            two.write("2".getBytes());
            return new String(Files.readAllBytes(f.toPath())) + " " + one.getChannel().position() + " " + two.getChannel().position()
                + " " + plain.getFilePointer() + " " + one.getChannel().size();
        }
    }

    /** A directory that moves takes what is in it along; onto a directory that is empty, onto
     *  one that is not, into itself. */
    public static String movedDirs(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("moved" + (a & 7)));
        Path from = Files.createDirectories(base.resolve("from/inner"));
        Files.writeString(from.resolve("leaf"), "leaf" + (a & 7));
        Files.writeString(base.resolve("from/top"), "top");
        Path to = base.resolve("to");
        StringBuilder sb = new StringBuilder();
        Files.move(base.resolve("from"), to);
        sb.append(Files.exists(base.resolve("from"))).append(Files.readString(to.resolve("inner/leaf"))).append(Files.readString(to.resolve("top")));
        Path empty = Files.createDirectory(base.resolve("empty"));
        Path full = Files.createDirectory(base.resolve("full"));
        Files.writeString(full.resolve("x"), "x");
        try {
            Files.move(to, empty);
            sb.append(" onto empty");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        Files.move(to, empty, StandardCopyOption.REPLACE_EXISTING);
        sb.append(' ').append(Files.exists(to)).append(Files.readString(empty.resolve("inner/leaf")));
        try {
            Files.move(empty, full, StandardCopyOption.REPLACE_EXISTING);
            sb.append(" onto full");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try {
            Files.move(empty, empty.resolve("inner/self"));
            sb.append(" into itself");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        sb.append(' ').append(new File(empty.toFile(), "inner").renameTo(new File(base.toFile(), "byFile")))
          .append(Files.readString(base.resolve("byFile/leaf")))
          .append(' ').append(new File(base.toFile(), "byFile").renameTo(new File(full.toFile(), "x")))
          .append(new File(full.toFile(), "x").renameTo(new File(base.toFile(), "byFile")));
        String[] names = base.toFile().list();
        java.util.Arrays.sort(names);
        return sb.append(' ').append(java.util.Arrays.toString(names)).toString();
    }

    /** A file renamed by {@code java.io.File} onto itself, and onto a name that another file
     *  has in another case of its letters. */
    public static String renamedOnto(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("onto" + (a & 7)));
        File lower = new File(base.toFile(), "abc" + (a & 7)), other = new File(base.toFile(), "other"), upper = new File(base.toFile(), "ABC" + (a & 7));
        Files.writeString(lower.toPath(), "lower");
        Files.writeString(other.toPath(), "other");
        boolean self = lower.renameTo(lower);
        boolean onto = other.renameTo(upper);
        return self + " " + onto + " " + Files.readString(lower.toPath()) + " " + other.exists() + " " + base.toFile().list().length;
    }

    /** Links that go up, links to links, links that go round. */
    public static String linkPaths(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("links" + (a & 7)));
        Path deep = Files.createDirectories(base.resolve("a/b"));
        Files.writeString(base.resolve("a/file"), "content" + (a & 7));
        Path up = Files.createSymbolicLink(deep.resolve("up"), Path.of(".."));
        Path chain1 = Files.createSymbolicLink(base.resolve("chain1"), Path.of("chain2"));
        Files.createSymbolicLink(base.resolve("chain2"), Path.of("a/b/up/file"));
        Path loop1 = Files.createSymbolicLink(base.resolve("loop1"), Path.of("loop2"));
        Files.createSymbolicLink(base.resolve("loop2"), Path.of("loop1"));
        Path abs = Files.createSymbolicLink(base.resolve("abs"), base.resolve("a").toAbsolutePath());
        StringBuilder sb = new StringBuilder();
        sb.append(Files.readString(up.resolve("file"))).append(' ').append(Files.readString(chain1))
          .append(' ').append(base.toRealPath().relativize(chain1.toRealPath())).append(' ').append(Files.isSymbolicLink(chain1))
          .append(' ').append(Files.readSymbolicLink(chain1)).append(' ').append(Files.exists(loop1)).append(Files.exists(loop1, LinkOption.NOFOLLOW_LINKS));
        try {
            Files.readString(loop1);
            sb.append(" read a loop");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try {
            sb.append(' ').append(loop1.toRealPath().getFileName());
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try {
            sb.append(' ').append(Files.getLastModifiedTime(loop1));
        } catch (java.nio.file.FileSystemException e) {
            sb.append(' ').append(e.getReason());
        }
        sb.append(' ').append(Files.readString(abs.resolve("file"))).append(' ').append(Files.isDirectory(abs)).append(Files.isDirectory(abs, LinkOption.NOFOLLOW_LINKS))
          .append(' ').append(new File(up.toFile(), "file").length()).append(' ').append(new File(base.toFile(), "loop1").exists())
          .append(' ').append(base.toRealPath().relativize(up.resolve("b/up/file").toRealPath()));
        Files.delete(up);
        return sb.append(' ').append(Files.exists(deep)).append(Files.exists(base.resolve("a/file"))).toString();
    }
}
