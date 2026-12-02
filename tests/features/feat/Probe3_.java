package feat;

import java.io.File;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.file.FileVisitResult;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.SimpleFileVisitor;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.nio.file.attribute.BasicFileAttributes;
import java.nio.file.attribute.FileTime;
import java.nio.file.attribute.PosixFilePermissions;
import java.util.TreeSet;

/**
 * More of what a file system does: copies of files, directories and links; trees walked and
 * removed; permissions asked for when a file is made; locks on parts of a file; files opened
 * in the ways that are seldom used.
 */
public class Probe3_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName();
    }

    /** Copies: onto what is there, of a directory (which comes without what it holds), of a
     *  link as a link, with the attributes of the original. */
    public static String copies(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("copies" + (a & 7)));
        Path file = Files.writeString(base.resolve("file"), "content" + (a & 7));
        Files.setLastModifiedTime(file, FileTime.fromMillis(1_300_000_000_000L + 1000L * (a & 255)));
        Path dir = Files.createDirectory(base.resolve("dir"));
        Files.writeString(dir.resolve("inner"), "in");
        Path link = Files.createSymbolicLink(base.resolve("link"), Path.of("file"));
        StringBuilder sb = new StringBuilder();
        Path copy = Files.copy(file, base.resolve("copy"));
        sb.append(Files.readString(copy)).append(' ').append(Files.getLastModifiedTime(copy).equals(Files.getLastModifiedTime(file)));
        try {
            Files.copy(file, copy);
            sb.append(" twice");
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        Files.writeString(file, "changed");
        Files.copy(file, copy, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.COPY_ATTRIBUTES);
        sb.append(' ').append(Files.readString(copy)).append(' ').append(Files.getLastModifiedTime(copy).equals(Files.getLastModifiedTime(file)));
        Path dirCopy = Files.copy(dir, base.resolve("dirCopy"));
        sb.append(' ').append(Files.isDirectory(dirCopy)).append(Files.exists(dirCopy.resolve("inner")));
        try {
            Files.copy(file, dir, StandardCopyOption.REPLACE_EXISTING);
            sb.append(" onto full");
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        Files.copy(file, dirCopy, StandardCopyOption.REPLACE_EXISTING);
        sb.append(' ').append(Files.isRegularFile(dirCopy));
        Path followed = Files.copy(link, base.resolve("followed"));
        Path asLink = Files.copy(link, base.resolve("asLink"), LinkOption.NOFOLLOW_LINKS);
        sb.append(' ').append(Files.isSymbolicLink(followed)).append(Files.isSymbolicLink(asLink)).append(Files.readSymbolicLink(asLink))
          .append(' ').append(Files.copy(new java.io.ByteArrayInputStream("stream".getBytes()), base.resolve("fromStream")))
          .append(' ').append(Files.copy(file, new java.io.ByteArrayOutputStream()));
        try {
            Files.copy(base.resolve("none"), base.resolve("x"));
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        Files.copy(file, file);
        try {
            Files.copy(file, file, StandardCopyOption.REPLACE_EXISTING);
            sb.append(" onto itself");
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        return sb.append(' ').append(new TreeSet<>(java.util.Arrays.asList(base.toFile().list()))).toString();
    }

    /** A tree walked, and removed from its leaves up. */
    public static String trees(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("trees" + (a & 7)));
        Files.createDirectories(base.resolve("a/b/c"));
        Files.createDirectories(base.resolve("a/d"));
        Files.writeString(base.resolve("a/b/c/leaf"), "1");
        Files.writeString(base.resolve("a/b/two"), "22");
        Files.writeString(base.resolve("top"), "333");
        Files.createSymbolicLink(base.resolve("a/d/back"), Path.of("../b"));
        TreeSet<String> seen = new TreeSet<>();
        try (java.util.stream.Stream<Path> walk = Files.walk(base)) {
            walk.forEach(p -> seen.add(base.relativize(p).toString()));
        }
        TreeSet<String> followed = new TreeSet<>();
        try (java.util.stream.Stream<Path> walk = Files.walk(base, 3, java.nio.file.FileVisitOption.FOLLOW_LINKS)) {
            walk.forEach(p -> followed.add(base.relativize(p).toString()));
        }
        long[] size = {0};
        StringBuilder order = new StringBuilder();
        try {
            Files.delete(base.resolve("a"));
            order.append("deleted full ");
        } catch (IOException e) {
            order.append(of(e)).append(' ');
        }
        Files.walkFileTree(base, new SimpleFileVisitor<>() {
            @Override
            public FileVisitResult visitFile(Path file, BasicFileAttributes attrs) throws IOException {
                size[0] += attrs.isSymbolicLink() ? 100 : attrs.size();
                Files.delete(file);
                return FileVisitResult.CONTINUE;
            }

            @Override
            public FileVisitResult postVisitDirectory(Path d, IOException e) throws IOException {
                Files.delete(d);
                return FileVisitResult.CONTINUE;
            }
        });
        return seen + " " + followed.size() + " " + order + size[0] + " " + Files.exists(base) + Files.deleteIfExists(base);
    }

    /** The permissions a file is made with, when the program asks for some. */
    public static String madeWith(int a) throws IOException {
        String[] asked = {"rwx------", "rw-r-----", "r--r--r--", "rwxr-xr-x", "---------", "rw-rw-rw-", "rwxrwxrwx", "-w-------"};
        String perms = asked[a & 7];
        Path base = Files.createDirectory(Path.of("made" + (a & 7)));
        Path f = Files.createFile(base.resolve("f"), PosixFilePermissions.asFileAttribute(PosixFilePermissions.fromString(perms)));
        Path d = Files.createDirectory(base.resolve("d"), PosixFilePermissions.asFileAttribute(PosixFilePermissions.fromString(perms)));
        String got = PosixFilePermissions.toString(Files.getPosixFilePermissions(f));
        String gotDir = PosixFilePermissions.toString(Files.getPosixFilePermissions(d));
        // (what the system takes away — the mask of the process — it takes away from "group" and "others" only, on the machines of the tests)
        boolean ownerKept = got.substring(0, 3).equals(perms.substring(0, 3)) && gotDir.substring(0, 3).equals(perms.substring(0, 3));
        Files.setPosixFilePermissions(f, PosixFilePermissions.fromString("rw-r--r--"));
        Files.setPosixFilePermissions(d, PosixFilePermissions.fromString("rwxr-xr-x"));
        // (without a request: what the mask of the process leaves of rw-rw-rw- and rwxrwxrwx)
        File byFile = new File(base.toFile(), "byFile"), byFileDir = new File(base.toFile(), "byFileDir");
        byFile.createNewFile();
        byFileDir.mkdir();
        try (java.io.FileOutputStream out = new java.io.FileOutputStream(new File(base.toFile(), "byStream"))) {
            out.write(1);
        }
        return ownerKept + " " + got.equals(gotDir) + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(f))
            + " " + f.toFile().canExecute() + d.toFile().canExecute() + " " + Files.isExecutable(d)
            + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(Files.createFile(base.resolve("plain"))))
            + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(Files.createDirectory(base.resolve("plainDir"))))
            + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(byFile.toPath()))
            + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(byFileDir.toPath()))
            + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(base.resolve("byStream")));
    }

    /** The times of a file that nobody changes are the same whenever they are asked for. */
    public static String sameTimes(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("same" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "x" + (a & 7));
        BasicFileAttributes one = Files.readAttributes(f, BasicFileAttributes.class), two = Files.readAttributes(f, BasicFileAttributes.class);
        BasicFileAttributes dir = Files.readAttributes(base, BasicFileAttributes.class);
        long byFile = f.toFile().lastModified(), byFileDir = base.toFile().lastModified();
        StringBuilder sb = new StringBuilder();
        sb.append(one.lastModifiedTime().equals(two.lastModifiedTime())).append(one.creationTime().equals(two.creationTime()))
          .append(Files.getLastModifiedTime(f).toMillis() == byFile).append(byFile == f.toFile().lastModified())
          .append(Files.getLastModifiedTime(base).equals(dir.lastModifiedTime())).append(byFileDir == base.toFile().lastModified())
          .append(dir.lastModifiedTime().toMillis() == byFileDir);
        File fresh = new File(base.toFile(), "fresh");
        fresh.createNewFile();
        long first = fresh.lastModified();
        sb.append(' ').append(first == fresh.lastModified()).append(Files.getLastModifiedTime(fresh.toPath()).toMillis() == first)
          .append(first > 0);
        return sb.toString();
    }

    /** What a directory that is open says of a link in it: of the link, or of what it leads to. */
    public static String byDirectory(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("bydir" + (a & 7)));
        Files.writeString(base.resolve("file"), "12345" + (a & 7));
        Files.createSymbolicLink(base.resolve("link"), Path.of("file"));
        try (java.nio.file.DirectoryStream<Path> ds = Files.newDirectoryStream(base)) {
            java.nio.file.SecureDirectoryStream<Path> sds = (java.nio.file.SecureDirectoryStream<Path>) ds;
            BasicFileAttributes followed = sds.getFileAttributeView(Path.of("link"), java.nio.file.attribute.BasicFileAttributeView.class).readAttributes();
            BasicFileAttributes itself = sds.getFileAttributeView(Path.of("link"), java.nio.file.attribute.BasicFileAttributeView.class,
                LinkOption.NOFOLLOW_LINKS).readAttributes();
            // (permissions set through the directory: of what the link leads to, or of the link)
            java.nio.file.attribute.PosixFileAttributeView ofTarget = sds.getFileAttributeView(Path.of("link"), java.nio.file.attribute.PosixFileAttributeView.class);
            java.nio.file.attribute.PosixFileAttributeView ofLink = sds.getFileAttributeView(Path.of("link"), java.nio.file.attribute.PosixFileAttributeView.class,
                LinkOption.NOFOLLOW_LINKS);
            StringBuilder sb = new StringBuilder();
            ofTarget.setPermissions(PosixFilePermissions.fromString("rw-------"));
            sb.append(PosixFilePermissions.toString(Files.getPosixFilePermissions(base.resolve("file"))));
            try {
                ofLink.setPermissions(PosixFilePermissions.fromString("r--r-----"));
                sb.append(' ').append(PosixFilePermissions.toString(Files.getPosixFilePermissions(base.resolve("file"))))
                  .append(' ').append(PosixFilePermissions.toString(Files.getPosixFilePermissions(base.resolve("link"), LinkOption.NOFOLLOW_LINKS)));
            } catch (IOException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            return followed.isSymbolicLink() + "" + followed.isRegularFile() + followed.size() + " " + itself.isSymbolicLink()
                + itself.isRegularFile() + itself.size() + " " + sb;
        }
    }

    /** Times at the start of 1970, and before it. */
    public static String epochs(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("epochs" + (a & 15)));
        Path f = Files.writeString(base.resolve("f"), "x");
        java.nio.file.attribute.BasicFileAttributeView view = Files.getFileAttributeView(f, java.nio.file.attribute.BasicFileAttributeView.class);
        FileTime zero = FileTime.fromMillis(0);
        view.setTimes(zero, zero, zero);
        BasicFileAttributes at = view.readAttributes();
        StringBuilder sb = new StringBuilder();
        sb.append(at.lastModifiedTime().toMillis()).append(at.lastAccessTime().toMillis()).append(at.creationTime().toMillis()).append(f.toFile().lastModified());
        Files.writeString(f, "y");
        sb.append(' ').append(f.toFile().setLastModified(0)).append(f.toFile().lastModified()).append(Files.getLastModifiedTime(f).toMillis());
        try (java.nio.file.DirectoryStream<Path> ds = Files.newDirectoryStream(base)) {
            java.nio.file.attribute.BasicFileAttributeView inDir = ((java.nio.file.SecureDirectoryStream<Path>) ds)
                .getFileAttributeView(Path.of("f"), java.nio.file.attribute.BasicFileAttributeView.class);
            inDir.setTimes(FileTime.fromMillis(5000), zero, null);
            sb.append(' ').append(inDir.readAttributes().lastModifiedTime().toMillis()).append(inDir.readAttributes().lastAccessTime().toMillis());
            inDir.setTimes(zero, FileTime.fromMillis(7000), zero);
            sb.append(inDir.readAttributes().lastModifiedTime().toMillis()).append(inDir.readAttributes().lastAccessTime().toMillis())
              .append(inDir.readAttributes().creationTime().toMillis());
            FileTime before = FileTime.fromMillis(-1000L * (1 + ((a >> 2) & 3)));
            switch (a & 3) {
                case 1 -> view.setTimes(before, null, null);
                case 2 -> view.setTimes(null, before, null);
                case 3 -> view.setTimes(null, null, before);
                default -> { }
            }
            if ((a & 3) != 0 && (a & 16) != 0) inDir.setTimes(before, before, null);
        }
        at = view.readAttributes();
        return sb.append(' ').append(at.lastModifiedTime().toMillis()).append(',').append(at.lastAccessTime().toMillis()).append(',')
            .append(at.creationTime().toMillis()).toString();
    }

    /** The time a file was made, when the time of its last modification is set to before
     *  it, and to after it. */
    public static String madeBefore(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("made" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "x");
        java.nio.file.attribute.BasicFileAttributeView view = Files.getFileAttributeView(f, java.nio.file.attribute.BasicFileAttributeView.class);
        StringBuilder sb = new StringBuilder();
        view.setTimes(null, null, FileTime.fromMillis(10000));
        sb.append(view.readAttributes().creationTime().toMillis());
        view.setTimes(FileTime.fromMillis(20000 + (a & 7)), null, null);
        sb.append(' ').append(view.readAttributes().creationTime().toMillis());
        view.setTimes(FileTime.fromMillis(10000), FileTime.fromMillis(3000), null);
        sb.append(' ').append(view.readAttributes().creationTime().toMillis());
        f.toFile().setLastModified(15000);
        sb.append(' ').append(view.readAttributes().creationTime().toMillis());
        boolean earlier = (a & 8) != 0;
        if (earlier) view.setTimes(FileTime.fromMillis(5000), null, null); else f.toFile().setLastModified(6000);
        long made = view.readAttributes().creationTime().toMillis();
        return sb.append(' ').append(made == (earlier ? 5000 : 6000) ? "moved" : made == 10000 ? "kept" : "other")
            .append(view.readAttributes().lastModifiedTime().toMillis()).toString();
    }

    /** A channel sent back to a place: what is read and written from there. */
    public static String rewound(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("rewound" + (a & 7)));
        StringBuilder sb = new StringBuilder();
        try (java.nio.channels.FileChannel ch = java.nio.channels.FileChannel.open(base.resolve("f"), java.nio.file.StandardOpenOption.CREATE,
                java.nio.file.StandardOpenOption.READ, java.nio.file.StandardOpenOption.WRITE)) {
            ch.write(java.nio.ByteBuffer.wrap(("abcdef" + (a & 7)).getBytes()));
            java.nio.ByteBuffer in = java.nio.ByteBuffer.allocate(3);
            sb.append(ch.position()).append(ch.read(in));
            ch.position(0);
            sb.append(' ').append(ch.position()).append(ch.read(in)).append(new String(in.array())).append(ch.position());
            ch.position(0);
            ch.write(java.nio.ByteBuffer.wrap("X".getBytes()));
            ch.position(ch.position() + 1);
            in.clear();
            sb.append(' ').append(ch.read(in)).append(new String(in.array())).append(ch.position());
            ch.position(100);
            in.clear();
            sb.append(' ').append(ch.read(in)).append(ch.size()).append(ch.position());
            ch.position(9);
            ch.write(java.nio.ByteBuffer.wrap("Z".getBytes()));
            sb.append(' ').append(ch.size()).append(ch.position());
            try {
                ch.position(-1);
            } catch (IllegalArgumentException e) {
                sb.append(" negative");
            }
        }
        return sb.append(' ').append(Files.readString(base.resolve("f")).replace('\0', '.')).toString();
    }

    /** A time the program gave a file is the file's until the file changes: by a write at a
     *  position, by a new length, by being emptied when it is opened, by a write through a
     *  stream; reading leaves it. */
    public static String timesKept(int a) throws IOException {
        FileTime old = FileTime.fromMillis(1_000_000_000_000L + 1000L * (a & 1023));
        StringBuilder sb = new StringBuilder();
        for (int how = 0; how < 8; how++) {
            Path p = Files.writeString(Path.of("times" + (a & 7) + "_" + how), "0123456789");
            Files.setLastModifiedTime(p, old);
            switch (how) {
                case 0 -> { try (FileChannel ch = FileChannel.open(p, StandardOpenOption.WRITE)) { ch.write(ByteBuffer.wrap(new byte[] {'x'}), 3); } }
                case 1 -> { try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(p.toFile(), "rw")) { raf.setLength(4); } }
                case 2 -> { try (FileChannel ch = FileChannel.open(p, StandardOpenOption.WRITE, StandardOpenOption.TRUNCATE_EXISTING)) { ch.size(); } }
                case 3 -> { try (java.io.FileOutputStream out = new java.io.FileOutputStream(p.toFile(), true)) { out.write('y'); } }
                case 4 -> Files.readString(p);
                case 5 -> { try (FileChannel ch = FileChannel.open(p, StandardOpenOption.WRITE)) { ch.truncate(2); } }
                case 6 -> { try (FileChannel ch = FileChannel.open(p, StandardOpenOption.WRITE)) { ch.size(); } }
                default -> Files.setPosixFilePermissions(p, PosixFilePermissions.fromString("rw-------"));
            }
            sb.append(Files.getLastModifiedTime(p).equals(old) ? 'k' : 'c');
        }
        return sb.toString();
    }

    /** Locks on parts of a file: those of one JVM may not overlap; a lock is released once. */
    public static String partLocks(int a) throws IOException {
        Path p = Files.writeString(Path.of("locks" + (a & 7)), "0123456789");
        StringBuilder sb = new StringBuilder();
        try (FileChannel one = FileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.WRITE);
             FileChannel two = FileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.WRITE);
             FileChannel readOnly = FileChannel.open(p, StandardOpenOption.READ)) {
            FileLock first = one.lock(0, 4, false);
            sb.append(first.isValid()).append(first.isShared()).append(first.overlaps(3, 2)).append(first.overlaps(4, 2)).append(first.size());
            try {
                two.lock(2, 4, false);
                sb.append(" overlapped");
            } catch (RuntimeException e) {
                sb.append(' ').append(of(e));
            }
            FileLock beside = two.tryLock(4, 4 + (a & 3), true);
            sb.append(' ').append(beside != null && beside.isShared());
            try {
                readOnly.lock(8, 1, false);
                sb.append(" exclusive on read-only");
            } catch (RuntimeException e) {
                sb.append(' ').append(of(e));
            }
            FileLock shared = readOnly.lock(9, 1, true);
            first.release();
            first.release();
            sb.append(' ').append(first.isValid()).append(shared.isValid());
            FileLock again = two.lock(0, 4, false);
            sb.append(again.isValid());
            two.close();
            sb.append(' ').append(again.isValid()).append(beside.isValid());
            try {
                again.release();
                sb.append(" released");
            } catch (IOException e) {
                sb.append(' ').append(of(e));
            }
            try {
                one.lock(-1, 2, false);
            } catch (RuntimeException e) {
                sb.append(' ').append(of(e));
            }
        }
        return sb.toString();
    }

    /** Files opened in ways that are seldom used: made only if not there, removed when
     *  closed, written at the end, emptied; and what does not go together. */
    public static String openings(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("openings" + (a & 7)));
        Path p = base.resolve("f");
        StringBuilder sb = new StringBuilder();
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
            ch.write(ByteBuffer.wrap("first".getBytes()));
        }
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE)) {
            sb.append("made twice");
        } catch (IOException e) {
            sb.append(of(e));
        }
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.APPEND)) {
            ch.position(0);
            ch.write(ByteBuffer.wrap("+more".getBytes()));
            sb.append(' ').append(ch.position());
        }
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.APPEND)) {
            sb.append(" read and append");
        } catch (RuntimeException | IOException e) {
            sb.append(' ').append(of(e));
        }
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.APPEND, StandardOpenOption.TRUNCATE_EXISTING)) {
            sb.append(" append and truncate");
        } catch (RuntimeException | IOException e) {
            sb.append(' ').append(of(e));
        }
        sb.append(' ').append(Files.readString(p));
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.WRITE, StandardOpenOption.TRUNCATE_EXISTING)) {
            sb.append(' ').append(ch.size());
            ch.write(ByteBuffer.wrap(("t" + (a & 7)).getBytes()));
        }
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.TRUNCATE_EXISTING)) {
            sb.append(' ').append(ch.size());
        }
        try (FileChannel ch = FileChannel.open(base.resolve("gone"), StandardOpenOption.CREATE, StandardOpenOption.WRITE, StandardOpenOption.DELETE_ON_CLOSE)) {
            ch.write(ByteBuffer.wrap("x".getBytes()));
            sb.append(' ').append(Files.exists(base.resolve("gone")));
        }
        sb.append(Files.exists(base.resolve("gone")));
        try (FileChannel ch = FileChannel.open(base.resolve("absent"), StandardOpenOption.WRITE)) {
            sb.append(" opened what is not there");
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        try (FileChannel ch = FileChannel.open(base, StandardOpenOption.WRITE)) {
            sb.append(" opened a directory");
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        try (java.io.RandomAccessFile raf = new java.io.RandomAccessFile(new File(base.toFile(), "rws"), "rws")) {
            raf.writeUTF("synced");
            raf.getFD().sync();
            raf.getChannel().force(true);
            sb.append(' ').append(raf.length());
        }
        try {
            new java.io.RandomAccessFile(new File(base.toFile(), "bad"), "w").close();
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            new java.io.RandomAccessFile(new File(base.toFile(), "absent"), "r").close();
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        return sb.toString();
    }
}
