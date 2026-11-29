package feat;

import java.io.BufferedReader;
import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.EOFException;
import java.io.IOException;
import java.io.LineNumberReader;
import java.io.PipedInputStream;
import java.io.PipedOutputStream;
import java.io.PrintStream;
import java.io.PushbackReader;
import java.io.RandomAccessFile;
import java.io.SequenceInputStream;
import java.io.StreamTokenizer;
import java.io.StringReader;
import java.nio.ByteBuffer;
import java.nio.channels.AsynchronousFileChannel;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.channels.OverlappingFileLockException;
import java.nio.file.FileVisitResult;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.SimpleFileVisitor;
import java.nio.file.StandardOpenOption;
import java.nio.file.StandardWatchEventKinds;
import java.nio.file.WatchKey;
import java.nio.file.WatchService;
import java.nio.file.attribute.BasicFileAttributes;
import java.nio.file.attribute.PosixFilePermission;
import java.nio.file.attribute.PosixFilePermissions;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import java.util.concurrent.TimeUnit;

/** More of java.io and java.nio.file: streams of data and tokens, pipes between threads, files
 *  read at any place, locks, attributes, a walk, a watch. */
public class Io2_ {
    /** Values written in the JVM's formats and read back. */
    public static String data(int a, long b, double c, String s) throws IOException {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (DataOutputStream out = new DataOutputStream(bytes)) {
            out.writeInt(a); out.writeLong(b); out.writeDouble(c); out.writeUTF(s + "é€\u0000"); out.writeShort(a); out.writeChar(a); out.writeBoolean(a > 0); out.writeFloat((float) c); out.writeBytes("xy");
        }
        DataInputStream in = new DataInputStream(new ByteArrayInputStream(bytes.toByteArray()));
        String r = in.readInt() + " " + in.readLong() + " " + in.readDouble() + " " + in.readUTF().length() + " " + in.readShort() + " " + (int) in.readChar() + " " + in.readBoolean() + " " + in.readFloat() + " " + in.readUnsignedByte() + " " + in.skipBytes(5);
        try { in.readInt(); } catch (EOFException e) { r += " eof"; }
        return r + " " + bytes.size();
    }

    /** A text cut into tokens, with line numbers and a character put back. */
    public static String tokens(int k) throws IOException {
        String[] texts = {"x = 3.5 * (y + 12) // comment\nname \"quoted \\n text\" 'c' /* block */ end", "a,b;c\n\n1e3 -7 0x1F .5", "", "word1 word2\tword3\r\nline2"};
        String t = texts[Math.floorMod(k, texts.length)];
        StreamTokenizer st = new StreamTokenizer(new StringReader(t));
        st.slashSlashComments(true);
        st.slashStarComments(true);
        st.eolIsSignificant((k & 4) != 0);
        StringBuilder sb = new StringBuilder();
        while (st.nextToken() != StreamTokenizer.TT_EOF) {
            sb.append(st.ttype == StreamTokenizer.TT_NUMBER ? "N" + st.nval : st.ttype == StreamTokenizer.TT_WORD ? "W" + st.sval : st.ttype == StreamTokenizer.TT_EOL ? "EOL" : st.sval != null ? "S" + st.sval : "C" + (char) st.ttype).append('@').append(st.lineno()).append(' ');
        }
        LineNumberReader ln = new LineNumberReader(new StringReader(t));
        int lines = 0;
        while (ln.readLine() != null) lines = ln.getLineNumber();
        PushbackReader pb = new PushbackReader(new StringReader(t + "z"), 2);
        int first = pb.read();
        pb.unread('!');
        pb.unread(first);
        return sb + "| " + lines + " " + (char) pb.read() + (char) pb.read() + " " + new java.util.Scanner(t).useDelimiter("[\\s,;]+").tokens().count();
    }

    /** A pipe between two threads. */
    public static String pipe(int k) throws Exception {
        PipedOutputStream out = new PipedOutputStream();
        PipedInputStream in = new PipedInputStream(out, 16);
        int n = 100 + Math.floorMod(k, 400);
        Thread w = new Thread(() -> {
            try (PrintStream p = new PrintStream(out)) {
                for (int i = 0; i < n; i++) p.println("line " + (i * k));
            }
        });
        w.start();
        long sum = 0;
        int lines = 0;
        try (BufferedReader r = new BufferedReader(new java.io.InputStreamReader(in))) {
            for (String l; (l = r.readLine()) != null; lines++) sum += l.length();
        }
        w.join();
        SequenceInputStream seq = new SequenceInputStream(new ByteArrayInputStream("ab".getBytes()), new ByteArrayInputStream("cd".getBytes()));
        return lines + " " + sum + " " + new String(seq.readAllBytes());
    }

    /** A file read and written at any place. */
    public static String random(int k, long v) throws IOException {
        Path p = Files.createTempFile("jvm2lean", ".bin");
        try (RandomAccessFile f = new RandomAccessFile(p.toFile(), "rw")) {
            f.setLength(64);
            f.seek(40);
            f.writeLong(v);
            f.seek(8 + Math.floorMod(k, 16));
            f.writeUTF("k" + k);
            f.seek(40);
            long back = f.readLong();
            f.seek(100);
            f.write(7);
            long len = f.length();
            f.seek(63);
            int zero = f.read();
            f.setLength(50);
            f.seek(49);
            return back + " " + len + " " + zero + " " + f.read() + " " + f.read() + " " + f.getFilePointer() + " " + f.getChannel().size();
        } finally {
            Files.delete(p);
        }
    }

    /** Locks on a file: within one JVM, two that overlap are refused. */
    public static String locks(int k) throws IOException {
        Path p = Files.createTempFile("jvm2lean", ".lock");
        try (FileChannel a = FileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.WRITE); FileChannel b = FileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            FileLock whole = a.lock(0, 10 + (k & 7), false);
            String second;
            try { FileLock l = b.tryLock(5, 10, false); second = l == null ? "null" : "locked"; } catch (OverlappingFileLockException e) { second = "overlap"; }
            FileLock apart = b.tryLock(100, 10, true);
            String r = whole.isValid() + " " + whole.isShared() + " " + whole.size() + " " + second + " " + (apart != null && apart.isShared()) + " " + whole.overlaps(5, 1) + " " + whole.overlaps(50, 1);
            whole.release();
            return r + " " + whole.isValid() + " " + (b.tryLock(0, 5, false) != null);
        } finally {
            Files.delete(p);
        }
    }

    /** A file read and written without waiting. */
    public static String async(int k) throws Exception {
        Path p = Files.createTempFile("jvm2lean", ".async");
        try (AsynchronousFileChannel c = AsynchronousFileChannel.open(p, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            byte[] msg = ("asynchronous " + k).getBytes();
            int wrote = c.write(ByteBuffer.wrap(msg), 10).get(10, TimeUnit.SECONDS);
            ByteBuffer back = ByteBuffer.allocate(64);
            int read = c.read(back, 0).get(10, TimeUnit.SECONDS);
            return wrote + " " + read + " " + c.size() + " " + new String(back.array(), 10, msg.length) + " " + back.get(0);
        } finally {
            Files.delete(p);
        }
    }

    /** What the file system says of a file. */
    public static String attributes(int k) throws IOException {
        Path dir = Files.createTempDirectory("jvm2lean");
        Path f = dir.resolve("file.txt");
        Files.writeString(f, "x".repeat(Math.floorMod(k, 100)));
        try {
            Set<PosixFilePermission> perms = PosixFilePermissions.fromString(new String[] {"rw-r--r--", "rwx------", "r--r-----", "rw-rw-rw-"}[Math.floorMod(k, 4)]);
            Files.setPosixFilePermissions(f, perms);
            BasicFileAttributes a = Files.readAttributes(f, BasicFileAttributes.class);
            Path link = dir.resolve("link");
            Files.createSymbolicLink(link, f.getFileName());
            String r = a.size() + " " + a.isRegularFile() + a.isDirectory() + a.isSymbolicLink() + " " + PosixFilePermissions.toString(Files.getPosixFilePermissions(f)) + " " + Files.isExecutable(f) + " " + Files.isWritable(f)
                + " " + Files.getAttribute(f, "unix:mode") + " " + Files.isSymbolicLink(link) + " " + Files.readSymbolicLink(link) + " " + Files.size(link) + " " + Files.isSameFile(link, f)
                + " " + (a.lastModifiedTime().toMillis() > 0) + " " + Files.getAttribute(dir, "basic:isDirectory") + " " + Files.probeContentType(f);
            Files.delete(link);
            return r;
        } finally {
            Files.delete(f);
            Files.delete(dir);
        }
    }

    /** Where a file is kept and whose it is: the environment's, said to be sensible. */
    public static String stores(int k) throws IOException {
        Path f = Files.createTempFile("jvm2lean", ".store");
        try {
            java.nio.file.FileStore s = Files.getFileStore(f);
            return (s.getTotalSpace() > 0) + " " + (s.getUsableSpace() <= s.getTotalSpace()) + " " + !s.name().isEmpty() + " " + !s.type().isEmpty() + " " + s.isReadOnly()
                + " " + !Files.getOwner(f).getName().isEmpty() + " " + (f.toFile().getTotalSpace() > 0) + " " + (f.toFile().getFreeSpace() >= f.toFile().getUsableSpace() - k * 0L);
        } finally {
            Files.delete(f);
        }
    }

    /** A tree of directories walked in order. */
    public static String walk(int k) throws IOException {
        Path root = Files.createTempDirectory("jvm2lean");
        List<String> made = new ArrayList<>();
        for (int i = 0; i < 3 + Math.floorMod(k, 4); i++) {
            Path d = root.resolve("d" + (i % 2)).resolve("e" + (i % 3));
            Files.createDirectories(d);
            Files.writeString(d.resolve("f" + i + ".txt"), "content " + i);
            made.add("f" + i);
        }
        TreeSet<String> seen = new TreeSet<>();
        long[] bytes = {0};
        Files.walkFileTree(root, new SimpleFileVisitor<>() {
            @Override public FileVisitResult visitFile(Path file, BasicFileAttributes attrs) throws IOException { seen.add(root.relativize(file).toString()); bytes[0] += attrs.size(); Files.delete(file); return FileVisitResult.CONTINUE; }
            @Override public FileVisitResult postVisitDirectory(Path dir, IOException e) throws IOException { Files.delete(dir); return FileVisitResult.CONTINUE; }
        });
        return seen + " " + bytes[0] + " " + Files.exists(root) + " " + made.size();
    }

    /** Files whose names are not ASCII: the names come back from the directory as they were given. */
    public static String names(int k) throws IOException {
        String[] names = {"caf\u00e9.txt", "\u20ac uro", "\u65e5\u672c\u8a9e", "\ud83d\ude00.bin", "plain", "\u00df\u0142\u03a9", "a\u0800b\uffeec"};
        Path dir = Files.createTempDirectory("jvm2lean");
        TreeSet<String> made = new TreeSet<>();
        for (int i = 0; i < 3; i++) {
            String n = names[Math.floorMod(k + i * 2, names.length)];
            Files.writeString(dir.resolve(n), n);
            made.add(n);
        }
        TreeSet<String> listed = new TreeSet<>();
        StringBuilder sb = new StringBuilder();
        try (java.util.stream.Stream<Path> st = Files.list(dir)) {
            for (Path p : (Iterable<Path>) st::iterator) {
                String n = p.getFileName().toString();
                listed.add(n);
                n.chars().forEach(c -> sb.append(Integer.toHexString(c)).append('.'));
                sb.append(Files.readString(p).equals(n)).append(' ');
                Files.delete(p);
            }
        }
        Files.delete(dir);
        return listed.equals(made) + " " + listed.size() + " " + listed.stream().mapToInt(String::length).sum() + " " + (sb.length() > 0);
    }

    /** A watch on a directory: the file made in it is reported. */
    public static String watch(int k) throws Exception {
        Path dir = Files.createTempDirectory("jvm2lean");
        try (WatchService w = dir.getFileSystem().newWatchService()) {
            WatchKey key = dir.register(w, StandardWatchEventKinds.ENTRY_CREATE);
            Path f = dir.resolve("made" + (k & 3));
            Files.writeString(f, "x");
            WatchKey got = w.poll(30, TimeUnit.SECONDS);
            String r = got == null ? "nothing" : (got == key) + " " + got.pollEvents().stream().map(e -> e.kind().name() + ":" + e.context()).toList() + " " + got.reset();
            Files.delete(f);
            return r + " " + key.isValid();
        } finally {
            Files.delete(dir);
        }
    }
}
