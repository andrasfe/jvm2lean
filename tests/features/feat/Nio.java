package feat;

import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.ByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.charset.StandardCharsets;
import java.nio.file.DirectoryNotEmptyException;
import java.nio.file.FileAlreadyExistsException;
import java.nio.file.Files;
import java.nio.file.NoSuchFileException;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.stream.Stream;

/** Files through java.nio.file and file channels. */
public class Nio {
    public static String paths(int a) {
        Path p = Path.of("n" + (a & 3), "sub", "..", "f.txt");
        return p + "|" + p.getFileName() + "|" + p.getParent() + "|" + p.normalize() + "|" + p.getNameCount() + "|"
            + p.isAbsolute() + p.toAbsolutePath().isAbsolute() + "|" + p.resolveSibling("g").getFileName() + "|"
            + Path.of("/a/b").relativize(Path.of("/a/c/d")) + "|" + p.startsWith("n" + (a & 3));
    }

    public static String strings(int a, String s) throws IOException {
        Path p = Path.of("w.txt");
        Files.writeString(p, s + " " + a);
        Files.writeString(p, "\nmore é", StandardOpenOption.APPEND);
        return Files.readString(p) + "|" + Files.size(p) + "|" + Files.exists(p) + Files.isRegularFile(p) + Files.isDirectory(p);
    }

    public static String bytes(int a) throws IOException {
        Path p = Path.of("b.bin");
        Files.write(p, new byte[] {1, 2, (byte) a, -1});
        byte[] back = Files.readAllBytes(p);
        Files.write(p, new byte[] {9}, StandardOpenOption.APPEND);
        return Arrays.toString(back) + Files.size(p) + Arrays.toString(Files.readAllBytes(p));
    }

    public static String lines(int a) throws IOException {
        Path d = Files.createDirectories(Path.of("d/e"));
        Path f = d.resolve("f.txt");
        Files.write(f, List.of("x", "y" + a, ""));
        List<String> all = Files.readAllLines(f);
        try (Stream<String> s = Files.lines(f)) {
            return all + "|" + s.filter(l -> !l.isEmpty()).count() + "|" + Files.isDirectory(d) + Files.exists(Path.of("d/e/g"));
        }
    }

    public static String createDelete(int a) throws IOException {
        StringBuilder sb = new StringBuilder();
        Path f = Path.of("c" + (a & 1) + ".txt");
        Files.createFile(f);
        try {
            Files.createFile(f);
        } catch (FileAlreadyExistsException e) {
            sb.append("exists:").append(e.getMessage());
        }
        Files.delete(f);
        sb.append('|').append(Files.exists(f)).append(Files.deleteIfExists(f));
        try {
            Files.delete(f);
        } catch (NoSuchFileException e) {
            sb.append("|gone:").append(e.getMessage());
        }
        Path d = Files.createDirectory(Path.of("dir"));
        Files.writeString(d.resolve("in.txt"), "x");
        try {
            Files.delete(d);
        } catch (DirectoryNotEmptyException e) {
            sb.append("|full:").append(e.getMessage());
        }
        try {
            Files.createDirectory(Path.of("no/such/parent"));
        } catch (NoSuchFileException e) {
            sb.append("|parent:").append(e.getMessage());
        }
        try {
            Files.readString(Path.of("absent.txt"));
        } catch (NoSuchFileException e) {
            sb.append("|read:").append(e.getMessage());
        }
        return sb.toString();
    }

    public static String listing(int a) throws IOException {
        Files.createDirectories(Path.of("t/u"));
        for (int i = 0; i < (a & 3) + 1; i++) Files.writeString(Path.of("t/f" + i), "" + i);
        List<String> names = new ArrayList<>();
        try (Stream<Path> s = Files.list(Path.of("t"))) {
            s.forEach(p -> names.add(p.getFileName().toString()));
        }
        names.sort(null);
        List<String> walked = new ArrayList<>();
        try (Stream<Path> s = Files.walk(Path.of("t"))) {
            s.forEach(p -> walked.add(p.toString()));
        }
        walked.sort(null);
        return names + "|" + walked;
    }

    public static String copyMove(int a) throws IOException {
        Path src = Path.of("src.txt");
        Files.writeString(src, "payload " + a);
        Path dst = Files.copy(src, Path.of("dst.txt"));
        StringBuilder sb = new StringBuilder(Files.readString(dst));
        try {
            Files.copy(src, dst);
        } catch (FileAlreadyExistsException e) {
            sb.append("|exists");
        }
        Files.writeString(src, "new");
        Files.copy(src, dst, StandardCopyOption.REPLACE_EXISTING);
        Path moved = Files.move(dst, Path.of("moved.txt"));
        sb.append('|').append(Files.readString(moved)).append(Files.exists(dst)).append(Files.exists(src));
        return sb.toString();
    }

    public static String streams(int a) throws IOException {
        Path p = Path.of("s.txt");
        try (BufferedWriter w = Files.newBufferedWriter(p)) {
            w.write("first\n");
            w.write("second " + a);
        }
        StringBuilder sb = new StringBuilder();
        try (BufferedReader r = Files.newBufferedReader(p)) {
            String l;
            while ((l = r.readLine()) != null) sb.append(l).append('|');
        }
        try (OutputStream out = Files.newOutputStream(p, StandardOpenOption.APPEND)) {
            out.write('!');
        }
        try (InputStream in = Files.newInputStream(p)) {
            sb.append(in.readAllBytes().length);
        }
        return sb.toString();
    }

    public static String channel(int a) throws IOException {
        Path p = Path.of("ch.bin");
        StringBuilder sb = new StringBuilder();
        try (FileChannel ch = FileChannel.open(p, StandardOpenOption.CREATE, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            ByteBuffer b = ByteBuffer.allocate(16);
            b.putInt(a).putLong(123456789L * a).flip();
            sb.append(ch.write(b)).append('/').append(ch.position()).append('/').append(ch.size());
            ch.position(2);
            ch.write(ByteBuffer.wrap("ab".getBytes(StandardCharsets.US_ASCII)));
            ByteBuffer r = ByteBuffer.allocateDirect(8);
            sb.append('/').append(ch.read(r, 0)).append('/').append(r.flip().getInt()).append('/').append(ch.position());
            ch.truncate(5);
            sb.append('/').append(ch.size()).append('/').append(ch.read(ByteBuffer.allocate(4), 5));
        }
        return sb + "|" + Files.size(p);
    }

    public static String attributes(int a) throws IOException {
        Path p = Path.of("at.txt");
        Files.writeString(p, "12345");
        var attrs = Files.readAttributes(p, java.nio.file.attribute.BasicFileAttributes.class);
        return attrs.size() + "|" + attrs.isRegularFile() + attrs.isDirectory() + attrs.isSymbolicLink() + attrs.isOther() + "|"
            + Files.isReadable(p) + Files.isWritable(p) + "|" + Files.isSameFile(p, Path.of("./at.txt")) + "|"
            + p.toRealPath().getFileName() + "|" + Files.notExists(Path.of("zz")) + Files.isHidden(Path.of(".hidden"));
    }
}
