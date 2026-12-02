package feat;

import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;

/**
 * {@code java.io.File} beyond the questions about one file: names taken apart and put
 * together, temporary files, directories made with their parents, files compared and listed
 * with filters, what is there after a part of the work failed.
 */
public class Probe7_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    /** Names taken apart: parents, absolute and canonical forms, what `..` and `.` come to. */
    public static String names(int a) throws IOException {
        String[] given = {"a/b/../c", "./x", "a//b/", "/", "", ".", "..", "a/./b/.", "/a/../../b", "x/", "a/b/c/../../d", "~", " ", "a\\b", "/..", "a/.."};
        File f = new File(given[a & 15]);
        File base = new File("").getAbsoluteFile();
        String abs = f.getAbsolutePath(), canon = f.getCanonicalPath();
        return "[" + f.getPath() + "][" + f.getName() + "][" + f.getParent() + "] " + f.isAbsolute()
            + " " + (abs.startsWith(base.getPath()) ? "~" + abs.substring(base.getPath().length()) : abs)
            + " " + (canon.startsWith(base.getCanonicalPath()) ? "~" + canon.substring(base.getCanonicalPath().length()) : canon)
            + " " + f.toPath().normalize() + " " + new File(f, "child").getPath() + " " + f.equals(new File(f.getPath() + "/")) + f.compareTo(new File("a"));
    }

    /** Directories made with their parents, and what is there when a part cannot be made. */
    public static String parents(int a) throws IOException {
        File base = new File("parents" + (a & 7));
        StringBuilder sb = new StringBuilder();
        sb.append(new File(base, "a/b/c").mkdirs()).append(new File(base, "a/b/c").mkdirs()).append(new File(base, "a/b").mkdir());
        Files.writeString(new File(base, "a/file").toPath(), "f");
        sb.append(' ').append(new File(base, "a/file/under").mkdirs()).append(new File(base, "a/file/under").mkdir())
          .append(new File(base, "x/y").mkdir()).append(new File(base, "x").exists());
        sb.append(' ').append(new File(base, "a/b").delete()).append(new File(base, "a/b/c").delete()).append(new File(base, "a/b").delete())
          .append(new File(base, "a/none").delete());
        String[] all = new File(base, "a").list();
        java.util.Arrays.sort(all);
        String[] filtered = new File(base, "a").list((dir, name) -> name.startsWith("f"));
        File[] files = new File(base, "a").listFiles(File::isFile);
        return sb.append(' ').append(java.util.Arrays.toString(all)).append(java.util.Arrays.toString(filtered)).append(files.length)
            .append(' ').append(new File(base, "a/file").list() == null).append(new File(base, "none").listFiles() == null)
            .append(' ').append(new File(base, "a/file").length()).append(base.length() >= 0).toString();
    }

    /** Temporary files: named as asked, made new, in the directory asked for. */
    public static String temporary(int a) throws IOException {
        File dir = new File("temporary" + (a & 7));
        dir.mkdir();
        File one = File.createTempFile("pre" + (a & 7), ".suf", dir);
        File two = File.createTempFile("pre" + (a & 7), ".suf", dir);
        File none = File.createTempFile("abc", null, dir);
        StringBuilder sb = new StringBuilder();
        sb.append(one.getName().startsWith("pre" + (a & 7))).append(one.getName().endsWith(".suf")).append(one.exists()).append(one.length())
          .append(one.equals(two)).append(none.getName().endsWith(".tmp")).append(one.getParentFile().equals(dir)).append(dir.list().length);
        try {
            File.createTempFile("ab", ".x", dir);
            sb.append(" short");
        } catch (IllegalArgumentException e) {
            sb.append(' ').append(of(e));
        }
        try {
            File.createTempFile("abc", ".x", new File(dir, "none"));
            sb.append(" nowhere");
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        Path p = Files.createTempFile(dir.toPath(), "nio", ".bin");
        Path d = Files.createTempDirectory(dir.toPath(), "dir");
        sb.append(' ').append(p.getFileName().toString().startsWith("nio")).append(Files.size(p)).append(Files.isDirectory(d))
          .append(java.nio.file.attribute.PosixFilePermissions.toString(Files.getPosixFilePermissions(p)))
          .append(java.nio.file.attribute.PosixFilePermissions.toString(Files.getPosixFilePermissions(d)))
          .append(java.nio.file.attribute.PosixFilePermissions.toString(Files.getPosixFilePermissions(one.toPath())));
        return sb.toString();
    }

    /** Whole files read and written at once, and lines. */
    public static String whole(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("whole" + (a & 7)));
        Path p = base.resolve("lines");
        Files.write(p, java.util.List.of("one", "two" + (a & 7), "", "four"));
        Files.writeString(p, "five\r\nsix\rseven", java.nio.file.StandardOpenOption.APPEND);
        StringBuilder sb = new StringBuilder();
        sb.append(Files.readAllLines(p)).append(Files.size(p));
        try (java.util.stream.Stream<String> lines = Files.lines(p)) {
            sb.append(' ').append(lines.filter(s -> !s.isEmpty()).count());
        }
        try (java.io.BufferedReader r = Files.newBufferedReader(p)) {
            sb.append(' ').append(r.readLine()).append(r.skip(3)).append(r.read()).append(r.ready());
        }
        try (java.io.BufferedWriter w = Files.newBufferedWriter(base.resolve("written"), java.nio.file.StandardOpenOption.CREATE_NEW)) {
            w.write("w" + (a & 7));
            w.newLine();
        }
        sb.append(' ').append(Files.readString(base.resolve("written")).length()).append(Files.mismatch(p, base.resolve("written")))
          .append(Files.mismatch(p, p)).append(Files.isSameFile(p, base.resolve("./lines")));
        try {
            Files.readString(base);
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try {
            Files.write(base.resolve("none/x"), new byte[] {1});
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        Files.write(base.resolve("bad"), new byte[] {(byte) 0xC3, (byte) 0x28});
        try {
            Files.readString(base.resolve("bad"));
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        return sb.append(' ').append(Files.readAllBytes(base.resolve("bad")).length).append(Files.probeContentType(p) == null ? "none" : "typed").toString();
    }
}
