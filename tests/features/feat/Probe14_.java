package feat;

import java.io.IOException;
import java.nio.file.AtomicMoveNotSupportedException;
import java.nio.file.FileSystemLoopException;
import java.nio.file.FileSystems;
import java.nio.file.FileVisitOption;
import java.nio.file.FileVisitResult;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.nio.file.PathMatcher;
import java.nio.file.SimpleFileVisitor;
import java.nio.file.StandardCopyOption;
import java.nio.file.attribute.BasicFileAttributes;
import java.util.EnumSet;
import java.util.Map;
import java.util.TreeMap;
import java.util.TreeSet;

/**
 * The file system asked in the less usual ways: attributes by name, trees walked through
 * links that lead back, moves that must be one step, names matched by patterns.
 */
public class Probe14_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    /** Attributes by name: which there are, of which view, and names that are none. */
    public static String byName(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("byname" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "12345" + (a & 7));
        Files.createSymbolicLink(base.resolve("l"), Path.of("f"));
        StringBuilder sb = new StringBuilder();
        String[] asked = {"*", "size,isDirectory", "basic:isRegularFile,isOther,isSymbolicLink", "posix:permissions", "unix:nlink,mode", "posix:*", "unix:*",
                          "size,size", "owner:owner", "dos:hidden", "nothing", "basic:nothing", "other:size", "", "basic:", ":size", "size,", "user:x"};
        for (String what : asked) {
            try {
                Map<String, Object> got = new TreeMap<>(Files.readAttributes(f, what));
                sb.append(got.keySet());
                if (got.containsKey("size")) sb.append(got.get("size"));
                if (got.containsKey("nlink")) sb.append(got.get("nlink")).append(((Integer) got.get("mode")) >= 0);
                if (got.containsKey("isRegularFile")) sb.append(got.get("isRegularFile")).append(got.get("isOther"));
            } catch (RuntimeException | IOException e) {
                sb.append(of(e));
            }
            sb.append(';');
        }
        sb.append(Files.getAttribute(f, "size")).append(Files.getAttribute(base.resolve("l"), "isSymbolicLink"))
          .append(Files.getAttribute(base.resolve("l"), "isSymbolicLink", LinkOption.NOFOLLOW_LINKS)).append(Files.getAttribute(base, "basic:isDirectory"));
        try {
            Files.getAttribute(f, "size,isDirectory");
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            Files.getAttribute(f, "*");
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            Files.setAttribute(f, "size", 3L);
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            Files.setAttribute(f, "lastModifiedTime", 3L);
        } catch (RuntimeException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        Files.setAttribute(f, "posix:permissions", java.nio.file.attribute.PosixFilePermissions.fromString("r--------"));
        Files.setAttribute(f, "basic:lastModifiedTime", java.nio.file.attribute.FileTime.fromMillis(86400000L * (1 + (a & 7))));
        sb.append(' ').append(Files.getAttribute(f, "posix:permissions")).append(Files.getAttribute(f, "lastModifiedTime"))
          .append(Files.getFileStore(f).supportsFileAttributeView("posix")).append(Files.getFileStore(f).supportsFileAttributeView("dos"))
          .append(Files.getFileStore(f).supportsFileAttributeView(java.nio.file.attribute.UserDefinedFileAttributeView.class))
          .append(new TreeSet<>(FileSystems.getDefault().supportedFileAttributeViews()));
        return sb.toString();
    }

    /** A tree walked: in order, with links, through a link that leads back up, with a visitor
     *  that skips and stops. */
    public static String walked(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("walked" + (a & 7)));
        Files.createDirectories(base.resolve("a/b"));
        Files.writeString(base.resolve("a/b/deep"), "d");
        Files.writeString(base.resolve("a/top"), "t");
        Files.createDirectory(base.resolve("c"));
        Files.createSymbolicLink(base.resolve("c/up"), Path.of(".."));
        Files.createSymbolicLink(base.resolve("c/toA"), Path.of("../a"));
        Files.createSymbolicLink(base.resolve("c/nowhere"), Path.of("none"));
        StringBuilder sb = new StringBuilder();
        TreeSet<String> plain = new TreeSet<>(), followed = new TreeSet<>();
        try (var s = Files.walk(base)) {
            s.forEach(p -> plain.add(base.relativize(p).toString()));
        }
        sb.append(plain);
        try (var s = Files.walk(base, FileVisitOption.FOLLOW_LINKS)) {
            s.forEach(p -> followed.add(base.relativize(p).toString()));
            sb.append(followed);
        } catch (java.io.UncheckedIOException e) {
            sb.append(' ').append(e.getCause().getClass().getSimpleName()).append(base.relativize(Path.of(((FileSystemLoopException) e.getCause()).getFile())));
        }
        TreeSet<String> events = new TreeSet<>();
        Files.walkFileTree(base, EnumSet.of(FileVisitOption.FOLLOW_LINKS), 4, new SimpleFileVisitor<Path>() {
            @Override public FileVisitResult preVisitDirectory(Path dir, BasicFileAttributes attrs) {
                events.add("pre " + base.relativize(dir));
                return dir.endsWith("b") ? FileVisitResult.SKIP_SUBTREE : FileVisitResult.CONTINUE;
            }
            @Override public FileVisitResult visitFile(Path file, BasicFileAttributes attrs) {
                events.add("file " + base.relativize(file) + (attrs.isSymbolicLink() ? "@" : "") + (attrs.isDirectory() ? "/" : ""));
                return FileVisitResult.CONTINUE;
            }
            @Override public FileVisitResult visitFileFailed(Path file, IOException e) {
                events.add("failed " + base.relativize(file) + " " + e.getClass().getSimpleName());
                return FileVisitResult.CONTINUE;
            }
            @Override public FileVisitResult postVisitDirectory(Path dir, IOException e) {
                events.add("post " + base.relativize(dir) + (e == null ? "" : " " + e.getClass().getSimpleName()));
                return FileVisitResult.CONTINUE;
            }
        });
        sb.append(' ').append(events);
        int[] count = {0};
        Files.walkFileTree(base, new SimpleFileVisitor<Path>() {
            @Override public FileVisitResult visitFile(Path file, BasicFileAttributes attrs) {
                count[0]++;
                return count[0] == 2 ? FileVisitResult.TERMINATE : FileVisitResult.CONTINUE;
            }
        });
        sb.append(' ').append(count[0]);
        try (var s = Files.find(base, 1, (p, at) -> at.isDirectory())) {
            sb.append(' ').append(s.count());
        }
        try (var s = Files.walk(base, 0)) {
            sb.append(s.count());
        }
        try {
            Files.walk(base, -1);
        } catch (IllegalArgumentException e) {
            sb.append(" negative");
        }
        try (var s = Files.walk(base.resolve("none"))) {
            sb.append(s.count());
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        return sb.toString();
    }

    /** Moves that must be one step, onto what is there, of directories that are not empty. */
    public static String moves(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("moves" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "f" + (a & 7)), g = Files.writeString(base.resolve("g"), "g");
        Path d = Files.createDirectory(base.resolve("d")), e = Files.createDirectory(base.resolve("e"));
        Files.writeString(e.resolve("in"), "in");
        StringBuilder sb = new StringBuilder();
        Object[][] tries = {{f, g, new StandardCopyOption[] {StandardCopyOption.ATOMIC_MOVE}}, {g, d, new StandardCopyOption[] {StandardCopyOption.ATOMIC_MOVE}},
            {d, g, new StandardCopyOption[] {StandardCopyOption.ATOMIC_MOVE}}, {d, e, new StandardCopyOption[] {StandardCopyOption.ATOMIC_MOVE}},
            {e, d, new StandardCopyOption[] {StandardCopyOption.ATOMIC_MOVE}}, {d, base.resolve("d2"), new StandardCopyOption[] {}},
            {base.resolve("d2"), base.resolve("d2"), new StandardCopyOption[] {}}, {base.resolve("d2"), base.resolve("d2/inside"), new StandardCopyOption[] {}},
            {base.resolve("none"), base.resolve("x"), new StandardCopyOption[] {StandardCopyOption.ATOMIC_MOVE}},
            {g, base.resolve("d2/in"), new StandardCopyOption[] {StandardCopyOption.REPLACE_EXISTING}},
            {base.resolve("d2"), base.resolve("d3"), new StandardCopyOption[] {StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING}},
            {base.resolve("d3"), base.resolve("d4"), new StandardCopyOption[] {StandardCopyOption.COPY_ATTRIBUTES}}};
        for (Object[] t : tries) {
            try {
                Files.move((Path) t[0], (Path) t[1], (StandardCopyOption[]) t[2]);
                sb.append("moved;");
            } catch (AtomicMoveNotSupportedException x) {
                sb.append("notAtomic;");
            } catch (IOException | RuntimeException x) {
                sb.append(x.getClass().getSimpleName()).append(';');
            }
        }
        TreeSet<String> left = new TreeSet<>();
        try (var s = Files.walk(base)) {
            s.forEach(p -> left.add(base.relativize(p).toString()));
        }
        return sb.append(left).toString();
    }

    /** Names matched by patterns of the two kinds. */
    public static String matched(int a) {
        String[] patterns = {"glob:*.java", "glob:**/*.java", "glob:*.{java,class}", "glob:???", "glob:[a-c]*", "glob:[!a-c]*", "glob:a\\*b", "glob:**", "glob:*",
                             "regex:.*\\.java", "regex:[a-c]+", "glob:{a,b}/*", "glob:/**", "glob:a/**/d", "glob:", "glob:a?c"};
        String[] names = {"A.java", "src/A.java", "a.class", "abc", "a*b", "a/b", "/abs/x.java", "a/b/c/d", "", "a/c", "aXc", ".java"};
        StringBuilder sb = new StringBuilder();
        PathMatcher m = FileSystems.getDefault().getPathMatcher(patterns[a & 15]);
        for (String n : names) sb.append(m.matches(Path.of(n)) ? '1' : '0');
        for (String bad : new String[] {"glob:[a", "glob:{a", "glob:{a,{b}}", "regex:(", "other:x", "noColon", "glob:a\\", "GLOB:*.x", "glob:[a-]", "glob:[z-a]"}) {
            try {
                FileSystems.getDefault().getPathMatcher(bad);
                sb.append(" ok");
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
        }
        return sb.toString();
    }
}
