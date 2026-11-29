package feat;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.PrintStream;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.TreeSet;
import java.util.jar.Attributes;
import java.util.jar.JarEntry;
import java.util.jar.JarFile;
import java.util.jar.JarInputStream;
import java.util.jar.JarOutputStream;
import java.util.jar.Manifest;
import java.util.spi.ToolProvider;

/** The tools of the JDK that are libraries too: the jar tool by its name (java.util.spi.ToolProvider),
 *  and jar files written and read with java.util.jar. */
public class Tools_ {
    private static Path dir(int a) throws IOException {
        Path d = Files.createTempDirectory("jvm2lean");
        Files.writeString(d.resolve("one.txt"), "first " + a + "\n");
        Files.createDirectory(d.resolve("sub"));
        Files.writeString(d.resolve("sub/two.txt"), "second\n".repeat(1 + (a & 7)));
        return d;
    }

    private static void wipe(Path d) throws IOException {
        try (var st = Files.walk(d)) {
            for (Path p : st.sorted(java.util.Comparator.reverseOrder()).toList()) Files.delete(p);
        }
    }

    /** Which tools there are by name. */
    public static String providers() {
        StringBuilder sb = new StringBuilder();
        for (String n : new String[] {"jar", "javac", "javadoc", "jlink", "jmod", "jdeps", "javap", "nonesuch"}) {
            sb.append(n).append('=').append(ToolProvider.findFirst(n).map(t -> t.name()).orElse("none")).append(' ');
        }
        return sb.toString().trim();
    }

    /** `jar --create`, `--list` and `--extract` of two files. */
    public static String jarTool(int a) throws IOException {
        Path d = dir(a);
        try {
            ToolProvider jar = ToolProvider.findFirst("jar").orElseThrow();
            StringWriter out = new StringWriter(), err = new StringWriter();
            int made = jar.run(new PrintWriter(out), new PrintWriter(err), "--create", "--file", d.resolve("x.jar").toString(), "--main-class", "p.Main" + (a & 3),
                "-C", d.toString(), "one.txt", "-C", d.toString(), "sub");
            int listed = jar.run(new PrintWriter(out), new PrintWriter(err), "--list", "--file", d.resolve("x.jar").toString());
            String names = out.toString().replace("\r", "").replace('\n', ',');
            String main;
            try (JarFile f = new JarFile(d.resolve("x.jar").toFile())) {
                main = f.getManifest().getMainAttributes().getValue(Attributes.Name.MAIN_CLASS) + " " + f.getManifest().getMainAttributes().getValue("Created-By").startsWith(System.getProperty("java.version"))
                    + " " + new String(f.getInputStream(f.getEntry("sub/two.txt")).readAllBytes(), StandardCharsets.UTF_8).length() + " " + f.size();
            }
            int bad = jar.run(new PrintWriter(out), new PrintWriter(err), "--list", "--file", d.resolve("none.jar").toString());
            return made + " " + listed + " " + names + " " + main + " " + bad + " " + (err.toString().length() > 0);
        } finally {
            wipe(d);
        }
    }

    /** A jar written and read with java.util.jar: the manifest first, entries with attributes. */
    public static String jarStreams(int a) throws IOException {
        Manifest m = new Manifest();
        m.getMainAttributes().put(Attributes.Name.MANIFEST_VERSION, "1.0");
        m.getMainAttributes().putValue("Built-For", "test " + a);
        Attributes per = new Attributes();
        per.putValue("Kind", "text");
        m.getEntries().put("a/b.txt", per);
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (JarOutputStream out = new JarOutputStream(bytes, m)) {
            JarEntry e = new JarEntry("a/b.txt");
            e.setTime(315532800000L + 86400000L * (a & 1023));
            out.putNextEntry(e);
            out.write(("contents " + a).repeat(3).getBytes(StandardCharsets.UTF_8));
            out.closeEntry();
            out.putNextEntry(new JarEntry("empty/"));
            out.closeEntry();
        }
        StringBuilder sb = new StringBuilder();
        try (JarInputStream in = new JarInputStream(new java.io.ByteArrayInputStream(bytes.toByteArray()))) {
            sb.append(in.getManifest().getMainAttributes().getValue("Built-For")).append(' ').append(new TreeSet<>(in.getManifest().getEntries().keySet()));
            for (JarEntry e; (e = in.getNextJarEntry()) != null; ) {
                sb.append(' ').append(e.getName()).append(':').append(e.isDirectory()).append(':').append(new String(in.readAllBytes(), StandardCharsets.UTF_8))
                    .append(':').append(e.getAttributes() == null ? "-" : e.getAttributes().getValue("Kind"));
            }
        }
        ByteArrayOutputStream text = new ByteArrayOutputStream();
        m.write(text);
        return sb + " " + text.toString(StandardCharsets.UTF_8).replace("\r\n", "/");
    }

    /** What a tool writes to the streams it is given, when the arguments are wrong. */
    public static String usage(int a) {
        ToolProvider jar = ToolProvider.findFirst("jar").orElseThrow();
        ByteArrayOutputStream out = new ByteArrayOutputStream(), err = new ByteArrayOutputStream();
        int r = jar.run(new PrintStream(out), new PrintStream(err), "--no-such-option" + (a & 3));
        int v = jar.run(new PrintStream(out), new PrintStream(err), "--version");
        return r + " " + v + " " + out.toString().trim().startsWith("jar ") + " " + (err.size() > 0);
    }
}
