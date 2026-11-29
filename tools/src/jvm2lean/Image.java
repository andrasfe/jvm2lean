package jvm2lean;

import java.lang.module.ModuleDescriptor;
import java.lang.module.ModuleFinder;
import java.lang.module.ModuleReference;
import java.net.URI;
import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;

/**
 * What the pinned JDK's run-time image contains besides bytecode: the resources of its modules
 * (by name; a class loader finds them there) and which classes its modules provide as
 * implementations of services ({@code provides ... with ...} in the module declarations).
 *
 * TRUSTED like the transcriber: read from the image of the JDK that runs the tools, which the
 * pipeline pins.
 */
public final class Image {
    private Image() {}

    private static List<String[]> resources;
    private static Map<String, List<String>> providers;

    /** {module name, resource name} of every entry of the image that is not a class file, in a fixed order. */
    public static synchronized List<String[]> resources() {
        if (resources == null) {
            List<String[]> out = new ArrayList<>();
            try {
                FileSystem fs = FileSystems.getFileSystem(URI.create("jrt:/"));
                List<Path> mods = new ArrayList<>();
                try (var s = Files.list(fs.getPath("/modules"))) {
                    s.forEach(mods::add);
                }
                mods.sort(null);
                for (Path m : mods) {
                    List<Path> files = new ArrayList<>();
                    try (var w = Files.walk(m)) {
                        w.filter(p -> !Files.isDirectory(p) && !p.toString().endsWith(".class")).forEach(files::add);
                    }
                    files.sort(null);
                    for (Path f : files) out.add(new String[] {m.getFileName().toString(), m.relativize(f).toString()});
                }
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
            resources = out;
        }
        return resources;
    }

    private static List<String[]> contents;

    /**
     * {module name, resource name, contents in hexadecimal} of the resources of the image that
     * are no class files.  (The model has those of the modules a program has a class of —
     * Emit.resourceContents —, the others by name only.)
     */
    public static synchronized List<String[]> contents() {
        if (contents == null) {
            List<String[]> out = new ArrayList<>();
            try {
                FileSystem fs = FileSystems.getFileSystem(URI.create("jrt:/"));
                for (String[] r : resources()) {
                    byte[] b = Files.readAllBytes(fs.getPath("/modules", r[0], r[1]));
                    out.add(new String[] {r[0], r[1], java.util.HexFormat.of().formatHex(b)});
                }
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
            contents = out;
        }
        return contents;
    }

    /** The bytes, in hexadecimal, of a file of a module of the image; "-" if the module has none of the name. */
    public static String classFileHex(String module, String name) {
        try {
            java.nio.file.Path p = FileSystems.getFileSystem(URI.create("jrt:/")).getPath("/modules", module, name);
            return Files.isRegularFile(p) ? java.util.HexFormat.of().formatHex(Files.readAllBytes(p)) : "-";
        } catch (java.io.IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
    }

    /** Service (binary name) -> the classes (internal names) the modules of the image provide for it, in a fixed order. */
    public static synchronized Map<String, List<String>> providers() {
        if (providers == null) {
            Map<String, List<String>> out = new TreeMap<>();
            List<ModuleReference> refs = new ArrayList<>(ModuleFinder.ofSystem().findAll());
            refs.sort((a, b) -> a.descriptor().name().compareTo(b.descriptor().name()));
            for (ModuleReference r : refs) {
                for (ModuleDescriptor.Provides pv : r.descriptor().provides()) {
                    for (String impl : pv.providers()) {
                        out.computeIfAbsent(pv.service(), k -> new ArrayList<>()).add(impl.replace('.', '/'));
                    }
                }
            }
            providers = out;
        }
        return providers;
    }
}
