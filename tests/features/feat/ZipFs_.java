package feat;

import java.nio.file.FileSystem;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Map;

/** The zip file system (module jdk.zipfs) and zip files on disk; file modes. */
public class ZipFs_ {
    public static String create(int a) throws Exception {
        Path f = Path.of("made.zip");
        try (FileSystem fs = FileSystems.newFileSystem(f, Map.of("create", "true"))) {
            Files.writeString(fs.getPath("/x.txt"), "v" + a);
            Files.createDirectory(fs.getPath("/d"));
            Files.write(fs.getPath("/d/y.bin"), new byte[] {1, 2, (byte) a});
        }
        String r;
        try (java.util.zip.ZipFile zf = new java.util.zip.ZipFile(f.toFile())) {
            r = zf.size() + " " + new String(zf.getInputStream(zf.getEntry("x.txt")).readAllBytes()) + " "
                + zf.stream().map(e -> e.getName() + ":" + e.getSize()).sorted().toList();
        }
        try (FileSystem fs = FileSystems.newFileSystem(f)) {
            try (var s = Files.walk(fs.getPath("/"))) {
                r += " " + s.map(Path::toString).sorted().toList() + Files.readAllBytes(fs.getPath("/d/y.bin"))[2];
            }
        }
        Files.delete(f);
        return r + Files.exists(f);
    }

    public static String modes(int a) throws Exception {
        Path f = Path.of("mode.txt");
        Files.writeString(f, "m");
        var perms = java.nio.file.attribute.PosixFilePermissions.fromString(a % 2 == 0 ? "rw-r-----" : "rwxr-xr-x");
        Files.setPosixFilePermissions(f, perms);
        String r = java.nio.file.attribute.PosixFilePermissions.toString(Files.getPosixFilePermissions(f)) + " " + Files.isRegularFile(f) + " " + Files.size(f);
        Files.delete(f);
        return r;
    }
}
