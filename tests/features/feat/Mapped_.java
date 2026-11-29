package feat;

import java.nio.MappedByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;

/** Memory-mapped files: FileChannel.map. */
public class Mapped_ {
    public static String readWrite(int a) throws Exception {
        Path f = Path.of("mapped.bin");
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.CREATE, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            MappedByteBuffer mb = ch.map(FileChannel.MapMode.READ_WRITE, 0, 16);
            mb.putInt(0, a);
            mb.put(8, (byte) 0x7f);
            mb.force();
            java.nio.ByteBuffer direct = java.nio.ByteBuffer.allocate(16);
            ch.read(direct, 0);
            // what is written through the channel shows in the mapping
            ch.write(java.nio.ByteBuffer.wrap(new byte[] {1, 2, 3, 4}), 12);
            return mb.getInt(0) + " " + ch.size() + " " + mb.isDirect() + " " + direct.getInt(0) + " " + direct.get(8) + " " + mb.getInt(12)
                + " " + mb.capacity() + " " + mb.isReadOnly();
        } finally {
            Files.delete(f);
        }
    }

    public static String readOnlyAndPrivate(int a) throws Exception {
        Path f = Path.of("ro.bin");
        Files.write(f, new byte[] {(byte) a, 2, 3, 4, 5, 6, 7, 8});
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            MappedByteBuffer ro = ch.map(FileChannel.MapMode.READ_ONLY, 2, 4);
            MappedByteBuffer pv = ch.map(FileChannel.MapMode.PRIVATE, 0, 8);
            pv.put(0, (byte) 99);
            String r;
            try {
                ro.put(0, (byte) 1);
                r = "written";
            } catch (java.nio.ReadOnlyBufferException e) {
                r = "read-only";
            }
            byte[] file = Files.readAllBytes(f);
            return r + " " + ro.get(0) + ro.get(3) + " " + ro.capacity() + " " + pv.get(0) + " " + file[0] + " " + ro.isReadOnly() + " " + ro.load().limit();
        } finally {
            Files.delete(f);
        }
    }

    public static String errors(int a) throws Exception {
        Path f = Path.of("err.bin");
        Files.write(f, new byte[4]);
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.READ)) {
            switch (Math.floorMod(a, 4)) {
                case 0: return "ext " + ch.map(FileChannel.MapMode.READ_ONLY, 0, 64).capacity();
                case 1: return "rw " + ch.map(FileChannel.MapMode.READ_WRITE, 0, 4).capacity();
                case 2: return "neg " + ch.map(FileChannel.MapMode.READ_ONLY, -1, 4).capacity();
                default: return "empty " + ch.map(FileChannel.MapMode.READ_ONLY, 4, 0).capacity();
            }
        } catch (Exception e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        } finally {
            Files.delete(f);
        }
    }

    public static String segments(int a) throws Exception {
        Path f = Path.of("seg.bin");
        Files.write(f, new byte[32]);
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.READ, StandardOpenOption.WRITE); var arena = java.lang.foreign.Arena.ofConfined()) {
            var seg = ch.map(FileChannel.MapMode.READ_WRITE, 8, 16, arena);
            seg.set(java.lang.foreign.ValueLayout.JAVA_LONG_UNALIGNED, 0, a * 3L);
            seg.force();
            java.nio.ByteBuffer b = java.nio.ByteBuffer.allocate(8).order(java.nio.ByteOrder.nativeOrder());
            ch.read(b, 8);
            return b.getLong(0) + " " + seg.byteSize() + " " + seg.isMapped();
        } finally {
            Files.delete(f);
        }
    }
}
