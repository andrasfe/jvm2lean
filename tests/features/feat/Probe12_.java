package feat;

import java.io.IOException;
import java.io.RandomAccessFile;
import java.nio.ByteBuffer;
import java.nio.MappedByteBuffer;
import java.nio.channels.FileChannel;
import java.nio.channels.FileChannel.MapMode;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;

/**
 * Files mapped into memory, where the mapping and the file are not the same size, are looked
 * at from two sides, or outlive what they came from.
 */
public class Probe12_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    /** A mapping longer than the file makes the file longer; one of a part shows that part. */
    public static String sizes(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("sizes" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "0123456789" + (a & 7));
        StringBuilder sb = new StringBuilder();
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            MappedByteBuffer part = ch.map(MapMode.READ_WRITE, 3, 4);
            sb.append((char) part.get(0)).append((char) part.get(3)).append(part.capacity()).append(part.position()).append(part.limit()).append(ch.size());
            MappedByteBuffer longer = ch.map(MapMode.READ_WRITE, 8, 12);
            sb.append(' ').append(ch.size()).append((char) longer.get(0)).append(longer.get(5)).append(longer.get(11));
            longer.put(11, (byte) 'E');
            part.put(1, (byte) 'P');
            ByteBuffer in = ByteBuffer.allocate(20);
            sb.append(' ').append(ch.read(in, 0)).append(new String(in.array()).replace('\0', '.'));
            MappedByteBuffer none = ch.map(MapMode.READ_ONLY, 5, 0);
            sb.append(' ').append(none.capacity()).append(none.isReadOnly()).append(none.isLoaded()).append(none.load().capacity()).append(ch.size());
            try {
                none.get(0);
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            MappedByteBuffer beyond = ch.map(MapMode.READ_ONLY, 30, 0);
            sb.append(' ').append(beyond.capacity()).append(ch.size());
            try {
                ch.map(MapMode.READ_ONLY, 18, 10);
                sb.append(" longer").append(ch.size());
            } catch (IOException e) {
                sb.append(' ').append(of(e));
            }
            for (long[] bad : new long[][] {{-1, 1}, {0, -1}, {0, Integer.MAX_VALUE + 1L}, {Long.MAX_VALUE, 1}}) {
                try {
                    ch.map(MapMode.READ_ONLY, bad[0], bad[1]);
                    sb.append(" mapped");
                } catch (RuntimeException | IOException e) {
                    sb.append(' ').append(of(e));
                }
            }
        }
        return sb.append(' ').append(Files.size(f)).toString();
    }

    /** Two mappings of one file, a private one, and what the file has afterwards. */
    public static String sides(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("sides" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "abcdefgh" + (a & 7));
        StringBuilder sb = new StringBuilder();
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            MappedByteBuffer one = ch.map(MapMode.READ_WRITE, 0, 9), two = ch.map(MapMode.READ_WRITE, 4, 5);
            MappedByteBuffer own = ch.map(MapMode.PRIVATE, 0, 9), look = ch.map(MapMode.READ_ONLY, 0, 9);
            one.put(5, (byte) 'X');
            sb.append((char) two.get(1)).append((char) look.get(5)).append((char) own.get(5));
            own.put(0, (byte) 'O');
            sb.append(' ').append((char) one.get(0)).append((char) look.get(0)).append((char) own.get(0)).append(own.isReadOnly()).append(look.isReadOnly());
            try {
                look.put(0, (byte) 1);
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            ch.write(ByteBuffer.wrap("W".getBytes()), 7);
            sb.append(' ').append((char) one.get(7)).append((char) two.get(3)).append((char) look.get(7));
            one.force();
            one.force(2, 3);
            try {
                one.force(8, 5);
            } catch (RuntimeException e) {
                sb.append(' ').append(e.getClass().getSimpleName());
            }
            MappedByteBuffer slice = (MappedByteBuffer) one.slice(2, 4);
            slice.put(0, (byte) 'S');
            sb.append(' ').append((char) one.get(2)).append(slice.capacity()).append(slice.force().capacity()).append(one.duplicate().isDirect())
              .append(one.asReadOnlyBuffer().isReadOnly()).append(one.compact().position());
            ch.truncate(6);
            sb.append(' ').append(ch.size()).append((char) one.get(1));
        }
        return sb.append(' ').append(Files.readString(f)).toString();
    }

    /** A mapping after its channel is closed, of a channel that may not do what the mapping
     *  would, and by the older classes. */
    public static String after(int a) throws IOException {
        Path base = Files.createDirectory(Path.of("after" + (a & 7)));
        Path f = Files.writeString(base.resolve("f"), "mapped" + (a & 7));
        StringBuilder sb = new StringBuilder();
        MappedByteBuffer kept;
        try (FileChannel ch = FileChannel.open(f, StandardOpenOption.READ, StandardOpenOption.WRITE)) {
            kept = ch.map(MapMode.READ_WRITE, 0, 7);
        }
        kept.put(0, (byte) 'M');
        kept.force();
        sb.append((char) kept.get(6)).append(Files.readString(f));
        try (FileChannel readOnly = FileChannel.open(f, StandardOpenOption.READ)) {
            sb.append(' ').append((char) readOnly.map(MapMode.READ_ONLY, 0, 3).get(0));
            try {
                readOnly.map(MapMode.READ_WRITE, 0, 3);
            } catch (RuntimeException e) {
                sb.append(e.getClass().getSimpleName());
            }
            try {
                readOnly.map(MapMode.PRIVATE, 0, 3);
            } catch (RuntimeException e) {
                sb.append(e.getClass().getSimpleName());
            }
            try {
                readOnly.map(MapMode.READ_ONLY, 0, 20);
            } catch (RuntimeException | IOException e) {
                sb.append(' ').append(of(e));
            }
        }
        try (FileChannel writeOnly = FileChannel.open(f, StandardOpenOption.WRITE)) {
            writeOnly.map(MapMode.READ_ONLY, 0, 3);
        } catch (RuntimeException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        try (RandomAccessFile raf = new RandomAccessFile(f.toFile(), "rw")) {
            MappedByteBuffer m = raf.getChannel().map(MapMode.READ_WRITE, 2, 10);
            m.putShort(8, (short) 0x4142);
            raf.seek(10);
            sb.append(' ').append(raf.length()).append((char) raf.read()).append((char) raf.read()).append(raf.read());
            raf.setLength(4);
            sb.append(raf.length());
        }
        FileChannel closed = FileChannel.open(f, StandardOpenOption.READ);
        closed.close();
        try {
            closed.map(MapMode.READ_ONLY, 0, 1);
        } catch (IOException e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        Files.delete(f);
        sb.append(' ').append((char) kept.get(1)).append(Files.exists(f));
        return sb.toString();
    }
}
