package feat;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.util.zip.Adler32;
import java.util.zip.CRC32;
import java.util.zip.CRC32C;
import java.util.zip.DataFormatException;
import java.util.zip.Deflater;
import java.util.zip.GZIPInputStream;
import java.util.zip.GZIPOutputStream;
import java.util.zip.Inflater;
import java.util.zip.ZipEntry;
import java.util.zip.ZipInputStream;
import java.util.zip.ZipOutputStream;

/**
 * Compressed data that is not what it should be: what the decompressor says of streams that
 * are damaged, cut short or made by hand, and what it has taken and given by then.
 */
public class Probe8_ {
    private static String of(Throwable e) {
        return e.getClass().getSimpleName() + ":" + e.getMessage();
    }

    private static String inflate(byte[] in, boolean nowrap, int room) {
        Inflater inf = new Inflater(nowrap);
        inf.setInput(in);
        byte[] out = new byte[room];
        StringBuilder sb = new StringBuilder();
        try {
            int n = inf.inflate(out);
            sb.append(n).append(':');
            for (int i = 0; i < n; i++) sb.append((char) ('a' + (out[i] & 15)));
        } catch (DataFormatException e) {
            sb.append(e.getMessage());
        }
        sb.append(' ').append(inf.finished()).append(inf.needsInput()).append(inf.needsDictionary()).append(inf.getRemaining())
          .append(',').append(inf.getBytesRead()).append(',').append(inf.getBytesWritten());
        inf.end();
        return sb.toString();
    }

    /** Streams made by hand, in the bare format: blocks of each kind, and what is wrong with them. */
    public static String bare(int a) {
        byte[][] streams = {
            {1, 3, 0, (byte) 0xFC, (byte) 0xFF, 1, 2, 3},                       // stored, three bytes
            {1, 3, 0, (byte) 0xFC, (byte) 0xFE, 1, 2, 3},                       // stored, lengths that do not agree
            {1, 3, 0, (byte) 0xFC, (byte) 0xFF, 1},                             // stored, cut short
            {0x07},                                                               // block type 3
            {0x03, 0x00},                                                         // fixed codes, the end at once
            {0x4B, 0x4C, 0x04, 0x00},                                             // fixed codes: "aa"
            {0x4B, 0x04, 0x52, 0x00},                                             // fixed codes, a copy from before the start
            {0x05, (byte) 0xE0, 0x00, 0x00},                                      // dynamic codes, too many length codes
            {0x05, 0x00, 0x00, 0x00, 0x00, 0x00},                                 // dynamic codes, no lengths at all
            {0x00, 0x00, 0x00, (byte) 0xFF, (byte) 0xFF, 0x03, 0x00},            // an empty stored block, then the end
            {},                                                                   // nothing
            {0x4B, 0x4C, 0x04},                                                   // cut before the end of the block
            {0x63, 0x60, 0x60, 0x60, 0x00, 0x00},                                 // fixed codes: zeros
            {0x01, 0x00, 0x00, (byte) 0xFF, (byte) 0xFF, 0x55},                  // the end, and a byte after it
            {(byte) 0xED, (byte) 0xC1, 0x01, 0x0D, 0x00, 0x00, 0x00, (byte) 0xC2, (byte) 0xA0, (byte) 0xF7, 0x4F, 0x6D},
            {0x4A, 0x4C, 0x04, 0x00, 0x00, 0x00, (byte) 0xFF, (byte) 0xFF},      // a block that is not the last, flushed
        };
        return inflate(streams[a & 15], true, 3 + ((a >> 4) & 7) * 4);
    }

    /** Streams with the header and the checksum of zlib: a wrong header, a wrong checksum, a
     *  dictionary that is asked for. */
    public static String wrapped(int a) throws Exception {
        Deflater d = new Deflater(1 + (a & 7));
        if ((a & 8) != 0) d.setDictionary("dictionary".getBytes());
        d.setInput(("hello hello hello " + (a & 3)).getBytes());
        d.finish();
        byte[] buf = new byte[80];
        int n = d.deflate(buf);
        d.end();
        byte[] good = java.util.Arrays.copyOf(buf, n);
        byte[] bad = good.clone();
        int how = (a >> 4) & 7;
        switch (how) {
            case 1 -> bad[0] = 0x79;
            case 2 -> bad[1] ^= 1;
            case 3 -> bad[n - 1] ^= 1;
            case 4 -> bad = java.util.Arrays.copyOf(good, n - 2);
            case 5 -> bad[0] = 0x08;
            case 6 -> bad = java.util.Arrays.copyOf(good, 1);
            default -> { }
        }
        Inflater inf = new Inflater();
        inf.setInput(bad);
        byte[] out = new byte[40];
        StringBuilder sb = new StringBuilder().append(how).append(' ');
        try {
            int m = inf.inflate(out);
            if (m == 0 && inf.needsDictionary()) {
                sb.append("dictionary ").append(Integer.toHexString(inf.getAdler())).append(' ');
                inf.setDictionary(((a & 16) == 0 ? "dictionary" : "other").getBytes());
                m = inf.inflate(out);
            }
            sb.append(new String(out, 0, m)).append(inf.finished()).append(inf.getRemaining()).append(' ').append(Integer.toHexString(inf.getAdler()));
        } catch (DataFormatException | RuntimeException e) {
            sb.append(of(e)).append(inf.getBytesRead());
        }
        inf.end();
        try {
            inf.inflate(out);
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        return sb.toString();
    }

    /** Checksums of parts of arrays and of buffers, and what they say of parts that are not there. */
    public static String sums(int a) {
        byte[] data = new byte[64];
        for (int i = 0; i < data.length; i++) data[i] = (byte) (i * 7 + a);
        CRC32 crc = new CRC32();
        Adler32 adler = new Adler32();
        CRC32C crcC = new CRC32C();
        int off = a & 15, len = (a >> 4) & 63;
        StringBuilder sb = new StringBuilder();
        try {
            crc.update(data, off, len);
            adler.update(data, off, len);
            crcC.update(data, off, len);
            sb.append(Long.toHexString(crc.getValue())).append(',').append(Long.toHexString(adler.getValue())).append(',').append(Long.toHexString(crcC.getValue()));
        } catch (RuntimeException e) {
            sb.append(of(e));
        }
        java.nio.ByteBuffer direct = java.nio.ByteBuffer.allocateDirect(32);
        direct.put(data, 0, 32).flip().position(a & 7);
        crc.reset();
        crc.update(direct);
        adler.update(direct.rewind());
        crcC.update(java.nio.ByteBuffer.wrap(data, 3, 20).asReadOnlyBuffer());
        crc.update(a);
        return sb.append(' ').append(Long.toHexString(crc.getValue())).append(',').append(Long.toHexString(adler.getValue())).append(',')
            .append(Long.toHexString(crcC.getValue())).append(direct.remaining()).toString();
    }

    /** Archives and gzip streams that are cut short, or changed in a byte. */
    public static String archives(int a) throws IOException {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (ZipOutputStream zip = new ZipOutputStream(bytes)) {
            zip.setLevel(a & 1);
            zip.putNextEntry(new ZipEntry("one.txt"));
            zip.write(("first entry " + (a & 7)).getBytes());
            zip.closeEntry();
            ZipEntry stored = new ZipEntry("dir/two.bin");
            stored.setMethod(ZipEntry.STORED);
            byte[] two = {1, 2, 3, (byte) a};
            CRC32 crc = new CRC32();
            crc.update(two);
            stored.setSize(two.length);
            stored.setCrc(crc.getValue());
            zip.putNextEntry(stored);
            zip.write(two);
            try {
                zip.putNextEntry(new ZipEntry("one.txt"));
            } catch (IOException e) {
                bytes.write(0);
            }
        }
        byte[] good = bytes.toByteArray();
        int how = (a >> 3) & 7;
        byte[] data = switch (how) {
            case 1 -> java.util.Arrays.copyOf(good, 40);
            case 2 -> { byte[] b = good.clone(); b[0] = 'Q'; yield b; }
            case 3 -> { byte[] b = good.clone(); b[37] ^= 4; yield b; }
            case 4 -> java.util.Arrays.copyOf(good, good.length - 30);
            default -> good;
        };
        StringBuilder sb = new StringBuilder().append(how);
        try (ZipInputStream in = new ZipInputStream(new ByteArrayInputStream(data))) {
            for (ZipEntry e = in.getNextEntry(); e != null; e = in.getNextEntry()) {
                sb.append(' ').append(e.getName()).append(e.getMethod()).append(new String(in.readAllBytes()).length()).append(e.getCrc() >= 0);
            }
            sb.append(" end");
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        ByteArrayOutputStream gz = new ByteArrayOutputStream();
        try (GZIPOutputStream out = new GZIPOutputStream(gz)) {
            out.write(("gzip " + (a & 7)).getBytes());
        }
        byte[] g = gz.toByteArray();
        byte[] gd = switch (how) {
            case 1 -> java.util.Arrays.copyOf(g, g.length - 4);
            case 2 -> { byte[] b = g.clone(); b[0] = 0; yield b; }
            case 3 -> { byte[] b = g.clone(); b[g.length - 8] ^= 1; yield b; }
            case 4 -> java.util.Arrays.copyOf(g, 5);
            case 5 -> { byte[] b = g.clone(); b[2] = 9; yield b; }
            default -> g;
        };
        try (GZIPInputStream in = new GZIPInputStream(new ByteArrayInputStream(gd))) {
            sb.append(' ').append(new String(in.readAllBytes()));
        } catch (IOException e) {
            sb.append(' ').append(of(e));
        }
        return sb.toString();
    }
}
