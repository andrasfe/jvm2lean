package feat;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.HexFormat;
import java.util.zip.Adler32;
import java.util.zip.CRC32;
import java.util.zip.DataFormatException;
import java.util.zip.Deflater;
import java.util.zip.DeflaterOutputStream;
import java.util.zip.GZIPInputStream;
import java.util.zip.GZIPOutputStream;
import java.util.zip.Inflater;
import java.util.zip.InflaterInputStream;
import java.util.zip.ZipEntry;
import java.util.zip.ZipInputStream;
import java.util.zip.ZipOutputStream;

/** java.util.zip: decompression of data compressed by zlib; compression checked by decompressing. */
public class Zip_ {
    static final String TEXT = "The quick brown fox jumps over the lazy dog. ".repeat(12) + "Pack my box with five dozen liquor jugs! ";
    static final byte[] ZLIB = HexFormat.of().parseHex("789cedcbc10140301005d156be06d4e2a00161c59264094948f5b60fcef3a65f0847e2718389520266b9b126bf9f904c11976637d40793d816fd8fbf84bb419d7f601415be16cc9c4953a500c74792a8af3d1bbc82b7d07f");
    static final byte[] RAW = HexFormat.of().parseHex("edcbc10140301005d156be06d4e2a00161c59264094948f5b60fcef3a65f0847e2718389520266b9b126bf9f904c11976637d40793d816fd8fbf84bb419d7f601415be16cc9c4953a500c74792a8af3d1bbc");
    static final byte[] STORED = HexFormat.of().parseHex("7801011000efff73746f726564206279746573200001ff34b405f9");
    static final byte[] WITH_DICT = HexFormat.of().parseHex("78bb72a5090d0bc94855284493cb2acd2d2856c82f4b2d5228014ac394ea298c2a1e518a031281ea722b1592808aca334b3214d232cb52815255a9790a399985a5f94540bde9c58a0a0082b7d07f");
    static final byte[] GZ = HexFormat.of().parseHex("1f8b08000000000002ffedcbc10140301005d156be06d4e2a00161c59264094948f5b60fcef3a65f0847e2718389520266b9b126bf9f904c11976637d40793d816fd8fbf84bb419d7f601415be16cc9c4953a500c74792a8af3d1bbcbab36e6745020000");
    static final byte[] ZIP = HexFormat.of().parseHex("504b030414000000080083182250bab36e67520000004502000005000000612e747874edcbc10140301005d156be06d4e2a00161c59264094948f5b60fcef3a65f0847e2718389520266b9b126bf9f904c11976637d40793d816fd8fbf84bb419d7f601415be16cc9c4953a500c74792a8af3d1bbc504b03041400000000000539a6523c2ea60d2800000028000000090000006469722f622e62696e000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2021222324252627504b0102140314000000080083182250bab36e675200000045020000050000000000000000000000800100000000612e747874504b010214031400000000000539a6523c2ea60d28000000280000000900000000000000000000008001750000006469722f622e62696e504b050600000000020002006a000000c40000000000");
    static final byte[] DICT = "quick brown fox lazy dog".getBytes(StandardCharsets.ISO_8859_1);

    static String sum(byte[] b, int n) {
        CRC32 c = new CRC32();
        c.update(b, 0, n);
        return n + ":" + Long.toHexString(c.getValue());
    }

    public static String inflateWhole(int which) throws DataFormatException {
        byte[][] data = {ZLIB, RAW, STORED};
        Inflater inf = new Inflater(which % 3 == 1);
        inf.setInput(data[Math.floorMod(which, 3)]);
        byte[] out = new byte[2000];
        int n = inf.inflate(out);
        String r = sum(out, n) + " " + inf.finished() + " " + inf.needsInput() + " " + inf.getRemaining() + " " + inf.getTotalIn() + " "
            + inf.getTotalOut() + " " + Integer.toHexString(inf.getAdler()) + " " + inf.inflate(out) + " "
            + new String(out, 0, Math.min(n, 20), StandardCharsets.ISO_8859_1);
        inf.end();
        return r;
    }

    public static String inflateInPieces(int inChunk, int outChunk) throws DataFormatException {
        int ic = 1 + Math.floorMod(inChunk, 97), oc = 1 + Math.floorMod(outChunk, 131);
        Inflater inf = new Inflater();
        ByteArrayOutputStream all = new ByteArrayOutputStream();
        byte[] out = new byte[oc];
        int pos = 0, calls = 0;
        while (!inf.finished() && calls++ < 5000) {
            if (inf.needsInput() && pos < ZLIB.length) {
                int k = Math.min(ic, ZLIB.length - pos);
                inf.setInput(ZLIB, pos, k);
                pos += k;
            }
            all.write(out, 0, inf.inflate(out));
        }
        return sum(all.toByteArray(), all.size()) + " " + inf.finished() + " " + inf.getTotalOut() + " " + inf.getTotalIn() + " "
            + all.toString(StandardCharsets.ISO_8859_1).equals(TEXT);
    }

    public static String truncated(int cut) throws DataFormatException {
        int k = Math.floorMod(cut, ZLIB.length);
        Inflater inf = new Inflater();
        inf.setInput(ZLIB, 0, k);
        byte[] out = new byte[2000];
        int n = inf.inflate(out);
        return n + " " + inf.finished() + " " + inf.needsInput() + " " + inf.needsDictionary() + " " + new String(out, 0, n, StandardCharsets.ISO_8859_1).equals(TEXT.substring(0, n));
    }

    public static String corrupted(int at, int bit) {
        byte[] bad = ZLIB.clone();
        bad[Math.floorMod(at, bad.length)] ^= (byte) (1 << (bit & 7));
        Inflater inf = new Inflater();
        inf.setInput(bad);
        byte[] out = new byte[2000];
        try {
            int n = inf.inflate(out);
            return "ok " + n + " " + inf.finished() + " " + new String(out, 0, n, StandardCharsets.ISO_8859_1).equals(TEXT);
        } catch (DataFormatException e) {
            return "bad: " + e.getMessage();
        }
    }

    public static String dictionary(int which) throws DataFormatException {
        Inflater inf = new Inflater();
        inf.setInput(WITH_DICT);
        byte[] out = new byte[2000];
        int n = inf.inflate(out);
        String r = n + " " + inf.needsDictionary() + " " + Integer.toHexString(inf.getAdler()) + " " + inf.getRemaining();
        if ((which & 1) == 0) {
            inf.setDictionary(DICT);
            n = inf.inflate(out);
            return r + " " + sum(out, n) + " " + inf.finished();
        }
        try {
            inf.setDictionary("some other dictionary".getBytes(StandardCharsets.ISO_8859_1));
            return r + " accepted";
        } catch (IllegalArgumentException e) {
            return r + " refused " + e.getMessage();
        }
    }

    public static String roundTrip(int level, int size, boolean nowrap) throws DataFormatException {
        byte[] in = new byte[Math.floorMod(size, 5000)];
        for (int i = 0; i < in.length; i++) in[i] = (byte) ((i * i) >> 3 ^ i % 7);
        Deflater def = new Deflater(Math.floorMod(level, 11) - 1, nowrap);
        def.setInput(in);
        def.finish();
        ByteArrayOutputStream comp = new ByteArrayOutputStream();
        byte[] buf = new byte[64];
        int calls = 0;
        while (!def.finished() && calls++ < 10000) comp.write(buf, 0, def.deflate(buf));
        long tin = def.getTotalIn(), tout = def.getTotalOut();
        int adler = def.getAdler();
        def.end();
        Inflater inf = new Inflater(nowrap);
        inf.setInput(comp.toByteArray());
        byte[] back = new byte[in.length + 10];
        int n = inf.inflate(back);
        return tin + " " + (tout == comp.size()) + " " + (nowrap || adler == inf.getAdler()) + " " + inf.finished() + " " + n + " "
            + Arrays.equals(in, Arrays.copyOf(back, n)) + " " + (inf.getRemaining() == 0);
    }

    /** A flush into a buffer that is too small leaves output waiting in the deflater; the call
     *  that finishes the stream delivers it, and the end of the stream after it. */
    public static String pendingThenFinish(int size, boolean nowrap) throws DataFormatException {
        byte[] in = new byte[20 + Math.floorMod(size, 300)];
        for (int i = 0; i < in.length; i++) in[i] = (byte) (i * 7 ^ i >> 2);
        Deflater def = new Deflater(Deflater.DEFAULT_COMPRESSION, nowrap);
        def.setInput(in);
        byte[] small = new byte[3], big = new byte[in.length + 100];
        int n0 = def.deflate(small, 0, 3, Deflater.SYNC_FLUSH);
        boolean before = def.finished();
        def.finish();
        int n1 = def.deflate(big);
        boolean fin = def.finished();
        long tin = def.getTotalIn(), tout = def.getTotalOut();
        int n2 = def.deflate(big, n1, big.length - n1);
        def.end();
        byte[] comp = new byte[n0 + n1];
        System.arraycopy(small, 0, comp, 0, n0);
        System.arraycopy(big, 0, comp, n0, n1);
        Inflater inf = new Inflater(nowrap);
        inf.setInput(comp);
        byte[] back = new byte[in.length + 10];
        int n = inf.inflate(back);
        return n0 + " " + before + " " + fin + " " + tin + " " + (tout == n0 + n1) + " " + n2 + " " + inf.finished() + " " + n + " "
            + Arrays.equals(in, Arrays.copyOf(back, n));
    }

    public static String gunzip(int bufSize) throws IOException {
        try (GZIPInputStream g = new GZIPInputStream(new ByteArrayInputStream(GZ), 1 + Math.floorMod(bufSize, 300))) {
            byte[] all = g.readAllBytes();
            return sum(all, all.length) + " " + new String(all, StandardCharsets.ISO_8859_1).equals(TEXT) + " " + g.read();
        }
    }

    public static String gzipRoundTrip(String s, int repeat) throws IOException {
        String text = s.repeat(1 + Math.floorMod(repeat, 50));
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (GZIPOutputStream g = new GZIPOutputStream(bytes)) {
            g.write(text.getBytes(StandardCharsets.UTF_8));
        }
        byte[] z = bytes.toByteArray();
        try (GZIPInputStream g = new GZIPInputStream(new ByteArrayInputStream(z))) {
            return (z[0] & 0xff) + " " + (z[1] & 0xff) + " " + z[2] + " " + new String(g.readAllBytes(), StandardCharsets.UTF_8).equals(text);
        }
    }

    public static String unzip(int which) throws IOException {
        StringBuilder sb = new StringBuilder();
        try (ZipInputStream z = new ZipInputStream(new ByteArrayInputStream(ZIP))) {
            for (ZipEntry e; (e = z.getNextEntry()) != null; ) {
                byte[] b = z.readAllBytes();
                sb.append(e.getName()).append(' ').append(e.getMethod()).append(' ').append(sum(b, b.length)).append(' ')
                    .append(e.isDirectory()).append(' ').append(e.getSize()).append(' ').append(e.getCompressedSize()).append(' ')
                    .append(Long.toHexString(e.getCrc())).append("; ");
            }
        }
        return sb.toString();
    }

    public static String zipRoundTrip(String name, int size, boolean storedEntry) throws IOException {
        byte[] data = new byte[Math.floorMod(size, 3000)];
        for (int i = 0; i < data.length; i++) data[i] = (byte) (i % 31 * 5);
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (ZipOutputStream z = new ZipOutputStream(bytes)) {
            ZipEntry e = new ZipEntry(name.isEmpty() ? "x" : name);
            e.setTime(1577934246000L);
            if (storedEntry) {
                CRC32 c = new CRC32();
                c.update(data);
                e.setMethod(ZipEntry.STORED);
                e.setSize(data.length);
                e.setCrc(c.getValue());
            }
            z.putNextEntry(e);
            z.write(data);
            z.closeEntry();
            z.putNextEntry(new ZipEntry("second/"));
            z.setComment("made by a test");
        }
        StringBuilder sb = new StringBuilder();
        try (ZipInputStream z = new ZipInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
            for (ZipEntry e; (e = z.getNextEntry()) != null; ) {
                byte[] b = z.readAllBytes();
                sb.append(e.getName()).append(' ').append(e.getMethod()).append(' ').append(Arrays.equals(b, e.isDirectory() ? new byte[0] : data))
                    .append(' ').append(e.isDirectory()).append("; ");
            }
        }
        return sb.toString();
    }

    public static String streams(int flushEvery) throws IOException {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        byte[] text = TEXT.getBytes(StandardCharsets.ISO_8859_1);
        int step = 1 + Math.floorMod(flushEvery, 200);
        boolean readableAfterFlush = true;
        try (DeflaterOutputStream d = new DeflaterOutputStream(bytes, new Deflater(), 32, true)) {
            for (int i = 0; i < text.length; i += step) {
                d.write(text, i, Math.min(step, text.length - i));
                d.flush();
                // after a flush everything written so far can be read back
                Inflater inf = new Inflater();
                inf.setInput(bytes.toByteArray());
                byte[] out = new byte[text.length + 1];
                try {
                    int n = inf.inflate(out);
                    readableAfterFlush &= n == Math.min(text.length, i + step);
                } catch (DataFormatException e) {
                    readableAfterFlush = false;
                }
            }
        }
        try (InflaterInputStream in = new InflaterInputStream(new ByteArrayInputStream(bytes.toByteArray()), new Inflater(), 7)) {
            return readableAfterFlush + " " + new String(in.readAllBytes(), StandardCharsets.ISO_8859_1).equals(TEXT);
        }
    }

    public static String checksums(String s, int n) {
        byte[] b = s.repeat(1 + Math.floorMod(n, 9)).getBytes(StandardCharsets.UTF_8);
        CRC32 c = new CRC32();
        Adler32 a = new Adler32();
        for (byte x : b) {
            c.update(x);
        }
        a.update(b, 0, b.length);
        java.util.zip.CRC32C cc = new java.util.zip.CRC32C();
        cc.update(b);
        return Long.toHexString(c.getValue()) + " " + Long.toHexString(a.getValue()) + " " + Long.toHexString(cc.getValue());
    }
}
