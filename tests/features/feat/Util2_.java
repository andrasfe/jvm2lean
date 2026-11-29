package feat;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.math.MathContext;
import java.math.RoundingMode;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.Collections;
import java.util.Comparator;
import java.util.EnumMap;
import java.util.EnumSet;
import java.util.IdentityHashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Properties;
import java.util.Random;
import java.util.Scanner;
import java.util.SplittableRandom;
import java.util.StringJoiner;
import java.util.StringTokenizer;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.UUID;
import java.util.random.RandomGenerator;
import java.util.random.RandomGeneratorFactory;
import java.util.stream.Collectors;
import java.util.stream.Gatherers;
import java.util.stream.IntStream;
import java.util.stream.Stream;
import java.util.zip.Adler32;
import java.util.zip.CRC32;
import java.util.zip.CRC32C;
import java.util.zip.Deflater;
import java.util.zip.Inflater;

/** More of java.util, java.math and java.lang: the corners a first tour leaves out. */
public class Util2_ {
    /** Generators of random numbers: each is a function of its seed. */
    public static String generators(long seed, int k) {
        String[] names = {"L64X128MixRandom", "Xoshiro256PlusPlus", "L32X64MixRandom", "Xoroshiro128PlusPlus", "L128X256MixRandom", "SplittableRandom", "Random", "L64X1024MixRandom"};
        String name = names[Math.floorMod(k, names.length)];
        RandomGenerator g = RandomGeneratorFactory.of(name).create(seed);
        Random r = new Random(seed);
        SplittableRandom s = new SplittableRandom(seed);
        return name + " " + g.nextLong() + " " + g.nextInt(100) + " " + g.nextDouble() + " " + g.nextGaussian() + " " + g.ints(3, 0, 10).boxed().toList()
            + " | " + r.nextInt() + " " + r.nextGaussian() + " " + r.doubles(2).sum() + " " + s.split().nextLong() + " " + s.nextInt(5, 9)
            + " " + RandomGeneratorFactory.all().filter(f -> f.isJumpable()).map(RandomGeneratorFactory::name).sorted().toList();
    }

    /** Collections in the order of their elements. */
    public static String sequenced(int a, int b) {
        LinkedHashMap<String, Integer> lru = new LinkedHashMap<>(4, 0.75f, true) {
            @Override protected boolean removeEldestEntry(Map.Entry<String, Integer> e) { return size() > 3; }
        };
        for (int i = 0; i < 6; i++) { lru.put("k" + (i * a % 5), i); lru.get("k" + (b % 5)); }
        LinkedHashSet<Integer> set = new LinkedHashSet<>(List.of(3, 1, 2));
        set.addFirst(a % 4);
        set.addLast(b % 4);
        ArrayDeque<Integer> dq = new ArrayDeque<>(List.of(1, 2, 3));
        dq.addFirst(a % 10);
        TreeMap<Integer, String> tm = new TreeMap<>(Comparator.reverseOrder());
        for (int i = 0; i < 8; i++) tm.put(i * a % 11, "v" + i);
        return lru + " " + lru.sequencedKeySet().reversed() + " " + set + " " + set.reversed() + " " + set.getFirst() + set.getLast() + " " + dq.reversed() + " " + List.of(1, 2, 3).reversed()
            + " " + tm.firstEntry() + " " + tm.headMap(b % 11, true).size() + " " + tm.descendingMap().firstKey() + " " + tm.pollLastEntry() + " " + tm.ceilingKey(b % 11) + " " + tm.subMap(8, 2).keySet();
    }

    enum Color { RED, GREEN, BLUE, BLACK }

    /** Sets of bits, of enum constants, of identities; a queue by priority. */
    public static String sets(int a, int b) {
        BitSet x = new BitSet(), y = BitSet.valueOf(new long[] {a, b});
        for (int i = 0; i < 20; i++) if ((a >> (i % 31) & 1) == 1) x.set(i * 3);
        BitSet z = (BitSet) x.clone();
        z.xor(y);
        EnumSet<Color> some = EnumSet.range(Color.values()[Math.floorMod(a, 2)], Color.values()[2 + Math.floorMod(b, 2)]);
        EnumMap<Color, Integer> em = new EnumMap<>(Color.class);
        for (Color c : EnumSet.complementOf(some)) em.put(c, c.ordinal() * a);
        IdentityHashMap<String, Integer> ids = new IdentityHashMap<>();
        String one = new String("same"), two = new String("same");
        ids.put(one, 1);
        ids.put(two, 2);
        ids.put("same", 3);
        PriorityQueue<int[]> pq = new PriorityQueue<>(Comparator.<int[]>comparingInt(p -> p[0]).thenComparingInt(p -> -p[1]));
        for (int i = 0; i < 7; i++) pq.add(new int[] {(i * a) % 4, i});
        StringBuilder order = new StringBuilder();
        while (!pq.isEmpty()) { int[] p = pq.poll(); order.append(p[0]).append(p[1]).append(' '); }
        return x.cardinality() + " " + x.nextSetBit(5) + " " + x.previousClearBit(30) + " " + z.length() + " " + Arrays.toString(z.toLongArray()) + " " + y.intersects(x) + " " + some + " " + em + " " + ids.size() + " " + order;
    }

    /** Big numbers. */
    public static String big(long a, long b, int k) {
        BigInteger x = BigInteger.valueOf(a).pow(3).add(BigInteger.valueOf(b)), y = BigInteger.valueOf(b).abs().add(BigInteger.TWO).pow(2);
        BigDecimal d = new BigDecimal(BigInteger.valueOf(a), Math.floorMod(k, 6)), e = BigDecimal.valueOf(b, 3).abs().add(BigDecimal.ONE);
        RoundingMode rm = RoundingMode.values()[Math.floorMod(k, 7)];
        return x.mod(y) + " " + x.gcd(y) + " " + x.modPow(BigInteger.TEN, y) + " " + y.sqrt() + " " + x.bitLength() + " " + x.toString(36) + " " + y.isProbablePrime(20) + " " + y.nextProbablePrime().subtract(y)
            + " " + x.shiftRight(7).testBit(3) + " " + new BigInteger(x.toByteArray()).equals(x) + " | " + d.divide(e, 10, rm) + " " + d.multiply(e).setScale(2, rm) + " " + d.round(new MathContext(3, rm))
            + " " + e.sqrt(MathContext.DECIMAL64) + " " + d.stripTrailingZeros().toPlainString() + " " + d.toEngineeringString() + " " + d.compareTo(e) + " " + d.remainder(e) + " " + d.precision() + " " + d.unscaledValue().signum();
    }

    /** Functions of java.lang.Math that are not the four operations. */
    public static String math(double x, long a, int k) {
        return Math.fma(x, 3.0, 1e-9) + " " + Math.hypot(x, k) + " " + Math.cbrt(x) + " " + Math.floorMod(a, 7L) + " " + Math.floorDiv(a, -7L) + " " + Math.ceilDiv(a, 7L) + " " + Math.clamp(a, -100L, 100L)
            + " " + Math.multiplyHigh(a, a) + " " + Math.unsignedMultiplyHigh(a, -a) + " " + Long.compress(a, 0x0f0f0f0fL) + " " + Long.expand(a, 0xf0f0L) + " " + Integer.reverse(k) + " " + Long.numberOfTrailingZeros(a)
            + " " + Math.nextUp(x) + " " + Math.ulp(x) + " " + Math.scalb(x, k % 20) + " " + Math.getExponent(x) + " " + Math.rint(x) + " " + Math.round(x) + " " + Math.IEEEremainder(x, 3.0) + " " + StrictMath.sqrt(Math.abs(x))
            + " " + Float.floatToFloat16((float) x) + " " + Float.float16ToFloat((short) k) + " " + Double.toHexString(x) + " " + Math.toIntExact(a % 1000) + " " + Integer.toUnsignedString(k) + " " + Long.remainderUnsigned(a, 10) + " " + Integer.parseUnsignedInt("4000000000");
    }

    /** Characters as Unicode describes them. */
    public static String characters(int cp) {
        int c = Math.floorMod(cp, 0x30000);
        if (c >= 0xD800 && c < 0xE000) c -= 0x800;
        String s = new String(Character.toChars(c));
        return Integer.toHexString(c) + " " + Character.getType(c) + " " + Character.isLetter(c) + Character.isDigit(c) + Character.isWhitespace(c) + Character.isJavaIdentifierStart(c) + Character.isEmoji(c)
            + " " + Character.UnicodeScript.of(c) + " " + Character.UnicodeBlock.of(c) + " " + Character.getNumericValue(c) + " " + Character.getDirectionality(c) + " " + Character.isMirrored(c)
            + " " + Integer.toHexString(Character.toUpperCase(c)) + " " + Integer.toHexString(Character.toTitleCase(c)) + " " + s.toUpperCase(java.util.Locale.ROOT).length() + " " + s.toLowerCase(java.util.Locale.forLanguageTag("tr")).codePointAt(0)
            + " " + Character.charCount(c) + " " + Character.getName(c);
    }

    /** Text in pieces. */
    public static String strings(String s, int k) {
        String t = "  " + s + "\tLine one\n    Line two\n  \n" + k + ",a;b ,c  ";
        StringTokenizer tok = new StringTokenizer(t, ",; \t\n", (k & 1) == 0);
        StringJoiner j = new StringJoiner("|", "<", ">").setEmptyValue("empty");
        while (tok.hasMoreTokens()) j.add(tok.nextToken().strip());
        Scanner sc = new Scanner("12 0x1F 3.5 true word 99999999999 -7\nnext line").useLocale(java.util.Locale.ROOT);
        String scanned = sc.nextInt() + " " + sc.hasNextInt() + " " + sc.next() + " " + sc.nextDouble() + " " + sc.nextBoolean() + " " + sc.hasNextInt() + " " + sc.next() + " " + sc.nextLong() + " " + sc.nextInt() + " [" + sc.nextLine() + "] " + sc.nextLine();
        return j + " " + t.strip().lines().count() + " " + t.stripIndent().length() + " " + t.indent(2).length() + " " + "a\\tb\\101\\n".translateEscapes().length() + " " + t.isBlank() + " " + "ab".repeat(k & 3)
            + " " + String.join("/", t.split("\\s+", 4)).length() + " " + t.chars().filter(Character::isUpperCase).count() + " " + "%s:%5d:%-5s:%08.3f:%x:%c:%b:%,d".formatted(s, k, "l", k / 7.0, k, 'c', null, 1234567 + k)
            + " " + scanned + " " + new StringBuilder(s).reverse().insert(0, k).deleteCharAt(0).repeat("z", 2).compareTo(new StringBuilder("m"));
    }

    /** Streams: gatherers and collectors. */
    public static String streams(int n, int k) {
        int m = 5 + Math.floorMod(n, 20);
        List<Integer> xs = IntStream.range(0, m).map(i -> (i * 37 + k) % 23).boxed().toList();
        return xs.stream().gather(Gatherers.windowFixed(4)).map(w -> w.stream().mapToInt(Integer::intValue).sum()).toList()
            + " " + xs.stream().gather(Gatherers.windowSliding(3)).filter(w -> w.get(0) < w.get(2)).count()
            + " " + xs.stream().gather(Gatherers.scan(() -> 0, Integer::sum)).skip(m - 2).toList()
            + " " + xs.stream().gather(Gatherers.fold(() -> "", (acc, x) -> acc + (x % 10))).findFirst().orElse("-")
            + " " + xs.stream().collect(Collectors.teeing(Collectors.summingInt(x -> x), Collectors.counting(), (s, c) -> s + "/" + c))
            + " " + xs.stream().collect(Collectors.partitioningBy(x -> x % 2 == 0, Collectors.mapping(x -> x / 5, Collectors.toCollection(TreeSet::new))))
            + " " + xs.stream().<Integer>mapMulti((x, sink) -> { if (x % 3 == 0) { sink.accept(x); sink.accept(-x); } }).limit(6).toList()
            + " " + Stream.iterate(1, x -> x < 200, x -> x * 3).takeWhile(x -> x != 81).dropWhile(x -> x < 3).toList()
            + " " + xs.stream().collect(Collectors.groupingBy(x -> x % 3, TreeMap::new, Collectors.averagingInt(x -> x)))
            + " " + xs.stream().sorted(Comparator.comparing((Integer x) -> x % 5).thenComparing(Comparator.reverseOrder())).limit(4).toList()
            + " " + IntStream.rangeClosed(1, 5).summaryStatistics() + " " + xs.stream().mapToInt(x -> x).boxed().collect(Collectors.toUnmodifiableSet()).size();
    }

    /** Checksums and a deflater with a dictionary. */
    public static String checksums(int k) throws Exception {
        byte[] data = new byte[200 + Math.floorMod(k, 300)];
        for (int i = 0; i < data.length; i++) data[i] = (byte) ("the quick brown fox ".charAt(i % 20) + (i / 50) * (k & 1));
        CRC32 crc = new CRC32(); crc.update(data);
        CRC32C crcc = new CRC32C(); crcc.update(data, 3, data.length - 3);
        Adler32 adler = new Adler32(); adler.update(data);
        byte[] dict = "the quick brown fox ".getBytes();
        Deflater d = new Deflater(1 + Math.floorMod(k, 9), (k & 2) != 0);
        d.setDictionary(dict);
        d.setInput(data);
        d.finish();
        byte[] out = new byte[600];
        int n = d.deflate(out);
        Inflater inf = new Inflater((k & 2) != 0);
        inf.setInput(out, 0, n);
        if ((k & 2) != 0) inf.setDictionary(dict);
        byte[] back = new byte[data.length];
        int got = inf.inflate(back);
        if (got == 0 && inf.needsDictionary()) { inf.setDictionary(dict); got = inf.inflate(back); }
        // (how long the compressed form is depends on the library's version: zlib's choice)
        return Long.toHexString(crc.getValue()) + " " + Long.toHexString(crcc.getValue()) + " " + Long.toHexString(adler.getValue()) + " " + (n > 0) + " " + got + " " + Arrays.equals(data, back) + " " + d.getTotalIn() + " " + inf.finished();
    }

    /** Properties written and read, identifiers. */
    public static String properties(int k, String s) throws Exception {
        Properties p = new Properties();
        p.setProperty("key " + k, "value=" + s + "\né");
        p.setProperty("a:b", " lead");
        ByteArrayOutputStream out = new ByteArrayOutputStream();
        p.storeToXML(out, "comment " + k);
        Properties q = new Properties();
        q.load(new java.io.StringReader("# c\nx = 1\\\n   2\ny:3\n! other\nkey\\ " + k + "=v\\u0041\\tz\nempty"));
        Properties r = new Properties();
        r.loadFromXML(new ByteArrayInputStream(out.toByteArray()));
        UUID u = new UUID(k * 0x9E3779B97F4A7C15L, s.hashCode());
        UUID named = UUID.nameUUIDFromBytes(s.getBytes());
        return new TreeMap<>(q) + " " + r.equals(p) + " " + out.size() + " " + u + " " + u.version() + " " + named + " " + named.version() + " " + UUID.fromString(u.toString()).equals(u) + " " + UUID.randomUUID().version()
            + " " + Collections.frequency(new ArrayList<>(q.stringPropertyNames()), "x");
    }
}
