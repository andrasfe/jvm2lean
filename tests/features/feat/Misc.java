package feat;

import java.util.Objects;
import java.util.StringJoiner;

/** Other features: interfaces with generics, static init, synchronized, Object methods, System calls, threads. */
public final class Misc {
    private Misc() {}

    static final int[] TABLE = new int[16];
    static final String GREETING;
    static { for (int i = 0; i < TABLE.length; i++) TABLE[i] = i * i; GREETING = "hi" + TABLE[3]; }
    public static String staticInit(int a) { return GREETING + TABLE[a & 15]; }

    private int counter;
    synchronized int next() { return ++counter; }
    static synchronized int twice(int x) { return 2 * x; }
    public static int sync(int a) { Misc m = new Misc(); int t = 0; for (int i = 0; i < Math.floorMod(a, 8); i++) { synchronized (m) { t += m.next(); } } return t + twice(a); }

    static final class Key implements Cloneable { int a; int[] arr = {1, 2}; Key(int a) { this.a = a; } @Override public boolean equals(Object o) { return o instanceof Key k && k.a == a; } @Override public int hashCode() { return Objects.hash(a, "k"); } @Override public Key clone() { try { Key k = (Key) super.clone(); k.arr = arr.clone(); return k; } catch (CloneNotSupportedException e) { throw new AssertionError(e); } } @Override public String toString() { return "Key" + a; } }
    public static String objects(int a) { Key k = new Key(a); Key c = k.clone(); c.arr[0] = 9; return Objects.equals(k, c) + "|" + Objects.hash(a, null, "x") + "|" + Objects.toString(null) + "|" + Objects.requireNonNullElse(null, "d") + "|" + k.arr[0] + "|" + (k != c) + "|" + Objects.hashCode(null) + "|" + Objects.isNull(k) + k; }
    public static String joiner(int a) { StringJoiner j = new StringJoiner(", ", "{", "}"); j.add("a").add("" + a); j.setEmptyValue("empty"); return j.toString() + j.length(); }
    public static String sysout(int a) { System.out.println("out " + a); System.out.print('c'); System.out.printf("%d%n", a); System.err.println("err"); return "printed"; }
    public static String sysoutOnly(int a) { System.out.println("out " + a); return "printed"; }
    public static long time(int a) { long t = System.currentTimeMillis(); long n = System.nanoTime(); return (t > 0 ? 1 : 0) + (System.nanoTime() >= n ? 1 : 0); }
    public static String properties(int a) { return System.lineSeparator().length() + "|" + (System.getProperty("java.version") != null) + "|" + (System.getProperty("no.such.property.x") == null); }
    public static int identity(int a) { Object o = new Object(), p = new Object(); return (System.identityHashCode(o) == o.hashCode() ? 1 : 0) + (o.equals(p) ? 10 : 0); }
    public static String thread(int a) { int[] box = {0}; Thread t = new Thread(() -> box[0] = a * 2); t.start(); try { t.join(); } catch (InterruptedException e) { return "interrupted"; } return "" + box[0]; }
    public static String threadName(int a) { return Thread.currentThread().getName().isEmpty() ? "empty" : "named"; }
    public static String reflection(int a) throws Exception { return Misc.class.getDeclaredMethod("twice", int.class).invoke(null, a).toString(); }
    public static String forName(int a) throws Exception { Class<?> c = Class.forName(a % 2 == 0 ? "feat.Enums$Color" : "java.util.ArrayList"); return c.getName() + "|" + c.getSimpleName() + "|" + Class.forName("[I").getComponentType() + "|" + Class.forName("[Ljava.lang.String;").getName() + "|" + (Class.forName("feat.Misc") == Misc.class); }
    public static String newInstance(int a) throws Exception { Object o = Class.forName("feat.Misc$Plain").getDeclaredConstructor().newInstance(); Object k = Key.class.getDeclaredConstructor(int.class).newInstance(a); return o.toString() + "|" + k + "|" + Plain.class.getDeclaredConstructors().length; }
    public static final class Plain { int v = 7; public Plain() { v++; } public int twice(int x) { return 2 * x + v; } public static long sum(long x, int y) { return x + y; } private String hidden() { return "h" + v; } @Override public String toString() { return "Plain" + v; } }
    public static String invoke(int a) throws Exception { Plain p = new Plain(); java.lang.reflect.Method tw = Plain.class.getDeclaredMethod("twice", int.class); java.lang.reflect.Method sm = Plain.class.getDeclaredMethod("sum", long.class, int.class); Object r = tw.invoke(p, a); Object s = sm.invoke(null, 5L, a); return r + "|" + s + "|" + (r instanceof Integer) + "|" + tw.getName() + "|" + sm.getReturnType() + "|" + tw.getParameterCount() + "|" + java.lang.reflect.Modifier.isStatic(sm.getModifiers()); }
    public static String invokeThrows(int a) throws Exception { java.lang.reflect.Method m = Exceptions.class.getDeclaredMethod("uncaught", int.class); try { return (String) m.invoke(null, a); } catch (java.lang.reflect.InvocationTargetException e) { return "ITE:" + e.getCause().getMessage(); } }
    public static int methodCount(int a) { return Plain.class.getDeclaredMethods().length + Plain.class.getDeclaredFields().length; }
    public static String classNames(int a) { return int[].class.getName() + "|" + String[][].class.getSimpleName() + "|" + Misc.class.getPackageName() + "|" + Key.class.getName() + "|" + int.class + "|" + Runnable.class.isInterface() + "|" + Integer.class.getSuperclass().getName(); }
    public static String charSequence(String s, int a) { CharSequence cs = a % 2 == 0 ? s : new StringBuilder(s); return cs.length() + "|" + cs.subSequence(0, Math.min(2, cs.length())) + "|" + cs.toString().equals(s) + "|" + String.valueOf(cs).contentEquals(cs); }
    public static String interfaces(int a) { Comparable<String> c = "abc"; Iterable<Integer> it = () -> new java.util.Iterator<>() { int i = 0; public boolean hasNext() { return i < 3; } public Integer next() { return i++ * a; } }; StringBuilder sb = new StringBuilder(); for (int x : it) sb.append(x).append(','); return c.compareTo("abd") + sb.toString(); }
    public static long overflow(int a, long b) { return (long) a * a + (a + Integer.MAX_VALUE) + (b + Long.MAX_VALUE) + (a << 33) + (b >>> 65) + (char) -1 + (byte) 200; }
    public static String hashCodes(String s, int a) { return s.hashCode() + "|" + Integer.hashCode(a) + "|" + Boolean.hashCode(true) + "|" + java.util.Arrays.asList(a, s).hashCode() + "|" + Character.hashCode('x') + "|" + Long.hashCode(a * 3L) + "|" + Objects.hash(); }
    public static String runtime(int a) { return Runtime.getRuntime().availableProcessors() > 0 ? "cpus" : "none"; }
    public static String uuidLike(int a) { java.util.UUID u = new java.util.UUID(a * 31L, a); return u.toString() + u.version(); }
    public static String localeDate(int a) { return java.time.Duration.ofSeconds(a).toString() + java.time.LocalDate.of(2024, 2, Math.floorMod(a, 28) + 1).plusDays(a).getDayOfWeek(); }
    public static String regex(String s) { return s.matches("[a-z]+") + "|" + s.replaceAll("[aeiou]", "*") + "|" + java.util.regex.Pattern.compile("(\\w)(\\d+)").matcher(s + "x12").find(); }
    public static String base64(String s) { return java.util.Base64.getEncoder().encodeToString(s.getBytes(java.nio.charset.StandardCharsets.UTF_8)) + new String(s.getBytes(java.nio.charset.StandardCharsets.UTF_8), java.nio.charset.StandardCharsets.UTF_8).length(); }
    public static String atomics(int a) { java.util.concurrent.atomic.AtomicInteger n = new java.util.concurrent.atomic.AtomicInteger(a); n.incrementAndGet(); n.compareAndSet(a + 1, 7); java.util.concurrent.atomic.AtomicLong l = new java.util.concurrent.atomic.AtomicLong(); l.addAndGet(a); return n.get() + "|" + l + "|" + n.getAndAdd(3) + n; }
    public static String concurrentMap(int a) { java.util.concurrent.ConcurrentHashMap<Integer, Integer> m = new java.util.concurrent.ConcurrentHashMap<>(); for (int i = 0; i < 5; i++) m.merge(i * a % 3, 1, Integer::sum); return m.toString(); }
    public static String optionalInts(int a) { java.util.OptionalInt o = a > 0 ? java.util.OptionalInt.of(a) : java.util.OptionalInt.empty(); return o.orElse(-1) + "" + o.isPresent(); }
    public static String scanner(String s) { java.util.Scanner sc = new java.util.Scanner(s + " 12 x"); StringBuilder sb = new StringBuilder(); while (sc.hasNext()) sb.append(sc.hasNextInt() ? "i" + sc.nextInt() : "s" + sc.next()).append(';'); return sb.toString(); }

    public static String memory(int a) {
        Runtime r = Runtime.getRuntime();
        return (r.totalMemory() >= 0) + "/" + (r.maxMemory() >= 0) + "/" + (r.freeMemory() >= 0) + "/" + (r.availableProcessors() > 0);
    }

    static String widened(long l, long m, double d, float f, int i) {
        return l + "/" + m + "/" + d + "/" + f + "/" + i;
    }

    /** Method.invoke unwraps the arguments and widens them to the parameter types. */
    public static String invokeWiden(int a) throws Exception {
        java.lang.reflect.Method m = Misc.class.getDeclaredMethod("widened", long.class, long.class, double.class, float.class, int.class);
        return (String) m.invoke(null, Short.valueOf((short) -a), Integer.valueOf(-a - 1), Integer.valueOf(-a), Byte.valueOf((byte) a),
            Character.valueOf((char) ('a' + (a & 7))));
    }

    public static String assignableFrom(int a) {
        Class<?>[] cs = {Object.class, Number.class, Integer.class, int.class, Comparable.class, int[].class, Object[].class,
            String[].class, long.class, Cloneable.class, CharSequence.class, String.class};
        Class<?> x = cs[(a & 0x7fffffff) % cs.length];
        StringBuilder sb = new StringBuilder(x.getSimpleName()).append(':');
        for (Class<?> c : cs) sb.append(c.isAssignableFrom(x) ? '1' : '0');
        return sb.toString();
    }
}
