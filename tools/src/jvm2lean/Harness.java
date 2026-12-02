package jvm2lean;

import java.io.IOException;
import java.io.PrintWriter;
import java.lang.classfile.ClassFile;
import java.lang.classfile.ClassHierarchyResolver;
import java.lang.classfile.ClassModel;
import java.lang.classfile.ClassTransform;
import java.lang.classfile.CodeBuilder;
import java.lang.classfile.CodeElement;
import java.lang.classfile.CodeTransform;
import java.lang.classfile.Label;
import java.lang.classfile.instruction.BranchInstruction;
import java.lang.classfile.instruction.LabelTarget;
import java.lang.classfile.instruction.LookupSwitchInstruction;
import java.lang.classfile.instruction.SwitchCase;
import java.lang.classfile.instruction.TableSwitchInstruction;
import java.lang.constant.ClassDesc;
import java.lang.constant.ConstantDescs;
import java.lang.constant.MethodTypeDesc;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SplittableRandom;
import java.util.TreeMap;
import java.util.TreeSet;

import jvm2lean.Analysis.Status;
import jvm2lean.Ir.MethodIr;

/**
 * Runs transcribed methods on a real JVM and records the outcomes in the format that
 * {@code Run/Text.lean} prints for the Lean model.  Inputs are generated from a fixed seed.
 *
 * <p>Only methods classified MODELED are executed: by construction they contain nothing but
 * arithmetic, array accesses, calls to other such methods and throws of JDK exceptions.
 */
public final class Harness {
    private static final long TICKS = 40_000;
    /** The bound on a run of the model: of the depth of its calls on the machine with one
     *  thread, of the number of its steps on the machine with several (a TLS handshake, with the
     *  JDK's own arithmetic, is 10^8 instructions). */
    private static final String FUEL = "1000000000";

    private final Path classesDir;
    private final Analysis an;
    private final long seed;
    private final int perMethod;
    private final List<Path> deps;

    public Harness(Path classesDir, Analysis an, long seed, int perMethod, List<Path> deps) {
        this.classesDir = classesDir;
        this.an = an;
        this.seed = seed;
        this.perMethod = perMethod;
        this.deps = deps;
    }

    private static URL[] urls(List<Path> jars) throws java.net.MalformedURLException {
        URL[] u = new URL[jars.size()];
        for (int i = 0; i < u.length; i++) u[i] = jars.get(i).toUri().toURL();
        return u;
    }

    // ---- class loading --------------------------------------------------------------

    /** Loads subject classes from the classes directory, optionally instrumented with budget ticks. */
    private static final class SubjectLoader extends ClassLoader {
        private final Path dir;
        private final boolean instrument;
        private final ClassFile cf;

        SubjectLoader(Path dir, ClassLoader parent, boolean instrument) {
            super(parent);
            this.dir = dir;
            this.instrument = instrument;
            ClassHierarchyResolver r = ClassHierarchyResolver.ofResourceParsing(cd -> {
                String ds = cd.descriptorString();
                Path p = dir.resolve(ds.substring(1, ds.length() - 1) + ".class");
                try {
                    return Files.exists(p) ? Files.newInputStream(p) : null;
                } catch (IOException e) {
                    return null;
                }
            }).orElse(ClassHierarchyResolver.defaultResolver());
            this.cf = ClassFile.of(ClassFile.ClassHierarchyResolverOption.of(r));
        }

        @Override
        protected Class<?> findClass(String name) throws ClassNotFoundException {
            Path p = dir.resolve(name.replace('.', '/') + ".class");
            if (!Files.exists(p)) throw new ClassNotFoundException(name);
            try {
                byte[] b = Files.readAllBytes(p);
                if (instrument) b = instrument(cf, b);
                return defineClass(name, b, 0, b.length);
            } catch (IOException e) {
                throw new ClassNotFoundException(name, e);
            }
        }
    }

    private static final ClassDesc BUDGET = ClassDesc.of("jvm2lean.Budget");
    private static final MethodTypeDesc VOID = MethodTypeDesc.of(ConstantDescs.CD_void);

    /** Insert {@code Budget.tick()} at every method entry and before every backward branch. */
    static byte[] instrument(ClassFile cf, byte[] bytes) {
        ClassModel cm = cf.parse(bytes);
        CodeTransform ct = CodeTransform.ofStateful(() -> new CodeTransform() {
            private final Set<Label> seen = new HashSet<>();

            @Override
            public void atStart(CodeBuilder b) {
                b.invokestatic(BUDGET, "tick", VOID);
            }

            @Override
            public void accept(CodeBuilder b, CodeElement e) {
                if (e instanceof LabelTarget lt) seen.add(lt.label());
                boolean back = false;
                if (e instanceof BranchInstruction br) back = seen.contains(br.target());
                if (e instanceof TableSwitchInstruction ts) back = backward(ts.defaultTarget(), ts.cases());
                if (e instanceof LookupSwitchInstruction ls) back = backward(ls.defaultTarget(), ls.cases());
                if (back) b.invokestatic(BUDGET, "tick", VOID);
                b.with(e);
            }

            private boolean backward(Label def, List<SwitchCase> cases) {
                if (seen.contains(def)) return true;
                for (SwitchCase c : cases) if (seen.contains(c.target())) return true;
                return false;
            }
        });
        return cf.transformClass(cm, ClassTransform.transformingMethodBodies(ct));
    }

    // ---- input generation -----------------------------------------------------------

    private static final int[] INTS = {
        0, 1, -1, 2, -2, 3, 4, 5, 7, 8, 9, 10, 12, 15, 16, 17, 31, 32, 33, 63, 64, 100, 127, 128, 255, 256,
        1000, 4096, 32767, 32768, 46340, 46341, 65535, 65536, 1 << 30, Integer.MAX_VALUE, Integer.MAX_VALUE - 1,
        Integer.MIN_VALUE, Integer.MIN_VALUE + 1, 0x55555555, 0xAAAAAAAA, -100, -128, -129, -32768, -65536};
    private static final long[] LONGS = {
        0, 1, -1, 2, -2, 3, 5, 7, 10, 16, 31, 32, 33, 63, 64, 100, 255, 256, 65535, 65536, 1L << 31, (1L << 31) - 1,
        -(1L << 31), 1L << 32, (1L << 32) - 1, 3037000499L, 3037000500L, 1L << 62, Long.MAX_VALUE, Long.MAX_VALUE - 1,
        Long.MIN_VALUE, Long.MIN_VALUE + 1, 0x5555555555555555L, 0xAAAAAAAAAAAAAAAAL, -100, 1000000007L, 998244353L};

    /** Interesting {@code float} bit patterns: zeros, ones, infinities, NaN, subnormals, limits, rounding ties. */
    static final int[] FBITS = {
        0, 0x80000000, 0x3f800000, 0xbf800000, 0x40000000, 0x3f000000, 0x40400000, 0x41200000, 0x7f800000,
        0xff800000, 0x7fc00000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x3eaaaaab,
        0x40490fdb, 0x4b800000, 0x4b7fffff, 0x4f000000, 0xcf000000, 0x4effffff, 0x5f000000, 0xdf000000,
        0x5effffff, 0x3fc00000, 0x40200000, 0x33800000, 0x34000000, 0x3f7fffff, 0x3f800001, 0xc2c80000,
        0x42c80000, 0x3dcccccd, 0x00000002, 0x7f000000, 0x00ffffff, 0x41c80000};
    /** Interesting {@code double} bit patterns. */
    static final long[] DBITS = {
        0L, 0x8000000000000000L, 0x3ff0000000000000L, 0xbff0000000000000L, 0x4000000000000000L,
        0x3fe0000000000000L, 0x4008000000000000L, 0x4024000000000000L, 0x7ff0000000000000L,
        0xfff0000000000000L, 0x7ff8000000000000L, 1L, 0x8000000000000001L, 0x000fffffffffffffL,
        0x0010000000000000L, 0x7fefffffffffffffL, 0xffefffffffffffffL, 0x3fd5555555555555L,
        0x400921fb54442d18L, 0x4330000000000000L, 0x432fffffffffffffL, 0x41e0000000000000L,
        0xc1e0000000000000L, 0x41dfffffffc00000L, 0x43e0000000000000L, 0xc3e0000000000000L,
        0x43dfffffffffffffL, 0x3ff8000000000000L, 0x4004000000000000L, 0x3ca0000000000000L,
        0x3cb0000000000000L, 0x3fefffffffffffffL, 0x3ff0000000000001L, 0xc059000000000000L,
        0x4059000000000000L, 0x3fb999999999999aL, 0x36a0000000000000L, 0x47efffffe0000000L,
        0x47effffff0000000L, 0x3690000000000000L, 0x4039000000000000L, 0x3810000000000000L};

    static float genFloat(SplittableRandom r, int k) {
        if (k < FBITS.length) return Float.intBitsToFloat(FBITS[k]);
        switch (r.nextInt(6)) {
            case 0: return r.nextInt(-20, 21);
            case 1: return r.nextInt(-2000, 2001) / 8.0f;
            case 2: return Float.intBitsToFloat(FBITS[r.nextInt(FBITS.length)]);
            case 3: return (float) (r.nextDouble() * 200 - 100);
            case 4: return Float.intBitsToFloat(FBITS[r.nextInt(FBITS.length)] ^ r.nextInt(8));
            default: return Float.intBitsToFloat(r.nextInt());
        }
    }

    static double genDouble(SplittableRandom r, int k) {
        if (k < DBITS.length) return Double.longBitsToDouble(DBITS[k]);
        switch (r.nextInt(6)) {
            case 0: return r.nextInt(-20, 21);
            case 1: return r.nextInt(-2000, 2001) / 8.0;
            case 2: return Double.longBitsToDouble(DBITS[r.nextInt(DBITS.length)]);
            case 3: return r.nextDouble() * 200 - 100;
            case 4: return Double.longBitsToDouble(DBITS[r.nextInt(DBITS.length)] ^ r.nextInt(8));
            default: return Double.longBitsToDouble(r.nextLong());
        }
    }

    private static int genInt(SplittableRandom r, int k) {
        if (k < INTS.length) return INTS[k];
        switch (r.nextInt(5)) {
            case 0: return r.nextInt(-20, 21);
            case 1: return r.nextInt(-2000, 2001);
            case 2: return INTS[r.nextInt(INTS.length)];
            case 3: return r.nextInt(0, 64);
            default: return r.nextInt();
        }
    }

    private static long genLong(SplittableRandom r, int k) {
        if (k < LONGS.length) return LONGS[k];
        switch (r.nextInt(5)) {
            case 0: return r.nextLong(-20, 21);
            case 1: return r.nextLong(-100000, 100001);
            case 2: return LONGS[r.nextInt(LONGS.length)];
            case 3: return r.nextInt();
            default: return r.nextLong();
        }
    }

    /** Element generator for arrays: small values most of the time, so that algorithms do real work. */
    private static long genElem(SplittableRandom r, int style) {
        switch (style) {
            case 0: return r.nextInt(-9, 10);
            case 1: return r.nextInt(0, 6);
            case 2: return r.nextInt(-1000, 1001);
            case 3: return INTS[r.nextInt(INTS.length)];
            default: return r.nextInt(1, 50);
        }
    }

    private static Object genArray(Class<?> comp, SplittableRandom r, int k) {
        if (k == 3) return null;
        int len = k == 0 ? 0 : k == 1 ? 1 : k == 2 ? 2 : r.nextInt(0, 9) + (r.nextInt(8) == 0 ? r.nextInt(0, 24) : 0);
        int style = r.nextInt(5);
        long[] vals = new long[len];
        for (int i = 0; i < len; i++) vals[i] = genElem(r, style);
        int shape = r.nextInt(4);
        if (shape == 1) java.util.Arrays.sort(vals);
        if (shape == 2) {
            java.util.Arrays.sort(vals);
            for (int i = 0; i < len / 2; i++) {
                long t = vals[i];
                vals[i] = vals[len - 1 - i];
                vals[len - 1 - i] = t;
            }
        }
        Object arr = java.lang.reflect.Array.newInstance(comp, len);
        for (int i = 0; i < len; i++) {
            long v = vals[i];
            if (comp == float.class) {
                java.lang.reflect.Array.setFloat(arr, i, style == 3 ? genFloat(r, 1000) : shape == 3 ? v / 4.0f : v);
            } else if (comp == double.class) {
                java.lang.reflect.Array.setDouble(arr, i, style == 3 ? genDouble(r, 1000) : shape == 3 ? v / 4.0 : v);
            } else if (comp == int.class) java.lang.reflect.Array.setInt(arr, i, (int) v);
            else if (comp == long.class) java.lang.reflect.Array.setLong(arr, i, style == 3 ? LONGS[r.nextInt(LONGS.length)] : v);
            else if (comp == boolean.class) java.lang.reflect.Array.setBoolean(arr, i, (v & 1) != 0);
            else if (comp == byte.class) java.lang.reflect.Array.setByte(arr, i, (byte) v);
            else if (comp == short.class) java.lang.reflect.Array.setShort(arr, i, (short) v);
            else java.lang.reflect.Array.setChar(arr, i, (char) (style == 3 ? v : 'a' + Math.floorMod(v, 26)));
        }
        return arr;
    }

    private static final String[] STRS = {
        "", "a", "abc", "hello", "Hello, World", "racecar", "12345", "-42", "3.14", " ", "aA", "zzz", "é", "中文",
        "a b c", "0", "madam", "listen", "silent", "()[]{}", "A man a plan", "\uD83D\uDE00", "x\ny", "TRUE"};

    static Object genArg(Class<?> t, SplittableRandom r, int k) {
        if (t == String.class) return k % 11 == 10 ? null : k < STRS.length ? STRS[k] : STRS[r.nextInt(STRS.length)];
        if (t == int.class) return genInt(r, k);
        if (t == long.class) return genLong(r, k);
        if (t == float.class) return genFloat(r, k);
        if (t == double.class) return genDouble(r, k);
        if (t == boolean.class) return (k & 1) == 1;
        if (t == byte.class) return (byte) genInt(r, k);
        if (t == short.class) return (short) genInt(r, k);
        if (t == char.class) return k < 8 ? "aZ09 \0￿+".charAt(k) : (char) (r.nextBoolean() ? 32 + r.nextInt(95) : r.nextInt(65536));
        if (t.isArray()) return genArray(t.getComponentType(), r, k);
        throw new IllegalArgumentException(t.toString());
    }

    /** Parameter types the harness can generate; any return type can be rendered. */
    static boolean supportedType(Class<?> t, boolean asReturn) {
        if (asReturn) return true;
        if (t == void.class) return false;
        if (t.isPrimitive() || t == String.class) return true;
        return t.isArray() && t.getComponentType().isPrimitive();
    }

    // ---- rendering ------------------------------------------------------------------

    static String kind(Class<?> comp) {
        if (comp == boolean.class) return "bool";
        return comp.getName();
    }

    /** Arrays longer than this make a run inconclusive (they are not worth comparing element-wise). */
    private static final int MAX_ARRAY = 2000;

    private static final class TooLarge extends RuntimeException {
        private static final long serialVersionUID = 1L;
    }

    static String showArray(Object arr) {
        Class<?> c = arr.getClass().getComponentType();
        int n = java.lang.reflect.Array.getLength(arr);
        if (n > MAX_ARRAY) throw new TooLarge();
        StringBuilder sb = new StringBuilder(c == long.class ? "larr " + n : c == double.class ? "darr " + n
            : "iarr " + kind(c) + " " + n);
        for (int i = 0; i < n; i++) {
            sb.append(' ');
            if (c == long.class) sb.append(java.lang.reflect.Array.getLong(arr, i));
            else if (c == double.class) sb.append(Double.doubleToLongBits(java.lang.reflect.Array.getDouble(arr, i)));
            else if (c == float.class) sb.append(Float.floatToIntBits(java.lang.reflect.Array.getFloat(arr, i)));
            else if (c == boolean.class) sb.append(java.lang.reflect.Array.getBoolean(arr, i) ? 1 : 0);
            else if (c == char.class) sb.append((int) java.lang.reflect.Array.getChar(arr, i));
            else sb.append(java.lang.reflect.Array.getInt(arr, i));
        }
        return sb.toString();
    }

    /** One-line rendering of an object; mirror of {@code showAt} in Run/Text.lean. */
    static String show(Object v, int depth) {
        if (v instanceof String s) return "str " + Ir.hex(s);
        Class<?> c = v.getClass();
        if (c.isArray()) {
            if (c.getComponentType().isPrimitive()) return showArray(v);
            Object[] a = (Object[]) v;
            if (a.length > MAX_ARRAY) throw new TooLarge();
            if (depth == 0) return "rarr " + a.length + " ...";
            StringBuilder sb = new StringBuilder("rarr " + a.length);
            for (Object e : a) sb.append(" [").append(e == null ? "null" : show(e, depth - 1)).append("]");
            return sb.toString();
        }
        // the name of a class generated at run time (a lambda) is not specified
        return c.isHidden() ? "obj <hidden>" : "obj " + c.getName().replace('.', '/');
    }

    static String showArg(Object a, Class<?> t) {
        if (a == null) return "null";
        if (t == String.class) return "str " + Ir.hex((String) a);
        if (t == int.class) return "int " + a;
        if (t == long.class) return "long " + a;
        if (t == float.class) return "float " + Float.floatToIntBits((Float) a);
        if (t == double.class) return "double " + Double.doubleToLongBits((Double) a);
        if (t == boolean.class) return "int " + ((Boolean) a ? 1 : 0);
        if (t == byte.class) return "int " + a;
        if (t == short.class) return "int " + a;
        if (t == char.class) return "int " + (int) (Character) a;
        return showArray(a);
    }

    static String showArrays(Object[] args) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < args.length; i++) {
            if (args[i] != null && args[i].getClass().isArray()) sb.append(" | a").append(i).append(' ').append(showArray(args[i]));
        }
        return sb.toString();
    }

    static String showReturn(Object v, Class<?> rt) {
        return showReturn(v, rt, new Dump());
    }

    /** The objects met so far in the dumps of one outcome, numbered in the order of meeting. */
    static final class Dump {
        final java.util.IdentityHashMap<Object, Integer> seen = new java.util.IdentityHashMap<>();
    }

    private static final int DUMP_OBJECTS = 64;
    private static final int DUMP_ELEMENTS = 32;
    static final int DUMP_DEPTH = 8;

    /** Is the class one of the application (the subject or its libraries), not of the JDK? */
    static boolean ofApplication(Class<?> c) {
        ClassLoader l = c.getClassLoader();
        return l != null && l != ClassLoader.getPlatformClassLoader() && l != Harness.class.getClassLoader();
    }

    /**
     * Classes of the JDK that are shown by some of their fields: the ones that make up the
     * structure of a collection (not caches and counters).  Mirror of {@code structure_} in
     * Run/Text.lean.
     */
    private static final Map<String, Set<String>> STRUCTURE = Map.ofEntries(
        Map.entry("java.util.ArrayList", Set.of("elementData", "size")),
        Map.entry("java.util.LinkedList", Set.of("size", "first")),
        Map.entry("java.util.LinkedList$Node", Set.of("item", "next")),
        Map.entry("java.util.ArrayDeque", Set.of("elements", "head", "tail")),
        Map.entry("java.util.Vector", Set.of("elementData", "elementCount")),
        Map.entry("java.util.PriorityQueue", Set.of("queue", "size")),
        Map.entry("java.util.HashMap", Set.of("table", "size")),
        Map.entry("java.util.HashMap$Node", Set.of("hash", "key", "value", "next")),
        Map.entry("java.util.HashSet", Set.of("map")),
        Map.entry("java.util.TreeMap", Set.of("root", "size")),
        Map.entry("java.util.TreeMap$Entry", Set.of("key", "value", "left", "right")),
        Map.entry("java.util.TreeSet", Set.of("m")),
        Map.entry("java.util.Optional", Set.of("value")),
        Map.entry("java.math.BigInteger", Set.of("signum", "mag")),
        Map.entry("java.util.concurrent.atomic.AtomicInteger", Set.of("value")),
        Map.entry("java.util.concurrent.atomic.AtomicLong", Set.of("value")));

    /** The instance fields an object is shown by: those the classes of the application declare
     *  and the listed ones of the classes of {@link #STRUCTURE}; superclasses first, in the
     *  order of the class file. */
    private static List<java.lang.reflect.Field> appFields(Class<?> c) {
        List<Class<?>> chain = new ArrayList<>();
        for (Class<?> k = c; k != null; k = k.getSuperclass()) chain.add(0, k);
        List<java.lang.reflect.Field> out = new ArrayList<>();
        for (Class<?> k : chain) {
            Set<String> listed = ofApplication(k) ? null : STRUCTURE.get(k.getName());
            if (!ofApplication(k) && listed == null) continue;
            for (java.lang.reflect.Field f : k.getDeclaredFields()) {
                if (!Modifier.isStatic(f.getModifiers()) && (listed == null || listed.contains(f.getName()))) out.add(f);
            }
        }
        return out;
    }

    private static void dumpPrim(Object v, Class<?> t, StringBuilder sb) {
        if (t == long.class) sb.append((long) (Long) v).append('L');
        // (every NaN is the same value: which of its bit patterns a NaN has is not part of the
        // model's values, only of what Double.doubleToRawLongBits answers)
        else if (t == float.class) sb.append('f').append(Float.floatToIntBits((Float) v));
        else if (t == double.class) sb.append('d').append(Double.doubleToLongBits((Double) v));
        else if (t == boolean.class) sb.append((Boolean) v ? 1 : 0);
        else if (t == char.class) sb.append((int) (Character) v);
        else sb.append(((Number) v).intValue());
    }

    private static Class<?> unboxed(Class<?> c) {
        if (c == Integer.class) return int.class;
        if (c == Long.class) return long.class;
        if (c == Short.class) return short.class;
        if (c == Byte.class) return byte.class;
        if (c == Character.class) return char.class;
        if (c == Boolean.class) return boolean.class;
        if (c == Float.class) return float.class;
        if (c == Double.class) return double.class;
        return null;
    }

    /**
     * What an object looks like: the fields that classes of the application declare (the
     * fields of JDK classes hold caches and other things that need not be the same), objects
     * numbered in the order in which they are met.  Mirror of {@code dumpVal} in Run/Text.lean.
     */
    static void dump(Object v, Dump d, StringBuilder sb, int depth) {
        if (v == null) {
            sb.append("null");
            return;
        }
        if (v instanceof String s) {
            sb.append('s').append(Ir.hex(s));
            return;
        }
        Integer known = d.seen.get(v);
        if (known != null) {
            sb.append('^').append(known);
            return;
        }
        if (depth == 0 || d.seen.size() >= DUMP_OBJECTS) {
            sb.append("...");
            return;
        }
        int k = d.seen.size();
        d.seen.put(v, k);
        sb.append('#').append(k);
        Class<?> c = v.getClass();
        if (c.isArray()) {
            Class<?> e = c.getComponentType();
            int n = java.lang.reflect.Array.getLength(v);
            sb.append('[').append(e.isPrimitive() ? kind(e) : "ref").append(':').append(n).append(':');
            for (int i = 0; i < Math.min(n, DUMP_ELEMENTS); i++) {
                if (i > 0) sb.append(',');
                if (!e.isPrimitive()) dump(java.lang.reflect.Array.get(v, i), d, sb, depth - 1);
                else if (e == long.class) sb.append(java.lang.reflect.Array.getLong(v, i));
                else if (e == double.class) sb.append(Double.doubleToLongBits(java.lang.reflect.Array.getDouble(v, i)));
                else if (e == float.class) sb.append(Float.floatToIntBits(java.lang.reflect.Array.getFloat(v, i)));
                else if (e == boolean.class) sb.append(java.lang.reflect.Array.getBoolean(v, i) ? 1 : 0);
                else if (e == char.class) sb.append((int) java.lang.reflect.Array.getChar(v, i));
                else sb.append(java.lang.reflect.Array.getInt(v, i));
            }
            if (n > DUMP_ELEMENTS) sb.append(",...");
            sb.append(']');
            return;
        }
        if (c.isHidden()) {
            sb.append("<lambda>");
            return;
        }
        String name = c.getName().replace('.', '/');
        if (v instanceof Enum<?> en) {
            sb.append("E:").append(name).append('.').append(en.name());
            return;
        }
        Class<?> prim = unboxed(c);
        if (prim != null) {
            sb.append("B:");
            dumpPrim(v, prim, sb);
            return;
        }
        List<java.lang.reflect.Field> fs = appFields(c);
        sb.append(name);
        if (fs.isEmpty()) return;
        sb.append('{');
        boolean first = true;
        for (java.lang.reflect.Field f : fs) {
            if (!first) sb.append(',');
            first = false;
            sb.append(f.getName()).append('=');
            Object x;
            try {
                f.setAccessible(true);
                x = f.get(v);
            } catch (ReflectiveOperationException | RuntimeException e) {
                throw new IllegalStateException("cannot read " + f, e);
            }
            if (f.getType().isPrimitive()) dumpPrim(x, f.getType(), sb);
            else dump(x, d, sb, depth - 1);
        }
        sb.append('}');
    }

    /** After the call: the arguments that are arrays ({@code | a<i>}) or objects ({@code | o<i>}). */
    static String showAfter(Object[] built, Recipe[] recipes, Dump d) {
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < built.length; i++) {
            if (built[i] == null) continue;
            if (built[i].getClass().isArray() && built[i].getClass().getComponentType().isPrimitive()) {
                sb.append(" | a").append(i).append(' ').append(showArray(built[i]));
            } else if (recipes != null && recipes[i].isObject()) {
                sb.append(" | o").append(i).append(' ');
                dump(built[i], d, sb, DUMP_DEPTH);
            }
        }
        return sb.toString();
    }

    static String showReturn(Object v, Class<?> rt, Dump d) {
        if (rt == void.class) return "ret void";
        if (v == null) return "ret null";
        if (rt == int.class || rt == byte.class || rt == short.class) return "ret int " + v;
        if (rt == long.class) return "ret long " + v;
        if (rt == float.class) return "ret float " + Float.floatToIntBits((Float) v);
        if (rt == double.class) return "ret double " + Double.doubleToLongBits((Double) v);
        if (rt == boolean.class) return "ret int " + ((Boolean) v ? 1 : 0);
        if (rt == char.class) return "ret int " + (int) (Character) v;
        if (!(v instanceof String) && !v.getClass().isArray()) {
            StringBuilder sb = new StringBuilder("ret obj ");
            dump(v, d, sb, DUMP_DEPTH);
            return sb.toString();
        }
        return "ret " + show(v, 2);
    }

    private static final java.lang.reflect.Field DETAIL;
    static {
        java.lang.reflect.Field f = null;
        try {
            f = Throwable.class.getDeclaredField("detailMessage");
            f.setAccessible(true);
        } catch (ReflectiveOperationException | RuntimeException e) {
            f = null;          // needs --add-opens java.base/java.lang=ALL-UNNAMED
        }
        DETAIL = f;
    }

    /** The class and the detail message field of a thrown exception. */
    static String showThrown(Throwable t) {
        String msg;
        try {
            msg = DETAIL != null ? (String) DETAIL.get(t) : t.getMessage();
        } catch (IllegalAccessException e) {
            msg = t.getMessage();
        }
        return "threw " + t.getClass().getName().replace('.', '/') + " "
            + (msg == null ? "null" : "msg:" + Ir.hex(msg));
    }

    static Object[] copyArgs(Object[] args) {
        Object[] c = new Object[args.length];
        for (int i = 0; i < args.length; i++) {
            Object a = args[i];
            if (a != null && a.getClass().isArray()) {
                int n = java.lang.reflect.Array.getLength(a);
                Object b = java.lang.reflect.Array.newInstance(a.getClass().getComponentType(), n);
                System.arraycopy(a, 0, b, 0, n);
                c[i] = b;
            } else if (a instanceof String str) {
                c[i] = new String(str.toCharArray());       // an object of its own (see Recipe.build)
            } else {
                c[i] = a;
            }
        }
        return c;
    }

    // ---- objects as arguments --------------------------------------------------------

    /**
     * How an argument of a case is made: a value the harness generates; an object, made by a
     * constructor on arguments made in the same way; or an enum constant.
     */
    static final class Recipe {
        static final Recipe NULL = new Recipe(null, null, null, null, null);
        final Object value;
        /** Internal name of the class to instantiate, or of the enum. */
        final String cls;
        final String ctorDesc;
        final Recipe[] args;
        final String constant;
        /** Name of a static method of {@code cls} to call (then {@code ctorDesc} is its descriptor). */
        final String factory;
        /** An array with elements of class {@code cls} (the elements are {@code args}). */
        final boolean array;
        /** The case's argument number {@code same} (over all its calls), already built: the
         *  same object again ({@code target} is its recipe); -1 otherwise. */
        final int same;
        final Recipe target;

        private Recipe(Object value, String cls, String ctorDesc, Recipe[] args, String constant) {
            this(value, cls, ctorDesc, args, constant, null, false);
        }

        private Recipe(Object value, String cls, String ctorDesc, Recipe[] args, String constant, String factory, boolean array) {
            this(value, cls, ctorDesc, args, constant, factory, array, -1, null);
        }

        private Recipe(Object value, String cls, String ctorDesc, Recipe[] args, String constant, String factory, boolean array,
                       int same, Recipe target) {
            this.value = value;
            this.cls = cls;
            this.ctorDesc = ctorDesc;
            this.args = args;
            this.constant = constant;
            this.factory = factory;
            this.array = array;
            this.same = same;
            this.target = target;
        }

        /** The object argument number {@code i} of the case is (an alias). */
        static Recipe same(int i, Recipe target) {
            return new Recipe(null, null, null, null, null, null, false, i, target);
        }

        /** Whether it stands for an object, an array or a string (something an alias may share). */
        boolean isShareable() {
            if (same >= 0) return target.isShareable();
            return cls != null && constant == null || value != null && (value instanceof String || value.getClass().isArray());
        }

        /** What the static method {@code cls.name desc} returns on these arguments. */
        static Recipe call(String cls, String name, String desc, Recipe[] args) {
            return new Recipe(null, cls, desc, args, null, name, false);
        }

        /** A new array with elements of class {@code cls}. */
        static Recipe array(String cls, Recipe[] elems) {
            return new Recipe(null, cls, null, elems, null, null, true);
        }

        static Recipe value(Object v) {
            return v == null ? NULL : new Recipe(v, null, null, null, null);
        }

        static Recipe make(String cls, String ctorDesc, Recipe[] args) {
            return new Recipe(null, cls, ctorDesc, args, null);
        }

        static Recipe constant(String cls, String name) {
            return new Recipe(null, cls, null, null, name);
        }

        boolean isObject() {
            return same >= 0 ? target.isObject() : cls != null;
        }

        /** Make the argument; {@code same} refers to the arguments built before it ({@code tops}). */
        Object build(ClassLoader cl, List<Object> tops) throws ReflectiveOperationException {
            if (same >= 0) return tops.get(same);
            if (cls == null || constant != null) return build(cl);
            // (an object whose constructor arguments may refer to earlier arguments)
            if (array) {
                Object[] es = new Object[args.length];
                for (int i = 0; i < es.length; i++) es[i] = args[i].build(cl, tops);
                Object arr = java.lang.reflect.Array.newInstance(Class.forName(cls.replace('/', '.'), false, cl), es.length);
                for (int i = 0; i < es.length; i++) java.lang.reflect.Array.set(arr, i, es[i]);
                return arr;
            }
            Class<?> c = Class.forName(cls.replace('/', '.'), false, cl);
            Class<?>[] ps = paramTypes(ctorDesc, cl);
            Object[] as = new Object[ps.length];
            for (int i = 0; i < ps.length; i++) as[i] = args[i].build(cl, tops);
            if (factory != null) {
                Method f = c.getDeclaredMethod(factory, ps);
                f.setAccessible(true);
                return f.invoke(null, as);
            }
            java.lang.reflect.Constructor<?> k = c.getDeclaredConstructor(ps);
            k.setAccessible(true);
            return k.newInstance(as);
        }

        /**
         * Make the argument with the classes of {@code cl}.  For an object: the arguments
         * first, then the constructor (which initialises the class), as Run/Text.lean does.
         * An InvocationTargetException is an exception a constructor threw.
         */
        Object build(ClassLoader cl) throws ReflectiveOperationException {
            if (cls == null) {
                if (value != null && value.getClass().isArray()) return copyArgs(new Object[] {value})[0];
                // a string argument is an object of its own, as in the model (Run/Text.lean: a fresh
                // object, not interned): code that compares strings with == must not find two
                // arguments, or an argument and a constant of the program, identical — and one
                // made of the characters, not of another string: that would have the other's
                // hash code if it has computed one (String.hash), which code that reads a
                // string's fields by reflection sees
                if (value instanceof String str) return new String(str.toCharArray());
                return value;
            }
            // (an element type that is an array of primitives is written as its descriptor: "[I")
            Class<?> c = Class.forName(cls.replace('/', '.'), false, cl);
            if (constant != null) {
                java.lang.reflect.Field f = c.getDeclaredField(constant);
                f.setAccessible(true);
                return f.get(null);                // (initialises the class, as getstatic does)
            }
            if (array) {
                Object[] es = new Object[args.length];
                for (int i = 0; i < es.length; i++) es[i] = args[i].build(cl);
                Object arr = java.lang.reflect.Array.newInstance(c, es.length);
                for (int i = 0; i < es.length; i++) java.lang.reflect.Array.set(arr, i, es[i]);
                return arr;
            }
            if (factory != null) {
                Class<?>[] fps = paramTypes(ctorDesc, cl);
                Object[] fas = new Object[fps.length];
                for (int i = 0; i < fps.length; i++) fas[i] = args[i].build(cl);
                Method f = c.getDeclaredMethod(factory, fps);
                f.setAccessible(true);
                return f.invoke(null, fas);
            }
            Class<?>[] ps = paramTypes(ctorDesc, cl);
            Object[] as = new Object[ps.length];
            for (int i = 0; i < ps.length; i++) as[i] = args[i].build(cl);
            java.lang.reflect.Constructor<?> k = c.getDeclaredConstructor(ps);
            k.setAccessible(true);
            return k.newInstance(as);
        }

        /** The lines of a cases file that describe the argument, for a parameter of type {@code t}. */
        void lines(Class<?> t, Analysis an, ClassLoader cl, List<String> out) throws ClassNotFoundException {
            if (same >= 0) {
                out.add("same " + same);
                return;
            }
            if (cls == null) {
                // (a string may stand for a parameter of a more general type)
                out.add(value instanceof String str ? "str " + Ir.hex(str) : showArg(value, t));
                return;
            }
            if (constant != null) {
                out.add("static " + an.cls(cls) + " " + Ir.hex(constant));
                return;
            }
            if (array) {
                out.add("rarr " + (cls.startsWith("[") ? cls : "L" + an.cls(cls)) + " " + args.length);
                Class<?> e = Class.forName(cls.replace('/', '.'), false, cl);
                for (Recipe a : args) a.lines(e, an, cl, out);
                return;
            }
            if (factory != null) {
                out.add("scall " + an.cls(cls) + " " + an.method(cls + "." + factory + ":" + ctorDesc) + " " + args.length);
                Class<?>[] fps = paramTypes(ctorDesc, cl);
                for (int i = 0; i < args.length; i++) args[i].lines(fps[i], an, cl, out);
                return;
            }
            out.add("new " + an.cls(cls) + " " + an.method(cls + ".<init>:" + ctorDesc) + " " + args.length);
            Class<?>[] ps = paramTypes(ctorDesc, cl);
            for (int i = 0; i < args.length; i++) args[i].lines(ps[i], an, cl, out);
        }
    }

    /** Invoke and render the outcome; {@code null} if the run is not comparable (reason in {@code why}). */
    static String run(Method m, Object[] args, String[] why) {
        return run(m, args, null, null, why);
    }

    /** The reason a throwable makes a run not comparable, or null. */
    private static String notComparable(Throwable t) {
        if (t instanceof Budget.Exceeded) return "budget";
        if (t instanceof VirtualMachineError) return "resource:" + t.getClass().getSimpleName();
        if (t instanceof LinkageError) return "linkage:" + t.getClass().getSimpleName();
        return null;
    }

    /**
     * With {@code recipes}: build the receiver (of an instance method) and the arguments from
     * them with the classes of {@code cl}, then invoke.  An exception a constructor throws
     * while they are built is the outcome of the run.
     */
    static String run(Method m, Object[] args, Recipe[] recipes, ClassLoader cl, String[] why) {
        Object[] built = args;
        Object recv = null;
        try {
            if (recipes != null) {
                built = new Object[recipes.length];
                try {
                    for (int i = 0; i < recipes.length; i++) built[i] = recipes[i].build(cl);
                } catch (InvocationTargetException e) {
                    Throwable t = e.getCause();
                    why[0] = notComparable(t);
                    return why[0] != null ? null : showThrown(t);
                }
                boolean st = Modifier.isStatic(m.getModifiers());
                recv = st ? null : built[0];
                args = st ? built : java.util.Arrays.copyOfRange(built, 1, built.length);
            }
            Object v = m.invoke(recv, args);
            Dump d = new Dump();
            return showReturn(v, m.getReturnType(), d) + showAfter(built, recipes, d);
        } catch (InvocationTargetException e) {
            Throwable t = e.getCause();
            why[0] = notComparable(t);
            if (why[0] != null) return null;
            try {
                return showThrown(t) + showAfter(built, recipes, new Dump());
            } catch (TooLarge big) {
                why[0] = "large-array";
                return null;
            }
        } catch (TooLarge e) {
            why[0] = "large-array";
            return null;
        } catch (VirtualMachineError e) {
            why[0] = "resource:" + e.getClass().getSimpleName();
            return null;
        } catch (ReflectiveOperationException | RuntimeException | LinkageError e) {
            why[0] = (e instanceof LinkageError ? "linkage:" : "harness:") + e;
            return null;
        }
    }

    /**
     * A case of several calls (a sequence), or of arguments that are the same object (aliases):
     * each call's arguments are built before it, after the calls before it, and may be
     * arguments built before (Recipe.same); the outcome is that of the last call, or of the
     * first that does not return, then the arguments of all the calls as they are then.  As
     * Run/Text.lean's caseScript does.
     */
    static String runCalls(Method[] ms, Recipe[][] rs, ClassLoader cl, String[] why) {
        List<Object> tops = new ArrayList<>();
        List<Recipe> topRecipes = new ArrayList<>();
        try {
            Object v = null;
            for (int c = 0; c < ms.length; c++) {
                int before = tops.size();
                Object[] built = new Object[rs[c].length];
                try {
                    for (int i = 0; i < built.length; i++) {
                        built[i] = rs[c][i].build(cl, tops);
                        tops.add(built[i]);
                        topRecipes.add(rs[c][i]);
                    }
                } catch (InvocationTargetException e) {
                    Throwable t = e.getCause();
                    why[0] = notComparable(t);
                    if (why[0] != null) return null;
                    // (the arguments of the calls before: those of this call are not all there)
                    return showThrown(t) + showAfter(tops.subList(0, before).toArray(),
                        topRecipes.subList(0, before).toArray(new Recipe[0]), new Dump());
                }
                boolean st = Modifier.isStatic(ms[c].getModifiers());
                Object recv = st ? null : built[0];
                Object[] args = st ? built : java.util.Arrays.copyOfRange(built, 1, built.length);
                try {
                    v = ms[c].invoke(recv, args);
                } catch (InvocationTargetException e) {
                    Throwable t = e.getCause();
                    why[0] = notComparable(t);
                    if (why[0] != null) return null;
                    return showThrown(t) + showAfter(tops.toArray(), topRecipes.toArray(new Recipe[0]), new Dump());
                }
            }
            Dump d = new Dump();
            return showReturn(v, ms[ms.length - 1].getReturnType(), d) + showAfter(tops.toArray(), topRecipes.toArray(new Recipe[0]), d);
        } catch (TooLarge e) {
            why[0] = "large-array";
            return null;
        } catch (VirtualMachineError e) {
            why[0] = "resource:" + e.getClass().getSimpleName();
            return null;
        } catch (ReflectiveOperationException | RuntimeException | LinkageError e) {
            why[0] = (e instanceof LinkageError ? "linkage:" : "harness:") + e;
            return null;
        }
    }

    // ---- driver ---------------------------------------------------------------------

    private static Class<?>[] paramTypes(MethodIr m, ClassLoader cl) throws ClassNotFoundException {
        return paramTypes(m.desc, cl);
    }

    private static Class<?>[] paramTypes(String desc, ClassLoader cl) throws ClassNotFoundException {
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(desc);
        Class<?>[] ps = new Class<?>[mt.parameterCount()];
        for (int i = 0; i < ps.length; i++) ps[i] = toClass(mt.parameterType(i), cl);
        return ps;
    }

    private static Class<?> toClass(ClassDesc d, ClassLoader cl) throws ClassNotFoundException {
        String s = d.descriptorString();
        switch (s) {
            case "I": return int.class;
            case "J": return long.class;
            case "Z": return boolean.class;
            case "B": return byte.class;
            case "S": return short.class;
            case "C": return char.class;
            case "F": return float.class;
            case "D": return double.class;
            case "V": return void.class;
            default:
                if (s.startsWith("[")) return Class.forName(s.replace('/', '.'), false, cl);
                return Class.forName(s.substring(1, s.length() - 1).replace('/', '.'), false, cl);
        }
    }

    /** Methods whose key matches the system property {@code jvm2lean.skip} are left out. */
    private static final java.util.regex.Pattern SKIP = System.getProperty("jvm2lean.skip") == null ? null
        : java.util.regex.Pattern.compile(System.getProperty("jvm2lean.skip"));

    /** With the system property {@code jvm2lean.subjectOnly}, library methods are not tested directly. */
    private static final boolean SUBJECT_ONLY = System.getProperty("jvm2lean.subjectOnly") != null;

    /**
     * API through which a program reaches the world outside the JVM, other threads, or the state
     * of the JVM that runs the harness: prefixes of {@code owner.method}.
     */
    private static final String[] WORLD = {
        "java/io/File", "java/io/RandomAccessFile", "java/io/Console", "java/nio/file/", "java/nio/channels/",
        "java/net/", "java/lang/ProcessBuilder", "java/lang/Process", "java/lang/Runtime.exec", "java/lang/Runtime.exit",
        "java/lang/Runtime.halt", "java/lang/Runtime.addShutdownHook", "java/lang/Runtime.load",
        "java/lang/System.exit", "java/lang/System.setIn", "java/lang/System.setOut", "java/lang/System.setErr",
        "java/lang/System.setProperty", "java/lang/System.setProperties", "java/lang/System.clearProperty",
        "java/lang/System.load", "java/lang/System.console", "java/lang/Thread.start", "java/lang/Thread.sleep",
        "java/lang/Thread.setDaemon", "java/lang/Thread.interrupt", "java/lang/Object.wait",
        "java/util/concurrent/Executors", "java/util/concurrent/ThreadPoolExecutor", "java/util/concurrent/ForkJoinPool",
        "java/util/concurrent/CompletableFuture", "java/util/concurrent/ScheduledThreadPoolExecutor",
        "java/util/Timer", "java/util/Locale.setDefault", "java/util/TimeZone.setDefault",
        "javax/", "java/awt/", "java/applet/", "java/sql/", "java/rmi/", "java/util/prefs/", "java/util/logging/",
        "java/lang/instrument/", "java/lang/management/", "sun/", "com/sun/", "jdk/"};

    /** Native methods that touch the world outside the JVM. */
    private static final String[] DANGEROUS = {
        "java/io/", "java/nio/", "sun/", "java/net/", "java/lang/ProcessImpl", "java/lang/ProcessHandleImpl",
        "java/lang/Shutdown", "java/lang/Runtime.", "java/lang/Thread.start0", "java/lang/Thread.sleep",
        "java/awt/", "javax/", "com/sun/", "jdk/internal/io/", "jdk/internal/misc/Signal", "java/util/prefs/",
        "jdk/internal/loader/", "java/lang/ClassLoader.", "java/lang/ref/", "jdk/internal/misc/VM.",
        "java/lang/System.", "java/util/TimeZone", "java/lang/Thread.setPriority", "java/lang/Thread.interrupt",
        "jdk/internal/misc/Unsafe.park", "java/lang/Object.wait"};
    private static final String[] HARMLESS = {
        "java/lang/System.arraycopy", "java/lang/System.identityHashCode", "java/lang/System.nanoTime",
        "java/lang/System.currentTimeMillis"};

    /**
     * A method of the JDK that the harness would call directly with random arguments: refused if
     * anything it can reach is a native method that touches the world outside the JVM (the
     * model does not implement those, so nothing could be compared anyway).
     */
    private String unsafeJdk(MethodIr m) {
        for (String d : WORLD) if (m.key().startsWith(d)) return "is " + d + " API";
        String k = reachesDangerous().get(m.key());
        return k == null ? null : "can reach " + k.substring(0, k.indexOf(':')) + " (I/O, threads or process state)";
    }

    private Map<String, String> reachesDangerous;

    /**
     * Method key -> a native method it can reach that touches the world outside the JVM and
     * that the model does not implement.  Computed once, backwards from those natives.
     */
    private Map<String, String> reachesDangerous() {
        if (reachesDangerous != null) return reachesDangerous;
        Map<String, List<String>> callersOf = new HashMap<>();
        TreeSet<String> seeds = new TreeSet<>();
        for (MethodIr x : an.program) {
            if (x == null) continue;
            for (String s : an.successors(x)) callersOf.computeIfAbsent(s, q -> new ArrayList<>()).add(x.key());
            if (!x.isNative || x.isModelled) continue;
            String k = x.key();
            boolean harmless = false;
            for (String h : HARMLESS) if (k.startsWith(h)) harmless = true;
            if (harmless) continue;
            for (String d : DANGEROUS) {
                if (k.startsWith(d)) {
                    seeds.add(k);
                    break;
                }
            }
        }
        Map<String, String> out = new HashMap<>();
        java.util.ArrayDeque<String> work = new java.util.ArrayDeque<>();
        for (String s : seeds) {
            out.put(s, s);
            work.add(s);
        }
        while (!work.isEmpty()) {
            String x = work.poll();
            for (String c : callersOf.getOrDefault(x, List.of())) {
                if (out.putIfAbsent(c, out.get(x)) == null) work.add(c);
            }
        }
        reachesDangerous = out;
        return out;
    }

    /** Is the class from the JDK's run-time image (not from the subject or a library jar)? */
    private boolean classesOfJdk(String owner) {
        var c = an.t.classes.get(owner);
        // (a class the translator generated for a lambda belongs where the lambda is)
        return c != null && (c.module != null || c.host() != null && c.host().module != null);
    }

    /** With the system property {@code jvm2lean.progress}, each method is named on stderr before it runs. */
    private static final boolean PROGRESS = System.getProperty("jvm2lean.progress") != null;

    /**
     * With the system property {@code jvm2lean.trusted}, the code under test is known not to
     * touch files, the network or processes (the generated and hand-written test suites), and
     * every method is run.
     */
    private static final boolean TRUSTED = System.getProperty("jvm2lean.trusted") != null;

    /**
     * Why the method must not be executed on the real JVM by the harness, or null.  The harness
     * runs code it has not read.  It refuses a method if the code of the subject or of its
     * libraries that the method can reach calls {@link #WORLD} API directly.  (What the JDK's own
     * code can reach is not a guide: nearly everything can reach a file through class loading.)
     */
    private String unsafe(MethodIr m) {
        if (TRUSTED) return endsJvm(m);
        if (classesOfJdk(m.owner)) return unsafeJdk(m);
        java.util.ArrayDeque<MethodIr> work = new java.util.ArrayDeque<>();
        java.util.Set<String> seen = new java.util.HashSet<>();
        work.push(m);
        while (!work.isEmpty()) {
            MethodIr x = work.pop();
            if (!seen.add(x.key()) || classesOfJdk(x.owner)) continue;
            for (Ir.Ins ins : x.code) {
                String ref = ins.callee != null ? ins.callee : ins.op == Ir.Op.new_ ? ins.cls + "." : null;
                if (ref == null) continue;
                for (String d : WORLD) {
                    if (ref.startsWith(d)) {
                        int colon = ref.indexOf(':');
                        return "calls " + (colon < 0 ? ref : ref.substring(0, colon)) + " (files, network, processes, threads or JVM state)";
                    }
                }
            }
            for (String s : an.successors(x)) {
                MethodIr y = an.methods.get(s);
                if (y != null) work.push(y);
            }
        }
        return null;
    }

    /** API that ends the JVM. */
    private static final String[] EXIT = {"java/lang/System.exit:", "java/lang/Runtime.exit:", "java/lang/Runtime.halt:"};

    /**
     * Why even trusted code is not run by the harness, or null: code that can end the JVM would
     * end the harness.  (Such runs are compared in JVMs of their own: scripts/direct.sh.)
     */
    private String endsJvm(MethodIr m) {
        java.util.ArrayDeque<MethodIr> work = new java.util.ArrayDeque<>();
        java.util.Set<String> seen = new java.util.HashSet<>();
        work.push(m);
        while (!work.isEmpty()) {
            MethodIr x = work.pop();
            if (!seen.add(x.key()) || classesOfJdk(x.owner)) continue;
            for (Ir.Ins ins : x.code) {
                if (ins.callee == null) continue;
                for (String d : EXIT) {
                    if (ins.callee.startsWith(d)) return "can end the JVM (" + d.substring(0, d.length() - 1) + "): compared in a JVM of its own (scripts/direct.sh)";
                }
            }
            for (String s : an.successors(x)) {
                MethodIr y = an.methods.get(s);
                if (y != null) work.push(y);
            }
        }
        return null;
    }

    // ---- making objects ----------------------------------------------------------------

    /** A loader of the subject's classes to look at them (their constructors, their subclasses). */
    private ClassLoader scan;
    /** The classes of the subject, by name. */
    private List<Class<?>> subjectClasses;
    private final Map<Class<?>, List<Class<?>>> candidateCache = new HashMap<>();
    private final Map<Class<?>, List<java.lang.reflect.Constructor<?>>> ctorCache = new HashMap<>();

    /** A parameter type the harness has arguments for: the types of {@link #supportedType}, or
     *  a class or interface of the application (an object the harness makes, or null). */
    static boolean generatable(Class<?> t) {
        if (supportedType(t, false)) return true;
        if (t.isPrimitive()) return false;
        if (t.isArray()) {
            Class<?> e = t.getComponentType();
            return e.isArray() ? e.getComponentType().isPrimitive() : generatable(e);
        }
        return ofApplication(t) || unboxed(t) != null || GENERAL.contains(t) || COLLECTIONS.containsKey(t)
            || SIMPLE.containsKey(t) || t == java.math.BigInteger.class || t == java.math.BigDecimal.class;
    }

    /** Types of the JDK the harness makes an object of with one constructor: class, descriptor. */
    private static final Map<Class<?>, String[]> SIMPLE = Map.ofEntries(
        Map.entry(java.util.Map.class, new String[] {"java/util/HashMap", "()V"}),
        Map.entry(java.util.HashMap.class, new String[] {"java/util/HashMap", "()V"}),
        Map.entry(java.util.AbstractMap.class, new String[] {"java/util/HashMap", "()V"}),
        Map.entry(java.util.SortedMap.class, new String[] {"java/util/TreeMap", "()V"}),
        Map.entry(java.util.NavigableMap.class, new String[] {"java/util/TreeMap", "()V"}),
        Map.entry(java.util.TreeMap.class, new String[] {"java/util/TreeMap", "()V"}),
        Map.entry(java.util.Stack.class, new String[] {"java/util/Stack", "()V"}),
        Map.entry(java.util.Vector.class, new String[] {"java/util/Vector", "()V"}),
        Map.entry(java.util.BitSet.class, new String[] {"java/util/BitSet", "()V"}),
        Map.entry(StringBuilder.class, new String[] {"java/lang/StringBuilder", "(Ljava/lang/String;)V"}),
        Map.entry(java.util.Random.class, new String[] {"java/util/Random", "(J)V"}));

    /** Collection types of the JDK and the class the harness makes for them (from a collection of
     *  strings or boxed integers, by the constructor that copies a collection). */
    private static final Map<Class<?>, String> COLLECTIONS = Map.ofEntries(
        Map.entry(java.util.List.class, "java/util/ArrayList"), Map.entry(java.util.Collection.class, "java/util/ArrayList"),
        Map.entry(Iterable.class, "java/util/ArrayList"), Map.entry(java.util.ArrayList.class, "java/util/ArrayList"),
        Map.entry(java.util.AbstractList.class, "java/util/ArrayList"), Map.entry(java.util.LinkedList.class, "java/util/LinkedList"),
        Map.entry(java.util.Set.class, "java/util/HashSet"), Map.entry(java.util.HashSet.class, "java/util/HashSet"),
        Map.entry(java.util.TreeSet.class, "java/util/TreeSet"), Map.entry(java.util.SortedSet.class, "java/util/TreeSet"),
        Map.entry(java.util.Queue.class, "java/util/ArrayDeque"), Map.entry(java.util.Deque.class, "java/util/ArrayDeque"),
        Map.entry(java.util.ArrayDeque.class, "java/util/ArrayDeque"), Map.entry(java.util.PriorityQueue.class, "java/util/PriorityQueue"));

    /** {@code new C(Arrays.asList(elements))}: a collection of strings or of boxed integers. */
    private Recipe collection(Class<?> t, SplittableRandom r, int k) {
        String cn = COLLECTIONS.get(t);
        String asList = "([Ljava/lang/Object;)Ljava/util/List;";
        String copy = "(Ljava/util/Collection;)V";
        if (!inProgram("java/util/Arrays.asList:" + asList) || !inProgram(cn + ".<init>:" + copy)) return null;
        // (no null elements: sets and queues refuse them)
        Recipe arr = genRecipe(Comparable[].class, r, k == 3 ? 4 : k, 0, true);
        if (arr == null) return null;
        for (int i = 0; i < arr.args.length; i++) if (arr.args[i] == Recipe.NULL) return null;
        Recipe list = Recipe.call("java/util/Arrays", "asList", asList, new Recipe[] {arr});
        return Recipe.make(cn, copy, new Recipe[] {list});
    }

    /** Types of the JDK for which the harness passes a string or a boxed integer. */
    private static final Set<Class<?>> GENERAL = Set.of(Object.class, Comparable.class, Number.class, CharSequence.class,
        java.io.Serializable.class);

    private boolean inProgram(String key) {
        MethodIr m = an.methods.get(key);
        return m != null && m.inProgram;
    }

    /** {@code Integer.valueOf(v)} and its like, if the program has the method. */
    private Recipe boxed(Class<?> box, Object v) {
        Class<?> prim = unboxed(box);
        String desc = "(" + prim.descriptorString() + ")" + box.descriptorString();
        if (!inProgram(internal(box) + ".valueOf:" + desc)) return null;
        return Recipe.call(internal(box), "valueOf", desc, new Recipe[] {Recipe.value(v)});
    }

    /** A string or a boxed integer where the type allows either; {@code flavor} says which. */
    private Recipe general(Class<?> t, SplittableRandom r, int k, int flavor) {
        boolean str = t != Number.class && (t == CharSequence.class || flavor % 2 == 1);
        if (!str) {
            Recipe b = boxed(Integer.class, genArg(int.class, r, k));
            if (b != null) return b;
            if (t == Number.class) return null;
        }
        Object s = genArg(String.class, r, k);
        return Recipe.value(s == null ? "" : s);
    }

    private static String internal(Class<?> c) {
        return c.getName().replace('.', '/');
    }

    private static String descriptor(java.lang.reflect.Constructor<?> k) {
        return java.lang.invoke.MethodType.methodType(void.class, k.getParameterTypes()).descriptorString();
    }

    /** The constructors of {@code c} the harness can call: of a class it can instantiate, part of
     *  the translated program, with parameters it has arguments for; fewest parameters first. */
    private List<java.lang.reflect.Constructor<?>> usableCtors(Class<?> c) {
        List<java.lang.reflect.Constructor<?>> known = ctorCache.get(c);
        if (known != null) return known;
        List<java.lang.reflect.Constructor<?>> out = new ArrayList<>();
        ctorCache.put(c, out);
        if (c.isInterface() || Modifier.isAbstract(c.getModifiers()) || c.isEnum() || c.isAnnotation() || c.isHidden()
            || c.isAnonymousClass() || c.isLocalClass() || !ofApplication(c)) {
            return out;
        }
        try {
            for (java.lang.reflect.Constructor<?> k : c.getDeclaredConstructors()) {
                if (k.isSynthetic()) continue;
                MethodIr ir = an.methods.get(internal(c) + ".<init>:" + descriptor(k));
                if (ir == null || !ir.inProgram || unsafe(ir) != null) continue;
                boolean ok = true;
                for (Class<?> p : k.getParameterTypes()) ok &= generatable(p);
                if (ok) out.add(k);
            }
        } catch (LinkageError e) {
            return out;
        }
        out.sort(java.util.Comparator.<java.lang.reflect.Constructor<?>>comparingInt(k -> k.getParameterCount())
            .thenComparing(Harness::descriptor));
        return out;
    }

    /** The classes an object for a parameter of type {@code t} can be an instance of: {@code t}
     *  itself first, then a few of its subclasses or implementations in the subject. */
    private List<Class<?>> candidates(Class<?> t) {
        List<Class<?>> known = candidateCache.get(t);
        if (known != null) return known;
        List<Class<?>> out = new ArrayList<>();
        if (!usableCtors(t).isEmpty()) out.add(t);
        for (Class<?> c : subjectClasses) {
            if (out.size() >= 4) break;
            if (c != t && t.isAssignableFrom(c) && !usableCtors(c).isEmpty()) out.add(c);
        }
        candidateCache.put(t, out);
        return out;
    }

    /**
     * A recipe for an argument of type {@code t}.  An object of the application is made by a
     * constructor, to {@code depth} levels of objects as arguments of constructors; now and
     * then it is {@code null}.  {@code must}: not {@code null} (a receiver); then the result
     * is null if the harness cannot make an object.
     */
    private Recipe genRecipe(Class<?> t, SplittableRandom r, int k, int depth, boolean must) {
        if (supportedType(t, false)) return Recipe.value(genArg(t, r, k));
        if (unboxed(t) != null) {
            Recipe b = !must && k % 6 == 5 ? null : boxed(t, genArg(unboxed(t), r, k));
            return b != null ? b : must ? null : Recipe.NULL;
        }
        if (GENERAL.contains(t)) {
            Recipe g = !must && k % 6 == 5 ? null : general(t, r, k, k / 2);
            return g != null ? g : must ? null : Recipe.NULL;
        }
        if (COLLECTIONS.containsKey(t)) {
            Recipe c = !must && k % 6 == 5 ? null : collection(t, r, k);
            return c != null ? c : must ? null : Recipe.NULL;
        }
        if (SIMPLE.containsKey(t)) {
            String[] cd = SIMPLE.get(t);
            if (!must && k % 6 == 5 || !inProgram(cd[0] + ".<init>:" + cd[1])) return must ? null : Recipe.NULL;
            Recipe[] as = cd[1].startsWith("()") ? new Recipe[0]
                : cd[1].startsWith("(J)") ? new Recipe[] {Recipe.value(genArg(long.class, r, k))}
                : new Recipe[] {Recipe.value(k < STRS.length ? STRS[k] : STRS[r.nextInt(STRS.length)])};
            return Recipe.make(cd[0], cd[1], as);
        }
        if (t == java.math.BigInteger.class || t == java.math.BigDecimal.class) {
            String desc = "(J)" + t.descriptorString();
            if (!must && k % 6 == 5 || !inProgram(internal(t) + ".valueOf:" + desc)) return must ? null : Recipe.NULL;
            return Recipe.call(internal(t), "valueOf", desc, new Recipe[] {Recipe.value(genArg(long.class, r, k))});
        }
        if (t.isArray() && t.getComponentType().isArray()) {
            // a matrix of primitives: square most of the time
            Class<?> row = t.getComponentType();
            if (!must && k == 3) return Recipe.NULL;
            int rows = k == 0 ? 0 : k == 1 ? 1 : k == 2 ? 2 : r.nextInt(1, 6);
            int cols = r.nextInt(4) == 0 ? r.nextInt(0, 6) : rows;
            Recipe[] rs = new Recipe[rows];
            for (int i = 0; i < rows; i++) {
                if (r.nextInt(24) == 0) {
                    rs[i] = Recipe.NULL;
                    continue;
                }
                Object src = genArray(row.getComponentType(), r, 1000);
                int n = r.nextInt(24) == 0 ? r.nextInt(0, 6) : cols;
                Object dst = java.lang.reflect.Array.newInstance(row.getComponentType(), n);
                System.arraycopy(src, 0, dst, 0, Math.min(n, java.lang.reflect.Array.getLength(src)));
                rs[i] = Recipe.value(dst);
            }
            return Recipe.array(row.descriptorString(), rs);
        }
        if (t.isArray()) {
            // an array of references: all strings, all boxed integers, or objects made one by one
            Class<?> e = t.getComponentType();
            if (!must && k == 3) return Recipe.NULL;
            int len = k == 0 ? 0 : k == 1 ? 1 : k == 2 ? 2 : r.nextInt(0, 7);
            int flavor = r.nextInt(2);
            Class<?> elemClass = e;
            if (GENERAL.contains(e)) {
                Recipe probe = general(e, new SplittableRandom(0), 0, flavor);
                if (probe == null) return must ? null : Recipe.NULL;
                elemClass = probe.factory != null ? Integer.class : String.class;
            }
            try {
                an.cls(internal(elemClass));
            } catch (IllegalStateException x) {
                return must ? null : Recipe.NULL;
            }
            Recipe[] es = new Recipe[len];
            for (int i = 0; i < len; i++) {
                int ek = 1000 + r.nextInt(1 << 20);
                Recipe x = GENERAL.contains(e) ? general(e, r, ek, flavor)
                    : e == String.class ? Recipe.value(genArg(String.class, r, r.nextInt(8) == 0 ? 10 : ek))
                    : genRecipe(e, r, r.nextInt(8) == 0 ? 4 : i, depth - 1, false);
                es[i] = x == null ? Recipe.NULL : x;
            }
            return Recipe.array(internal(elemClass), es);
        }
        if (Enum.class.isAssignableFrom(t) && t != Enum.class) {
            // an enum, or the class of a constant with a body: one of its constants
            Class<?> en = t.isEnum() ? t : t.getSuperclass();
            List<Object> cs = new ArrayList<>();
            try {
                Object[] all = en.getEnumConstants();
                if (all != null) for (Object c : all) if (t.isInstance(c)) cs.add(c);
            } catch (LinkageError e) {
                cs.clear();
            }
            if (cs.isEmpty() || !must && k % 7 == 6) return must ? null : Recipe.NULL;
            Enum<?> e = (Enum<?>) cs.get(Math.floorMod(k, cs.size()));
            try {
                an.cls(internal(e.getDeclaringClass()));
            } catch (IllegalStateException x) {
                return must ? null : Recipe.NULL;
            }
            return Recipe.constant(internal(e.getDeclaringClass()), e.name());
        }
        if (!must && (depth <= 0 || k % 5 == 4)) return Recipe.NULL;
        // (an inner class that extends the class around it asks for itself without end)
        if (must && depth < -6) return null;
        List<Class<?>> cands = candidates(t);
        if (cands.isEmpty()) return must ? null : Recipe.NULL;
        Class<?> c = cands.get(Math.floorMod(k, cands.size()));
        List<java.lang.reflect.Constructor<?>> ks = usableCtors(c);
        java.lang.reflect.Constructor<?> ctor = ks.get(Math.floorMod(k / cands.size(), ks.size()));
        Class<?>[] ps = ctor.getParameterTypes();
        Recipe[] as = new Recipe[ps.length];
        for (int i = 0; i < ps.length; i++) {
            // the enclosing instance of an inner class: an object, if the harness can make one
            boolean outer = i == 0 && c.isMemberClass() && !Modifier.isStatic(c.getModifiers()) && c.getEnclosingClass() == ps[0];
            Recipe a = outer ? genRecipe(ps[i], r, k, depth - 1, true) : null;
            if (a == null) a = genRecipe(ps[i], r, k < 64 ? (k * (i + 2) + i * 5) % 64 : 1000 + k, depth - 1, false);
            as[i] = a;
        }
        return Recipe.make(internal(c), descriptor(ctor), as);
    }

    /** Cases per method whose arguments share an object, and as many of two calls in sequence
     *  (-Djvm2lean.extra=N; 0: none). */
    static final int EXTRA = Integer.getInteger("jvm2lean.extra", 2);

    /** An earlier argument (of {@code ps}) that a parameter of type {@code t} can take, or -1. */
    private static int sharable(Recipe[] rs, Class<?>[] ps, Class<?> t, SplittableRandom r) {
        if (t.isPrimitive()) return -1;
        List<Integer> js = new ArrayList<>();
        for (int j = 0; j < rs.length; j++) if (rs[j] != null && rs[j].isShareable() && t.isAssignableFrom(ps[j])) js.add(j);
        return js.isEmpty() ? -1 : js.get(r.nextInt(js.size()));
    }

    /**
     * Make two arguments share an object: a later argument is an earlier one, or (if no
     * parameter can take an earlier argument) an argument of the constructor of a later
     * argument is.  False if neither is possible.
     */
    private boolean alias(Recipe[] rs, Class<?>[] ps, SplittableRandom r) {
        List<int[]> pairs = new ArrayList<>();
        for (int i = 1; i < rs.length; i++) {
            if (ps[i].isPrimitive()) continue;
            for (int j = 0; j < i; j++) if (rs[j] != null && rs[j].isShareable() && ps[i].isAssignableFrom(ps[j])) pairs.add(new int[] {j, i});
        }
        if (!pairs.isEmpty()) {
            int[] p = pairs.get(r.nextInt(pairs.size()));
            rs[p[1]] = Recipe.same(p[0], rs[p[0]]);
            return true;
        }
        // an object reachable from another argument: an argument of a constructor
        for (int i = 1; i < rs.length; i++) {
            Recipe x = rs[i];
            if (x == null || x.cls == null || x.ctorDesc == null || x.array || x.constant != null || x.factory != null) continue;
            Class<?>[] cps;
            try {
                cps = paramTypes(x.ctorDesc, scan);
            } catch (ClassNotFoundException | LinkageError e) {
                continue;
            }
            for (int q = 0; q < cps.length; q++) {
                int j = sharable(java.util.Arrays.copyOf(rs, i), java.util.Arrays.copyOf(ps, i), cps[q], r);
                if (j < 0) continue;
                Recipe[] as = x.args.clone();
                as[q] = Recipe.same(j, rs[j]);
                rs[i] = Recipe.make(x.cls, x.ctorDesc, as);
                return true;
            }
        }
        return false;
    }

    /** The method as the harness invokes it, or null if it does not test it (the reason in
     *  {@code notTested}, unless it is no method the summary lists). */
    private Method eligible(MethodIr m, Map<String, String> notTested) {
        String key = m.key();
        if (!m.inProgram || m.isNative && !m.isModelled) return null;
        if (!m.isStatic) {
            if (m.fromJdk || m.isNative) return null;
            if (m.name.equals("<init>")) {
                notTested.put(key, "constructor (run where the harness makes an object)");
                return null;
            }
        }
        if (m.name.equals("<clinit>")) return null;
        if (SKIP != null && SKIP.matcher(key).find()) return null;
        if (m.fromJdk && (SUBJECT_ONLY || !an.locallyClean(m))) return null;
        // JDK-internal classes are not API: their methods may rely on the caller for memory
        // safety (jdk.internal.util.DecimalDigits.uncheckedGetCharsUTF16 writes through
        // Unsafe without a bounds check; random arguments crash the JVM)
        if (m.fromJdk && classesOfJdk(m.owner) && !m.owner.startsWith("java/") && !m.owner.startsWith("javax/")) return null;
        String why0 = unsafe(m);
        if (why0 != null) {
            notTested.put(key, why0);
            return null;
        }
        Method probe;
        try {
            probe = find(m, m.fromJdk ? ClassLoader.getPlatformClassLoader() : scan);
        } catch (ReflectiveOperationException | LinkageError | RuntimeException e) {
            notTested.put(key, "cannot be invoked reflectively: " + e.getClass().getSimpleName());
            return null;
        }
        if (probe == null) {
            if (!m.fromJdk) notTested.put(key, "signature outside the harness's input generators");
            return null;
        }
        // the types of the arguments of a case: for an instance method, the receiver first
        Class<?>[] ps = probe.getParameterTypes();
        if (!m.isStatic) {
            if (genRecipe(probe.getDeclaringClass(), new SplittableRandom(0), 0, 2, true) == null) {
                notTested.put(key, "instance method of a class the harness cannot make an object of");
                return null;
            }
        }
        return probe;
    }

    public void run(Path casesOut, Path expectedOut, Path summaryOut) throws Exception {
        ClassLoader depLoader = new URLClassLoader(urls(deps), Harness.class.getClassLoader());
        scan = new SubjectLoader(classesDir, depLoader, false);
        subjectClasses = new ArrayList<>();
        TreeSet<String> names = new TreeSet<>();
        for (String cn : an.classOrder) if (cn != null) names.add(cn);
        for (String cn : names) {
            if (!Files.exists(classesDir.resolve(cn + ".class"))) continue;
            try {
                subjectClasses.add(Class.forName(cn.replace('/', '.'), false, scan));
            } catch (ClassNotFoundException | LinkageError e) {
                // not a class the harness can look at
            }
        }
        TreeMap<String, String> notTested = new TreeMap<>();
        int tested = 0;
        long cases = 0;
        long inconclusive = 0;
        java.io.PrintStream realOut = System.out;
        java.io.PrintStream realErr = System.err;
        java.io.InputStream realIn = System.in;
        java.io.PrintStream sink = new java.io.PrintStream(java.io.OutputStream.nullOutputStream());
        try (PrintWriter cw = new PrintWriter(Files.newBufferedWriter(casesOut, StandardCharsets.UTF_8));
             PrintWriter ew = new PrintWriter(Files.newBufferedWriter(expectedOut, StandardCharsets.UTF_8));
             PrintWriter sw = new PrintWriter(Files.newBufferedWriter(summaryOut, StandardCharsets.UTF_8))) {
            System.setOut(sink);
            System.setErr(sink);
            System.setIn(java.io.InputStream.nullInputStream());
            // the methods a sequence may call after another: of the same class, tested themselves
            Map<String, List<MethodIr>> partners = new TreeMap<>();
            Map<MethodIr, Method> probes = new HashMap<>();
            if (EXTRA > 0) {
                for (MethodIr x : an.program) {
                    if (x == null || x.fromJdk) continue;
                    Method px = eligible(x, new TreeMap<>());
                    if (px == null) continue;
                    probes.put(x, px);
                    partners.computeIfAbsent(x.owner, o -> new ArrayList<>()).add(x);
                }
            }
            for (MethodIr m : an.program) {
                if (m == null) continue;
                String key = m.key();
                Method probe = eligible(m, notTested);
                if (probe == null) continue;
                Class<?>[] ps = probe.getParameterTypes();
                if (!m.isStatic) {
                    Class<?>[] withReceiver = new Class<?>[ps.length + 1];
                    withReceiver[0] = probe.getDeclaringClass();
                    System.arraycopy(ps, 0, withReceiver, 1, ps.length);
                    ps = withReceiver;
                }
                String callKind = m.isStatic ? "" : Modifier.isPrivate(probe.getModifiers()) ? " special" : " virtual";
                if (PROGRESS) realErr.println("harness: " + key);
                SplittableRandom rnd = new SplittableRandom(seed ^ (0x9E3779B97F4A7C15L * key.hashCode()));
                int emitted = 0;
                int skipped = 0;
                TreeMap<String, Integer> skipWhy = new TreeMap<>();
                int total = ps.length == 0 ? 1 : perMethod;
                for (int k = 0; k < total; k++) {
                    Recipe[] args = new Recipe[ps.length];
                    for (int i = 0; i < ps.length; i++) {
                        // boundary values on a diagonal with a different stride per parameter, then random
                        args[i] = genRecipe(ps[i], rnd, k < 64 ? (k * (i + 1) + i * 7) % 64 : 1000 + k, 2, i == 0 && !m.isStatic);
                    }
                    String[] why = new String[1];
                    String preflight;
                    String outcome;
                    try {
                        // a fresh class loader per run: every run starts with uninitialised classes,
                        // like the model, so static state cannot leak from one case to the next
                        ClassLoader instrL = m.fromJdk ? ClassLoader.getPlatformClassLoader() : new SubjectLoader(classesDir, depLoader, true);
                        Method instrM = m.fromJdk ? probe : find(m, instrL);
                        Budget.reset(TICKS);
                        preflight = runInThread(instrM, null, args, instrL, why);
                        if (preflight == null) {
                            skipped++;
                            skipWhy.merge(why[0], 1, Integer::sum);
                            // A run that did not finish in time is still running (a thread cannot
                            // be stopped).  Further cases of the method would likely do the same:
                            // leave the method.
                            if ("time".equals(why[0])) {
                                skipped += total - k - 1;
                                skipWhy.merge("not run after a run that did not finish", total - k - 1, Integer::sum);
                                break;
                            }
                            continue;
                        }
                        ClassLoader plainL = m.fromJdk ? ClassLoader.getPlatformClassLoader() : new SubjectLoader(classesDir, depLoader, false);
                        Method plainM = m.fromJdk ? probe : find(m, plainL);
                        outcome = m.fromJdk ? preflight : runInThread(plainM, null, args, plainL, why);
                    } catch (ReflectiveOperationException | LinkageError e) {
                        skipped++;
                        skipWhy.merge("harness:" + e.getClass().getSimpleName(), 1, Integer::sum);
                        continue;
                    }
                    if (outcome == null || !outcome.equals(preflight)) {
                        skipped++;
                        skipWhy.merge(outcome == null ? why[0] : "run differs from the instrumented run", 1, Integer::sum);
                        if (outcome == null && "time".equals(why[0])) {
                            skipped += total - k - 1;
                            skipWhy.merge("not run after a run that did not finish", total - k - 1, Integer::sum);
                            break;
                        }
                        continue;
                    }
                    String id = "m" + m.id + "_" + k;
                    List<String> argLines = new ArrayList<>();
                    for (int i = 0; i < ps.length; i++) args[i].lines(ps[i], an, scan, argLines);
                    cw.println("case " + id + " " + an.cls(m.owner) + " " + m.id + " " + FUEL + callKind);
                    for (String l : argLines) cw.println(l);
                    ew.println(id + " " + outcome);
                    emitted++;
                }
                // cases whose arguments share an object, and cases of two calls on the same objects
                if (!m.fromJdk && EXTRA > 0) {
                    SplittableRandom xr = new SplittableRandom(seed ^ (0x2545F4914F6CDD1DL * key.hashCode()) ^ 0x51L);
                    for (int k = 0; k < 2 * EXTRA; k++) {
                        boolean seq = k % 2 == 1;
                        Recipe[] first = new Recipe[ps.length];
                        for (int i = 0; i < ps.length; i++) first[i] = genRecipe(ps[i], xr, 1000 + 64 * k + i, 2, i == 0 && !m.isStatic);
                        List<MethodIr> irs = new ArrayList<>(List.of(m));
                        List<Recipe[]> calls = new ArrayList<>();
                        List<Class<?>[]> types = new ArrayList<>();
                        calls.add(first);
                        types.add(ps);
                        if (!seq) {
                            if (!alias(first, ps, xr)) continue;   // nothing two parameters can share
                        } else {
                            List<MethodIr> cands = new ArrayList<>();
                            for (MethodIr x : partners.getOrDefault(m.owner, List.of())) if (x.isStatic == m.isStatic) cands.add(x);
                            MethodIr m2 = cands.isEmpty() || xr.nextInt(2) == 0 ? m : cands.get(xr.nextInt(cands.size()));
                            Method p2 = m2 == m ? probe : probes.get(m2);
                            if (p2 == null) continue;
                            Class<?>[] ps2 = p2.getParameterTypes();
                            if (!m2.isStatic) {
                                Class<?>[] w = new Class<?>[ps2.length + 1];
                                w[0] = p2.getDeclaringClass();
                                System.arraycopy(ps2, 0, w, 1, ps2.length);
                                ps2 = w;
                            }
                            Recipe[] second = new Recipe[ps2.length];
                            for (int i = 0; i < ps2.length; i++) {
                                if (i == 0 && !m2.isStatic) {
                                    second[0] = Recipe.same(0, first[0]);          // the same receiver
                                    continue;
                                }
                                int j = xr.nextInt(2) == 0 ? sharable(first, ps, ps2[i], xr) : -1;
                                second[i] = j >= 0 ? Recipe.same(j, first[j]) : genRecipe(ps2[i], xr, 1000 + 64 * k + 32 + i, 2, false);
                            }
                            irs.add(m2);
                            calls.add(second);
                            types.add(ps2);
                        }
                        String[] why = new String[1];
                        String preflight;
                        String outcome;
                        Recipe[][] rs = calls.toArray(new Recipe[0][]);
                        try {
                            ClassLoader instrL = new SubjectLoader(classesDir, depLoader, true);
                            Method[] ims = new Method[irs.size()];
                            for (int c = 0; c < ims.length; c++) ims[c] = find(irs.get(c), instrL);
                            Budget.reset(TICKS);
                            preflight = runCallsInThread(ims, rs, instrL, why);
                            if (preflight == null) {
                                skipped++;
                                skipWhy.merge(why[0], 1, Integer::sum);
                                if ("time".equals(why[0])) break;
                                continue;
                            }
                            ClassLoader plainL = new SubjectLoader(classesDir, depLoader, false);
                            Method[] pms = new Method[irs.size()];
                            for (int c = 0; c < pms.length; c++) pms[c] = find(irs.get(c), plainL);
                            outcome = runCallsInThread(pms, rs, plainL, why);
                        } catch (ReflectiveOperationException | LinkageError e) {
                            skipped++;
                            skipWhy.merge("harness:" + e.getClass().getSimpleName(), 1, Integer::sum);
                            continue;
                        }
                        if (outcome == null || !outcome.equals(preflight)) {
                            skipped++;
                            skipWhy.merge(outcome == null ? why[0] : "run differs from the instrumented run", 1, Integer::sum);
                            if (outcome == null && "time".equals(why[0])) break;
                            continue;
                        }
                        String id = "m" + m.id + (seq ? "_s" : "_a") + k;
                        cw.println("case " + id + " " + an.cls(m.owner) + " " + m.id + " " + FUEL + callKind);
                        List<String> argLines = new ArrayList<>();
                        for (int i = 0; i < ps.length; i++) first[i].lines(ps[i], an, scan, argLines);
                        for (int c = 1; c < calls.size(); c++) {
                            MethodIr x = irs.get(c);
                            String kind = x.isStatic ? "" : Modifier.isPrivate((x == m ? probe : probes.get(x)).getModifiers()) ? " special" : " virtual";
                            argLines.add("then " + an.cls(x.owner) + " " + x.id + kind);
                            for (int i = 0; i < calls.get(c).length; i++) calls.get(c)[i].lines(types.get(c)[i], an, scan, argLines);
                        }
                        for (String l : argLines) cw.println(l);
                        ew.println(id + " " + outcome);
                        emitted++;
                    }
                }
                tested++;
                cases += emitted;
                inconclusive += skipped;
                sw.println(m.id + "\t" + key + "\t" + emitted + "\t" + skipped + "\t" + skipWhy
                    + "\t" + (m.isStatic ? "static" : "instance") + "\t" + (m.fromJdk ? "jdk" : "subject"));
            }
            for (var e : notTested.entrySet()) {
                MethodIr x = an.methods.get(e.getKey());
                // (a class the translator generated for a lambda or a string concatenation is not a method of the subject's source)
                String whose = x == null || x.fromJdk ? "jdk" : x.owner.contains("$$Indy$") ? "generated" : "subject";
                sw.println("-\t" + e.getKey() + "\tnot tested\t" + e.getValue() + "\t" + whose);
            }
        } finally {
            System.setOut(realOut);
            System.setErr(realErr);
            System.setIn(realIn);
        }
        System.out.println("harness: " + tested + " methods, " + cases + " cases, " + inconclusive
            + " inconclusive runs skipped, " + notTested.size() + " subject methods not tested");
    }

    /**
     * Invoke one method on explicit arguments and return the rendered outcome (used to reproduce
     * counterexamples of refuted claims on the real JVM).  Arguments are written like the lines of
     * a cases file: {@code int 5}, {@code long -1}, {@code null}, {@code iarr int 2 9 6}.
     */
    public static String invokeOnce(Path classesDir, Analysis an, String key, List<String> argSpecs, List<Path> deps)
        throws Exception {
        MethodIr m = an.methods.get(key);
        if (m == null) throw new IllegalArgumentException("unknown method " + key);
        ClassLoader depLoader = new URLClassLoader(urls(deps), Harness.class.getClassLoader());
        ClassLoader cl = m.fromJdk ? ClassLoader.getPlatformClassLoader() : new SubjectLoader(classesDir, depLoader, false);
        Method jm = find(m, cl);
        if (jm == null) throw new IllegalArgumentException("method cannot be invoked by the harness: " + key);
        Class<?>[] ps = jm.getParameterTypes();
        if (ps.length != argSpecs.size()) throw new IllegalArgumentException("expected " + ps.length + " arguments");
        Object[] args = new Object[ps.length];
        for (int i = 0; i < ps.length; i++) args[i] = parseArg(argSpecs.get(i), ps[i]);
        String[] why = new String[1];
        String out = runInThread(jm, args, why);
        return out == null ? "inconclusive " + why[0] : out;
    }

    private static Object parseArg(String spec, Class<?> t) {
        String[] f = spec.trim().split("\\s+");
        if (f[0].equals("null")) return null;
        if (f[0].equals("str")) {
            if (f[1].equals("-")) return "";
            byte[] b = new byte[f[1].length() / 2];
            for (int i = 0; i < b.length; i++) b[i] = (byte) Integer.parseInt(f[1].substring(2 * i, 2 * i + 2), 16);
            return new String(b, StandardCharsets.UTF_8);
        }
        if (!t.isArray()) {
            long v = Long.parseLong(f[1]);
            if (t == int.class) return (int) v;
            if (t == long.class) return v;
            if (t == float.class) return Float.intBitsToFloat((int) v);
            if (t == double.class) return Double.longBitsToDouble(v);
            if (t == boolean.class) return v != 0;
            if (t == byte.class) return (byte) v;
            if (t == short.class) return (short) v;
            return (char) v;
        }
        Class<?> c = t.getComponentType();
        int off = f[0].equals("larr") || f[0].equals("darr") ? 2 : 3;
        int n = f.length - off;
        Object arr = java.lang.reflect.Array.newInstance(c, n);
        for (int i = 0; i < n; i++) {
            long v = Long.parseLong(f[off + i]);
            if (c == int.class) java.lang.reflect.Array.setInt(arr, i, (int) v);
            else if (c == long.class) java.lang.reflect.Array.setLong(arr, i, v);
            else if (c == float.class) java.lang.reflect.Array.setFloat(arr, i, Float.intBitsToFloat((int) v));
            else if (c == double.class) java.lang.reflect.Array.setDouble(arr, i, Double.longBitsToDouble(v));
            else if (c == boolean.class) java.lang.reflect.Array.setBoolean(arr, i, v != 0);
            else if (c == byte.class) java.lang.reflect.Array.setByte(arr, i, (byte) v);
            else if (c == short.class) java.lang.reflect.Array.setShort(arr, i, (short) v);
            else java.lang.reflect.Array.setChar(arr, i, (char) v);
        }
        return arr;
    }

    private static Method find(MethodIr m, ClassLoader cl) throws ReflectiveOperationException {
        Class<?> c = Class.forName(m.owner.replace('/', '.'), false, cl);
        Class<?>[] ps = paramTypes(m, cl);
        for (Class<?> p : ps) if (!generatable(p)) return null;
        Method x = c.getDeclaredMethod(m.name, ps);
        if (!supportedType(x.getReturnType(), true)) return null;
        if (m.fromJdk) {
            if (!Modifier.isPublic(x.getModifiers()) || !Modifier.isPublic(c.getModifiers())) return null;
        } else {
            x.setAccessible(true);
        }
        return x;
    }

    /** Mirror of {@code System.newPrintStream}. */
    private static java.io.PrintStream stdStream(java.io.OutputStream out, String enc) {
        if (enc != null) {
            return new java.io.PrintStream(new java.io.BufferedOutputStream(out, 128), true,
                java.nio.charset.Charset.forName(enc, StandardCharsets.UTF_8));
        }
        return new java.io.PrintStream(new java.io.BufferedOutputStream(out, 128), true);
    }

    /** Mirror of {@code showOut} in Run/Text.lean. */
    private static String written(int fd, java.io.ByteArrayOutputStream o) {
        byte[] b = o.toByteArray();
        if (b.length == 0) return "";
        StringBuilder sb = new StringBuilder(" | out" + fd + " ");
        for (byte x : b) sb.append(Character.forDigit((x >> 4) & 15, 16)).append(Character.forDigit(x & 15, 16));
        return sb.toString();
    }

    /**
     * What this JVM got from its launcher and operating system at start-up: the arrays
     * {@code SystemProps.Raw.vmProperties()} and {@code platformProperties()}, in the format
     * Run/Text.lean reads.  The model's start-up builds the system properties from them, as
     * the JDK does.
     */
    public static String settings() throws ReflectiveOperationException {
        return settings(false);
    }

    /** Set by {@link #probe}: the frames below a method the harness runs, innermost first. */
    private static volatile StackTraceElement[] callers;

    /** Called like a method under test, to see what a stack trace taken in one ends with. */
    public static void probe() {
        StackTraceElement[] st = new Throwable().getStackTrace();
        callers = java.util.Arrays.copyOfRange(st, 1, st.length);
    }

    private static String opt(String s) {
        return s == null ? "-" : "=" + Ir.hex(s);
    }

    /**
     * The frames below a method that {@link #runInThread} runs, as the JVM describes them in
     * {@code StackTraceElement}s: lines {@code caller <class> <method> <file> <line> <loader>
     * <module> <version> <format>}.  They are the same for every method (the harness calls
     * each in the same way), and part of the environment of a run of the model.
     */
    private static String callerLines() throws ReflectiveOperationException {
        callers = null;
        try {
            runInThread(Harness.class.getDeclaredMethod("probe"), new Object[0], new String[1]);
        } catch (InterruptedException e) {
            throw new IllegalStateException(e);
        }
        if (callers == null) throw new IllegalStateException("the probe for the harness's stack frames did not run");
        java.lang.reflect.Field format = null;
        try {
            format = StackTraceElement.class.getDeclaredField("format");
            format.setAccessible(true);
        } catch (RuntimeException e) {
            format = null;                          // java.lang is not open to the harness: see below
        }
        StringBuilder sb = new StringBuilder();
        for (StackTraceElement s : callers) {
            // format: 1 for a class of one of the JDK's loaders (other than the bootstrap
            // loader), 2 for a module of the JDK that cannot be upgraded
            int f = format != null ? format.getByte(s)
                : (s.getClassLoaderName() != null ? 1 : 0) | (s.getModuleName() != null && s.getModuleName().equals("java.base") ? 2 : 0);
            sb.append("caller ").append(Ir.hex(s.getClassName())).append(' ').append(Ir.hex(s.getMethodName())).append(' ')
                .append(opt(s.getFileName())).append(' ').append(s.getLineNumber()).append(' ').append(opt(s.getClassLoaderName()))
                .append(' ').append(opt(s.getModuleName())).append(' ').append(opt(s.getModuleVersion())).append(' ').append(f).append('\n');
        }
        return sb.toString();
    }

    // ---- the file system -------------------------------------------------------------

    /**
     * The directory the harness empties before every run and looks into after it: the working
     * directory, if {@code -Djvm2lean.sandbox} names it, it has no symbolic link in its path
     * and it was empty when the harness started.  Without the property the harness touches no
     * file (and what a run leaves in the file system is not part of its outcome).
     */
    private static final Path SANDBOX = sandbox();

    private static Path sandbox() {
        String p = System.getProperty("jvm2lean.sandbox");
        if (p == null) return null;
        try {
            Path s = Path.of(p);
            if (!s.isAbsolute() || !s.toRealPath().toString().equals(p) || !p.equals(System.getProperty("user.dir"))) {
                throw new IllegalStateException("jvm2lean.sandbox must be the working directory, by its real path: " + p);
            }
            try (java.util.stream.Stream<Path> in = Files.list(s)) {
                if (in.findAny().isPresent()) throw new IllegalStateException("jvm2lean.sandbox is not empty: " + p);
            }
            return s;
        } catch (IOException e) {
            throw new IllegalStateException("jvm2lean.sandbox: " + e);
        }
    }

    /** Remove everything in the sandbox (links are removed, not followed). */
    private static void cleanSandbox() {
        if (SANDBOX == null) return;
        try {
            Files.walkFileTree(SANDBOX, new java.nio.file.SimpleFileVisitor<Path>() {
                @Override
                public java.nio.file.FileVisitResult visitFile(Path f, java.nio.file.attribute.BasicFileAttributes a) throws IOException {
                    Files.delete(f);
                    return java.nio.file.FileVisitResult.CONTINUE;
                }

                @Override
                public java.nio.file.FileVisitResult postVisitDirectory(Path d, IOException e) throws IOException {
                    if (!d.equals(SANDBOX)) Files.delete(d);
                    return java.nio.file.FileVisitResult.CONTINUE;
                }
            });
        } catch (IOException e) {
            throw new IllegalStateException("cannot empty the sandbox: " + e);
        }
    }

    /**
     * What a run left in the sandbox: {@code | fs} and, by path, {@code F<path>=<bytes>} for a
     * regular file and {@code D<path>} for a directory (paths relative to the sandbox, in
     * hexadecimal).  Mirror of {@code showFs} in Run/Text.lean.
     */
    private static String fsSnapshot() {
        if (SANDBOX == null) return "";
        TreeMap<String, String> entries = new TreeMap<>();
        try (java.util.stream.Stream<Path> in = Files.walk(SANDBOX)) {
            for (Path f : (Iterable<Path>) in::iterator) {
                if (f.equals(SANDBOX)) continue;
                String rel = SANDBOX.relativize(f).toString();
                if (Files.isDirectory(f, java.nio.file.LinkOption.NOFOLLOW_LINKS)) entries.put(rel, "D" + Ir.hex(rel));
                else if (Files.isRegularFile(f, java.nio.file.LinkOption.NOFOLLOW_LINKS)) {
                    entries.put(rel, "F" + Ir.hex(rel) + "=" + java.util.HexFormat.of().formatHex(Files.readAllBytes(f)));
                } else if (Files.isSymbolicLink(f)) {
                    // (what the link points to, as the program gave it)
                    entries.put(rel, "L" + Ir.hex(rel) + "=" + java.util.HexFormat.of().formatHex(
                        Files.readSymbolicLink(f).toString().getBytes(java.nio.charset.StandardCharsets.UTF_8)));
                } else entries.put(rel, "O" + Ir.hex(rel));
            }
        } catch (IOException | java.io.UncheckedIOException e) {
            throw new IllegalStateException("cannot read the sandbox: " + e);
        }
        if (entries.isEmpty()) return "";
        StringBuilder sb = new StringBuilder(" | fs");
        for (String e : entries.values()) sb.append(' ').append(e);
        return sb.toString();
    }

    /** {@code withCallers}: for methods run by {@link #runInThread}, with the frames below them. */
    public static String settings(boolean withCallers) throws ReflectiveOperationException {
        Class<?> raw = Class.forName("jdk.internal.util.SystemProps$Raw");
        StringBuilder sb = new StringBuilder();
        if (withCallers) sb.append(callerLines());
        // the working directory; and the sandbox, which every run finds empty
        sb.append("cwd ").append(Ir.hex(System.getProperty("user.dir"))).append('\n');
        // files of this JVM's own installation that the JDK reads when it needs them: its
        // configuration and its time zone data (every test environment of the model has them)
        Path home = Path.of(System.getProperty("java.home"));
        List<Path> own = new ArrayList<>();
        try (java.util.stream.Stream<Path> in = Files.walk(home.resolve("conf"))) {
            in.filter(Files::isRegularFile).forEach(own::add);
        } catch (IOException | java.io.UncheckedIOException e) {
            // no configuration directory
        }
        own.add(home.resolve("lib/tzdb.dat"));
        own.add(home.resolve("lib/security/default.policy"));
        own.add(home.resolve("lib/security/blocked.certs"));
        own.sort(null);
        for (Path f : own) {
            try {
                if (Files.isRegularFile(f) && Files.size(f) < (1 << 20)) {
                    String hx = java.util.HexFormat.of().formatHex(Files.readAllBytes(f));
                    sb.append("file ").append(Ir.hex(f.toString())).append(' ').append(hx.isEmpty() ? "-" : hx).append('\n');
                }
            } catch (IOException e) {
                // not readable: not recorded
            }
        }
        // ... and which other files the installation has (the JDK looks for optional ones:
        // lib/currency.properties, lib/security/cacerts, ...): every test environment has
        // exactly the files of this installation in conf and lib
        for (String sub : new String[] {"conf", "lib"}) {
            Path dir = home.resolve(sub);
            if (!Files.isDirectory(dir)) continue;
            sb.append("closed ").append(Ir.hex(dir.toString())).append('\n');
            try (java.util.stream.Stream<Path> in = Files.walk(dir)) {
                for (Path f : in.filter(Files::isRegularFile).sorted().toList()) {
                    if (!own.contains(f) || Files.size(f) >= (1 << 20)) sb.append("have ").append(Ir.hex(f.toString())).append('\n');
                }
            } catch (IOException | java.io.UncheckedIOException e) {
                // not readable: not recorded
            }
        }
        // the directories of the class path: every test environment has exactly their files
        // (the JDK looks there for resources: the files of services, of resource bundles)
        for (String entry : programClassPath()) {
            if (entry.isEmpty()) continue;
            Path dir = Path.of(entry).toAbsolutePath().normalize();
            if (!Files.isDirectory(dir)) continue;
            sb.append("closed ").append(Ir.hex(dir.toString())).append('\n');
            try (java.util.stream.Stream<Path> in = Files.walk(dir)) {
                for (Path f : in.filter(Files::isRegularFile).sorted().toList()) {
                    if (!f.toString().endsWith(".class") && Files.size(f) < (1 << 16)) {
                        String hx = java.util.HexFormat.of().formatHex(Files.readAllBytes(f));
                        sb.append("file ").append(Ir.hex(f.toString())).append(' ').append(hx.isEmpty() ? "-" : hx).append('\n');
                    } else {
                        sb.append("have ").append(Ir.hex(f.toString())).append('\n');
                    }
                }
            } catch (IOException | java.io.UncheckedIOException e) {
                // not readable: not recorded
            }
        }
        // the time zone of this machine
        sb.append("tz ").append(Ir.hex(java.util.TimeZone.getDefault().getID())).append('\n');
        // the size of a page of memory on this machine
        try {
            Class<?> u = Class.forName("sun.misc.Unsafe");
            java.lang.reflect.Field f = u.getDeclaredField("theUnsafe");
            f.setAccessible(true);
            sb.append("pagesize ").append(u.getMethod("pageSize").invoke(f.get(null))).append('\n');
        } catch (ReflectiveOperationException | RuntimeException e) {
            // unknown: the model's environments choose
        }
        if (SANDBOX != null) sb.append("sandbox ").append(Ir.hex(SANDBOX.toString())).append('\n');
        Method vm = raw.getDeclaredMethod("vmProperties");
        vm.setAccessible(true);
        String[] props = (String[]) vm.invoke(null);
        for (int i = 0; i < props.length; i++) {
            String s = props[i];
            if (s == null) continue;
            // (the class path as the program would have it: without the harness's replay resolver)
            if (i > 0 && "java.class.path".equals(props[i - 1])) s = String.join(java.io.File.pathSeparator, programClassPath());
            sb.append("vmprop ").append(Ir.hex(s)).append('\n');
        }
        Method pf = raw.getDeclaredMethod("platformProperties");
        pf.setAccessible(true);
        for (String s : (String[]) pf.invoke(null)) sb.append("platprop ").append(s == null ? "null" : Ir.hex(s)).append('\n');
        sb.append("stdin ").append(Ir.hex(STDIN)).append('\n');
        for (String w : WARM) sb.append("warm ").append(Ir.hex(w)).append('\n');
        return sb.toString();
    }

    /** The entries of this JVM's class path that the program sees: not the directory of the
     *  resolver of replayed exchanges (out/tools-replay), which only HotSpot's side has. */
    static List<String> programClassPath() {
        List<String> out = new ArrayList<>();
        for (String e : System.getProperty("java.class.path", "").split(java.io.File.pathSeparator)) {
            if (!Path.of(e.isEmpty() ? "." : e).getFileName().toString().equals("tools-replay")) out.add(e);
        }
        return out;
    }

    /** What every run finds on its standard input (the model's test environments are given the same bytes). */
    static final String STDIN = "12 7 hello\n3.5 world\n-4 true\nlast line\n";

    /**
     * Classes of the JDK with a long static initialiser.  This JVM initialises them once; the
     * model's interpreter is told to initialise them once as well, before the cases, instead of
     * in every case.
     */
    static final String[] WARM = {"java/math/BigInteger", "java/math/BigDecimal",
        // the JDK's common cleaner (its thread is running in every JVM that has opened a file)
        "jdk/internal/ref/CleanerFactory"};

    /** A run that allocates more than this is not compared (the model has no notion of memory). */
    private static final long MAX_ALLOCATION = 32L << 20;
    /** A run that takes longer than this is not compared. */
    private static final long MAX_MILLIS = 10_000;

    /**
     * Run on a thread with a small stack, so that deep recursion is cut off early and uniformly;
     * measure what the run allocates.
     */
    private static String runInThread(Method m, Object[] args, String[] why) throws InterruptedException {
        return runInThread(m, args, null, null, why);
    }

    /** Was the JVM started with a time zone (-Duser.timezone)? */
    private static final boolean TIME_ZONE_GIVEN = java.lang.management.ManagementFactory.getRuntimeMXBean().getInputArguments().stream()
        .anyMatch(a -> a.startsWith("-Duser.timezone="));

    private static String runInThread(Method m, Object[] args, Recipe[] recipes, ClassLoader cl, String[] why)
        throws InterruptedException {
        return runInThread(() -> run(m, args, recipes, cl, why), why);
    }

    private static String runCallsInThread(Method[] ms, Recipe[][] rs, ClassLoader cl, String[] why) throws InterruptedException {
        return runInThread(() -> runCalls(ms, rs, cl, why), why);
    }

    private static String runInThread(java.util.function.Supplier<String> body, String[] why) throws InterruptedException {
        // The JDK sets the property user.timezone when it first needs the default time zone; a
        // run of the model starts before that.  (The harness runs all cases in one JVM.)
        if (!TIME_ZONE_GIVEN) System.clearProperty("user.timezone");
        String[] out = new String[1];
        long[] allocated = new long[1];
        com.sun.management.ThreadMXBean mx =
            (com.sun.management.ThreadMXBean) java.lang.management.ManagementFactory.getThreadMXBean();
        // the standard streams as System.initPhase1 creates them, over a buffer instead of the
        // file descriptor: what reaches the buffer is what the program wrote to the descriptor
        java.io.ByteArrayOutputStream o1 = new java.io.ByteArrayOutputStream();
        java.io.ByteArrayOutputStream o2 = new java.io.ByteArrayOutputStream();
        // standard input: as System.initPhase1 creates it (a BufferedInputStream), over the bytes
        java.io.InputStream in0 = System.in;
        System.setIn(new java.io.BufferedInputStream(new java.io.ByteArrayInputStream(
            STDIN.getBytes(java.nio.charset.StandardCharsets.UTF_8))));
        java.io.PrintStream out0 = System.out;
        java.io.PrintStream err0 = System.err;
        cleanSandbox();
        System.setOut(stdStream(o1, System.getProperty("stdout.encoding")));
        System.setErr(stdStream(o2, System.getProperty("stderr.encoding")));
        Thread t = new Thread(null, () -> {
            long before = mx.getCurrentThreadAllocatedBytes();
            try {
                out[0] = body.get();
            } catch (Throwable e) {
                why[0] = "resource:" + e.getClass().getSimpleName();
            }
            allocated[0] = mx.getCurrentThreadAllocatedBytes() - before;
        }, "main", 512 * 1024);
        // (like the thread a JVM starts a program in: not a daemon; a run that does not end in
        // time is left behind, and the harness ends the JVM itself: Main)
        t.setDaemon(false);
        t.start();
        t.join(MAX_MILLIS);
        System.setIn(in0);
        System.setOut(out0);
        System.setErr(err0);
        if (t.isAlive()) {
            why[0] = "time";
            return null;
        }
        if (allocated[0] > MAX_ALLOCATION) {
            why[0] = "large-allocation";
            return null;
        }
        if (out[0] == null && why[0] == null) why[0] = "harness:no result";
        if (out[0] == null) return null;
        // not flushed: what is still in a stream's own buffer has not been written
        return out[0] + written(1, o1) + written(2, o2) + fsSnapshot();
    }
}
