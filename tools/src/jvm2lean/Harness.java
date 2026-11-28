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
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.SplittableRandom;
import java.util.TreeMap;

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
    private static final String FUEL = "100000000";

    private final Path classesDir;
    private final Analysis an;
    private final long seed;
    private final int perMethod;

    public Harness(Path classesDir, Analysis an, long seed, int perMethod) {
        this.classesDir = classesDir;
        this.an = an;
        this.seed = seed;
        this.perMethod = perMethod;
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

    private static Object genArg(Class<?> t, SplittableRandom r, int k) {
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

    static boolean supportedType(Class<?> t, boolean asReturn) {
        if (t == void.class) return asReturn;
        if (t.isPrimitive()) return true;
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

    static String showArg(Object a, Class<?> t) {
        if (a == null) return "null";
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
        if (rt == void.class) return "ret void";
        if (v == null) return "ret null";
        if (rt == int.class || rt == byte.class || rt == short.class) return "ret int " + v;
        if (rt == long.class) return "ret long " + v;
        if (rt == float.class) return "ret float " + Float.floatToIntBits((Float) v);
        if (rt == double.class) return "ret double " + Double.doubleToLongBits((Double) v);
        if (rt == boolean.class) return "ret int " + ((Boolean) v ? 1 : 0);
        if (rt == char.class) return "ret int " + (int) (Character) v;
        return "ret " + showArray(v);
    }

    static String showThrown(Throwable t) {
        String msg = t.getMessage();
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
            } else {
                c[i] = a;
            }
        }
        return c;
    }

    /** Invoke and render the outcome; {@code null} if the run is not comparable (reason in {@code why}). */
    static String run(Method m, Object[] args, String[] why) {
        try {
            Object v = m.invoke(null, args);
            return showReturn(v, m.getReturnType()) + showArrays(args);
        } catch (InvocationTargetException e) {
            Throwable t = e.getCause();
            if (t instanceof Budget.Exceeded) {
                why[0] = "budget";
                return null;
            }
            if (t instanceof VirtualMachineError) {
                why[0] = "resource:" + t.getClass().getSimpleName();
                return null;
            }
            if (t instanceof LinkageError) {
                why[0] = "linkage:" + t.getClass().getSimpleName();
                return null;
            }
            try {
                return showThrown(t) + showArrays(args);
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
        } catch (ReflectiveOperationException | RuntimeException e) {
            why[0] = "harness:" + e;
            return null;
        }
    }

    // ---- driver ---------------------------------------------------------------------

    private static Class<?>[] paramTypes(MethodIr m, ClassLoader cl) throws ClassNotFoundException {
        MethodTypeDesc mt = MethodTypeDesc.ofDescriptor(m.desc);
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

    public void run(Path casesOut, Path expectedOut, Path summaryOut, URL[] deps) throws Exception {
        ClassLoader depLoader = new URLClassLoader(deps, Harness.class.getClassLoader());
        SubjectLoader plain = new SubjectLoader(classesDir, depLoader, false);
        SubjectLoader instr = new SubjectLoader(classesDir, depLoader, true);
        TreeMap<String, String> notTested = new TreeMap<>();
        int tested = 0;
        long cases = 0;
        long inconclusive = 0;
        try (PrintWriter cw = new PrintWriter(Files.newBufferedWriter(casesOut, StandardCharsets.UTF_8));
             PrintWriter ew = new PrintWriter(Files.newBufferedWriter(expectedOut, StandardCharsets.UTF_8));
             PrintWriter sw = new PrintWriter(Files.newBufferedWriter(summaryOut, StandardCharsets.UTF_8))) {
            for (MethodIr m : an.program) {
                String key = m.key();
                if (an.status.get(key) != Status.MODELED) {
                    notTested.put(key, "not fully modelled (" + an.status.get(key) + ")");
                    continue;
                }
                if (!m.initAssumptions.isEmpty()) {
                    notTested.put(key, "class has a static initialiser, which the harness does not run");
                    continue;
                }
                if (m.fromJdk && an.mayDiverge(m)) {
                    notTested.put(key, "JDK method with loops (cannot be instrumented with a budget)");
                    continue;
                }
                Method plainM;
                Method instrM;
                try {
                    plainM = find(m, m.fromJdk ? ClassLoader.getPlatformClassLoader() : plain);
                    instrM = m.fromJdk ? plainM : find(m, instr);
                } catch (ReflectiveOperationException | LinkageError | RuntimeException e) {
                    notTested.put(key, "cannot be invoked reflectively: " + e.getClass().getSimpleName());
                    continue;
                }
                if (plainM == null) {
                    notTested.put(key, m.fromJdk ? "non-public JDK method" : "signature outside the harness's input generators");
                    continue;
                }
                Class<?>[] ps = plainM.getParameterTypes();
                SplittableRandom rnd = new SplittableRandom(seed ^ (0x9E3779B97F4A7C15L * key.hashCode()));
                int emitted = 0;
                int skipped = 0;
                TreeMap<String, Integer> skipWhy = new TreeMap<>();
                int total = ps.length == 0 ? 1 : perMethod;
                for (int k = 0; k < total; k++) {
                    Object[] args = new Object[ps.length];
                    for (int i = 0; i < ps.length; i++) {
                        // boundary values on a diagonal with a different stride per parameter, then random
                        args[i] = genArg(ps[i], rnd, k < 64 ? (k * (i + 1) + i * 7) % 64 : 1000 + k);
                    }
                    String[] why = new String[1];
                    Object[] pre = copyArgs(args);
                    Budget.reset(TICKS);
                    String preflight = runInThread(instrM, pre, why);
                    if (preflight == null) {
                        skipped++;
                        skipWhy.merge(why[0], 1, Integer::sum);
                        continue;
                    }
                    Object[] real = copyArgs(args);
                    String outcome = m.fromJdk ? preflight : runInThread(plainM, real, why);
                    if (outcome != null && !sameOutcome(outcome, preflight) && System.getenv("JVM2LEAN_DEBUG") != null) {
                        System.err.println("DIFF " + key + "\n  pre : " + preflight + "\n  real: " + outcome);
                    }
                    if (outcome == null || !sameOutcome(outcome, preflight)) {
                        skipped++;
                        skipWhy.merge(outcome == null ? why[0] : "instrumented run differs", 1, Integer::sum);
                        continue;
                    }
                    String id = "m" + m.id + "_" + k;
                    cw.println("case " + id + " " + m.id + " " + FUEL);
                    for (int i = 0; i < ps.length; i++) cw.println(showArg(args[i], ps[i]));
                    ew.println(id + " " + outcome);
                    emitted++;
                }
                tested++;
                cases += emitted;
                inconclusive += skipped;
                sw.println(m.id + "\t" + key + "\t" + emitted + "\t" + skipped + "\t" + skipWhy);
            }
            for (var e : notTested.entrySet()) sw.println("-\t" + e.getKey() + "\tnot tested\t" + e.getValue());
        }
        System.out.println("harness: " + tested + " methods, " + cases + " cases, " + inconclusive
            + " inconclusive runs skipped, " + notTested.size() + " methods not tested");
    }

    /**
     * Equality of two rendered outcomes, ignoring the detail message of the exceptions the JVM
     * raises by itself: HotSpot may omit it (pre-allocated "fast throw" instances).
     */
    static boolean sameOutcome(String a, String b) {
        return stripImplicitMsg(a).equals(stripImplicitMsg(b));
    }

    private static String stripImplicitMsg(String s) {
        for (String c : new String[] {"java/lang/ArithmeticException", "java/lang/NullPointerException",
            "java/lang/ArrayIndexOutOfBoundsException", "java/lang/NegativeArraySizeException"}) {
            String pre = "threw " + c + " ";
            if (s.startsWith(pre)) {
                int bar = s.indexOf(" | ");
                return pre + "*" + (bar < 0 ? "" : s.substring(bar));
            }
        }
        return s;
    }

    /**
     * Invoke one method on explicit arguments and return the rendered outcome (used to reproduce
     * counterexamples of refuted claims on the real JVM).  Arguments are written like the lines of
     * a cases file: {@code int 5}, {@code long -1}, {@code null}, {@code iarr int 2 9 6}.
     */
    public static String invokeOnce(Path classesDir, Analysis an, String key, List<String> argSpecs, URL[] deps)
        throws Exception {
        MethodIr m = an.methods.get(key);
        if (m == null) throw new IllegalArgumentException("unknown method " + key);
        ClassLoader depLoader = new URLClassLoader(deps, Harness.class.getClassLoader());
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
        for (Class<?> p : ps) if (!supportedType(p, false)) return null;
        Method x = c.getDeclaredMethod(m.name, ps);
        if (!supportedType(x.getReturnType(), true)) return null;
        if (m.fromJdk) {
            if (!Modifier.isPublic(x.getModifiers()) || !Modifier.isPublic(c.getModifiers())) return null;
        } else {
            x.setAccessible(true);
        }
        return x;
    }

    /** Run on a thread with a small stack, so that deep recursion is cut off early and uniformly. */
    private static String runInThread(Method m, Object[] args, String[] why) throws InterruptedException {
        String[] out = new String[1];
        Thread t = new Thread(null, () -> {
            try {
                out[0] = run(m, args, why);
            } catch (Throwable e) {
                why[0] = "resource:" + e.getClass().getSimpleName();
            }
        }, "subject", 512 * 1024);
        t.start();
        t.join();
        if (out[0] == null && why[0] == null) why[0] = "harness:no result";
        return out[0];
    }
}
