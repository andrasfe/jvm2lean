package jdk.internal.foreign.abi;

import java.lang.invoke.MethodType;
import java.util.HashMap;
import jdk.internal.misc.ModelEnv;
import jdk.internal.misc.Unsafe;

/**
 * Native code in the model.  A program reaches native code through
 * {@code java.lang.foreign.Linker}: it looks a function up by name and calls it through a
 * method handle, whose innermost step is the JVM's ({@code MethodHandle.linkToNative}).
 * The model has no native code; it has some functions of the C library, each written here
 * from its definition in the C standard (ISO/IEC 9899:2018, section 7; POSIX for
 * {@code getpid}), on the memory outside the heap that the model has
 * ({@code jdk.internal.misc.Unsafe}).  Any other function is outside the model when it is
 * looked up; so is a call the C standard gives no meaning (memory that is not there, an
 * argument outside a function's domain, another type than the function's), and a result
 * the standard leaves to the implementation unless the environment can say it.
 *
 * <p>The types are those of the C data model the JDK's linker has on the systems of the
 * model ({@code int}: 32 bits; {@code long}, {@code size_t}, pointers: 64).  This class
 * exists only in the model (tools/rt); the methods of the JDK that would enter native code
 * are replaced by calls of its methods (tools: Boot.PATCHES; ModelHandles.callBoxed).
 */
public final class ModelNative {
    private ModelNative() { }

    private static final Unsafe U = Unsafe.getUnsafe();

    /** The functions the model has, in the order of their addresses. */
    private static final String[] NAMES = {
        "strlen", "strnlen", "strcmp", "strncmp", "memcmp", "memcpy", "memmove", "memset", "strcpy", "strncpy", "strcat", "strchr",
        "strrchr", "strstr", "abs", "labs", "llabs", "toupper", "tolower", "isalpha", "isdigit", "isspace", "isupper", "islower",
        "isalnum", "isxdigit", "atoi", "atol", "strtol", "getpid", "malloc", "calloc", "free", "sqrt", "fabs", "floor", "ceil", "trunc",
        "fmod", "copysign", "time", "getenv"};

    private static long base;
    private static long stubs;
    private static HashMap<String, Long> environment;

    /** Where the C library is in memory: the environment's (a multiple of the page size). */
    private static synchronized long base() {
        if (base == 0) base = 0x100000000L + ((ModelEnv.ask("address of the C library", 0) & 0xFFFFFFL) << 14);
        return base;
    }

    /** {@code NativeLibrary.findEntry0}: the address of the function with this name. */
    public static long symbol(String name) {
        for (int i = 0; i < NAMES.length; i++) {
            if (NAMES[i].equals(name)) return base() + 16L * (i + 1);
        }
        ModelEnv.outside("the native function " + name + " (the model has some functions of the C library)");
        return 0;
    }

    /**
     * {@code NativeEntryPoint.makeDowncallStub}: the address of the code the JVM makes for a
     * call of one shape.  None of the model's functions returns a structure in memory or
     * leaves a state for the caller to pick up ({@code errno}).
     */
    public static synchronized long stub(boolean returnBuffer, int capturedState) {
        if (returnBuffer) ModelEnv.outside("a native call that returns a structure in memory");
        if (capturedState != 0) ModelEnv.outside("a native call that keeps the state the function leaves (errno)");
        stubs += 64;
        return base() + 0x10000L + stubs;
    }

    private static RuntimeException undefined(String what) {
        ModelEnv.outside("a call of the C library that the C standard gives no meaning: " + what);
        return new IllegalStateException();
    }

    private static long l(Object o, String f) {
        if (o instanceof Long x) return x;
        throw undefined(f + " with another type of argument than the function's");
    }

    private static int i(Object o, String f) {
        if (o instanceof Integer x) return x;
        throw undefined(f + " with another type of argument than the function's");
    }

    private static double d(Object o, String f) {
        if (o instanceof Double x) return x;
        throw undefined(f + " with another type of argument than the function's");
    }

    private static int at(long p) {
        return U.getByte(p) & 0xFF;
    }

    private static long strlen(long s) {
        long n = 0;
        while (at(s + n) != 0) n++;
        return n;
    }

    /** What a comparison gives for two bytes that differ: a number of the sign of their
     *  difference — which, the standard leaves open; the environment says whether the
     *  library gives the difference itself. */
    private static int differ(int x, int y) {
        return (ModelEnv.ask("the C library compares by difference", 0) & 1) == 0 ? x - y : (x < y ? -1 : 1);
    }

    private static int compare(long a, long b, long n, boolean strings) {
        for (long k = 0; k < n; k++) {
            int x = at(a + k), y = at(b + k);
            if (x != y) return differ(x, y);
            if (strings && x == 0) return 0;
        }
        return 0;
    }

    private static void copy(long to, long from, long n, String f) {
        if (n != 0 && to < from + n && from < to + n) throw undefined(f + " of memory that overlaps");
        for (long k = 0; k < n; k++) U.putByte(to + k, U.getByte(from + k));
    }

    /** A character of the basic execution character set, or EOF: of any other the answer is the locale's. */
    private static int ch(int c, String f) {
        if (c < -1 || c > 127) {
            ModelEnv.outside("the C library's " + f + " of a character outside ASCII (the locale's)");
        }
        return c;
    }

    private static boolean space(int c) {
        return c == ' ' || (c >= 9 && c <= 13);
    }

    private static long strtol(long s, long end, int radix, String f) {
        if (radix != 0 && (radix < 2 || radix > 36)) throw undefined(f + " with a base that is none");
        long p = s;
        while (space(at(p))) p++;
        boolean neg = false;
        if (at(p) == '+' || at(p) == '-') {
            neg = at(p) == '-';
            p++;
        }
        if ((radix == 0 || radix == 16) && at(p) == '0' && (at(p + 1) | 32) == 'x' && Character.digit(at(p + 2), 16) >= 0) {
            p += 2;
            radix = 16;
        } else if (radix == 0) {
            radix = at(p) == '0' ? 8 : 10;
        }
        long v = 0;
        boolean any = false, over = false;
        for (int dg; (dg = at(p) < 128 ? Character.digit(at(p), radix) : -1) >= 0; p++) {
            any = true;
            if (!over) {
                // (negative, to have the smallest number)
                if (v < (Long.MIN_VALUE + dg) / radix) over = true;
                else v = v * radix - dg;
            }
        }
        if (!any) p = s;
        if (end != 0) U.putLong(end, p);
        if (over || (!neg && v == Long.MIN_VALUE)) {
            // (LONG_MAX or LONG_MIN, and errno — which this call does not let the program see)
            return neg ? Long.MIN_VALUE : Long.MAX_VALUE;
        }
        return neg ? v : -v;
    }

    /**
     * {@code MethodHandle.linkToNative(target, arguments..., entry)}: the call of the function
     * at the address {@code target}, with arguments and result as the JVM passes them (a
     * {@code long} for a pointer).
     */
    public static Object call(NativeEntryPoint entry, Object[] args) {
        MethodType t = entry.type();
        for (Class<?> p : t.parameterList()) {
            if (!p.isPrimitive()) ModelEnv.outside("a native call that is given memory of the heap");
        }
        long target = (Long) args[0];
        long k = (target - base()) / 16 - 1;
        if (k < 0 || k >= NAMES.length || (target - base()) % 16 != 0) {
            ModelEnv.outside("a call of native code at an address that is no function of the model's");
        }
        String f = NAMES[(int) k];
        Object r = apply(f, args);
        Class<?> rt = t.returnType();
        boolean fits = r == null ? rt == void.class : r instanceof Long ? rt == long.class : r instanceof Integer ? rt == int.class : rt == double.class;
        if (!fits) throw undefined(f + " with another type of result than the function's");
        return r;
    }

    private static Object apply(String f, Object[] a) {
        int n = a.length - 1;
        switch (f) {
            case "strlen": need(f, n, 1); return strlen(l(a[1], f));
            case "strnlen": {
                need(f, n, 2);
                long s = l(a[1], f), max = l(a[2], f), k = 0;
                while (Long.compareUnsigned(k, max) < 0 && at(s + k) != 0) k++;
                return k;
            }
            case "strcmp": need(f, n, 2); return compare(l(a[1], f), l(a[2], f), Long.MAX_VALUE, true);
            case "strncmp": need(f, n, 3); return compare(l(a[1], f), l(a[2], f), size(a[3], f), true);
            case "memcmp": need(f, n, 3); return compare(l(a[1], f), l(a[2], f), size(a[3], f), false);
            case "memcpy": need(f, n, 3); copy(l(a[1], f), l(a[2], f), size(a[3], f), f); return a[1];
            case "memmove": {
                need(f, n, 3);
                long to = l(a[1], f), from = l(a[2], f), len = size(a[3], f);
                byte[] tmp = new byte[(int) Math.min(len, Integer.MAX_VALUE - 8)];
                if (tmp.length != len) throw undefined(f + " of more memory than there is");
                for (int k = 0; k < tmp.length; k++) tmp[k] = U.getByte(from + k);
                for (int k = 0; k < tmp.length; k++) U.putByte(to + k, tmp[k]);
                return a[1];
            }
            case "memset": {
                need(f, n, 3);
                long to = l(a[1], f), len = size(a[3], f);
                byte b = (byte) i(a[2], f);
                for (long k = 0; k < len; k++) U.putByte(to + k, b);
                return a[1];
            }
            case "strcpy": {
                need(f, n, 2);
                long from = l(a[2], f);
                copy(l(a[1], f), from, strlen(from) + 1, f);
                return a[1];
            }
            case "strncpy": {
                need(f, n, 3);
                long to = l(a[1], f), from = l(a[2], f), len = size(a[3], f), k = 0;
                long have = 0;
                while (have < len && at(from + have) != 0) have++;
                if (len != 0 && to < from + Math.min(have + 1, len) && from < to + len) throw undefined(f + " of memory that overlaps");
                for (; k < have; k++) U.putByte(to + k, U.getByte(from + k));
                for (; k < len; k++) U.putByte(to + k, (byte) 0);
                return a[1];
            }
            case "strcat": {
                need(f, n, 2);
                long to = l(a[1], f), from = l(a[2], f);
                copy(to + strlen(to), from, strlen(from) + 1, f);
                return a[1];
            }
            case "strchr": case "strrchr": {
                need(f, n, 2);
                long s = l(a[1], f), found = 0;
                int c = i(a[2], f) & 0xFF;
                for (long k = 0; ; k++) {
                    int x = at(s + k);
                    if (x == c) {
                        found = s + k;
                        if (f.equals("strchr")) break;
                    }
                    if (x == 0) break;
                }
                return found;
            }
            case "strstr": {
                need(f, n, 2);
                long s = l(a[1], f), sub = l(a[2], f), m = strlen(sub), len = strlen(s);
                for (long k = 0; k + m <= len; k++) {
                    long j = 0;
                    while (j < m && at(s + k + j) == at(sub + j)) j++;
                    if (j == m) return s + k;
                }
                return 0L;
            }
            case "abs": {
                need(f, n, 1);
                int x = i(a[1], f);
                if (x == Integer.MIN_VALUE) throw undefined("abs of the smallest int");
                return Math.abs(x);
            }
            case "labs": case "llabs": {
                need(f, n, 1);
                long x = l(a[1], f);
                if (x == Long.MIN_VALUE) throw undefined(f + " of the smallest long");
                return Math.abs(x);
            }
            case "toupper": { need(f, n, 1); int c = ch(i(a[1], f), f); return c >= 'a' && c <= 'z' ? c - 32 : c; }
            case "tolower": { need(f, n, 1); int c = ch(i(a[1], f), f); return c >= 'A' && c <= 'Z' ? c + 32 : c; }
            // (the classifying functions give "nonzero" for yes: which number, the environment says)
            case "isalpha": { need(f, n, 1); int c = ch(i(a[1], f), f); return yes((c | 32) >= 'a' && (c | 32) <= 'z' && c >= 0); }
            case "isdigit": { need(f, n, 1); int c = ch(i(a[1], f), f); return yes(c >= '0' && c <= '9'); }
            case "isspace": { need(f, n, 1); int c = ch(i(a[1], f), f); return yes(space(c)); }
            case "isupper": { need(f, n, 1); int c = ch(i(a[1], f), f); return yes(c >= 'A' && c <= 'Z'); }
            case "islower": { need(f, n, 1); int c = ch(i(a[1], f), f); return yes(c >= 'a' && c <= 'z'); }
            case "isalnum": { need(f, n, 1); int c = ch(i(a[1], f), f); return yes(c >= 0 && (((c | 32) >= 'a' && (c | 32) <= 'z') || (c >= '0' && c <= '9'))); }
            case "isxdigit": { need(f, n, 1); int c = ch(i(a[1], f), f); return yes(c >= 0 && Character.digit(c, 16) >= 0); }
            case "atoi": {
                need(f, n, 1);
                long v = strtol(l(a[1], f), 0, 10, f);
                if (v != (int) v) throw undefined("atoi of a number that is no int");
                return (int) v;
            }
            case "atol": {
                need(f, n, 1);
                long s = l(a[1], f), v = strtol(s, 0, 10, f);
                if (v == Long.MAX_VALUE || v == Long.MIN_VALUE) throw undefined("atol of a number that may be no long");
                return v;
            }
            case "strtol": need(f, n, 3); return strtol(l(a[1], f), l(a[2], f), i(a[3], f), f);
            case "getpid": need(f, n, 0); return (int) ProcessHandle.current().pid();
            case "malloc": {
                need(f, n, 1);
                long len = l(a[1], f);
                if (len == 0) ModelEnv.outside("malloc(0): a null pointer or not, as the C library likes");
                // (more than half of all addresses: there is no such memory)
                return len < 0 ? 0L : U.allocateMemory(len);
            }
            case "calloc": {
                need(f, n, 2);
                long count = l(a[1], f), each = l(a[2], f);
                if (count == 0 || each == 0) ModelEnv.outside("calloc of nothing: a null pointer or not, as the C library likes");
                if (count < 0 || each < 0 || Math.multiplyHigh(count, each) != 0 || count * each < 0) return 0L;
                long p = U.allocateMemory(count * each);
                U.setMemory(p, count * each, (byte) 0);
                return p;
            }
            case "free": {
                need(f, n, 1);
                long p = l(a[1], f);
                if (p != 0) U.freeMemory(p);
                return null;
            }
            case "sqrt": need(f, n, 1); return Math.sqrt(d(a[1], f));
            case "fabs": need(f, n, 1); return Math.abs(d(a[1], f));
            case "floor": need(f, n, 1); return Math.floor(d(a[1], f));
            case "ceil": need(f, n, 1); return Math.ceil(d(a[1], f));
            case "trunc": { need(f, n, 1); double x = d(a[1], f); return x < 0 ? Math.ceil(x) : Math.floor(x); }
            case "fmod": need(f, n, 2); return d(a[1], f) % d(a[2], f);
            case "copysign": need(f, n, 2); return Math.copySign(d(a[1], f), d(a[2], f));
            case "time": {
                need(f, n, 1);
                long p = l(a[1], f), now = Math.floorDiv(System.currentTimeMillis(), 1000L);
                if (p != 0) U.putLong(p, now);
                return now;
            }
            case "getenv": {
                need(f, n, 1);
                long s = l(a[1], f), len = strlen(s);
                byte[] name = new byte[(int) len];
                for (int k = 0; k < name.length; k++) name[k] = U.getByte(s + k);
                for (byte b : name) {
                    if (b < 0) ModelEnv.outside("getenv of a name outside ASCII (bytes to C, text to Java)");
                }
                return variable(new String(name, sun.nio.cs.ISO_8859_1.INSTANCE));
            }
            default:
                throw new InternalError(f);
        }
    }

    private static void need(String f, int given, int wanted) {
        if (given != wanted) throw undefined(f + " with another number of arguments than the function has");
    }

    private static long size(Object o, String f) {
        long v = l(o, f);
        if (v < 0) throw undefined(f + " of more memory than there is");
        return v;
    }

    private static int yes(boolean b) {
        return b ? 1 + (int) (ModelEnv.ask("what the C library says for yes", 0) & 0x7FFF) : 0;
    }

    /** The value of a variable of the process's environment, as a string in memory that
     *  stays where it is; null if there is none. */
    private static synchronized long variable(String name) {
        if (environment == null) environment = new HashMap<>();
        Long known = environment.get(name);
        if (known != null) return known;
        String v = System.getenv(name);
        long p = 0;
        if (v != null) {
            for (int k = 0; k < v.length(); k++) {
                if (v.charAt(k) > 127) ModelEnv.outside("getenv of a value outside ASCII (bytes to C, text to Java)");
            }
            byte[] bytes = v.getBytes(sun.nio.cs.ISO_8859_1.INSTANCE);
            p = U.allocateMemory(bytes.length + 1);
            for (int k = 0; k < bytes.length; k++) U.putByte(p + k, bytes[k]);
            U.putByte(p + bytes.length, (byte) 0);
        }
        environment.put(name, p);
        return p;
    }
}
