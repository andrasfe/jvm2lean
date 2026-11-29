package feat;

import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;

/** Calls of native code (java.lang.foreign.Linker): functions of the C library, found by
 *  name and called through method handles, with arguments and results as C has them. */
public class Native_ {
    static MethodHandle find(String name, FunctionDescriptor d) {
        Linker linker = Linker.nativeLinker();
        return linker.downcallHandle(linker.defaultLookup().findOrThrow(name), d);
    }

    /** The length of a string in memory, with the handle bound to the function and without. */
    public static String strlen(int a) throws Throwable {
        MethodHandle strlen = find("strlen", FunctionDescriptor.of(ValueLayout.JAVA_LONG, ValueLayout.ADDRESS));
        Linker linker = Linker.nativeLinker();
        MethodHandle unbound = linker.downcallHandle(FunctionDescriptor.of(ValueLayout.JAVA_LONG, ValueLayout.ADDRESS));
        MemorySegment f = linker.defaultLookup().findOrThrow("strlen");
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment s = arena.allocateFrom("hello " + a);
            MemorySegment empty = arena.allocateFrom("");
            long n = (long) strlen.invokeExact(s);
            long e = (long) strlen.invokeExact(empty);
            long u = (long) unbound.invokeExact(f, s);
            Object boxed = strlen.invoke(s.asSlice(2));
            return n + " " + e + " " + u + " " + boxed + " " + strlen.type() + " " + unbound.type() + " " + (f.address() != 0) + " " + f.byteSize();
        }
    }

    /** Functions of integers, and of characters. */
    public static String numbers(int a) throws Throwable {
        MethodHandle abs = find("abs", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.JAVA_INT));
        MethodHandle labs = find("labs", FunctionDescriptor.of(ValueLayout.JAVA_LONG, ValueLayout.JAVA_LONG));
        MethodHandle toupper = find("toupper", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.JAVA_INT));
        MethodHandle isdigit = find("isdigit", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.JAVA_INT));
        int x = (int) abs.invokeExact(-a - 3);
        long y = (long) labs.invokeExact(-5_000_000_000L - a);
        int up = (int) toupper.invokeExact((int) 'q');
        int same = (int) toupper.invokeExact((int) '7');
        boolean digit = (int) isdigit.invokeExact((int) '7') != 0, not = (int) isdigit.invokeExact((int) 'x') != 0;
        return x + " " + y + " " + (char) up + " " + (char) same + " " + digit + " " + not;
    }

    /** Functions of memory: comparison, copying, filling, searching. */
    public static String memory(int a) throws Throwable {
        MethodHandle strcmp = find("strcmp", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS));
        MethodHandle memcpy = find("memcpy", FunctionDescriptor.of(ValueLayout.ADDRESS, ValueLayout.ADDRESS, ValueLayout.ADDRESS, ValueLayout.JAVA_LONG));
        MethodHandle memset = find("memset", FunctionDescriptor.of(ValueLayout.ADDRESS, ValueLayout.ADDRESS, ValueLayout.JAVA_INT, ValueLayout.JAVA_LONG));
        MethodHandle strchr = find("strchr", FunctionDescriptor.of(ValueLayout.ADDRESS, ValueLayout.ADDRESS, ValueLayout.JAVA_INT));
        MethodHandle memcmp = find("memcmp", FunctionDescriptor.of(ValueLayout.JAVA_INT, ValueLayout.ADDRESS, ValueLayout.ADDRESS, ValueLayout.JAVA_LONG));
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment x = arena.allocateFrom("apple" + (a & 1)), y = arena.allocateFrom("apricot"), z = arena.allocate(16);
            int c1 = Integer.signum((int) strcmp.invokeExact(x, y)), c2 = Integer.signum((int) strcmp.invokeExact(y, x)), c3 = (int) strcmp.invokeExact(x, x);
            MemorySegment r = (MemorySegment) memcpy.invokeExact(z, y, 8L);
            String copied = z.getString(0);
            MemorySegment r2 = (MemorySegment) memset.invokeExact(z.asSlice(1), (int) '-', 3L);
            String filled = z.getString(0);
            MemorySegment at = (MemorySegment) strchr.invokeExact(y, (int) 'c'), none = (MemorySegment) strchr.invokeExact(y, (int) 'z');
            int m = Integer.signum((int) memcmp.invokeExact(x, y, 2L)), m2 = Integer.signum((int) memcmp.invokeExact(x, y, 3L));
            return c1 + " " + c2 + " " + c3 + " " + (r.address() == z.address()) + " " + copied + " " + (r2.address() == z.address() + 1) + " " + filled + " "
                + (at.address() - y.address()) + " " + none.equals(MemorySegment.NULL) + " " + m + " " + m2;
        }
    }

    /** Functions of floating-point numbers that are exact by their definition. */
    public static String maths(double d) throws Throwable {
        FunctionDescriptor one = FunctionDescriptor.of(ValueLayout.JAVA_DOUBLE, ValueLayout.JAVA_DOUBLE);
        FunctionDescriptor two = FunctionDescriptor.of(ValueLayout.JAVA_DOUBLE, ValueLayout.JAVA_DOUBLE, ValueLayout.JAVA_DOUBLE);
        double s = (double) find("sqrt", one).invokeExact(d), f = (double) find("floor", one).invokeExact(d), c = (double) find("ceil", one).invokeExact(d);
        double a = (double) find("fabs", one).invokeExact(d), m = (double) find("fmod", two).invokeExact(d, 2.5);
        return s + " " + f + " " + c + " " + a + " " + m;
    }

    /** Memory from the C library, and what it says of the process. */
    public static String allocated(int a) throws Throwable {
        MethodHandle malloc = find("malloc", FunctionDescriptor.of(ValueLayout.ADDRESS, ValueLayout.JAVA_LONG));
        MethodHandle free = find("free", FunctionDescriptor.ofVoid(ValueLayout.ADDRESS));
        MethodHandle getpid = find("getpid", FunctionDescriptor.of(ValueLayout.JAVA_INT));
        MemorySegment p = ((MemorySegment) malloc.invokeExact(24L)).reinterpret(24);
        p.set(ValueLayout.JAVA_LONG, 8, 77L + a);
        long back = p.get(ValueLayout.JAVA_LONG, 8);
        free.invokeExact(p);
        free.invokeExact(MemorySegment.NULL);
        int pid = (int) getpid.invokeExact();
        return back + " " + (p.address() != 0) + " " + (pid == ProcessHandle.current().pid());
    }

    /** What is refused before any native code runs: a null function, memory of the heap, a
     *  name that is no function. */
    public static String refused(int a) throws Throwable {
        Linker linker = Linker.nativeLinker();
        MethodHandle unbound = linker.downcallHandle(FunctionDescriptor.of(ValueLayout.JAVA_LONG, ValueLayout.ADDRESS));
        StringBuilder sb = new StringBuilder();
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment s = arena.allocateFrom("x");
            try {
                long n = (long) unbound.invokeExact(MemorySegment.NULL, s);
                sb.append(n);
            } catch (IllegalArgumentException e) {
                sb.append(e.getMessage());
            }
            MethodHandle strlen = find("strlen", FunctionDescriptor.of(ValueLayout.JAVA_LONG, ValueLayout.ADDRESS));
            try {
                long n = (long) strlen.invokeExact(MemorySegment.ofArray(new byte[] {65, 0}));
                sb.append(' ').append(n);
            } catch (IllegalArgumentException e) {
                sb.append(" | ").append(e.getMessage(), 0, e.getMessage().indexOf(':'));
            }
        }
        try {
            linker.defaultLookup().findOrThrow("strlen\0more");
            sb.append(" found");
        } catch (java.util.NoSuchElementException e) {
            sb.append(" | no such");
        }
        try {
            linker.downcallHandle(FunctionDescriptor.of(ValueLayout.JAVA_LONG.withByteAlignment(2), ValueLayout.ADDRESS));
            sb.append(" linked");
        } catch (IllegalArgumentException e) {
            sb.append(" | ").append(e.getMessage());
        }
        return sb.toString();
    }
}
