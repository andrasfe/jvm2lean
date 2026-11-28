package feat;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

/** The detail messages of the exceptions the JVM raises by itself. */
public class Messages_ {
    static class Plain {
        Object copy() throws CloneNotSupportedException {
            return clone();
        }
    }

    interface Shape {}
    static final class Circle implements Shape {}
    static final class Square implements Shape {}

    static Object pick(int a) {
        Object[] os = {"text", 42, 4.5, new int[2], new String[1], new Circle(), new Square(), new ArrayList<String>(), new Object[0][0],
                       Messages_.class, new StringBuilder("sb"), 'c', new HashMap<String, String>(), Thread.currentThread(), new long[1][1]};
        return os[Math.floorMod(a, os.length)];
    }

    public static String casts(int a, int b) {
        Object o = pick(a);
        try {
            switch (Math.floorMod(b, 10)) {
                case 0: return "s" + ((String) o).length();
                case 1: return "i" + (Integer) o;
                case 2: return "c" + ((Circle) o).hashCode() * 0;
                case 3: return "l" + ((List<?>) o).size();
                case 4: return "a" + ((int[]) o).length;
                case 5: return "o" + ((Object[]) o).length;
                case 6: return "t" + ((String[]) o).length;
                case 7: return "h" + ((Shape) o).getClass().getSimpleName();
                case 8: return "m" + ((Map<?, ?>) o).size();
                default: return "n" + ((Number) o).intValue();
            }
        } catch (ClassCastException e) {
            return e.getMessage();
        }
    }

    public static String stores(int a, int b) {
        Object[][] arrays = {new String[2], new Integer[2], new Shape[2], new Circle[2], new Number[2], new int[2][], new Object[2][], new List[2]};
        Object[] arr = arrays[Math.floorMod(b, arrays.length)];
        try {
            arr[1] = pick(a);
            return "stored " + arr[1].getClass().getName();
        } catch (ArrayStoreException e) {
            return e.getMessage();
        }
    }

    public static String copies(int a, int b, int c) {
        Object[] srcs = {new int[] {1, 2, 3}, new long[] {4, 5}, new Object[] {"a", 1, "c"}, new String[] {"x", "y", "z"}, "not an array",
                         new byte[4], new Integer[] {7, 8}, new Object[][] {{1}, {2}}, new double[3], new char[] {'a', 'b'}, new boolean[2],
                         new short[2], new float[2], new Shape[] {new Circle(), new Square()}};
        Object[] dsts = {new int[3], new long[3], new Object[3], new String[3], new StringBuilder(), new byte[2], new Integer[3], new Number[3],
                         new double[2], new char[2], new Circle[2], new Object[1][], new CharSequence[3], new boolean[1]};
        Object s = srcs[Math.floorMod(a, srcs.length)];
        Object d = dsts[Math.floorMod(b, dsts.length)];
        int[][] ranges = {{0, 0, 2}, {0, 0, 3}, {-1, 0, 1}, {0, -2, 1}, {0, 0, -3}, {2, 0, 2}, {0, 2, 2}, {1, 1, 1}, {0, 0, 0}, {5, 0, 0}, {0, 7, 0},
                          {Integer.MAX_VALUE, 0, 2}, {1, Integer.MAX_VALUE, Integer.MAX_VALUE}};
        int[] r = ranges[Math.floorMod(c, ranges.length)];
        try {
            System.arraycopy(s, r[0], d, r[1], r[2]);
            return "copied " + (d instanceof Object[] os ? java.util.Arrays.toString(os) : d.getClass().getSimpleName());
        } catch (ArrayStoreException | IndexOutOfBoundsException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage() + (d instanceof Object[] os && !(d instanceof Object[][]) ? " " + java.util.Arrays.toString(os) : "");
        }
    }

    /** Classes of different modules and loaders of the JDK. */
    public static String modules(int a, int b) {
        Object[] os = {new java.sql.Timestamp(0L), java.util.logging.Level.INFO, "text", new java.sql.Date(0L), java.math.BigInteger.ONE,
                       new java.util.logging.LogRecord(java.util.logging.Level.FINE, "m"), new java.sql.Time[1], new java.util.logging.Level[0][0]};
        Object o = os[Math.floorMod(a, os.length)];
        try {
            switch (Math.floorMod(b, 7)) {
                case 0: return "s" + ((String) o).length();
                case 1: return "t" + ((java.sql.Timestamp) o).getTime();
                case 2: return "l" + ((java.util.logging.Level) o).intValue();
                case 3: return "d" + ((java.sql.Date) o).getTime();
                case 4: return "r" + ((java.util.logging.LogRecord) o).getMessage();
                case 5: return "a" + ((java.sql.Time[]) o).length;
                default: return "n" + ((Number) o).intValue();
            }
        } catch (ClassCastException e) {
            return e.getMessage();
        }
    }

    public static String clones(int a) {
        try {
            return "cloned " + new Plain().copy();
        } catch (CloneNotSupportedException e) {
            return e.getMessage() + " " + a;
        }
    }

    @SuppressWarnings({"unchecked", "rawtypes"})
    public static String pollution(int a) {
        Function<String, Integer> length = String::length;
        Function<Integer, Integer> twice = x -> x * 2;
        List raw = new ArrayList<String>();
        raw.add(pick(a));
        try {
            switch (Math.floorMod(a, 4)) {
                case 0: return "f" + ((Function) length).apply(pick(a + 1));
                case 1: return "g" + ((Function) twice).apply(pick(a));
                case 2: {
                    List<String> strings = raw;
                    return "e" + strings.get(0).length();
                }
                default: {
                    List<Integer> ints = raw;
                    int v = ints.get(0);
                    return "v" + v;
                }
            }
        } catch (ClassCastException e) {
            return e.getMessage();
        }
    }

    public static String others(int a, int b) {
        try {
            switch (Math.floorMod(a, 6)) {
                case 0: return "d" + (a / b);
                case 1: return "n" + new int[b].length;
                case 2: return "x" + new int[3][b].length;
                case 3: return "y" + "abc".charAt(b);
                case 4: return "z" + new long[2][Math.floorMod(b, 3)][b - 1].length;
                default: return "w" + ((Object[]) new String[1])[b].hashCode();
            }
        } catch (RuntimeException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }
}
