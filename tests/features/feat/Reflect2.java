package feat;

import java.lang.reflect.Array;
import java.lang.reflect.RecordComponent;
import java.util.Arrays;

/** More of reflection: arrays (java.lang.reflect.Array), interfaces, records, sealed classes, nests. */
public class Reflect2 {
    interface Shape { double area(); }
    sealed interface Expr permits Num, Add, Neg { }
    record Num(int value) implements Expr { }
    record Add(Expr left, Expr right) implements Expr { }
    record Neg(Expr inner) implements Expr { }
    record Pair<A, B>(A first, B second) implements Comparable<Pair<A, B>>, java.io.Serializable {
        public int compareTo(Pair<A, B> o) { return 0; }
    }
    static final class Circle implements Shape, Cloneable {
        final double r;
        Circle(double r) { this.r = r; }
        public double area() { return 3 * r * r; }
    }
    static class Inner { class Deep { } }
    enum Colour { RED, GREEN }

    static String err(Throwable t) {
        return t.getClass().getName() + ":" + t.getMessage();
    }

    public static String lengths(int n) {
        Object[] arrays = {new int[n & 7], new String[(n >> 3) & 7], new long[1][2], new boolean[0], "text", null, n};
        StringBuilder sb = new StringBuilder();
        for (Object a : arrays) {
            try {
                sb.append(Array.getLength(a));
            } catch (RuntimeException e) {
                sb.append(err(e));
            }
            sb.append(' ');
        }
        return sb.toString();
    }

    public static String gets(int i, int which) {
        Object[] arrays = {new int[] {1, -2, 3}, new byte[] {4, -5}, new char[] {'x', 'y'}, new short[] {7}, new long[] {8L, -9L},
            new float[] {1.5f, Float.NaN}, new double[] {-2.5, 0.0}, new boolean[] {true, false}, new String[] {"a", null, "c"},
            new int[][] {{1}, {2, 3}}, "no array", null};
        Object a = arrays[Math.floorMod(which, arrays.length)];
        StringBuilder sb = new StringBuilder();
        try {
            Object v = Array.get(a, i);
            sb.append(v == null ? "null" : v.getClass().getName() + "=" + (v instanceof int[] x ? Arrays.toString(x) : v.toString()));
            sb.append(v != null && v == Array.get(a, i) ? " same" : " other");
        } catch (RuntimeException e) {
            sb.append(err(e));
        }
        return sb.toString();
    }

    /** Every widening of `Array.get<K>` and `Array.set<K>`, and of `Field.get<K>`, on negative numbers too. */
    public static String widened(int v) throws ReflectiveOperationException {
        Object[] arrays = {new byte[] {(byte) v, -5}, new short[] {(short) v, -300}, new char[] {(char) v, '\uffff'}, new int[] {v, -7},
            new long[] {v, -9L}, new float[] {v, -1.5f}};
        StringBuilder sb = new StringBuilder();
        for (Object a : arrays) {
            for (int i = 0; i < 2; i++) {
                for (int k = 0; k < 5; k++) {
                    try {
                        switch (k) {
                            case 0 -> sb.append(Array.getShort(a, i));
                            case 1 -> sb.append(Array.getInt(a, i));
                            case 2 -> sb.append(Array.getLong(a, i));
                            case 3 -> sb.append(Float.floatToIntBits(Array.getFloat(a, i)));
                            default -> sb.append(Double.doubleToLongBits(Array.getDouble(a, i)));
                        }
                    } catch (IllegalArgumentException e) {
                        sb.append('!');
                    }
                    sb.append(k < 4 ? ',' : ' ');
                }
            }
        }
        long[] longs = new long[3];
        double[] doubles = new double[3];
        int[] ints = new int[2];
        Array.setByte(longs, 0, (byte) (v | 0x80));
        Array.setShort(longs, 1, (short) -2);
        Array.setInt(longs, 2, v | Integer.MIN_VALUE);
        Array.setByte(doubles, 0, (byte) -3);
        Array.setLong(doubles, 1, -4L - v);
        Array.setChar(doubles, 2, '\uff00');
        Array.setShort(ints, 0, (short) (v | 0x8000));
        Array.setChar(ints, 1, '\ufffe');
        sb.append(java.util.Arrays.toString(longs)).append(java.util.Arrays.toString(doubles)).append(java.util.Arrays.toString(ints));
        Narrow n = new Narrow();
        n.b = (byte) (v | 0x80);
        for (String name : new String[] {"b", "s", "c", "i"}) {
            java.lang.reflect.Field f = Narrow.class.getDeclaredField(name);
            sb.append(' ').append(f.getLong(n)).append('/').append(f.getDouble(n));
            if (!name.equals("i")) sb.append('/').append(f.getInt(n));
        }
        Narrow.class.getDeclaredField("l").setByte(n, (byte) -6);
        Narrow.class.getDeclaredField("d").setInt(n, -8 - v);
        Narrow.class.getDeclaredField("i").setChar(n, '\ufff0');
        return sb.append(' ').append(n.l).append(' ').append(n.d).append(' ').append(n.i).toString();
    }

    static class Narrow {
        byte b;
        short s = -301;
        char c = '\ufffd';
        int i = -11;
        long l;
        double d;
    }

    public static String primitives(int i, int which) {
        Object[] arrays = {new int[] {1, -2, 3}, new byte[] {4, -5}, new char[] {'x', 'y'}, new short[] {7, -300}, new long[] {8L, -9L},
            new float[] {1.5f, -0.0f}, new double[] {-2.5, 1e300}, new boolean[] {true, false}, new String[] {"a"}, null, "s"};
        Object a = arrays[Math.floorMod(which, arrays.length)];
        StringBuilder sb = new StringBuilder();
        for (int k = 0; k < 8; k++) {
            try {
                switch (k) {
                    case 0 -> sb.append(Array.getBoolean(a, i));
                    case 1 -> sb.append(Array.getByte(a, i));
                    case 2 -> sb.append((int) Array.getChar(a, i));
                    case 3 -> sb.append(Array.getShort(a, i));
                    case 4 -> sb.append(Array.getInt(a, i));
                    case 5 -> sb.append(Array.getLong(a, i));
                    case 6 -> sb.append(Float.floatToIntBits(Array.getFloat(a, i)));
                    default -> sb.append(Double.doubleToLongBits(Array.getDouble(a, i)));
                }
            } catch (RuntimeException e) {
                sb.append(err(e));
            }
            sb.append(';');
        }
        return sb.toString();
    }

    public static String sets(int i, int which, int what) {
        Object[] arrays = {new int[3], new byte[2], new char[2], new short[2], new long[2], new float[2], new double[2],
            new boolean[2], new String[2], new Object[2], new Number[2], new int[2][], null, "s"};
        Object[] values = {1, (byte) 2, 'c', (short) 4, 5L, 6.5f, 7.5, true, "str", null, new int[] {9}, new Object()};
        Object a = arrays[Math.floorMod(which, arrays.length)];
        Object v = values[Math.floorMod(what, values.length)];
        StringBuilder sb = new StringBuilder();
        try {
            Array.set(a, i, v);
            Object back = Array.get(a, i);
            sb.append(back instanceof int[] x ? Arrays.toString(x) : String.valueOf(back));
        } catch (RuntimeException e) {
            sb.append(err(e));
        }
        return sb.toString();
    }

    public static String setPrimitives(int i, int which, int v) {
        Object[] arrays = {new int[3], new byte[2], new char[2], new short[2], new long[2], new float[2], new double[2],
            new boolean[2], new String[2], null};
        Object a = arrays[Math.floorMod(which, arrays.length)];
        StringBuilder sb = new StringBuilder();
        for (int k = 0; k < 8; k++) {
            try {
                switch (k) {
                    case 0 -> Array.setBoolean(a, i, (v & 1) != 0);
                    case 1 -> Array.setByte(a, i, (byte) v);
                    case 2 -> Array.setChar(a, i, (char) v);
                    case 3 -> Array.setShort(a, i, (short) v);
                    case 4 -> Array.setInt(a, i, v);
                    case 5 -> Array.setLong(a, i, v * 4294967311L);
                    case 6 -> Array.setFloat(a, i, v / 3.0f);
                    default -> Array.setDouble(a, i, v / 7.0);
                }
                sb.append(Array.get(a, i));
            } catch (RuntimeException e) {
                sb.append(err(e));
            }
            sb.append(';');
        }
        return sb.toString();
    }

    public static String newArrays(int a, int b, int which) {
        Class<?>[] types = {int.class, String.class, long[].class, double.class, boolean.class, Object.class, void.class, null, Colour.class};
        Class<?> t = types[Math.floorMod(which, types.length)];
        StringBuilder sb = new StringBuilder();
        try {
            Object x = Array.newInstance(t, a);
            sb.append(x.getClass().getName()).append(Array.getLength(x));
        } catch (RuntimeException e) {
            sb.append(err(e));
        }
        sb.append(' ');
        try {
            Object x = Array.newInstance(t, a, b);
            sb.append(x.getClass().getName()).append(Array.getLength(x));
            if (a > 0) sb.append('/').append(Array.getLength(Array.get(x, 0)));
        } catch (RuntimeException e) {
            sb.append(err(e));
        }
        sb.append(' ');
        try {
            sb.append(Array.newInstance(t, new int[0]).getClass().getName());
        } catch (RuntimeException e) {
            sb.append(err(e));
        }
        sb.append(' ');
        try {
            sb.append(Array.newInstance(t, (int[]) null).getClass().getName());
        } catch (RuntimeException e) {
            sb.append(err(e));
        }
        return sb.toString();
    }

    static String names(Class<?>[] cs) {
        if (cs == null) return "null";
        StringBuilder sb = new StringBuilder("[");
        for (Class<?> c : cs) sb.append(c.getName()).append(',');
        return sb.append(']').toString();
    }

    static final Class<?>[] CLASSES = {Circle.class, Pair.class, Num.class, Expr.class, Shape.class, int[].class, String[][].class,
        int.class, void.class, Object.class, String.class, java.util.ArrayList.class, Colour.class, Inner.class, Inner.Deep.class,
        Reflect2.class, Runnable.class, Integer.class, Record.class, Comparable.class};

    public static String interfaces(int which) {
        Class<?> c = CLASSES[Math.floorMod(which, CLASSES.length)];
        return c.getName() + " " + names(c.getInterfaces()) + " " + c.getInterfaces().length + (c.getInterfaces() == c.getInterfaces());
    }

    public static String records(int which) {
        Class<?> c = CLASSES[Math.floorMod(which, CLASSES.length)];
        StringBuilder sb = new StringBuilder(c.getName()).append(' ').append(c.isRecord());
        RecordComponent[] rcs = c.getRecordComponents();
        if (rcs == null) return sb.append(" null").toString();
        for (RecordComponent rc : rcs) {
            sb.append(' ').append(rc.getName()).append(':').append(rc.getType().getName()).append(':')
                .append(rc.getGenericSignature()).append(':').append(rc.getDeclaringRecord().getSimpleName())
                .append(':').append(rc.getAccessor().getName()).append(':').append(rc);
        }
        return sb.toString();
    }

    public static String accessors(int v) throws ReflectiveOperationException {
        Object[] recs = {new Num(v), new Add(new Num(v), new Neg(new Num(-v))), new Pair<>("k" + v, v)};
        StringBuilder sb = new StringBuilder();
        for (Object r : recs) {
            for (RecordComponent rc : r.getClass().getRecordComponents()) {
                sb.append(rc.getName()).append('=').append(rc.getAccessor().invoke(r)).append(' ');
            }
        }
        return sb.toString();
    }

    public static String sealedClasses(int which) {
        Class<?> c = CLASSES[Math.floorMod(which, CLASSES.length)];
        return c.getName() + " " + c.isSealed() + " " + names(c.getPermittedSubclasses());
    }

    /** Is the class one of the JDK's (whose nest members and member classes are mostly not in a translated program)? */
    static boolean library(Class<?> c) {
        return c.getName().startsWith("java.");
    }

    public static String nests(int which) {
        Class<?> c = CLASSES[Math.floorMod(which, CLASSES.length)];
        String out = c.getName() + " host " + c.getNestHost().getName() + " " + c.isNestmateOf(Reflect2.class);
        if (library(c)) return out;
        Class<?>[] members = c.getNestMembers();
        String[] ns = new String[members.length];
        for (int i = 0; i < ns.length; i++) ns[i] = members[i].getName();
        return out + " " + Arrays.toString(ns);
    }

    public static String memberClasses(int which) {
        Class<?> c = CLASSES[Math.floorMod(which, CLASSES.length)];
        if (library(c)) return c.getName();
        Class<?>[] ds = c.getDeclaredClasses();
        String[] ns = new String[ds.length];
        for (int i = 0; i < ns.length; i++) ns[i] = ds[i].getName();
        Arrays.sort(ns);
        return c.getName() + " " + Arrays.toString(ns);
    }

    public static String generics(int which) {
        Class<?> c = CLASSES[Math.floorMod(which, CLASSES.length)];
        return c.getName() + " " + Arrays.toString(c.getTypeParameters()) + " " + c.getGenericSuperclass() + " "
            + Arrays.toString(c.getGenericInterfaces()) + " " + c.toGenericString();
    }

    public static String flags(int which) {
        Class<?> c = CLASSES[Math.floorMod(which, CLASSES.length)];
        return c.getName() + " " + c.accessFlags() + " " + c.getModifiers();
    }
}
