package feat;

import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.invoke.VarHandle;
import java.lang.reflect.Array;
import java.lang.reflect.Constructor;
import java.lang.reflect.Field;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;

/**
 * What reflection and method handles say when they are used wrongly: the exception and its
 * message, for fields, methods, constructors, arrays and handles.
 */
public class Probe4_ {
    static class Holder {
        private int secret = 7;
        final int fixed = 8;
        static final int CONSTANT = 9;
        static int counter;
        String text = "t";
        long wide = 5;
        private static String hidden(int x) { return "hidden" + x; }
        String plain(String s, int n) { return s + n; }
        static void fails() throws java.io.IOException { throw new java.io.IOException("inside"); }
        Holder() { }
        private Holder(int secret) { this.secret = secret; }
    }

    abstract static class Shape { abstract int sides(); }
    enum Color { RED }
    interface Greeter { String greet(String who); default String twice(String who) { return greet(who) + greet(who); } }

    private static String of(Throwable e) {
        Throwable t = e instanceof InvocationTargetException ? e.getCause() : e;
        return (e instanceof InvocationTargetException ? "ITE>" : "") + t.getClass().getSimpleName() + ":" + t.getMessage();
    }

    /** Fields set and read by reflection: a value of another type, a final field, another
     *  object, no object. */
    public static String fields(int a) {
        StringBuilder sb = new StringBuilder();
        Holder h = new Holder();
        Object[][] tries = {{"secret", "x"}, {"secret", 5L}, {"secret", (short) 3}, {"secret", null}, {"fixed", 1}, {"CONSTANT", 1}, {"text", 1},
                            {"text", null}, {"wide", 1}, {"wide", 1.5f}, {"wide", 'c'}, {"counter", (byte) 4}, {"counter", 1.0}, {"wide", true}};
        Object[] t = tries[Math.floorMod(a, tries.length)];
        try {
            Field f = Holder.class.getDeclaredField((String) t[0]);
            f.set(h, t[1]);
            sb.append("set ").append(f.get(h));
        } catch (Exception e) {
            sb.append(of(e));
        }
        try {
            Field f = Holder.class.getDeclaredField("text");
            sb.append(' ').append(f.get((a & 1) == 0 ? "not a holder" : null));
        } catch (Exception e) {
            sb.append(' ').append(of(e));
        }
        try {
            Field f = Holder.class.getDeclaredField("wide");
            sb.append(' ').append((a & 2) == 0 ? f.getInt(h) : f.getDouble(h)).append(' ').append(f.getBoolean(h));
        } catch (Exception e) {
            sb.append(' ').append(of(e));
        }
        try {
            Field f = String.class.getDeclaredField("hash");
            f.setAccessible(true);
            sb.append(" opened");
        } catch (Exception e) {
            sb.append(' ').append(e.getClass().getSimpleName());
        }
        return sb.toString();
    }

    /** Methods and constructors called by reflection with the wrong arguments, on the wrong
     *  object, where nothing can be made, and where the call itself fails. */
    public static String calls(int a) throws Exception {
        StringBuilder sb = new StringBuilder();
        Method plain = Holder.class.getDeclaredMethod("plain", String.class, int.class);
        Object[][] args = {{"s", 1}, {"s"}, {"s", "t"}, {1, 1}, {"s", null}, {null, 2}, {"s", (short) 3}, {"s", 4L}, null, {"s", 'c'}};
        try {
            sb.append(plain.invoke((a & 16) == 0 ? new Holder() : "other", args[Math.floorMod(a, args.length)]));
        } catch (Exception e) {
            sb.append(of(e));
        }
        try {
            sb.append(' ').append(Holder.class.getDeclaredMethod("hidden", int.class).invoke(null, a & 7));
        } catch (Exception e) {
            sb.append(' ').append(of(e));
        }
        try {
            Holder.class.getDeclaredMethod("fails").invoke(null);
        } catch (Exception e) {
            sb.append(' ').append(of(e));
        }
        for (Class<?> c : new Class<?>[] {Shape.class, Color.class, Greeter.class, int[].class, Probe4_.class}) {
            try {
                Constructor<?> k = c.getDeclaredConstructors().length > 0 ? c.getDeclaredConstructors()[0] : null;
                sb.append(' ').append(k == null ? "none" : k.newInstance(new Object[k.getParameterCount()]).getClass().getSimpleName());
            } catch (Exception e) {
                sb.append(' ').append(of(e));
            }
        }
        try {
            sb.append(' ').append(plain.invoke(null, "s", 1));
        } catch (Exception e) {
            sb.append(' ').append(of(e));
        }
        return sb.toString();
    }

    /** Every way the arguments of a reflective call can be wrong, one after the other. */
    public static String everyCall(int a) throws Exception {
        Method plain = Holder.class.getDeclaredMethod("plain", String.class, int.class);
        Method takesArray = Probe4_.class.getDeclaredMethod("first", int[].class, Object.class, long.class);
        StringBuilder sb = new StringBuilder();
        Object[][] args = {{"s", a & 7}, {"s"}, {"s", "t"}, {1, 1}, {"s", null}, {null, 2}, {"s", (short) 3}, {"s", 4L}, null, {"s", 'c'}, {}, {null, null}};
        for (Object[] given : args) {
            try {
                sb.append(plain.invoke(new Holder(), given)).append(';');
            } catch (Exception e) {
                sb.append(of(e)).append(';');
            }
        }
        Object[][] more = {{new int[] {a & 7}, "o", 1L}, {null, null, 2}, {null, null, null}, {new long[1], null, 1L}, {"x", null, 1L}, {new int[0], 5, (byte) 1},
                           {new int[2], null, 1.5f}, {new int[2], null, true}, {new int[2], null, 'c'}};
        for (Object[] given : more) {
            try {
                sb.append(takesArray.invoke(null, given)).append(';');
            } catch (Exception e) {
                sb.append(of(e)).append(';');
            }
        }
        return sb.toString();
    }

    static String first(int[] xs, Object o, long n) {
        return (xs == null ? "null" : xs.length == 0 ? "empty" : "" + xs[0]) + o + n;
    }

    /** Parts of arrays copied where there is no such part, and arrays made with sizes that are none. */
    public static String corners(int a) {
        int[] src = {1, 2, 3, a & 7}, dst = new int[3];
        int[][] tries = {{-1, 0, 1}, {0, -1, 1}, {0, 0, -1}, {3, 0, 2}, {0, 2, 2}, {4, 3, 0}, {5, 0, 0}, {0, 4, 0}, {1, 1, 2}, {0, 0, 4},
                         {Integer.MAX_VALUE, 0, 1}, {0, Integer.MAX_VALUE, 1}, {1, 0, Integer.MAX_VALUE}, {-1, -1, -1}, {Integer.MIN_VALUE, 0, 0}};
        StringBuilder sb = new StringBuilder();
        for (int[] t : tries) {
            try {
                System.arraycopy(src, t[0], dst, t[1], t[2]);
                sb.append(dst[1]).append(dst[2]).append(';');
            } catch (RuntimeException e) {
                sb.append(e.getMessage()).append(';');
            }
        }
        Object[] others = {new long[2], "text", null, new Object[2], new Integer[2]};
        for (Object o : others) {
            try {
                System.arraycopy(o, 0, new Integer[] {7, 8}, 0, 2);
                sb.append("copied;");
            } catch (RuntimeException e) {
                sb.append(of(e)).append(';');
            }
            try {
                System.arraycopy(new Object[] {1, "s"}, 0, o, 0, 2);
                sb.append("into;");
            } catch (RuntimeException e) {
                sb.append(of(e)).append(';');
            }
        }
        int[][] sizes = {{0, 3}, {2, -1}, {-1, 2}, {0, -1}, {}, {1, 0, 2}, {-2}, {0}, {2, 2, -3}};
        for (int[] dims : sizes) {
            try {
                Object made = Array.newInstance(int.class, dims);
                sb.append(made.getClass().getSimpleName()).append(Array.getLength(made)).append(';');
            } catch (RuntimeException e) {
                sb.append(of(e)).append(';');
            }
        }
        try {
            Array.newInstance(void.class, 1);
        } catch (RuntimeException e) {
            sb.append(of(e)).append(';');
        }
        try {
            Array.newInstance(int.class, new int[256]);
        } catch (RuntimeException e) {
            sb.append(of(e)).append(';');
        }
        try {
            sb.append(Array.newInstance(String[].class, 1, 1).getClass().getSimpleName());
            Array.newInstance(null, 1);
        } catch (RuntimeException e) {
            sb.append(of(e)).append(';');
        }
        return sb.toString();
    }

    /** Arrays by reflection: elements of another type, places that are not there, what is no array. */
    public static String arrays(int a) {
        Object[] targets = {new int[] {1, 2}, new long[] {3}, new String[] {"s"}, new boolean[] {true}, new double[] {1.5}, "no array", new char[] {'c'},
                            new byte[] {7}, new Object[] {1}, new short[] {9}, new float[] {2.5f}, null};
        Object t = targets[Math.floorMod(a, targets.length)];
        StringBuilder sb = new StringBuilder();
        int i = (a >> 4) & 3;
        try { sb.append(Array.getInt(t, i)); } catch (RuntimeException e) { sb.append(of(e)); }
        try { sb.append(' ').append(Array.getLong(t, 0)); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { sb.append(' ').append(Array.getDouble(t, 0)); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { sb.append(' ').append(Array.get(t, 0)); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { Array.setInt(t, 0, 5); sb.append(" set"); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { Array.set(t, 0, "x"); sb.append(" set"); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { Array.set(t, 0, (byte) 1); sb.append(" set"); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { Array.setChar(t, 0, 'z'); sb.append(" set"); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { sb.append(' ').append(Array.getLength(t)); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        try { sb.append(' ').append(Array.getBoolean(t, -1)); } catch (RuntimeException e) { sb.append(' ').append(of(e)); }
        return sb.toString();
    }

    /** Method handles called with the wrong types and looked up where they are not: what the
     *  exception says. */
    public static String handles(int a) throws Throwable {
        MethodHandles.Lookup lookup = MethodHandles.lookup();
        StringBuilder sb = new StringBuilder();
        MethodHandle plain = lookup.findVirtual(Holder.class, "plain", MethodType.methodType(String.class, String.class, int.class));
        try {
            switch (Math.floorMod(a, 8)) {
                case 0 -> sb.append((String) plain.invokeExact(new Holder(), "s", 1));
                case 1 -> sb.append((Object) plain.invokeExact(new Holder(), "s", 1));
                case 2 -> sb.append((String) plain.invokeExact((Object) new Holder(), "s", 1));
                case 3 -> sb.append((String) plain.invoke((Object) new Holder(), (Object) "s", (Object) 1));
                case 4 -> sb.append((String) plain.invoke((Object) "not a holder", (Object) "s", (Object) 1));
                case 5 -> sb.append((String) plain.invoke(new Holder(), "s", (Object) "one"));
                case 6 -> sb.append((String) plain.invoke(new Holder(), "s", (short) 2));
                default -> sb.append((String) plain.invoke(new Holder(), "s", 3L));
            }
        } catch (RuntimeException e) {
            sb.append(of(e));
        }
        String[] names = {"plain", "nothing", "hidden", "fails", "secret"};
        try {
            sb.append(' ').append(lookup.findStatic(Holder.class, names[Math.floorMod(a, 5)], MethodType.methodType(String.class, int.class)).type());
        } catch (ReflectiveOperationException e) {
            sb.append(' ').append(of(e));
        }
        try {
            sb.append(' ').append(MethodHandles.publicLookup().findVirtual(Holder.class, "plain", plain.type().dropParameterTypes(0, 1)).type());
        } catch (ReflectiveOperationException e) {
            sb.append(' ').append(of(e));
        }
        try {
            VarHandle fixed = lookup.findVarHandle(Holder.class, (a & 1) == 0 ? "fixed" : "text", (a & 1) == 0 ? int.class : String.class);
            Holder h = new Holder();
            sb.append(' ').append(fixed.get(h)).append(fixed.isAccessModeSupported(VarHandle.AccessMode.SET));
            fixed.set(h, (a & 1) == 0 ? (Object) 1 : (Object) "u");
            sb.append(fixed.get(h));
            fixed.set(h, (a & 1) == 0 ? (Object) "wrong" : (Object) 1);
        } catch (RuntimeException | ReflectiveOperationException e) {
            sb.append(' ').append(of(e));
        }
        try {
            sb.append(' ').append(plain.asType(MethodType.methodType(Object.class, Object.class, Object.class, Object.class)).invoke("x", "s", 1));
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            sb.append(' ').append(plain.bindTo(new Holder()).asSpreader(Object[].class, 2).invoke(new Object[] {"s", 1, 2}));
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        try {
            sb.append(' ').append(MethodHandles.insertArguments(plain, 3, 1));
        } catch (RuntimeException e) {
            sb.append(' ').append(of(e));
        }
        return sb.toString();
    }
}
