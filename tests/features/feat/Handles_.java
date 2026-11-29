package feat;

import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;
import java.lang.invoke.WrongMethodTypeException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

/** Method handles (java.lang.invoke): direct handles, their invocation, adaptation, combinators. */
public class Handles_ {
    interface Shape { double area(); default String describe() { return "shape of area " + area(); } }
    static class Square implements Shape {
        final double side;
        int hits;
        static int made;
        Square(double side) { this.side = side; made++; }
        public double area() { return side * side; }
        private String secret(int n) { return "s" + n + side; }
        static String label(String a, int b) { return a + "#" + b; }
        @Override public String toString() { return "Square(" + side + ")"; }
    }
    static class Big extends Square {
        Big(double side) { super(side * 2); }
        @Override public double area() { return -1; }
    }

    static final MethodHandles.Lookup L = MethodHandles.lookup();

    public static String statics(int a, int b) throws Throwable {
        MethodHandle max = L.findStatic(Math.class, "max", MethodType.methodType(int.class, int.class, int.class));
        MethodHandle label = L.findStatic(Square.class, "label", MethodType.methodType(String.class, String.class, int.class));
        MethodHandle abs = MethodHandles.publicLookup().findStatic(Math.class, "abs", MethodType.methodType(long.class, long.class));
        return (int) max.invokeExact(a, b) + " " + (String) label.invokeExact("x", a) + " " + (long) abs.invokeExact((long) a - b)
            + " " + max.type() + " " + max.invoke(a, b);
    }

    public static String virtuals(String s, double side) throws Throwable {
        MethodHandle length = L.findVirtual(String.class, "length", MethodType.methodType(int.class));
        MethodHandle concat = L.findVirtual(String.class, "concat", MethodType.methodType(String.class, String.class));
        MethodHandle area = L.findVirtual(Shape.class, "area", MethodType.methodType(double.class));
        MethodHandle sqArea = L.findVirtual(Square.class, "area", MethodType.methodType(double.class));
        MethodHandle describe = L.findVirtual(Shape.class, "describe", MethodType.methodType(String.class));
        MethodHandle toStr = L.findVirtual(Object.class, "toString", MethodType.methodType(String.class));
        Shape sq = new Square(side), big = new Big(side);
        return (int) length.invokeExact(s) + " " + (String) concat.invokeExact(s, "!") + " " + (double) area.invokeExact(sq) + " "
            + (double) area.invokeExact(big) + " " + (double) sqArea.invokeExact((Square) big) + " " + (String) describe.invokeExact(sq)
            + " " + (String) toStr.invokeExact((Object) sq) + " " + (String) toStr.invokeExact((Object) s);
    }

    public static String specialsAndConstructors(double side, int n) throws Throwable {
        MethodHandle secret = L.findVirtual(Square.class, "secret", MethodType.methodType(String.class, int.class));
        MethodHandle superArea = MethodHandles.privateLookupIn(Big.class, L).findSpecial(Square.class, "area", MethodType.methodType(double.class), Big.class);
        MethodHandle newSquare = L.findConstructor(Square.class, MethodType.methodType(void.class, double.class));
        MethodHandle newList = L.findConstructor(ArrayList.class, MethodType.methodType(void.class));
        Square sq = (Square) newSquare.invokeExact(side);
        ArrayList<?> list = (ArrayList<?>) newList.invokeExact();
        return (String) secret.invokeExact(sq, n) + " " + (double) superArea.invokeExact(new Big(side)) + " " + sq + " " + list.size();
    }

    public static String fields(double side, int n) throws Throwable {
        MethodHandle getSide = L.findGetter(Square.class, "side", double.class);
        MethodHandle getHits = L.findGetter(Square.class, "hits", int.class);
        MethodHandle setHits = L.findSetter(Square.class, "hits", int.class);
        MethodHandle getMade = L.findStaticGetter(Square.class, "made", int.class);
        MethodHandle setMade = L.findStaticSetter(Square.class, "made", int.class);
        Square sq = new Square(side);
        setHits.invokeExact(sq, n);
        setMade.invokeExact(n * 2);
        return (double) getSide.invokeExact(sq) + " " + (int) getHits.invokeExact(sq) + " " + (int) getMade.invokeExact();
    }

    public static String wrongTypes(int which) throws Throwable {
        MethodHandle max = L.findStatic(Math.class, "max", MethodType.methodType(int.class, int.class, int.class));
        try {
            switch (Math.floorMod(which, 5)) {
                case 0: return "" + (long) max.invokeExact(1, 2);
                case 1: return "" + (int) max.invokeExact(1L, 2);
                case 2: return "" + (Object) max.invokeExact(1, 2);
                case 3: return "" + (long) max.invoke((short) 1, (byte) 2);
                default: return "" + max.invoke("a", 2);
            }
        } catch (WrongMethodTypeException | ClassCastException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }

    public static String missing(int which) {
        try {
            switch (Math.floorMod(which, 5)) {
                case 0: return "" + L.findStatic(Math.class, "nope", MethodType.methodType(int.class));
                case 1: return "" + L.findVirtual(String.class, "length", MethodType.methodType(long.class));
                case 2: return "" + L.findStatic(String.class, "length", MethodType.methodType(int.class));
                case 3: return "" + L.findGetter(Square.class, "nothing", int.class);
                default: return "" + MethodHandles.publicLookup().findVirtual(Square.class, "secret", MethodType.methodType(String.class, int.class));
            }
        } catch (ReflectiveOperationException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }

    public static String adapted(int a, String s) throws Throwable {
        MethodHandle label = L.findStatic(Square.class, "label", MethodType.methodType(String.class, String.class, int.class));
        MethodHandle bound = label.bindTo(s);
        MethodHandle inserted = MethodHandles.insertArguments(label, 1, a);
        MethodHandle generic = label.asType(MethodType.methodType(Object.class, Object.class, Integer.class));
        MethodHandle dropped = MethodHandles.dropArguments(label, 1, double.class, long.class);
        MethodHandle swapped = MethodHandles.permuteArguments(label, MethodType.methodType(String.class, int.class, String.class), 1, 0);
        return (String) bound.invokeExact(a) + " " + (String) inserted.invokeExact(s) + " " + (Object) generic.invokeExact((Object) s, (Integer) a)
            + " " + (String) dropped.invokeExact(s, 1.5, 2L, a) + " " + (String) swapped.invokeExact(a, s) + " " + label.invokeWithArguments(s, a)
            + " " + label.invokeWithArguments(Arrays.asList(s, a));
    }

    static String mix(String s, int i, long l, double d) {
        return s + "/" + i + "/" + l + "/" + d;
    }

    static double sum(double x, double y, double z) {
        return x + y + z;
    }

    /** Values bound to a handle are kept, with the handle, in an object of a class for their
     *  kinds.  The JDK has the classes for a few combinations ready; for any other it makes
     *  the class when the handle is bound (here: an int; an int and a long; a long; two
     *  doubles). */
    public static String boundKinds(int a, long b) throws Throwable {
        MethodHandle mix = L.findStatic(Handles_.class, "mix", MethodType.methodType(String.class, String.class, int.class, long.class, double.class));
        MethodHandle i = MethodHandles.insertArguments(mix, 1, a);
        MethodHandle ij = MethodHandles.insertArguments(i, 1, b);
        MethodHandle j = MethodHandles.insertArguments(mix, 2, b);
        MethodHandle sum = L.findStatic(Handles_.class, "sum", MethodType.methodType(double.class, double.class, double.class, double.class));
        MethodHandle dd = MethodHandles.insertArguments(sum, 0, a / 2.0, 0.25);
        return (String) i.invokeExact("s", b, 1.5) + " " + (String) ij.invokeExact("t", 2.5) + " " + (String) j.invokeExact("u", a, 0.5)
            + " " + (double) dd.invokeExact(1.0);
    }

    public static String combined(int a, String s) throws Throwable {
        MethodHandle length = L.findVirtual(String.class, "length", MethodType.methodType(int.class));
        MethodHandle max = L.findStatic(Math.class, "max", MethodType.methodType(int.class, int.class, int.class));
        MethodHandle upper = L.findVirtual(String.class, "toUpperCase", MethodType.methodType(String.class));
        MethodHandle isEmpty = L.findVirtual(String.class, "isEmpty", MethodType.methodType(boolean.class));
        MethodHandle maxOfLength = MethodHandles.filterArguments(max, 0, length);
        MethodHandle lengthOfUpper = MethodHandles.filterReturnValue(upper, length);
        MethodHandle guarded = MethodHandles.guardWithTest(isEmpty, MethodHandles.dropArguments(MethodHandles.constant(String.class, "<empty>"), 0, String.class), upper);
        MethodHandle folded = MethodHandles.foldArguments(max, MethodHandles.dropArguments(MethodHandles.constant(int.class, 7), 0, int.class));
        MethodHandle identity = MethodHandles.identity(String.class);
        return (int) maxOfLength.invokeExact(s, a) + " " + (int) lengthOfUpper.invokeExact(s) + " " + (String) guarded.invokeExact(s) + " "
            + (String) guarded.invokeExact("") + " " + (int) folded.invokeExact(a) + " " + (String) identity.invokeExact(s);
    }

    public static String exceptions(int which) throws Throwable {
        MethodHandle parse = L.findStatic(Integer.class, "parseInt", MethodType.methodType(int.class, String.class));
        MethodHandle handler = MethodHandles.dropArguments(MethodHandles.constant(int.class, -1), 0, NumberFormatException.class, String.class);
        MethodHandle safe = MethodHandles.catchException(parse, NumberFormatException.class, handler);
        MethodHandle thrower = MethodHandles.throwException(int.class, IllegalStateException.class);
        String[] inputs = {"12", "x", "-7", ""};
        String s = inputs[Math.floorMod(which, inputs.length)];
        String r = (int) safe.invokeExact(s) + " ";
        try {
            r += (int) parse.invokeExact(s);
        } catch (NumberFormatException e) {
            r += "NFE";
        }
        try {
            r += (int) thrower.invokeExact(new IllegalStateException("thrown " + which));
        } catch (IllegalStateException e) {
            r += " " + e.getMessage();
        }
        return r;
    }

    public static String arraysAndSpreading(int a, int b) throws Throwable {
        MethodHandle max = L.findStatic(Math.class, "max", MethodType.methodType(int.class, int.class, int.class));
        MethodHandle spread = max.asSpreader(int[].class, 2);
        MethodHandle asList = L.findStatic(Arrays.class, "asList", MethodType.methodType(List.class, Object[].class));
        MethodHandle collect = asList.asCollector(Object[].class, 3);
        MethodHandle get = MethodHandles.arrayElementGetter(int[].class);
        MethodHandle set = MethodHandles.arrayElementSetter(int[].class);
        MethodHandle len = MethodHandles.arrayLength(int[].class);
        int[] arr = {a, b, 0};
        set.invokeExact(arr, 2, a + b);
        return (int) spread.invokeExact(new int[] {a, b}) + " " + (List<?>) collect.invokeExact((Object) "x", (Object) a, (Object) b) + " "
            + (int) get.invokeExact(arr, 2) + " " + (int) len.invokeExact(arr) + " " + asList.isVarargsCollector() + " "
            + asList.invoke("p", "q") + " " + asList.invokeWithArguments(1, 2, 3);
    }

    /** What a handle reveals of the method it was found as: the class the JVM records for it
     *  (the declaring class; for a method of an interface found through a class, that class),
     *  and the kind of call. */
    public static String revealed(int n) throws Throwable {
        Object[][] finds = {
            {java.util.ArrayList.class, "toString", MethodType.methodType(String.class)},
            {java.util.ArrayList.class, "stream", MethodType.methodType(java.util.stream.Stream.class)},
            {java.util.List.class, "stream", MethodType.methodType(java.util.stream.Stream.class)},
            {java.util.List.class, "size", MethodType.methodType(int.class)},
            {java.util.ArrayList.class, "size", MethodType.methodType(int.class)},
            {java.util.AbstractList.class, "size", MethodType.methodType(int.class)},
            {String.class, "getClass", MethodType.methodType(Class.class)},
            {Thread.class, "getName", MethodType.methodType(String.class)},
            {String.class, "length", MethodType.methodType(int.class)},
            {Square.class, "area", MethodType.methodType(double.class)},
            {Comparable.class, "compareTo", MethodType.methodType(int.class, Object.class)},
            {Integer.class, "compareTo", MethodType.methodType(int.class, Object.class)},
            {java.util.LinkedHashMap.class, "getOrDefault", MethodType.methodType(Object.class, Object.class, Object.class)},
            {java.util.TreeMap.class, "getOrDefault", MethodType.methodType(Object.class, Object.class, Object.class)},
        };
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < finds.length; i++) {
            Object[] f = finds[Math.floorMod(n + i, finds.length)];
            MethodHandle h = L.findVirtual((Class<?>) f[0], (String) f[1], (MethodType) f[2]);
            java.lang.invoke.MethodHandleInfo info = L.revealDirect(h);
            sb.append(info.getDeclaringClass().getSimpleName()).append('.').append(info.getName()).append(':').append(info.getReferenceKind())
                .append(java.lang.reflect.Modifier.isFinal(info.getModifiers()) ? "f" : "").append(' ');
        }
        return sb.toString().trim();
    }

    /** A handle of an instance method without an object to call it on: of a final method, a
     *  method of a final class, a method that can be overridden, one of an interface, a
     *  private one, a getter. */
    public static String nullReceiver(int n) throws Throwable {
        MethodHandle[] handles = {
            L.findVirtual(Thread.class, "getName", MethodType.methodType(String.class)),
            L.findVirtual(String.class, "length", MethodType.methodType(int.class)),
            L.findVirtual(Object.class, "toString", MethodType.methodType(String.class)),
            L.findVirtual(List.class, "size", MethodType.methodType(int.class)),
            L.findVirtual(ArrayList.class, "size", MethodType.methodType(int.class)),
            L.findVirtual(Object.class, "getClass", MethodType.methodType(Class.class)),
            L.findVirtual(Square.class, "area", MethodType.methodType(double.class)),
            L.findGetter(Square.class, "side", double.class),
        };
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < handles.length; i++) {
            MethodHandle h = handles[Math.floorMod(n + i, handles.length)];
            try {
                sb.append(h.invoke(null));
            } catch (NullPointerException e) {
                StackTraceElement[] st = e.getStackTrace();
                sb.append("NPE(").append(e.getMessage()).append(")@").append(st.length == 0 ? "?" : st[0].getMethodName());
            }
            try {
                sb.append('/').append(h.invokeWithArguments((Object) null));
            } catch (NullPointerException e) {
                sb.append("/NPE");
            }
            sb.append(' ');
        }
        return sb.toString().trim();
    }

    public static String reflected(int n) throws Throwable {
        MethodHandle viaMethod = L.unreflect(Square.class.getDeclaredMethod("label", String.class, int.class));
        MethodHandle viaCtor = L.unreflectConstructor(Square.class.getDeclaredConstructor(double.class));
        MethodHandle viaField = L.unreflectGetter(Square.class.getDeclaredField("side"));
        MethodHandle virt = L.unreflect(Shape.class.getMethod("area"));
        Square sq = (Square) viaCtor.invokeExact((double) n);
        return (String) viaMethod.invokeExact("r", n) + " " + (double) viaField.invokeExact(sq) + " " + (double) virt.invokeExact((Shape) sq)
            + " " + L.revealDirect(viaMethod).getName() + " " + L.revealDirect(virt).getReferenceKind() + " " + viaMethod.type();
    }

    static int thrower(int n) {
        if (n >= 0) throw new IllegalStateException("from the target " + n);
        return n;
    }

    /** The frames a JVM records between a method handle's caller and its target: none of the JDK's machinery. */
    public static String traces(int n) throws Throwable {
        MethodHandle direct = L.findStatic(Handles_.class, "thrower", MethodType.methodType(int.class, int.class));
        MethodHandle bound = MethodHandles.insertArguments(direct, 0, n);
        MethodHandle viaFilter = MethodHandles.filterReturnValue(direct, MethodHandles.identity(int.class));
        StringBuilder sb = new StringBuilder();
        for (int k = 0; k < 4; k++) {
            try {
                switch (k) {
                    case 0: sb.append((int) direct.invokeExact(n)); break;
                    case 1: sb.append((int) bound.invokeExact()); break;
                    case 2: sb.append((int) viaFilter.invokeExact(n)); break;
                    default: sb.append(direct.invokeWithArguments(n)); break;
                }
            } catch (IllegalStateException e) {
                StackTraceElement[] st = e.getStackTrace();
                for (int i = 0; i < Math.min(4, st.length); i++) {
                    sb.append(st[i].getClassName()).append('.').append(st[i].getMethodName()).append(':').append(st[i].getLineNumber()).append(' ');
                }
            }
            sb.append("| ");
        }
        return sb.toString();
    }

    /** Private members of a class that is in the same package but not in the same nest: no access. */
    public static String privateOfAPeer(int which) {
        try {
            switch (Math.floorMod(which, 4)) {
                case 0: return "" + L.findStatic(HandlesPeer.class, "hidden", MethodType.methodType(int.class, int.class));
                case 1: return "" + L.findGetter(HandlesPeer.class, "secret", int.class);
                case 2: return "" + L.findVirtual(HandlesPeer.class, "quiet", MethodType.methodType(void.class));
                default: return "" + (int) L.findStatic(HandlesPeer.class, "open", MethodType.methodType(int.class, int.class)).invokeExact(which);
            }
        } catch (Throwable e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }
}

class HandlesPeer {
    private int secret = 3;

    private static int hidden(int x) {
        return x + 1;
    }

    private void quiet() { }

    static int open(int x) {
        return hidden(x) * 2;
    }
}
