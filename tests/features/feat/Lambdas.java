package feat;

import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
import java.util.function.BiFunction;
import java.util.function.BinaryOperator;
import java.util.function.Function;
import java.util.function.IntBinaryOperator;
import java.util.function.IntFunction;
import java.util.function.IntPredicate;
import java.util.function.IntUnaryOperator;
import java.util.function.Predicate;
import java.util.function.Supplier;
import java.util.function.UnaryOperator;

/** Lambdas and method references. */
public final class Lambdas {
    private Lambdas() {}

    @FunctionalInterface interface Tri { int apply(int a, int b, int c); default Tri twice() { return (a, b, c) -> apply(apply(a, b, c), b, c); } }
    static int twice(IntUnaryOperator f, int x) { return f.applyAsInt(f.applyAsInt(x)); }
    static int helper(int x) { return x * 3 + 1; }
    int base = 10;
    int addBase(int x) { return x + base; }

    public static int basic(int a, int b) { IntBinaryOperator add = (x, y) -> x + y; IntUnaryOperator neg = x -> -x; return add.applyAsInt(a, b) + neg.applyAsInt(a) + twice(x -> x * x, b); }
    public static int capture(int a, int b) { int k = a * 2; IntUnaryOperator f = x -> x + k + b; Supplier<Integer> s = () -> k - b; return f.applyAsInt(1) + s.get(); }
    public static int captureThis(int a) { Lambdas l = new Lambdas(); l.base = a; IntUnaryOperator f = l::addBase; Function<Lambdas, Integer> g = x -> x.base * 2; return f.applyAsInt(5) + g.apply(l) + l.viaThis(3); }
    int viaThis(int x) { IntUnaryOperator f = y -> y + base; IntUnaryOperator g = this::addBase; return f.applyAsInt(x) + g.applyAsInt(x); }
    public static String methodRefs(int a, String s) {
        IntUnaryOperator st = Lambdas::helper;                 // static
        Function<String, Integer> unbound = String::length;    // unbound receiver
        Supplier<Integer> bound = s::length;                   // bound receiver
        Function<String, StringBuilder> ctor = StringBuilder::new;   // constructor
        IntFunction<int[]> arr = int[]::new;                   // array constructor
        BiFunction<String, String, Boolean> eq = String::equals;
        Function<Integer, String> conv = String::valueOf;
        return st.applyAsInt(a) + "|" + unbound.apply(s) + "|" + bound.get() + "|" + ctor.apply(s).reverse() + "|" + arr.apply(Math.floorMod(a, 5)).length + "|" + eq.apply(s, "abc") + conv.apply(a);
    }
    public static int compose(int a) { Function<Integer, Integer> inc = x -> x + 1; Function<Integer, Integer> dbl = x -> x * 2; return inc.andThen(dbl).apply(a) * 1000 + inc.compose(dbl).apply(a) + Function.<Integer>identity().apply(a); }
    public static boolean predicates(int a) { Predicate<Integer> pos = x -> x > 0; Predicate<Integer> even = x -> x % 2 == 0; IntPredicate small = x -> x < 100; return pos.and(even).or(pos.negate()).test(a) ^ small.negate().test(a) ^ Predicate.not(pos).test(a); }
    public static int curry(int a, int b) { Function<Integer, Function<Integer, Function<Integer, Integer>>> f = x -> y -> z -> x * y + z; return f.apply(a).apply(b).apply(7); }
    public static int custom(int a, int b) { Tri t = (x, y, z) -> x * y - z; return t.apply(a, b, 3) + t.twice().apply(a, b, 3); }
    public static String comparators(int a, String s) { List<String> xs = new ArrayList<>(List.of("pear", "fig", s, "apple", "kiwi")); xs.sort(Comparator.comparing(String::length).thenComparing(Comparator.reverseOrder())); String r = xs.toString(); xs.sort(Comparator.<String>naturalOrder().reversed()); return r + xs + xs.stream().max(Comparator.comparingInt(String::length)).get(); }
    public static String comparatorsNoListOf(int a, String s) { List<String> xs = new ArrayList<>(); xs.add("pear"); xs.add("fig"); xs.add(s); xs.add("apple"); xs.sort(Comparator.comparing(String::length).thenComparing(Comparator.reverseOrder())); String r = xs.toString(); xs.sort(Comparator.<String>naturalOrder().reversed()); return r + xs; }
    public static int recursion(int a) { IntUnaryOperator[] fact = new IntUnaryOperator[1]; fact[0] = n -> n <= 1 ? 1 : n * fact[0].applyAsInt(n - 1); return fact[0].applyAsInt(Math.floorMod(a, 10)); }
    public static String runnable(int a) { StringBuilder sb = new StringBuilder(); Runnable r = () -> sb.append("ran").append(a); r.run(); r.run(); return sb.toString(); }
    public static int operators(int a, int b) { BinaryOperator<Integer> max = BinaryOperator.maxBy(Comparator.naturalOrder()); UnaryOperator<Integer> sq = x -> x * x; return max.apply(a, b) + sq.apply(a); }
    public static boolean identity(int a) { Supplier<Runnable> mk = () -> () -> { }; Runnable r = mk.get(); return r == r && mk.get() != null; }
    public static String generic(int a) { Function<Object, String> f = Object::toString; Function<? super Integer, ? extends CharSequence> g = f; return g.apply(a).toString() + ((Function<Integer, Integer> & java.io.Serializable) x -> x + 1).apply(a); }
    public static int nested(int a, int b) { Supplier<Supplier<IntUnaryOperator>> s = () -> () -> x -> x + a * b; return s.get().get().applyAsInt(1); }
    public static String superRef(int a) { return new Child().run(a); }
    static class Parent { String name(int x) { return "parent" + x; } }
    static class Child extends Parent { @Override String name(int x) { return "child" + x; } String run(int a) { Function<Integer, String> f = super::name; Function<Integer, String> g = this::name; return f.apply(a) + g.apply(a); } }
    public static int varargsRef(int a, int b) { BiFunction<Integer, Integer, Integer> f = Lambdas::sum; return f.apply(a, b); }
    static int sum(Integer... xs) { int t = 0; for (int x : xs) t += x; return t; }
}
