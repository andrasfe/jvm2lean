package feat;

import java.util.ArrayList;
import java.util.List;
import java.util.function.Function;

/** Generics: generic classes and methods, bounds, wildcards, erasure. */
public final class Generics {
    private Generics() {}

    static final class Pair<A, B> { final A a; final B b; Pair(A a, B b) { this.a = a; this.b = b; } <C> Pair<A, C> withB(C c) { return new Pair<>(a, c); } Pair<B, A> swap() { return new Pair<>(b, a); } @Override public String toString() { return "(" + a + "," + b + ")"; } }
    static <T extends Comparable<T>> T max(T x, T y) { return x.compareTo(y) >= 0 ? x : y; }
    static double total(List<? extends Number> xs) { double t = 0; for (Number n : xs) t += n.doubleValue(); return t; }
    static void fill(List<? super Integer> xs, int n) { for (int i = 0; i < n; i++) xs.add(i); }
    static <T, R> List<R> map(List<T> xs, Function<? super T, ? extends R> f) { List<R> out = new ArrayList<>(); for (T x : xs) out.add(f.apply(x)); return out; }

    public static String pairs(int a, String s) { Pair<Integer, String> p = new Pair<>(a, s); return p + "" + p.swap() + p.withB(2.5) + p.swap().a.length(); }
    public static String maxes(int a, int b, String s) { return max(a, b) + max(s, "m") + max(1.5, (double) a); }
    public static String wildcards(int a) { List<Number> xs = new ArrayList<>(); fill(xs, Math.floorMod(a, 6)); xs.add(2.5); return total(xs) + "" + map(xs, n -> n.intValue() * 2); }
    @SuppressWarnings("unchecked")
    public static String heapPollution(int a) {
        List<String> ss = new ArrayList<>();
        ((List) ss).add(Integer.valueOf(a));
        try { String s = ss.get(0); return s; } catch (ClassCastException e) { return "CCE"; }
    }
    interface Stack<T> { void push(T t); T pop(); boolean isEmpty(); }
    static final class LinkedStack<T> implements Stack<T> {
        private static final class Node<T> { final T v; final Node<T> next; Node(T v, Node<T> next) { this.v = v; this.next = next; } }
        private Node<T> head;
        public void push(T t) { head = new Node<>(t, head); }
        public T pop() { T v = head.v; head = head.next; return v; }
        public boolean isEmpty() { return head == null; }
    }
    public static String stack(int a) { Stack<Integer> s = new LinkedStack<>(); for (int i = 0; i < Math.floorMod(a, 7); i++) s.push(i * a); StringBuilder sb = new StringBuilder(); while (!s.isEmpty()) sb.append(s.pop()).append(' '); return sb.toString(); }
    @SafeVarargs static <T> List<T> listOf(T... xs) { List<T> l = new ArrayList<>(); for (T x : xs) l.add(x); return l; }
    public static String genericVarargs(int a, String s) { return listOf(a, s, 2.0, 'c', null).toString(); }
}
