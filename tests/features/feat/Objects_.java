package feat;

/** Objects under test: instance methods on receivers the harness makes, objects as arguments. */
public class Objects_ {
    private int count;
    private long total;
    private final String label;
    private int[] history = new int[4];

    public Objects_() {
        this("default");
    }

    public Objects_(String label) {
        this.label = label;
    }

    public Objects_(int start, String label) {
        if (start < 0) throw new IllegalArgumentException("negative start: " + start);
        this.count = start;
        this.label = label;
    }

    public int add(int n) {
        if (count < history.length) history[count & 3] = n;
        count++;
        total += n;
        return count;
    }

    public long total() {
        return total;
    }

    public String describe() {
        return label + ":" + count + ":" + total;
    }

    private int secret(int x) {
        return x * 31 + count;
    }

    public int viaPrivate(int x) {
        return secret(x) + secret(x + 1);
    }

    public Objects_ merge(Objects_ other) {
        if (other == null) return this;
        Objects_ r = new Objects_(count + other.count, label + "+" + other.label);
        r.total = total + other.total;
        return r;
    }

    public boolean sameAs(Objects_ other) {
        return other == this;
    }

    public void reset() {
        count = 0;
        total = 0;
        history = new int[4];
    }

    public void fail(int code) {
        count += 100;
        throw new IllegalStateException("failed " + code);
    }

    // ---- a small linked structure

    public static final class Node {
        final int value;
        Node next;

        public Node(int value) {
            this.value = value;
        }

        public Node(int value, Node next) {
            this.value = value;
            this.next = next;
        }

        public int length() {
            int n = 0;
            for (Node x = this; x != null; x = x.next) n++;
            return n;
        }

        public Node push(int v) {
            return new Node(v, this);
        }

        public Node reversed() {
            Node r = null;
            for (Node x = this; x != null; x = x.next) r = new Node(x.value, r);
            return r;
        }

        public void makeCycle() {
            Node last = this;
            while (last.next != null) last = last.next;
            last.next = this;
        }
    }

    public static int sum(Node n) {
        int s = 0;
        for (Node x = n; x != null; x = x.next) s += x.value;
        return s;
    }

    // ---- an interface with implementations, an enum, a record, an inner class

    public interface Shape {
        double area();

        default String name() {
            return getClass().getSimpleName() + "/" + (int) area();
        }
    }

    public static final class Square implements Shape {
        private final int side;

        public Square(int side) {
            this.side = side;
        }

        @Override
        public double area() {
            return (double) side * side;
        }
    }

    public record Rect(int w, int h) implements Shape {
        public Rect {
            if (w < 0 || h < 0) throw new IllegalArgumentException("negative");
        }

        @Override
        public double area() {
            return (double) w * h;
        }

        public Rect scaled(int by) {
            return new Rect(w * by, h * by);
        }
    }

    public static String describeShape(Shape s) {
        return s == null ? "none" : s.name();
    }

    public enum Level {
        LOW(1), MID(5), HIGH(9);

        private final int weight;

        Level(int weight) {
            this.weight = weight;
        }

        public int weight() {
            return weight;
        }

        public Level next() {
            return values()[(ordinal() + 1) % values().length];
        }
    }

    public static int weigh(Level l, int times) {
        return l == null ? -1 : l.weight() * times;
    }

    public class Counter {
        private int ticks;

        public int tick() {
            ticks++;
            return ticks + count;
        }
    }

    public Counter counter() {
        return new Counter();
    }

    // ---- inheritance: fields of superclasses, overriding

    public static class Base {
        protected int base = 3;
        private final String tag;

        public Base(String tag) {
            this.tag = tag;
        }

        public String who() {
            return "base " + tag + " " + base;
        }

        public int bump(int by) {
            base += by;
            return base;
        }
    }

    public static class Derived extends Base {
        private double extra;

        public Derived(String tag, double extra) {
            super(tag);
            this.extra = extra;
        }

        @Override
        public String who() {
            return "derived " + extra + " / " + super.who();
        }

        public double grow() {
            extra = extra * 2 + base;
            return extra;
        }
    }

    public static String who(Base b) {
        return b == null ? "nobody" : b.who();
    }

    // ---- parameters of general types: Object, boxes, arrays of references, matrices, collections

    @Override
    public boolean equals(Object o) {
        return o instanceof Objects_ x && x.count == count && x.label.equals(label);
    }

    @Override
    public int hashCode() {
        return label.hashCode() * 31 + count;
    }

    public String accept(Object o) {
        return o == null ? "null" : o.getClass().getSimpleName() + ":" + o;
    }

    public static int boxes(Integer a, Long b, Character c, Boolean d, Double e) {
        int s = 0;
        if (a != null) s += a;
        if (b != null) s += (int) (b % 1000);
        if (c != null) s += c;
        if (d != null && d) s += 7;
        if (e != null && !e.isNaN()) s += (int) Math.signum(e);
        return s;
    }

    public static <T extends Comparable<T>> T largest(T[] xs) {
        T best = null;
        for (T x : xs) if (x != null && (best == null || x.compareTo(best) > 0)) best = x;
        return best;
    }

    public static <T extends Comparable<T>> void bubble(T[] xs) {
        for (int i = 0; i < xs.length; i++) {
            for (int j = 0; j + 1 < xs.length - i; j++) {
                if (xs[j].compareTo(xs[j + 1]) > 0) {
                    T t = xs[j];
                    xs[j] = xs[j + 1];
                    xs[j + 1] = t;
                }
            }
        }
    }

    public static String joined(String[] parts, Object[] more) {
        StringBuilder sb = new StringBuilder();
        if (parts != null) for (String p : parts) sb.append(p).append(',');
        if (more != null) for (Object m : more) sb.append(m).append(';');
        return sb.toString();
    }

    public static long trace(int[][] m) {
        long t = 0;
        for (int i = 0; i < m.length; i++) t += m[i][i];
        return t;
    }

    public static double[][] transpose(double[][] m) {
        if (m.length == 0) return m;
        double[][] t = new double[m[0].length][m.length];
        for (int i = 0; i < m.length; i++) for (int j = 0; j < m[i].length; j++) t[j][i] = m[i][j];
        return t;
    }

    public static void zeroDiagonal(long[][] m) {
        for (int i = 0; i < m.length; i++) m[i][i] = 0;
    }

    public static int listSum(java.util.List<Integer> xs) {
        int s = 0;
        for (Object x : xs) s += x instanceof Integer i ? i : x.toString().length();
        xs.add(xs.isEmpty() ? null : xs.get(0));
        return s + xs.size();
    }

    public static String sets(java.util.Set<Object> s, java.util.Deque<Object> d, java.util.Collection<Object> c) {
        StringBuilder sb = new StringBuilder();
        if (s != null) sb.append(s.size()).append(s.contains("a"));
        if (d != null && !d.isEmpty()) sb.append(d.pollLast()).append(d.size());
        if (c != null) sb.append(c);
        return sb.toString();
    }

    public static java.math.BigInteger big(java.math.BigInteger a, java.math.BigDecimal b) {
        if (a == null) return java.math.BigInteger.TEN;
        return b == null ? a.negate() : a.multiply(b.toBigInteger()).add(java.math.BigInteger.ONE);
    }

    public static java.util.List<Node> nodes(Node[] ns) {
        java.util.List<Node> out = new java.util.LinkedList<>();
        for (Node n : ns) if (n != null) out.add(0, n);
        return out;
    }

    public static java.util.Map<String, Integer> histogram(String s) {
        java.util.Map<String, Integer> m = new java.util.TreeMap<>();
        if (s != null) for (char ch : s.toCharArray()) m.merge(String.valueOf(ch), 1, Integer::sum);
        return m;
    }

    public static java.util.Optional<Level> level(int i) {
        return i % 3 == 0 ? java.util.Optional.empty() : java.util.Optional.of(Level.values()[Math.floorMod(i, 3)]);
    }

    public static int fill(java.util.Map<String, Integer> m, java.util.Stack<Object> st, java.util.BitSet bits, int n) {
        int r = 0;
        if (m != null) {
            for (int i = 0; i < (n & 7); i++) m.merge("k" + (i % 3), i, Integer::sum);
            r += m.size();
        }
        if (st != null) {
            st.push(n);
            st.push("x");
            r += st.size() * 10;
        }
        if (bits != null) {
            bits.set(n & 63);
            bits.set(3);
            r += bits.cardinality() * 100;
        }
        return r;
    }

    public static String builder(StringBuilder sb, java.util.Random rnd, java.util.TreeMap<Object, Object> tm) {
        if (sb != null) sb.append('!').reverse();
        int x = rnd == null ? -1 : rnd.nextInt(100);
        if (tm != null) tm.put(x, String.valueOf(sb));
        return sb + "/" + x + "/" + tm;
    }

    // ---- objects holding JDK objects: shown by class only, but their effects are in the results

    public static final class Bag {
        private final java.util.ArrayList<Integer> items = new java.util.ArrayList<>();
        private final StringBuilder log = new StringBuilder();
        private Integer last;

        public Bag() {
        }

        public int put(int x) {
            items.add(x);
            log.append(x).append(';');
            last = x;
            return items.size();
        }

        public String contents() {
            return items + "|" + log + "|" + last;
        }
    }
}
