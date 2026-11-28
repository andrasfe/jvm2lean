package feat;

/** Classes: inheritance, abstract classes, interfaces, nested/inner/local/anonymous classes, initialisation order. */
public final class Classes {
    private Classes() {}

    interface Shape { int area(); default String describe() { return name() + ":" + area(); } String name(); static Shape unit() { return new Sq(1); } private int helper() { return 1; } default int twice() { return 2 * area() + helper(); } }
    abstract static class Base implements Shape {
        static int created;
        final int id;
        Base() { id = ++created; init(); }
        void init() { }
        @Override public String toString() { return "Base#" + name(); }
    }
    static class Sq extends Base { final int s; int inited = 5; Sq(int s) { super(); this.s = s; } public int area() { return s * s; } public String name() { return "sq"; } @Override void init() { inited += 10; } }
    interface Tagged { default String tag() { return "tagged"; } }
    static class Rect extends Sq implements Tagged { final int w; Rect(int s, int w) { super(s); this.w = w; } @Override public int area() { return s * w; } @Override public String name() { return "rect/" + super.name(); } @Override public String describe() { return "R(" + super.describe() + Tagged.super.tag() + ")"; } @Override public String tag() { return "own"; } }

    public static String dispatch(int a, int b) { Shape[] ss = {new Sq(a), new Rect(a, b), Shape.unit()}; StringBuilder sb = new StringBuilder(); for (Shape s : ss) sb.append(s.describe()).append(s.twice()).append(s).append(';'); return sb.toString(); }
    public static int initOrder(int a) { Sq s = new Sq(a); return s.inited * 1000 + (s.id > 0 ? 1 : 0); }

    static class Order {
        static StringBuilder log = new StringBuilder();
        static int x = log("static x");
        int y = log("field y");
        static { log("static block"); }
        { log("instance block"); }
        Order() { log("ctor"); }
        static int log(String s) { log.append(s).append(','); return log.length(); }
    }
    public static String order(int a) { Order.log.setLength(0); new Order(); return Order.log.toString() + Order.x; }

    class Inner { int v; Inner(int v) { this.v = v + outerField; } }
    int outerField = 7;
    public static int inner(int a) { Classes c = new Classes(); c.outerField = a; Classes.Inner i = c.new Inner(3); return i.v; }
    public static int local(int a, int b) {
        class Acc { int t; void add(int x) { t += x * a; } }
        Acc acc = new Acc(); acc.add(b); acc.add(2);
        return acc.t;
    }
    public static int anonymous(int a, int b) {
        Shape s = new Shape() { public int area() { return a * b; } public String name() { return "anon"; } };
        return s.area() + s.describe().length() + s.twice();
    }
    static int over(int x) { return 1; } static int over(long x) { return 2; } static int over(Object x) { return 3; } static int over(Integer x) { return 4; } static int over(int... x) { return 5; }
    public static int overloads(int a) { short s = (short) a; return over(a) * 10000 + over((long) a) * 1000 + over("s") * 100 + over(Integer.valueOf(a)) * 10 + over(s) + over() * 100000; }

    static class Animal implements Comparable<Animal> { final int w; Animal(int w) { this.w = w; } Animal self() { return this; } public int compareTo(Animal o) { return Integer.compare(w, o.w); }
        @Override public boolean equals(Object o) { return o instanceof Animal x && x.w == w; } @Override public int hashCode() { return w * 31; } }
    static class Dog extends Animal { Dog(int w) { super(w); } @Override Dog self() { return this; } }
    public static int bridge(int a, int b) { Animal x = new Dog(a); Comparable<Animal> c = x; return c.compareTo(new Animal(b)) + (x.self() instanceof Dog ? 10 : 0) + (x.equals(new Animal(a)) ? 100 : 0) + x.hashCode(); }

    static class Counter { private static int next; private final int id = next++; static int count() { return next; } }
    public static int statics(int a) { int before = Counter.count(); for (int i = 0; i < Math.floorMod(a, 5); i++) new Counter(); return Counter.count() - before; }
    public static String objectMethods(int a) { Object o = new Sq(a); return o.getClass().getName() + "|" + o.getClass().getSimpleName() + "|" + (o.equals(o)) + "|" + o.toString() + "|" + (o.getClass() == Sq.class) + "|" + Shape.class.isInstance(o); }
    public static String defaultToString(int a) { Object o = new Object(); return o.toString().startsWith("java.lang.Object@") ? "ok" : "bad"; }
    public static int identityHash(int a) { Object o = new Object(); return o.hashCode() == o.hashCode() ? 1 : 0; }
    static final class Holder { static final Holder INSTANCE = new Holder(); final int v = 42; }
    public static int lazyHolder(int a) { return Holder.INSTANCE.v + a; }
}
