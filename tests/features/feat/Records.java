package feat;

import java.util.List;

/** Records: accessors, generated toString/equals/hashCode, compact constructors, nesting. */
public final class Records {
    private Records() {}

    record Point(int x, int y) { Point { if (x < -1000) throw new IllegalArgumentException("x too small: " + x); } int dist() { return Math.abs(x) + Math.abs(y); } static Point origin() { return new Point(0, 0); } Point withX(int nx) { return new Point(nx, y); } }
    record Line(Point from, Point to) { }
    record Named<T>(String name, T value) implements Comparable<Named<T>> { public int compareTo(Named<T> o) { return name.compareTo(o.name); } }
    record Mixed(int i, long l, double d, float f, boolean b, char c, byte y, short s, String str, int[] arr, Object o) { }
    record Empty() { }

    public static int accessors(int a, int b) { Point p = new Point(a, b); return p.x() * 3 + p.y() + p.dist() + Point.origin().x() + p.withX(5).x(); }
    public static String toStr(int a, int b) { return new Point(a, b).toString() + new Line(new Point(a, b), Point.origin()) + new Named<>("n", a) + new Empty(); }
    public static boolean eq(int a, int b) { return new Point(a, b).equals(new Point(a, b)) && !new Point(a, b).equals(new Point(b, a + 1)) && !new Point(a, b).equals(null) && new Line(new Point(a, b), new Point(1, 2)).equals(new Line(new Point(a, b), new Point(1, 2))) && new Empty().equals(new Empty()); }
    public static int hash(int a, int b) { return new Point(a, b).hashCode() == new Point(a, b).hashCode() ? 1 : 0; }
    public static int hashValue(int a, int b) { return new Point(a, b).hashCode(); }
    public static String compact(int a) { try { return new Point(a, 0).toString(); } catch (IllegalArgumentException e) { return e.getMessage(); } }
    public static String mixed(int a, double d) { Mixed m = new Mixed(a, a * 3L, d, (float) d, a > 0, 'q', (byte) a, (short) a, "s" + a, null, List.class); Mixed n = new Mixed(a, a * 3L, d, (float) d, a > 0, 'q', (byte) a, (short) a, "s" + a, null, List.class); return m.equals(n) + "|" + (m.hashCode() == n.hashCode()) + "|" + m.str() + m.c(); }
    public static String mixedToString(int a) { return new Mixed(a, a * 3L, 1.5, 2.5f, a > 0, 'q', (byte) a, (short) a, "s" + a, null, "o").toString(); }
    public static int generic(int a, String s) { return new Named<>(s, a).compareTo(new Named<>("m", 0)) + new Named<>(s, a).value(); }
    public static String local(int a) { record Tmp(int v, String s) { } Tmp t = new Tmp(a, "x"); return t.v() + t.s() + t; }
}
