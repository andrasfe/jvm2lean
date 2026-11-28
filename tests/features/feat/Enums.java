package feat;

import java.util.EnumMap;
import java.util.EnumSet;

/** Enums: values, ordinal, switch, valueOf, constant bodies, EnumMap, EnumSet. */
public final class Enums {
    private Enums() {}

    enum Color { RED, GREEN, BLUE }
    enum Op {
        ADD("+") { int apply(int a, int b) { return a + b; } },
        SUB("-") { int apply(int a, int b) { return a - b; } },
        MUL("*") { int apply(int a, int b) { return a * b; } };
        final String sym;
        Op(String sym) { this.sym = sym; }
        abstract int apply(int a, int b);
    }
    enum Planet { MERCURY(3, 2), EARTH(5, 6); final int mass; final int radius; Planet(int m, int r) { mass = m; radius = r; } int g() { return mass * 100 / (radius * radius); } }

    static Color pick(int a) { return Color.values()[Math.floorMod(a, 3)]; }
    public static String basics(int a) { Color c = pick(a); return c + "|" + c.name() + "|" + c.ordinal() + "|" + c.compareTo(Color.GREEN) + "|" + (c == Color.RED) + "|" + Color.values().length + "|" + c.getDeclaringClass().getSimpleName(); }
    public static int oldSwitch(int a) { switch (pick(a)) { case RED: return 1; case GREEN: return 2; default: return 3; } }
    public static int newSwitch(int a) { return switch (pick(a)) { case RED -> 10; case GREEN -> 20; case BLUE -> 30; }; }
    public static String valueOf(String s) { try { return "" + Color.valueOf(s).ordinal(); } catch (IllegalArgumentException e) { return "IAE:" + e.getMessage(); } }
    public static String valueOfOk(int a) { return Color.valueOf(pick(a).name()) + "" + Enum.valueOf(Op.class, "MUL").sym; }
    public static String bodies(int a, int b) { StringBuilder sb = new StringBuilder(); for (Op o : Op.values()) sb.append(o.sym).append(o.apply(a, b)).append(o.getClass() == Op.class).append(o.getDeclaringClass() == Op.class); return sb.toString(); }
    public static int fields(int a) { return Planet.values()[Math.floorMod(a, 2)].g(); }
    public static String enumMap(int a) { EnumMap<Color, Integer> m = new EnumMap<>(Color.class); m.put(pick(a), a); m.put(Color.BLUE, 1); m.merge(Color.BLUE, 5, Integer::sum); return m.toString() + m.containsKey(Color.RED) + m.size(); }
    public static String enumSet(int a) { EnumSet<Color> s = EnumSet.noneOf(Color.class); s.add(pick(a)); s.add(pick(a + 1)); EnumSet<Color> c = EnumSet.complementOf(s); return s + "" + c + EnumSet.allOf(Color.class).size() + EnumSet.of(Color.RED, Color.BLUE).contains(pick(a)); }
    public static String toStringOverride(int a) { return pick(a).toString().toLowerCase(java.util.Locale.ROOT) + Op.ADD; }
}
