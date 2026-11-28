package feat;

/** Pattern matching: instanceof patterns, switch patterns, record patterns, sealed hierarchies. */
public final class Patterns {
    private Patterns() {}

    sealed interface Expr permits Num, Add, Mul, Neg { }
    record Num(int v) implements Expr { }
    record Add(Expr l, Expr r) implements Expr { }
    record Mul(Expr l, Expr r) implements Expr { }
    record Neg(Expr e) implements Expr { }

    static Expr build(int a, int b) { return switch (Math.floorMod(a, 4)) { case 0 -> new Num(b); case 1 -> new Add(new Num(a), new Num(b)); case 2 -> new Mul(new Add(new Num(a), new Num(1)), new Neg(new Num(b))); default -> new Neg(new Add(new Num(a), new Mul(new Num(b), new Num(2)))); }; }
    static int eval(Expr e) { return switch (e) { case Num n -> n.v(); case Add a -> eval(a.l()) + eval(a.r()); case Mul m -> eval(m.l()) * eval(m.r()); case Neg n -> -eval(n.e()); }; }
    static String show(Expr e) { return switch (e) { case Num(int v) when v < 0 -> "(" + v + ")"; case Num(int v) -> "" + v; case Add(Expr l, Expr r) -> show(l) + "+" + show(r); case Mul(Add a, Expr r) -> "(" + show(a) + ")*" + show(r); case Mul(Expr l, Expr r) -> show(l) + "*" + show(r); case Neg(Num(var v)) -> "-" + v; case Neg(var inner) -> "-(" + show(inner) + ")"; }; }

    public static int evalExpr(int a, int b) { return eval(build(a, b)); }
    public static String showExpr(int a, int b) { return show(build(a, b)); }
    static Object some(int a, String s) { return switch (Math.floorMod(a, 6)) { case 0 -> a; case 1 -> s; case 2 -> (long) a; case 3 -> new int[] {a}; case 4 -> null; default -> 2.5; }; }
    public static String instanceOf(int a, String s) { Object o = some(a, s); if (o instanceof Integer i && i > 3) return "big int " + i; if (o instanceof String t) return "str " + t.length(); if (!(o instanceof Number n)) return "other"; return "num " + n.intValue(); }
    public static String typeSwitch(int a, String s) { Object o = some(a, s); return switch (o) { case null -> "null!"; case Integer i when i % 2 == 0 -> "even " + i; case Integer i -> "odd " + i; case String t -> "s:" + t; case Long l -> "l:" + l; case int[] arr -> "arr" + arr.length; default -> "?" + o; }; }
    public static String nullSwitch(int a, String s) { Object o = some(a, s); try { return switch (o) { case String t -> t; case Integer i -> "i"; default -> "d"; }; } catch (NullPointerException e) { return "NPE"; } }
    public static int unnamed(int a, int b) { Expr e = build(a, b); return switch (e) { case Add(Num _, Num(var r)) -> r; case Add _ -> 1; case Mul(_, _) -> 2; case Num _, Neg _ -> 3; }; }
    enum Dir { N, E, S, W }
    sealed interface Cmd permits Move, Stop { }
    record Move(Dir d, int n) implements Cmd { }
    record Stop() implements Cmd { }
    public static int enumPattern(int a, int b) { Cmd c = a % 3 == 0 ? new Stop() : new Move(Dir.values()[Math.floorMod(a, 4)], b); return switch (c) { case Move(Dir d, int n) when d == Dir.N -> n; case Move(Dir d, int n) -> -n * d.ordinal(); case Stop s -> 0; }; }
    public static String enumConstSwitch(int a) { Object o = a % 2 == 0 ? Dir.values()[Math.floorMod(a, 4)] : (Object) "x"; return switch (o) { case Dir d when d == Dir.S -> "south"; case Dir d -> d.name(); default -> "none"; }; }
    public static String enumQualified(int a) { Object o = a % 3 == 0 ? (Object) "x" : Dir.values()[Math.floorMod(a, 4)]; return switch (o) { case Dir.N -> "north"; case Dir.S -> "south"; case Dir d -> d.name(); case String s -> s; default -> "?"; }; }
    public static int enumSelector(int a) { Dir d = a % 5 == 0 ? null : Dir.values()[Math.floorMod(a, 4)]; try { return switch (d) { case N -> 1; case E -> 2; case Dir x when x.ordinal() > 2 -> 3; case S -> 4; default -> 5; }; } catch (NullPointerException e) { return -1; } }
    public static int enumGuards(int a, int b) { Dir d = Dir.values()[Math.floorMod(a, 4)]; return switch (d) { case Dir x when x == Dir.N && b > 0 -> 1; case N -> 2; case Dir x when x == Dir.E && b > 5 -> 3; case E, S -> 4; case W -> 5; }; }
    public static String constants(int a, String s) { Object o = some(a, s); return switch (o) { case Integer i when i == 0 -> "zero"; case Integer i when i > 0 -> "pos"; case Integer i -> "neg"; case String t when t.isEmpty() -> "empty"; case String t when t.length() > 3 -> "long"; case String t -> "short"; case null, default -> "other"; }; }
    public static String primitiveNarrow(int a) { Object o = a; return o instanceof Integer i ? (i instanceof Integer ? "yes" + i : "no") : "never"; }
}
