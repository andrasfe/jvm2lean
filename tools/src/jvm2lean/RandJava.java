package jvm2lean;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.SplittableRandom;

/**
 * Conformance tests for the object model: random Java programs, compiled with javac.
 *
 * <p>Each generated package holds a small class hierarchy (interfaces with abstract, default
 * and static methods; an abstract base class; subclasses that override and call {@code super};
 * exception classes; an enum; an inner class) with instance and static fields of every type,
 * static initialisers that read each other's classes, and a class {@code T} of static test
 * methods that create objects, call through every kind of invocation, catch exceptions,
 * use strings, boxes, arrays of objects, lambdas and switches, and fold everything they
 * compute into their result.  The subject harness then runs every static method of the
 * package on the real JVM, and the Lean model must produce the same outcomes.
 *
 * <p>Programs terminate by construction: loops are bounded and methods only call methods
 * generated before them.
 */
public final class RandJava {
    private final SplittableRandom r;
    private StringBuilder sb;
    private int unit;

    public RandJava(long seed) {
        this.r = new SplittableRandom(seed);
    }

    private static final String[] WORDS = {"alpha", "beta", "gamma", "delta", "omega", "sigma", "kappa", "lambda"};
    private static final String[] IOPS = {"+", "-", "*", "&", "|", "^"};
    private static final String[] SHOPS = {"<<", ">>", ">>>"};
    private static final String[] CMP = {"<", "<=", ">", ">=", "==", "!="};

    private int k() {
        return r.nextInt(8) == 0 ? r.nextInt() : r.nextInt(-9, 40);
    }

    private String pick(String... xs) {
        return xs[r.nextInt(xs.length)];
    }

    private String word() {
        return WORDS[r.nextInt(WORDS.length)];
    }

    // ---- expressions ----------------------------------------------------------------

    /** What an expression may refer to. */
    private static final class Env {
        final List<String> ints = new ArrayList<>();       // int-valued terms that can be read
        final List<String> lvals = new ArrayList<>();      // int lvalues
        final List<String> longs = new ArrayList<>();
        final List<String> objs = new ArrayList<>();       // expressions of type A0 (never null unless stated)
        final List<String> strs = new ArrayList<>();       // non-null strings of length >= 4
        final List<String> arrs = new ArrayList<>();       // int[] of length >= 4
        final List<String> calls = new ArrayList<>();      // int-valued call templates with %s for an int argument
        boolean inStatic;
        /** In a static initialiser: no expression that can throw (the JVM would wrap it in an ExceptionInInitializerError). */
        boolean noThrow;
    }

    private String intExpr(Env e, int depth) {
        int c = r.nextInt(depth <= 0 ? 4 : 26);
        switch (c) {
            case 0: return String.valueOf(k());
            case 1: case 2: return e.ints.isEmpty() ? String.valueOf(k()) : e.ints.get(r.nextInt(e.ints.size()));
            case 3: return e.ints.isEmpty() ? "7" : e.ints.get(r.nextInt(e.ints.size()));
            case 4: case 5: case 6:
                return "(" + intExpr(e, depth - 1) + " " + IOPS[r.nextInt(IOPS.length)] + " " + intExpr(e, depth - 1) + ")";
            case 7: return "(" + intExpr(e, depth - 1) + " " + SHOPS[r.nextInt(3)] + " " + intExpr(e, depth - 1) + ")";
            case 8: return "(" + intExpr(e, depth - 1) + " / (" + intExpr(e, depth - 1) + " | 1))";
            case 9: return "(" + intExpr(e, depth - 1) + " % " + (!e.noThrow && r.nextInt(6) == 0 ? intExpr(e, depth - 1) : "(" + intExpr(e, depth - 1) + " | 1)") + ")";
            case 10: return "(" + boolExpr(e, depth - 1) + " ? " + intExpr(e, depth - 1) + " : " + intExpr(e, depth - 1) + ")";
            case 11: return "(int) (" + longExpr(e, depth - 1) + ")";
            case 12: return "(int) (" + doubleExpr(e, depth - 1) + ")";
            case 13: return "(" + pick("(byte)", "(short)", "(char)", "-", "~") + " " + intExpr(e, depth - 1) + ")";
            case 14:
                if (e.arrs.isEmpty()) return intExpr(e, depth - 1);
                return e.arrs.get(r.nextInt(e.arrs.size())) + "[" + (!e.noThrow && r.nextInt(12) == 0 ? intExpr(e, depth - 1) : "(" + intExpr(e, depth - 1) + ") & 3") + "]";
            case 15:
                if (e.strs.isEmpty()) return intExpr(e, depth - 1);
                return r.nextBoolean() ? e.strs.get(r.nextInt(e.strs.size())) + ".length()"
                    : e.strs.get(r.nextInt(e.strs.size())) + ".charAt((" + intExpr(e, depth - 1) + ") & 3)";
            case 16:
                if (e.lvals.isEmpty()) return intExpr(e, depth - 1);
                return "(" + e.lvals.get(r.nextInt(e.lvals.size())) + pick(" += ", " -= ", " ^= ", " *= ", " = ") + intExpr(e, depth - 1) + ")";
            case 17:
                if (e.lvals.isEmpty()) return intExpr(e, depth - 1);
                return r.nextBoolean() ? e.lvals.get(r.nextInt(e.lvals.size())) + pick("++", "--")
                    : pick("++", "--") + e.lvals.get(r.nextInt(e.lvals.size()));
            case 18: case 19: case 20:
                if (e.calls.isEmpty()) return intExpr(e, depth - 1);
                return String.format(e.calls.get(r.nextInt(e.calls.size())), intExpr(e, depth - 1));
            case 21:
                if (e.objs.isEmpty()) return intExpr(e, depth - 1);
                return "(((Object) " + e.objs.get(r.nextInt(e.objs.size())) + ") instanceof " + pick("A1", "A2", "I1", "I0") + " ? " + k() + " : " + k() + ")";
            case 22:
                if (e.strs.isEmpty()) return intExpr(e, depth - 1);
                return pick("(%s + %d).length()", "String.valueOf(%2$d).length() + %1$s.length()", "(%s.equals(\"%3$s\") ? 1 : %d)",
                    "%s.substring(1, 3).hashCode() + %d", "(%s.indexOf('a') + %d)", "%s.compareTo(\"%3$s\") + %d")
                    .formatted(e.strs.get(r.nextInt(e.strs.size())), k(), word());
            case 23:
                return "Integer.valueOf(" + intExpr(e, depth - 1) + ").hashCode()";
            case 24:
                return "((java.util.function.IntUnaryOperator) (q_ -> q_ * " + k() + " + " + (e.ints.isEmpty() ? "1" : "0") + ")).applyAsInt("
                    + intExpr(e, depth - 1) + ")";
            default:
                return "Math." + pick("max", "min", "floorMod") + "(" + intExpr(e, depth - 1) + ", " + intExpr(e, depth - 1) + " | 1)";
        }
    }

    private String longExpr(Env e, int depth) {
        int c = r.nextInt(depth <= 0 ? 3 : 8);
        switch (c) {
            case 0: return r.nextBoolean() ? k() + "L" : r.nextLong() + "L";
            case 1: case 2: return e.longs.isEmpty() ? "(long) " + intExpr(e, 0) : e.longs.get(r.nextInt(e.longs.size()));
            case 3: case 4:
                return "(" + longExpr(e, depth - 1) + " " + IOPS[r.nextInt(IOPS.length)] + " " + longExpr(e, depth - 1) + ")";
            case 5: return "(" + longExpr(e, depth - 1) + " " + SHOPS[r.nextInt(3)] + " " + intExpr(e, depth - 1) + ")";
            case 6: return "(" + longExpr(e, depth - 1) + pick(" / ", " % ") + "(" + longExpr(e, depth - 1) + " | 1L))";
            default: return "(long) " + intExpr(e, depth - 1);
        }
    }

    private String doubleExpr(Env e, int depth) {
        int c = r.nextInt(depth <= 0 ? 2 : 6);
        switch (c) {
            case 0: return pick("0.5", "1.25", "-3.0", "1e10", "0.1", "2.0", "1e-3");
            case 1: return "(double) " + intExpr(e, 0);
            case 2: case 3:
                return "(" + doubleExpr(e, depth - 1) + pick(" + ", " - ", " * ", " / ") + doubleExpr(e, depth - 1) + ")";
            case 4: return "(double) (float) " + doubleExpr(e, depth - 1);
            default: return "Math." + pick("floor", "ceil", "abs", "sqrt", "rint") + "(" + doubleExpr(e, depth - 1) + ")";
        }
    }

    private String boolExpr(Env e, int depth) {
        int c = r.nextInt(depth <= 0 ? 1 : 5);
        switch (c) {
            case 0: return "(" + intExpr(e, depth - 1) + " " + CMP[r.nextInt(CMP.length)] + " " + intExpr(e, depth - 1) + ")";
            case 1: return "(" + boolExpr(e, depth - 1) + pick(" && ", " || ", " ^ ") + boolExpr(e, depth - 1) + ")";
            case 2: return "(!" + boolExpr(e, depth - 1) + ")";
            case 3: return "(" + longExpr(e, depth - 1) + " " + CMP[r.nextInt(CMP.length)] + " " + longExpr(e, depth - 1) + ")";
            default: return "(" + doubleExpr(e, depth - 1) + pick(" < ", " >= ", " == ") + doubleExpr(e, depth - 1) + ")";
        }
    }

    // ---- statements -----------------------------------------------------------------

    private void line(String ind, String s) {
        sb.append(ind).append(s).append('\n');
    }

    /** Statements that update the int variable {@code acc}. */
    private void stmts(Env e, String ind, int n, int nest, String acc) {
        for (int i = 0; i < n; i++) {
            int c = r.nextInt(nest >= 9 ? 3 : nest >= 2 ? 6 : 14);
            switch (c) {
                case 0: case 1: case 2:
                    line(ind, acc + pick(" += ", " ^= ", " = " + acc + " * 31 + ") + intExpr(e, 3) + ";");
                    break;
                case 3:
                    if (!e.lvals.isEmpty()) line(ind, e.lvals.get(r.nextInt(e.lvals.size())) + pick(" = ", " += ", " |= ") + intExpr(e, 2) + ";");
                    break;
                case 4:
                    if (!e.arrs.isEmpty()) {
                        line(ind, e.arrs.get(r.nextInt(e.arrs.size())) + "[(" + intExpr(e, 1) + ") & 3]" + pick(" = ", " += ", " ^= ")
                            + intExpr(e, 2) + ";");
                    }
                    break;
                case 5:
                    line(ind, acc + " += (int) (" + longExpr(e, 2) + ");");
                    break;
                case 6: case 7:
                    line(ind, "if " + boolExpr(e, 2) + " {");
                    stmts(e, ind + "    ", 1 + r.nextInt(2), nest + 1, acc);
                    if (r.nextBoolean()) {
                        line(ind, "} else {");
                        stmts(e, ind + "    ", 1 + r.nextInt(2), nest + 1, acc);
                    }
                    line(ind, "}");
                    break;
                case 8: {
                    String v = "i" + nest + "_" + r.nextInt(1000);
                    line(ind, "for (int " + v + " = 0; " + v + " < " + (1 + r.nextInt(4)) + "; " + v + "++) {");
                    e.ints.add(v);
                    stmts(e, ind + "    ", 1 + r.nextInt(2), nest + 1, acc);
                    if (r.nextInt(3) == 0) line(ind + "    ", "if (" + acc + " % 7 == 3) " + pick("break", "continue") + ";");
                    e.ints.remove(v);
                    line(ind, "}");
                    break;
                }
                case 9: {
                    line(ind, "switch ((" + intExpr(e, 2) + ") & 7) {");
                    int cases = 1 + r.nextInt(4);
                    List<Integer> used = new ArrayList<>();
                    for (int j = 0; j < cases; j++) {
                        int key = r.nextInt(8);
                        if (used.contains(key)) continue;
                        used.add(key);
                        line(ind + "    ", "case " + key + ":");
                        stmts(e, ind + "        ", 1, nest + 1, acc);
                        if (r.nextInt(3) != 0) line(ind + "        ", "break;");
                    }
                    line(ind + "    ", "default:");
                    stmts(e, ind + "        ", 1, nest + 1, acc);
                    line(ind, "}");
                    break;
                }
                case 10: case 11: {
                    line(ind, "try {");
                    stmts(e, ind + "    ", 1 + r.nextInt(2), nest + 1, acc);
                    if (r.nextInt(3) == 0) {
                        line(ind + "    ", "if " + boolExpr(e, 1) + " throw new " + pick("E1(\"" + word() + "\")", "IllegalStateException(\"" + word() + "\")",
                            "ArithmeticException()", "UnsupportedOperationException(\"u\")") + ";");
                    }
                    String ex = pick("ArithmeticException", "RuntimeException", "E1", "ArrayIndexOutOfBoundsException", "IllegalStateException",
                        "NullPointerException | ArithmeticException", "Exception");
                    line(ind, "} catch (" + ex + " ex" + nest + ") {");
                    line(ind + "    ", acc + " = " + acc + " * 17 + " + k() + (ex.contains("|") || r.nextBoolean() ? "" : " + (ex" + nest + ".getMessage() == null ? 3 : ex"
                        + nest + ".getMessage().length())") + ";");
                    if (r.nextInt(3) == 0) {
                        line(ind, "} finally {");
                        line(ind + "    ", acc + " ^= " + k() + ";");
                    }
                    line(ind, "}");
                    break;
                }
                case 12:
                    if (!e.objs.isEmpty()) {
                        line(ind, "synchronized (" + e.objs.get(r.nextInt(e.objs.size())) + ") {");
                        stmts(e, ind + "    ", 1, nest + 1, acc);
                        line(ind, "}");
                    }
                    break;
                default:
                    line(ind, acc + " += (int) (" + doubleExpr(e, 2) + ");");
                    break;
            }
        }
    }

    // ---- one package ----------------------------------------------------------------

    private String source(int n) {
        sb = new StringBuilder();
        unit = n;
        String pkg = "rj" + n;
        line("", "package " + pkg + ";");
        line("", "");
        // interfaces
        line("", "interface I0 {");
        line("    ", "int LIMIT = " + (3 + r.nextInt(5)) + ";");
        line("    ", "int im0(int x);");
        line("    ", "default int id0(int x) { return im0(x + " + k() + ") ^ " + k() + "; }");
        line("    ", "static int is0(int x) { return x * " + k() + " + LIMIT; }");
        line("", "}");
        line("", "interface I1 extends I0 {");
        line("    ", "int im1(int x);");
        if (r.nextBoolean()) line("    ", "default int id0(int x) { return im1(x) + " + k() + "; }");
        line("    ", "default int id1(int x) { return id0(x - 1) * " + k() + " + im1(x); }");
        line("", "}");
        // exceptions
        line("", "class E0 extends Exception {");
        line("    ", "final int code;");
        line("    ", "E0(int code, String m) { super(m); this.code = code; }");
        line("", "}");
        line("", "class E1 extends RuntimeException {");
        line("    ", "E1(String m) { super(m); }");
        line("", "}");
        // an interface method implemented by a method inherited from a class that does not
        // implement the interface; a record; a sealed hierarchy of records
        line("", "interface I2 { int im2(int x); }");
        line("", "class B0 { final int q; B0(int q) { this.q = q; } public " + pick("final ", "") + "int im2(int x) { return x * q + " + k() + "; } }");
        line("", "class B1 extends B0 implements I2 { B1(int q) { super(q + " + k() + "); } }");
        line("", "record R0(int x, String s, long y) { R0 { if (x == " + k() + ") x = 0; } int sum() { return x + s.length() + (int) y; } }");
        line("", "sealed interface Sh permits Ci, Sq { }");
        line("", "record Ci(int r) implements Sh { }");
        line("", "record Sq(int w, int h) implements Sh { }");
        // an enum
        line("", "enum Mode {");
        line("    ", "LOW(" + k() + "), MID(" + k() + "), HIGH(" + k() + ");");
        line("    ", "final int w;");
        line("    ", "Mode(int w) { this.w = w; }");
        line("    ", "int scaled(int x) { return this == MID ? x * w : x + w + ordinal(); }");
        line("", "}");

        // class A0 (abstract base)
        Env st = new Env();              // static context of A0
        st.inStatic = true;
        line("", "abstract class A0 implements I0 {");
        line("    ", "static int sc0 = " + k() + ";");
        line("    ", "static final int K0 = " + k() + ";");
        line("    ", "static long sl0 = " + r.nextLong() + "L;");
        line("    ", "static String sn0 = \"" + word() + word() + "\";");
        line("    ", "static int[] st0 = {" + k() + ", " + k() + ", " + k() + ", " + k() + ", " + k() + "};");
        line("    ", "static final String NAME = \"" + word() + "\";");
        line("    ", "int f0; long g0; byte b0; char c0; short h0; boolean z0; double d0; float e0;");
        line("    ", "String s0 = \"" + word() + "\"; int[] a0 = new int[4 + " + r.nextInt(3) + "]; A0 link; Object any;");
        st.ints.add("sc0"); st.ints.add("K0"); st.ints.add("st0.length");
        st.lvals.add("sc0");
        st.longs.add("sl0");
        st.strs.add("sn0"); st.strs.add("NAME");
        st.arrs.add("st0");
        st.calls.add("I0.is0(%s)");
        line("    ", "static {");
        // reads the static state of a subclass while A0 is being initialised
        line("        ", "sc0 += " + pick("A1.sc1", "A2.sc2 * 2", "st0[1]", "7") + ";");
        st.noThrow = true;
        stmts(st, "        ", 1 + r.nextInt(2), 9, "sc0");
        st.noThrow = false;
        line("    ", "}");
        line("    ", "A0(int x) {");
        line("        ", "f0 = x; g0 = x * " + r.nextLong() + "L; b0 = (byte) (x * " + k() + "); c0 = (char) (x + " + k() + ");");
        line("        ", "h0 = (short) (x ^ " + k() + "); z0 = (x & 1) == 0; d0 = x * 0.5; e0 = x / 3.0f; sc0++;");
        line("        ", "for (int i = 0; i < a0.length; i++) a0[i] = x + i * " + k() + ";");
        line("    ", "}");
        Env in = instanceEnv(st);
        line("    ", "static int s0(int x, int y) {");
        Env s0 = copy(st);
        s0.ints.add("x"); s0.ints.add("y");
        line("        ", "int acc = x;");
        stmts(s0, "        ", 2 + r.nextInt(2), 0, "acc");
        line("        ", "return acc;");
        line("    ", "}");
        st.calls.add("A0.s0(%s, " + k() + ")");
        in.calls.add("A0.s0(%s, f0)");
        line("    ", "private int p0(int x) {");
        Env p0 = copy(in);
        p0.ints.add("x");
        line("        ", "int acc = " + k() + ";");
        stmts(p0, "        ", 1 + r.nextInt(2), 1, "acc");
        line("        ", "return acc;");
        line("    ", "}");
        in.calls.add("p0(%s)");
        line("    ", "int v0(int x) {");
        Env v0 = copy(in);
        v0.ints.add("x");
        line("        ", "int acc = f0;");
        stmts(v0, "        ", 2 + r.nextInt(2), 0, "acc");
        line("        ", "return acc;");
        line("    ", "}");
        line("    ", "abstract int v1(int x);");
        line("    ", "int v2(int x) throws E0 {");
        line("        ", "if ((x & 3) == " + r.nextInt(4) + ") throw new E0(x, \"" + word() + "\");");
        line("        ", "return v1(x) + " + k() + ";");
        line("    ", "}");
        line("    ", "long w0(long y) { g0 += y; return g0 ^ (long) f0; }");
        line("    ", "public String toString() { return NAME + \":\" + f0; }");
        line("    ", "public boolean equals(Object o) { return o instanceof A0 && ((A0) o).f0 == f0; }");
        line("    ", "public int hashCode() { return f0 * 31 + b0; }");
        line("", "}");

        // class A1
        line("", "class A1 extends A0 implements I1 {");
        line("    ", "static int sc1 = " + k() + ";");
        line("    ", "static { sc1 = sc1 * 3 + " + pick("A0.K0", "A0.sc0", "5") + "; }");
        line("    ", "int f1; Mode mode;");
        line("    ", "A1(int x, int y) { super(x + " + k() + "); f1 = y; mode = Mode.values()[(y & 0x7fffffff) % 3]; sc1 += y & 3; }");
        Env in1 = instanceEnv(st);
        in1.ints.add("f1"); in1.lvals.add("f1");
        in1.calls.add("A0.s0(%s, f1)");
        in1.calls.add("mode.scaled(%s)");
        line("    ", "@Override int v0(int x) {");
        Env v01 = copy(in1);
        v01.ints.add("x");
        line("        ", "int acc = " + (r.nextBoolean() ? "super.v0(x + 1)" : "f1") + ";");
        stmts(v01, "        ", 2, 0, "acc");
        line("        ", "return acc;");
        line("    ", "}");
        line("    ", "@Override int v1(int x) { return (x ^ f1) + " + k() + " * f0 + mode.w; }");
        line("    ", "public int im0(int x) { return x * " + k() + " + f1 + mode.ordinal(); }");
        line("    ", "public int im1(int x) { return (x - f0) ^ " + k() + "; }");
        line("", "}");

        // class A2 with an inner class and a static nested class
        line("", "class A2 extends " + pick("A1", "A1", "A0") + " {");
        boolean fromA1 = sb.indexOf("class A2 extends A1") >= 0;
        line("    ", "static int sc2 = " + pick("A1.sc1 + 1", "3", "A0.K0") + ";");
        line("    ", "long g2 = " + r.nextLong() + "L;");
        line("    ", "A2(int x) { " + (fromA1 ? "super(x, x * " + k() + ");" : "super(x - 2);") + " sc2 ^= x; }");
        line("    ", "class Inner { int q; Inner(int q) { this.q = q; } int sum() { return q + f0 + (int) g2; } }");
        line("    ", "static class Box<X> { X v; Box(X v) { this.v = v; } X get() { return v; } }");
        line("    ", "@Override int v0(int x) { return new Inner(x).sum() ^ " + (fromA1 ? "super.v0(x)" : "f0 * 3") + "; }");
        line("    ", "@Override int v1(int x) { return x + (int) (g2 >>> 7) + sc2; }");
        if (!fromA1) line("    ", "public int im0(int x) { return x - " + k() + "; }");
        line("    ", "@Override long w0(long y) { return super.w0(y * 2) + g2; }");
        line("", "}");

        // the tests
        line("", "final class T {");
        line("    ", "static int calls;");
        line("    ", "static A0 make(int a, int b) {");
        line("        ", "switch ((a & 0x7fffffff) % 3) {");
        line("            ", "case 0: return new A1(a, b);");
        line("            ", "case 1: return new A2(b);");
        line("            ", "default: return new A1(b, a ^ " + k() + ");");
        line("        ", "}");
        line("    ", "}");
        int tests = 5 + r.nextInt(3);
        for (int t = 0; t < tests; t++) {
            Env te = new Env();
            te.inStatic = true;
            te.ints.add("a"); te.ints.add("b"); te.ints.add("A0.sc0"); te.ints.add("A1.sc1"); te.ints.add("A2.sc2"); te.ints.add("A0.K0");
            te.ints.add("o.f0"); te.ints.add("o.b0"); te.ints.add("o.c0"); te.ints.add("o.h0"); te.ints.add("(o.z0 ? 1 : 0)");
            te.ints.add("o.a0.length"); te.ints.add("p.f0"); te.ints.add("calls");
            te.lvals.add("o.f0"); te.lvals.add("A0.sc0"); te.lvals.add("p.f0"); te.lvals.add("calls");
            te.longs.add("o.g0"); te.longs.add("A0.sl0"); te.longs.add("(long) b");
            te.objs.add("o"); te.objs.add("p");
            te.strs.add("o.s0"); te.strs.add("A0.sn0"); te.strs.add("A0.NAME");
            te.arrs.add("o.a0"); te.arrs.add("A0.st0"); te.arrs.add("p.a0");
            te.calls.add("o.v0(%s)"); te.calls.add("o.v1(%s)"); te.calls.add("p.v0(%s)"); te.calls.add("o.im0(%s)");
            te.calls.add("o.id0(%s)"); te.calls.add("((I0) p).id0(%s)"); te.calls.add("A0.s0(%s, b)"); te.calls.add("I0.is0(%s)");
            te.calls.add("(int) o.w0(%s)"); te.calls.add("Mode.values()[(%s) & 1].scaled(a)");
            te.calls.add("(o instanceof I1 ? ((I1) o).id1(%s) : -1)"); te.calls.add("(o.equals(p) ? %s : o.hashCode())");
            String ret = t % 4 == 3 ? "long" : t % 5 == 4 ? "String" : "int";
            line("    ", "static " + ret + " t" + t + "(int a, int b) {");
            line("        ", "calls++;");
            line("        ", "A0 o = make(a, b);");
            line("        ", "A0 p = make(b, a + " + k() + ");");
            line("        ", "int acc = " + k() + ";");
            if (r.nextBoolean()) line("        ", "o.link = p; p.any = o.s0;");
            stmts(te, "        ", 3 + r.nextInt(3), 0, "acc");
            // feature snippets
            int snippets = 2 + r.nextInt(3);
            List<Integer> chosen = new ArrayList<>();
            while (chosen.size() < snippets) {
                int w = r.nextInt(18);
                if (!chosen.contains(w)) chosen.add(w);
            }
            for (int w : chosen) {
                line("        ", "{");
                snippet(te, w);
                line("        ", "}");
            }
            if (ret.equals("long")) line("        ", "return acc * " + r.nextLong() + "L + o.g0;");
            else if (ret.equals("String")) line("        ", "return o + \"/\" + acc + \"/\" + p.s0 + (a < b) + 'c' + (long) acc;");
            else line("        ", "return acc;");
            line("    ", "}");
        }
        line("", "}");
        return sb.toString();
    }

    /** A fragment of a test method that exercises one particular feature; updates {@code acc}. */
    private void snippet(Env te, int which) {
        String ind = "        ";
        switch (which) {
            case 0:           // checked exception through a virtual call
                line(ind, "try { acc += o.v2(a + " + k() + "); } catch (E0 ex) { acc = acc * 5 + ex.code + ex.getMessage().length(); }");
                break;
            case 1:           // arrays of objects, array store check, casts
                line(ind, "Object[] objs = new " + pick("Object", "A0", "I0") + "[3];");
                line(ind, "objs[0] = o; objs[1] = p;");
                line(ind, "try { objs[2] = " + pick("\"str\"", "p", "Integer.valueOf(a)", "null") + "; acc += 1; } catch (ArrayStoreException ex) { acc += 100; }");
                line(ind, "try { acc += ((A1) objs[a & 1]).f1; } catch (ClassCastException ex) { acc -= 7; }");
                line(ind, "for (Object q : objs) acc += q == null ? 2 : q instanceof A2 ? 3 : q instanceof String ? 5 : 11;");
                break;
            case 2:           // strings
                line(ind, "String s = o.s0 + a + '-' + (b & 15) + A0.NAME;");
                line(ind, "acc += s.length() + s.charAt(1) + s.indexOf('-') + (s.equals(\"" + word() + "\") ? 1 : 0) + s.hashCode();");
                line(ind, "acc += (\"" + word() + "\" == A0.NAME ? 1 : 0) + (s.substring(0, 2) == s.substring(0, 2) ? 4 : 8) + s.replace('a', 'b').charAt(0);");
                line(ind, "StringBuilder sbd = new StringBuilder(); for (int i = 0; i < 3; i++) sbd.append(i).append(s.charAt(i)); acc += sbd.toString().hashCode() + sbd.length();");
                break;
            case 3:           // boxing and generics
                line(ind, "A2.Box<Integer> bx = new A2.Box<>(a * " + k() + "); Integer boxed = bx.get(); Long lb = (long) b;");
                line(ind, "acc += boxed + (boxed.equals(a * 2) ? 1 : 0) + lb.intValue() + Integer.compare(a, b) + Character.getNumericValue((char) ('0' + (a & 7)));");
                line(ind, "Object ob = (a & 1) == 0 ? (Object) boxed : (Object) lb; acc += ob instanceof Integer ? 21 : 34;");
                break;
            case 4:           // lambdas capturing locals and this-less method references
                line(ind, "final int cap = acc;");
                line(ind, "java.util.function.IntBinaryOperator f2 = (x, y) -> x * cap + y - b;");
                line(ind, "java.util.function.IntUnaryOperator f1 = o::v0; java.util.function.Function<Integer, Integer> f3 = Math::abs;");
                line(ind, "java.util.function.Supplier<A0> f4 = () -> p; java.util.function.IntFunction<int[]> f5 = int[]::new;");
                line(ind, "acc = f2.applyAsInt(a, 3) + f1.applyAsInt(b & 7) + f3.apply(a) + f4.get().f0 + f5.apply(3).length;");
                break;
            case 5:           // multi-dimensional arrays and negative sizes
                line(ind, "try { long[][] grid = new long[(a & 3) + 1][b & 3]; grid[0][0] = acc; acc += (int) grid[0][0] + grid.length; }");
                line(ind, "catch (ArrayIndexOutOfBoundsException ex) { acc += 13; }");
                line(ind, "try { int[] neg = new int[a % 5]; acc += neg.length; } catch (NegativeArraySizeException ex) { acc += 17; }");
                break;
            case 6:           // null and division by zero, with finally
                line(ind, "try { A0 z = (a & 1) == 0 ? null : o; acc += z.f0 / (b & 3); } catch (NullPointerException ex) { acc += 19; }");
                line(ind, "catch (ArithmeticException ex) { acc += ex.getMessage().length(); } finally { acc ^= 0x55; }");
                break;
            case 7:           // enum switch and values
                line(ind, "Mode md = Mode.values()[(a & 0x7fffffff) % 3];");
                line(ind, "switch (md) { case LOW: acc += 1; break; case MID: acc += md.scaled(b); break; default: acc -= md.w; }");
                line(ind, "acc += md.name().length() + Mode.MID.w + (md.compareTo(Mode.MID));");
                break;
            case 8:           // inner class, interface default methods, statics through instances
                line(ind, "if (o instanceof A2) { A2 a2 = (A2) o; A2.Inner inn = a2.new Inner(b); acc += inn.sum() + (int) a2.w0(3); }");
                line(ind, "I0 io = o; acc += io.id0(a) + I0.is0(b) + I0.LIMIT;");
                break;
            case 9:           // collections from the JDK
                line(ind, "java.util.ArrayList<Integer> list = new java.util.ArrayList<>();");
                line(ind, "for (int i = 0; i < 5; i++) list.add(a * i + b);");
                line(ind, "java.util.Collections.sort(list); acc += list.get(0) + list.get(4) + list.size() + (list.contains(b) ? 1 : 0);");
                line(ind, "java.util.HashMap<String, Integer> map = new java.util.HashMap<>(); map.put(o.s0, a); map.put(A0.NAME, b); map.merge(o.s0, 5, Integer::sum);");
                line(ind, "acc += map.get(o.s0) + map.size() + map.getOrDefault(\"none\", 9);");
                break;
            case 10:          // exception rethrown and caught by a superclass handler, custom runtime exception
                line(ind, "try { try { if ((a & 1) == 1) throw new E1(\"" + word() + "\"); acc += st(a); } finally { acc += 2; } }");
                line(ind, "catch (RuntimeException ex) { acc += ex instanceof E1 ? ex.getMessage().length() : 40; }");
                break;
            case 12:          // an interface method implemented by an inherited method
                line(ind, "I2 i2 = new B1(a & 15); acc += i2.im2(b & 255) + new B0(3).im2(a & 7);");
                break;
            case 13:          // records: generated equals, hashCode, toString
                line(ind, "R0 r0 = new R0(a, o.s0, b); R0 r1 = new R0(a, o.s0, b);");
                line(ind, "acc += r0.hashCode() + r0.toString().length() + (r0.equals(r1) ? 1 : 0) + (r0.equals(new R0(a, null, b)) ? 2 : 0) + r0.sum() + r0.x();");
                break;
            case 14:          // pattern switch over a sealed hierarchy, record patterns, guards
                line(ind, "Sh sh = (a & 1) == 0 ? new Ci(b & 7) : new Sq(a & 3, b & 3);");
                line(ind, "acc += switch (sh) { case Ci c when c.r() > 3 -> c.r(); case Ci c -> -1; case Sq(int w, int hh) -> w * hh + 2; };");
                line(ind, "Object any = (a & 2) == 0 ? (Object) sh : (Object) o.s0; if (any instanceof Sq(int w, var hh) && w > hh) acc += 9; else if (any instanceof String str) acc += str.length();");
                break;
            case 15:          // reflection: fields, methods, invocation, Class.forName
                line(ind, "try {");
                line(ind, "    java.lang.reflect.Method rm = I0.class.getDeclaredMethod(\"is0\", int.class);");
                line(ind, "    acc += (Integer) rm.invoke(null, a & 255) + Mode.class.getDeclaredFields().length + rm.getParameterCount();");
                line(ind, "    Class<?> k = Class.forName(\"" + "rj" + unit + ".Mode\"); acc += k == Mode.class ? 3 : 5;");
                line(ind, "    Object made = Ci.class.getDeclaredConstructor(int.class).newInstance(b & 7); acc += ((Ci) made).r();");
                line(ind, "} catch (ReflectiveOperationException ex) { acc += 1000; }");
                break;
            case 16:          // standard output
                line(ind, "System.out.println(\"v\" + (acc & 1023) + o.s0); System.out.print((char) ('a' + (a & 15))); System.out.print(b & 7); System.out.println();");
                break;
            case 17:          // switch on strings and on enums as expressions
                line(ind, "acc += switch (o.s0.length() % 3 == 0 ? \"abc\" : o.s0) { case \"abc\" -> 1; case \"" + word() + "\" -> 2; default -> o.s0.length(); };");
                line(ind, "acc += switch (Mode.values()[(b & 0x7fffffff) % 3]) { case LOW -> a; case MID -> { int tmp = a * 2; yield tmp + 1; } case HIGH -> -a; };");
                break;
            default:          // identity, equality, hashing of objects with their own equals/hashCode
                line(ind, "java.util.HashSet<A0> set = new java.util.HashSet<>(); set.add(o); set.add(p); set.add(o);");
                line(ind, "acc += set.size() + (o == p ? 1 : 0) + (o.equals(p) ? 2 : 0) + o.toString().length() + String.valueOf((Object) null).length();");
                line(ind, "acc += o.getClass() == p.getClass() ? 6 : 9;");
                break;
        }
    }

    private static Env copy(Env e) {
        Env c = new Env();
        c.ints.addAll(e.ints);
        c.lvals.addAll(e.lvals);
        c.longs.addAll(e.longs);
        c.objs.addAll(e.objs);
        c.strs.addAll(e.strs);
        c.arrs.addAll(e.arrs);
        c.calls.addAll(e.calls);
        c.inStatic = e.inStatic;
        c.noThrow = e.noThrow;
        return c;
    }

    private static Env instanceEnv(Env st) {
        Env in = copy(st);
        in.inStatic = false;
        in.ints.add("f0"); in.ints.add("b0"); in.ints.add("c0"); in.ints.add("h0"); in.ints.add("a0.length");
        in.lvals.add("f0");
        in.longs.add("g0");
        in.strs.add("s0");
        in.arrs.add("a0");
        in.objs.add("this");
        return in;
    }

    /** Write {@code units} packages of Java source under {@code srcDir} and compile them into {@code classesDir}. */
    public void run(Path srcDir, Path classesDir, int units) throws IOException {
        List<Path> files = new ArrayList<>();
        for (int n = 0; n < units; n++) {
            String text = source(n).replace("acc += st(a);", "acc += A0.s0(a, 1);");
            Path dir = srcDir.resolve("rj" + n);
            Files.createDirectories(dir);
            // all classes of the package in one file named after its public-less main class
            Path f = dir.resolve("T.java");
            Files.writeString(f, text, StandardCharsets.UTF_8);
            files.add(f);
        }
        Files.createDirectories(classesDir);
        javax.tools.JavaCompiler jc = javax.tools.ToolProvider.getSystemJavaCompiler();
        List<String> args = new ArrayList<>(List.of("--release", "21", "-g", "-nowarn", "-proc:none", "-d", classesDir.toString()));
        for (Path f : files) args.add(f.toString());
        java.io.ByteArrayOutputStream err = new java.io.ByteArrayOutputStream();
        int rc = jc.run(null, null, err, args.toArray(new String[0]));
        if (rc != 0) {
            String msg = err.toString(StandardCharsets.UTF_8);
            throw new IllegalStateException("generated Java does not compile:\n" + msg.substring(0, Math.min(4000, msg.length())));
        }
        System.out.println("randjava: " + units + " packages compiled into " + classesDir);
    }
}
