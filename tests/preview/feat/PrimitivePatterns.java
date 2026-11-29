package feat;

/** Primitive types in patterns, instanceof and switch (JEP 507, a preview feature of Java 25). */
public class PrimitivePatterns {
    /** A switch on an int with type patterns: the narrowest type the value fits exactly. */
    public static String fits(int x) {
        return switch (x) {
            case byte b -> "byte " + b;
            case short s -> "short " + s;
            case char c -> "char " + (int) c;
            case int i -> "int " + i;
        };
    }

    /** instanceof with primitive types: is the conversion exact? */
    public static String exact(int x, long y) {
        StringBuilder sb = new StringBuilder();
        if (x instanceof byte b) sb.append("b").append(b);
        if (x instanceof float f) sb.append(" f").append(f);
        if (y instanceof int i) sb.append(" i").append(i);
        if (y instanceof double d) sb.append(" d").append(d);
        if (y instanceof float f) sb.append(" lf").append(f);
        return sb.toString().trim();
    }

    /** A switch on a long, with constants and a guard. */
    public static String longs(long v) {
        return switch (v) {
            case 0L -> "zero";
            case 1L -> "one";
            case 10_000_000_000L -> "ten billion";
            case long l when l < 0 -> "negative";
            case int i -> "an int " + i;
            case long l -> "a long " + l;
        };
    }

    /** A switch on a double: the conversions that lose nothing. */
    public static String doubles(double d) {
        return switch (d) {
            case byte b -> "byte";
            case int i -> "int " + i;
            case float f -> "float " + f;
            case double x -> "double " + x;
        };
    }

    /** A switch on a float and on a boolean. */
    public static String floats(float f, boolean flag) {
        String a = switch (f) {
            case 0f -> "zero";
            case int i -> "int " + i;
            case long l -> "long";
            case float x -> "float " + x;
        };
        String b = switch (flag) {
            case true -> "yes";
            case false -> "no";
        };
        return a + " " + b;
    }

    /** Patterns of primitive types for a boxed and for an untyped selector. */
    public static String boxed(int k) {
        Object o = switch (Math.floorMod(k, 5)) {
            case 0 -> (Object) Integer.valueOf(k);
            case 1 -> (Object) Long.valueOf(k * 3_000_000_000L);
            case 2 -> (Object) Character.valueOf((char) ('a' + Math.floorMod(k, 26)));
            case 3 -> (Object) Double.valueOf(k / 2.0);
            default -> (Object) "text";
        };
        String any = switch (o) {
            case char c -> "char " + c;
            case int i -> "int " + i;
            case long l -> "long " + l;
            case double d -> "double " + d;
            default -> "other";
        };
        Integer boxed = k;
        String unboxed = switch (boxed) {
            case int i when i > 100 -> "big";
            case int i -> "int " + i;
        };
        Long wide = (long) k << 20;
        String narrow = wide instanceof double d ? "exact " + d : "inexact";
        return any + " " + unboxed + " " + narrow;
    }

    /** Record patterns with primitive components of another type. */
    record Pair(int a, double b) { }

    public static String records(int a, int b) {
        Object p = new Pair(a, b / 4.0);
        return switch (p) {
            case Pair(byte x, int y) -> "small and whole " + x + " " + y;
            case Pair(int x, int y) -> "whole " + x + " " + y;
            case Pair(int x, double y) -> "any " + x + " " + y;
            default -> "?";
        };
    }
}
