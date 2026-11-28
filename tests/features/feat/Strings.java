package feat;

import java.util.Locale;

/** String handling: concatenation, text blocks, switch on strings, the common String methods. */
public final class Strings {
    private Strings() {}

    public static String concat(int a, String s) { return "a=" + a + ", s=" + s + ", " + (a * 2L) + ", " + (a > 0) + ", " + 'c' + ", " + null; }
    public static String concatChar(int a) { char c = (char) ('a' + Math.floorMod(a, 26)); return "" + c + c + a; }
    public static String concatDouble(int a) { return "d=" + (a / 4.0) + " f=" + (a / 8.0f); }
    public static String textBlock(int a) {
        String t = """
            Hello,
              "World" \t tab
            line %d\
             joined
            """;
        return t.length() + ":" + t.replace("%d", String.valueOf(a));
    }
    public static int switchOnString(String s) {
        switch (s) {
            case "a": return 1;
            case "abc": return 2;
            case "hello": return 3;
            case "Aa": return 4;
            case "BB": return 5;   // same hashCode as "Aa"
            default: return s.length();
        }
    }
    public static String methods(String s, int a) {
        int i = Math.floorMod(a, s.length() + 1);
        return s.substring(i) + "|" + s.substring(0, i) + "|" + s.indexOf('a') + "|" + s.lastIndexOf("l") + "|" + s.contains("ll")
            + "|" + s.replace('l', 'L') + "|" + s.trim() + "|" + s.isEmpty() + "|" + s.startsWith("he") + "|" + s.endsWith("o")
            + "|" + s.compareTo("hello") + "|" + s.equalsIgnoreCase("HELLO") + "|" + s.hashCode();
    }
    public static String newer(String s, int a) { return s.strip() + "|" + s.isBlank() + "|" + s.repeat(Math.floorMod(a, 4)) + "|" + s.stripLeading() + "|" + s.stripTrailing(); }
    public static String upperRoot(String s) { return s.toUpperCase(Locale.ROOT) + s.toLowerCase(Locale.ROOT); }
    public static String upperDefault(String s) { return s.toUpperCase(); }
    public static int charAt(String s, int i) { return s.charAt(i); }
    public static String split(String s) { String[] p = s.split(","); return p.length + ":" + String.join("/", p); }
    public static String splitRegex(String s) { String[] p = s.split("\\s+"); return p.length + ":" + String.join("/", p); }
    public static int chars(String s) { return s.chars().sum(); }
    public static String valueOf(int a, long b, double d) { return String.valueOf(a) + String.valueOf(b) + String.valueOf((char) ('0' + (a & 7))) + String.valueOf(a > 3) + String.valueOf(d); }
    public static String format(int a, String s) { return String.format("%d-%s-%05d-%x", a, s, a, a); }
    public static String formatted(int a) { return "%d items".formatted(a); }
    public static String toCharArray(String s) { char[] c = s.toCharArray(); java.util.Arrays.sort(c); return new String(c); }
    public static boolean intern(String s) { return (s + "x").intern() == (s + "x").intern() && new String(s) != s; }
    public static String unicode(int a) { String s = "héllo 世界 😀"; return s.length() + ":" + s.codePointCount(0, s.length()) + ":" + s.codePointAt(Math.floorMod(a, s.length())) + s.substring(Math.floorMod(a, 5)); }
    public static String parse(String s) { try { return "" + Integer.parseInt(s) * 2; } catch (NumberFormatException e) { return "NFE:" + e.getMessage(); } }
    public static String numbers(int a, long b) { return Integer.toString(a, 16) + Integer.toBinaryString(a) + Integer.toHexString(a) + Long.toString(b) + Integer.bitCount(a) + Long.numberOfTrailingZeros(b) + Integer.reverse(a) + Integer.MAX_VALUE; }
    public static String doubles(double d) { return Double.toString(d) + "|" + (float) d + "|" + Double.compare(d, 1.5) + "|" + Math.round(d) + "|" + (long) d; }
    public static String parseDouble(String s) { try { return "" + Double.parseDouble(s); } catch (NumberFormatException e) { return "NFE"; } }
    public static String characters(int a) { char c = (char) a; return "" + Character.isDigit(c) + Character.isLetter(c) + Character.isUpperCase(c) + Character.toUpperCase(c) + Character.getNumericValue(c) + Character.isWhitespace(c); }
}
