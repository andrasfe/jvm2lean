package feat;

/** Switch statements and expressions, loops, labels, operators. */
public final class Switches {
    private Switches() {}

    public static int fallthrough(int a) { int r = 0; switch (Math.floorMod(a, 5)) { case 0: r += 1; case 1: r += 10; break; case 2: r += 100; default: r += 1000; case 4: r += 10000; } return r; }
    public static int arrows(int a) { return switch (a % 7) { case 0, 1 -> a; case 2 -> { int t = a * a; yield t + 1; } case -1, -2, -3 -> -a; default -> { if (a > 100) yield 100; yield 0; } }; }
    public static String yieldOld(int a) { return switch (a & 3) { case 0: yield "zero"; case 1: yield "one"; default: yield "many"; }; }
    public static int sparse(int a) { switch (a) { case -1000000: return 1; case 0: return 2; case 77: return 3; case 1000000: return 4; case Integer.MAX_VALUE: return 5; default: return 0; } }
    public static int chars(String s) { int n = 0; for (char c : s.toCharArray()) { switch (c) { case 'a', 'e', 'i', 'o', 'u' -> n++; case ' ' -> n += 100; default -> { } } } return n; }
    public static int labels(int a, int b) { int n = 0; outer: for (int i = 0; i < 10; i++) { for (int j = 0; j < 10; j++) { if (j == Math.floorMod(b, 10)) continue outer; if (i * j > Math.floorMod(a, 50)) break outer; n += i + j; } } return n; }
    public static long loops(int a) { long t = 0; int i = 0; do { t += i; i++; } while (i < Math.floorMod(a, 20)); while (true) { if (t % 7 == 0) break; t++; } for (int k = 0, m = 10; k < m; k++, m--) t += k * m; return t; }
    public static int ternary(int a, int b) { return a > b ? a > 0 ? 1 : 2 : b > 0 ? 3 : 4; }
    public static long operators(int a, long b) { int x = a; x += 3; x <<= 2; x >>>= 1; x ^= a; x %= 7; long y = b; y *= a; y >>= 3; y |= 0xFFL; byte z = (byte) a; z += 200; char c = (char) a; c++; short s = (short) (a * 3); s >>= 1; return x + y + z + c + s + (a++ + ++a) + (~a) + (-a) + (a & b) + (a | b); }
    public static String compound(int a) { int[] arr = {a, a}; int i = 0; arr[i++] += 5; arr[i] = arr[i--] * 2 + i; String s = "s"; s += a; s += 'c'; s += 1.5; return arr[0] + "," + arr[1] + s; }
    public static int intDiv(int a, int b) { try { return a / b + a % b; } catch (ArithmeticException e) { return e.getMessage().length(); } }
    public static String casts(double d, long l, int a) { return (int) d + "|" + (long) d + "|" + (float) d + "|" + (byte) a + "|" + (char) a + "|" + (short) l + "|" + (int) l + "|" + (double) l + "|" + (float) l + "|" + (int) (float) a + "|" + (a + 0.5f); }
    public static boolean shortCircuit(int a, int b) { int[] c = {0}; boolean r = (a > 0 && inc(c) > 0) || (b > 0 & inc(c) > 0) ^ (a == b | inc(c) > 5); return r == (c[0] > 1); }
    static int inc(int[] c) { return ++c[0]; }
    public static long mathExact(int a, int b) { try { return Math.addExact(a, b) + Math.multiplyExact(a, b) + Math.floorDiv(a, b == 0 ? 1 : b) + Math.floorMod(a, b == 0 ? 1 : b) + Math.abs(a) + Math.max(a, b) + Math.negateExact(a); } catch (ArithmeticException e) { return -1; } }
    public static String var(int a) { var list = new java.util.ArrayList<String>(); var n = a * 2L; for (var i = 0; i < 3; i++) list.add("v" + (n + i)); return list.toString(); }
}
