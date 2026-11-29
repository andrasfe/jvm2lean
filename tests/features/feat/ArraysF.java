package feat;

import java.util.Arrays;
import java.util.List;

/** Arrays: multi-dimensional, covariance, clone, java.util.Arrays, varargs. */
public final class ArraysF {
    private ArraysF() {}

    public static int multi(int a, int b) {
        int n = Math.floorMod(a, 5) + 1, m = Math.floorMod(b, 4) + 1;
        int[][] g = new int[n][m];
        for (int i = 0; i < n; i++) for (int j = 0; j < m; j++) g[i][j] = i * j + a;
        int[][][] c = new int[2][n][];
        c[1][0] = g[0];
        long[][] l = {{1, 2}, {3}, {}};
        return g[n - 1][m - 1] + c[1][0].length + l[1].length + c[0].length + (c[0][0] == null ? 7 : 0);
    }
    public static String covariance(int a) {
        Object[] o = new String[2];
        try { o[0] = a % 2 == 0 ? "ok" : (Object) Integer.valueOf(a); return "stored " + o[0]; }
        catch (ArrayStoreException e) { return "ASE " + e.getMessage(); }
    }
    public static int cloneArr(int[] a) { int[] b = a.clone(); if (b.length > 0) b[0]++; return b.length == 0 ? -1 : b[0] - a[0] + (b == a ? 100 : 0); }
    public static String sortInts(int[] a) { int[] b = a.clone(); Arrays.sort(b); return Arrays.toString(b); }
    public static String sortStrings(String s) { String[] p = {s, "b", "a", s + "z", "A"}; Arrays.sort(p); return Arrays.toString(p); }
    public static String sortBoxed(int[] a) { Integer[] b = new Integer[a.length]; for (int i = 0; i < a.length; i++) b[i] = a[i]; Arrays.sort(b, (x, y) -> Integer.compare(y, x)); return Arrays.toString(b); }
    public static String utils(int[] a, int k) {
        int[] c = Arrays.copyOf(a, a.length + 2);
        Arrays.fill(c, a.length, c.length, k);
        int[] r = Arrays.copyOfRange(c, 1, Math.max(1, c.length - 1));
        return Arrays.toString(r) + Arrays.equals(a, c) + Arrays.hashCode(a) + Arrays.equals(a, a.clone());
    }
    public static int binarySearch(int[] a, int k) { int[] b = a.clone(); Arrays.sort(b); return Arrays.binarySearch(b, k); }
    public static String asList(int a) { List<Integer> l = Arrays.asList(a, 2, 3); return l + ":" + l.size() + l.contains(2) + l.indexOf(3); }
    static int sum(int... xs) { int s = 0; for (int x : xs) s += x; return s; }
    public static int varargs(int a, int b) { return sum() + sum(a) + sum(a, b) + sum(new int[] {a, b, 3}); }
    public static String deep(int a) { int[][] g = {{a, 1}, {2}}; Object[] o = {g, "s", null, new long[] {a}}; return Arrays.deepToString(o) + Arrays.deepEquals(o, o.clone()); }
    public static int copyOverlap(int[] a) { int[] b = a.clone(); if (b.length > 2) System.arraycopy(b, 0, b, 1, b.length - 1); return Arrays.hashCode(b); }
    public static String chars2d(int a) { char[][] g = new char[3][3]; for (char[] r : g) Arrays.fill(r, '.'); g[1][Math.floorMod(a, 3)] = 'x'; StringBuilder sb = new StringBuilder(); for (char[] r : g) sb.append(r).append('/'); return sb.toString(); }
    public static String badIndex(int[] a, int i) { try { return "" + a[i]; } catch (ArrayIndexOutOfBoundsException e) { return e.getMessage(); } }
    public static String negSize(int n) { try { return "" + new int[n].length; } catch (NegativeArraySizeException e) { return "NAS " + e.getMessage(); } }
    public static long stream(int[] a) { return Arrays.stream(a).filter(x -> x % 2 == 0).mapToLong(x -> x).sum(); }

    /** An array of arrays by reflection: the dimensions of the component type and the new
     *  ones together are 255 at most. */
    public static String deepDims(int k) throws Exception {
        int own = 200 + Math.floorMod(k, 50);
        int more = 255 - own + (k & 1);
        Class<?> c = Class.forName("[".repeat(own) + "I");
        try {
            Object a = java.lang.reflect.Array.newInstance(c, new int[more]);
            return own + " " + more + " " + a.getClass().getName().length() + " " + java.lang.reflect.Array.getLength(a);
        } catch (IllegalArgumentException e) {
            return own + " " + more + " " + e;
        }
    }
}
