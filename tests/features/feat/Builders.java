package feat;

/** StringBuilder / StringBuffer. */
public final class Builders {
    private Builders() {}

    public static String build(int a, String s) {
        StringBuilder sb = new StringBuilder();
        sb.append(a).append(s).append('c').append(1.5).append(2L).append(true).append((Object) null).append(new char[] {'x', 'y'}).append(3.25f);
        sb.insert(0, "<").insert(sb.length(), '>');
        return sb.toString() + sb.length();
    }
    public static String reverse(String s) { return new StringBuilder(s).reverse().toString(); }
    public static String edit(String s, int a) {
        StringBuilder sb = new StringBuilder(s);
        if (sb.length() > 0) { sb.setCharAt(Math.floorMod(a, sb.length()), '#'); sb.deleteCharAt(0); }
        sb.setLength(Math.min(sb.length(), 3));
        sb.replace(0, 1, "__");
        return sb + "|" + sb.indexOf("_") + "|" + sb.charAt(0);
    }
    public static String grow(int a) {
        StringBuilder sb = new StringBuilder(1);
        for (int i = 0; i < Math.floorMod(a, 50); i++) sb.append(i % 10);
        return sb.toString();
    }
    public static String buffer(int a) { StringBuffer sb = new StringBuffer("x"); sb.append(a).append("y"); return sb.reverse().toString(); }
    public static String bounds(String s, int i) { try { return "" + new StringBuilder(s).charAt(i); } catch (IndexOutOfBoundsException e) { return e.getClass().getName() + ":" + e.getMessage(); } }
}
