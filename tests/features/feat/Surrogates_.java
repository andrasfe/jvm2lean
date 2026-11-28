package feat;

/** String constants that are not well-formed UTF-16 (unpaired surrogates). */
public class Surrogates_ {
    static final String HIGH = "a\uD83Db";
    static final String LOW = "\uDE00";
    static String both = HIGH + LOW;

    public static String constants(int a) {
        String[] ss = {"\uD800", "x\uDFFFy", "😀", "\uDE00\uD83D", HIGH, LOW, both, "plain"};
        String s = ss[Math.floorMod(a, ss.length)];
        StringBuilder sb = new StringBuilder();
        for (int i = 0; i < s.length(); i++) sb.append(Integer.toHexString(s.charAt(i))).append(' ');
        return sb.append(s.codePointCount(0, s.length())).append(' ').append(s.length()).append(' ').append(s == s.intern())
            .append(' ').append(s.getBytes(java.nio.charset.StandardCharsets.UTF_8).length).append(' ').append(s.hashCode()).toString();
    }

    public static boolean identity(int a) {
        String x = "\uD800" + a;
        return "\uD800" == "\uD800" && ("\uD800" + a).equals(x) && HIGH == "a\uD83Db" && Character.isHighSurrogate("\uD800".charAt(0));
    }

    public static String reflective(int a) throws ReflectiveOperationException {
        Object v = Surrogates_.class.getDeclaredField(a % 2 == 0 ? "HIGH" : "LOW").get(null);
        return Integer.toHexString(((String) v).charAt(a % 2 == 0 ? 1 : 0)) + " " + (v == (a % 2 == 0 ? HIGH : LOW));
    }
}
