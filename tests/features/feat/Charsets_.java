package feat;

import java.nio.charset.Charset;
import java.util.SortedMap;

/** Every charset of the JDK: Charset.availableCharsets(). */
public class Charsets_ {
    public static String available(int a) {
        SortedMap<String, Charset> all = Charset.availableCharsets();
        String[] names = all.keySet().toArray(new String[0]);
        String name = names[Math.floorMod(a * 37, names.length)];
        Charset cs = all.get(name);
        String text = "aé€中";
        return all.size() + " " + name + " " + cs.aliases().size() + " " + cs.isRegistered() + " " + cs.canEncode() + " "
            + (cs.canEncode() ? java.util.Arrays.toString(text.getBytes(cs)) + " " + new String(text.getBytes(cs), cs) : "-");
    }

    public static String decode(int a, int b) {
        SortedMap<String, Charset> all = Charset.availableCharsets();
        String[] names = all.keySet().toArray(new String[0]);
        Charset cs = all.get(names[Math.floorMod(a, names.length)]);
        byte[] bytes = {(byte) b, (byte) (b >> 8), (byte) 0x41, (byte) (b * 31), (byte) 0xA4, (byte) 0x8E};
        String s = new String(bytes, cs);
        StringBuilder sb = new StringBuilder(cs.name());
        for (int i = 0; i < s.length(); i++) sb.append(' ').append(Integer.toHexString(s.charAt(i)));
        return sb.toString();
    }
}
