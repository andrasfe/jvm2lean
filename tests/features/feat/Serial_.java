package feat;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.Externalizable;
import java.io.IOException;
import java.io.NotSerializableException;
import java.io.ObjectInput;
import java.io.ObjectInputStream;
import java.io.ObjectOutput;
import java.io.ObjectOutputStream;
import java.io.ObjectStreamClass;
import java.io.Serializable;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.HexFormat;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;

/** Object serialization (java.io.ObjectOutputStream / ObjectInputStream). */
public class Serial_ {
    static class Point implements Serializable {
        private static final long serialVersionUID = 7L;
        int x;
        final int y;
        transient int cache = 99;
        String label;
        double[] weights;
        Point next;
        Point(int x, int y, String label) { this.x = x; this.y = y; this.label = label; }
        @Override public String toString() { return "P(" + x + "," + y + "," + label + "," + cache + "," + Arrays.toString(weights) + "," + (next == this ? "self" : String.valueOf(next)) + ")"; }
    }

    static class Base {
        int inherited = 5;
        Base() { inherited = 11; }
    }

    static class Derived extends Base implements Serializable {
        private static final long serialVersionUID = 1L;
        long value;
        char c = 'q';
        byte b = 3;
        short s = -2;
        boolean flag = true;
        float f = 1.5f;
        Derived(long v) { value = v; inherited = 77; }
    }

    static class Custom implements Serializable {
        private static final long serialVersionUID = 2L;
        transient List<String> log = new ArrayList<>();
        int n;
        Custom(int n) { this.n = n; }
        private void writeObject(ObjectOutputStream out) throws IOException {
            out.defaultWriteObject();
            out.writeInt(n * 2);
            out.writeUTF("extra" + n);
        }
        private void readObject(ObjectInputStream in) throws IOException, ClassNotFoundException {
            in.defaultReadObject();
            log = new ArrayList<>();
            log.add("read " + in.readInt() + " " + in.readUTF());
        }
        private Object readResolve() { log.add("resolved"); return this; }
    }

    static class Ext implements Externalizable {
        String s;
        int k;
        public Ext() { }
        Ext(String s, int k) { this.s = s; this.k = k; }
        public void writeExternal(ObjectOutput out) throws IOException { out.writeObject(s); out.writeInt(k); }
        public void readExternal(ObjectInput in) throws IOException, ClassNotFoundException { s = (String) in.readObject(); k = in.readInt(); }
    }

    static class NoUid implements Serializable {
        int a;
        String b;
        private void helper() { }
        public int get() { return a; }
    }

    enum Suit { HEARTS, SPADES }

    record Pair(int left, String right) implements Serializable { }

    static class NotSer { int z; }

    static class Holder implements Serializable {
        private static final long serialVersionUID = 3L;
        Object held;
        Holder(Object o) { held = o; }
    }

    static byte[] write(Object o) throws IOException {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (ObjectOutputStream out = new ObjectOutputStream(bytes)) {
            out.writeObject(o);
        }
        return bytes.toByteArray();
    }

    static Object read(byte[] b) throws IOException, ClassNotFoundException {
        try (ObjectInputStream in = new ObjectInputStream(new ByteArrayInputStream(b))) {
            return in.readObject();
        }
    }

    public static String point(int x, int y, String label) throws Exception {
        Point p = new Point(x, y, label);
        p.weights = new double[] {x / 2.0, y};
        p.next = (x & 1) == 0 ? p : new Point(y, x, null);
        byte[] b = write(p);
        Point q = (Point) read(b);
        return HexFormat.of().formatHex(b) + " " + q + " " + (q != p);
    }

    public static String inheritance(long v) throws Exception {
        byte[] b = write(new Derived(v));
        Derived d = (Derived) read(b);
        return b.length + " " + d.value + " " + d.inherited + " " + d.c + d.b + d.s + d.flag + d.f;
    }

    public static String custom(int n) throws Exception {
        byte[] b = write(new Custom(n));
        Custom c = (Custom) read(b);
        return HexFormat.of().formatHex(b) + " " + c.n + " " + c.log;
    }

    public static String externalizable(String s, int k) throws Exception {
        byte[] b = write(new Ext(s, k));
        Ext e = (Ext) read(b);
        return HexFormat.of().formatHex(b) + " " + e.s + " " + e.k;
    }

    public static String computedUid(int a) throws Exception {
        NoUid n = new NoUid();
        n.a = a;
        n.b = "b" + a;
        NoUid m = (NoUid) read(write(n));
        return ObjectStreamClass.lookup(NoUid.class).getSerialVersionUID() + " " + m.a + m.b + " "
            + ObjectStreamClass.lookup(Point.class).getSerialVersionUID() + " " + ObjectStreamClass.lookup(String.class).getSerialVersionUID()
            + " " + ObjectStreamClass.lookup(Point.class).getFields().length + " " + (ObjectStreamClass.lookup(NotSer.class) == null);
    }

    public static String values(int which, int n) throws Exception {
        Object[] vs = {"text" + n, n, (long) n << 40, n / 3.0, (char) ('a' + (n & 15)), new int[] {n, -n}, new String[] {"a", null, "c" + n},
            new long[0], Suit.SPADES, new Object[] {1, "two", 3.0}, Boolean.TRUE, new byte[] {1, 2, (byte) n}, null, Integer.class, int.class};
        Object v = vs[Math.floorMod(which, vs.length)];
        byte[] b = write(v);
        Object back = read(b);
        String shown = back instanceof int[] x ? Arrays.toString(x) : back instanceof Object[] x ? Arrays.deepToString(x)
            : back instanceof long[] x ? Arrays.toString(x) : back instanceof byte[] x ? Arrays.toString(x) : String.valueOf(back);
        return HexFormat.of().formatHex(b) + " " + shown + " " + (back == v);
    }

    public static String collections(int n) throws Exception {
        List<Object> list = new ArrayList<>(List.of("a", n, 2.5));
        Map<String, Integer> map = new HashMap<>();
        map.put("k" + n, n);
        TreeMap<Integer, String> tree = new TreeMap<>(Map.of(3, "c", 1, "a", n, "n"));
        LinkedList<Integer> linked = new LinkedList<>(List.of(n, n + 1));
        Object[] all = {list, map, tree, linked, List.of(1, 2), new java.util.HashSet<>(List.of("x")), java.util.Optional.empty().isPresent()};
        Object[] back = (Object[]) read(write(all));
        return Arrays.toString(back) + " " + back[0].getClass().getSimpleName() + back[2].getClass().getSimpleName();
    }

    public static String sharing(int n) throws Exception {
        String s = "shared" + n;
        Point p = new Point(n, n, s);
        Object[] back = (Object[]) read(write(new Object[] {p, p, s, s, new Holder(p)}));
        return (back[0] == back[1]) + " " + (back[2] == back[3]) + " " + (((Holder) back[4]).held == back[0]) + " " + (((Point) back[0]).label == back[2]);
    }

    public static String notSerializable(int which) {
        Object[] vs = {new NotSer(), new Holder(new NotSer()), new Object[] {new Object()}, new Holder(new Thread())};
        try {
            return "wrote " + write(vs[Math.floorMod(which, vs.length)]).length;
        } catch (NotSerializableException e) {
            return "not serializable: " + e.getMessage();
        } catch (IOException e) {
            return e.toString();
        }
    }

    public static String badStream(int cut) {
        try {
            byte[] b = write(new Point(1, 2, "three"));
            Object o = read(Arrays.copyOf(b, Math.floorMod(cut, b.length)));
            return "read " + o;
        } catch (Exception e) {
            return e.getClass().getName();
        }
    }

    public static String records(int l, String r) throws Exception {
        byte[] b = write(new Pair(l, r));
        Pair p = (Pair) read(b);
        return HexFormat.of().formatHex(b) + " " + p;
    }

    public static String primitives(int n) throws Exception {
        ByteArrayOutputStream bytes = new ByteArrayOutputStream();
        try (ObjectOutputStream out = new ObjectOutputStream(bytes)) {
            out.writeInt(n);
            out.writeLong((long) n * n * n);
            out.writeDouble(n / 7.0);
            out.writeFloat(n / 3f);
            out.writeUTF("u" + n + "é中");
            out.writeBoolean((n & 1) == 0);
            out.writeChar(n);
            out.writeShort(n);
            out.writeByte(n);
            out.writeObject("end");
        }
        try (ObjectInputStream in = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
            return HexFormat.of().formatHex(bytes.toByteArray()) + " " + in.readInt() + " " + in.readLong() + " " + in.readDouble() + " "
                + in.readFloat() + " " + in.readUTF() + " " + in.readBoolean() + " " + (int) in.readChar() + " " + in.readShort() + " "
                + in.readByte() + " " + in.readObject() + " " + in.available();
        }
    }
}
