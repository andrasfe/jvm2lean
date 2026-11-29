package feat;

import java.lang.reflect.Field;
import sun.misc.Unsafe;

/**
 * sun.misc.Unsafe on the fields of objects.  (The reference JVM is started with
 * --sun-misc-unsafe-memory-access=allow: no warning on the first use.)
 */
@SuppressWarnings("removal")
public class Unsafe_ {
    static class Cell {
        int a = 1, b = 2, c = 3, d = 4;
        long wide = 5;
        short s = 6;
        byte y = 7;
        boolean flag = true;
        Object ref = "r";
    }

    static Unsafe unsafe() throws ReflectiveOperationException {
        Field f = Unsafe.class.getDeclaredField("theUnsafe");
        f.setAccessible(true);
        return (Unsafe) f.get(null);
    }

    static long offset(Unsafe u, String name) throws ReflectiveOperationException {
        return u.objectFieldOffset(Cell.class.getDeclaredField(name));
    }

    public static String sameKind(int v) throws ReflectiveOperationException {
        Unsafe u = unsafe();
        Cell x = new Cell();
        u.putInt(x, offset(u, "a"), v);
        u.putLong(x, offset(u, "wide"), (long) v << 33);
        u.putShort(x, offset(u, "s"), (short) v);
        u.putByte(x, offset(u, "y"), (byte) v);
        u.putBoolean(x, offset(u, "flag"), (v & 1) == 0);
        u.putObject(x, offset(u, "ref"), "v" + v);
        return x.a + " " + x.b + " " + x.wide + " " + x.s + " " + x.y + " " + x.flag + " " + x.ref + " " + u.getInt(x, offset(u, "c"))
            + " " + u.compareAndSwapInt(x, offset(u, "d"), 4, v) + " " + x.d + " " + u.getAndAddInt(x, offset(u, "b"), v);
    }

    /** A value narrower than the field it is written to: the rest of the field stays. */
    public static String narrower(int v) throws ReflectiveOperationException {
        Unsafe u = unsafe();
        Cell x = new Cell();
        x.a = 0x11223344;
        x.wide = 0x1122334455667788L;
        u.putByte(x, offset(u, "a"), (byte) v);
        u.putInt(x, offset(u, "wide"), v);
        return Integer.toHexString(x.a) + " " + Long.toHexString(x.wide) + " " + u.getByte(x, offset(u, "wide")) + " " + u.getShort(x, offset(u, "a"));
    }

    /**
     * A value wider than the field it is written to: it also overwrites what the JVM has put
     * next to the field, which is not specified (the model does not answer).  Of four int
     * fields, the one the JVM has put first has another one right behind it.
     */
    public static String wider(int v) throws ReflectiveOperationException {
        Unsafe u = unsafe();
        Cell x = new Cell();
        long first = Math.min(Math.min(offset(u, "a"), offset(u, "b")), Math.min(offset(u, "c"), offset(u, "d")));
        u.putLong(x, first, 0x0000_0700_0000_0000L + (v & 0xffff));
        return x.a + " " + x.b + " " + x.c + " " + x.d;
    }

    static class Pair {
        long first = 0x0102030405060708L, second = 0x1112131415161718L;
    }

    static class One {
        byte only = 7;
    }

    /**
     * An offset inside a field, not a field's own: what is read there is the JVM's layout of
     * the two fields, which is not specified (the model does not answer).
     */
    public static String between(int v) throws ReflectiveOperationException {
        Unsafe u = unsafe();
        Pair p = new Pair();
        p.first += v & 0xff;
        long first = Math.min(u.objectFieldOffset(Pair.class.getDeclaredField("first")), u.objectFieldOffset(Pair.class.getDeclaredField("second")));
        return Long.toHexString(u.getLong(p, first + 1 + (v & 3)));
    }

    /** An offset before the first field: the JVM's own part of an object (the model does not answer). */
    public static String header(int v) throws ReflectiveOperationException {
        Unsafe u = unsafe();
        One x = new One();
        x.only += (byte) (v & 3);
        return u.getByte(x, 0L) + " " + x.only;
    }
}
