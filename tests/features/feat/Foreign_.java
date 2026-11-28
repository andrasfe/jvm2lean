package feat;

import java.lang.foreign.Arena;
import java.lang.foreign.MemoryLayout;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.ValueLayout;
import java.nio.ByteOrder;

/** The foreign memory API (java.lang.foreign): segments on the heap and off it, layouts, bounds and lifetime checks. */
public class Foreign_ {
    public static String nativeSegment(int a) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment seg = arena.allocate(32);
            seg.set(ValueLayout.JAVA_INT, 0, a);
            seg.set(ValueLayout.JAVA_LONG, 8, a * 1_000_000_007L);
            seg.set(ValueLayout.JAVA_BYTE, 16, (byte) a);
            seg.set(ValueLayout.JAVA_DOUBLE, 24, a / 3.0);
            return seg.get(ValueLayout.JAVA_INT, 0) + " " + seg.get(ValueLayout.JAVA_LONG, 8) + " " + seg.get(ValueLayout.JAVA_BYTE, 16) + " "
                + seg.get(ValueLayout.JAVA_DOUBLE, 24) + " " + seg.byteSize() + " " + seg.isNative() + " " + seg.get(ValueLayout.JAVA_SHORT, 0)
                + " " + seg.get(ValueLayout.JAVA_INT.withOrder(ByteOrder.BIG_ENDIAN), 0);
        }
    }

    public static String heapSegment(int a) {
        int[] ints = {a, a + 1, a * 2, -a};
        MemorySegment seg = MemorySegment.ofArray(ints);
        seg.setAtIndex(ValueLayout.JAVA_INT, 1, 77);
        MemorySegment bytes = MemorySegment.ofArray(new byte[12]);
        bytes.set(ValueLayout.JAVA_INT_UNALIGNED, 1, a);
        bytes.set(ValueLayout.JAVA_CHAR_UNALIGNED, 7, (char) (a + 65));
        return ints[1] + " " + seg.getAtIndex(ValueLayout.JAVA_INT, 3) + " " + seg.byteSize() + " " + seg.isNative() + " "
            + bytes.get(ValueLayout.JAVA_INT_UNALIGNED, 1) + " " + bytes.get(ValueLayout.JAVA_BYTE, 1) + " " + bytes.get(ValueLayout.JAVA_CHAR_UNALIGNED, 7)
            + " " + java.util.Arrays.toString(seg.asSlice(4, 8).toArray(ValueLayout.JAVA_INT));
    }

    public static String checks(int a, int b) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment seg = arena.allocate(16, 8);
            switch (Math.floorMod(a, 6)) {
                case 0: return "v" + seg.get(ValueLayout.JAVA_INT, b);
                case 1: seg.set(ValueLayout.JAVA_LONG, b, 1L); return "set";
                case 2: return "s" + seg.asSlice(b, 4).byteSize();
                case 3: return "r" + seg.asReadOnly().isReadOnly() + seg.asSlice(0, 8).mismatch(seg.asSlice(8, 8));
                case 4: { MemorySegment ro = seg.asReadOnly(); ro.set(ValueLayout.JAVA_BYTE, Math.floorMod(b, 16), (byte) 1); return "written"; }
                default: return "a" + seg.get(ValueLayout.JAVA_INT.withByteAlignment(4), Math.floorMod(b, 13));
            }
        } catch (RuntimeException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }

    public static String lifetime(int a) {
        MemorySegment kept;
        try (Arena arena = Arena.ofConfined()) {
            kept = arena.allocate(8);
            kept.set(ValueLayout.JAVA_LONG, 0, a);
            if (a % 3 == 0) return "alive " + kept.get(ValueLayout.JAVA_LONG, 0) + " " + kept.scope().isAlive();
        }
        try {
            return "after " + kept.scope().isAlive() + kept.get(ValueLayout.JAVA_LONG, 0);
        } catch (IllegalStateException e) {
            return e.getClass().getSimpleName() + ": " + e.getMessage();
        }
    }

    public static String strings(int a) {
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment s = arena.allocateFrom("héllo " + a);
            MemorySegment copy = arena.allocate(s.byteSize());
            copy.copyFrom(s);
            copy.fill((byte) 0).set(ValueLayout.JAVA_BYTE, 0, (byte) 'x');
            return s.getString(0) + " " + s.byteSize() + " " + copy.getString(0) + " " + s.get(ValueLayout.JAVA_BYTE, 1);
        }
    }

    public static String layouts(int a) {
        MemoryLayout point = MemoryLayout.structLayout(ValueLayout.JAVA_INT.withName("x"), ValueLayout.JAVA_INT.withName("y"));
        MemoryLayout seq = MemoryLayout.sequenceLayout(3, point);
        var x = seq.varHandle(MemoryLayout.PathElement.sequenceElement(), MemoryLayout.PathElement.groupElement("y"));
        try (Arena arena = Arena.ofConfined()) {
            MemorySegment seg = arena.allocate(seq);
            for (int i = 0; i < 3; i++) x.set(seg, 0L, (long) i, a + i);
            return point.byteSize() + " " + seq.byteSize() + " " + seq.byteOffset(MemoryLayout.PathElement.sequenceElement(2), MemoryLayout.PathElement.groupElement("y"))
                + " " + (int) x.get(seg, 0L, 1L) + " " + seg.get(ValueLayout.JAVA_INT, 20) + " " + point;
        }
    }
}
