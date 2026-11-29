package feat;

import java.util.Arrays;
import jdk.incubator.vector.ByteVector;
import jdk.incubator.vector.DoubleVector;
import jdk.incubator.vector.FloatVector;
import jdk.incubator.vector.IntVector;
import jdk.incubator.vector.LongVector;
import jdk.incubator.vector.VectorMask;
import jdk.incubator.vector.VectorOperators;
import jdk.incubator.vector.VectorShuffle;
import jdk.incubator.vector.VectorSpecies;

/** The vector API (an incubator module): lane-wise arithmetic on vectors of a fixed shape,
 *  masks, reductions, rearrangement — what a JVM computes with or without the processor's
 *  vector instructions. */
public class Vectors {
    static final VectorSpecies<Integer> I4 = IntVector.SPECIES_128;
    static final VectorSpecies<Float> F8 = FloatVector.SPECIES_256;
    static final VectorSpecies<Long> L2 = LongVector.SPECIES_128;
    static final VectorSpecies<Double> D4 = DoubleVector.SPECIES_256;
    static final VectorSpecies<Byte> B16 = ByteVector.SPECIES_128;

    /** A loop over arrays in steps of a vector, with the rest by a mask. */
    public static String ints(int a) {
        int[] x = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}, y = {a, -a, a * 2, 7, 1, 0, -1, 100, Integer.MAX_VALUE, Integer.MIN_VALUE};
        int[] r = new int[10];
        int i = 0;
        for (; i < I4.loopBound(x.length); i += I4.length()) {
            IntVector vx = IntVector.fromArray(I4, x, i), vy = IntVector.fromArray(I4, y, i);
            vx.mul(vy).add(vx.lanewise(VectorOperators.XOR, vy)).intoArray(r, i);
        }
        VectorMask<Integer> rest = I4.indexInRange(i, x.length);
        IntVector.fromArray(I4, x, i, rest).mul(IntVector.fromArray(I4, y, i, rest)).intoArray(r, i, rest);
        IntVector v = IntVector.fromArray(I4, y, 0);
        VectorMask<Integer> m = v.compare(VectorOperators.GT, 0);
        return Arrays.toString(r) + " " + v.reduceLanes(VectorOperators.ADD) + " " + v.reduceLanes(VectorOperators.MAX) + " " + m + " " + m.trueCount()
            + " " + v.blend(0, m) + " " + v.rearrange(VectorShuffle.fromValues(I4, 3, 2, 1, 0)) + " " + v.lanewise(VectorOperators.LSHL, 2) + " "
            + v.abs().neg() + " " + I4.length() + " " + I4.vectorBitSize() + " " + v.reduceLanes(VectorOperators.ADD, m) + " " + rest + " "
            + v.lanewise(VectorOperators.ASHR, 1) + " " + v.lanewise(VectorOperators.LSHR, 28) + " " + v.div(3) + " " + v.eq(7).firstTrue() + " "
            + IntVector.broadcast(I4, a).addIndex(2) + " " + IntVector.zero(I4).lanewise(VectorOperators.NOT) + " " + v.lane(2) + " " + v.withLane(1, 42);
    }

    /** Division of integers by zero in a lane. */
    public static String divided(int a) {
        IntVector v = IntVector.fromArray(I4, new int[] {a, 1, 2, 3}, 0);
        try {
            return v.div(IntVector.fromArray(I4, new int[] {1, a & 1, 2, 3}, 0)).toString();
        } catch (ArithmeticException e) {
            return "zero: " + e.getMessage();
        }
    }

    /** Floating point: lane-wise operations that are exact by their definition. */
    public static String floats(float f, int a) {
        float[] x = {1.5f, -2.25f, f, 0f, Float.NaN, Float.POSITIVE_INFINITY, -0f, 1e30f};
        FloatVector v = FloatVector.fromArray(F8, x, 0);
        FloatVector w = FloatVector.broadcast(F8, a + 0.5f);
        VectorMask<Float> nan = v.test(VectorOperators.IS_NAN);
        return v.add(w) + " " + v.mul(w).sub(v) + " " + v.div(w) + " " + v.lanewise(VectorOperators.SQRT) + " " + v.fma(w, v) + " " + v.neg().abs() + " "
            + v.compare(VectorOperators.LT, w) + " " + nan + " " + v.blend(0f, nan).reduceLanes(VectorOperators.MAX) + " " + v.min(w) + " " + v.max(w)
            + " " + v.test(VectorOperators.IS_FINITE) + " " + v.convertShape(VectorOperators.F2I, IntVector.SPECIES_256, 0) + " "
            + v.reinterpretAsInts().lane(1) + " " + Arrays.toString(v.toArray());
    }

    /** Longs, doubles and bytes; casts between shapes; a vector from and to bytes. */
    public static String others(long l, double d, int a) {
        LongVector lv = LongVector.fromArray(L2, new long[] {l, -l}, 0);
        DoubleVector dv = DoubleVector.fromArray(D4, new double[] {d, 2.5, -0.0, 1e300}, 0);
        byte[] bytes = new byte[16];
        for (int i = 0; i < 16; i++) bytes[i] = (byte) (i * 17 + a);
        ByteVector bv = ByteVector.fromArray(B16, bytes, 0);
        VectorMask<Byte> neg = bv.compare(VectorOperators.LT, (byte) 0);
        return lv.mul(lv) + " " + lv.lanewise(VectorOperators.ROL, 3) + " " + lv.reduceLanes(VectorOperators.XOR) + " " + lv.convertShape(VectorOperators.L2D, DoubleVector.SPECIES_128, 0)
            + " " + dv.mul(2).add(dv) + " " + dv.lanewise(VectorOperators.SQRT) + " " + dv.reduceLanes(VectorOperators.MIN) + " " + dv.castShape(FloatVector.SPECIES_128, 0)
            + " " + bv.add(bv) + " " + bv.lanewise(VectorOperators.BIT_COUNT) + " " + neg.toLong() + " " + bv.reinterpretAsInts() + " "
            + bv.slice(3) + " " + bv.unslice(2) + " " + bv.compress(neg) + " " + bv.expand(neg) + " " + bv.selectFrom(bv.lanewise(VectorOperators.AND, (byte) 15))
            + " " + bv.reduceLanes(VectorOperators.ADD) + " " + bv.lanewise(VectorOperators.SADD, (byte) 100) + " " + bv.toShuffle().toVector();
    }

    /** Vectors over memory outside arrays. */
    public static String memory(int a) {
        try (java.lang.foreign.Arena arena = java.lang.foreign.Arena.ofConfined()) {
            java.lang.foreign.MemorySegment seg = arena.allocate(32);
            for (int i = 0; i < 8; i++) seg.setAtIndex(java.lang.foreign.ValueLayout.JAVA_INT, i, i * a + 1);
            IntVector v = IntVector.fromMemorySegment(I4, seg, 4, java.nio.ByteOrder.LITTLE_ENDIAN);
            IntVector big = IntVector.fromMemorySegment(I4, seg, 0, java.nio.ByteOrder.BIG_ENDIAN);
            v.mul(v).intoMemorySegment(seg, 16, java.nio.ByteOrder.LITTLE_ENDIAN);
            String out;
            try {
                IntVector.fromMemorySegment(I4, seg, 20, java.nio.ByteOrder.LITTLE_ENDIAN);
                out = "read";
            } catch (IndexOutOfBoundsException e) {
                out = "outside";
            }
            return v + " " + big + " " + seg.getAtIndex(java.lang.foreign.ValueLayout.JAVA_INT, 5) + " " + out;
        }
    }
}
