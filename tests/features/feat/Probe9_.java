package feat;

/**
 * The functions of {@code java.lang.Math} where their documentation says exactly what they
 * give: at zeros, infinities and NaN, at whole numbers, where the result is exact.
 */
public class Probe9_ {
    private static final double[] SPECIAL = {0.0, -0.0, 1.0, -1.0, Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY, Double.NaN,
        Double.MIN_VALUE, -Double.MIN_VALUE, Double.MAX_VALUE, 0.5, -0.5, 2.0, 1.5, 4.0, 10.0};

    private static String bits(double d) {
        return Double.isNaN(d) ? "NaN" : Long.toHexString(Double.doubleToRawLongBits(d));
    }

    /** One argument: the results the documentation fixes. */
    public static String one(int a) {
        double x = SPECIAL[a & 15];
        StringBuilder sb = new StringBuilder();
        double[] r = {Math.sqrt(x), Math.abs(x), Math.floor(x), Math.ceil(x), Math.rint(x), Math.signum(x), Math.ulp(x),
                      Math.toRadians(x) == 0 ? 0 : 1, Math.nextUp(x), Math.nextDown(x), Math.getExponent(x), Math.round(x), Math.negateExact(Math.round(x) == Long.MIN_VALUE ? 0 : Math.round(x))};
        for (double d : r) sb.append(bits(d)).append(' ');
        // (exact by the documentation only at these arguments)
        if (x == 0 || Double.isNaN(x) || Double.isInfinite(x)) {
            double[] s = {Math.cbrt(x), Math.sin(x), Math.tan(x), Math.asin(x), Math.atan(x), Math.sinh(x), Math.tanh(x), Math.expm1(x), Math.log1p(x), Math.exp(x),
                          Math.cos(x), Math.cosh(x), Math.log(x), Math.log10(x), x == 0 ? 0 : Math.acos(x)};
            for (double d : s) sb.append(bits(d)).append(' ');
        }
        if (x == 1.0) sb.append(bits(Math.log(x))).append(bits(Math.log10(x))).append(bits(Math.acos(x)));
        return sb.toString();
    }

    /** Two arguments: powers, remainders, angles, lengths. */
    public static String two(int a) {
        double x = SPECIAL[a & 15], y = SPECIAL[(a >> 4) & 15];
        StringBuilder sb = new StringBuilder();
        sb.append(bits(Math.IEEEremainder(x, y))).append(' ').append(bits(x % y)).append(' ').append(bits(Math.copySign(x, y)))
          .append(' ').append(bits(Math.max(x, y))).append(' ').append(bits(Math.min(x, y))).append(' ').append(bits(Math.nextAfter(x, y)))
          .append(' ').append(bits(Math.scalb(x, (int) Math.max(-2000, Math.min(2000, Double.isNaN(y) ? 0 : y)))))
          .append(' ').append(bits(Math.fma(x, y, 1.0)));
        // powers the documentation fixes: an exponent of zero or one, NaN, the infinities and zeros, whole numbers
        boolean whole = x == Math.rint(x) && y == Math.rint(y) && Math.abs(x) <= 10 && Math.abs(y) <= 10;
        if (y == 0 || y == 1 || Double.isNaN(x) || Double.isNaN(y) || Double.isInfinite(x) || Double.isInfinite(y) || x == 0 || whole) {
            sb.append(' ').append(bits(Math.pow(x, y)));
        }
        // angles the documentation fixes: with NaN, with infinities, with one zero
        if (Double.isNaN(x) || Double.isNaN(y) || Double.isInfinite(x) || Double.isInfinite(y) || ((x == 0) != (y == 0))) {
            sb.append(' ').append(bits(Math.atan2(y, x)));
        }
        if (Double.isNaN(x) || Double.isNaN(y) || Double.isInfinite(x) || Double.isInfinite(y) || (x == 0 && y == 0)) {
            sb.append(' ').append(bits(Math.hypot(x, y)));
        }
        return sb.toString();
    }

    /** Whole numbers that do not fit: the exact operations say so. */
    public static String exact(int a) {
        long[] xs = {0, 1, -1, Long.MAX_VALUE, Long.MIN_VALUE, Integer.MAX_VALUE, Integer.MIN_VALUE, 1L << 32, 3037000500L, -3037000500L, 7, -7, 1L << 62, 5, -5, 46341};
        long x = xs[a & 15], y = xs[(a >> 4) & 15];
        StringBuilder sb = new StringBuilder();
        Object[] ops = {
            (java.util.function.Supplier<Object>) () -> Math.addExact(x, y), (java.util.function.Supplier<Object>) () -> Math.subtractExact(x, y),
            (java.util.function.Supplier<Object>) () -> Math.multiplyExact(x, y), (java.util.function.Supplier<Object>) () -> Math.floorDiv(x, y),
            (java.util.function.Supplier<Object>) () -> Math.floorMod(x, y), (java.util.function.Supplier<Object>) () -> Math.toIntExact(x),
            (java.util.function.Supplier<Object>) () -> Math.multiplyHigh(x, y), (java.util.function.Supplier<Object>) () -> Math.unsignedMultiplyHigh(x, y),
            (java.util.function.Supplier<Object>) () -> Math.absExact(x), (java.util.function.Supplier<Object>) () -> Math.ceilDiv(x, y),
            (java.util.function.Supplier<Object>) () -> Math.ceilMod(x, y), (java.util.function.Supplier<Object>) () -> Math.divideExact(x, y),
            (java.util.function.Supplier<Object>) () -> Math.addExact((int) x, (int) y), (java.util.function.Supplier<Object>) () -> Math.multiplyExact((int) x, (int) y),
            (java.util.function.Supplier<Object>) () -> Math.clamp(x, (int) Math.min(y, 0), (int) Math.max(y, 0)), (java.util.function.Supplier<Object>) () -> Long.divideUnsigned(x, y),
            (java.util.function.Supplier<Object>) () -> Long.remainderUnsigned(x, y), (java.util.function.Supplier<Object>) () -> Math.multiplyFull((int) x, (int) y)};
        for (Object op : ops) {
            try {
                sb.append(((java.util.function.Supplier<?>) op).get()).append(' ');
            } catch (ArithmeticException e) {
                sb.append(e.getMessage()).append(' ');
            }
        }
        return sb.toString();
    }
}
