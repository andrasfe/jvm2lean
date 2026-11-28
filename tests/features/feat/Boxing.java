package feat;

import java.math.BigDecimal;
import java.math.BigInteger;

/** Boxing, wrapper classes, numeric library classes. */
public final class Boxing {
    private Boxing() {}

    public static String autobox(int a, long b, double d) { Integer i = a; Long l = b; Double x = d; Character c = (char) ('a' + Math.floorMod(a, 26)); Boolean t = a > 0; Object o = a; int back = i + (Integer) o; return i + "|" + l + "|" + x + "|" + c + "|" + t + "|" + back + "|" + i.equals(a) + l.equals(b) + i.hashCode() + l.hashCode() + t.hashCode() + c.compareTo('m'); }
    public static String cache(int a) { Integer x = a, y = a; Integer p = 127, q = 127; return (p == q) + "|" + x.equals(y) + "|" + (Integer.valueOf(1000) == Integer.valueOf(1000)) + "|" + (x == y) ; }
    public static String unboxNull(int a) { Integer i = a % 2 == 0 ? null : a; try { int v = i; return "v" + v; } catch (NullPointerException e) { return "NPE"; } }
    public static String wrappers(int a, long b) { return Integer.compare(a, 5) + "|" + Integer.signum(a) + "|" + Integer.highestOneBit(a) + "|" + Integer.rotateLeft(a, 3) + "|" + Long.compare(b, a) + "|" + Long.bitCount(b) + "|" + Integer.toOctalString(a) + "|" + Integer.parseInt("-123") + "|" + Long.parseLong("9999999999") + "|" + Integer.valueOf("42") + "|" + Short.parseShort("12") + "|" + Byte.MAX_VALUE + "|" + Character.MAX_VALUE + 0 + "|" + Integer.toUnsignedString(a) + "|" + Integer.divideUnsigned(a, 3) + "|" + Long.toHexString(b) + "|" + Integer.parseInt("ff", 16); }
    public static String doubles(double d, int a) { return Double.isNaN(d) + "|" + Double.isInfinite(d / 0.0) + "|" + Double.valueOf(d).equals(d) + "|" + Double.compare(0.0, -0.0) + "|" + (0.0 == -0.0) + "|" + Double.MAX_VALUE + "|" + Double.MIN_VALUE + "|" + Float.MAX_VALUE + "|" + (float) (a / 3.0) + "|" + Double.hashCode(d) + "|" + Math.floor(d) + Math.ceil(d) + Math.sqrt(Math.abs(d)) + Math.rint(d) + Math.signum(d) + Math.ulp(1.0) + Math.hypot(3, 4); }
    public static String bigInteger(int a, long b) { BigInteger x = BigInteger.valueOf(a), y = BigInteger.valueOf(b); return x.add(y) + "|" + x.multiply(y).multiply(y) + "|" + x.pow(5) + "|" + x.negate().abs() + "|" + y.mod(BigInteger.TEN) + "|" + x.compareTo(y) + "|" + x.gcd(y) + "|" + new BigInteger("123456789012345678901234567890").add(x) + "|" + x.shiftLeft(70) + "|" + y.bitLength(); }
    public static String bigFactorial(int a) { BigInteger f = BigInteger.ONE; for (int i = 2; i <= Math.floorMod(a, 40); i++) f = f.multiply(BigInteger.valueOf(i)); return f.toString() + f.toString(16); }
    public static String bigDecimal(int a) { BigDecimal x = new BigDecimal("1.10").add(BigDecimal.valueOf(a)), y = new BigDecimal("0.3"); return x + "|" + x.multiply(y) + "|" + x.subtract(y).negate() + "|" + x.setScale(1, java.math.RoundingMode.HALF_UP) + "|" + x.compareTo(y) + "|" + x.scale(); }
    public static String math(double d) { return Math.sin(d) + "|" + Math.cos(d) + "|" + Math.exp(d) + "|" + Math.log(Math.abs(d) + 1) + "|" + Math.pow(d, 2.5) + "|" + Math.atan2(d, 1); }
    public static String strictMath(double d) { return StrictMath.sin(d) + "|" + StrictMath.cos(d) + "|" + StrictMath.exp(d) + "|" + StrictMath.log(Math.abs(d) + 1) + "|" + StrictMath.pow(d, 2.5) + "|" + StrictMath.atan2(d, 1) + "|" + StrictMath.cbrt(d) + "|" + StrictMath.tan(d); }
    public static String unsigned(int a, long b) { return Integer.compareUnsigned(a, 5) + "|" + Integer.remainderUnsigned(a, 7) + "|" + Long.toUnsignedString(b) + "|" + Long.divideUnsigned(b, 10) + "|" + Byte.toUnsignedInt((byte) a) + "|" + Integer.toUnsignedLong(a); }
    public static String characterBoxes(int a) { char c = (char) (a & 0x7f); return Character.valueOf(c).charValue() + 0 + "|" + Character.isLetterOrDigit(c) + Character.digit(c, 16) + Character.forDigit(a & 15, 16) + Character.toChars(0x1F600).length + Character.isSurrogate(c) + Character.getType(c); }
    public static String numberMethods(int a) { Number n = a % 2 == 0 ? Integer.valueOf(a) : Double.valueOf(a + 0.75); return n.intValue() + "|" + n.longValue() + "|" + n.doubleValue() + "|" + n.byteValue() + "|" + n.floatValue() + "|" + n.shortValue(); }

    /** The bits of a NaN are not specified, but they are those of a NaN. */
    public static String nanBits(int a) {
        long d = Double.doubleToRawLongBits(a == 0 ? Double.NaN : 0.0 / (a - a));
        int f = Float.floatToRawIntBits(Float.NaN * a);
        return ((d & 0x7FF0000000000000L) == 0x7FF0000000000000L) + "/" + ((d & 0xFFFFFFFFFFFFFL) != 0) + "/"
            + ((f & 0x7F800000) == 0x7F800000) + "/" + ((f & 0x7FFFFF) != 0) + "/" + Double.isNaN(Double.longBitsToDouble(d));
    }
}
