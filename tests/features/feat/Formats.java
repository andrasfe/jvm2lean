package feat;

import java.math.BigDecimal;
import java.math.BigInteger;
import java.text.DecimalFormat;
import java.text.MessageFormat;
import java.text.NumberFormat;
import java.util.Formatter;
import java.util.Locale;

/** Formatting with java.util.Formatter and java.text: the JDK's locale data, service providers, modules. */
public class Formats {
    public static String integers(int a, long b) {
        return String.format("%d|%5d|%-5d|%05d|%+d|%,d|%x|%X|%o|%08x|%(d", a, a, a, a, a, b, a, a, a, a, a);
    }

    public static String floats(double d) {
        return String.format("%f|%.2f|%10.3f|%-10.1f|%e|%.3e|%g|%a", d, d, d, d, d, d, d, d);
    }

    public static String floatFlags(double d, int width) {
        try {
            return String.format("%+.1f|%,.2f|%0" + (width & 15) + ".2f|%(.1f|% .0f", d, d, d, d, d);
        } catch (java.util.IllegalFormatException e) {
            return e.getClass().getSimpleName();
        }
    }

    public static String strings(String s, int a) {
        return String.format("%s|%10s|%-10s|%.2s|%S|%c|%b|%n|%%|%h", s, s, s, s, s, (char) ('a' + (a & 15)), a > 0, s);
    }

    public static String argumentIndex(int a, String s) {
        return String.format("%2$s %1$d %2$s %<s %d", a, s);
    }

    public static String errors(int a) {
        String[] formats = {"%d", "%q", "%5", "%s %s", "%.2d", "%-d", "%#d", "%,s"};
        try {
            return String.format(formats[(a & 0x7fffffff) % formats.length], (a & 1) == 0 ? (Object) a : (Object) "x");
        } catch (java.util.IllegalFormatException e) {
            return e.getClass().getSimpleName() + ":" + e.getMessage();
        }
    }

    public static String bigNumbers(int a) {
        BigInteger bi = BigInteger.valueOf(a).pow(5);
        BigDecimal bd = new BigDecimal("12345.6789").multiply(BigDecimal.valueOf(a));
        return String.format("%d|%,d|%x|%.2f|%10.1f|%e", bi, bi, bi, bd, bd, bd);
    }

    public static String explicitLocale(int a, double d) {
        return String.format(Locale.ROOT, "%,d|%.3f", a, d) + String.format(Locale.US, "|%,d|%.1f", a, d)
            + String.format((Locale) null, "|%d|%.1f", a, d);
    }

    public static String formatter(int a) {
        StringBuilder sb = new StringBuilder();
        try (Formatter f = new Formatter(sb)) {
            f.format("%d-", a).format("%s", "x").format("-%05.1f", a / 3.0);
            return sb + "|" + f.locale() + "|" + f.out().getClass().getSimpleName();
        }
    }

    public static String formatted(int a, String s) {
        return "%s has %d items (%.1f%%)".formatted(s, a, a * 2.5);
    }

    public static String printf(int a) {
        System.out.printf("%d %s %.3f%n", a, "p", a / 7.0);
        System.out.format("%5d|%-5s|", a, "q");
        System.out.println(String.join(",", "a", "b"));
        return "ok";
    }

    public static String numberFormat(double d) {
        NumberFormat nf = NumberFormat.getInstance(Locale.US);
        NumberFormat pf = NumberFormat.getPercentInstance(Locale.US);
        NumberFormat inf = NumberFormat.getIntegerInstance(Locale.US);
        return nf.format(d) + "|" + pf.format(d) + "|" + inf.format(d) + "|" + nf.format(1234567L);
    }

    public static String decimalFormat(double d) {
        return new DecimalFormat("#,##0.00").format(d) + "|" + new DecimalFormat("0.###E0").format(d)
            + "|" + new DecimalFormat("000").format(d) + "|" + new DecimalFormat("#.#%").format(d);
    }

    public static String currency(double d) {
        return NumberFormat.getCurrencyInstance(Locale.US).format(d);
    }

    public static String parse(String s) {
        try {
            return NumberFormat.getInstance(Locale.US).parse(s).toString();
        } catch (java.text.ParseException e) {
            return "unparseable at " + e.getErrorOffset();
        }
    }

    public static String messageFormat(int a, String s) {
        return MessageFormat.format("{0} has {1} file{1,choice,0#s|1#|2#s} and {2,number,#.#}", s, a, a / 4.0);
    }

    public static String locales(int a) {
        Locale l = Locale.getDefault();
        return l + "|" + l.getLanguage() + "|" + Locale.US.getDisplayCountry(Locale.US) + "|" + Locale.FRANCE.getLanguage()
            + "|" + Locale.forLanguageTag("de-CH").getCountry() + "|" + "TITLE".toLowerCase(Locale.ROOT) + "i".toUpperCase(Locale.ROOT);
    }

    public static String modules(int a) {
        Module base = String.class.getModule();
        Module mine = Formats.class.getModule();
        return base.getName() + "|" + base.isNamed() + "|" + mine.isNamed() + "|" + mine.getName() + "|"
            + base.getDescriptor().name() + "|" + base.isExported("java.lang") + "|" + base.isExported("jdk.internal.misc")
            + "|" + mine.canRead(base) + "|" + base.getPackages().contains("java.util") + "|" + (ModuleLayer.boot().findModule("java.base").get() == base)
            + "|" + String.class.getPackageName() + "|" + Formats.class.getPackage().getName();
    }

    public static String missingClass(int a) {
        String[] names = {"feat.Formats", "no.such.Clazz", "java.lang.String", "feat.Missing$Inner", "[Lno.such.Elem;", "java.lang.string"};
        String n = names[(a & 0x7fffffff) % names.length];
        try {
            return Class.forName(n).getName();
        } catch (ClassNotFoundException e) {
            return "CNFE:" + e.getMessage();
        }
    }
}
