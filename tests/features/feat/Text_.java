package feat;

import java.math.BigDecimal;
import java.math.RoundingMode;
import java.text.BreakIterator;
import java.text.ChoiceFormat;
import java.text.CompactNumberFormat;
import java.text.DecimalFormat;
import java.text.DecimalFormatSymbols;
import java.text.MessageFormat;
import java.text.Normalizer;
import java.text.NumberFormat;
import java.text.ParseException;
import java.text.ParsePosition;
import java.util.ArrayList;
import java.util.Currency;
import java.util.List;
import java.util.ListResourceBundle;
import java.util.Locale;
import java.util.MissingResourceException;
import java.util.ResourceBundle;

/** java.text: number and message formats, boundaries in text, normal forms; resource bundles. */
public class Text_ {
    static final Locale[] LOCALES = {Locale.US, Locale.GERMANY, Locale.FRANCE, Locale.JAPAN, Locale.forLanguageTag("hi-IN"), Locale.forLanguageTag("ar-EG"), Locale.ROOT, Locale.forLanguageTag("hu-HU"), Locale.forLanguageTag("de-CH")};

    static Locale locale(int k) { return LOCALES[Math.floorMod(k, LOCALES.length)]; }

    /** Numbers by pattern. */
    public static String decimal(double x, int k) {
        String[] patterns = {"#,##0.00", "0.###E0", "00000", "#.##%", "¤#,##0.00;(¤#,##0.00)", "#,##,##0.0#", "0.0‰", "'#'#", "##0.#####E0", "000.000"};
        String p = patterns[Math.floorMod(k, patterns.length)];
        DecimalFormat f = new DecimalFormat(p, DecimalFormatSymbols.getInstance(Locale.US));
        f.setRoundingMode(RoundingMode.values()[Math.floorMod(k, 7)]);
        return p + " " + f.format(x) + " " + f.format((long) k * 1234567L) + " " + f.format(new BigDecimal("12345678901234567890.123456789")) + " " + f.toPattern();
    }

    /** Numbers as a language and country write them. */
    public static String localized(double x, int k) {
        Locale l = locale(k);
        return l + " " + NumberFormat.getInstance(l).format(x) + " " + NumberFormat.getCurrencyInstance(l).format(x) + " " + NumberFormat.getPercentInstance(l).format(x / 1000)
            + " " + NumberFormat.getIntegerInstance(l).format(x) + " " + NumberFormat.getCompactNumberInstance(l, NumberFormat.Style.SHORT).format((long) x * 1000)
            + " " + String.format(l, "%,.3f %e %tA", x, x, java.time.LocalDate.of(2024, 2, 1 + Math.floorMod(k, 28)));
    }

    /** Text back into numbers. */
    public static String parseNumber(int k) {
        String[] texts = {"1,234.56", "1.234,56", "-12%", "$1,000.50", "1e3", "abc", "12abc", "  42", "1 234", "٣٤", "0x10", "+7"};
        String s = texts[Math.floorMod(k, texts.length)];
        Locale l = locale(k / texts.length);
        StringBuilder sb = new StringBuilder(s + " " + l);
        try { sb.append(' ').append(NumberFormat.getInstance(l).parse(s)); } catch (ParseException e) { sb.append(" [").append(e.getMessage()).append(" at ").append(e.getErrorOffset()).append(']'); }
        ParsePosition pos = new ParsePosition(0);
        Number n = NumberFormat.getPercentInstance(l).parse(s, pos);
        return sb.append(' ').append(n).append('@').append(pos.getIndex()).append('/').append(pos.getErrorIndex()).toString();
    }

    /** Messages with arguments, choices and nested formats. */
    public static String message(int n, double x, String s) {
        String[] patterns = {"{0} files on {1}", "{0,number,#.##} and {2}", "There {0,choice,0#are no files|1#is one file|1<are {0,number,integer} files}.",
            "'{0}' is quoted, {1} is not, '' is a quote", "{2}{2}{0,number,percent}", "{0,number,currency} at {1,number,0.0}"};
        String p = patterns[Math.floorMod(n, patterns.length)];
        MessageFormat f = new MessageFormat(p, Locale.US);
        String out = f.format(new Object[] {n % 5, x, s});
        ChoiceFormat c = new ChoiceFormat(new double[] {0, 1, 2, 10}, new String[] {"none", "one", "few", "many"});
        return out + " | " + c.format(Math.floorMod(n, 14)) + " " + c.toPattern() + " | " + f.toPattern();
    }

    /** Where words, sentences and characters begin. */
    public static String boundaries(int k) {
        String[] texts = {"Hello, world! How are you? Fine.", "The U.S.A. is big. Mr. Smith's dog—a terrier—ran 3.5 km.", "éä 👨‍👩‍👧 x", "one  two\tthree\nfour", "", "日本語の文章です。次の文。", "can't won't e-mail 1,000.5 a@b.c"};
        String s = texts[Math.floorMod(k, texts.length)];
        StringBuilder sb = new StringBuilder();
        BreakIterator[] its = {BreakIterator.getWordInstance(Locale.US), BreakIterator.getSentenceInstance(Locale.US), BreakIterator.getCharacterInstance(Locale.US), BreakIterator.getLineInstance(Locale.US)};
        for (BreakIterator it : its) {
            it.setText(s);
            List<Integer> at = new ArrayList<>();
            for (int b = it.first(); b != BreakIterator.DONE; b = it.next()) at.add(b);
            sb.append(at).append(' ');
        }
        return sb.toString();
    }

    /** Unicode's normal forms. */
    public static String normal(int k) {
        String[] texts = {"é", "é", "ﬁ", "ẛ̣", "Ω", "가", "가", "Ǻ", "½", "plain", "क़", "①"};
        String s = texts[Math.floorMod(k, texts.length)];
        StringBuilder sb = new StringBuilder();
        for (Normalizer.Form f : Normalizer.Form.values()) {
            String n = Normalizer.normalize(s, f);
            sb.append(f).append(':');
            n.chars().forEach(c -> sb.append(Integer.toHexString(c)).append('.'));
            sb.append(Normalizer.isNormalized(s, f)).append(' ');
        }
        return sb.toString();
    }

    public static class Words extends ListResourceBundle {
        @Override protected Object[][] getContents() { return new Object[][] {{"hello", "hello"}, {"bye", "goodbye"}, {"n", 1}}; }
    }

    public static class Words_de extends ListResourceBundle {
        @Override protected Object[][] getContents() { return new Object[][] {{"hello", "hallo"}, {"n", 2}}; }
    }

    public static class Words_de_AT extends ListResourceBundle {
        @Override protected Object[][] getContents() { return new Object[][] {{"hello", "servus"}}; }
    }

    /** Resource bundles: the nearest one that has the key. */
    public static String bundles(int k) {
        Locale[] ls = {Locale.GERMANY, Locale.forLanguageTag("de-AT"), Locale.FRANCE, Locale.ROOT, Locale.forLanguageTag("de-CH-x-private")};
        Locale l = ls[Math.floorMod(k, ls.length)];
        ResourceBundle b = ResourceBundle.getBundle("feat.Text_$Words", l, ResourceBundle.Control.getNoFallbackControl(ResourceBundle.Control.FORMAT_CLASS));
        String missing;
        try { missing = b.getString("nothing"); } catch (MissingResourceException e) { missing = e.getKey() + "/" + e.getClassName(); }
        return l + " " + b.getLocale() + " " + b.getString("hello") + " " + b.getString("bye") + " " + b.getObject("n") + " " + new java.util.TreeSet<>(b.keySet()) + " " + missing;
    }

    /** Currencies. */
    public static String currencies(int k) {
        String[] codes = {"USD", "EUR", "JPY", "HUF", "BHD", "XXX", "CHF", "INR"};
        Currency c = Currency.getInstance(codes[Math.floorMod(k, codes.length)]);
        Locale l = locale(k);
        return c + " " + c.getDefaultFractionDigits() + " " + c.getNumericCode() + " " + c.getSymbol(Locale.US) + " " + c.getSymbol(l) + " " + c.getDisplayName(Locale.US)
            + " " + (l.getCountry().isEmpty() ? "-" : Currency.getInstance(l).getCurrencyCode());
    }
}
