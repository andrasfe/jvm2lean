package feat;

import java.text.DateFormatSymbols;
import java.text.NumberFormat;
import java.time.LocalDate;
import java.time.format.DateTimeFormatter;
import java.time.format.TextStyle;
import java.util.Locale;

/** Locale-sensitive formatting in languages other than English (the JDK's locale data outside java.base). */
public class Locales_ {
    public static String numbers(int a) {
        double v = a * 1234.5 + 0.25;
        return String.format(Locale.GERMANY, "%,.2f", v) + " " + NumberFormat.getInstance(Locale.FRANCE).format(v) + " "
            + NumberFormat.getPercentInstance(Locale.ITALY).format(0.25) + " " + NumberFormat.getIntegerInstance(Locale.JAPAN).format(a * 100000L);
    }

    public static String names(int a) {
        Locale[] ls = {Locale.GERMANY, Locale.FRENCH, Locale.JAPAN, Locale.forLanguageTag("es-MX"), Locale.of("pt", "BR")};
        Locale l = ls[Math.floorMod(a, ls.length)];
        return l + " " + l.getDisplayLanguage(Locale.ENGLISH) + " " + l.getDisplayCountry(Locale.ENGLISH) + " " + l.getDisplayLanguage(l) + " "
            + l.getDisplayCountry(Locale.GERMAN) + " " + l.getISO3Language();
    }

    public static String dates(int a) {
        LocalDate d = LocalDate.of(2025, 1 + Math.floorMod(a, 12), 15);
        return d.format(DateTimeFormatter.ofPattern("EEEE d. MMMM yyyy", Locale.GERMANY)) + " | "
            + d.format(DateTimeFormatter.ofPattern("EEE d MMM", Locale.FRANCE)) + " | "
            + d.getMonth().getDisplayName(TextStyle.FULL, Locale.ITALY) + " | " + d.getDayOfWeek().getDisplayName(TextStyle.SHORT, Locale.forLanguageTag("es"))
            + " | " + new DateFormatSymbols(Locale.GERMANY).getMonths()[Math.floorMod(a, 12)];
    }

    public static String currencies(int a) {
        return NumberFormat.getCurrencyInstance(Locale.GERMANY).format(a + 0.5) + " " + NumberFormat.getCurrencyInstance(Locale.JAPAN).format(a * 100)
            + " " + java.util.Currency.getInstance(Locale.FRANCE).getSymbol(Locale.FRANCE) + " " + java.util.Currency.getInstance("USD").getDisplayName(Locale.GERMAN);
    }

    public static String cases(String s) {
        return s.toUpperCase(Locale.GERMAN) + " " + s.toLowerCase(Locale.forLanguageTag("tr")) + " " + String.format(Locale.FRENCH, "%s %d", s, s.length())
            + " " + java.text.Collator.getInstance(Locale.GERMAN).compare(s, "Zebra");
    }
}
