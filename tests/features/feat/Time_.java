package feat;

import java.time.Clock;
import java.time.DayOfWeek;
import java.time.Duration;
import java.time.Instant;
import java.time.LocalDate;
import java.time.LocalDateTime;
import java.time.LocalTime;
import java.time.Month;
import java.time.OffsetDateTime;
import java.time.Period;
import java.time.Year;
import java.time.YearMonth;
import java.time.ZoneId;
import java.time.ZoneOffset;
import java.time.ZonedDateTime;
import java.time.chrono.HijrahDate;
import java.time.chrono.JapaneseDate;
import java.time.chrono.MinguoDate;
import java.time.chrono.ThaiBuddhistDate;
import java.time.format.DateTimeFormatter;
import java.time.format.DateTimeParseException;
import java.time.format.FormatStyle;
import java.time.temporal.ChronoUnit;
import java.time.temporal.IsoFields;
import java.time.temporal.TemporalAdjusters;
import java.time.temporal.WeekFields;
import java.time.zone.ZoneRules;
import java.util.Calendar;
import java.util.Date;
import java.util.GregorianCalendar;
import java.util.Locale;
import java.util.TimeZone;

/** java.time and the older calendar classes: time zones (the JDK's tzdb), calendars, formats. */
public class Time_ {
    static final String[] ZONES = {"Europe/Budapest", "America/New_York", "Asia/Kolkata", "Australia/Lord_Howe", "UTC", "America/Sao_Paulo",
        "Pacific/Apia", "Asia/Tokyo", "Africa/Casablanca", "Europe/London", "America/St_Johns", "Asia/Kathmandu"};

    static ZoneId zone(int k) { return ZoneId.of(ZONES[Math.floorMod(k, ZONES.length)]); }

    /** An instant in a zone: offset, daylight saving, the rules' next transition. */
    public static String zoned(int k, long seconds) {
        Instant i = Instant.ofEpochSecond(seconds % 4_000_000_000L);
        ZoneId z = zone(k);
        ZonedDateTime t = i.atZone(z);
        ZoneRules r = z.getRules();
        return t + " " + r.getOffset(i) + " " + r.isDaylightSavings(i) + " " + r.getStandardOffset(i) + " " + r.nextTransition(i) + " " + t.getDayOfWeek();
    }

    /** Local times that do not exist, or exist twice. */
    public static String gaps(int k, int dayOfYear, int minute) {
        LocalDateTime l = LocalDate.ofYearDay(2000 + Math.floorMod(k, 40), 1 + Math.floorMod(dayOfYear, 365)).atTime(Math.floorMod(minute, 1440) / 60, Math.floorMod(minute, 60));
        ZoneId z = zone(k);
        ZonedDateTime t = ZonedDateTime.of(l, z);
        return l + " -> " + t + " " + z.getRules().getValidOffsets(l) + " " + t.withLaterOffsetAtOverlap().getOffset() + " " + t.plusHours(1).toLocalTime();
    }

    /** Arithmetic on dates. */
    public static String dates(int a, int b) {
        LocalDate d = LocalDate.ofEpochDay(a % 100_000);
        LocalDate e = d.plusMonths(b % 50).plusDays(b % 400);
        Period p = Period.between(d, e);
        return d + " " + e + " " + p + " " + ChronoUnit.DAYS.between(d, e) + " " + d.isLeapYear() + " " + d.lengthOfMonth() + " " + d.getDayOfWeek()
            + " " + d.with(TemporalAdjusters.lastDayOfMonth()) + " " + d.with(TemporalAdjusters.next(DayOfWeek.FRIDAY)) + " " + d.get(IsoFields.WEEK_OF_WEEK_BASED_YEAR)
            + " " + d.get(IsoFields.QUARTER_OF_YEAR) + " " + d.get(WeekFields.of(Locale.US).weekOfYear()) + " " + YearMonth.from(d).atEndOfMonth() + " " + Year.of(d.getYear()).length();
    }

    /** Durations and times of day. */
    public static String durations(long a, int b) {
        Duration d = Duration.ofSeconds(a % 10_000_000L, b);
        LocalTime t = LocalTime.ofSecondOfDay(Math.floorMod(a, 86400L)).plusNanos(Math.floorMod(b, 1_000_000_000));
        return d + " " + d.toDaysPart() + ":" + d.toHoursPart() + ":" + d.toMinutesPart() + " " + d.multipliedBy(3).dividedBy(7) + " " + d.negated().abs().equals(d.abs())
            + " " + t + " " + t.plus(d) + " " + t.truncatedTo(ChronoUnit.MINUTES) + " " + Duration.between(t, t.plusHours(5)).toMinutes();
    }

    /** Formatting and parsing with patterns. */
    public static String formats(int k, long seconds) {
        ZonedDateTime t = Instant.ofEpochSecond(seconds % 4_000_000_000L, 123_000_000).atZone(zone(k));
        String[] patterns = {"yyyy-MM-dd'T'HH:mm:ss.SSSXXX", "EEE, d MMM yyyy HH:mm:ss Z", "dd/MM/yy hh:mm a", "MMMM d, uuuu G", "yyyy-DDD 'W'ww e", "HH:mm:ss.nnnnnnnnn VV", "QQQ yyyy zzz", "LLLL EEEE"};
        String p = patterns[Math.floorMod(k, patterns.length)];
        String s = DateTimeFormatter.ofPattern(p, Locale.US).format(t);
        return s + " | " + DateTimeFormatter.ISO_OFFSET_DATE_TIME.format(t) + " | " + DateTimeFormatter.RFC_1123_DATE_TIME.format(t)
            + " | " + DateTimeFormatter.ISO_WEEK_DATE.format(t) + " | " + DateTimeFormatter.ofLocalizedDate(FormatStyle.LONG).withLocale(Locale.US).format(t);
    }

    /** Parsing: what is accepted, and what is said of what is not. */
    public static String parse(int k) {
        String[] texts = {"2024-02-29T12:30:00Z", "2023-02-29", "12:60", "2024-13-01", "P1Y2M3D", "PT1H30M", "2007-12-03T10:15:30+01:00[Europe/Paris]", "10:15:30", "2024-W10-3", "--02-29", "garbage", "2024-02-29T25:00:00"};
        String s = texts[Math.floorMod(k, texts.length)];
        StringBuilder sb = new StringBuilder(s);
        try { sb.append(" instant ").append(Instant.parse(s)); } catch (DateTimeParseException e) { sb.append(" [").append(e.getMessage()).append(']'); }
        try { sb.append(" date ").append(LocalDate.parse(s)); } catch (DateTimeParseException e) { sb.append(" [").append(e.getMessage()).append(']'); }
        try { sb.append(" time ").append(LocalTime.parse(s)); } catch (DateTimeParseException e) { sb.append(" [").append(e.getErrorIndex()).append(']'); }
        try { sb.append(" period ").append(Period.parse(s)); } catch (DateTimeParseException e) { sb.append(" [p]"); }
        try { sb.append(" duration ").append(Duration.parse(s)); } catch (DateTimeParseException e) { sb.append(" [d]"); }
        try { sb.append(" zoned ").append(ZonedDateTime.parse(s)); } catch (DateTimeParseException e) { sb.append(" [z]"); }
        try { sb.append(" week ").append(LocalDate.parse(s, DateTimeFormatter.ISO_WEEK_DATE)); } catch (DateTimeParseException e) { sb.append(" [w]"); }
        return sb.toString();
    }

    /** Other calendars. */
    public static String calendars(int epochDay) {
        LocalDate d = LocalDate.ofEpochDay(Math.floorMod(epochDay, 30_000));
        return d + " " + JapaneseDate.from(d) + " " + MinguoDate.from(d) + " " + ThaiBuddhistDate.from(d) + " " + HijrahDate.from(d);
    }

    /** A clock that stands still, and offsets. */
    public static String clocks(long seconds, int k) {
        Clock c = Clock.fixed(Instant.ofEpochSecond(seconds % 4_000_000_000L), zone(k));
        OffsetDateTime o = OffsetDateTime.now(c);
        return LocalDateTime.now(c) + " " + o + " " + o.withOffsetSameInstant(ZoneOffset.ofHoursMinutes(5, 30)) + " " + Clock.offset(c, Duration.ofHours(3)).instant()
            + " " + c.millis() + " " + Month.from(o).plus(k) + " " + o.toEpochSecond();
    }

    /** java.util.Calendar and Date in a named zone. */
    public static String calendar(long millis, int k) {
        TimeZone tz = TimeZone.getTimeZone(ZONES[Math.floorMod(k, ZONES.length)]);
        GregorianCalendar c = new GregorianCalendar(tz, Locale.US);
        c.setTimeInMillis(millis % 4_000_000_000_000L);
        String first = c.get(Calendar.YEAR) + "-" + (c.get(Calendar.MONTH) + 1) + "-" + c.get(Calendar.DAY_OF_MONTH) + " " + c.get(Calendar.HOUR_OF_DAY) + ":" + c.get(Calendar.MINUTE)
            + " dow" + c.get(Calendar.DAY_OF_WEEK) + " woy" + c.get(Calendar.WEEK_OF_YEAR) + " dst" + c.get(Calendar.DST_OFFSET) + " " + c.getActualMaximum(Calendar.DAY_OF_MONTH);
        c.add(Calendar.MONTH, k % 30);
        c.roll(Calendar.DAY_OF_MONTH, 40);
        java.text.SimpleDateFormat f = new java.text.SimpleDateFormat("yyyy-MM-dd HH:mm:ss zzz EEE", Locale.US);
        f.setTimeZone(tz);
        return first + " | " + f.format(c.getTime()) + " " + tz.getRawOffset() + " " + tz.inDaylightTime(new Date(millis % 4_000_000_000_000L)) + " " + tz.getDisplayName(false, TimeZone.SHORT, Locale.US);
    }
}
