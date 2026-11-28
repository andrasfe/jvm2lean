package feat;

import java.lang.annotation.Annotation;
import java.lang.annotation.ElementType;
import java.lang.annotation.Inherited;
import java.lang.annotation.Repeatable;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.annotation.Target;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.util.Arrays;

/** Annotations read at run time (parsed from the class file's bytes; each is a dynamic proxy). */
public class Annotations_ {
    public enum Level { LOW, MID, HIGH }

    @Retention(RetentionPolicy.RUNTIME)
    @Target({ElementType.TYPE, ElementType.METHOD, ElementType.FIELD, ElementType.PARAMETER})
    public @interface Info {
        String value() default "none";
        int priority() default 5;
        long big() default 1L << 40;
        double ratio() default 0.25;
        float f() default -1.5f;
        char c() default 'x';
        byte b() default 7;
        short s() default -300;
        boolean flag() default true;
        Level level() default Level.MID;
        Class<?> type() default Object.class;
        String[] tags() default {};
        int[] numbers() default {1, 2, 3};
        Level[] levels() default {Level.LOW, Level.HIGH};
        Class<?>[] types() default {int.class, String[].class};
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Inherited
    public @interface Marker { }

    @Retention(RetentionPolicy.RUNTIME)
    public @interface Nested {
        Info info();
        Info[] more() default {};
    }

    @Retention(RetentionPolicy.RUNTIME)
    @Repeatable(Roles.class)
    public @interface Role { String value(); }

    @Retention(RetentionPolicy.RUNTIME)
    public @interface Roles { Role[] value(); }

    @Retention(RetentionPolicy.CLASS)
    public @interface NotAtRuntime { }

    @Info(value = "base", priority = 1, tags = {"a", "b"}, level = Level.HIGH, type = String.class)
    @Marker
    @NotAtRuntime
    static class Base {
        @Info("field") @Deprecated public int x;
        public int plain;

        @Info(priority = 9, numbers = {}, big = -1L, ratio = 1e10, f = 2.5f, c = 'é', b = -8, s = 12, flag = false)
        public void annotated() { }

        public void bare() { }

        @Nested(info = @Info("inner"), more = {@Info(priority = 2), @Info(value = "third", tags = "t")})
        public int nested(@Info("p0") int a, String b, @Marker @Info("p2") long c) { return 0; }

        @Role("admin") @Role("user")
        public void roles() { }

        @Role("only")
        public void oneRole() { }
    }

    static class Derived extends Base { }

    static String show(Annotation[] as) {
        String[] ss = new String[as.length];
        for (int i = 0; i < as.length; i++) ss[i] = as[i].annotationType().getSimpleName();
        Arrays.sort(ss);
        return Arrays.toString(ss);
    }

    public static String onClass(int which) {
        Class<?> c = (which & 1) == 0 ? Base.class : Derived.class;
        Info i = c.getAnnotation(Info.class);
        return show(c.getAnnotations()) + " " + show(c.getDeclaredAnnotations()) + " " + c.isAnnotationPresent(Marker.class) + " "
            + (i == null ? "no info" : i.value() + "/" + i.priority() + "/" + Arrays.toString(i.tags()) + "/" + i.level() + "/" + i.type().getName());
    }

    public static String defaults(int which) throws Exception {
        Info i = Base.class.getDeclaredField("x").getAnnotation(Info.class);
        switch (Math.floorMod(which, 8)) {
            case 0: return i.value() + " " + i.priority() + " " + i.big() + " " + i.ratio() + " " + i.f();
            case 1: return (int) i.c() + " " + i.b() + " " + i.s() + " " + i.flag() + " " + i.level();
            case 2: return i.type().getName() + " " + Arrays.toString(i.tags()) + " " + Arrays.toString(i.numbers());
            case 3: return Arrays.toString(i.levels()) + " " + i.types().length + i.types()[0] + i.types()[1].getName();
            case 4: return String.valueOf(i.numbers() == i.numbers()) + (i.numbers()[0]) + Arrays.equals(i.numbers(), new int[] {1, 2, 3});
            case 5: return String.valueOf(Info.class.getMethod("big").getDefaultValue()) + Info.class.getMethod("level").getDefaultValue()
                + Arrays.toString((int[]) Info.class.getMethod("numbers").getDefaultValue());
            case 6: return i.annotationType().getName() + " " + Info.class.isAnnotation() + Base.class.isAnnotation();
            default: return String.valueOf(Base.class.getDeclaredField("plain").getAnnotations().length)
                + Base.class.getDeclaredField("x").isAnnotationPresent(Deprecated.class);
        }
    }

    public static String onMethod(int which) throws Exception {
        Method m = Base.class.getMethod("annotated");
        Info i = m.getAnnotation(Info.class);
        switch (Math.floorMod(which, 4)) {
            case 0: return i.value() + " " + i.priority() + " " + i.numbers().length + " " + i.big() + " " + i.ratio();
            case 1: return i.f() + " " + (int) i.c() + " " + i.b() + " " + i.s() + " " + i.flag();
            case 2: return Base.class.getMethod("bare").getAnnotations().length + " " + m.getDeclaredAnnotations().length + " "
                + m.isAnnotationPresent(Marker.class);
            default: return show(m.getAnnotations());
        }
    }

    public static String nestedAndParams(int which) throws Exception {
        Method m = Base.class.getMethod("nested", int.class, String.class, long.class);
        Nested n = m.getAnnotation(Nested.class);
        Annotation[][] ps = m.getParameterAnnotations();
        switch (Math.floorMod(which, 4)) {
            case 0: return n.info().value() + " " + n.more().length + " " + n.more()[0].priority() + " " + n.more()[1].value()
                + Arrays.toString(n.more()[1].tags());
            case 1: return ps.length + " " + ps[0].length + ps[1].length + ps[2].length + " " + ((Info) ps[0][0]).value() + " " + show(ps[2]);
            case 2: return m.getParameterCount() + " " + m.getParameters()[0].isAnnotationPresent(Info.class) + " "
                + m.getParameters()[1].getAnnotations().length + " " + m.getParameters()[2].getAnnotation(Info.class).value();
            default: return String.valueOf(m.getParameters()[0].isNamePresent()) + m.getParameters()[2].getType().getName();
        }
    }

    public static String repeated(int which) throws Exception {
        Method two = Base.class.getMethod("roles");
        Method one = Base.class.getMethod("oneRole");
        Role[] rs = two.getAnnotationsByType(Role.class);
        return rs.length + rs[0].value() + rs[1].value() + " " + (two.getAnnotation(Role.class) == null) + " "
            + two.getAnnotation(Roles.class).value().length + " " + one.getAnnotationsByType(Role.class).length
            + one.getAnnotation(Role.class).value() + " " + (one.getAnnotation(Roles.class) == null);
    }

    public static String equality(int which) throws Exception {
        Info a = Base.class.getAnnotation(Info.class);
        Info b = Derived.class.getAnnotation(Info.class);
        Info f = Base.class.getDeclaredField("x").getAnnotation(Info.class);
        Marker m = Base.class.getAnnotation(Marker.class);
        return a.equals(b) + " " + a.equals(f) + " " + (a.hashCode() == b.hashCode()) + " " + m.equals(Derived.class.getAnnotation(Marker.class))
            + " " + m.hashCode() + " " + a.equals("x") + " " + (a == b) + " " + m + " " + f.toString().length();
    }

    public static String ofTheLibrary(int which) throws Exception {
        switch (Math.floorMod(which, 4)) {
            case 0: return String.valueOf(Info.class.getAnnotation(Retention.class).value()) + Arrays.toString(Info.class.getAnnotation(Target.class).value());
            case 1: return String.valueOf(FunctionalInterface.class.isAnnotationPresent(java.lang.annotation.Documented.class))
                + Runnable.class.isAnnotationPresent(FunctionalInterface.class) + Comparable.class.getAnnotations().length;
            case 2: {
                Deprecated d = Base.class.getDeclaredField("x").getAnnotation(Deprecated.class);
                return d.since() + "|" + d.forRemoval();
            }
            default: return String.valueOf(Marker.class.isAnnotationPresent(Inherited.class)) + Roles.class.getAnnotations().length
                + NotAtRuntime.class.getAnnotation(Retention.class).value();
        }
    }
}
