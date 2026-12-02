package feat;

import java.lang.annotation.ElementType;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.annotation.Target;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.lang.reflect.RecordComponent;
import java.util.Arrays;
import java.util.List;
import java.util.function.Supplier;

/**
 * What a class says of itself: names of classes of every kind, where they were declared,
 * records, sealed classes, enums, annotations and their defaults, types with parameters.
 */
public class Probe10_ {
    @Retention(RetentionPolicy.RUNTIME)
    @Target({ElementType.TYPE, ElementType.METHOD, ElementType.FIELD, ElementType.PARAMETER, ElementType.RECORD_COMPONENT})
    @interface Mark {
        String value() default "none";
        int[] numbers() default {1, 2};
        Class<?> type() default Void.class;
        Level level() default Level.LOW;
        Inner inner() default @Inner(3);
    }

    @Retention(RetentionPolicy.RUNTIME)
    @interface Inner { int value(); }

    @Retention(RetentionPolicy.CLASS)
    @interface Unseen { }

    enum Level {
        LOW, HIGH { @Override int weight() { return 9; } };
        int weight() { return 1; }
    }

    sealed interface Shape permits Circle, Square, Other { }
    record Circle(@Mark("r") double radius) implements Shape { }
    record Square(double side, String... names) implements Shape {
        Square { if (side < 0) throw new IllegalArgumentException("negative"); }
        static int made;
    }
    non-sealed static class Other implements Shape { }

    @Mark(value = "holder", numbers = {}, type = String.class, level = Level.HIGH, inner = @Inner(7))
    @Unseen
    static class Generic<T extends Comparable<T>, U> implements Supplier<List<? super T>> {
        @Mark T first;
        U[] many;
        List<? extends Number>[] lists;
        @Deprecated public <V extends Exception> T pick(@Mark("p") List<? extends T> from, V thrown, int... rest) throws V { return null; }
        @Override public List<? super T> get() { return null; }
        class Member { class Deeper { } }
    }

    private static String flags(Class<?> c) {
        return (c.isInterface() ? "I" : "") + (c.isArray() ? "A" : "") + (c.isPrimitive() ? "P" : "") + (c.isAnnotation() ? "@" : "")
            + (c.isEnum() ? "E" : "") + (c.isRecord() ? "R" : "") + (c.isSealed() ? "S" : "") + (c.isAnonymousClass() ? "a" : "")
            + (c.isLocalClass() ? "l" : "") + (c.isMemberClass() ? "m" : "") + (c.isSynthetic() ? "s" : "") + (c.isHidden() ? "h" : "");
    }

    /** Names and kinds of classes of every sort. */
    public static String names(int a) {
        class Local { }
        Object anonymous = new Object() { };
        Supplier<String> lambda = () -> "x";
        Class<?>[] all = {Probe10_.class, Local.class, anonymous.getClass(), Generic.Member.Deeper.class, int.class, void.class, int[][].class,
            String[].class, Level.class, Level.HIGH.getClass(), Mark.class, Circle.class, Shape.class, Generic.class, Local[].class, lambda.getClass(),
            Thread.State.class, java.util.Map.Entry.class, Override.class, Object.class};
        Class<?> c = all[Math.floorMod(a, all.length)];
        boolean isLambda = c == lambda.getClass();
        return (isLambda ? "lambda" : c.getName() + " " + c.getSimpleName() + " " + c.getCanonicalName() + " " + c.getTypeName())
            + " " + c.getPackageName() + " " + flags(c) + " " + Modifier.toString(c.getModifiers() & ~0x20) + " " + (c.getSuperclass() == null ? "-" : c.getSuperclass().getSimpleName())
            + " " + (c.getEnclosingClass() == null ? "-" : c.getEnclosingClass().getSimpleName())
            + " " + (c.getDeclaringClass() == null ? "-" : c.getDeclaringClass().getSimpleName())
            + " " + (c.getEnclosingMethod() == null ? "-" : c.getEnclosingMethod().getName())
            + " " + (c.getComponentType() == null ? "-" : c.getComponentType().getSimpleName())
            + " " + c.descriptorString().length() + " " + c.arrayType().getSimpleName() + " " + c.getNestHost().getSimpleName()
            + " " + c.getInterfaces().length + (isLambda ? "" : " " + c.toGenericString());
    }

    /** Records, sealed classes and enums. */
    public static String kinds(int a) throws Exception {
        StringBuilder sb = new StringBuilder();
        for (RecordComponent rc : Square.class.getRecordComponents()) {
            sb.append(rc.getName()).append(':').append(rc.getType().getSimpleName()).append(':').append(rc.getGenericType()).append(':')
              .append(rc.getAccessor().getName()).append(rc.getAnnotations().length).append(' ');
        }
        RecordComponent radius = Circle.class.getRecordComponents()[0];
        sb.append(radius.getAnnotation(Mark.class).value()).append(radius.getAccessor().invoke(new Circle(1.5 + (a & 3))))
          .append(' ').append(Circle.class.getDeclaredConstructors()[0].getParameters()[0].getName())
          .append(Circle.class.getDeclaredConstructors()[0].getParameters()[0].getAnnotations().length)
          .append(Circle.class.getDeclaredField("radius").getAnnotations().length);
        sb.append(' ').append(new Circle(2).equals(new Circle(2))).append(new Circle(2).hashCode() == Double.hashCode(2)).append(new Circle(a & 3))
          .append(new Square(1, "a", "b").equals(new Square(1, "a", "b"))).append(new Square(3).names().length);
        try {
            new Square(-1);
        } catch (IllegalArgumentException e) {
            sb.append(' ').append(e.getMessage());
        }
        Class<?>[] permitted = Shape.class.getPermittedSubclasses();
        sb.append(' ').append(permitted.length).append(permitted[0].getSimpleName()).append(permitted[2].getSimpleName())
          .append(Other.class.isSealed()).append(Circle.class.getPermittedSubclasses() == null).append(Modifier.isFinal(Circle.class.getModifiers()));
        sb.append(' ').append(Arrays.toString(Level.values())).append(Level.valueOf("HIGH").weight()).append(Level.HIGH.getDeclaringClass().getSimpleName())
          .append(Level.HIGH.getClass() == Level.class).append(Level.HIGH.getClass().isEnum()).append(Level.class.getEnumConstants().length)
          .append(Level.HIGH.getClass().getEnumConstants() == null).append(Level.LOW.compareTo(Level.HIGH)).append(Level.HIGH.ordinal());
        try {
            Level.valueOf("MIDDLE");
        } catch (IllegalArgumentException e) {
            sb.append(' ').append(e.getMessage());
        }
        try {
            Enum.valueOf(Level.class, null);
        } catch (NullPointerException e) {
            sb.append(' ').append(e.getMessage());
        }
        return sb.toString();
    }

    /** Annotations: the values given, the defaults, what is kept for the running program. */
    public static String annotations(int a) throws Exception {
        Mark onClass = Generic.class.getAnnotation(Mark.class);
        Mark onField = Generic.class.getDeclaredField("first").getAnnotation(Mark.class);
        Method pick = Arrays.stream(Generic.class.getDeclaredMethods()).filter(m -> m.getName().equals("pick")).findFirst().get();
        Mark onParameter = (Mark) pick.getParameterAnnotations()[0][0];
        StringBuilder sb = new StringBuilder();
        sb.append(onClass.value()).append(onClass.numbers().length).append(onClass.type().getSimpleName()).append(onClass.level()).append(onClass.inner().value());
        sb.append(' ').append(onField.value()).append(Arrays.toString(onField.numbers())).append(onField.type().getSimpleName()).append(onField.level())
          .append(onField.inner().value()).append(onField.numbers() == onField.numbers());
        sb.append(' ').append(onParameter.value()).append(Generic.class.getAnnotations().length).append(Generic.class.isAnnotationPresent(Unseen.class))
          .append(pick.isAnnotationPresent(Deprecated.class)).append(pick.getParameterAnnotations()[1].length).append(onClass.annotationType().getSimpleName());
        sb.append(' ').append(onField.equals(Generic.class.getDeclaredField("first").getAnnotation(Mark.class))).append(onField.equals(onClass))
          .append(onField.hashCode() == Generic.class.getDeclaredField("first").getAnnotation(Mark.class).hashCode())
          .append(onClass.inner().toString().contains("7")).append(java.lang.reflect.Proxy.isProxyClass(onClass.getClass()));
        sb.append(' ').append(Mark.class.getDeclaredMethod("numbers").getDefaultValue().getClass().getSimpleName())
          .append(Mark.class.getDeclaredMethod("level").getDefaultValue()).append(Mark.class.getDeclaredMethod("inner").getDefaultValue() instanceof Inner)
          .append(Inner.class.getDeclaredMethod("value").getDefaultValue() == null).append(Mark.class.getAnnotation(Retention.class).value())
          .append(Mark.class.getAnnotation(Target.class).value().length);
        return sb.toString();
    }

    /** Types with parameters, as they were written. */
    public static String generics(int a) throws Exception {
        Method pick = Arrays.stream(Generic.class.getDeclaredMethods()).filter(m -> m.getName().equals("pick")).findFirst().get();
        StringBuilder sb = new StringBuilder();
        sb.append(Arrays.toString(Generic.class.getTypeParameters())).append(Arrays.toString(Generic.class.getTypeParameters()[0].getBounds()))
          .append(Arrays.toString(Generic.class.getGenericInterfaces()));
        sb.append(' ').append(Generic.class.getDeclaredField("first").getGenericType()).append(Generic.class.getDeclaredField("many").getGenericType())
          .append(Generic.class.getDeclaredField("lists").getGenericType()).append(Generic.class.getDeclaredField("lists").getType().getSimpleName());
        sb.append(' ').append(pick.toGenericString()).append(' ').append(pick).append(' ').append(pick.isVarArgs()).append(pick.getParameterCount())
          .append(Arrays.toString(pick.getGenericExceptionTypes())).append(Arrays.toString(pick.getExceptionTypes()))
          .append(pick.getTypeParameters()[0].getGenericDeclaration() == pick);
        long bridges = Arrays.stream(Generic.class.getDeclaredMethods()).filter(Method::isBridge).count();
        sb.append(' ').append(bridges).append(Generic.class.getDeclaredMethods().length)
          .append(Generic.Member.class.getDeclaredConstructors()[0].getParameterCount())
          .append(Generic.Member.Deeper.class.getDeclaredFields().length).append(Generic.Member.Deeper.class.getDeclaredFields()[0].isSynthetic());
        return sb.toString();
    }
}
