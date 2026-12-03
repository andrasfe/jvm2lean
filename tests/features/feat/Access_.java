package feat;

import java.lang.invoke.MethodHandle;
import java.lang.invoke.MethodHandles;
import java.lang.invoke.MethodType;

/** Access to protected members of a superclass in another package (JVMS §5.4.4), as the JVM
 *  checks it when a method handle is resolved and as the lookup checks it after that. */
public class Access_ extends feat.far.AccessFar {
    /** How an access was refused: by the JVM (the exception has the JVM's error as its cause)
     *  or, after the JVM had let it pass, by the lookup. */
    static String refused(IllegalAccessException e) {
        return "refused by " + (e.getCause() == null ? "the lookup" : e.getCause().getClass().getSimpleName());
    }

    public static String protectedMembers(int a) throws Throwable {
        MethodHandles.Lookup l = MethodHandles.lookup();
        MethodType st = MethodType.methodType(String.class, String.class);
        // a static member: through this class and through the class that declares it
        MethodHandle own = l.findStatic(Access_.class, "shout", st);
        MethodHandle declared = l.findStatic(feat.far.AccessFar.class, "shout", st);
        String r = (String) own.invokeExact("own" + a) + " " + (String) declared.invokeExact("declared");
        // ... and through a sibling: the JVM lets a subclass of the declaring class at a static
        // member whatever class names it; the lookup wants the naming class to be a relative
        String sibling;
        try {
            l.findStatic(feat.far.AccessSibling.class, "shout", st);
            sibling = "found";
        } catch (IllegalAccessException e) {
            sibling = refused(e);
        }
        String field;
        try {
            l.findStaticGetter(feat.far.AccessSibling.class, "counter", int.class);
            field = "found";
        } catch (IllegalAccessException e) {
            field = refused(e);
        }
        int counter = (int) l.findStaticGetter(Access_.class, "counter", int.class).invokeExact();
        // a member of instances: through this class (the receiver is then an Access_); through
        // the sibling the JVM itself refuses
        MethodHandle mine = l.findVirtual(Access_.class, "whisper", st);
        String w = (String) mine.invoke(new Access_(), "MINE");
        String instance;
        try {
            l.findVirtual(feat.far.AccessSibling.class, "whisper", st);
            instance = "found";
        } catch (IllegalAccessException e) {
            instance = refused(e);
        }
        // ... through the class that declares it, and through a subclass of this class: the JVM
        // lets both pass (the naming class is the declaring class; a relative of this class),
        // and the lookup then takes only an Access_ for the receiver
        MethodHandle far = l.findVirtual(feat.far.AccessFar.class, "whisper", st);
        MethodHandle kid = l.findVirtual(Kid.class, "whisper", st);
        String relatives = (String) far.invoke(new Access_(), "FAR" + a) + " " + (String) kid.invoke(new Kid(), "KID")
            + " " + far.type().parameterType(0).getSimpleName() + " " + kid.type().parameterType(0).getSimpleName();
        return r + " | " + sibling + " | " + field + " " + counter + " | " + w + " " + instance + " | " + relatives;
    }

    /** A subclass of Access_ (of this package): a relative of Access_ below it. */
    static class Kid extends Access_ {
    }
}
