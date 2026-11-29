package java.security;

import java.net.URL;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import jdk.internal.misc.ModelEnv;

/**
 * The protection domain of a class, as a JVM keeps it for {@code Class.getProtectionDomain}:
 * the one the class was defined with.  The classes of a translated program are not defined by
 * their loaders one by one — they are there —, so the model makes the domain when it is asked
 * for, the way the JDK's loaders make it ({@code SecureClassLoader.getProtectionDomain}): one
 * for each place classes come from (a {@code CodeSource}), with the loader's permissions for
 * it.  Where a class comes from — and whether it was defined with a domain at all — is the
 * environment's.  This class exists only in the model
 * (tools/rt, scripts/build_tools.sh); a read of the field {@code Class.protectionDomain} is a
 * call of {@link #of}.
 */
public final class ModelDomains {
    private ModelDomains() { }

    // (a class with static state has a moment of initialisation: the machine with threads takes
    // over the natives of an initialised class)
    private static final int MODEL = 1;

    /**
     * 0: the boot loader's class, an array or a primitive type (no domain); 1: a class the
     * program defined (the JVM has the domain it was defined with); 2: a class a loader of the
     * JVM's has loaded from where the environment says.
     */
    private static native int kind(Class<?> c);

    /** What the JVM has recorded for the class. */
    private static native ProtectionDomain recorded(Class<?> c);

    private static native void record(Class<?> c, ProtectionDomain pd);

    /** The domain a loader gives the classes it defines without one ({@code ClassLoader.defaultDomain}). */
    private static native ProtectionDomain defaultOf(ClassLoader loader);

    private static final class Made {
        final ClassLoader loader;
        final String where;
        final ProtectionDomain pd;
        Made(ClassLoader loader, String where, ProtectionDomain pd) { this.loader = loader; this.where = where; this.pd = pd; }
    }

    /** The domains made so far: one for a loader and a place. */
    private static final List<Made> MADE = new ArrayList<>();

    /** The classes that were defined without a domain. */
    private static final List<Class<?>> NONE = new ArrayList<>();

    public static ProtectionDomain of(Class<?> c) {
        int k = kind(c);
        if (k == 0) return null;
        ProtectionDomain pd = recorded(c);
        if (pd != null || k == 1) return pd;
        for (Class<?> n : NONE) {
            if (n == c) return null;
        }
        ClassLoader loader = c.getClassLoader();
        String where;
        Module module = c.getModule();
        if (module.isNamed()) {
            // (a class of a module of the run-time image)
            where = "jrt:/" + module.getName();
        } else {
            // (the environment's: a URL; nothing — the class was defined with no domain at all;
            // or no text: it was defined by a loader that gave it its default domain, as a loader
            // does that is not the JDK's own)
            where = ModelEnv.text("code source of class", c.getName());
            if (where == null) {
                pd = defaultOf(loader);
                record(c, pd);
                return pd;
            }
            if (where.isEmpty()) {
                NONE.add(c);
                return null;
            }
        }
        for (Made m : MADE) {
            if (m.loader == loader && Objects.equals(m.where, where)) pd = m.pd;
        }
        if (pd == null) {
            URL url = null;
            try {
                if (where != null) url = java.net.URI.create(where).toURL();
            } catch (java.net.MalformedURLException | IllegalArgumentException e) {
                url = null;
            }
            CodeSource cs = new CodeSource(url, (java.security.cert.Certificate[]) null);
            PermissionCollection perms = loader instanceof SecureClassLoader s ? s.getPermissions(cs) : new Permissions();
            pd = new ProtectionDomain(cs, perms, loader, null);
            MADE.add(new Made(loader, where, pd));
        }
        record(c, pd);
        return pd;
    }
}
