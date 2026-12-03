package jvm2lean;

import java.io.IOException;
import java.lang.reflect.Constructor;
import java.lang.reflect.Executable;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.SplittableRandom;

/**
 * Two versions of a class compared through what its callers can see.
 *
 * <p>The harness compares the model with HotSpot field by field. Two versions of a program
 * with other private representations never agree field by field, even when no caller can tell
 * them apart. Here a case makes an object of each version in the same way (a constructor or a
 * static factory, on the same generated arguments), applies the same sequence of operations, and
 * then calls the declared observer methods. The cases agree when every result of an operation
 * and every observation is the same: a value of the JDK by its value, an exception by its
 * class and message, an object of the program only by the name of its class (unless class
 * names are declared unobservable). Identity hash codes in texts can be declared
 * unobservable too.
 *
 * <p>The description of a comparison, one directive a line ({@code #} starts a comment):
 * <pre>
 *   a &lt;class path of version A&gt;         b &lt;class path of version B&gt;
 *   class &lt;binary name&gt;
 *   make &lt;name:descriptor&gt;               a constructor ({@code <init>}) or a static factory
 *   op &lt;name:descriptor&gt;                 an operation, applied in the sequences
 *   observe &lt;name:descriptor&gt;            an observer, called at the end of each case
 *   unobservable hash | className
 *   cases &lt;n&gt;   length &lt;k&gt;   seed &lt;s&gt;
 * </pre>
 * Parameters may be of the types the harness generates (primitives, {@code String}, arrays of
 * primitives). Class paths are relative to the description's directory.
 *
 * <p>Output: {@code equal <n> cases}, or the first case that shows a difference, with its
 * inputs and both versions' observations; the exit code is 0 or 1.
 */
public final class Compare {
    private final List<String> makes = new ArrayList<>(), ops = new ArrayList<>(), observers = new ArrayList<>();
    private String className;
    private Path pathA, pathB;
    private boolean hideHash, hideClassNames;
    private int cases = 200, length = 6;
    private long seed = 7;

    private Compare() { }

    public static int run(Path description) throws Exception {
        Compare c = new Compare();
        c.read(description);
        return c.compare();
    }

    private void read(Path description) throws IOException {
        Path dir = description.toAbsolutePath().getParent();
        for (String raw : Files.readAllLines(description)) {
            String line = raw.split("#", 2)[0].strip();
            if (line.isEmpty()) continue;
            String[] w = line.split("\\s+");
            switch (w[0]) {
                case "a" -> pathA = dir.resolve(w[1]);
                case "b" -> pathB = dir.resolve(w[1]);
                case "class" -> className = w[1];
                case "make" -> makes.add(w[1]);
                case "op" -> ops.add(w[1]);
                case "observe" -> observers.add(w[1]);
                case "unobservable" -> {
                    for (int i = 1; i < w.length; i++) {
                        if (w[i].equals("hash")) hideHash = true;
                        else if (w[i].equals("className")) hideClassNames = true;
                        else throw new IllegalArgumentException("unknown channel: " + w[i]);
                    }
                }
                case "cases", "length", "seed" -> {
                    for (int i = 0; i + 1 < w.length; i += 2) {
                        switch (w[i]) {
                            case "cases" -> cases = Integer.parseInt(w[i + 1]);
                            case "length" -> length = Integer.parseInt(w[i + 1]);
                            case "seed" -> seed = Long.parseLong(w[i + 1]);
                            default -> throw new IllegalArgumentException("unknown setting: " + w[i]);
                        }
                    }
                }
                default -> throw new IllegalArgumentException("unknown directive: " + line);
            }
        }
        if (pathA == null || pathB == null || className == null || makes.isEmpty())
            throw new IllegalArgumentException("a description needs a, b, class and at least one make");
    }

    /** One version: its loader, and the executables the description names, in its order. */
    private final class Version {
        final List<Executable> makes = new ArrayList<>(), ops = new ArrayList<>(), observers = new ArrayList<>();

        Version(Path path) throws Exception {
            URLClassLoader loader = new URLClassLoader(new URL[] {path.toUri().toURL()}, ClassLoader.getPlatformClassLoader());
            Class<?> c = Class.forName(className, true, loader);
            for (String s : Compare.this.makes) makes.add(find(c, s));
            for (String s : Compare.this.ops) ops.add(find(c, s));
            for (String s : Compare.this.observers) observers.add(find(c, s));
        }
    }

    private static Executable find(Class<?> c, String member) {
        int colon = member.indexOf(':');
        String name = member.substring(0, colon), desc = member.substring(colon + 1);
        List<Executable> all = new ArrayList<>(List.of(c.getDeclaredConstructors()));
        all.addAll(List.of(c.getDeclaredMethods()));
        for (Executable e : all) {
            String n = e instanceof Constructor ? "<init>" : e.getName();
            if (n.equals(name) && descriptor(e).equals(desc)) {
                e.setAccessible(true);
                return e;
            }
        }
        throw new IllegalArgumentException("no " + member + " in " + c.getName());
    }

    /** The descriptor of a method or constructor. */
    static String descriptorOf(Executable e) {
        return descriptor(e);
    }

    private static String descriptor(Executable e) {
        StringBuilder sb = new StringBuilder("(");
        for (Class<?> p : e.getParameterTypes()) sb.append(p.descriptorString());
        sb.append(')').append(e instanceof Method m ? m.getReturnType().descriptorString() : "V");
        return sb.toString();
    }

    private int compare() throws Exception {
        Version a = new Version(pathA), b = new Version(pathB);
        for (Executable e : a.makes) {
            if (e instanceof Method m && !Modifier.isStatic(m.getModifiers()))
                throw new IllegalArgumentException("make " + m.getName() + ": not a constructor or static factory");
        }
        SplittableRandom root = new SplittableRandom(seed);
        for (int k = 0; k < cases; k++) {
            SplittableRandom r = root.split();
            // the inputs of the case: which way to make the object, which operations, their arguments
            int make = r.nextInt(makes.size());
            Object[] makeArgs = args(a.makes.get(make), r, k);
            int n = ops.isEmpty() ? 0 : r.nextInt(length + 1);
            int[] which = new int[n];
            Object[][] opArgs = new Object[n][];
            for (int i = 0; i < n; i++) {
                which[i] = r.nextInt(ops.size());
                opArgs[i] = args(a.ops.get(which[i]), r, r.nextInt(64));
            }
            List<String> seenA = observe(a, make, makeArgs, which, opArgs), seenB = observe(b, make, makeArgs, which, opArgs);
            if (!seenA.equals(seenB)) {
                System.out.println("DIFFERENCE in case " + k + ":");
                System.out.println("  make " + makes.get(make) + " " + shown(makeArgs));
                for (int i = 0; i < n; i++) System.out.println("  op   " + ops.get(which[i]) + " " + shown(opArgs[i]));
                List<String> steps = steps(make, which);
                for (int i = 0; i < Math.max(seenA.size(), seenB.size()); i++) {
                    String x = i < seenA.size() ? seenA.get(i) : "-", y = i < seenB.size() ? seenB.get(i) : "-";
                    System.out.println((x.equals(y) ? "    " : "  ≠ ") + steps.get(Math.min(i, steps.size() - 1)) + ": a " + x + (x.equals(y) ? "" : " | b " + y));
                }
                return 1;
            }
        }
        System.out.println("equal " + cases + " cases");
        return 0;
    }

    private List<String> steps(int make, int[] which) {
        List<String> out = new ArrayList<>();
        out.add(makes.get(make));
        for (int w : which) out.add(ops.get(w));
        out.addAll(observers);
        return out;
    }

    /** Make the object, apply the operations, observe: what each step returned or threw. */
    private List<String> observe(Version v, int make, Object[] makeArgs, int[] which, Object[][] opArgs) {
        List<String> seen = new ArrayList<>();
        Object self;
        try {
            Executable m = v.makes.get(make);
            self = m instanceof Constructor<?> c ? c.newInstance(copy(makeArgs)) : ((Method) m).invoke(null, copy(makeArgs));
            seen.add("made");
        } catch (InvocationTargetException e) {
            seen.add(thrown(e.getCause()));
            return seen;
        } catch (ReflectiveOperationException e) {
            throw new IllegalStateException(e);
        }
        for (int i = 0; i < which.length; i++) seen.add(call(v.ops.get(which[i]), self, opArgs[i]));
        for (Executable o : v.observers) seen.add(call(o, self, new Object[0]));
        return seen;
    }

    private String call(Executable e, Object self, Object[] args) {
        Method m = (Method) e;
        try {
            Object r = m.invoke(Modifier.isStatic(m.getModifiers()) ? null : self, copy(args));
            return m.getReturnType() == void.class ? "void" : render(r);
        } catch (InvocationTargetException x) {
            return thrown(x.getCause());
        } catch (IllegalAccessException x) {
            throw new IllegalStateException(x);
        }
    }

    private String thrown(Throwable t) {
        return "threw " + t.getClass().getName() + ": " + hide(String.valueOf(t.getMessage()));
    }

    /** A result: a value of the JDK by its value; an object of the program by its class name. */
    private String render(Object v) {
        if (v == null) return "null";
        Class<?> c = v.getClass();
        if (v instanceof String s) return "str " + hide(s);
        if (v instanceof Number || v instanceof Boolean || v instanceof Character) return c.getSimpleName() + " " + v;
        if (c.isArray() && c.getComponentType().isPrimitive()) return Harness.showArray(v);
        if (c.isEnum()) return "enum " + ((Enum<?>) v).name();
        if (c.getClassLoader() == null || c.getClassLoader() == ClassLoader.getPlatformClassLoader())
            return "jdk " + c.getName() + " " + hide(String.valueOf(v));
        return hideClassNames ? "obj" : "obj " + c.getName();
    }

    private String hide(String s) {
        return hideHash ? s.replaceAll("@[0-9a-f]+\\b", "@#") : s;
    }

    private static Object[] args(Executable e, SplittableRandom r, int k) {
        Class<?>[] ps = e.getParameterTypes();
        Object[] out = new Object[ps.length];
        for (int i = 0; i < ps.length; i++) {
            if (!Harness.supportedType(ps[i], false))
                throw new IllegalArgumentException(e.getName() + ": parameter of type " + ps[i].getName() + " the harness does not generate");
            out[i] = Harness.genArg(ps[i], r, k + i);
        }
        return out;
    }

    /** The arguments, with fresh copies of arrays (each version gets its own). */
    private static Object[] copy(Object[] args) {
        Object[] out = args.clone();
        for (int i = 0; i < out.length; i++) {
            Object a = out[i];
            if (a != null && a.getClass().isArray()) {
                int n = java.lang.reflect.Array.getLength(a);
                Object c = java.lang.reflect.Array.newInstance(a.getClass().getComponentType(), n);
                System.arraycopy(a, 0, c, 0, n);
                out[i] = c;
            }
        }
        return out;
    }

    private static String shown(Object[] args) {
        StringBuilder sb = new StringBuilder("(");
        for (int i = 0; i < args.length; i++) {
            if (i > 0) sb.append(", ");
            Object a = args[i];
            if (a == null) sb.append("null");
            else if (a instanceof String s) sb.append('"').append(s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", "\\n")).append('"');
            else if (a.getClass().isArray()) sb.append(Harness.showArray(a));
            else sb.append(a);
        }
        return sb.append(')').toString();
    }
}
