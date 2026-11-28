package jvm2lean;

import java.util.ArrayList;
import java.util.List;

import jvm2lean.Classes.ClassInfo;

/**
 * The classes of bound method handles ({@code java.lang.invoke.BoundMethodHandle$Species_*}),
 * generated when the program is translated.
 *
 * <p>A method handle that carries values (a bound argument, the handles a combinator
 * combines) is an object of a class with one field per value, named by the kinds of the
 * values ({@code Species_LI}: a reference and an int).  The JDK's image has a few of these
 * classes; any other the JDK generates and defines when it is first needed
 * ({@code ClassSpecializer.Factory.generateConcreteSpeciesCodeFile}).  The model runs that
 * generator like any other code; what it cannot do is turn the bytes into a class.  So the
 * classes for the usual kinds of values are generated here, by the same generator of the same
 * JDK, and translated with the program; the model's {@code defineClass0} accepts the bytes the
 * program generates only if they are, byte for byte, those of one of these classes.  Asking
 * for any other species is reported as unsupported.
 */
final class Species {
    private Species() { }

    /**
     * The kinds of values for which a class is generated: every combination of up to three
     * values; four or five values of which at most one is not a reference; six to ten
     * references; four to six references and longs, four or five references and ints.
     * (L reference, I int, J long, F float, D double.)
     */
    static List<String> keys() {
        String kinds = "LIJFD";
        List<String> out = new ArrayList<>();
        for (char a : kinds.toCharArray()) {
            out.add("" + a);
            for (char b : kinds.toCharArray()) {
                out.add("" + a + b);
                for (char c : kinds.toCharArray()) out.add("" + a + b + c);
            }
        }
        for (int n = 4; n <= 5; n++) {
            out.add("L".repeat(n));
            for (int at = 0; at < n; at++) {
                for (char x : "IJFD".toCharArray()) out.add("L".repeat(at) + x + "L".repeat(n - 1 - at));
            }
        }
        for (int n = 6; n <= 10; n++) out.add("L".repeat(n));
        // references with longs (four to six values) or with ints (four or five): the handles
        // of the foreign memory API bind offsets and indexes
        for (int n = 4; n <= 6; n++) {
            for (int bits = 0; bits < (1 << n); bits++) {
                for (char x : (n <= 5 ? "JI" : "J").toCharArray()) {
                    StringBuilder key = new StringBuilder();
                    for (int k = 0; k < n; k++) key.append((bits >> k & 1) == 0 ? 'L' : x);
                    if (!out.contains(key.toString())) out.add(key.toString());
                }
            }
        }
        return out;
    }

    /**
     * The class file the JDK generates for the species with these kinds of values, and the
     * name of the class; null if the JDK's generator cannot be reached (the converter must be
     * started with --add-opens java.base/java.lang.invoke=ALL-UNNAMED).
     */
    static Object[] generate(String key) throws ReflectiveOperationException {
        Class<?> bmh = Class.forName("java.lang.invoke.BoundMethodHandle");
        java.lang.reflect.Field sf = bmh.getDeclaredField("SPECIALIZER");
        sf.setAccessible(true);
        Object specializer = sf.get(null);
        java.lang.reflect.Method newData = specializer.getClass().getDeclaredMethod("newSpeciesData", String.class);
        newData.setAccessible(true);
        Object data = newData.invoke(specializer, key);
        java.lang.reflect.Method derive = data.getClass().getDeclaredMethod("deriveClassName");
        derive.setAccessible(true);
        String className = (String) derive.invoke(data);
        Class<?> cs = Class.forName("java.lang.invoke.ClassSpecializer");
        java.lang.reflect.Method factoryOf = cs.getDeclaredMethod("factory");
        factoryOf.setAccessible(true);
        Object factory = factoryOf.invoke(specializer);
        java.lang.reflect.Method gen = Class.forName("java.lang.invoke.ClassSpecializer$Factory")
            .getDeclaredMethod("generateConcreteSpeciesCodeFile", String.class, Class.forName("java.lang.invoke.ClassSpecializer$SpeciesData"));
        gen.setAccessible(true);
        return new Object[] {className, gen.invoke(factory, className, data)};
    }

    /** The species classes that are not in the JDK's image, generated and added to {@code classes}. */
    static List<ClassInfo> generated(Classes classes, List<String> notes) {
        List<ClassInfo> out = new ArrayList<>();
        for (String key : keys()) {
            try {
                Object[] g = generate(key);
                String internal = ((String) g[0]).replace('.', '/');
                if (classes.get(internal) != null) continue;          // in the image
                ClassInfo c = classes.addRuntime((byte[]) g[1], true);
                c.module = "java.base";
                c.definePieces = Proxies.pieces((byte[]) g[1], internal);
                out.add(c);
            } catch (ReflectiveOperationException | RuntimeException e) {
                Throwable cause = e instanceof java.lang.reflect.InvocationTargetException ite ? ite.getCause() : e;
                String note = cause instanceof java.lang.reflect.InaccessibleObjectException
                    ? "the classes of bound method handles cannot be generated: start the converter with "
                      + "--add-opens java.base/java.lang.invoke=ALL-UNNAMED"
                    : "no class for the bound method handles of kind " + key + ": " + cause;
                notes.add(note);
                System.err.println("jvm2lean: " + note);
                if (cause instanceof java.lang.reflect.InaccessibleObjectException) break;
            }
        }
        return out;
    }
}
