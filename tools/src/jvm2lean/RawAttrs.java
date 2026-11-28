package jvm2lean;

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.TreeSet;

/**
 * The bytes of the attributes of a class file that the JVM hands to the library as they are:
 * the run-time visible annotations of the class, its fields, methods and record components
 * (RuntimeVisibleAnnotations, RuntimeVisibleParameterAnnotations, RuntimeVisibleTypeAnnotations,
 * AnnotationDefault), and the constant-pool entries those bytes refer to.
 *
 * <p>The keys are those of {@code JVM.Meta.rawAttr}: {@code class}, {@code field <n>},
 * {@code exec <n>} and {@code component <n>} (members numbered in class-file order), with the
 * suffixes {@code " type"} (type annotations), {@code " param"} (parameter annotations) and
 * {@code " default"} (the default value of an annotation's element).
 */
final class RawAttrs {
    final Map<String, byte[]> raw = new LinkedHashMap<>();
    /** Constant-pool indices the annotation structures refer to. */
    final TreeSet<Integer> refs = new TreeSet<>();

    private final byte[] b;
    private final String[] utf8;

    private int u1(int p) {
        return b[p] & 0xFF;
    }

    private int u2(int p) {
        return ((b[p] & 0xFF) << 8) | (b[p + 1] & 0xFF);
    }

    private int u4(int p) {
        return (u2(p) << 16) | u2(p + 2);
    }

    RawAttrs(byte[] classFile) {
        this.b = classFile;
        int count = u2(8);
        utf8 = new String[count];
        int p = 10;
        for (int i = 1; i < count; i++) {
            int tag = u1(p);
            switch (tag) {
                case 1 -> {
                    int len = u2(p + 1);
                    utf8[i] = new String(b, p + 3, len, java.nio.charset.StandardCharsets.UTF_8);
                    p += 3 + len;
                }
                case 3, 4, 9, 10, 11, 12, 17, 18 -> p += 5;
                case 5, 6 -> {
                    p += 9;
                    i++;
                }
                case 7, 8, 16, 19, 20 -> p += 3;
                case 15 -> p += 4;
                default -> throw new IllegalStateException("constant pool tag " + tag);
            }
        }
        p += 6;                                  // access flags, this class, super class
        p += 2 + 2 * u2(p);                      // interfaces
        for (String kind : new String[] {"field", "exec"}) {
            int n = u2(p);
            p += 2;
            for (int i = 0; i < n; i++) {
                p += 6;                          // access flags, name, descriptor
                p = attributes(p, kind + " " + i);
            }
        }
        attributes(p, "class");
    }

    /** The attributes that start at {@code p} (their count first), of the thing called {@code what}; the position after them. */
    private int attributes(int p, String what) {
        int n = u2(p);
        p += 2;
        for (int i = 0; i < n; i++) {
            String name = utf8[u2(p)];
            int len = u4(p + 2);
            int body = p + 6;
            switch (name == null ? "" : name) {
                case "RuntimeVisibleAnnotations" -> {
                    raw.put(what, java.util.Arrays.copyOfRange(b, body, body + len));
                    int q = body + 2;
                    for (int k = u2(body); k > 0; k--) q = annotation(q);
                }
                case "RuntimeVisibleParameterAnnotations" -> {
                    raw.put(what + " param", java.util.Arrays.copyOfRange(b, body, body + len));
                    int q = body + 1;
                    for (int k = u1(body); k > 0; k--) {
                        int m = u2(q);
                        q += 2;
                        for (; m > 0; m--) q = annotation(q);
                    }
                }
                case "RuntimeVisibleTypeAnnotations" -> {
                    raw.put(what + " type", java.util.Arrays.copyOfRange(b, body, body + len));
                    int q = body + 2;
                    for (int k = u2(body); k > 0; k--) q = typeAnnotation(q);
                }
                case "AnnotationDefault" -> {
                    raw.put(what + " default", java.util.Arrays.copyOfRange(b, body, body + len));
                    elementValue(body);
                }
                case "Record" -> {
                    if (what.equals("class")) {
                        int q = body + 2;
                        for (int k = 0, m = u2(body); k < m; k++) {
                            q += 4;              // name, descriptor
                            q = attributes(q, "component " + k);
                        }
                    }
                }
                default -> { }
            }
            p = body + len;
        }
        return p;
    }

    private int annotation(int p) {
        refs.add(u2(p));
        int pairs = u2(p + 2);
        p += 4;
        for (; pairs > 0; pairs--) {
            refs.add(u2(p));
            p = elementValue(p + 2);
        }
        return p;
    }

    private int elementValue(int p) {
        int tag = u1(p);
        p++;
        switch (tag) {
            case 'B', 'C', 'D', 'F', 'I', 'J', 'S', 'Z', 's', 'c' -> {
                refs.add(u2(p));
                return p + 2;
            }
            case 'e' -> {
                refs.add(u2(p));
                refs.add(u2(p + 2));
                return p + 4;
            }
            case '@' -> {
                return annotation(p);
            }
            case '[' -> {
                int n = u2(p);
                p += 2;
                for (; n > 0; n--) p = elementValue(p);
                return p;
            }
            default -> throw new IllegalStateException("element_value tag " + tag);
        }
    }

    private int typeAnnotation(int p) {
        int target = u1(p);
        p++;
        switch (target) {
            case 0x00, 0x01, 0x16 -> p += 1;
            case 0x10, 0x17, 0x42, 0x43, 0x44, 0x45, 0x46 -> p += 2;
            case 0x11, 0x12 -> p += 2;
            case 0x13, 0x14, 0x15 -> { }
            case 0x40, 0x41 -> p += 2 + 6 * u2(p);
            case 0x47, 0x48, 0x49, 0x4A, 0x4B -> p += 3;
            default -> throw new IllegalStateException("type annotation target " + target);
        }
        p += 1 + 2 * u1(p);                      // type path
        return annotation(p);
    }
}
