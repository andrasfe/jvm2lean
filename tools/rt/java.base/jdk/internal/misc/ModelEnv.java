package jdk.internal.misc;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * Questions to the model's environment, for native methods of the JDK that hand a program
 * something of the system's as Java objects: the JVM's account of itself
 * (java.lang.management) and the user's preferences (java.util.prefs on macOS).  This class is
 * part of a translated program that uses them; it is compiled into the package
 * {@code jdk.internal.misc} of the JDK the program is translated with (scripts/build_tools.sh)
 * and exists only in the model.  The native methods it stands in for are replaced by calls of
 * its methods (tools/.../Boot.java: PATCHES); its own native methods are the model's
 * (JVM/Native.lean): they ask {@code JVM.Env}, about which nothing is assumed.
 */
public final class ModelEnv {
    private ModelEnv() { }

    // (a class with static state has a moment of initialisation: the machine with threads takes
    // over the natives of an initialised class)
    private static final int MODEL = 1;

    /** The environment's number for a question of this kind about this number. */
    public static native long ask(String what, long about);

    /** The environment's text for a question of this kind about this text; null: it has none. */
    public static native String text(String what, String about);

    /** The run is outside the model: what the environment says here the model cannot follow. */
    public static native void outside(String why);

    /** A text of the environment's that is a list: its parts (separated by U+0000). */
    public static String[] list(String what, String about) {
        String s = text(what, about);
        if (s == null || s.isEmpty()) return new String[0];
        return s.split("\u0000", -1);
    }

    /** Yes or no. */
    public static boolean flag(String what, long about) {
        return (ask(what, about) & 1) == 0;
    }

    // ---- java.lang.management ----------------------------------------------------------

    /**
     * {@code MemoryImpl.getMemoryUsage0(heap)}: init, used, committed, max of a
     * {@code MemoryUsage} — the JVM's numbers, of which the constructor requires that
     * used <= committed, and committed <= max unless max is undefined (-1); init may be
     * undefined too.
     */
    public static long[] memoryUsage(boolean heap) {
        return usage(heap ? "heap memory" : "memory outside the heap");
    }

    /** The same four numbers for something else that has a usage (a memory pool). */
    public static long[] usage(String what) {
        long room = Long.MAX_VALUE >>> 2;
        long used = ask(what + " used", 0) & room;
        long committed = used + (ask(what + " committed and not used", 0) & room);
        long more = ask(what + " that can still be committed", 0);
        long max = more < 0 ? -1 : committed + (more & room);
        long init = ask(what + " at the start", 0);
        return new long[] {init < 0 ? -1 : init & room, used, committed, max};
    }

    /** {@code VMManagementImpl.getVmArguments0()}: the arguments the JVM was started with. */
    public static String[] vmArguments() {
        return list("arguments of the JVM", "");
    }

    // ---- java.util.prefs (macOS: the system's preferences, CFPreferences) -----------------
    //
    // A file of preferences (an application's name, for a user and a host) is a dictionary of
    // nodes by path ("/a/b/"); a node is a dictionary of keys with their values and of the names
    // of its children (with "/" at the end).  It is the environment's until the program changes
    // it: a node the program has not looked at is asked for once, and from then on the model
    // has it.

    /** The nodes the model has, by file and path; a null value: the node is not there. */
    private static final Map<String, LinkedHashMap<String, String>> NODES = new HashMap<>();

    private static String file(String name, long user, long host) {
        return name + "\u0000" + user + "\u0000" + host;
    }

    /** The node as it is now; null: there is none. */
    private static LinkedHashMap<String, String> node(String path, String name, long user, long host) {
        String id = file(name, user, host) + "\u0000" + path;
        if (NODES.containsKey(id)) return NODES.get(id);
        // (the environment's node: its entries, each a key, U+0001 and the value — a child has
        // "/" at the end of its name and no value; null: no such node)
        String s = text("preferences node", id);
        LinkedHashMap<String, String> node = null;
        if (s != null) {
            node = new LinkedHashMap<>();
            for (String entry : s.isEmpty() ? new String[0] : s.split("\u0000", -1)) {
                int at = entry.indexOf('\u0001');
                if (at < 0) node.put(entry, "");
                else node.put(entry.substring(0, at), entry.substring(at + 1));
            }
        }
        NODES.put(id, node);
        return node;
    }

    private static void set(String path, String name, long user, long host, LinkedHashMap<String, String> node) {
        NODES.put(file(name, user, host) + "\u0000" + path, node);
    }

    /** The node is made if it is not there: was it made? */
    public static boolean addNode(String path, String name, long user, long host) {
        if (node(path, name, user, host) != null) return false;
        set(path, name, user, host, new LinkedHashMap<>());
        return true;
    }

    public static void removeNode(String path, String name, long user, long host) {
        node(path, name, user, host);
        set(path, name, user, host, null);
    }

    /** The child's name is entered in the node (which is made if it is not there): was it entered? */
    public static boolean addChildToNode(String path, String child, String name, long user, long host) {
        LinkedHashMap<String, String> node = node(path, name, user, host);
        if (node == null) {
            node = new LinkedHashMap<>();
            set(path, name, user, host, node);
        }
        if (node.containsKey(child)) return false;
        node.put(child, "");
        return true;
    }

    public static void removeChildFromNode(String path, String child, String name, long user, long host) {
        LinkedHashMap<String, String> node = node(path, name, user, host);
        if (node != null) node.remove(child);
    }

    public static void addKeyToNode(String path, String key, String value, String name, long user, long host) {
        LinkedHashMap<String, String> node = node(path, name, user, host);
        if (node == null) {
            node = new LinkedHashMap<>();
            set(path, name, user, host, node);
        }
        node.put(key, value);
    }

    public static void removeKeyFromNode(String path, String key, String name, long user, long host) {
        LinkedHashMap<String, String> node = node(path, name, user, host);
        if (node != null) node.remove(key);
    }

    public static String getKeyFromNode(String path, String key, String name, long user, long host) {
        LinkedHashMap<String, String> node = node(path, name, user, host);
        // (a child's entry is no value)
        return node == null || key.endsWith("/") ? null : node.get(key);
    }

    private static String[] entries(String path, String name, long user, long host, boolean children) {
        LinkedHashMap<String, String> node = node(path, name, user, host);
        List<String> out = new ArrayList<>();
        if (node != null) {
            for (String k : node.keySet()) {
                if (k.endsWith("/") == children) out.add(children ? k.substring(0, k.length() - 1) : k);
            }
        }
        return out.toArray(new String[0]);
    }

    public static String[] getChildrenForNode(String path, String name, long user, long host) {
        return entries(path, name, user, host, true);
    }

    public static String[] getKeysForNode(String path, String name, long user, long host) {
        return entries(path, name, user, host, false);
    }

    /** Whether the system took the changes: its answer. */
    public static boolean synchronize(String name, long user, long host) {
        return flag("preferences synchronized", user * 4 + host);
    }

    // (the system's names for "this user", "any user", "this host", "any host": addresses of
    // constants, of which a program sees nothing but that they differ)
    public static long currentUser() { return 1; }
    public static long anyUser() { return 2; }
    public static long currentHost() { return 3; }
    public static long anyHost() { return 4; }
}
