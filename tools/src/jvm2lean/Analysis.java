package jvm2lean;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import jvm2lean.Classes.ClassInfo;
import jvm2lean.Classes.MethodInfo;
import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;
import jvm2lean.Ir.Op;

/**
 * Numbers the methods and classes of the program and classifies every method.
 *
 * <ul>
 *   <li>MODELED: no unsupported instruction is reachable, in the method or in anything it can
 *       reach (callees, every method a virtual call can select, static initialisers).
 *   <li>PARTIAL: some reachable path hits something unsupported, but the method can also
 *       terminate inside the model.  Theorems about it describe the supported paths only;
 *       the others end in {@code Outcome.unsupported}.
 *   <li>UNSUPPORTED: every path from the entry hits an unsupported instruction.
 *   <li>SKIPPED: the method has no definition in the program (abstract, or a library method
 *       left out by the size limit).
 * </ul>
 *
 * <p>The classification is static and conservative; what a particular run does is decided
 * by the model itself.
 */
public final class Analysis implements Ir.Ids {
    public enum Status { MODELED, PARTIAL, UNSUPPORTED, SKIPPED }

    public final Transcriber t;
    public final Map<String, MethodIr> methods;
    public final Map<String, Status> status = new TreeMap<>();
    /** Reachable unsupported instructions of the method itself. */
    public final Map<String, List<Ins>> blockers = new TreeMap<>();
    /** Every method with an id, in id order. */
    public final List<MethodIr> program = new ArrayList<>();
    /** Class names in id order. */
    public final List<String> classOrder = new ArrayList<>();
    private final Map<String, Integer> classIds = new HashMap<>();
    /** resolved method key -> keys of the methods it can select. */
    private final Map<String, Set<String>> selections = new HashMap<>();
    private final Map<String, Set<String>> succMemo = new HashMap<>();
    /** Methods whose own code (not callees) cannot reach anything unsupported. */
    private final Set<String> clean = new HashSet<>();

    public Analysis(Transcriber t) {
        this(t, null);
    }

    /**
     * @param registry a file that fixes the ids of methods and classes seen in earlier runs (new
     *     ones are appended and the file is rewritten), or null to number everything afresh.
     *     Stable ids keep generated Lean files that did not change byte-identical, so their
     *     proofs need not be checked again.
     */
    public Analysis(Transcriber t, java.nio.file.Path registry) {
        this(t, registry, true);
    }

    /** @param update whether new ids are written back to the registry */
    public Analysis(Transcriber t, java.nio.file.Path registry, boolean update) {
        this.t = t;
        this.methods = t.methods;
        Map<String, Integer> oldC = new HashMap<>();
        Map<String, Integer> oldM = new HashMap<>();
        int nextC = 0;
        int nextM = 0;
        try {
            if (registry != null && java.nio.file.Files.exists(registry)) {
                for (String line : java.nio.file.Files.readAllLines(registry)) {
                    if (line.startsWith("#") || line.isBlank()) continue;
                    String[] f = line.split("\t");
                    int id = Integer.parseInt(f[2]);
                    if (f[0].equals("C")) {
                        oldC.put(f[1], id);
                        nextC = Math.max(nextC, id + 1);
                    } else {
                        oldM.put(f[1], id);
                        nextM = Math.max(nextM, id + 1);
                    }
                }
            }
        } catch (java.io.IOException e) {
            throw new java.io.UncheckedIOException(e);
        }
        List<String> classes = new ArrayList<>(Classes.WELL_KNOWN);
        for (String c : t.programClasses) if (!Classes.WELL_KNOWN.contains(c)) classes.add(c);
        if (oldC.isEmpty()) nextC = 0;
        for (String c : classes) {
            Integer id = oldC.get(c);
            if (id == null) {
                id = nextC++;
                oldC.put(c, id);
            }
            classIds.put(c, id);
        }
        for (int i = 0; i < nextC; i++) classOrder.add(null);
        for (String c : classes) classOrder.set(classIds.get(c), c);
        for (MethodIr m : methods.values()) {
            Integer id = oldM.get(m.key());
            if (id == null) {
                id = nextM++;
                oldM.put(m.key(), id);
            }
            m.id = id;
        }
        for (int i = 0; i < nextM; i++) program.add(null);
        for (MethodIr m : methods.values()) program.set(m.id, m);
        if (registry != null && update) {
            StringBuilder sb = new StringBuilder("# jvm2lean id registry: ids are never reused, new methods and classes are appended.\n");
            new TreeMap<>(oldC).forEach((k, v) -> sb.append("C\t").append(k).append('\t').append(v).append('\n'));
            new TreeMap<>(oldM).forEach((k, v) -> sb.append("M\t").append(k).append('\t').append(v).append('\n'));
            try {
                java.nio.file.Files.createDirectories(registry.getParent());
                java.nio.file.Files.writeString(registry, sb.toString());
            } catch (java.io.IOException e) {
                throw new java.io.UncheckedIOException(e);
            }
        }
        for (Map<String, String> vt : t.vtables.values()) {
            for (Map.Entry<String, String> e : vt.entrySet()) {
                selections.computeIfAbsent(e.getKey(), k -> new TreeSet<>()).add(e.getValue());
            }
        }
        for (MethodIr m : methods.values()) classifyLocal(m);
        // MODELED: greatest set of locally clean methods closed under successors
        Set<String> good = new HashSet<>();
        for (MethodIr m : methods.values()) if (status.get(m.key()) == Status.MODELED) good.add(m.key());
        boolean changed = true;
        while (changed) {
            changed = false;
            for (String k : new ArrayList<>(good)) {
                for (String s : successors(methods.get(k))) {
                    if (!good.contains(s)) {
                        good.remove(k);
                        changed = true;
                        break;
                    }
                }
            }
        }
        for (MethodIr m : methods.values()) {
            if (status.get(m.key()) == Status.MODELED) {
                clean.add(m.key());
                if (!good.contains(m.key())) status.put(m.key(), Status.PARTIAL);
            }
        }
    }

    @Override
    public int method(String key) {
        MethodIr m = methods.get(key);
        if (m == null || m.id < 0) throw new IllegalStateException("no id for " + key);
        return m.id;
    }

    @Override
    public int cls(String internalName) {
        Integer i = classIds.get(internalName);
        if (i == null) throw new IllegalStateException("no id for class " + internalName);
        return i;
    }

    public int idOf(String key) {
        return method(key);
    }

    private void classifyLocal(MethodIr m) {
        List<Ins> bl = new ArrayList<>();
        blockers.put(m.key(), bl);
        if (!m.inProgram) {
            status.put(m.key(), Status.SKIPPED);
            return;
        }
        if (m.isNative) {
            status.put(m.key(), m.isModelled ? Status.MODELED : Status.UNSUPPORTED);
            if (!m.isModelled) bl.add(Ins.unsupported("native method " + m.key(), "call:native"));
            return;
        }
        BitSet r = reachable(m);
        boolean exit = false;
        for (int i = r.nextSetBit(0); i >= 0; i = r.nextSetBit(i + 1)) {
            Ins x = m.code.get(i);
            if (x.op == Op.unsupported) bl.add(x);
            else if (x.isReturn() || x.op == Op.athrow) exit = true;
        }
        status.put(m.key(), bl.isEmpty() ? Status.MODELED : exit ? Status.PARTIAL : Status.UNSUPPORTED);
    }

    /** Instruction indices reachable from the entry, through branches and exception handlers. */
    public static BitSet reachable(MethodIr m) {
        BitSet seen = new BitSet();
        Deque<Integer> work = new ArrayDeque<>();
        work.push(0);
        while (!work.isEmpty()) {
            int i = work.pop();
            if (i < 0 || i >= m.code.size() || seen.get(i)) continue;
            seen.set(i);
            Ins x = m.code.get(i);
            if (x.isBranch()) work.push(x.target);
            if (x.isSwitch()) {
                work.push(x.target);
                for (int t : x.targets) work.push(t);
            }
            if (!x.endsFlow()) work.push(i + 1);
            if (x.mayThrow()) for (Ir.HandlerIr h : m.covering(i)) work.push(h.target());
        }
        return seen;
    }

    /** Keys of the static initialisers that initialising class {@code cn} can run. */
    private void initMethods(String cn, Set<String> out, Set<String> seen) {
        if (!seen.add(cn)) return;
        ClassInfo c = t.classes.get(cn);
        if (c == null) return;
        String cl = t.clinitKey(c);
        if (cl != null) out.add(cl);
        for (String s : c.initFirst()) initMethods(s, out, seen);
    }

    /** Methods that running {@code m} can directly start (reachable instructions only). */
    public Set<String> successors(MethodIr m) {
        Set<String> memo = succMemo.get(m.key());
        if (memo != null) return memo;
        Set<String> out = new LinkedHashSet<>();
        Set<String> initSeen = new HashSet<>();
        BitSet r = reachable(m);
        for (int i = r.nextSetBit(0); i >= 0; i = r.nextSetBit(i + 1)) {
            Ins x = m.code.get(i);
            switch (x.op) {
                case invokestatic:
                    out.add(x.callee);
                    initMethods(x.cls, out, initSeen);
                    break;
                case invokespecial:
                    out.add(x.callee);
                    break;
                case invokevirtual: case invokeinterface:
                    out.addAll(selections.getOrDefault(x.callee, Set.of()));
                    break;
                case getstatic: case putstatic: case new_:
                    initMethods(x.cls, out, initSeen);
                    break;
                default:
                    break;
            }
        }
        succMemo.put(m.key(), out);
        return out;
    }

    /** The method and everything it can reach, as keys. */
    public Set<String> closure(MethodIr m) {
        Set<String> seen = new LinkedHashSet<>();
        Deque<MethodIr> work = new ArrayDeque<>();
        work.push(m);
        while (!work.isEmpty()) {
            MethodIr x = work.pop();
            if (!seen.add(x.key())) continue;
            for (String s : successors(x)) {
                MethodIr y = methods.get(s);
                if (y != null && !seen.contains(s)) work.push(y);
            }
        }
        return seen;
    }

    private static boolean hasLoop(MethodIr x) {
        for (int i = 0; i < x.code.size(); i++) {
            Ins ins = x.code.get(i);
            if (ins.isBranch() && ins.target <= i) return true;
            if (ins.isSwitch()) {
                if (ins.target <= i) return true;
                for (int t : ins.targets) if (t <= i) return true;
            }
        }
        for (Ir.HandlerIr h : x.handlers) if (h.target() <= h.start()) return true;
        return false;
    }

    private final Map<String, Boolean> divergeMemo = new HashMap<>();

    /** True if the method, or something it can reach, has a backward branch or lies on a call cycle. */
    public boolean mayDiverge(MethodIr m) {
        return divergeMemo.computeIfAbsent(m.key(), k0 -> {
            Set<String> cl = closure(m);
            for (String k : cl) if (hasLoop(methods.get(k))) return true;
            // the call graph restricted to the closure is acyclic iff repeatedly removing
            // methods without remaining callees removes everything
            Map<String, Integer> out = new HashMap<>();
            Map<String, List<String>> preds = new HashMap<>();
            Deque<String> ready = new ArrayDeque<>();
            for (String k : cl) {
                int n = 0;
                for (String s : successors(methods.get(k))) {
                    if (cl.contains(s)) {
                        n++;
                        preds.computeIfAbsent(s, x -> new ArrayList<>()).add(k);
                    }
                }
                out.put(k, n);
                if (n == 0) ready.add(k);
            }
            int removed = 0;
            while (!ready.isEmpty()) {
                String k = ready.poll();
                removed++;
                for (String p : preds.getOrDefault(k, List.of())) {
                    if (out.merge(p, -1, Integer::sum) == 0) ready.add(p);
                }
            }
            return removed != cl.size();
        });
    }

    /** Census of reachable unsupported instructions by category: category -> [instructions, methods]. */
    public Map<String, int[]> census(boolean subjectOnly) {
        Map<String, int[]> out = new LinkedHashMap<>();
        for (MethodIr m : methods.values()) {
            if (subjectOnly && m.fromJdk) continue;
            Set<String> cats = new TreeSet<>();
            for (Ins x : blockers.get(m.key())) {
                out.computeIfAbsent(x.category, k -> new int[2])[0]++;
                cats.add(x.category);
            }
            for (String c : cats) out.get(c)[1]++;
        }
        return out;
    }

    /** True if the method's own code cannot reach an unsupported instruction (its callees may). */
    public boolean locallyClean(MethodIr m) {
        return clean.contains(m.key());
    }
}
