package jvm2lean;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.Deque;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

import jvm2lean.Ir.Ins;
import jvm2lean.Ir.MethodIr;
import jvm2lean.Ir.Op;

/**
 * Classifies every method and selects the program (the set of methods given a Lean definition).
 *
 * <ul>
 *   <li>MODELED: no unsupported instruction is reachable, in the method or in anything it calls.
 *   <li>PARTIAL: some reachable path hits an unsupported instruction, but the method can also
 *       terminate inside the model.  Theorems about it describe the supported paths only;
 *       the others end in {@code Outcome.unsupported}.
 *   <li>UNSUPPORTED: every path from the entry hits an unsupported instruction.
 *   <li>SKIPPED: not a transcribable static method (instance method, constructor, native, ...).
 * </ul>
 */
public final class Analysis {
    public enum Status { MODELED, PARTIAL, UNSUPPORTED, SKIPPED }

    public final Map<String, MethodIr> methods;
    public final Map<String, Status> status = new TreeMap<>();
    /** Reachable unsupported instructions of the method itself. */
    public final Map<String, List<Ins>> blockers = new TreeMap<>();
    /** Methods that get a Lean definition, in id order. */
    public final List<MethodIr> program = new ArrayList<>();

    public Analysis(Map<String, MethodIr> methods) {
        this(methods, null);
    }

    /** @param rootFilter if non-null, only subject methods whose key matches are selected as roots */
    public Analysis(Map<String, MethodIr> methods, java.util.regex.Pattern rootFilter) {
        this.methods = methods;
        for (MethodIr m : methods.values()) classifyLocal(m);
        // MODELED requires all transitive callees to be free of reachable unsupported instructions
        for (MethodIr m : methods.values()) {
            if (status.get(m.key()) != Status.MODELED) continue;
            for (String c : closure(m)) {
                if (!blockers.get(c).isEmpty()) {
                    status.put(m.key(), Status.PARTIAL);
                    break;
                }
            }
        }
        Set<String> selected = new TreeSet<>();
        for (MethodIr m : methods.values()) {
            Status s = status.get(m.key());
            if (m.fromJdk || (rootFilter != null && !rootFilter.matcher(m.key()).find())) continue;
            if (s == Status.MODELED || s == Status.PARTIAL) selected.addAll(closure(m, false));
        }
        int id = 0;
        for (String k : selected) {
            MethodIr m = methods.get(k);
            m.id = id++;
            program.add(m);
        }
    }

    private void classifyLocal(MethodIr m) {
        List<Ins> bl = new ArrayList<>();
        blockers.put(m.key(), bl);
        if (m.isNative) {
            status.put(m.key(), Status.MODELED);
            return;
        }
        if (m.skipReason != null || m.code.isEmpty()) {
            status.put(m.key(), Status.SKIPPED);
            if (!m.code.isEmpty()) {
                BitSet r = reachable(m);
                for (int i = r.nextSetBit(0); i >= 0; i = r.nextSetBit(i + 1)) {
                    if (m.code.get(i).op == Op.unsupported) bl.add(m.code.get(i));
                }
            }
            return;
        }
        BitSet r = reachable(m);
        boolean exit = false;
        for (int i = r.nextSetBit(0); i >= 0; i = r.nextSetBit(i + 1)) {
            Ins x = m.code.get(i);
            switch (x.op) {
                case unsupported: bl.add(x); break;
                case ireturn: case lreturn: case freturn: case dreturn: case areturn: case return_: case athrow:
                    exit = true;
                    break;
                default: break;
            }
        }
        status.put(m.key(), bl.isEmpty() ? Status.MODELED : exit ? Status.PARTIAL : Status.UNSUPPORTED);
    }

    /** Instruction indices reachable from the entry along modelled control flow. */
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
        }
        return seen;
    }

    /** The method and everything it can call (reachable call sites only), as keys. */
    public Set<String> closure(MethodIr m) {
        return closure(m, true);
    }

    /**
     * The method and everything it calls.  With {@code reachableOnly == false} call sites in dead
     * code count too: they still appear in the transcribed code and so need a method id.
     */
    public Set<String> closure(MethodIr m, boolean reachableOnly) {
        Set<String> seen = new LinkedHashSet<>();
        Deque<MethodIr> work = new ArrayDeque<>();
        work.push(m);
        while (!work.isEmpty()) {
            MethodIr x = work.pop();
            if (!seen.add(x.key())) continue;
            BitSet r = reachable(x);
            for (int i = 0; i < x.code.size(); i++) {
                if (reachableOnly && !r.get(i)) continue;
                Ins ins = x.code.get(i);
                if (ins.op == Op.invokestatic) {
                    MethodIr y = methods.get(ins.callee);
                    if (y != null) work.push(y);
                }
            }
        }
        return seen;
    }

    /** True if the method or one of its transitive callees can call itself or has a backward branch. */
    public boolean mayDiverge(MethodIr m) {
        for (String k : closure(m)) {
            MethodIr x = methods.get(k);
            for (int i = 0; i < x.code.size(); i++) {
                Ins ins = x.code.get(i);
                if (ins.isBranch() && ins.target <= i) return true;
                if (ins.isSwitch()) {
                    if (ins.target <= i) return true;
                    for (int t : ins.targets) if (t <= i) return true;
                }
                if (ins.op == Op.invokestatic && closureContains(ins.callee, x.key())) return true;
            }
        }
        return false;
    }

    private boolean closureContains(String from, String key) {
        MethodIr f = methods.get(from);
        return f != null && closure(f).contains(key);
    }

    public int idOf(String key) {
        MethodIr m = methods.get(key);
        if (m == null || m.id < 0) throw new IllegalStateException("no id for " + key);
        return m.id;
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
}
