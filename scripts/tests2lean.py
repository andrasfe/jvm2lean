#!/usr/bin/env python3
"""Turn the subject's own unit-test assertions into Lean theorems.

Evidence-derived, no judgement involved: an assertion such as

    Assertions.assertEquals(3, GCD.gcd(9, 6));          // GCDTest.java:40

states an expected behaviour.  For every assertion of a simple literal form on a
transcribed method, this script emits a theorem saying that the Lean model, run on the
method's bytecode, produces exactly that outcome when called in the empty heap, in every
environment; the proof is evaluation by the Lean kernel (`kernel_rfl`, no native code).
Each theorem cites its test line.

Recognised forms (arguments must be integer/char/boolean literals, `Integer.MAX_VALUE`
style constants, simple constant arithmetic, or `new int[] {...}`):

    assertEquals(<literal>, C.m(args))        assertTrue(C.m(args))
    assertThrows(X.class, () -> C.m(args))    assertFalse(C.m(args))

Assertions are pre-checked with the compiled interpreter; one the model does NOT satisfy
is never silently dropped: it is reported as a disagreement and the script exits 1.

Usage: scripts/tests2lean.py <subject-dir> <manifest.json> <jvmrun> <out.lean> <out.json>
"""
import json
import os
import re
import subprocess
import sys

CONSTS = {
    "Integer.MAX_VALUE": 2**31 - 1, "Integer.MIN_VALUE": -2**31,
    "Long.MAX_VALUE": 2**63 - 1, "Long.MIN_VALUE": -2**63,
    "Short.MAX_VALUE": 32767, "Short.MIN_VALUE": -32768,
    "Byte.MAX_VALUE": 127, "Byte.MIN_VALUE": -128,
    "Character.MAX_VALUE": 65535, "Character.MIN_VALUE": 0,
}
INTLIKE = {"int", "boolean", "byte", "short", "char"}
ARRAYS = {"int[]": ("int", 32), "long[]": (None, 64), "boolean[]": ("bool", 32), "byte[]": ("byte", 32),
          "short[]": ("short", 32), "char[]": ("char", 32)}
FUEL = 100000000
KERNEL_FUEL = 2000        # longer runs are checked by the compiled interpreter only (the kernel keeps
                          # every intermediate state of an evaluation: memory grows with the run)
KERNEL_STEPS = 3000       # ... and so are runs of more instructions than this (the fuel bounds the
                          # depth of a run; a method that calls itself twice gets far in little depth)
PER_MODULE = 12           # theorems per generated Lean module, at most
MODULE_STEPS = 4000       # instructions the theorems of one module replay together, at most
                          # (about 2 GB for loading the program, plus 150 kB per instruction)


def split_args(s):
    """Split a Java argument list at top-level commas."""
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth -= 1
        if ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def scalar(text):
    """Value of a constant Java expression of integral type, or None. Returns (value, is_long)."""
    t = text.strip()
    if t in ("true", "false"):
        return (1 if t == "true" else 0, False)
    m = re.fullmatch(r"'(\\?.)'", t)
    if m:
        c = m.group(1)
        esc = {"\\n": "\n", "\\t": "\t", "\\0": "\0", "\\\\": "\\", "\\'": "'"}
        c = esc.get(c, c)
        return (ord(c), False) if len(c) == 1 else None
    is_long = False
    expr = t
    for k, v in CONSTS.items():
        if k in expr:
            is_long = is_long or k.startswith("Long")
            expr = expr.replace(k, str(v))
    if re.search(r"\d[lL]\b", expr):
        is_long = True
        expr = re.sub(r"(\d)[lL]\b", r"\1", expr)
    expr = expr.replace("_", "")
    if not re.fullmatch(r"[-+*() \d]+", expr) or not re.search(r"\d", expr):
        return None
    if re.search(r"(?<![\d)])0\d", expr):      # octal literals: not handled
        return None
    try:
        v = eval(expr, {"__builtins__": {}})   # digits, + - * and parentheses only
    except Exception:
        return None
    return (v, is_long)


def array_literal(text):
    m = re.fullmatch(r"new\s+(int|long|byte|short|char|boolean)\s*\[\s*\]\s*\{(.*)\}", text.strip(), re.S)
    if not m:
        return None
    vals = []
    for a in split_args(m.group(2)):
        s = scalar(a)
        if s is None:
            return None
        vals.append(s[0])
    return (m.group(1) + "[]", vals)


def fits(v, bits):
    return -(2 ** (bits - 1)) <= v < 2 ** (bits - 1)


def bind(params, args):
    """Match Java argument texts to a parameter list. Returns a list of typed values or None."""
    out = []
    if len(params) == 1 and params[0] in ARRAYS and not (len(args) == 1 and (array_literal(args[0]) or args[0] == "null")):
        # varargs call: m(1, 2, 3) for m(int... xs)
        vals = []
        for a in args:
            s = scalar(a)
            if s is None or s[1] and params[0] != "long[]":
                return None
            vals.append(s[0])
        bits = ARRAYS[params[0]][1]
        if not all(fits(v, bits) for v in vals):
            return None
        return [(params[0], vals)]
    if len(params) != len(args):
        return None
    for p, a in zip(params, args):
        if p in ARRAYS:
            if a == "null":
                out.append((p, None))
                continue
            al = array_literal(a)
            if al is None or al[0] != p or not all(fits(v, ARRAYS[p][1]) for v in al[1]):
                return None
            out.append((p, al[1]))
        elif p in INTLIKE or p == "long":
            s = scalar(a)
            if s is None:
                return None
            v, is_long = s
            if p != "long" and (is_long or not fits(v, 32)):
                return None
            if p == "long" and not fits(v, 64):
                return None
            out.append((p, v))
        else:
            return None
    return out


def lit(v, bits):
    return f"{v}#{bits}" if v >= 0 else f"(-{-v}#{bits})"


def lean_args(bound):
    """Lean terms for the argument list and the initial heap."""
    heap, vals = [], []
    for p, v in bound:
        if p in ARRAYS:
            if v is None:
                vals.append("Value.ref Ref.null")
                continue
            kind, bits = ARRAYS[p]
            elems = ", ".join(lit(x, bits) for x in v)
            obj = f"HeapObj.larr false #[{elems}]" if kind is None else f"HeapObj.iarr ElemKind.{kind} #[{elems}]"
            vals.append(f"Value.ref (Ref.addr {len(heap)})")
            heap.append(obj)
        elif p == "long":
            vals.append(f"Value.long {lit(v, 64)}")
        else:
            vals.append(f"Value.int {lit(v, 32)}")
    return "[" + ", ".join(vals) + "]", ("{ objs := #[" + ", ".join(heap) + "] }" if heap else "{}")


def case_lines(bound):
    out = []
    for p, v in bound:
        if p in ARRAYS:
            if v is None:
                out.append("null")
            elif p == "long[]":
                out.append("larr %d %s" % (len(v), " ".join(map(str, v))))
            else:
                out.append("iarr %s %d %s" % (ARRAYS[p][0], len(v), " ".join(map(str, v))))
        elif p == "long":
            out.append(f"long {v}")
        else:
            out.append(f"int {v}")
    return out


PATTERNS = [
    ("equals", re.compile(r"assertEquals\(\s*(.+?)\s*,\s*([A-Z]\w*)\.(\w+)\((.*)\)\s*\)\s*;")),
    ("true", re.compile(r"assertTrue\(\s*([A-Z]\w*)\.(\w+)\((.*)\)\s*\)\s*;")),
    ("false", re.compile(r"assertFalse\(\s*([A-Z]\w*)\.(\w+)\((.*)\)\s*\)\s*;")),
    ("throws", re.compile(r"assertThrows\(\s*([\w.]+)\.class\s*,\s*\(\)\s*->\s*([A-Z]\w*)\.(\w+)\((.*)\)\s*\)\s*;")),
]
EXN = {
    "ArithmeticException": "java/lang/ArithmeticException",
    "IllegalArgumentException": "java/lang/IllegalArgumentException",
    "IllegalStateException": "java/lang/IllegalStateException",
    "NullPointerException": "java/lang/NullPointerException",
    "IndexOutOfBoundsException": "java/lang/IndexOutOfBoundsException",
    "ArrayIndexOutOfBoundsException": "java/lang/ArrayIndexOutOfBoundsException",
    "NegativeArraySizeException": "java/lang/NegativeArraySizeException",
    "UnsupportedOperationException": "java/lang/UnsupportedOperationException",
    "NumberFormatException": "java/lang/NumberFormatException",
    "RuntimeException": "java/lang/RuntimeException",
}


def main():
    subj, manifest_path, jvmrun, out_lean, out_json = sys.argv[1:6]
    manifest = json.load(open(manifest_path))
    by_class = {}
    for m in manifest["methods"]:
        if "id" in m and m["origin"] == "subject":
            by_class.setdefault(m["owner"], []).append(m)
    test_root = os.path.join(subj, "src", "test", "java")
    found = []
    for dirpath, _, files in sorted(os.walk(test_root)):
        for fn in sorted(files):
            if not fn.endswith(".java"):
                continue
            path = os.path.join(dirpath, fn)
            rel = os.path.relpath(path, subj)
            pkg = os.path.relpath(dirpath, test_root).replace(os.sep, "/")
            for ln, line in enumerate(open(path, encoding="utf-8").read().split("\n"), 1):
                for kind, pat in PATTERNS:
                    m = pat.search(line)
                    if not m:
                        continue
                    if kind == "equals":
                        exp_text, cls, meth, argtext = m.groups()
                    elif kind == "throws":
                        exp_text, cls, meth, argtext = m.groups()
                    else:
                        cls, meth, argtext = m.groups()
                        exp_text = None
                    owner = f"{pkg}/{cls}"
                    cands = [x for x in by_class.get(owner, []) if x["name"] == meth]
                    if not cands:
                        continue
                    args = split_args(argtext)
                    hits = []
                    for c in cands:
                        ps, ret = c["sig"].split("->")
                        params = [p for p in ps.split(",") if p]
                        b = bind(params, args)
                        if b is not None:
                            hits.append((c, b, ret))
                    if len(hits) != 1:
                        continue
                    c, bound, ret = hits[0]
                    if kind == "equals":
                        s = scalar(exp_text)
                        if s is None or ret not in INTLIKE | {"long"}:
                            continue
                        expect = ("long" if ret == "long" else "int", s[0])
                        if not fits(s[0], 64 if ret == "long" else 32):
                            continue
                    elif kind in ("true", "false"):
                        if ret != "boolean":
                            continue
                        expect = ("int", 1 if kind == "true" else 0)
                    else:
                        short = exp_text.split(".")[-1]
                        if short not in EXN:
                            continue
                        expect = ("threw", EXN[short])
                    found.append({"file": rel, "line": ln, "quote": line.strip(), "method": c["key"],
                                  "id": c["id"], "cls": c["class"], "lean": c["lean"], "bound": bound,
                                  "expect": expect})
                    break

    # pre-check with the compiled interpreter: in the empty heap (JVMRUN_NOBOOT), first with the
    # fuel the kernel will be given, then with plenty
    work = os.path.dirname(out_json)
    os.makedirs(work, exist_ok=True)
    ir = os.path.join(os.path.dirname(manifest_path), "program.ir")

    def interpret(fuel, tag, extra=""):
        cases = os.path.join(work, f"tests.{tag}.cases")
        with open(cases, "w") as f:
            for i, a in enumerate(found):
                f.write(f"case t{i} {a['cls']} {a['id']} {fuel}\n")
                for l in case_lines(a["bound"]):
                    f.write(l + "\n")
        r = subprocess.run(["bash", "-c", f"ulimit -s 65520 2>/dev/null; JVMRUN_NOBOOT=1 JVMRUN_SHOWASKED=1 {extra} {jvmrun} {ir} {cases}"],
                           capture_output=True, text=True)
        if r.returncode != 0:
            sys.exit("jvmrun failed: " + r.stderr[:500])
        return dict(l.split(" ", 1) for l in r.stdout.strip().split("\n") if l)

    quick = interpret(KERNEL_FUEL, "kernel")
    actual = interpret(FUEL, "full")
    # the number of instructions of each run (in one environment)
    steps = {}
    for k, v in interpret(KERNEL_FUEL, "steps", "JVMRUN_SEEDS=1 JVMRUN_SHOWSTEPS=1").items():
        m = re.search(r" \| steps (\d+)$", v)
        steps[k] = int(m.group(1)) if m else 0
    names = {}
    for l in open(ir + ".names", encoding="utf-8") if os.path.exists(ir + ".names") else []:
        k, i_, n = l.rstrip("\n").split(" ", 2)
        if k == "C":
            names[n] = i_
    by_owner = {m["owner"]: m for m in manifest["methods"] if "lean" in m}

    def exn_cls(internal):
        """Lean constant for the id of a class: any method of the class names its namespace."""
        return "Gen." + internal.replace("/", "_").replace("$", "_S_") + ".cls"

    header = ["/- Generated by scripts/tests2lean.py from the subject's unit tests. DO NOT EDIT.",
              "   Each theorem states an assertion of the subject's own test suite for the Lean model of the",
              "   method's bytecode, called in the empty heap, in every environment; proved by kernel evaluation. -/",
              "import Specs.Lib", "import Gen.Base", "", "open JVM Gen SpecLib", "", "set_option maxRecDepth 100000", "",
              "namespace Specs.Tests", ""]
    # test class -> its theorems (text); one Lean module per test class, or several if it has many
    # (a kernel evaluation of the model keeps memory until its module is done)
    per_class = {}
    per_class_steps = {}
    # Runs within the fuel that are still too long for the kernel (the fuel bounds the depth of a
    # run, not its length: a method that calls itself twice gets far in little depth).  Found by
    # building the theorems; listed by theorem name next to the output file.
    skip_file = os.path.join(os.path.dirname(out_lean), "kernel_skip.txt")
    kernel_skip = set()
    if os.path.exists(skip_file):
        kernel_skip = {l.split("#")[0].strip() for l in open(skip_file, encoding="utf-8")} - {""}
    records, disagreements, n_ok = [], [], 0
    seen_names = set()
    for i, a in enumerate(found):
        got = actual.get(f"t{i}", "")
        kind, val = a["expect"]
        head = got.split(" | ")[0]
        # a run that asks its environment something has this outcome in the test environments;
        # that it has it in every environment cannot be shown by evaluating it
        consults = " | asked " in got
        if kind == "threw":
            ok = head.startswith(f"threw {val} ")
            status = "established" if ok else ("model-disagrees" if head.startswith(("ret", "threw")) else "not-evaluated")
        else:
            ok = head == f"ret {kind} {val}"
            status = "established" if ok else ("model-disagrees" if head.startswith(("ret", "threw")) else "not-evaluated")
        base = re.sub(r"\W", "_", os.path.basename(a["file"])[:-5]) + f"_L{a['line']}"
        name = base
        k = 1
        while name in seen_names:
            k += 1
            name = f"{base}_{k}"
        seen_names.add(name)
        if ok and consults:
            status, ok = "environment-consulting", False
        if ok and (quick.get(f"t{i}", "") != got or name in kernel_skip or steps.get(f"t{i}", 0) > KERNEL_STEPS):
            # the model agrees with the test, but the run is too long to replay in the kernel
            status, ok = "interpreter-only", False
        if not ok and status == "not-evaluated" and head.startswith("envdep"):
            status = "environment-dependent"
        rec = {"theorem": f"Specs.Tests.{name}" if ok else None, "file": a["file"], "line": a["line"],
               "quote": a["quote"], "method": a["method"], "status": status, "model": head[:200]}
        records.append(rec)
        if status == "model-disagrees":
            disagreements.append(rec)
        if not ok:
            continue
        n_ok += 1
        args, heap = lean_args(a["bound"])
        lean = per_class.setdefault(re.sub(r"\W", "_", os.path.basename(a["file"])[:-5]), [])
        per_class_steps.setdefault(re.sub(r"\W", "_", os.path.basename(a["file"])[:-5]), []).append(steps.get(f"t{i}", 0))
        lean.append(f"/-- `{a['file']}:{a['line']}`: `{a['quote']}` -/")
        if kind == "threw":
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ a h', Calls (Prog env) {a['cls']} {a['lean']}.id {args} {heap}\n"
                         f"      (Outcome.threw a h') ∧ IsExn h' a {exn_cls(val)} :=\n"
                         f"  throws_of_run {KERNEL_FUEL} (by kernel_rfl)\n")
        else:
            v = f"Value.long {lit(val, 64)}" if kind == "long" else f"Value.int {lit(val, 32)}"
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ h', Calls (Prog env) {a['cls']} {a['lean']}.id {args} {heap}\n"
                         f"      (Outcome.returned (some ({v})) h') :=\n"
                         f"  returns_of_run {KERNEL_FUEL} (by kernel_rfl)\n")
    # <out>.lean imports the modules <out>/<TestClass>[_<k>].lean
    mod_dir = out_lean[:-5]
    if os.path.isdir(mod_dir):
        for f in os.listdir(mod_dir):
            if f.endswith(".lean"):
                os.remove(os.path.join(mod_dir, f))
    os.makedirs(mod_dir, exist_ok=True)
    prefix = os.path.relpath(mod_dir, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")).replace(os.sep, ".")
    modules = []
    for cls in sorted(per_class):
        thms = per_class[cls]
        parts, budget = [[]], 0
        for thm, n in zip(thms, per_class_steps[cls]):
            if parts[-1] and (len(parts[-1]) >= PER_MODULE or budget + n > MODULE_STEPS):
                parts.append([])
                budget = 0
            parts[-1].append(thm)
            budget += n
        for k, part in enumerate(parts):
            mod = cls if len(parts) == 1 else f"{cls}_{k + 1}"
            modules.append(mod)
            open(os.path.join(mod_dir, mod + ".lean"), "w", encoding="utf-8").write(
                "\n".join(header + part + ["end Specs.Tests"]) + "\n")
    open(out_lean, "w", encoding="utf-8").write(
        "/- Generated by scripts/tests2lean.py from the subject's unit tests. DO NOT EDIT.\n"
        "   The theorems are in one module per test class. -/\n"
        + "".join(f"import {prefix}.{m}\n" for m in modules))
    json.dump({"assertions": records}, open(out_json, "w"), indent=1, ensure_ascii=False)
    stat = {}
    for r_ in records:
        stat[r_["status"]] = stat.get(r_["status"], 0) + 1
    print(json.dumps({"assertions": len(records), **stat}))
    for d in disagreements:
        print(f"DISAGREEMENT {d['file']}:{d['line']}: {d['quote']}\n   model: {d['model']}", file=sys.stderr)
    return 1 if disagreements else 0


if __name__ == "__main__":
    sys.exit(main())
