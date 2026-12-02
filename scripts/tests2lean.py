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
style constants, simple constant arithmetic, `new int[] {...}`, string literals or `null`):

    assertEquals(<literal>, C.m(args))        assertTrue(C.m(args))
    assertThrows(X.class, () -> C.m(args))    assertFalse(C.m(args))
    assertEquals("...", C.m(args))            assertNull(C.m(args))
    assertSame("...", C.m(args))              assertNotNull(C.m(args))

A string literal is an argument as the JVM makes it: the interned `String` (JVMS §5.1).
`assertEquals` with a string compares contents (`String.equals`); `assertSame` compares
identity: the result is the interned object of the literal.

Assertions are pre-checked with the compiled interpreter; one the model does NOT satisfy
is never silently dropped: it is reported as a disagreement and the script exits 1.

A call may name its class with its package (`java.lang.String.valueOf(true)`).

Usage: scripts/tests2lean.py <subject-dir> <manifest.json> <jvmrun> <out.lean> <out.json>
           [--jdk] [--namespace N]
  --jdk          also assertions on methods of the JDK (not only of the subject)
  --namespace N  the theorems' namespace (default Specs.Tests)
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
    """Split a Java argument list at top-level commas (not in brackets, strings or chars)."""
    out, depth, cur, quote, esc = [], 0, "", None, False
    for ch in s:
        if quote:
            cur += ch
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == quote:
                quote = None
            continue
        if ch in "\"'":
            quote = ch
        elif ch in "({[":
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


def java_string(text):
    """The UTF-16 code units of a Java string literal, or None if `text` is not one (or has
    an escape this script does not read)."""
    t = text.strip()
    if len(t) < 2 or t[0] != '"' or t[-1] != '"':
        return None
    body, units, i = t[1:-1], [], 0
    simple = {"b": 8, "t": 9, "n": 10, "f": 12, "r": 13, "s": 32, '"': 34, "'": 39, "\\": 92}
    while i < len(body):
        ch = body[i]
        if ch == '"':
            return None                      # two literals, or a concatenation
        if ch != "\\":
            cp = ord(ch)
            units += [cp] if cp < 0x10000 else [0xD800 + ((cp - 0x10000) >> 10), 0xDC00 + ((cp - 0x10000) & 0x3FF)]
            i += 1
            continue
        i += 1
        if i >= len(body):
            return None
        e = body[i]
        if e in simple:
            units.append(simple[e])
            i += 1
        elif e == "u":
            while i < len(body) and body[i] == "u":
                i += 1
            if not re.fullmatch(r"[0-9a-fA-F]{4}", body[i:i + 4]):
                return None
            units.append(int(body[i:i + 4], 16))
            i += 4
        elif e in "01234567":
            j = i
            while j < len(body) and j < i + (3 if e in "0123" else 2) and body[j] in "01234567":
                j += 1
            units.append(int(body[i:j], 8))
            i = j
        else:
            return None
    return units


def units_text(units):
    """The units as a Python string, or None if they have a surrogate without its pair (the
    interpreter's case format carries strings as UTF-8)."""
    try:
        return bytes(b for u in units for b in u.to_bytes(2, "big")).decode("utf-16-be")
    except UnicodeDecodeError:
        return None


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
        elif p == "String":
            if a == "null":
                out.append((p, None))
                continue
            u = java_string(a)
            if u is None or units_text(u) is None:
                return None
            out.append((p, u))
        elif a == "null" and p not in INTLIKE | {"long", "float", "double"}:
            out.append(("ref", None))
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


def literal_type(text):
    """The Java type of a literal argument: boolean, char, int, long, String, or None."""
    t = text.strip()
    if t in ("true", "false"):
        return "boolean"
    if re.fullmatch(r"'(\\?.)'", t):
        return "char"
    if java_string(t) is not None:
        return "String"
    s = scalar(t)
    if s is not None:
        return "long" if s[1] else "int"
    return None


def inexact(params, args):
    """How many arguments have another type than their parameter (0: every literal's own type)."""
    return sum(1 for p, a in zip(params, args) if literal_type(a) not in (None, p))


def lit(v, bits):
    return f"{v}#{bits}" if v >= 0 else f"(-{-v}#{bits})"


def lean_args(bound):
    """Lean terms for the argument list and the initial heap."""
    if any(p == "String" for p, _ in bound):
        # (with a string literal: `SpecLib.given` builds arguments and heap — the literal interned)
        gs = []
        for p, v in bound:
            if p == "ref":
                gs.append("Given.val (Value.ref Ref.null)")
            elif p == "String":
                gs.append("Given.val (Value.ref Ref.null)" if v is None else f"Given.str {units_list(v)}")
            elif p in ARRAYS:
                if v is None:
                    gs.append("Given.val (Value.ref Ref.null)")
                    continue
                kind, bits = ARRAYS[p]
                elems = ", ".join(lit(x, bits) for x in v)
                gs.append(f"Given.obj (HeapObj.larr false #[{elems}])" if kind is None else f"Given.obj (HeapObj.iarr ElemKind.{kind} #[{elems}])")
            elif p == "long":
                gs.append(f"Given.val (Value.long {lit(v, 64)})")
            else:
                gs.append(f"Given.val (Value.int {lit(v, 32)})")
        g = "(given [" + ", ".join(gs) + "])"
        return g + ".1", g + ".2"
    heap, vals = [], []
    for p, v in bound:
        if p == "ref":
            vals.append("Value.ref Ref.null")
        elif p in ARRAYS:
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


def hex_text(units):
    """The units as the interpreter's case format and output write a string: UTF-8 in hex, `-`
    for the empty string."""
    return units_text(units).encode("utf-8").hex() or "-"


def units_list(units):
    return "[" + ", ".join(map(str, units)) + "]"


def case_lines(bound):
    out = []
    for p, v in bound:
        if p == "ref":
            out.append("null")
        elif p == "String":
            out.append("null" if v is None else "istr " + hex_text(v))
        elif p in ARRAYS:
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
    ("throws", re.compile(r"assertThrows\(\s*([\w.]+)\.class\s*,\s*\(\)\s*->\s*([A-Z]\w*)\.(\w+)\((.*)\)\s*\)\s*;")),
]
# the assertions whose arguments are read with `split_args`: name -> (kind, number of arguments)
CALLS = {"assertEquals": ("equals", 2), "assertSame": ("same", 2), "assertTrue": ("true", 1),
         "assertFalse": ("false", 1), "assertNull": ("null", 1), "assertNotNull": ("notnull", 1)}
CALL_RE = re.compile(r"\b(assertEquals|assertSame|assertTrue|assertFalse|assertNull|assertNotNull)\(")
METHOD_RE = re.compile(r"((?:[a-z_]\w*\.)*[A-Z]\w*)\.(\w+)\((.*)\)", re.S)


def closing(s, i):
    """Index of the `)` that closes the `(` before position `i` (strings and chars skipped)."""
    depth, quote, esc = 1, None, False
    while i < len(s):
        ch = s[i]
        if quote:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == quote:
                quote = None
        elif ch in "\"'":
            quote = ch
        elif ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return None


def call_assertion(line):
    """(kind, expected text or None, class, method, argument text) of an assertion of the
    forms of `CALLS` on a line, or None."""
    m = CALL_RE.search(line)
    if not m:
        return None
    end = closing(line, m.end())
    if end is None or not line[end + 1:].strip().startswith(";"):
        return None
    kind, n = CALLS[m.group(1)]
    parts = split_args(line[m.end():end])
    if len(parts) != n:
        return None
    call = METHOD_RE.fullmatch(parts[-1])
    if not call or closing(parts[-1], call.start(3)) != len(parts[-1]) - 1:
        return None
    return (kind, parts[0] if n == 2 else None, call.group(1), call.group(2), call.group(3))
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
    "StringIndexOutOfBoundsException": "java/lang/StringIndexOutOfBoundsException",
    "NoSuchElementException": "java/util/NoSuchElementException",
    "ClassCastException": "java/lang/ClassCastException",
    "ArrayStoreException": "java/lang/ArrayStoreException",
    "EmptyStackException": "java/util/EmptyStackException",
}
# Superclasses of the JDK's exceptions (their declarations in java.base): `assertThrows(X.class,
# ...)` also passes for an exception of a subclass of X; the theorem then names the class
# that is thrown.
SUPER = {
    "java/lang/NumberFormatException": "java/lang/IllegalArgumentException",
    "java/lang/ArrayIndexOutOfBoundsException": "java/lang/IndexOutOfBoundsException",
    "java/lang/StringIndexOutOfBoundsException": "java/lang/IndexOutOfBoundsException",
    "java/util/InputMismatchException": "java/util/NoSuchElementException",
    "java/lang/ArithmeticException": "java/lang/RuntimeException",
    "java/lang/IllegalArgumentException": "java/lang/RuntimeException",
    "java/lang/IllegalStateException": "java/lang/RuntimeException",
    "java/lang/NullPointerException": "java/lang/RuntimeException",
    "java/lang/IndexOutOfBoundsException": "java/lang/RuntimeException",
    "java/lang/NegativeArraySizeException": "java/lang/RuntimeException",
    "java/lang/UnsupportedOperationException": "java/lang/RuntimeException",
    "java/lang/ClassCastException": "java/lang/RuntimeException",
    "java/lang/ArrayStoreException": "java/lang/RuntimeException",
    "java/util/NoSuchElementException": "java/lang/RuntimeException",
    "java/util/EmptyStackException": "java/lang/RuntimeException",
}


def is_a(cls, expected):
    while cls is not None:
        if cls == expected:
            return True
        cls = SUPER.get(cls)
    return False


def main():
    subj, manifest_path, jvmrun, out_lean, out_json = sys.argv[1:6]
    jdk = "--jdk" in sys.argv[6:]
    namespace = sys.argv[sys.argv.index("--namespace") + 1] if "--namespace" in sys.argv[6:] else "Specs.Tests"
    manifest = json.load(open(manifest_path))
    by_class = {}
    for m in manifest["methods"]:
        if "id" in m and (m["origin"] == "subject" or jdk) and "lean" in m:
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
                matches = []
                ca = call_assertion(line)
                if ca:
                    matches.append(ca)
                for kind, pat in PATTERNS:
                    m = pat.search(line)
                    if m:
                        matches.append((kind,) + m.groups())
                for kind, exp_text, cls, meth, argtext in matches:
                    owner = cls.replace(".", "/") if "." in cls else f"{pkg}/{cls}"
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
                            hits.append((inexact(params, args), c, b, ret))
                    # (of several overloads the one whose parameters have the arguments' own types,
                    # as Java's choice of the most specific method would have it)
                    best = min((h[0] for h in hits), default=None)
                    hits = [h for h in hits if h[0] == best]
                    if len(hits) != 1:
                        continue
                    _, c, bound, ret = hits[0]
                    reference = ret not in INTLIKE | {"long", "float", "double", "void"}
                    if kind in ("equals", "same") and exp_text == "null" or kind == "null":
                        if not reference:
                            continue
                        expect = ("null", None)
                    elif kind == "notnull":
                        if not reference:
                            continue
                        expect = ("notnull", None)
                    elif kind in ("equals", "same") and java_string(exp_text) is not None:
                        u = java_string(exp_text)
                        if ret != "String" or units_text(u) is None:
                            continue
                        expect = ("str" if kind == "equals" else "same", u)
                    elif kind == "same":
                        continue
                    elif kind == "equals":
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

    source = os.path.basename(os.path.normpath(subj))
    header = [f"/- Generated by scripts/tests2lean.py from the unit tests of {source}. DO NOT EDIT.",
              "   Each theorem states an assertion of that test suite for the Lean model of the",
              "   method's bytecode, called in the empty heap, in every environment; proved by kernel evaluation. -/",
              "import Specs.Lib", "import Gen.Base", "", "open JVM Gen SpecLib", "", "set_option maxRecDepth 100000", "",
              f"namespace {namespace}", ""]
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
            thrown = head.split(" ")[1] if head.startswith("threw ") and len(head.split(" ")) > 1 else None
            ok = thrown is not None and is_a(thrown, val)
            if ok:
                val = thrown
            status = "established" if ok else ("model-disagrees" if head.startswith(("ret", "threw")) else "not-evaluated")
        elif kind in ("str", "same"):
            # (`same`: the contents here; that it is the literal's object, the kernel checks)
            ok = head == "ret str " + hex_text(val)
            status = "established" if ok else ("model-disagrees" if head.startswith(("ret", "threw")) else "not-evaluated")
        elif kind == "null":
            ok = head == "ret null"
            status = "established" if ok else ("model-disagrees" if head.startswith(("ret", "threw")) else "not-evaluated")
        elif kind == "notnull":
            ok = head.startswith("ret ") and head not in ("ret null", "ret void")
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
        rec = {"theorem": f"{namespace}.{name}" if ok else None, "file": a["file"], "line": a["line"],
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
        call = f"Calls (Prog env) {a['cls']} {a['lean']}.id {args} {heap}"
        if kind == "threw":
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ a h', {call}\n"
                         f"      (Outcome.threw a h') ∧ IsExn h' a {exn_cls(val)} :=\n"
                         f"  throws_of_run {KERNEL_FUEL} (by kernel_rfl)\n")
        elif kind == "str":
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ a h', {call}\n"
                         f"      (Outcome.returned (some (Value.ref (Ref.addr a))) h') ∧ h'.strUnits? a = some {units_list(val)} :=\n"
                         f"  returnsStr_of_run {KERNEL_FUEL} (by kernel_rfl)\n")
        elif kind == "same":
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ a h', {call}\n"
                         f"      (Outcome.returned (some (Value.ref (Ref.addr a))) h') ∧ h'.strings.lookup {units_list(val)} = some a :=\n"
                         f"  returnsInterned_of_run {KERNEL_FUEL} (by kernel_rfl)\n")
        elif kind == "notnull":
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ a h', {call}\n"
                         f"      (Outcome.returned (some (Value.ref (Ref.addr a))) h') :=\n"
                         f"  returnsObj_of_run {KERNEL_FUEL} (by kernel_rfl)\n")
        elif kind == "null":
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ h', {call}\n"
                         f"      (Outcome.returned (some (Value.ref Ref.null)) h') :=\n"
                         f"  returns_of_run {KERNEL_FUEL} (by kernel_rfl)\n")
        else:
            v = f"Value.long {lit(val, 64)}" if kind == "long" else f"Value.int {lit(val, 32)}"
            lean[-1] += (f"\ntheorem {name} (env : Env) :\n    ∃ h', {call}\n"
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
                "\n".join(header + part + [f"end {namespace}"]) + "\n")
    open(out_lean, "w", encoding="utf-8").write(
        f"/- Generated by scripts/tests2lean.py from the unit tests of {source}. DO NOT EDIT.\n"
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
