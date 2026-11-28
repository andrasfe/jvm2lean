#!/usr/bin/env python3
"""Mutation testing of the Lean JVM model.

Each mutant is one small textual change to the trusted semantics (JVM/Float.lean,
JVM/Basic.lean, JVM/Instr.lean, JVM/Semantics.lean, JVM/Exec.lean, JVM/Native.lean).  A
mutant is KILLED if a differential test suite observes a disagreement with the real JVM —
a case that agreed before no longer does; it SURVIVES if no suite can tell it from the real
model.  A survivor is accepted only if scripts/mutation_equivalent.json documents why no
program can tell it apart; any other survivor fails the run (exit 1).

The suites, in the order they are tried: random bytecode, random Java programs, the feature
suite, the subject's methods.

Usage: scripts/mutate.py [--limit N] [--only REGEX] [--file JVM/<File>.lean]
Prerequisite: the four suites have been run (scripts/conformance.sh, conformance_java.sh,
features.sh, subjecttest.sh), so that their programs, cases and expected outcomes exist.
"""
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.path.join(ROOT, "out", "mutation", "work")
FILES = ["JVM/Float.lean", "JVM/Basic.lean", "JVM/Instr.lean", "JVM/Semantics.lean", "JVM/Exec.lean",
         "JVM/Native.lean"]
# (name, directory under out/, file prefix, timeout in seconds for one mutant)
SUITES = [("bytecode", "diff", "conf", 120), ("java", "rj", "subject", 400), ("features", "feat", "subject", 900),
          ("subject", "diff", "subject", 1200)]
MEMORY_KB = 6_000_000   # address-space cap for one interpreter run of a mutant

# (operator name, regex, replacement).  Applied at every match separately.
OPERATORS = [
    ("arith:+→-", r"(?<=[\w)]) \+ (?=[\w(])", " - "),
    ("arith:-→+", r"(?<=[\w)]) - (?=[\w(])", " + "),
    ("arith:*→+", r"(?<=[\w)]) \* (?=[\w(])", " + "),
    ("bit:and→or", r"&&&", "|||"),
    ("bit:or→and", r"\|\|\|", "&&&"),
    ("bit:xor→and", r"\^\^\^", "&&&"),
    ("shift:shl→ushr", r"<<<", ">>>"),
    ("shift:ushr→shl", r">>>", "<<<"),
    ("shift:arith→logical", r"\.sshiftRight ", ".ushiftRight "),
    ("mask:31→63", r"31#32", "63#32"),
    ("mask:63→31", r"63#32", "31#32"),
    ("mask:31→32", r"31#32", "32#32"),
    ("div:signed→unsigned", r"\.sdiv ", ".udiv "),
    ("rem:signed→unsigned", r"\.srem ", ".umod "),
    ("rem:trunc→floor", r"\.srem ", ".smod "),
    ("div→rem", r"\.sdiv ", ".srem "),
    ("rem→div", r"\.srem ", ".sdiv "),
    ("cmp:slt→sle", r"\.slt ", ".sle "),
    ("cmp:sle→slt", r"\.sle ", ".slt "),
    ("cmp:slt→ult", r"\.slt ", ".ult "),
    ("cmp:sle→ule", r"\.sle ", ".ule "),
    ("const:0→1 (32)", r"(?<![\d#])0#32", "1#32"),
    ("const:1→0 (32)", r"(?<![\d#])1#32", "0#32"),
    ("const:0→1 (64)", r"(?<![\d#])0#64", "1#64"),
    ("const:-1→1", r"4294967295#32", "1#32"),
    ("width:8→16", r"setWidth 8\b", "setWidth 16"),
    ("width:16→8", r"setWidth 16\b", "setWidth 8"),
    ("ext:sign→zero (32)", r"signExtend 32\b", "setWidth 32"),
    ("ext:sign→zero (64)", r"signExtend 64\b", "setWidth 64"),
    ("ext:zero→sign (32)", r"setWidth 32\b", "signExtend 32"),
    ("bool:negate decide", r"(?<!!)decide \(", "!decide ("),
    ("bool:drop negation", r"!decide \(", "decide ("),
    ("bool:drop negation (slt)", r"!i\.slt", "i.slt"),
    ("bool:true→false", r"=> true\b", "=> false"),
    ("bool:false→true", r"=> false\b", "=> true"),
    ("bool:some false→true", r"some false\b", "some true"),
    ("bool:and→or", r" && ", " || "),
    ("bool:or→and", r" \|\| ", " && "),
    ("bool:negate condition", r"\bbif ([a-z]\w*\.isCat2) then", r"bif !\1 then"),
    ("bool:negate ok", r"\bbif ok kind then", "bif !ok kind then"),
    ("bool:negate eq flag", r"\bbif eq then e else !e", "bif eq then !e else e"),
    ("bool:negate ifnonnull", r"branch \(!e\)", "branch e"),
    ("bounds:<→≤", r"\.toNat < n\b", ".toNat ≤ n"),
    ("bounds:negative size check", r"bif n\.slt 0#32 then", "bif n.sle 0#32 then"),
    ("pc:+1→+2", r"fr\.pc \+ 1\b", "fr.pc + 2"),
    ("branch:swap targets", r"then \.next \(fr\.jump t st\) h else \.next \(fr\.advance st\) h",
     "then .next (fr.advance st) h else .next (fr.jump t st) h"),
    ("switch:jump to default on match", r"then \.next \(fr\.jump t st\) h else switchStep",
     "then .next (fr.jump d st) h else switchStep"),
    ("exn:arithmetic→nullPointer", r"JExn\.arithmetic\.outcome", "JExn.nullPointer.outcome"),
    ("exn:nullPointer→arrayIndex", r"JExn\.nullPointer\.outcome", "JExn.arrayIndex.outcome"),
    ("exn:arrayIndex→nullPointer", r"JExn\.arrayIndex\.outcome", "JExn.nullPointer.outcome"),
    ("exn:negativeArraySize→arrayIndex", r"JExn\.negativeArraySize\.outcome", "JExn.arrayIndex.outcome"),
    ("stack:swap adjacent", r"\b(v\d) :: (v\d) ::", r"\2 :: \1 ::"),
    ("operands:swap (binary helper)", r"\(f a b\)", "(f b a)"),
    ("operands:swap (pattern)", r"\.int b :: \.int a :: st", ".int a :: .int b :: st"),
    ("operands:swap (long pattern)", r"\.long b :: \.long a :: st", ".long a :: .long b :: st"),
    ("locals:store off by one", r"setLocal fr\.locals n\b", "setLocal fr.locals (n + 1)"),
    ("locals:load off by one", r"getLocal fr\.locals n\b", "getLocal fr.locals (n + 1)"),
    ("locals:set wrong slot", r"\| _ :: vs, 0, x => x :: vs", "| v :: vs, 0, x => v :: x :: vs.tail"),
    ("array:length+1", r"Array\.replicate n\.toNat", "Array.replicate (n.toNat + 1)"),
    ("array:arraylength+1", r"BitVec\.ofNat 32 n\b", "BitVec.ofNat 32 (n + 1)"),
    ("array:index+1", r"getD i\.toNat", "getD (i.toNat + 1)"),
    ("array:store index+1", r"setIfInBounds i\.toNat", "setIfInBounds (i.toNat + 1)"),
    ("array:no narrowing on store", r"\(storeNorm k v\)", "v"),
    ("return:no narrowing", r"\.int \(storeNorm k v\)\)\) h\)", ".int v)) h)"),
    ("heap:allocation address", r"\.addr h\.size\)", ".addr (h.size + 1))"),
    ("exn:drop message", r"\(\.exn cls \(\.some s\)\)", "(.exn cls .none)"),
    ("exn:invent message", r"\(\.exn cls \.none\)", '(.exn cls (.some ""))'),
    ("call:argument order", r"splitArgs n st \(v :: acc\)", "splitArgs n st (acc ++ [v])"),
    ("call:long takes one slot", r"\.long v :: \.top :: mkLocals n vs", ".long v :: mkLocals (n + 1) vs"),
    ("call:drop return value", r"\| \.int, v, st => \.int v :: st", "| .int, _, st => .int 0#32 :: st"),
    ("call:exception swallowed", r"\| some o => some o", "| some _ => k none #[]"),
    ("lcmp:swap result", r"bif a\.slt b then 4294967295#32 else bif decide \(a = b\) then 0#32 else 1#32",
     "bif a.slt b then 1#32 else bif decide (a = b) then 0#32 else 4294967295#32"),
    ("cond:swap operands", r"a\.slt b\b", "b.slt a"),
    ("cond:swap operands (sle)", r"a\.sle b\b", "b.sle a"),
    ("cond:swap operands (gt)", r"b\.slt a\b", "a.slt b"),
    ("cond:swap operands (ge)", r"b\.sle a\b", "a.sle b"),
    # floating point (JVM/Float.lean) and the float instructions
    ("fp:/→*", r"(?<=[\w)]) / (?=[\w(])", " * "),
    ("fp:%→/", r"(?<=[\w)]) % (?=[\w(])", " / "),
    ("fp:==→!=", r"(?<=[\w)]) == (?=[\w(])", " != "),
    ("fp:!=→==", r"(?<=[\w)]) != (?=[\w(])", " == "),
    ("fp:≥→>", r" ≥ ", " > "),
    ("fp:>→≥", r"(?<=[\w)]) > (?=[\w(])", " ≥ "),
    ("fp:<→≤", r"(?<=[\w)]) < (?=[\w(])", " ≤ "),
    ("fp:≤→<", r" ≤ ", " < "),
    ("fp:min→max", r"\bmin (?=[a-z])", "max "),
    ("fp:max→min", r"\bmax \(", "min ("),
    ("fp:swap if branches (sign)", r"if neg then (\S+) else (\S+)", r"if neg then \2 else \1"),
    ("fp:drop sign", r"signed f \(([^()]*)\)", r"signed f false"),
    ("fp:sticky always 0", r"then 0 else 1\b", "then 0 else 0"),
    ("fp:tie rounds up", r"t % 2 == 1\)", "true)"),
    ("fp:truncate instead of round", r"then t \+ 1 else t\b", "then t else t"),
    ("fp:unordered sign", r"Fp\.cmp (Fp\.b\d\d) \(-1\)", r"Fp.cmp \1 1"),
    ("fp:unordered sign (g)", r"Fp\.cmp (Fp\.b\d\d) 1\b", r"Fp.cmp \1 (-1)"),
    ("fp:format 32→64", r"Fp\.b32\b", "Fp.b64"),
    ("fp:format 64→32", r"Fp\.b64\b", "Fp.b32"),
    ("fp:op add→sub", r"F(32|64)\.add\b", r"F\1.sub"),
    ("fp:op sub→add", r"F(32|64)\.sub\b", r"F\1.add"),
    ("fp:op mul→div", r"F(32|64)\.mul\b", r"F\1.div"),
    ("fp:op div→mul", r"F(32|64)\.div\b", r"F\1.mul"),
    ("fp:op rem→div", r"F(32|64)\.rem\b", r"F\1.div"),
    ("fp:op cmpl→cmpg", r"F(32|64)\.cmpl\b", r"F\1.cmpg"),
    ("fp:op cmpg→cmpl", r"F(32|64)\.cmpg\b", r"F\1.cmpl"),
    ("fp:drop neg", r"\.(float|double) \(F(32|64)\.neg a\)", r".\1 a"),
    ("fp:operands swap (float pattern)", r"\.float b :: \.float a :: st", ".float a :: .float b :: st"),
    ("fp:operands swap (double pattern)", r"\.double b :: \.double a :: st", ".double a :: .double b :: st"),
    ("fp:const 2→1", r"(?<![\w.])2 \^ ", "1 ^ "),
    ("fp:const -1→-2", r"(?<=[\w)]) - 1\b", " - 2"),
    ("fp:const +1→+2", r"(?<=[\w)]) \+ 1\b", " + 2"),
    ("fp:const 5→4", r"mbits \+ 5\b", "mbits + 0"),
    ("fp:NaN is ordinary", r"\| \.nan => true", "| .nan => false"),
    ("fp:raw bits of NaN allowed", r"bif F(32|64)\.isNaN v then \.unsupported \"[^\"]*\"\s+else", ""),
    ("fp:no canonicalisation", r"\(F(32|64)\.canon v\)", "v"),
    ("array:double flag", r"\(\.larr (true|false) ", lambda m: "(.larr " + ("false " if m.group(1) == "true" else "true ")),
    ("array:double flag (deref)", r"withLArr r (true|false) ", lambda m: "withLArr r " + ("false " if m.group(1) == "true" else "true ")),
    ("array:ignore double flag", r"bif decide \(d = dbl\) then", "bif true then"),
    ("call:double takes one slot", r"\.double v :: \.top :: mkLocals n vs", ".double v :: mkLocals (n + 1) vs"),
    # objects, classes, exceptions as objects
    ("sys:arithmetic→nullPointer", r"\.sys \.arithmetic\b", ".sys .nullPointer"),
    ("sys:nullPointer→arrayIndex", r"\.sys \.nullPointer\b", ".sys .arrayIndex"),
    ("sys:arrayIndex→nullPointer", r"\.sys \.arrayIndex\b", ".sys .nullPointer"),
    ("sys:negativeArraySize→arrayIndex", r"\.sys \.negativeArraySize\b", ".sys .arrayIndex"),
    ("sys:classCast→arrayStore", r"\.sys \.classCast\b", ".sys .arrayStore"),
    ("sys:arrayStore→classCast", r"\.sys \.arrayStore\b", ".sys .classCast"),
    ("sys:illegalMonitorState→nullPointer", r"\.sys \.illegalMonitorState\b", ".sys .nullPointer"),
    ("sys:drop message", r"\(\.text ([^()]+)\)", ".none"),
    ("field:index+1", r"setIfInBounds idx\b", "setIfInBounds (idx + 1)"),
    ("field:read index+1", r"fs\[idx\]\?", "fs[idx + 1]?"),
    ("type:subclass test reversed", r"\.isSub c d\b", ".isSub d c"),
    ("type:subtype test reversed", r"\.subTy s t\b", ".subTy t s"),
    ("type:array covariance off", r"\| \.arr \(\.cls c\), \.arr \(\.cls d\) => T\.isSub c d", "| .arr (.cls c), .arr (.cls d) => decide (c = d)"),
    ("dispatch:no selection", r"C\.vtable\.lookup g\b", "some g"),
    ("init:test reversed", r"bif h\.started c then", "bif !h.started c then"),
    ("init:skip what comes first", r"C\.initFirst\b", "[]"),
    ("handler:first row always", r"covering handlers pc\b", "handlers"),
    ("string:never interned", r"h\.strings\.lookup units\b", "(none : Option Nat)"),
    ("string:coder", r"strCoder units\b", "(1#32 - strCoder units)"),
    ("monitor:no entry", r"\(h\.lock a\)", "h"),
    ("monitor:no exit", r"\(h\.unlock a\)", "h"),
    ("mirror:new object every time", r"match h\.mirrors\.lookup t with", "match (none : Option Nat) with"),
    ("heap:put wrong address", r"h\.put a\b", "h.put (a + 1)"),
    ("env:same answer every time", r"h\.ask\b", "h"),
    ("out:wrong stream", r"\(n\.toNat, bytes\)", "(n.toNat + 1, bytes)"),
]


def sh(cmd, cwd=None, timeout=None, env=None):
    return subprocess.run(cmd, cwd=cwd, timeout=timeout, env=env, capture_output=True, text=True)


def code_spans(text):
    """Yield (start, end) of regions that are code, skipping comments and doc strings."""
    out, i, n = [], 0, len(text)
    start = 0
    while i < n:
        if text.startswith("/-", i):
            out.append((start, i))
            j = text.find("-/", i + 2)
            i = n if j < 0 else j + 2
            start = i
        elif text.startswith("--", i):
            out.append((start, i))
            j = text.find("\n", i)
            i = n if j < 0 else j
            start = i
        else:
            i += 1
    out.append((start, n))
    return out


def mutants():
    ms = []
    for f in FILES:
        text = open(os.path.join(ROOT, f), encoding="utf-8").read()
        spans = code_spans(text)
        for name, pat, rep in OPERATORS:
            for m in re.finditer(pat, text):
                if not any(a <= m.start() and m.end() <= b for a, b in spans):
                    continue
                new = rep(m) if callable(rep) else m.expand(rep)
                if new == m.group(0):
                    continue
                line = text.count("\n", 0, m.start()) + 1
                enclosing = re.findall(r"^def\s+(\S+)", text[:m.start()], re.M)
                ms.append({"file": f, "line": line, "op": name, "from": m.group(0), "to": new,
                           "start": m.start(), "end": m.end(), "def": enclosing[-1] if enclosing else "",
                           "src": text.split("\n")[line - 1].strip()})
    seen, out = set(), []
    for m in ms:                       # two operators can produce the same text
        key = (m["file"], m["start"], m["end"], m["to"])
        if key not in seen:
            seen.add(key)
            out.append(m)
    return out


def lake(args, timeout):
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = os.environ.get("JVM2LEAN_THREADS", "2")
    return sh(["nice", "-n", "19", "lake"] + args, cwd=WORK, timeout=timeout, env=env)


def prepare():
    shutil.rmtree(WORK, ignore_errors=True)
    os.makedirs(WORK)
    for f in ["lakefile.toml", "lean-toolchain", "lake-manifest.json"]:
        shutil.copy(os.path.join(ROOT, f), WORK)
    for d in ["JVM", "Run"]:
        shutil.copytree(os.path.join(ROOT, d), os.path.join(WORK, d))
    r = lake(["build", "jvmrun"], 1800)
    if r.returncode != 0:
        sys.exit("baseline build failed:\n" + r.stdout + r.stderr)


def run_suite(suite, cap=True):
    """Counts of the comparison of suite `suite` (name, directory, prefix, timeout) for the
    interpreter built in WORK; None with a reason if it did not finish."""
    name, sub, prefix, timeout = suite
    d = os.path.join(ROOT, "out", sub)
    actual = os.path.join(WORK, name + ".actual")
    # Some mutants make the interpreter allocate without bound.  Cap its memory (enforced on
    # Linux; macOS ignores it and relies on the timeout and on the interpreter's own bound on
    # the number of objects) so that such a mutant dies quickly.
    limit = f"ulimit -v {MEMORY_KB} 2>/dev/null; " if cap else ""
    cmd = (f"ulimit -s 65520 2>/dev/null; {limit}nice -n 19 .lake/build/bin/jvmrun "
           f"{d}/{prefix}.ir {d}/{prefix}.cases {d}/{prefix}.env > {actual}")
    # own process group, so that a mutant that never terminates is really killed on timeout
    proc = subprocess.Popen(["bash", "-c", cmd], cwd=WORK, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                            start_new_session=True)
    try:
        rc = proc.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.wait()
        return None, "timeout"
    if rc != 0:
        return None, "crash"
    c = sh([sys.executable, os.path.join(ROOT, "scripts", "compare.py"), f"{d}/{prefix}.expected", actual])
    return json.loads(c.stdout.strip().split("\n")[-1]), ""


def killed_by(suite, base):
    """Does the suite tell the interpreter in WORK from the model (whose counts are `base`)?"""
    counts, why = run_suite(suite, cap=suite[0] == "bytecode")
    if counts is None:
        return True, why
    bad = counts["mismatch"] + counts["missing"] + max(0, base["agree"] - counts["agree"])
    return bad > 0, f"{bad} of {counts['cases']} cases differ"


def main():
    limit = None
    only = None
    only_file = None
    args = sys.argv[1:]
    while args:
        a = args.pop(0)
        if a == "--limit":
            limit = int(args.pop(0))
        elif a == "--only":
            only = re.compile(args.pop(0))
        elif a == "--file":
            only_file = args.pop(0)
    ms = mutants()
    if only_file:
        ms = [m for m in ms if m["file"] == only_file]
    equivalent = json.load(open(os.path.join(ROOT, "scripts", "mutation_equivalent.json")))["equivalent"]
    if only:
        ms = [m for m in ms if only.search(m["op"])]
    if limit:
        step = max(1, len(ms) // limit)     # deterministic, evenly spread sample
        ms = ms[::step][:limit]
    print(f"{len(ms)} mutants", flush=True)
    prepare()
    base = {}
    for suite in SUITES:
        counts, why = run_suite((suite[0], suite[1], suite[2], 3 * suite[3]), cap=False)
        if counts is None or counts["mismatch"] + counts["missing"] > 0:
            sys.exit(f"baseline does not pass on the {suite[0]} suite: {why or counts}")
        base[suite[0]] = counts
        print(f"baseline {suite[0]}: {counts}", flush=True)
    results = []
    t0 = time.time()
    for i, m in enumerate(ms):
        path = os.path.join(WORK, m["file"])
        orig = open(os.path.join(ROOT, m["file"]), encoding="utf-8").read()
        open(path, "w", encoding="utf-8").write(orig[:m["start"]] + m["to"] + orig[m["end"]:])
        b = lake(["build", "jvmrun"], 900)
        if b.returncode != 0:
            status, by, detail = "invalid", None, "does not compile"
        else:
            status, by, detail = "survived", None, ""
            for suite in SUITES:
                killed, detail = killed_by(suite, base[suite[0]])
                if killed:
                    status, by = "killed", suite[0]
                    break
        open(path, "w", encoding="utf-8").write(orig)
        if status == "survived":
            for e in equivalent:
                if e["op"] == m["op"] and e["def"] == m["def"] and e["src"] == m["src"]:
                    status, detail = "equivalent", e["reason"]
        m2 = {k: m[k] for k in ("file", "line", "def", "op", "from", "to", "src")}
        m2.update(status=status, killedBy=by, detail=detail)
        results.append(m2)
        print(f"[{i + 1}/{len(ms)}] {status:8} {m['file']}:{m['line']} {m['op']}  ({detail})", flush=True)
    lake(["build", "jvmrun"], 900)
    valid = [r for r in results if r["status"] != "invalid"]
    killed = [r for r in valid if r["status"] == "killed"]
    equiv = [r for r in valid if r["status"] == "equivalent"]
    survived = [r for r in valid if r["status"] == "survived"]
    summary = {"mutants": len(results), "invalid": len(results) - len(valid), "valid": len(valid),
               "killed": len(killed), "equivalent": len(equiv), "survived": len(survived),
               "killedBy": {su[0]: sum(1 for r in killed if r["killedBy"] == su[0]) for su in SUITES},
               "score": round(len(killed) / len(valid), 4) if valid else None,
               "scoreExcludingEquivalent": round(len(killed) / (len(valid) - len(equiv)), 4) if len(valid) > len(equiv) else None,
               "seconds": round(time.time() - t0)}
    os.makedirs(os.path.join(ROOT, "out", "mutation"), exist_ok=True)
    # only a complete campaign may be reported as the mutation score
    name = "report.json" if not (limit or only or only_file) else "report.partial.json"
    summary["complete"] = not (limit or only or only_file)
    json.dump({"summary": summary, "mutants": results},
              open(os.path.join(ROOT, "out", "mutation", name), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(summary))
    for r in survived:
        print(f"SURVIVED {r['file']}:{r['line']} [{r['op']}] {r['from']!r} -> {r['to']!r}\n    {r['src']}")
    return 1 if survived else 0


if __name__ == "__main__":
    sys.exit(main())
