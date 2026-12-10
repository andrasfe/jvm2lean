#!/usr/bin/env python3
"""Mutation testing of the Lean JVM model.

Each mutant is one small textual change to the trusted semantics (JVM/Float.lean,
JVM/Basic.lean, JVM/Instr.lean, JVM/Semantics.lean, JVM/Exec.lean, JVM/Native.lean).  A
mutant is KILLED if a differential test suite observes a disagreement with the real JVM —
a case that agreed before no longer does (in every test environment, or, if its outcome
depends on the environment, in the typical one: there the model gave the JVM's outcome and
the mutant does not); it SURVIVES if no suite can tell it from the real model.  A survivor is
accepted if scripts/mutation_equivalent.json documents why no program can tell it apart, or if
it is one of the mutants that are known not to be caught: scripts/mutation_gaps.json, the list
that the campaign over all mutants (scripts/schemata.py) measured and the report states — what
the tests do not reach yet, to be made shorter and never longer (scripts/check_gaps.py).  Any
other survivor fails the run (exit 1).

The suites: random bytecode, random Java programs, the feature suite, the subject's methods,
the direct runs (scripts/direct.sh: what names the application class loader, runs that end the JVM)
and the suite of preview and incubating features (scripts/preview.sh).
They are tried cheapest first: all of the bytecode suite, then the first cases of every method
of the other three, and only a mutant that is still alive is run on the three complete suites.
(A sample is a subset, so this decides exactly what running the complete suites would.)
Before the complete suites, the properties of JVM/Props.lean are checked against the mutant:
they pin down what the model leaves to the environment (which bit patterns a NaN may have),
which no run can show; a mutant under which they no longer hold is killed "by properties".

A campaign takes many hours, so it works on copies made when it starts: the model and the
suites' programs, cases and expected outcomes are copied to out/mutation/, and the campaign
is not disturbed by later changes to the repository.  Every finished mutant is appended to
out/mutation/progress.jsonl; `--resume` continues an interrupted campaign from there.

Usage: scripts/mutate.py [--limit N [--offset K]] [--only REGEX] [--file JVM/<File>.lean [--lines N,N,...]] [--resume]
       scripts/mutate.py --seeded scripts/seeded_bugs.json
(--seeded: instead of the operators' mutants, the bugs of the file — each an exact piece of the
 model and what replaces it — in out/mutation-seeded/, with the cases each changes: what the
 harness's self-test, scripts/harness_selftest.sh, checks)
(--offset K: the sample of N starts at the K-th mutant instead of the first: another sample)
       scripts/mutate.py --proofs [--listed] [--file ...] [--only ...]
(--proofs: no suite is run — which of the mutants does the build refuse?  --listed: of the
 mutants on the list of what is not caught, scripts/mutation_gaps.json.  What is refused is
 written to out/mutation/proofs.json for `scripts/check_gaps.py --drop`.)
Prerequisite: the suites have been run (scripts/conformance.sh, conformance_java.sh, direct.sh,
features.sh, preview.sh, subjecttest.sh), so that their programs, cases and expected outcomes exist.
"""
import hashlib
import collections
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time
# (JVM2LEAN_NICE: the niceness of the processes started here; 0 unless set)
NICE = os.environ.get("JVM2LEAN_NICE", "0")

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MUT = os.path.join(ROOT, "out", "mutation-seeded" if "--seeded" in sys.argv else "mutation")
WORK = os.path.join(MUT, "work")
SNAP = os.path.join(MUT, "snap")        # the model as it was when the campaign started
SUITEDIR = os.path.join(MUT, "suites")  # the suites' inputs as they were then
PROGRESS = os.path.join(MUT, "progress.jsonl")
FILES = ["JVM/Float.lean", "JVM/Basic.lean", "JVM/Instr.lean", "JVM/Semantics.lean", "JVM/Exec.lean",
         "JVM/Native.lean"]
# (name, directory under out/, file prefix)
SOURCES = [("bytecode", "diff", "conf"), ("java", "rj", "subject"), ("features", "feat", "subject"),
           ("subject", "diff", "subject"), ("direct", "direct", "direct"), ("preview", "preview", "subject")]
# The order in which a mutant meets the suites: (stage name, suite, cases per method or None for all).
STAGES = [("bytecode", "bytecode", None), ("direct", "direct", None), ("java (sample)", "java", 3),
          ("features (sample)", "features", 1), ("subject (sample)", "subject", 2), ("preview", "preview", None),
          ("java", "java", None),
          ("features", "features", None), ("subject", "subject", None)]
# The classes of the feature suite whose programs are long runs of the model (a TLS handshake, an
# HTTP exchange: some 10^8 instructions each): a sample is to be cheap, the complete suite has them.
LONG = os.path.join(ROOT, "tests", "features", "long.txt")
# MUTATION_SUITES="bytecode java ...": only these suites (for a look at the sample where a suite
# has not been run, as in a worktree without the generated program: the subject's).  Such a
# campaign is never the one the report shows.
# (the harness's self-test suite, out/harness: only when asked for)
if "harness" in os.environ.get("MUTATION_SUITES", "").split():
    SOURCES = SOURCES + [("harness", "harness", "subject")]
    STAGES = STAGES + [("harness", "harness", None)]
if os.environ.get("MUTATION_SUITES"):
    SOURCES = [s for s in SOURCES if s[0] in os.environ["MUTATION_SUITES"].split()]
    STAGES = [s for s in STAGES if s[1] in os.environ["MUTATION_SUITES"].split()]
JOBS = int(os.environ.get("MUTATION_JOBS", "2"))   # interpreter processes per suite run
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard as _guard  # noqa: E402
# (an interpreter of the feature suite holds about 1.1 GB with every case it has run through)
GUARD = _guard.Guard(cap_mb=int(os.environ.get("JVM2LEAN_MEMORY_MB", "6000")))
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


def mutants(base=None):
    base = base or ROOT
    ms = []
    for f in FILES:
        text = open(os.path.join(base, f), encoding="utf-8").read()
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
                src_line = text.split("\n")[line - 1]
                ms.append({"file": f, "line": line, "op": name, "from": m.group(0), "to": new,
                           "start": m.start(), "end": m.end(), "def": enclosing[-1] if enclosing else "",
                           "src": src_line.strip(),
                           # (where in the line, counted without the indentation: which of several
                           # places on one line the mutant is at)
                           "col": m.start() - text.rfind("\n", 0, m.start()) - 1 - (len(src_line) - len(src_line.lstrip()))})
    seen, out = set(), []
    for m in ms:                       # two operators can produce the same text
        key = (m["file"], m["start"], m["end"], m["to"])
        if key not in seen:
            seen.add(key)
            out.append(m)
    return out


def equivalent_to(e, m):
    """Is mutant `m` the one entry `e` of scripts/mutation_equivalent.json documents?  An entry
    with a column names one occurrence of the operator in the line; one without, every one."""
    return (e["op"] == m["op"] and e["def"] == m["def"] and e["src"] == m["src"]
            and e.get("col", m.get("col")) == m.get("col"))


def gap_key(m):
    """What names a mutant in scripts/mutation_gaps.json: not its line number, which moves."""
    return (m["file"], m["def"], m["op"], m["src"], m["col"])


def known_gaps():
    """The mutants that are known not to be caught (scripts/mutation_gaps.json: the list the
    campaign of switches, scripts/schemata.py, measured; it may only get shorter)."""
    p = os.path.join(ROOT, "scripts", "mutation_gaps.json")
    if not os.path.exists(p):
        return set()
    return {(g["file"], g["def"], g["op"], g["src"], g["col"]) for g in json.load(open(p, encoding="utf-8"))["gaps"]}


def lake(args, timeout):
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = os.environ.get("JVM2LEAN_THREADS", "2")
    # (every process of the build under the memory guard, stopped after `timeout` seconds:
    # a mutant can make the evaluation in a proof of JVM/Props.lean allocate without end)
    return sh([sys.executable, os.path.join(ROOT, "scripts", "guarded.py"), "--timeout", str(timeout),
               "nice", "-n", NICE, "lake"] + args, cwd=WORK, timeout=timeout + 300, env=env)


def read_cases(path):
    """The cases of a case file: (id, text of the case)."""
    out, cur = [], None
    for line in open(path, encoding="utf-8"):
        if line.startswith("case "):
            cur = [line.split(" ", 2)[1], [line]]
            out.append(cur)
        elif cur is not None:
            cur[1].append(line)
    return [(i, "".join(ls)) for i, ls in out]


def digest_of(paths):
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(os.path.relpath(p, MUT).encode())
        h.update(open(p, "rb").read())
    return h.hexdigest()


def snapshot_digest():
    paths = []
    for base in (SNAP, SUITEDIR):
        for d, _, fs in os.walk(base):
            paths += [os.path.join(d, f) for f in fs]
    return digest_of(paths)


def refused(b, m):
    """A mutant with which the build fails.  It does not compile itself: no mutant (invalid).
    Or it compiles, and something that depends on what it changes does not — a proof
    (Run/Fast.lean: the interpreter of the tests is the model's; JVM/Steps.lean, JVM/Threads.lean:
    the machines agree; JVM/Done.lean: no request makes a class uninitialised), or a type: the
    mutant is caught before any test runs."""
    if b.returncode in (124, 137):
        # stopped (scripts/guarded.py): which module it was is not known; not counted as caught
        return "invalid", None, "the build was stopped: " + ("too long" if b.returncode == 124 else "too much memory")
    files = set(re.findall(r"^error: (?:\./)?([\w/]+\.lean):\d+", b.stdout + b.stderr, re.M))
    if not files or m["file"] in files:
        return "invalid", None, "does not compile"
    by = "properties" if files == {"JVM/Props.lean"} else "proofs"
    return "killed", by, "the build refuses it: " + ", ".join(sorted(files))


def prepare(suites=True):
    """Copy the model and the suites, and build the interpreter of the unchanged model."""
    for d in (WORK, SNAP, SUITEDIR):
        shutil.rmtree(d, ignore_errors=True)
    if os.path.exists(PROGRESS):
        os.remove(PROGRESS)
    os.makedirs(SNAP)
    for f in ["lakefile.toml", "lean-toolchain", "lake-manifest.json"]:
        shutil.copy(os.path.join(ROOT, f), SNAP)
    for d in ["JVM", "Run"]:
        shutil.copytree(os.path.join(ROOT, d), os.path.join(SNAP, d))
    if not suites:
        shutil.copytree(SNAP, WORK)
        r = lake(["build", "jvmrun", "JVM.Done", "JVM.Props"], 3600)
        if r.returncode != 0:
            sys.exit("baseline build failed:\n" + r.stdout + r.stderr)
        return
    for name, sub, prefix in SOURCES:
        d = os.path.join(SUITEDIR, name)
        os.makedirs(d)
        for ext in ("ir", "cases", "env", "expected"):
            shutil.copy(os.path.join(ROOT, "out", sub, prefix + "." + ext), os.path.join(d, "all." + ext))
    # the stages' case files, split over the interpreter processes
    for stage, name, per in STAGES:
        d = os.path.join(SUITEDIR, name)
        cases = read_cases(os.path.join(d, "all.cases"))
        if per is not None:
            long_methods = set()
            if name == "features" and os.path.exists(LONG):
                classes = set(open(LONG, encoding="utf-8").read().split())
                # (the harness's list of methods: number, class.method:descriptor, ...)
                for line in open(os.path.join(ROOT, "out", "feat", "subject.summary.tsv"), encoding="utf-8"):
                    f = line.split("\t")
                    if len(f) > 1 and f[1].split(".")[0].split("$")[0] in classes:
                        long_methods.add("m" + f[0])
            seen, keep = {}, []
            for cid, text in cases:
                method = cid.rsplit("_", 1)[0]
                seen[method] = seen.get(method, 0) + 1
                if seen[method] <= per and method not in long_methods:
                    keep.append((cid, text))
            cases = keep
        tag = "sample" if per is not None else "full"
        jobs = 1 if name == "bytecode" else JOBS
        for k in range(jobs):
            with open(os.path.join(d, f"{tag}.{k}.cases"), "w", encoding="utf-8") as f:
                f.write("".join(text for _, text in cases[k::jobs]))
        ids = {cid for cid, _ in cases}
        with open(os.path.join(d, f"{tag}.expected"), "w", encoding="utf-8") as f:
            for line in open(os.path.join(d, "all.expected"), encoding="utf-8"):
                if line.split(" ", 1)[0] in ids:
                    f.write(line)
    shutil.copytree(SNAP, WORK)
    r = lake(["build", "jvmrun", "JVM.Done", "JVM.Props"], 3600)
    if r.returncode != 0:
        sys.exit("baseline build failed:\n" + r.stdout + r.stderr)


def stage_files(stage):
    _, name, per = stage
    d = os.path.join(SUITEDIR, name)
    tag = "sample" if per is not None else "full"
    jobs = 1 if name == "bytecode" else JOBS
    return d, tag, jobs


def run_stage(stage, timeout, cap=True):
    """Counts of the comparison of one stage for the interpreter built in WORK; None with a
    reason if it did not finish."""
    d, tag, jobs = stage_files(stage)
    # Some mutants make the interpreter allocate without bound.  `ulimit -v` caps its memory on
    # Linux; macOS ignores that, and a time limit is long enough to take all the memory of the
    # machine: the interpreters are watched, and one that takes more than it may is killed at
    # once (scripts/guard.py).
    limit = f"ulimit -v {MEMORY_KB} 2>/dev/null; " if cap else ""
    procs = []
    for k in range(jobs):
        actual = os.path.join(WORK, f"actual.{k}")
        cmd = (f"ulimit -s 65520 2>/dev/null; {limit}exec nice -n {NICE} .lake/build/bin/jvmrun "
               f"{d}/all.ir {d}/{tag}.{k}.cases {d}/all.env > {actual}")
        # own process group, so that a mutant that never terminates is really killed on timeout
        procs.append(subprocess.Popen(["bash", "-c", cmd], cwd=WORK, stdout=subprocess.DEVNULL,
                                      stderr=subprocess.DEVNULL, start_new_session=True))
        GUARD.add(procs[-1].pid)
    deadline = time.time() + timeout
    why = ""
    for p in procs:
        try:
            rc = p.wait(timeout=max(0.1, deadline - time.time()))
            if rc != 0:
                why = why or ("memory" if GUARD.was_over(p.pid) else "crash")
        except subprocess.TimeoutExpired:
            why = "timeout"
    for p in procs:
        if p.poll() is None:
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
        GUARD.remove(p.pid)
    if GUARD.panic:
        sys.exit("the machine ran short of memory: the interpreters were stopped, and the campaign with them "
                 "(scripts/mutate.py --resume goes on from the last mutant that was finished)")
    if why:
        return None, why
    merged = os.path.join(WORK, "actual")
    with open(merged, "w", encoding="utf-8") as f:
        for k in range(jobs):
            f.write(open(os.path.join(WORK, f"actual.{k}"), encoding="utf-8").read())
    c = sh([sys.executable, os.path.join(ROOT, "scripts", "compare.py"), f"{d}/{tag}.expected", merged])
    return json.loads(c.stdout.strip().split("\n")[-1]), ""


def drop_envdep(stage):
    """Take out of the stage the cases whose outcome depends on the environment although the
    model's three standard environments agree on it (by chance: scripts/runcases.py finds
    out by running such a case in twelve more environments).  The model does not determine
    the outcome of such a case, so a mutant is not judged on it.  Returns how many."""
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import runcases
    from compare import agree, load
    d, tag, jobs = stage_files(stage)
    merged = os.path.join(WORK, "actual")
    exp_path = f"{d}/{tag}.expected"
    exp, act = load(exp_path), load(merged)
    # (what scripts/compare.py counts as a mismatch: an outcome of the model that is not the JVM's)
    suspects = {cid for cid, e in exp.items()
                if cid in act and act[cid].startswith(("ret", "threw")) and not act[cid].startswith("ret opaque")
                and not agree(e, act[cid])}
    cases = []
    for k in range(jobs):
        cur = None
        for line in open(f"{d}/{tag}.{k}.cases", encoding="utf-8"):
            if line.startswith("case "):
                cur = [line]
                cases.append(cur)
            elif cur is not None:
                cur.append(line)
    runcases.recheck(os.path.join(WORK, ".lake/build/bin/jvmrun"), f"{d}/all.ir", cases, f"{d}/all.env", merged, exp_path)
    now = load(merged)
    drop = {cid for cid in suspects if now.get(cid, "").startswith("envdep ")}
    if drop:
        kept = [l for l in open(exp_path, encoding="utf-8") if l.split(" ", 1)[0] not in drop]
        open(exp_path, "w", encoding="utf-8").write("".join(kept))
    return len(drop)


def killed_by(stage, base, timeout):
    """Does the stage tell the interpreter in WORK from the model (whose counts are `base`)?"""
    counts, why = run_stage(stage, timeout, cap=stage[1] == "bytecode")
    if counts is None:
        return True, why
    # A case tells the mutant from the model if the JVM's outcome, which the model gives, is no
    # longer what the mutant gives: in every test environment (agree), or — for a case whose
    # outcome depends on the environment — in the typical one (envdepTypical: the first test
    # environment answers what the machine of the tests answers, and both the model in that
    # environment and the expected outcomes of a campaign are fixed).  A case that only moves
    # from one of the two kinds to the other without leaving both is counted by the first term
    # (agreement in every environment lost) but not by the second.
    typical = max(0, base["agree"] + base["envdepTypical"] - counts["agree"] - counts["envdepTypical"])
    bad = counts["mismatch"] + counts["missing"] + max(0, base["agree"] - counts["agree"]) + typical
    return bad > 0, f"{bad} of {counts['cases']} cases differ"


def seeded_mutants(bugs):
    """The seeded bugs as mutants: each replaces one exact piece of a file of the model."""
    out = []
    for b in bugs:
        orig = open(os.path.join(SNAP, b["file"]), encoding="utf-8").read()
        if orig.count(b["find"]) != 1:
            sys.exit(f"seeded bug {b['name']}: the piece it replaces is not exactly once in {b['file']}")
        i = orig.index(b["find"])
        out.append({"file": b["file"], "line": orig.count("\n", 0, i) + 1, "def": b["name"], "op": "seeded:" + b["name"],
                    "from": b["find"], "to": b["replace"], "src": b["find"], "start": i, "end": i + len(b["find"]),
                    "col": i - orig.rfind("\n", 0, i) - 1})
    return out


def differing(stage):
    """The cases of the stage on which the interpreter in WORK no longer gives the JVM's outcome."""
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    from compare import agree, load
    d, tag, _ = stage_files(stage)
    exp, act = load(f"{d}/{tag}.expected"), load(os.path.join(WORK, "actual"))
    return sorted(cid for cid, e in exp.items() if cid not in act or not agree(e, act[cid]))


def proofs_only(only, only_file, only_lines, listed):
    """Which of the mutants does the build refuse — a proof about what they change, a
    statement of JVM/Props.lean, a type?  No suite is run: a mutant the build takes is not
    judged here."""
    prepare(suites=False)
    ms = mutants(SNAP)
    gaps = known_gaps()
    if listed:
        ms = [m for m in ms if gap_key(m) in gaps]
    if only_file:
        ms = [m for m in ms if m["file"] == only_file]
    if only_lines:
        ms = [m for m in ms if m["line"] in only_lines]
    if only:
        ms = [m for m in ms if only.search(m["op"])]
    print(f"{len(ms)} mutants", flush=True)
    out, count = [], collections.Counter()
    for i, m in enumerate(ms):
        path = os.path.join(WORK, m["file"])
        orig = open(os.path.join(SNAP, m["file"]), encoding="utf-8").read()
        open(path, "w", encoding="utf-8").write(orig[:m["start"]] + m["to"] + orig[m["end"]:])
        b = lake(["build", "jvmrun", "JVM.Done", "JVM.Props"], 1800)
        status, by, detail = refused(b, m) if b.returncode != 0 else ("builds", None, "")
        open(path, "w", encoding="utf-8").write(orig)
        count[by or status] += 1
        out.append({"key": list(gap_key(m)), "line": m["line"], "status": status, "by": by, "detail": detail})
        json.dump(out, open(os.path.join(MUT, "proofs.json"), "w"), indent=0, ensure_ascii=False)
        print(f"[{i + 1}/{len(ms)}] {status:8} {m['file']}:{m['line']} {m['op']}  ({by or ''}: {detail})", flush=True)
    lake(["build", "jvmrun", "JVM.Done", "JVM.Props"], 3600)
    print(json.dumps(dict(count)))
    return 0


def main():
    limit = None
    offset = 0
    only = None
    only_file = None
    resume = False
    only_lines = None
    seeded = None
    proofs = "--proofs" in sys.argv[1:]
    listed = "--listed" in sys.argv[1:]
    args = [a for a in sys.argv[1:] if a not in ("--proofs", "--listed")]
    while args:
        a = args.pop(0)
        if a == "--limit":
            limit = int(args.pop(0))
        elif a == "--offset":
            offset = int(args.pop(0))
        elif a == "--only":
            only = re.compile(args.pop(0))
        elif a == "--file":
            only_file = args.pop(0)
        elif a == "--resume":
            resume = True
        elif a == "--lines":
            only_lines = {int(x) for x in args.pop(0).split(",")}
        elif a == "--seeded":
            seeded = json.load(open(args.pop(0), encoding="utf-8"))["bugs"]
    if resume and not (os.path.isdir(SNAP) and os.path.isdir(WORK) and os.path.exists(PROGRESS)):
        sys.exit("nothing to resume: no interrupted campaign in out/mutation/")
    if proofs:
        return proofs_only(only, only_file, only_lines, listed)
    if not resume:
        prepare()
    else:
        for f in FILES:                    # a mutant may have been left in place
            shutil.copy(os.path.join(SNAP, f), os.path.join(WORK, f))
        r = lake(["build", "jvmrun", "JVM.Done"], 3600)
        if r.returncode != 0:
            sys.exit("baseline build failed:\n" + r.stdout + r.stderr)
    ms = mutants(SNAP) if seeded is None else seeded_mutants(seeded)
    if only_file:
        ms = [m for m in ms if m["file"] == only_file]
    if only_lines:
        ms = [m for m in ms if m["line"] in only_lines]
    equivalent = json.load(open(os.path.join(ROOT, "scripts", "mutation_equivalent.json")))["equivalent"]
    gaps = known_gaps()
    if only:
        ms = [m for m in ms if only.search(m["op"])]
    if limit:
        step = max(1, len(ms) // limit)     # deterministic, evenly spread sample
        ms = ms[offset % step::step][:limit]
    print(f"{len(ms)} mutants", flush=True)
    snap = snapshot_digest()
    done = {}
    if resume:
        lines = [json.loads(x) for x in open(PROGRESS, encoding="utf-8") if x.strip()]
        if not lines or lines[0].get("snapshot") != snap:
            sys.exit("cannot resume: out/mutation/ is not the snapshot the interrupted campaign worked on")
        for r in lines[1:]:
            done[(r["file"], r["start"], r["end"], r["to"])] = r
        print(f"resuming: {len(done)} mutants already decided", flush=True)
    else:
        with open(PROGRESS, "w", encoding="utf-8") as f:
            f.write(json.dumps({"snapshot": snap}) + "\n")
    base, timeouts = {}, {}
    for stage in STAGES:
        t = time.time()
        counts, why = run_stage(stage, 7200, cap=False)
        if counts is not None and counts["mismatch"] > 0:
            dropped = drop_envdep(stage)
            if dropped:
                print(f"baseline {stage[0]}: {dropped} cases taken out (their outcome depends on the environment)", flush=True)
                counts, why = run_stage(stage, 7200, cap=False)
        if counts is None or counts["mismatch"] + counts["missing"] > 0:
            sys.exit(f"baseline does not pass on stage {stage[0]}: {why or counts}")
        base[stage[0]] = counts
        # a mutant that makes programs loop runs every case to the end of its fuel
        timeouts[stage[0]] = 3 * (time.time() - t) + 60
        print(f"baseline {stage[0]}: {counts}  ({time.time() - t:.0f} s)", flush=True)
    results = []
    t0 = time.time()
    for i, m in enumerate(ms):
        key = (m["file"], m["start"], m["end"], m["to"])
        if key in done:
            results.append(done[key])
            continue
        path = os.path.join(WORK, m["file"])
        orig = open(os.path.join(SNAP, m["file"]), encoding="utf-8").read()
        open(path, "w", encoding="utf-8").write(orig[:m["start"]] + m["to"] + orig[m["end"]:])
        b = lake(["build", "jvmrun", "JVM.Done"], 1800)
        if b.returncode != 0:
            status, by, detail = refused(b, m)
        else:
            status, by, detail = "survived", None, ""
            for stage in STAGES:
                if stage[0] == "java":
                    # the cheap stages are done: the properties, then the complete suites
                    pr = lake(["build", "JVM.Props"], 900)
                    if pr.returncode != 0:
                        status, by = "killed", "properties"
                        detail = {124: "the check of JVM/Props.lean takes too long",
                                  137: "the check of JVM/Props.lean takes too much memory"}.get(
                                      pr.returncode, "a statement of JVM/Props.lean fails")
                        break
                killed, detail = killed_by(stage, base[stage[0]], timeouts[stage[0]])
                if killed:
                    status, by = "killed", stage[0]
                    if seeded is not None:
                        m["differs"] = differing(stage)
                    break
        open(path, "w", encoding="utf-8").write(orig)
        if status == "survived":
            for e in equivalent:
                if equivalent_to(e, m):
                    status, detail = "equivalent", e["reason"]
        if status == "survived" and gap_key(m) in gaps:
            status, detail = "gap", "known not to be caught (scripts/mutation_gaps.json)"
        m2 = {k: m[k] for k in ("file", "line", "def", "op", "from", "to", "src", "start", "end", "col", "differs") if k in m}
        m2.update(status=status, killedBy=by, detail=detail)
        results.append(m2)
        with open(PROGRESS, "a", encoding="utf-8") as f:
            f.write(json.dumps(m2, ensure_ascii=False) + "\n")
        print(f"[{i + 1}/{len(ms)}] {status:8} {m['file']}:{m['line']} {m['op']}  ({by or ''}: {detail})", flush=True)
    lake(["build", "jvmrun", "JVM.Done"], 1800)
    # survivors recorded earlier may have been documented as equivalent since
    for r in results:
        if r["status"] == "survived":
            for e in equivalent:
                if equivalent_to(e, r):
                    r["status"], r["detail"] = "equivalent", e["reason"]
        if r["status"] == "survived" and "col" in r and gap_key(r) in gaps:
            r["status"], r["detail"] = "gap", "known not to be caught (scripts/mutation_gaps.json)"
    valid = [r for r in results if r["status"] != "invalid"]
    killed = [r for r in valid if r["status"] == "killed"]
    equiv = [r for r in valid if r["status"] == "equivalent"]
    listed = [r for r in valid if r["status"] == "gap"]
    survived = [r for r in valid if r["status"] == "survived"]
    names = ["bytecode", "direct", "java", "features", "subject", "preview", "properties", "proofs"]
    summary = {"mutants": len(results), "invalid": len(results) - len(valid), "valid": len(valid),
               "killed": len(killed), "equivalent": len(equiv), "gaps": len(listed), "survived": len(survived),
               "killedBy": {n: sum(1 for r in killed if (r["killedBy"] or "").split(" ")[0] == n) for n in names},
               "score": round(len(killed) / len(valid), 4) if valid else None,
               "scoreExcludingEquivalent": round(len(killed) / (len(valid) - len(equiv)), 4) if len(valid) > len(equiv) else None,
               "seconds": round(time.time() - t0), "snapshot": snap}
    # only a complete campaign may be reported as the mutation score
    partial = bool(limit or only or only_file or only_lines or os.environ.get("MUTATION_SUITES"))
    name = "report.partial.json" if partial else "report.json"
    summary["complete"] = not partial
    summary["suites"] = [s[0] for s in SOURCES]
    json.dump({"summary": summary, "mutants": results},
              open(os.path.join(MUT, name), "w"), indent=1, ensure_ascii=False)
    print(json.dumps(summary))
    for r in survived:
        print(f"SURVIVED {r['file']}:{r['line']} [{r['op']}] {r['from']!r} -> {r['to']!r}\n    {r['src']}")
    return 1 if survived else 0


if __name__ == "__main__":
    sys.exit(main())
