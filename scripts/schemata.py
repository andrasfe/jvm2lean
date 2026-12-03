#!/usr/bin/env python3
"""Mutants of the model as switches in one interpreter: which a test reaches, which it catches.

scripts/mutate.py builds an interpreter for every mutant: a quarter of an hour each, so a
campaign takes a sample.  This script puts the mutants into one copy of the model, each behind
a switch that is off (scripts/schemata/Mutant.lean), and builds one interpreter from it, which

  * runs the suites as the model does, and records for every case which switches it came by
    (a mutant no case comes by is caught by none: the model has code there that no test reaches);
  * runs a case with one switch on: the mutant, without another build.

A mutant is judged as scripts/mutate.py judges it — a case catches it if the JVM's outcome,
which the model gives, is no longer what the mutant gives —, on the cases that come by its
switch.  What this script says is where tests are missing; the gate of the pipeline remains
scripts/mutate.py, which builds what it judges.

Not every mutant can be a switch: one that does not type-check next to the original (a change
of a pattern, of a bit width), or one that is the same as another, is left to mutate.py.

  scripts/schemata.py build              the copy with the switches, and its interpreter (out/schemata)
  scripts/schemata.py cover [suite ...]  the suites in the copy: outcomes, and switches per case
  scripts/schemata.py judge [--only N,N] the mutants on the cases that come by them
  scripts/schemata.py report             what was found
  scripts/schemata.py gaps               write the list of what is not caught (scripts/mutation_gaps.json)
Prerequisite: the suites have been run (as for mutate.py).
"""
import collections
import glob
import importlib.util
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "out", "schemata")
WORK = os.path.join(OUT, "work")
# The model as it was when the copy was built: the mutants, their numbers and the statements
# are those of this snapshot, whatever happens to the working tree while suites and judges run.
SNAP = os.path.join(OUT, "snap")
JOBS = int(os.environ.get("MUTATION_JOBS", "2"))

_spec = importlib.util.spec_from_file_location("mutate", os.path.join(ROOT, "scripts", "mutate.py"))
mutate = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mutate)
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import compare  # noqa: E402
import guard as guard_mod  # noqa: E402
# (JVM2LEAN_NICE: the niceness of the processes started here; 0 unless set)
NICE = os.environ.get("JVM2LEAN_NICE", "0")

# Every interpreter this script starts is registered here: one that takes more memory than it
# may is killed at once (scripts/guard.py) — a mutant can allocate without end.
GUARD = None


def the_guard():
    global GUARD
    if GUARD is None:
        guard_mod.check_before_start()
        GUARD = guard_mod.Guard()
    return GUARD

# ---------------------------------------------------------------------------------------------
# What a mutant is as a switch.  An edit of the text of the copy:
#   ("wrap", start, end, to)       the term at [start, end) becomes  (mutC% n (term) (to))
#   ("not", start, end)            the condition at [start, end) becomes  (mutNot% n (cond))
#   ("token", start, end, text)    the token at [start, end) becomes `text` (with {n} for the number)
#   ("method", start, end, f, g)   the method call `.f ` at [start, end) may call g instead
#   ("insert", at, at, text)       `text` (with {n}) is put in at a position
# A mutant may need several (`special_edits`).  `None`: this script has no switch for the mutant.

INFIX = {"arith:+→-": ("+", "-"), "arith:-→+": ("-", "+"), "arith:*→+": ("*", "+"), "fp:/→*": ("/", "*"),
         "fp:%→/": ("%", "/"), "fp:==→!=": ("==", "!="), "fp:!=→==": ("!=", "=="), "fp:≥→>": ("≥", ">"),
         "fp:>→≥": (">", "≥"), "fp:<→≤": ("<", "≤"), "fp:≤→<": ("≤", "<"), "bool:and→or": ("&&", "||"),
         "bool:or→and": ("||", "&&"), "bit:and→or": ("&&&", "|||"), "bit:or→and": ("|||", "&&&"),
         "bit:xor→and": ("^^^", "&&&"), "shift:shl→ushr": ("<<<", ">>>"), "shift:ushr→shl": (">>>", "<<<"),
         "bounds:<→≤": ("<", "≤")}
METHOD = {"shift:arith→logical": ("sshiftRight", "ushiftRight"), "div:signed→unsigned": ("sdiv", "udiv"),
          "rem:signed→unsigned": ("srem", "umod"), "rem:trunc→floor": ("srem", "smod"), "div→rem": ("sdiv", "srem"),
          "rem→div": ("srem", "sdiv"), "cmp:slt→sle": ("slt", "sle"), "cmp:sle→slt": ("sle", "slt"),
          "cmp:slt→ult": ("slt", "ult"), "cmp:sle→ule": ("sle", "ule"), "bounds:negative size check": ("slt", "sle")}
# the whole match is a term, and so is what the mutant puts there
WHOLE = {"mask:31→63", "mask:63→31", "mask:31→32", "const:0→1 (32)", "const:1→0 (32)", "const:0→1 (64)", "const:-1→1",
         "fp:format 32→64", "fp:format 64→32", "fp:op add→sub", "fp:op sub→add", "fp:op mul→div", "fp:op div→mul",
         "fp:op rem→div", "fp:op cmpl→cmpg", "fp:op cmpg→cmpl", "env:same answer every time",
         "string:never interned", "string:coder", "monitor:no entry", "monitor:no exit", "dispatch:no selection",
         "init:skip what comes first", "handler:first row always", "array:no narrowing on store",
         "sys:drop message", "fp:no canonicalisation", "operands:swap (binary helper)", "cond:swap operands",
         "call:argument order", "call:long takes one slot", "call:double takes one slot", "lcmp:swap result",
         "out:wrong stream",
         "cond:swap operands (sle)", "cond:swap operands (gt)", "cond:swap operands (ge)"}
# (regex of the part of the match that is a term, what the mutant puts there: text, or a function of the regex match)
PART = {
    "bool:true→false": (r"true$", "false"), "bool:false→true": (r"false$", "true"),
    "bool:some false→true": (r"false$", "true"), "fp:NaN is ordinary": (r"true$", "false"),
    "fp:const 2→1": (r"^2", "1"), "fp:const -1→-2": (r"1$", "2"), "fp:const +1→+2": (r"1$", "2"),
    "pc:+1→+2": (r"1$", "2"), "fp:const 5→4": (r"5$", "0"),
    "sys:arithmetic→nullPointer": (r"\.arithmetic$", ".nullPointer"), "sys:nullPointer→arrayIndex": (r"\.nullPointer$", ".arrayIndex"),
    "sys:arrayIndex→nullPointer": (r"\.arrayIndex$", ".nullPointer"),
    "sys:negativeArraySize→arrayIndex": (r"\.negativeArraySize$", ".arrayIndex"),
    "sys:classCast→arrayStore": (r"\.classCast$", ".arrayStore"), "sys:arrayStore→classCast": (r"\.arrayStore$", ".classCast"),
    "sys:illegalMonitorState→nullPointer": (r"\.illegalMonitorState$", ".nullPointer"),
    "exn:arithmetic→nullPointer": (r"^JExn\.arithmetic", "JExn.nullPointer"),
    "exn:nullPointer→arrayIndex": (r"^JExn\.nullPointer", "JExn.arrayIndex"),
    "exn:arrayIndex→nullPointer": (r"^JExn\.arrayIndex", "JExn.nullPointer"),
    "exn:negativeArraySize→arrayIndex": (r"^JExn\.negativeArraySize", "JExn.arrayIndex"),
    "heap:allocation address": (r"h\.size", "(h.size + 1)"), "heap:put wrong address": (r"a$", "(a + 1)"),
    "array:length+1": (r"n\.toNat$", "(n.toNat + 1)"), "array:arraylength+1": (r"n$", "(n + 1)"),
    "array:index+1": (r"i\.toNat$", "(i.toNat + 1)"), "array:store index+1": (r"i\.toNat$", "(i.toNat + 1)"),
    "field:index+1": (r"idx$", "(idx + 1)"), "field:read index+1": (r"idx", "(idx + 1)"),
    "locals:store off by one": (r"n$", "(n + 1)"), "locals:load off by one": (r"n$", "(n + 1)"),
    "mirror:new object every time": (r"h\.mirrors\.lookup t", "(none : Option Nat)"),
    "array:double flag": (r"(true|false)", lambda g: "false" if g.group(1) == "true" else "true"),
    "array:double flag (deref)": (r"(true|false)", lambda g: "false" if g.group(1) == "true" else "true"),
    "array:ignore double flag": (r"decide \(d = dbl\)", "true"),
    "return:no narrowing": (r"\(storeNorm k v\)", "v"),
    "exn:drop message": (r"\(\.some s\)", ".none"), "exn:invent message": (r"\.none", '(.some "")'),
    "bool:negate ifnonnull": (r"\(!e\)", "e"),
    "fp:drop sign": (r"\([^()]*\)$", "false"), "fp:sticky always 0": (r"1$", "0"),
    "fp:tie rounds up": (r"t % 2 == 1", "true"), "fp:truncate instead of round": (r"t \+ 1", "t"),
    "fp:unordered sign": (r"\(-1\)$", "1"), "fp:unordered sign (g)": (r"1$", "(-1)"),
    "fp:drop neg": (r"\(F(32|64)\.neg a\)", "a"), "fp:min→max": (r"^min", "max"), "fp:max→min": (r"^max", "min"),
    "fp:raw bits of NaN allowed": (r"F(32|64)\.isNaN v", "false"),
}
# the condition in the match that the mutant negates
NEGATE = {"bool:negate condition": r"[a-z]\w*\.isCat2", "bool:negate ok": r"ok kind", "init:test reversed": r"h\.started c",
          "fp:swap if branches (sign)": r"(?<=if )neg", "bool:negate eq flag": r"(?<=bif )eq"}


def edit_of(m):
    op, s, text = m["op"], m["start"], m["from"]
    if op in INFIX:
        a, b = INFIX[op]
        i = text.find(a)
        if i < 0:
            return None
        return ("token", s + i, s + i + len(a), a + "⟪{n}⟫" + b, b)
    if op in METHOD:
        f, g = METHOD[op]
        i = text.find("." + f + " ")
        if i < 0:
            return None
        return ("method", s + i + 1, s + i + 1 + len(f), f, g)
    if op == "bool:negate decide":
        return ("token", s, s + len("decide"), "mutDecideNot {n}", "!")
    if op in ("bool:drop negation", "bool:drop negation (slt)"):
        return ("token", s, s + 1, "!⟪{n}⟫", "")
    if op == "ext:sign→zero (32)" or op == "ext:sign→zero (64)":
        return ("token", s, s + len("signExtend"), "mutSignZero {n}", "setWidth")
    if op == "ext:zero→sign (32)":
        return ("token", s, s + len("setWidth"), "mutZeroSign {n}", "signExtend")
    if op in WHOLE:
        return ("wrap", s, m["end"], m["to"])
    if op in PART:
        pat, to = PART[op]
        g = re.search(pat, text)
        if not g:
            return None
        return ("wrap", s + g.start(), s + g.end(), to(g) if callable(to) else to)
    if op in NEGATE:
        g = re.search(NEGATE[op], text)
        if not g:
            return None
        return ("not", s + g.start(), s + g.end())
    return None


TOKEN = re.compile(r"[\w'.]+|::|\S")
SWAPS = {"stack:swap adjacent", "operands:swap (pattern)", "operands:swap (long pattern)",
         "fp:operands swap (float pattern)", "fp:operands swap (double pattern)"}
ARMS = {"type:array covariance off", "call:drop return value", "call:exception swallowed", "locals:set wrong slot"}
WIDTH = re.compile(r"\(([\w.]+)\.setWidth (8|16)\)\.(signExtend|setWidth) 32")


def special_edits(m, text):
    """The edits of a mutant that changes more than one term, or a pattern (None: no switch)."""
    op, s, e, frm, to = m["op"], m["start"], m["end"], m["from"], m["to"]
    ls = text.rfind("\n", 0, s) + 1
    le = text.find("\n", s)
    line = text[ls:le]
    if op in ("type:subclass test reversed", "type:subtype test reversed") and frm.startswith("."):
        g = re.search(r"[\w.]+$", text[ls:s])          # the term the method is called on
        return [("wrap", s - len(g.group(0)), e, g.group(0) + to)] if g else None
    if op in ("width:8→16", "width:16→8"):
        for g in WIDTH.finditer(line):
            if g.start() <= s - ls and e - ls <= g.end():
                other = "16" if g.group(2) == "8" else "8"
                return [("wrap", ls + g.start(), ls + g.end(), f"({g.group(1)}.setWidth {other}).{g.group(3)} 32")]
        return None
    if op in ("branch:swap targets", "switch:jump to default on match"):
        if not (frm.startswith("then ") and to.startswith("then ") and frm.count(" else ") == 1 and to.count(" else ") == 1):
            return None
        (a, b), (c, d) = frm[5:].split(" else "), to[5:].split(" else ")
        out = []
        if a != c:
            out.append(("wrap", s + 5, s + 5 + len(a), c))
        if b != d:
            out.append(("wrap", e - len(b), e, d))
        return out or None
    if op in ARMS:
        f, t = re.match(r"\| (.*?) => (.*)$", frm, re.S), re.match(r"\| (.*?) => (.*)$", to, re.S)
        if not f or not t or "\n" in frm:
            return None
        pf, pt = TOKEN.findall(f.group(1)), TOKEN.findall(t.group(1))
        if len(pf) != len(pt) or any(x != y and "_" not in (x, y) for x, y in zip(pf, pt)):
            return None
        out = [("wrap", s + f.start(2), e, t.group(2))]
        if pf != pt:
            # the pattern that names what either body uses
            spans = [g.span() for g in TOKEN.finditer(f.group(1))]
            for (a, b), x, y in zip(spans, pf, pt):
                if x != y and x == "_":
                    out.append(("token", s + f.start(1) + a, s + f.start(1) + b, y, ""))
        return out
    if op in SWAPS:
        ft, tt = list(TOKEN.finditer(frm)), TOKEN.findall(to)
        if len(ft) != len(tt):
            return None
        d = [i for i, (x, y) in enumerate(zip(ft, tt)) if x.group(0) != y]
        if len(d) != 2 or ft[d[0]].group(0) != tt[d[1]] or ft[d[1]].group(0) != tt[d[0]]:
            return None
        x, y = ft[d[0]].group(0), ft[d[1]].group(0)
        if not (re.fullmatch(r"[A-Za-z_]\w*'?", x) and re.fullmatch(r"[A-Za-z_]\w*'?", y)):
            return None
        arrow = line.find("=>")
        if line.lstrip().startswith("|") and 0 <= s - ls < arrow:
            # in a pattern: the two names are bound the other way round — what follows the
            # arrow sees them exchanged
            return [("insert", ls + arrow + 2, ls + arrow + 2,
                     f" let {x}_ := mutC% {{n}} {x} {y}; let {y} := mutC% {{n}} {y} {x}; let {x} := {x}_;")]
        return [("wrap", s + ft[d[0]].start(), s + ft[d[0]].end(), y), ("wrap", s + ft[d[1]].start(), s + ft[d[1]].end(), x)]
    return None


def plan_edits(text, ms):
    """The edits of one file: (mutants with a switch: number -> index in ms; text of the copy;
    for every mutant why it has none, or the number of the mutant it is the same as)."""
    edits = []
    why = {}
    several = {}                        # mutants with more than one edit, or an edit of their own kind
    for k, m in enumerate(ms):
        e = edit_of(m)
        if e is None:
            es = special_edits(m, text)
            if not es:
                why[k] = "no switch for this kind of mutant"
                continue
            several[k] = es
            edits.extend((k, x) for x in es)
            continue
        if e[0] == "method" and (e[1] < 2 or not re.match(r"[\w)\]]", text[e[1] - 2])):
            why[k] = "a method that is not called on a term before it"
            continue
        if e[0] == "token" and e[3].startswith(("mutSignZero", "mutZeroSign")) and text[e[1] - 1] != ".":
            why[k] = "an extension that is not called as a method"
            continue
        edits.append((k, e))
    # one switch per change: two mutants that change the same piece of text to the same text are one
    same = {}
    kept = []
    for k, e in edits:
        if k in several:
            kept.append((k, e))
            continue
        key = (e[0], e[1], e[2]) + ((e[3],) if e[0] == "wrap" else (e[4],) if e[0] in ("token", "method") else ())
        if key in same:
            why[k] = ("same as", same[key])
        else:
            same[key] = k
            kept.append((k, e))
    # edits that touch the same text: tokens and methods on one span are combined; wraps are
    # nested; anything that overlaps another without being inside it is left out
    by_span = collections.defaultdict(list)
    for k, e in kept:
        by_span[(e[1], e[2])].append((k, e))
    spans = sorted(by_span)
    ok_spans = []
    for a, b in spans:
        kinds = {e[0] for _, e in by_span[(a, b)]}
        if len(kinds) > 1 and kinds != {"wrap", "not"}:
            for k, _ in by_span[(a, b)][1:]:
                why[k] = "another mutant changes the same text in another way"
            by_span[(a, b)] = by_span[(a, b)][:1]
        if "token" in kinds and len(by_span[(a, b)]) > 1:
            for k, _ in by_span[(a, b)][1:]:
                why[k] = "another mutant changes the same token"
            by_span[(a, b)] = by_span[(a, b)][:1]
        clash = [(c, d) for c, d in ok_spans if c < b and a < d and not ((c <= a and b <= d) or (a <= c and d <= b))]
        if clash:
            for k, _ in by_span[(a, b)]:
                why[k] = "overlaps another mutant's text"
            continue
        ok_spans.append((a, b))
    # a mutant with several edits has all of them, or no switch
    for k, es in several.items():
        if not all((x[1], x[2]) in ok_spans and (k, x) in by_span[(x[1], x[2])] for x in es):
            why[k] = "overlaps another mutant's text"
            for x in es:
                by_span[(x[1], x[2])] = [y for y in by_span[(x[1], x[2])] if y[0] != k]
    ok_spans = [sp for sp in ok_spans if by_span[sp]]
    switch = {}
    events = collections.defaultdict(lambda: {"close": [], "open": [], "replace": None, "insert": []})
    for a, b in ok_spans:
        group = by_span[(a, b)]
        kind = group[0][1][0]
        if kind == "insert":
            for k, e in group:
                switch[k] = e
                events[a]["insert"].append((k, e[3]))
        elif kind == "token":
            k, e = group[0]
            switch[k] = e
            events[a]["replace"] = (b, ("token", k, e[3]))
        elif kind == "method":
            for k, e in group:
                switch[k] = e
            events[a]["replace"] = (b, ("method", group[0][1][3], [(k, e[4]) for k, e in group]))
        else:
            for k, e in group:
                switch[k] = e
                events[a]["open"].append((b - a, k, e[0]))
                events[b]["close"].append((b - a, k, e[0], e[3] if e[0] == "wrap" else None))
    return events, switch, why


def render(text, events, number):
    """The text of the copy; `number`: index of a mutant -> the number of its switch."""
    out, pos = [], 0
    for p in sorted(events):
        ev = events[p]
        if p < pos:
            raise AssertionError("an edit inside a replaced token")
        out.append(text[pos:p])
        pos = p
        # what ends here: the innermost first
        for length, k, kind, to in sorted(ev["close"], key=lambda c: (c[0], -c[1])):
            out.append(f") ({to}))" if kind == "wrap" else "))")
        # what begins here: the outermost first
        for k, what in ev["insert"]:
            out.append(what.replace("{n}", str(number[k])))
        for length, k, kind in sorted(ev["open"], key=lambda c: (-c[0], c[1])):
            out.append(f"(mutC% {number[k]} (" if kind == "wrap" else f"(mutNot% {number[k]} (")
        if ev["replace"]:
            end, what = ev["replace"]
            if what[0] == "token":
                out.append(what[2].replace("{n}", str(number[what[1]])))
            else:
                out.append("mutM [" + ", ".join(f"({number[k]}, BitVec.{g})" for k, g in what[2]) + f"] BitVec.{what[1]}")
            pos = end
    out.append(text[pos:])
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# The copy

MAIN_PLAN = '''      -- (scripts/schemata.py) JVMRUN_MUTBOOT=<file>: the switches the start-up came by
      mutRecord.set false
      match (← IO.getEnv "JVMRUN_MUTBOOT") with
      | some bootFile =>
        let hits ← mutHits.get
        IO.FS.writeFile bootFile (" ".intercalate (((List.range hits.size).filter fun i => hits.get! i != 0).map toString) ++ "\\n")
      | none => pure ()
      -- JVMRUN_MUTPLAN=<file>: lines `<mutant> <case> <fuel>`: the case with the mutant's switch on
      match (← IO.getEnv "JVMRUN_MUTPLAN") with
      | some planFile =>
        let byId : Std.HashMap String Case := cases.foldl (fun m c => m.insert c.id c) {}
        -- JVMRUN_MUTBASE=<file>: the outcomes with every switch off.  A line with `1` at its
        -- end is of a case that agrees with the JVM in every environment: another outcome
        -- catches the mutant, and its other lines are left out.
        let model : Std.HashMap String String ← match (← IO.getEnv "JVMRUN_MUTBASE") with
          | some f => do
            pure ((← IO.FS.lines f).foldl (fun (m : Std.HashMap String String) l => m.insert ((l.splitOn " ").headD "") l) {})
          | none => pure {}
        out.putStrLn "ready"
        out.flush
        let mut caught : Std.HashSet String := {}
        for line in (← IO.FS.lines planFile) do
          match line.splitOn " " with
          | [m, cid, fuel, stop] =>
            if caught.contains m then continue
            match byId[cid]? with
            | some c =>
              -- (the switch stays on until the next line sets another: the outcome is
              -- computed while it is on, wherever the compiler puts the computation)
              mutActive.set m.toNat!
              let r ← IO.lazyPure fun _ => runCaseSwitched m.toNat! envs { c with fuel := fuel.toNat! }
              out.putStrLn s!"{m} {r}"
              out.flush
              if stop == "1" && model[cid]? != some r then caught := caught.insert m
            | none => pure ()
          | _ => pure ()
        return 0
      | none => pure ()
      -- JVMRUN_MUTCOVER=<file> (with JVMRUN_MUTSITES=<n>): the switches every case comes by
      match (← IO.getEnv "JVMRUN_MUTCOVER") with
      | some coverFile =>
        let n := ((← IO.getEnv "JVMRUN_MUTSITES").getD "0").toNat!
        let cover ← IO.FS.Handle.mk coverFile .write
        -- (the switches the start-up came by are those of nearly every case: they are not
        -- listed case by case)
        let boot ← mutHits.get
        for c in cases do
          mutHits.set (ByteArray.mk (Array.replicate (n + 1) 0))
          mutRecord.set true
          let t0 ← IO.monoMsNow
          let r ← IO.lazyPure fun _ => (runCase envs c).1
          -- (the outcome is written — and so computed — before the recording stops)
          out.putStrLn r
          out.flush
          mutRecord.set false
          let ms := (← IO.monoMsNow) - t0
          let hits ← mutHits.get
          let ids := (List.range hits.size).filter fun i => hits.get! i != 0 && (boot.size ≤ i || boot.get! i == 0)
          cover.putStrLn s!"{c.id} {ms} {" ".intercalate (ids.map toString)}"
          cover.flush
        return 0
      | none => pure ()
'''
MAIN_PROPS = '''  -- (scripts/schemata.py) JVMRUN_PROPS: the statements of JVM/Props.lean that `decide` proves,
  -- evaluated — with the switch of JVMRUN_MUTANT on, if there is one: those that do not hold
  if (← IO.getEnv "JVMRUN_PROPS").isSome then
    let out ← IO.getStdout
    for (name, check) in JVM.Props.propChecks do
      let ok ← IO.lazyPure fun _ => check ()
      unless ok do
        out.putStrLn s!"fails {name}"
        out.flush
    mutRecord.set false
    match (← IO.getEnv "JVMRUN_MUTBOOT") with
    | some bootFile =>
      let hits ← mutHits.get
      IO.FS.writeFile bootFile (" ".intercalate (((List.range hits.size).filter fun i => hits.get! i != 0).map toString) ++ "\\n")
    | none => pure ()
    out.putStrLn "props done"
    return 0
'''
MAIN_HELPER = '''/-- (scripts/schemata.py) A case with the switch of a mutant on.  The number of the switch is
    an argument so that two runs of one case with two switches are two computations for the
    compiler, which takes `runCase` for a function of its arguments alone. -/
@[noinline] def runCaseSwitched (_switch : Nat) (envs : List TestEnv) (c : Case) : String := (runCase envs c).1

'''


TOP = re.compile(r"^(/--|/-!|@\[|private |protected |theorem |lemma |def |abbrev |instance |structure |inductive |"
                 r"namespace |end |open |section |variable |set_option |macro |syntax |attribute |mutual|#|"
                 r"noncomputable |unsafe |partial |opaque |example |initialize |deriving |local |scoped |export )")
THEOREM = re.compile(r"^(private |protected )?(theorem|lemma)\s")


def theorem_at(lines, line):
    """The theorem whose text has line `line` (from 1): (first, last line), or None."""
    k = line - 1
    while k >= 0 and not TOP.match(lines[k]):
        k -= 1
    # (attributes and a doc comment come before `theorem`)
    while k >= 0 and not THEOREM.match(lines[k]):
        if not lines[k].startswith(("@[", "/--", "private ", "protected ")) or k + 1 >= len(lines):
            return None
        k += 1
        if k > line - 1:
            return None
    if k < 0:
        return None
    e = k + 1
    while e < len(lines) and not TOP.match(lines[e]):
        e += 1
    if not (k <= line - 1 < e):
        return None
    return k + 1, e


def without_proof(lines, first, last):
    """The theorem at lines first..last (from 1) with `sorry` for its proof, in as many lines."""
    text = "\n".join(lines[first - 1:last])
    depth, cut = 0, None
    i = text.index("theorem") if "theorem" in text else 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            cut = i
            break
        elif depth == 0 and text.startswith("\n  | ", i):
            cut = i
            break
        i += 1
    if cut is None:
        return None
    new = text[:cut].rstrip() + " := by sorry"
    new += "\n" * (text.count("\n") - new.count("\n"))
    return new.split("\n")


PROP = re.compile(r"\Atheorem\s+([\w.']+)\s*:\s*(.*?)\s*:=\s*by\s+decide\s*\Z", re.S)


def prop_checks(text):
    """JVM/Props.lean as a module of the copy: every statement that `decide` proves (one
    without variables) as a function that evaluates it, and the list of them.  What the
    kernel does once for the model, the copy's interpreter does for a mutant: a statement that
    comes out false is one whose proof the mutant breaks.  Returns (text, names, left out)."""
    text = re.sub(r"/--.*?-/\n", "", text, flags=re.S)        # (documentation of what is left out)
    lines = text.split("\n")
    out, names, left = [], [], []
    k = 0
    while k < len(lines):
        if not THEOREM.match(lines[k]):
            out.append(lines[k])
            k += 1
            continue
        e = k + 1
        while e < len(lines) and lines[e].strip() and not TOP.match(lines[e]):
            e += 1
        m = PROP.match("\n".join(lines[k:e]).strip())
        if m:
            name = m.group(1)
            names.append(name)
            out.append(f"@[noinline] def chk_{name} (_ : Unit) : Bool := decide ({m.group(2)})")
        else:
            left.append(lines[k].split()[1])
        k = e
    text = "\n".join(out)
    end = "end JVM.Props"
    assert text.count(end) == 1, "JVM/Props.lean is not as this script knows it"
    listed = "def propChecks : List (String × (Unit → Bool)) :=\n  [" + ",\n   ".join(f'("{n}", chk_{n})' for n in names) + "]\n\n"
    text = text.replace(end, listed + end)
    imp = "import JVM.Native\n"
    assert text.count(imp) == 1, "JVM/Props.lean is not as this script knows it"
    # (a check is computed when it is called, not when the program starts)
    text = text.replace(imp, imp + "\nset_option compiler.extract_closed false\n")
    return text, names, left


def stamp_of(ms):
    """What tells one model's mutants from another's: the numbers of the switches go by it."""
    import hashlib
    h = hashlib.sha256()
    for m in ms:
        h.update(repr((m["file"], m["start"], m["end"], m["to"])).encode())
    return h.hexdigest()[:16]


def load_state():
    p = os.path.join(OUT, "state.json")
    return json.load(open(p)) if os.path.exists(p) else {"excluded": {}}


def save_state(st):
    json.dump(st, open(os.path.join(OUT, "state.json"), "w"), indent=1, ensure_ascii=False)


def write_copy(ms, excluded, sorried=None):
    """Write the copy with a switch for every mutant that is not excluded: returns
    (index of a mutant -> why it has no switch, or ("same as", index))."""
    os.makedirs(WORK, exist_ok=True)
    sorried = sorried or {}
    for f in ["lakefile.toml", "lean-toolchain", "lake-manifest.json"]:
        if os.path.exists(os.path.join(ROOT, f)):
            shutil.copy(os.path.join(ROOT, f), WORK)
    why_all = {}
    for d in ["JVM", "Run"]:
        os.makedirs(os.path.join(WORK, d), exist_ok=True)
        for name in os.listdir(os.path.join(ROOT, d)):
            if not name.endswith(".lean"):
                continue
            rel = d + "/" + name
            text = open(os.path.join(SNAP if rel in mutate.FILES else ROOT, rel), encoding="utf-8").read()
            if rel in mutate.FILES:
                idx = [i for i, m in enumerate(ms) if m["file"] == rel and str(i) not in excluded]
                events, switch, why = plan_edits(text, [ms[i] for i in idx])
                for k, w in why.items():
                    why_all[idx[k]] = ("same as", idx[w[1]]) if isinstance(w, tuple) else w
                number = {k: idx[k] + 1 for k in switch}
                text = render(text, events, number)
            # proofs of the copy that do not go through with the switches in what they are about
            # (they compare the model's definitions with others written like them): the copy
            # does without them — it is not the model, and its outcomes are compared with the
            # model's case by case (`cover`)
            if sorried.get(rel):
                ls = text.split("\n")
                for first, last in sorted(set(map(tuple, sorried[rel]))):
                    new = without_proof(ls, first, last)
                    if new is not None:
                        ls[first - 1:last] = new
                text = "\n".join(ls)
            if rel == "JVM/Float.lean":
                text = re.sub(r"^namespace JVM", "import JVM.Mutant namespace JVM", text, count=1, flags=re.M)
            if rel == "Run/Main.lean":
                b = "      -- JVMRUN_TIMES (a debugging aid): how long each case took, on standard error\n"
                assert text.count(b) == 1, "Run/Main.lean is not as this script knows it"
                text = text.replace(b, MAIN_PLAN + b)
                c = "def main (args : List String) : IO UInt32 := do\n"
                assert text.count(c) == 1, "Run/Main.lean is not as this script knows it"
                text = text.replace(c, MAIN_HELPER + c + MAIN_PROPS)
                i = "import Run.Text\n"
                assert text.count(i) == 1, "Run/Main.lean is not as this script knows it"
                text = text.replace(i, i + "import Run.PropChecks\n")
            path = os.path.join(WORK, rel)
            if not os.path.exists(path) or open(path, encoding="utf-8").read() != text:
                open(path, "w", encoding="utf-8").write(text)
    shutil.copy(os.path.join(ROOT, "scripts", "schemata", "Mutant.lean"), os.path.join(WORK, "JVM", "Mutant.lean"))
    checks, _, _ = prop_checks(open(os.path.join(SNAP, "JVM", "Props.lean"), encoding="utf-8").read())
    path = os.path.join(WORK, "Run", "PropChecks.lean")
    if not os.path.exists(path) or open(path, encoding="utf-8").read() != checks:
        open(path, "w", encoding="utf-8").write(checks)
    return why_all


def lake(args, timeout=7200):
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = os.environ.get("JVM2LEAN_THREADS", "3")
    # (every process of the build under the memory guard: scripts/guarded.py)
    return subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "guarded.py"), "--timeout", str(timeout),
                           "nice", "-n", NICE, "lake"] + args, cwd=WORK, timeout=timeout + 300, env=env,
                          capture_output=True, text=True)


def take_snapshot():
    os.makedirs(os.path.join(SNAP, "JVM"), exist_ok=True)
    for f in list(mutate.FILES) + ["JVM/Props.lean"]:
        shutil.copy(os.path.join(ROOT, f), os.path.join(SNAP, f))


def cmd_build(args):
    os.makedirs(OUT, exist_ok=True)
    take_snapshot()
    ms = mutate.mutants(SNAP)
    st = load_state()
    st["mutants"] = len(ms)
    lines_of = collections.defaultdict(lambda: collections.defaultdict(list))
    for i, m in enumerate(ms):
        lines_of[m["file"]][m["line"]].append(i)
    for a in args:                      # --exclude-def NAME: no switches in that definition
        pass
    drop_defs = [args[k + 1] for k, a in enumerate(args) if a == "--exclude-def"]
    for i, m in enumerate(ms):
        if m["def"] in drop_defs:
            st["excluded"][str(i)] = "in a definition that a proof of the copy needs as it is"
    for round_ in range(60):
        why = write_copy(ms, st["excluded"], st.setdefault("sorried", {}))
        st["why"] = {str(k): v for k, v in why.items()}
        save_state(st)
        t0 = time.time()
        r = lake(["build", "jvmrun"])
        errs = re.findall(r"^error: (?:\./)?([\w/]+\.lean):(\d+):(\d+): (.*)$", r.stdout + r.stderr, re.M)
        print(f"build {round_ + 1}: {'ok' if r.returncode == 0 else 'failed'}, {len(errs)} errors, {round(time.time() - t0)} s", flush=True)
        if r.returncode == 0:
            with_switch = [i for i in range(len(ms)) if str(i) not in st["excluded"] and i not in why]
            st["switches"] = with_switch
            st["stamp"] = stamp_of(ms)
            save_state(st)
            print(f"{len(ms)} mutants: {len(with_switch)} are switches, {len(st['excluded'])} do not compile as one, "
                  f"{len(why)} have none (or are the same as another)")
            return 0
        open(os.path.join(OUT, "build.log"), "w").write(r.stdout + r.stderr)
        newly = 0
        unplaced = []
        for f, line, col, msg in errs:
            line = int(line)
            # the switches on the line of the error — or, if it has none, on the nearest line before it
            for back in range(0, 40):
                here = [i for i in lines_of.get(f, {}).get(line - back, []) if str(i) not in st["excluded"] and i not in why]
                if here:
                    for i in here:
                        st["excluded"][str(i)] = "does not compile as a switch: " + msg[:120]
                        newly += 1
                    break
            else:
                # no switch to blame: a proof about what has switches now
                at = os.path.join(SNAP if f in mutate.FILES else ROOT, f)
                # (an error in a file the copy alone has — the statements as checks — is not a proof to leave out)
                src = open(at, encoding="utf-8").read().split("\n") if os.path.exists(at) else []
                th = theorem_at(src, line) if src else None
                if th and list(th) not in st["sorried"].get(f, []):
                    st["sorried"].setdefault(f, []).append(list(th))
                    newly += 1
                elif not th:
                    unplaced.append((f, line, col, msg))
        save_state(st)
        if not newly:
            print("the copy does not build, and not for a switch on a line with an error:")
            for f, line, col, msg in unplaced[:20]:
                print(f"  {f}:{line}:{col}: {msg[:200]}")
            if not errs:
                print((r.stdout + r.stderr)[-3000:])
            return 1
    return 1


# ---------------------------------------------------------------------------------------------
# The suites in the copy

RUN = os.path.join(WORK, ".lake", "build", "bin", "jvmrun")
COVER = os.path.join(OUT, "cover")


def suites(names=None):
    out = []
    # SCHEMATA_EXTRA="name:directory under out/:prefix,...": further suites — the cases of tests
    # that were written for what is not caught, run by themselves
    extra = [tuple(x.split(":")) for x in os.environ.get("SCHEMATA_EXTRA", "").split(",") if x]
    for name, sub, prefix in list(mutate.SOURCES) + extra:
        d = os.path.join(ROOT, "out", sub)
        if names and name not in names:
            continue
        if all(os.path.exists(os.path.join(d, prefix + "." + e)) for e in ("ir", "cases", "env", "expected", "actual")):
            out.append((name, d, prefix))
        else:
            print(f"(suite {name}: not run here, left out)")
    return out


def status(e, a):
    """What scripts/compare.py makes of the JVM's outcome `e` and the model's `a`."""
    resource = "unsupported " + "resource limit of the test interpreter".encode().hex()
    if a is None:
        return "missing"
    if a == "outoffuel" or a == resource:
        return "inconclusive"
    if a.startswith("envdep "):
        return "typical" if compare.agree(e, a[len("envdep "):]) else "envdep"
    if a.startswith("unsupported") or a.startswith("ret opaque"):
        return "unverified"
    return "agree" if compare.agree(e, a) else "mismatch"


def caught(base, now):
    """Does a case whose status with the model is `base` catch a mutant with which it is `now`?
    (scripts/mutate.py, killed_by: a mismatch; agreement in every environment lost; agreement
    in the typical environment lost)"""
    if base not in ("agree", "typical"):
        return False
    if now in ("mismatch", "missing"):
        return True
    if base == "agree":
        return now != "agree"
    return now not in ("agree", "typical")


def cmd_cover(args):
    st = load_state()
    n = st["mutants"]
    os.makedirs(COVER, exist_ok=True)
    g = the_guard()
    for name, d, prefix in suites(args):
        t0 = time.time()
        cases = mutate.read_cases(os.path.join(d, prefix + ".cases"))
        for old in glob.glob(f"{COVER}/{name}.*"):
            os.remove(old)
        procs = []
        for k in range(JOBS):
            pc = os.path.join(COVER, f"{name}.{k}.cases")
            open(pc, "w", encoding="utf-8").write("".join(t for _, t in cases[k::JOBS]))
            boot = f"JVMRUN_MUTBOOT='{COVER}/{name}.boot' " if k == 0 else ""
            cmd = (f"ulimit -s 65520 2>/dev/null; {boot}JVMRUN_MUTCOVER='{COVER}/{name}.{k}.cover' JVMRUN_MUTSITES={n} "
                   f"exec nice -n {NICE} '{RUN}' '{d}/{prefix}.ir' '{pc}' '{d}/{prefix}.env' > '{COVER}/{name}.{k}.actual'")
            procs.append(subprocess.Popen(["bash", "-c", cmd], start_new_session=True))
            g.add(procs[-1].pid)
        while any(p.poll() is None for p in procs):
            time.sleep(0.5)
            if g.panic:
                sys.exit("the machine ran short of memory: the interpreters were stopped")
        rc = max(p.returncode for p in procs)
        for p in procs:
            g.remove(p.pid)
            if g.was_over(p.pid):
                print(f"   (an interpreter of {name} took more memory than it may, and was stopped)")
        # the copy with every switch off is the model: the outcomes must be the model's own
        # (which were looked at in more environments where they depend on one: `envdep`)
        real = compare.load(os.path.join(d, prefix + ".actual"))
        mine = {}
        for k in range(JOBS):
            mine.update(compare.load(f"{COVER}/{name}.{k}.actual"))
        strip = lambda x: x[len("envdep "):] if x.startswith("envdep ") else x
        differ = [c for c in real if c in mine and strip(real[c]) != strip(mine[c])]
        open(f"{COVER}/{name}.stamp", "w").write(st.get("stamp", ""))
        print(f"{name}: {len(mine)} of {len(cases)} cases in {round(time.time() - t0)} s (exit {rc}); "
              f"{len(differ)} outcomes are not the model's", flush=True)
        for c in differ[:5]:
            print(f"   {c}\n     model: {real[c][:150]}\n     copy : {mine[c][:150]}")
    return 0


def load_cover(names=None):
    """Per suite: the cases (id -> milliseconds it took, fuel, status with the model), the JVM's
    outcomes, the switches the start-up comes by, and for every switch the cases that come by it."""
    out = {}
    stamp = load_state().get("stamp", "")
    for name, d, prefix in suites(names):
        if not os.path.exists(f"{COVER}/{name}.0.cover"):
            continue
        sp = f"{COVER}/{name}.stamp"
        if not os.path.exists(sp) or open(sp).read() != stamp:
            print(f"(suite {name}: its switches were recorded for another model — run `cover {name}` again; left out)")
            continue
        exp = compare.load(os.path.join(d, prefix + ".expected"))
        real = compare.load(os.path.join(d, prefix + ".actual"))
        fuel = {}
        for line in open(os.path.join(d, prefix + ".cases"), encoding="utf-8"):
            if line.startswith("case "):
                f = line.split()
                fuel[f[1]] = int(f[4])
        cases, by = {}, collections.defaultdict(list)
        for p in sorted(glob.glob(f"{COVER}/{name}.*.cover")):
            for line in open(p, encoding="utf-8"):
                f = line.split()
                if len(f) < 2 or f[0] not in exp:
                    continue
                base = status(exp[f[0]], real.get(f[0]))
                cases[f[0]] = (int(f[1]), fuel.get(f[0], 0), base)
                if base in ("agree", "typical"):
                    for x in f[2:]:
                        by[int(x)].append(f[0])
        boot = set()
        if os.path.exists(f"{COVER}/{name}.boot"):
            boot = {int(x) for x in open(f"{COVER}/{name}.boot").read().split()}
        model = {}
        mf = f"{COVER}/{name}.model"
        with open(mf, "w", encoding="utf-8") as f:
            for p in sorted(glob.glob(f"{COVER}/{name}.*.actual")):
                for line in open(p, encoding="utf-8"):
                    f.write(line if line.endswith("\n") else line + "\n")
                    cid, _, outcome = line.rstrip("\n").partition(" ")
                    model[cid] = outcome
        out[name] = {"dir": d, "prefix": prefix, "cases": cases, "by": by, "boot": boot, "expected": exp,
                     "model": model, "model file": mf}
    return out


# ---------------------------------------------------------------------------------------------
# The mutants on the cases that come by them

def run_plan(suite, plan, tag, on_result):
    """Run `plan` — (number of the switch, case, fuel, seconds it may take, stop) — in the copy,
    and tell `on_result(number, case, outcome)` what every run gave ("crash", "timeout" or
    "memory" for a run during which the interpreter died, took longer than it may, or took
    more memory than it may).  `stop`: the case agrees with the JVM in every environment, so
    an outcome that is not the model's catches the mutant — the interpreter then leaves the
    mutant's other runs out, and so does this function."""
    d, prefix, model = suite["dir"], suite["prefix"], suite["model"]
    g = the_guard()
    # (all the runs of a mutant in one interpreter, one after the other)
    numbers = sorted({t[0] for t in plan})
    job_of = {m: k % JOBS for k, m in enumerate(numbers)}
    state = [{"todo": [t for t in plan if job_of[t[0]] == k], "proc": None, "k": k} for k in range(JOBS)]

    def start(s):
        if not s["todo"]:
            s["proc"] = None
            return
        pf = os.path.join(OUT, f"plan.{tag}.{s['k']}")
        open(pf, "w").write("".join(f"{m} {c} {fuel} {1 if stop else 0}\n" for m, c, fuel, _, stop in s["todo"]))
        cmd = (f"ulimit -s 65520 2>/dev/null; JVMRUN_MUTPLAN='{pf}' JVMRUN_MUTBASE='{suite['model file']}' "
               f"exec nice -n {NICE} '{RUN}' '{d}/{prefix}.ir' '{d}/{prefix}.cases' '{d}/{prefix}.env'")
        s["proc"] = subprocess.Popen(["bash", "-c", cmd], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                     text=True, bufsize=1, start_new_session=True)
        g.add(s["proc"].pid)
        os.set_blocking(s["proc"].stdout.fileno(), False)
        s["buf"] = ""
        s["last"] = time.time()
        s["started"] = False

    def took(s, line):
        """A line of the interpreter: the run it is of, and what follows from it."""
        if line == "ready":                 # the start-up is done: the runs begin
            s["started"] = True
            s["last"] = time.time()
            return
        m, _, rest = line.partition(" ")
        cid, _, outcome = rest.partition(" ")
        if not (s["todo"] and str(s["todo"][0][0]) == m and s["todo"][0][1] == cid):
            return
        n, _, _, _, stop = s["todo"].pop(0)
        s["last"] = time.time()
        on_result(n, cid, outcome)
        if stop and outcome != model.get(cid):
            s["todo"] = [t for t in s["todo"] if t[0] != n]

    for s in state:
        start(s)
    while any(s["proc"] for s in state):
        time.sleep(0.05)
        for s in state:
            p = s["proc"]
            if p is None:
                continue
            try:
                data = p.stdout.read()
            except (BlockingIOError, TypeError):
                data = None
            if data:
                s["buf"] += data
                while "\n" in s["buf"]:
                    line, s["buf"] = s["buf"].split("\n", 1)
                    took(s, line)
            if g.panic:
                for t in state:
                    if t["proc"] and t["proc"].poll() is None:
                        os.killpg(t["proc"].pid, signal.SIGKILL)
                sys.exit("the machine ran short of memory: the interpreters were stopped")
            # (reading the program and the start-up come first: some minutes for the feature suite)
            limit = (s["todo"][0][3] if s["todo"] else 60) if s["started"] else 1500
            dead = p.poll() is not None
            if dead or time.time() - s["last"] > limit:
                if not dead:
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    p.wait()
                for line in (s["buf"] + (p.stdout.read() or "")).split("\n"):
                    took(s, line)
                g.remove(p.pid)
                if s["todo"] and (not dead or p.returncode != 0):
                    # the run it died of, or did not come back from: the mutant is caught by it
                    n, cid = s["todo"][0][0], s["todo"][0][1]
                    on_result(n, cid, "memory" if g.was_over(p.pid) else ("timeout" if not dead else "crash"))
                    s["todo"] = [t for t in s["todo"] if t[0] != n]
                elif s["todo"] and dead:
                    s["todo"] = []          # ended without an error before the plan did
                start(s)


def cmd_judge(args):
    st = load_state()
    ms = mutate.mutants(SNAP)
    assert len(ms) == st["mutants"], "the model has changed since the copy was built"
    only = None
    for k, a in enumerate(args):
        if a == "--only":
            only = {int(x) for x in args[k + 1].split(",")}
    if "--gaps" in args:            # the mutants on the list of what is not caught, and no others
        listed = mutate.known_gaps()
        only = {i for i, m in enumerate(ms) if mutate.gap_key(m) in listed}
    names = None
    for k, a in enumerate(args):    # --suites a,b: on these suites only
        if a == "--suites":
            names = args[k + 1].split(",")
    cov = load_cover(names)
    vp = os.path.join(OUT, "verdicts.json")
    verdicts = json.load(open(vp)) if os.path.exists(vp) else {}
    boot = set()
    for s in cov.values():
        boot |= s["boot"]
    pending = [i for i in st["switches"] if (only is None or i in only) and verdicts.get(str(i), {}).get("status") not in ("killed",)]
    tried = collections.defaultdict(set)
    # (cases per suite, of at most so many milliseconds); at the end every cheap case that comes
    # by the switch: what catches a mutant may be one input in thousands (a NaN, an overflow)
    rounds = [(3, 300), (25, 3_000), (150, 60_000), (20_000, 100)]
    order = ["bytecode", "direct", "java", "preview", "features", "subject"]
    order += [n for n in cov if n not in order]
    for r, (per, max_ms) in enumerate(rounds):
        for name in [n for n in order if n in cov]:
            s = cov[name]
            plan = []
            for i in pending:
                if verdicts.get(str(i), {}).get("status") == "killed":
                    continue
                n = i + 1
                # the cheapest cases that come by the switch, one of a method before two of one
                cs = sorted((c for c in s["by"].get(n, []) if c not in tried[i] and s["cases"][c][0] <= max_ms),
                            key=lambda c: s["cases"][c][0])
                seen, first, more = set(), [], []
                for c in cs:
                    meth = c.rsplit("_", 1)[0]
                    (more if meth in seen else first).append(c)
                    seen.add(meth)
                for c in (first + more)[:per]:
                    ms_, fuel, base = s["cases"][c]
                    plan.append((n, c, fuel, 5 + 20 * ms_ / 1000, base == "agree"))
                    tried[i].add(c)
            if not plan:
                continue
            t0 = time.time()
            count = {"runs": 0, "killed": 0}

            def on_result(n, c, outcome, s=s, name=name, count=count):
                v = verdicts.setdefault(str(n - 1), {"status": "survived", "cases": 0})
                v["cases"] += 1
                count["runs"] += 1
                if v["status"] == "killed":
                    return
                now = "mismatch" if outcome in ("timeout", "crash", "memory") else status(s["expected"][c], outcome)
                if caught(s["cases"][c][2], now):
                    v.update(status="killed", by=name, case=c, how=outcome if outcome in ("timeout", "crash", "memory") else now)
                    count["killed"] += 1

            run_plan(s, plan, f"{r}.{name}", on_result)
            json.dump(verdicts, open(vp, "w"), indent=0)
            print(f"round {r + 1}, {name}: {count['runs']} runs of {len(plan)} planned in {round(time.time() - t0)} s, "
                  f"{count['killed']} mutants caught", flush=True)
    # The switches the start-up comes by: such a mutant changes the start-up too, so it is
    # switched on from the start, an interpreter for each, on the cheapest cases of every suite.
    startup = [i for i in pending if (i + 1) in boot and verdicts.get(str(i), {}).get("status") != "killed"]
    samples = {}
    for name in [n for n in order if n in cov]:
        s = cov[name]
        per = {"bytecode": 150, "java": 150, "direct": 40, "preview": 30, "features": 60, "subject": 60}.get(name, 400)
        seen, pick = set(), []
        for c in sorted((c for c, v in s["cases"].items() if v[2] in ("agree", "typical") and v[0] <= 2_000),
                        key=lambda c: s["cases"][c][0]):
            meth = c.rsplit("_", 1)[0]
            if meth not in seen:
                seen.add(meth)
                pick.append(c)
            if len(pick) >= per:
                break
        text = dict(mutate.read_cases(os.path.join(s["dir"], s["prefix"] + ".cases")))
        pc = os.path.join(OUT, f"start.{name}.cases")
        open(pc, "w", encoding="utf-8").write("".join(text[c] for c in pick))
        # (one test environment, the typical one: the start-up is a third of three; the model's
        # outcomes in it are what the mutant's are compared with)
        r = subprocess.run(["bash", "-c", f"ulimit -s 65520 2>/dev/null; JVMRUN_SEEDS=1 nice -n {NICE} '{RUN}' "
                            f"'{s['dir']}/{s['prefix']}.ir' '{pc}' '{s['dir']}/{s['prefix']}.env'"],
                           capture_output=True, text=True)
        model = dict(line.split(" ", 1) for line in r.stdout.split("\n") if " " in line)
        samples[name] = (pc, [c for c in pick if c in model], model)

    g = the_guard()

    def from_start(i):
        n = i + 1
        tried = 0
        for name in [x for x in order if x in samples]:
            s = cov[name]
            pc, pick, model = samples[name]
            cmd = (f"ulimit -s 65520 2>/dev/null; JVMRUN_SEEDS=1 JVMRUN_MUTANT={n} exec nice -n {NICE} '{RUN}' "
                   f"'{s['dir']}/{s['prefix']}.ir' '{pc}' '{s['dir']}/{s['prefix']}.env'")
            p = subprocess.Popen(["bash", "-c", cmd], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                                 start_new_session=True)
            g.add(p.pid)
            try:
                outp, _ = p.communicate(timeout=300 if name in ("features", "subject", "preview") else 90)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                g.remove(p.pid)
                return i, {"status": "killed", "by": name + " (from the start)", "how": "timeout", "cases": tried}
            g.remove(p.pid)
            if g.panic:
                return i, {"status": "survived", "cases": tried, "stopped": "the machine ran short of memory"}
            if g.was_over(p.pid):
                return i, {"status": "killed", "by": name + " (from the start)", "how": "memory", "cases": tried}
            got = {}
            for line in outp.split("\n"):
                cid, _, outcome = line.partition(" ")
                if cid in model:
                    got[cid] = outcome
            if p.returncode != 0:
                return i, {"status": "killed", "by": name + " (from the start)", "how": "crash", "cases": tried}
            for c in pick:
                tried += 1
                # (the case agrees with the JVM, in every environment or in the typical one: an
                # outcome in the typical environment that is not the model's is not the JVM's)
                if got.get(c) != model[c]:
                    return i, {"status": "killed", "by": name + " (from the start)", "case": c, "cases": tried}
        return i, {"status": "survived", "cases": tried, "from the start": True}

    if startup:
        from concurrent.futures import ThreadPoolExecutor
        t0 = time.time()
        done = 0
        with ThreadPoolExecutor(max_workers=JOBS) as pool:
            for i, v in pool.map(from_start, startup):
                if g.panic:
                    json.dump(verdicts, open(vp, "w"), indent=0)
                    sys.exit("the machine ran short of memory: the interpreters were stopped")
                verdicts[str(i)] = v
                done += 1
                if done % 25 == 0:
                    json.dump(verdicts, open(vp, "w"), indent=0)
                    print(f"from the start: {done} of {len(startup)} mutants, {round(time.time() - t0)} s", flush=True)
    for i in pending:
        v = verdicts.setdefault(str(i), {"status": "survived", "cases": 0})
        if v["status"] != "killed":
            n = i + 1
            v["reached by"] = sum(len(s["by"].get(n, [])) for s in cov.values())
            v["status"] = "survived" if v["cases"] else "not reached"
    json.dump(verdicts, open(vp, "w"), indent=0)
    return cmd_report([])


def cmd_props(args):
    """The statements of JVM/Props.lean under the mutants (all with a switch; `--gaps`: those on
    the list of what is not caught; `--only N,N`): a mutant under which one of them is false
    — or is not computed at all — is caught "by properties", as `scripts/mutate.py`, which
    has the kernel check them against the mutant, counts it."""
    st = load_state()
    ms = mutate.mutants(SNAP)
    assert st.get("stamp") == stamp_of(ms), "the model has changed since the copy was built: `build` first"
    _, names, left = prop_checks(open(os.path.join(SNAP, "JVM", "Props.lean"), encoding="utf-8").read())
    only = None
    for k, a in enumerate(args):
        if a == "--only":
            only = {int(x) for x in args[k + 1].split(",")}
    if "--gaps" in args:
        listed = mutate.known_gaps()
        only = {i for i, m in enumerate(ms) if mutate.gap_key(m) in listed}
    g = the_guard()
    os.makedirs(COVER, exist_ok=True)
    hitsf = os.path.join(COVER, "props.boot")

    def run(n, extra=""):
        cmd = f"ulimit -s 65520 2>/dev/null; JVMRUN_PROPS=1 {extra}{f'JVMRUN_MUTANT={n} ' if n else ''}exec nice -n {NICE} '{RUN}'"
        p = subprocess.Popen(["bash", "-c", cmd], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
                             start_new_session=True)
        g.add(p.pid)
        try:
            outp, _ = p.communicate(timeout=120)
            how = None
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            outp, _ = p.communicate()
            how = "timeout"
        g.remove(p.pid)
        if g.was_over(p.pid):
            how = "memory"
        elif how is None and (p.returncode != 0 or "props done" not in outp):
            how = "crash"
        return [l[len("fails "):] for l in outp.split("\n") if l.startswith("fails ")], how

    fails, how = run(0, f"JVMRUN_MUTBOOT='{hitsf}' JVMRUN_MUTSITES={len(ms)} ")
    if fails or how:
        print(f"the copy is not the model: with no switch on, {how or 'statements fail'}: {fails[:10]}")
        return 1
    hits = {int(x) for x in open(hitsf).read().split()}
    todo = [i for i in st["switches"] if i + 1 in hits and (only is None or i in only)]
    print(f"{len(names)} statements are evaluated ({len(left)} are not: they have variables, or another proof than `decide`); "
          f"they come by {len(hits)} switches; {len(todo)} mutants to judge", flush=True)
    vp = os.path.join(OUT, "verdicts.json")
    verdicts = json.load(open(vp)) if os.path.exists(vp) else {}
    from concurrent.futures import ThreadPoolExecutor
    caught = 0
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        for i, (fails, how) in zip(todo, pool.map(lambda i: run(i + 1), todo)):
            if g.panic:
                sys.exit("the machine ran short of memory: the interpreters were stopped")
            if fails or how:
                caught += 1
                if verdicts.get(str(i), {}).get("status") != "killed":
                    verdicts[str(i)] = {"status": "killed", "by": "properties", "how": how or "false",
                                        "statements": fails[:5], "cases": verdicts.get(str(i), {}).get("cases", 0)}
    json.dump(verdicts, open(vp, "w"), indent=0)
    print(f"properties: {caught} of {len(todo)} mutants are caught by a statement")
    return 0


def cmd_report(args):
    st = load_state()
    ms = mutate.mutants(SNAP)
    vp = os.path.join(OUT, "verdicts.json")
    verdicts = json.load(open(vp)) if os.path.exists(vp) else {}
    count = collections.Counter(v["status"] for v in verdicts.values())
    print(json.dumps({"mutants": len(ms), "switches": len(st.get("switches", [])),
                      "no switch": len(ms) - len(st.get("switches", [])), **count}))
    lines = []
    for what in ("not reached", "survived"):
        rows = [(ms[int(i)], v) for i, v in verdicts.items() if v["status"] == what and int(i) < len(ms)]
        rows.sort(key=lambda r: (r[0]["file"], r[0]["line"]))
        lines.append(f"\n== {what}: {len(rows)}")
        for m, v in rows:
            lines.append(f"{m['file']}:{m['line']} [{m['def']}] {m['op']}  ({v.get('cases', 0)} cases tried, reached by {v.get('reached by', '?')})\n      {m['src'][:200]}")
    open(os.path.join(OUT, "report.txt"), "w").write("\n".join(lines) + "\n")
    print(f"details: {os.path.join(OUT, 'report.txt')}")
    return 0


def cmd_gaps(args):
    """Write scripts/mutation_gaps.json: every mutant that is not known to be caught — one in
    code no case comes by, one the cases that were tried do not catch, one this script did not
    judge (it has no switch) —, by what names it when line numbers move.
    `--update`: take out of the list the mutants that the last `judge` caught (after tests
    were written for them: `judge --gaps` on the suites that have the new tests)."""
    st = load_state()
    ms = mutate.mutants(SNAP)
    assert len(ms) == st["mutants"], "the model has changed since the copy was built"
    vp = os.path.join(OUT, "verdicts.json")
    verdicts = json.load(open(vp))
    if "--update" in args:
        path = os.path.join(ROOT, "scripts", "mutation_gaps.json")
        doc = json.load(open(path, encoding="utf-8"))
        caught = {mutate.gap_key(ms[int(i)]) for i, v in verdicts.items() if v["status"] == "killed" and int(i) < len(ms)}
        # (a mutant without a switch of its own, because it is the same change as another)
        for i, w in st.get("why", {}).items():
            if isinstance(w, list) and verdicts.get(str(w[1]), {}).get("status") == "killed":
                caught.add(mutate.gap_key(ms[int(i)]))
        have = {mutate.gap_key(m) for m in mutate.mutants(ROOT)}       # (the model as it is now)
        before = len(doc["gaps"])
        key = lambda g: (g["file"], g["def"], g["op"], g["src"], g["col"])
        equivalent = json.load(open(os.path.join(ROOT, "scripts", "mutation_equivalent.json")))["equivalent"]
        documented = lambda g: any(e["op"] == g["op"] and e["def"] == g["def"] and e["src"] == g["src"] for e in equivalent)
        doc["gaps"] = [g for g in doc["gaps"] if key(g) in have and key(g) not in caught and not documented(g)]
        doc["updated"] = doc.get("updated", []) + [{"commit": subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT,
                          capture_output=True, text=True).stdout.strip(), "left": len(doc["gaps"])}]
        json.dump(doc, open(path, "w", encoding="utf-8"), indent=0, ensure_ascii=False)
        print(f"gaps: {before - len(doc['gaps'])} taken out (caught now, documented as equivalent, or of code that is gone); {len(doc['gaps'])} are left")
        return 0
    why = st.get("why", {})
    equivalent = json.load(open(os.path.join(ROOT, "scripts", "mutation_equivalent.json")))["equivalent"]
    is_equivalent = lambda m: any(e["op"] == m["op"] and e["def"] == m["def"] and e["src"] == m["src"] for e in equivalent)

    def state_of(i, depth=0):
        if str(i) in verdicts:
            v = verdicts[str(i)]["status"]
            return "caught" if v == "killed" else ("not reached" if v == "not reached" else "not caught")
        w = why.get(str(i))
        if isinstance(w, list) and depth < 3:          # the same change as another mutant
            return state_of(w[1], depth + 1)
        return "not judged"

    gaps, count, seen = [], collections.Counter(), set()
    for i, m in enumerate(ms):
        s_ = "equivalent" if is_equivalent(m) else state_of(i)
        count[s_] += 1
        # (a line that is in a definition twice names its mutants once)
        if s_ not in ("caught", "equivalent") and mutate.gap_key(m) not in seen:
            seen.add(mutate.gap_key(m))
            gaps.append({"file": m["file"], "def": m["def"], "op": m["op"], "src": m["src"], "col": m["col"], "status": s_})
    head = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    out = {"note": "Mutants of the model that are not known to be caught, as scripts/schemata.py measured them "
                   "(every mutant as a switch in one interpreter, judged on the cases that come by it; "
                   "'not caught' is of the cases that were tried, not of all). The gate of the pipeline "
                   "(scripts/mutate.py) lets a sampled mutant survive only if it is here or documented as "
                   "equivalent, and scripts/check_gaps.py does not let the list grow.",
           "measured": {"commit": head, "mutants": len(ms), **{k: count[k] for k in
                        ("caught", "equivalent", "not caught", "not reached", "not judged")}},
           "gaps": gaps}
    json.dump(out, open(os.path.join(ROOT, "scripts", "mutation_gaps.json"), "w", encoding="utf-8"), indent=0, ensure_ascii=False)
    print(json.dumps(out["measured"]))
    return 0


if __name__ == "__main__":
    cmds = {"build": cmd_build, "cover": cmd_cover, "judge": cmd_judge, "props": cmd_props, "report": cmd_report, "gaps": cmd_gaps}
    if len(sys.argv) < 2 or sys.argv[1] not in cmds:
        sys.exit(__doc__)
    sys.exit(cmds[sys.argv[1]](sys.argv[2:]))
