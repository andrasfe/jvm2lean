#!/usr/bin/env python3
"""The log of questions (`Heap.log`, GitHub #4) is faithful and changes no outcome.

`runT` (JVM/Trace.lean) states what a run asked of its environment by the log the heap keeps.
That is right only if every question goes through the helpers that log it, and harmless only if
the model never reads the log.  Both are properties of the text of the model, checked here:

1. `env.answer` and `env.text` are called only in the helpers next to `Heap.ask`
   (JVM/Native.lean: `Heap.answer`, `Heap.answerText`, `Heap.answerAt`, ...), each of which logs
   the question it asks — and in the few places listed in ALLOWED, with the reason; theorems
   may name them (a proof about what a helper asked, e.g. JVM/Link.lean: no run evaluates a
   proof).  The one
   helper that does not log (`Heap.answerUnlogged`: the schedule of the machine with threads,
   which `run`, and so `runT`, never asks) is called only in `Config.pick`; theorems may name it
   (a proof that unfolds `Config.pick`, e.g. JVM/Counter.lean: no run evaluates a proof).
2. `.log` (the field) is read nowhere in JVM/ but in those helpers (which only add to it), in
   JVM/Trace.lean, and in JVM/Props.lean (theorems about the log: no run evaluates them).

Usage: scripts/check_log.py   (exit 1 on a violation)
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HELPERS = ("Heap.note", "Heap.answer", "Heap.answerText", "Heap.answerAt", "Heap.answerTextAt", "Heap.anyAt",
           "Heap.answerUnlogged")
# the one helper that does not log, and the only definitions that may call it (its doc says why)
UNLOGGED = ("answerUnlogged", {("JVM/Native.lean", "Heap.answerUnlogged"), ("JVM/Threads.lean", "Config.pick")})
# (file, definition) where a question is asked without the log, and why
ALLOWED = {
    ("JVM/Native.lean", "envOrder"): "a pure function with theorems of its own (JVM/Props.lean); asked through Heap.orderAt",
    ("JVM/Native.lean", "fileTime"): "a pure function with theorems of its own (JVM/Props.lean); asked through Heap.fileTimeAt",
}
# the pure functions that ask (applied to the environment, their first argument), and the only definitions that may call them (each logs what it asks
# through the wrapper; theorems in JVM/Props.lean may call them too)
PURE = {
    "envOrder": {"envOrder", "Heap.orderAt", "listed"},
    "listed": {"listed", "Heap.listedAt"},
    "fileTime": {"fileTime", "Heap.fileTimeAt", "Heap.statInto"},
}


def definitions(path):
    """(line number, enclosing definition, its kind, line) of every line of a Lean file."""
    cur, kind = None, None
    for i, line in enumerate(open(path, encoding="utf-8"), 1):
        m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:noncomputable )?(?:partial )?"
                     r"(def|theorem|lemma|abbrev|instance|structure|inductive)\s+(\S+)", line)
        if m:
            kind, cur = m.group(1), m.group(2)
        yield i, cur, kind, line


def code(line):
    """The line without its comment."""
    return line.split("--", 1)[0]


def main():
    errors = []
    jvm = os.path.join(ROOT, "JVM")
    for name in sorted(os.listdir(jvm)):
        if not name.endswith(".lean"):
            continue
        path = os.path.join(jvm, name)
        rel = os.path.relpath(path, ROOT)
        in_doc = False
        for i, d, kind, line in definitions(path):
            # (doc comments and block comments may name the fields)
            if "/-" in line:
                in_doc = True
            if in_doc:
                if "-/" in line:
                    in_doc = False
                continue
            c = code(line)
            if re.search(r"\benv\.(answer|text)\b", c) and d not in HELPERS and (rel, d) not in ALLOWED and kind not in ("theorem", "lemma"):
                errors.append(f"{rel}:{i}: a question to the environment outside the logging helpers ({d})")
            for f, callers in PURE.items():
                if re.search(r"(?<![\w.])" + f + r"\s+\(?env\b", c) and d not in callers and name != "Props.lean":
                    errors.append(f"{rel}:{i}: {f}, which asks without the log, called outside its logging wrapper ({d})")
            if re.search(r"\b" + UNLOGGED[0] + r"\b", c) and (rel, d) not in UNLOGGED[1] and kind not in ("theorem", "lemma"):
                errors.append(f"{rel}:{i}: a question asked without the log outside Config.pick ({d})")
            if re.search(r"\.log\b", c) and d not in HELPERS and name not in ("Trace.lean", "Props.lean"):
                errors.append(f"{rel}:{i}: the log of questions read by the model ({d})")
    for e in errors:
        print(e)
    print(f"check_log: {len(errors)} violations ({len(ALLOWED)} allowed exceptions)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
