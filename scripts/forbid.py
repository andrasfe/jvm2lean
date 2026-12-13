#!/usr/bin/env python3
"""Source-level gate: no `sorry`, no `axiom`, no `native_decide` (nor their relatives).

This is the textual half of the rule; `lake exe audit` is the kernel-level half (it
inspects the compiled proofs, so it also catches what a text scan could miss).

Forbidden in every Lean file of the model, the generated code, the specs and the runner:
  sorry, admit            unfinished proofs
  axiom                   declared axioms
  native_decide           trusts compiled code instead of the kernel
  bv_decide               same trust (it relies on Lean.ofReduceBool)
  ofReduceBool, trustCompiler
  implemented_by, extern, csimp, unsafe, opaque
                          would let the executable model differ from the one theorems are about
Comments and string literals are ignored.

One use of the word `opaque` is not the forbidden command and is allowed: as the name of a
constructor, which Lean makes one write right after a `|` (in the inductive type and in a
`match`) or in French quotes (`«opaque»`).  The model has such constructors
(`HeapObj.opaque`, `SysMsg.opaque`: objects of which it knows only the identity).  The
command `opaque` can stand in neither place.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DIRS = ["JVM", "Gen", "GenLang3", "GenHttp", "Specs", "Run"]
FILES = ["JVM.lean", "Gen.lean", "GenLang3.lean", "GenHttp.lean"]
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "bv_decide", "ofReduceBool", "trustCompiler",
             "implemented_by", "extern", "csimp", "unsafe", "opaque"]
PATTERN = re.compile(r"(?<![\w.'])(" + "|".join(FORBIDDEN) + r")(?![\w'])")


def strip(text):
    """Remove comments (nested block comments, line comments) and string literals."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main():
    paths = [os.path.join(ROOT, f) for f in FILES]
    for d in DIRS:
        for dp, _, fs in os.walk(os.path.join(ROOT, d)):
            paths += [os.path.join(dp, f) for f in fs if f.endswith(".lean")]
    paths += [p for p in sys.argv[1:]]
    bad = 0
    for p in sorted(paths):
        if not os.path.exists(p):
            continue
        code = strip(open(p, encoding="utf-8").read())
        for ln, line in enumerate(code.split("\n"), 1):
            for m in PATTERN.finditer(line):
                before = line[:m.start()]
                if m.group(1) == "opaque" and (before.rstrip().endswith("|") or before.endswith("«")):
                    continue               # a constructor name, see the module comment
                print(f"{os.path.relpath(p, ROOT)}:{ln}: forbidden `{m.group(1)}`: {line.strip()[:100]}")
                bad += 1
                break
    print(f"forbid: scanned {len(paths)} Lean files, {bad} violation(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
