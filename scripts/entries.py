#!/usr/bin/env python3
"""Write Gen/Entries.lean: for each method a specification names by its signature
(`owner.name:descriptor`), a lemma that says where the generated program has it —

    theorem Gen.Entries.«com/thealgorithms/maths/GCD.gcd:(II)I» (env : JVM.Env) :
        JVM.Resolves refl (Prog env) "com/thealgorithms/maths/GCD.gcd:(II)I" 1149 4293 .static

— checked by the kernel's evaluation of `JVM.entryOf` (`JVM/Entry.lean`).  The lemma's name is
the signature, so a proof that uses it reads the same for every program that has the method.

The entries are the `method` of every claim in Specs/*/registry.json and the lines of
Specs/*/entries.txt (one signature per line; `#` starts a comment).  Where the program has a
method — its id, its class, whether it is static or private, whether its class is an
interface — comes from the converter's manifest (out/gen/manifest.json).  A wrong number here
is no wrong statement: the kernel rejects the lemma.

Usage: scripts/entries.py [manifest] [output]
"""
import glob
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def wanted():
    """The signatures the specifications ask for, in a fixed order, with where each was asked."""
    out = {}
    for reg in sorted(glob.glob(os.path.join(ROOT, "Specs", "*", "registry.json"))):
        r = json.load(open(reg, encoding="utf-8"))
        # (the registry of another subject, whose program is another package: scripts/lang3.lock)
        if "sources" in r:
            continue
        for claim in r.get("claims", []):
            if claim.get("method"):
                out.setdefault(claim["method"], os.path.relpath(reg, ROOT))
    for lst in sorted(glob.glob(os.path.join(ROOT, "Specs", "*", "entries.txt"))):
        for line in open(lst, encoding="utf-8"):
            sig = line.split("#", 1)[0].strip()
            if sig:
                out.setdefault(sig, os.path.relpath(lst, ROOT))
    return out


def kind(m):
    if m["static"]:
        return "static"
    if m["name"] == "<init>" or m.get("private"):
        return "special"
    if m.get("interface"):
        return "interface"
    return "virtual"


def lean_string(s):
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def main():
    manifest = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "out", "gen", "manifest.json")
    output = sys.argv[2] if len(sys.argv) > 2 else os.path.join(ROOT, "Gen", "Entries.lean")
    methods = {m["key"]: m for m in json.load(open(manifest, encoding="utf-8"))["methods"]}
    if any("private" not in m for m in methods.values()):
        print("entries: the manifest is from a converter that does not record private methods; run scripts/build_tools.sh and scripts/convert.sh",
              file=sys.stderr)
        return 1
    banner = open(os.path.join(ROOT, "Gen", "Program.lean"), encoding="utf-8").readline().rstrip("\n")
    lines = [banner,
             "-- (written by scripts/entries.py from the entries the specifications name)",
             "import JVM.Entry", "import Gen.Program", "", "open JVM", "",
             "set_option maxRecDepth 100000", "", "namespace Gen.Entries", ""]
    missing = []
    for sig, where in wanted().items():
        m = methods.get(sig)
        if m is None or "skip" in m or m.get("id", -1) < 0:
            missing.append(f"{sig} (asked for in {where}): {'not in the program' if m is None else m.get('skip', 'no id')}")
            continue
        k = kind(m)
        lines += [f"/-- `{sig}` is method {m['id']} of class {m['class']}, entered by `{k}`. -/",
                  f"theorem «{sig}» (env : JVM.Env) :",
                  f"    JVM.Resolves refl (Prog env) {lean_string(sig)} {m['class']} {m['id']} .{k} :=",
                  "  JVM.Resolves.intro (by kernel_rfl)", ""]
    lines.append("end Gen.Entries")
    if missing:
        print("entries: the program has no method for\n  " + "\n  ".join(missing), file=sys.stderr)
        return 1
    os.makedirs(os.path.dirname(output), exist_ok=True)
    open(output, "w", encoding="utf-8").write("\n".join(lines) + "\n")
    print(f"entries: {len(wanted())} entries -> {os.path.relpath(output, ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
