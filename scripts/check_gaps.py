#!/usr/bin/env python3
"""The list of mutants that are known not to be caught may only get shorter.

scripts/mutation_gaps.json names the mutants of the model that no test is known to catch
(scripts/schemata.py measured them).  The gate of the pipeline lets such a mutant survive;
this check keeps the list honest:

  * every entry names a mutant the model has now (an entry of code that is gone is to be
    taken out: it would stand for nothing);
  * the list is not longer than the one on the branch the work is to land on (`origin/main`,
    or the commit given): a gap is closed by a test, not opened by an entry.

Usage: scripts/check_gaps.py [base commit]     (exit 1 if the list does not pass)
       scripts/check_gaps.py --prune           take out the entries of code that is gone
       scripts/check_gaps.py --drop FILE       take out what `mutate.py --proofs` found the build to refuse
"""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))


def main():
    path = os.path.join(ROOT, "scripts", "mutation_gaps.json")
    if not os.path.exists(path):
        print("check_gaps: no list of gaps (every sampled mutant must be caught)")
        return 0
    import mutate
    mutate.GUARD.stop()
    have = {mutate.gap_key(m) for m in mutate.mutants(ROOT)}
    doc = json.load(open(path, encoding="utf-8"))
    gaps = [(g["file"], g["def"], g["op"], g["src"], g["col"]) for g in doc["gaps"]]
    stale = [g for g in gaps if g not in have]
    if "--drop" in sys.argv:
        # the mutants that `scripts/mutate.py --proofs` found the build to refuse: they are caught
        found = json.load(open(sys.argv[sys.argv.index("--drop") + 1], encoding="utf-8"))
        # (several mutants can share a key — the same source line in two places: the entry goes
        # only when every one of them was tried and refused)
        lines = {}
        for m in mutate.mutants(ROOT):
            lines.setdefault(mutate.gap_key(m), set()).add(m["line"])
        refused = {}
        for r in found:
            if r["status"] in ("killed", "invalid"):
                refused.setdefault(tuple(r["key"]), set()).add(r["line"])
        caught = {k for k, ls in refused.items() if lines.get(k, set()) <= ls}
        invalid = {tuple(r["key"]) for r in found if r["status"] == "invalid"} & caught
        before = len(doc["gaps"])
        key = lambda g: (g["file"], g["def"], g["op"], g["src"], g["col"])
        doc["gaps"] = [g for g in doc["gaps"] if key(g) not in caught]
        json.dump(doc, open(path, "w", encoding="utf-8"), indent=0, ensure_ascii=False)
        print(f"check_gaps: {before - len(doc['gaps'])} entries taken out ({len(caught)} mutants the build refuses, "
              f"{len(invalid)} that do not compile: no mutants); {len(doc['gaps'])} are left")
        return 0
    if "--prune" in sys.argv:
        doc["gaps"] = [g for g in doc["gaps"] if (g["file"], g["def"], g["op"], g["src"], g["col"]) in have]
        json.dump(doc, open(path, "w", encoding="utf-8"), indent=0, ensure_ascii=False)
        print(f"check_gaps: {len(stale)} entries of code that is gone taken out; {len(doc['gaps'])} are left")
        return 0
    base = sys.argv[1] if len(sys.argv) > 1 else "origin/main"
    r = subprocess.run(["git", "show", f"{base}:scripts/mutation_gaps.json"], cwd=ROOT, capture_output=True, text=True)
    before = len(json.loads(r.stdout)["gaps"]) if r.returncode == 0 else None
    print(f"check_gaps: {len(gaps)} mutants are listed as not caught"
          + (f" ({before} on {base})" if before is not None else f" (no list on {base} yet)")
          + f"; {len(stale)} entries name no mutant of the model as it is")
    bad = False
    if stale:
        for g in stale[:10]:
            print(f"  stale: {g[0]} [{g[1]}] {g[2]}: {g[3][:100]}")
        bad = True
    if len(set(gaps)) != len(gaps):
        print("  the list names a mutant twice")
        bad = True
    if before is not None and len(gaps) > before:
        print(f"  the list has grown from {before} to {len(gaps)} entries")
        bad = True
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
