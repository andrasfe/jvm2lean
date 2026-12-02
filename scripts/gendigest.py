#!/usr/bin/env python3
"""Digest of the generated Lean code (Gen/ and Gen.lean): SHA-256 over the sorted file names
and their contents.  Generation is deterministic for a pinned subject, JDK and converter, so
the digest identifies what was proved; `Gen.digest` in the repository records it and CI
fails if regeneration gives another one.

Usage: scripts/gendigest.py            print the digest of the working tree's Gen/
       scripts/gendigest.py --check    compare with Gen.digest (exit 1 if different)
       scripts/gendigest.py --write    update Gen.digest
       ... --package GenLang3          the same for another generated package (GenLang3.digest)
"""
import hashlib
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


PKG = sys.argv[sys.argv.index("--package") + 1] if "--package" in sys.argv else "Gen"


def digest():
    files = [os.path.join(ROOT, PKG + ".lean")]
    for dp, _, fs in os.walk(os.path.join(ROOT, PKG)):
        files += [os.path.join(dp, f) for f in fs if f.endswith(".lean") or f == "ids.tsv"]
    h = hashlib.sha256()
    for p in sorted(files):
        rel = os.path.relpath(p, ROOT).replace(os.sep, "/")
        h.update(rel.encode() + b"\0")
        with open(p, "rb") as f:
            h.update(hashlib.sha256(f.read()).digest())
    return f"{h.hexdigest()} {len(files)} files"


def main():
    d = digest()
    path = os.path.join(ROOT, PKG + ".digest")
    if "--write" in sys.argv:
        open(path, "w").write(d + "\n")
    elif "--check" in sys.argv:
        want = open(path).read().strip() if os.path.exists(path) else "<no Gen.digest>"
        if want != d:
            print(f"generated code differs from the recorded digest\n  recorded: {want}\n  now:      {d}", file=sys.stderr)
            return 1
    print(d)
    return 0


if __name__ == "__main__":
    sys.exit(main())
