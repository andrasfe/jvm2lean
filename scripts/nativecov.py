#!/usr/bin/env python3
"""Every native method the model implements must be one a test program can call.

The model's natives are matched by name (`"java/lang/Class.isInstance:(Ljava/lang/Object;)Z"`
in JVM/*.lean).  A name that is the native method of no translated test program is code of the trusted model
that no differential test and no mutant run can reach: it has to go, or get a test.  (Found
the hard way: a mutant of `dup` survived because the model told the JDK that the system had no
`openat`, so nothing ever called `dup`.)

Usage: scripts/nativecov.py <program.ir>...   (exit 1 if a name is in none of the programs)
"""
import re
import sys

MODEL = ["JVM/Native.lean", "JVM/Threads.lean", "JVM/Exec.lean", "JVM/Semantics.lean"]

# Names that are in the model for another reason than to be called as a native method.
ALLOWED = {
    # not native in the JDK: the machine with threads answers these calls itself
    "java/lang/StackTraceElement.of:(Ljava/lang/Object;I)[Ljava/lang/StackTraceElement;",
}


def main():
    full = {}
    for f in MODEL:
        for n, line in enumerate(open(f, encoding="utf-8"), 1):
            for m in re.finditer(r'"((?:[A-Za-z_$][\w$]*/)+[\w$]+\.[\w$<>]+:\([^" ]*\)[^" ]*)"', line):
                full.setdefault(m.group(1), (f, n))
    # (the natives of Unsafe are matched by the method's name alone, in `unsafeCall`)
    inUnsafe = False
    for n, line in enumerate(open("JVM/Native.lean", encoding="utf-8"), 1):
        if line.startswith("def "):
            inUnsafe = line.startswith("def unsafeCall ")
        m = re.match(r'\s*\| "([A-Za-z]\w*)", \[', line)
        if inUnsafe and m:
            full.setdefault("jdk/internal/misc/Unsafe." + m.group(1) + ":", ("JVM/Native.lean", n))
    seen = set()
    for ir in sys.argv[1:]:
        for line in open(ir, encoding="utf-8", errors="replace"):
            if line.startswith("native "):
                seen.add(bytes.fromhex(line.split()[2]).decode("utf-8", "replace"))
    missing = sorted((v, k) for k, v in full.items() if k not in ALLOWED and
                     not (k in seen or k.endswith(":") and any(x.startswith(k) for x in seen)))
    print(f"nativecov: {len(full)} native methods named in the model, "
          f"{len(seen)} native methods in the test programs, {len(missing)} of the model's in no program")
    for (f, n), k in missing:
        print(f"  {f}:{n}  {k}")
    # ... and one the converter knows as the model's: in the generated program a native method
    # that it does not know is an instruction outside the model, whatever the model has for it.
    # (The natives of Unsafe, matched by the method's name alone, are the converter's by a pattern.)
    import os
    import subprocess
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    names = sorted(k for k in full if k not in ALLOWED and not k.endswith(":"))
    r = subprocess.run(["java", "-cp", os.path.join(root, "out", "tools"), "jvm2lean.Main", "modelled"],
                       input="\n".join(names), capture_output=True, text=True)
    unknown = [k for k in r.stdout.split("\n") if k.strip()]
    if r.returncode != 0:
        print("nativecov: the converter could not be asked (out/tools: scripts/build_tools.sh)\n" + r.stderr[-500:])
        return 1
    print(f"nativecov: {len(unknown)} of the model's native methods are not the model's for the converter (Transcriber.MODELED_NATIVES)")
    for k in unknown:
        print(f"  {full[k][0]}:{full[k][1]}  {k}")
    return 1 if missing or unknown else 0


if __name__ == "__main__":
    sys.exit(main())
