#!/usr/bin/env python3
"""The classes a program made at run time, as the model reported them.

    scripts/learn.py <actual-file> <directory>

A run of the model that defines a class from bytes which are not those of a class of the
translated program ends as unsupported, and says the bytes (JVM/Native.lean: defineClass).
This script puts each such class file into the directory, under the hash of its bytes
(<hash>.class, with <hash>.how if it was defined as a hidden class or as a nestmate of
another: these are part of what the class is in the model); the converter, started with -Djvm2lean.defined=<directory>, then makes
them classes the program may define (Transcriber.definedClasses).  A program that defines
one file more often than the translated program has it gets one more copy
(<sha256>.copies).

Exit status: 0 if the directory already had everything, 3 if something was added — the
program is to be translated and run again.
"""
import hashlib
import os
import re
import sys

MAX_COPIES = 8
PATTERN = re.compile(r"^a class defined at run time that is not part of the translated program( once more)? \((.*?)\)(, hidden)?(?:, a nestmate of ([^,:]+))?, loader (\d+)(?:, module ([^,:]+))?: ([0-9a-f]*)$")


def main():
    actual, directory = sys.argv[1], sys.argv[2]
    found = {}   # hash -> (bytes, once_more)
    for line in open(actual, encoding="utf-8", errors="replace"):
        fields = line.split()
        if "unsupported" not in fields[1:3]:
            continue
        try:
            text = bytes.fromhex(fields[fields.index("unsupported") + 1]).decode("utf-8", errors="replace")
        except ValueError:
            continue
        m = PATTERN.match(text)
        if not m:
            continue
        data = bytes.fromhex(m.group(7))
        how = " ".join((["hidden"] if m.group(3) else []) + (["nestmate=" + m.group(4).replace(".", "/")] if m.group(4) else [])
                       + ["loader=" + m.group(5)] + (["module=" + m.group(6)] if m.group(6) else []))
        key = hashlib.sha256(data + how.encode()).hexdigest()[:24]
        found[key] = (data, found.get(key, (None, False, ""))[1] or bool(m.group(1)), how)
    added = False
    os.makedirs(directory, exist_ok=True)
    for key in sorted(found):
        data, more, how = found[key]
        path = os.path.join(directory, key + ".class")
        copies = os.path.join(directory, key + ".copies")
        if not os.path.exists(path):
            open(path, "wb").write(data)
            if how:
                open(os.path.join(directory, key + ".how"), "w").write(how + "\n")
            added = True
        elif more:
            n = int(open(copies).read()) if os.path.exists(copies) else 1
            if n < MAX_COPIES:
                open(copies, "w").write(str(n + 1) + "\n")
                added = True
    return 3 if added else 0


if __name__ == "__main__":
    sys.exit(main())
