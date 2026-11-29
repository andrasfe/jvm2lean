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
(<hash>.copies).  The classes one class loader of the program's defines in a run are a
group (<hash>.group: the files' names): they are translated together, so that they name
one another.  A proxy class the program asks for with a list of interfaces for which the
converter has generated none is reported with the list (<hash>.proxy: the names): the
converter generates the class for it the next time.  A class file of the run-time image
that a program reads as a resource is reported with its module and name (<hash>.resource):
the converter gives the model its bytes the next time.

Exit status: 0 if the directory already had everything, 3 if something was added — the
program is to be translated and run again.
"""
import hashlib
import os
import re
import sys

MAX_COPIES = 8
RESOURCE = re.compile(r"^a class file of the run-time image as a resource: (\S+) of module (\S+)$")
PROXY = re.compile(r"^a proxy class for interfaces for which none was generated when the program was translated: (.*)$")
PATTERN = re.compile(r"^a class defined at run time that is not part of the translated program( once more)? \((.*?)\)(, hidden)?(?:, a nestmate of ([^,:]+))?, loader (\d+)(?:, with ([^,:]+))?(?:, module ([^,:]+))?: ([0-9a-f]*)$")


def main():
    actual, directory = sys.argv[1], sys.argv[2]
    found = {}   # hash -> (bytes, once_more, how)
    groups = set()
    proxies = set()
    resources = set()
    for line in open(actual, encoding="utf-8", errors="replace"):
        fields = line.split()
        if "unsupported" not in fields[1:3]:
            continue
        try:
            text = bytes.fromhex(fields[fields.index("unsupported") + 1]).decode("utf-8", errors="replace")
        except ValueError:
            continue
        r = RESOURCE.match(text)
        if r:
            resources.add((r.group(2), r.group(1)))
            continue
        p = PROXY.match(text)
        if p:
            proxies.add(tuple(n.strip().replace(".", "/") for n in p.group(1).split(",") if n.strip()))
            continue
        m = PATTERN.match(text)
        if not m:
            continue
        data = bytes.fromhex(m.group(8))
        how = " ".join((["hidden"] if m.group(3) else []) + (["nestmate=" + m.group(4).replace(".", "/")] if m.group(4) else [])
                       + ["loader=" + m.group(5)] + (["module=" + m.group(7)] if m.group(7) else []))
        key = hashlib.sha256(data + how.encode()).hexdigest()[:24]
        # (the other classes its loader — one of the program's — had defined: with them it is a group)
        others = tuple(sorted(k for k in (m.group(6) or "").split() if k != "-"))
        # (one more copy is for a class by itself: in a group a loader has every class once)
        found[key] = (data, found.get(key, (None, False, ""))[1] or (bool(m.group(1)) and not others), how)
        if others and key not in others:
            groups.add(tuple(sorted(others + (key,))))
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
    # a class file of the run-time image that was asked for as a resource: its module and name
    for module, name in sorted(resources):
        path = os.path.join(directory, hashlib.sha256(("resource " + module + " " + name).encode()).hexdigest()[:24] + ".resource")
        if not os.path.exists(path):
            open(path, "w").write(module + " " + name + "\n")
            added = True
    # a list of interfaces a proxy class was asked for: their names, one to a line
    for names in sorted(proxies):
        path = os.path.join(directory, hashlib.sha256(("proxy " + " ".join(names)).encode()).hexdigest()[:24] + ".proxy")
        if not os.path.exists(path):
            open(path, "w").write("".join(n + "\n" for n in names))
            added = True
    # a group: the files' names; a group that is part of a new one is replaced by it
    existing = {}
    for name in os.listdir(directory):
        if name.endswith(".group"):
            existing[name] = tuple(open(os.path.join(directory, name)).read().split())
    for members in sorted(groups):
        if any(set(members) <= set(old) for old in existing.values()):
            continue
        for name, old in list(existing.items()):
            if set(old) <= set(members):
                os.remove(os.path.join(directory, name))
                del existing[name]
        name = hashlib.sha256(" ".join(members).encode()).hexdigest()[:24] + ".group"
        open(os.path.join(directory, name), "w").write(" ".join(members) + "\n")
        existing[name] = members
        added = True
    return 3 if added else 0


if __name__ == "__main__":
    sys.exit(main())
