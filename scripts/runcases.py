#!/usr/bin/env python3
"""Run the Lean interpreter on a file of cases with a few processes.

Usage: scripts/runcases.py <jvmrun> <program.ir> <cases> <settings> <out> [processes]

The cases are cut into consecutive blocks, one per process (JVM2LEAN_THREADS, default 2, unless
given); the outputs are concatenated in order, so the result is the same as that of one run.
"""
import os
import subprocess
import sys


def main():
    jvmrun, ir, cases_path, settings, out = sys.argv[1:6]
    jobs = int(sys.argv[6]) if len(sys.argv) > 6 else int(os.environ.get("JVM2LEAN_THREADS", "2"))
    cases, cur = [], None
    for line in open(cases_path, encoding="utf-8"):
        if line.startswith("case "):
            cur = [line]
            cases.append(cur)
        elif cur is not None:
            cur.append(line)
    jobs = max(1, min(jobs, len(cases)))
    procs = []
    for k in range(jobs):
        part = cases[len(cases) * k // jobs:len(cases) * (k + 1) // jobs]
        pc = f"{out}.part{k}.cases"
        with open(pc, "w", encoding="utf-8") as f:
            f.write("".join("".join(c) for c in part))
        cmd = f"ulimit -s 65520 2>/dev/null; nice -n 19 '{jvmrun}' '{ir}' '{pc}' '{settings}' > '{out}.part{k}'"
        procs.append(subprocess.Popen(["bash", "-c", cmd]))
    rc = 0
    for p in procs:
        rc = max(rc, p.wait())
    with open(out, "w", encoding="utf-8") as f:
        for k in range(jobs):
            f.write(open(f"{out}.part{k}", encoding="utf-8").read())
            os.remove(f"{out}.part{k}")
            os.remove(f"{out}.part{k}.cases")
    return rc


if __name__ == "__main__":
    sys.exit(main())
