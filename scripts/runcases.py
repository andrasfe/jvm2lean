#!/usr/bin/env python3
"""Run the Lean interpreter on a file of cases with a few processes.

Usage: scripts/runcases.py <jvmrun> <program.ir> <cases> <settings> <out> [--expected <file>]

The cases are dealt out to the processes in turn (JVM2LEAN_THREADS, default 2) — the slow
ones of a suite stand together, and consecutive blocks would leave one process with all of
them —; the outcomes are put back in the order of the cases, so the result is the same as
that of one run.

With --expected (the JVM's outcomes): a case whose outcome is the same in the interpreter's
three test environments but is not the JVM's is run again in twelve more environments.  If the
outcome is not the same in all of them, it depends on the environment (the three agreed by
chance — a random number from a clock-seeded generator has few possible values) and the case
is reported as `envdep`, like any other such case.
"""
import os
import subprocess
import sys


MORE_SEEDS = "1 4 5 6 7 8 9 10 11 12 13 14 15"


def recheck(jvmrun, ir, cases, settings, out, expected_path):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from compare import agree, load
    exp = load(expected_path)
    act = load(out)
    by_id = {c[0].split(" ", 2)[1]: c for c in cases}
    suspects = [cid for cid, e in exp.items()
                if cid in act and cid in by_id and act[cid].startswith(("ret", "threw")) and not act[cid].startswith("ret opaque")
                and not agree(e, act[cid])]
    if not suspects:
        return
    pc = out + ".recheck.cases"
    with open(pc, "w", encoding="utf-8") as f:
        f.write("".join("".join(by_id[cid]) for cid in suspects))
    cmd = f"ulimit -s 65520 2>/dev/null; JVMRUN_SEEDS='{MORE_SEEDS}' nice -n 19 '{jvmrun}' '{ir}' '{pc}' '{settings}'"
    r = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True)
    os.remove(pc)
    again = dict(l.split(" ", 1) for l in r.stdout.strip().split("\n") if " " in l)
    changed = {cid: v for cid, v in again.items() if v.startswith("envdep ")}
    if not changed:
        return
    lines = open(out, encoding="utf-8").read().split("\n")
    for k, l in enumerate(lines):
        cid = l.split(" ", 1)[0]
        if cid in changed:
            lines[k] = cid + " " + changed[cid]
    open(out, "w", encoding="utf-8").write("\n".join(lines))
    print(f"runcases: {len(changed)} of {len(suspects)} disagreeing cases depend on the environment "
          f"(seen in {len(MORE_SEEDS.split()) - 1} more environments)", file=sys.stderr)


def main():
    args = sys.argv[1:]
    expected = None
    if "--expected" in args:
        k = args.index("--expected")
        expected = args[k + 1]
        del args[k:k + 2]
    jvmrun, ir, cases_path, settings, out = args[:5]
    jobs = int(os.environ.get("JVM2LEAN_THREADS", "2"))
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
        part = cases[k::jobs]
        pc = f"{out}.part{k}.cases"
        with open(pc, "w", encoding="utf-8") as f:
            f.write("".join("".join(c) for c in part))
        # (JVMRUN_TIMES=1: how long each case took, in <out>.part<k>.times)
        times = f" 2> '{out}.part{k}.times'" if os.environ.get("JVMRUN_TIMES") else ""
        cmd = f"ulimit -s 65520 2>/dev/null; nice -n 19 '{jvmrun}' '{ir}' '{pc}' '{settings}' > '{out}.part{k}'{times}"
        procs.append(subprocess.Popen(["bash", "-c", cmd]))
    rc = 0
    for p in procs:
        rc = max(rc, p.wait())
    lines = {}
    for k in range(jobs):
        for line in open(f"{out}.part{k}", encoding="utf-8"):
            lines[line.split(" ", 1)[0].rstrip("\n")] = line if line.endswith("\n") else line + "\n"
        os.remove(f"{out}.part{k}")
        os.remove(f"{out}.part{k}.cases")
    with open(out, "w", encoding="utf-8") as f:
        for c in cases:
            line = lines.get(c[0].split(" ", 2)[1])
            if line is not None:
                f.write(line)
    if rc == 0 and expected:
        recheck(jvmrun, ir, cases, settings, out, expected)
    return rc


if __name__ == "__main__":
    sys.exit(main())
