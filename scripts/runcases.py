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

The interpreters are watched (scripts/guard.py): one that takes more memory than
JVM2LEAN_SUITE_MEMORY_MB (default 12000) is stopped — a program of a suite that makes the model
run without end must not take the machine with it —, and so are all of them if the machine
runs short.  The case it was on is named, its outcome and those after it are missing, and
the run fails.
"""
import os
import subprocess
import sys
# (JVM2LEAN_NICE: the niceness of the processes started here; 0 unless set)
NICE = os.environ.get("JVM2LEAN_NICE", "0")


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
    cmd = f"ulimit -s 65520 2>/dev/null; JVMRUN_SEEDS='{MORE_SEEDS}' nice -n {NICE} '{jvmrun}' '{ir}' '{pc}' '{settings}'"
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
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import guard
    cap = int(os.environ.get("JVM2LEAN_SUITE_MEMORY_MB", "12000"))
    watch = guard.Guard(cap_mb=cap)
    procs = []
    for k in range(jobs):
        part = cases[k::jobs]
        pc = f"{out}.part{k}.cases"
        with open(pc, "w", encoding="utf-8") as f:
            f.write("".join("".join(c) for c in part))
        # (JVMRUN_TIMES=1: how long each case took, in <out>.part<k>.times)
        times = f" 2> '{out}.part{k}.times'" if os.environ.get("JVMRUN_TIMES") else ""
        cmd = f"ulimit -s 65520 2>/dev/null; exec nice -n {NICE} '{jvmrun}' '{ir}' '{pc}' '{settings}' > '{out}.part{k}'{times}"
        p = subprocess.Popen(["bash", "-c", cmd], start_new_session=True)
        watch.add(p.pid)
        procs.append(p)
    rc = 0
    for k, p in enumerate(procs):
        r = p.wait()
        watch.remove(p.pid)
        if watch.was_over(p.pid):
            done = [l.split(" ", 1)[0] for l in open(f"{out}.part{k}", encoding="utf-8", errors="replace") if l.strip()]
            ids = [c[0].split(" ", 2)[1] for c in cases[k::jobs]]
            at = ids[len(done)] if len(done) < len(ids) else "?"
            print(f"runcases: an interpreter was stopped for the memory it took "
                  f"({'the machine ran short' if watch.panic else 'more than ' + str(cap) + ' MB'}) while on case {at}; "
                  f"{len(ids) - len(done)} cases of its share have no outcome", file=sys.stderr)
            r = r or 1
        rc = max(rc, abs(r))
    watch.stop()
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
