#!/usr/bin/env python3
"""Run a command with every process it starts under the memory guard (scripts/guard.py).

    scripts/guarded.py [--timeout SECONDS] lake build Specs

Any process of the command's tree over JVM2LEAN_TREE_MEMORY_MB (default 10000: the largest
module of the project takes some 4 GB to check) stops the whole tree, as does the machine
running short of memory (JVM2LEAN_KEEP_GB).  The exit status is then 137, with a line on
standard error that says why.  With --timeout, the tree is stopped after that many seconds,
with exit status 124.  Meant for builds: a mutant of the model can make the evaluation
in a proof (JVM/Props.lean, decide) allocate without end, as it can make an interpreter.
"""
import os
import signal
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard  # noqa: E402


def main():
    args = sys.argv[1:]
    limit = None
    if args[:1] == ["--timeout"]:
        limit = float(args[1])
        args = args[2:]
    if not args:
        sys.exit(__doc__)
    cap = int(os.environ.get("JVM2LEAN_TREE_MEMORY_MB", "10000"))
    g = guard.Guard(cap_mb=cap, interval=0.25)
    p = subprocess.Popen(args)
    g.add_tree(p.pid)

    def forward(sig, _frame):
        try:
            p.send_signal(sig)
        except ProcessLookupError:
            pass
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, forward)
    try:
        rc = p.wait(timeout=limit)
    except subprocess.TimeoutExpired:
        g._kill_tree(p.pid)
        p.wait()
        g.stop()
        print(f"guarded: {' '.join(args[:3])} took more than {limit:.0f} s and was stopped", file=sys.stderr)
        sys.exit(124)
    g.stop()
    if g.was_over(p.pid):
        time.sleep(0.3)        # (the rest of the tree is being stopped)
        why = "the machine ran short of memory" if g.panic else f"a process took more than {cap} MB"
        print(f"guarded: {why}: {' '.join(args[:3])} was stopped", file=sys.stderr)
        sys.exit(137)
    sys.exit(rc if rc >= 0 else 128 - rc)


if __name__ == "__main__":
    main()
