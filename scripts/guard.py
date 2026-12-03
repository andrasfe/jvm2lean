#!/usr/bin/env python3
"""A cap on the memory of the processes a script starts.

A mutant of the model may allocate without end, and what stops it elsewhere does not stop it
here: macOS does not enforce `ulimit -v`, and a time limit of seconds is long enough to take
all the memory of the machine.  A script that starts interpreters registers them here; a
thread looks at their resident size several times a second and kills any that is over the
cap — and, if the machine as a whole runs short of memory, all of them, after which the
script is to stop (`panic`).

    guard = Guard(cap_mb=4000)
    p = subprocess.Popen([... "exec nice -n 19 jvmrun ..."], start_new_session=True)
    guard.add(p.pid)                   # the process itself is the interpreter (`exec`)
    ...
    guard.remove(p.pid); guard.was_over(p.pid)

A command with processes of its own (lake, which starts a lean process per module) is watched
as a tree: `add_tree(pid)` caps every process descended from `pid`, and one over the cap stops
the whole tree (scripts/guarded.py runs a command so).
"""
import os
import re
import signal
import subprocess
import threading
import time

# An interpreter with the program of the feature suite and its start-up in three environments
# holds about 1.1 GB; a case adds to that for as long as it runs.
CAP_MB = int(os.environ.get("JVM2LEAN_MEMORY_MB", "4000"))
# What the machine must keep available whatever the processes of the script do.
KEEP_GB = int(os.environ.get("JVM2LEAN_KEEP_GB", "24"))


def available_gb():
    """Memory the system can give out without swapping (free, inactive, speculative, purgeable)."""
    try:
        out = subprocess.run(["vm_stat"], capture_output=True, text=True, errors="replace", timeout=5).stdout
    except (OSError, subprocess.TimeoutExpired):
        return None
    page = re.search(r"page size of (\d+) bytes", out)
    if not page:
        return None
    pages = 0
    for name in ("Pages free", "Pages inactive", "Pages speculative", "Pages purgeable"):
        m = re.search(name + r":\s+(\d+)", out)
        if m:
            pages += int(m.group(1))
    return pages * int(page.group(1)) / 2 ** 30


class Guard:
    def __init__(self, cap_mb=CAP_MB, keep_gb=KEEP_GB, interval=0.1):
        self.cap_kb = cap_mb * 1024
        self.keep_gb = keep_gb
        self.interval = interval
        self.pids = set()
        self.trees = set()
        self.over = set()
        self.panic = False
        self.lock = threading.Lock()
        self.stopped = False
        self.thread = threading.Thread(target=self._watch, daemon=True)
        self.thread.start()

    def add(self, pid):
        with self.lock:
            self.pids.add(pid)

    def remove(self, pid):
        with self.lock:
            self.pids.discard(pid)
            self.trees.discard(pid)

    def add_tree(self, pid):
        """Watch `pid` and every process descended from it."""
        with self.lock:
            self.trees.add(pid)

    def was_over(self, pid):
        return pid in self.over

    def stop(self):
        self.stopped = True

    @staticmethod
    def _kill(pid):
        for send in (lambda: os.killpg(pid, signal.SIGKILL), lambda: os.kill(pid, signal.SIGKILL)):
            try:
                send()
            except (ProcessLookupError, PermissionError):
                pass

    def _watch(self):
        # (the watch must not end while there is something to watch: an error of one round is
        # passed over, and the next round looks again)
        last_system = [0.0]
        while not self.stopped:
            time.sleep(self.interval)
            try:
                self._round(last_system)
            except Exception:   # noqa: BLE001
                pass

    def _round(self, last_system):
        with self.lock:
            pids = list(self.pids)
            trees = list(self.trees)
        if not pids and not trees:
            return
        if trees:
            self._watch_trees(trees)
        if pids:
            out = subprocess.run(["ps", "-o", "pid=,rss=", "-p", ",".join(map(str, pids))],
                                 capture_output=True, text=True, errors="replace", timeout=5).stdout
            for line in out.split("\n"):
                f = line.split()
                if len(f) == 2 and f[1].isdigit() and int(f[1]) > self.cap_kb:
                    self.over.add(int(f[0]))
                    self._kill(int(f[0]))
        if time.time() - last_system[0] > 1.0:
            last_system[0] = time.time()
            free = available_gb()
            if free is not None and free < self.keep_gb:
                self.panic = True
                for pid in pids:
                    self.over.add(pid)
                    self._kill(pid)
                for root in trees:
                    self._kill_tree(root)

    @staticmethod
    def _processes():
        """(children by parent, resident size in KB by process) of every process of the machine."""
        out = subprocess.run(["ps", "-axo", "pid=,ppid=,rss="], capture_output=True, text=True, errors="replace",
                             timeout=5).stdout
        children, rss = {}, {}
        for line in out.split("\n"):
            f = line.split()
            if len(f) == 3 and all(x.isdigit() for x in f):
                children.setdefault(int(f[1]), []).append(int(f[0]))
                rss[int(f[0])] = int(f[2])
        return children, rss

    @staticmethod
    def _descendants(root, children):
        seen, todo = [], [root]
        while todo:
            p = todo.pop()
            seen.append(p)
            todo.extend(children.get(p, []))
        return seen

    def _kill_tree(self, root):
        try:
            children, _ = self._processes()
        except (OSError, subprocess.TimeoutExpired):
            children = {}
        self.over.add(root)
        for p in reversed(self._descendants(root, children)):     # the leaves first
            try:
                os.kill(p, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass

    def _watch_trees(self, trees):
        try:
            children, rss = self._processes()
        except (OSError, subprocess.TimeoutExpired):
            return
        for root in trees:
            if any(rss.get(p, 0) > self.cap_kb for p in self._descendants(root, children)):
                self._kill_tree(root)


def check_before_start(need_gb=KEEP_GB + 8):
    """Refuse to start heavy work on a machine that is already short of memory."""
    free = available_gb()
    if free is not None and free < need_gb:
        raise SystemExit(f"only {free:.0f} GB of memory are available (this job wants {need_gb} GB to be): not started")
