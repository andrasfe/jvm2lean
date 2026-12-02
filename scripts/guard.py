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
        out = subprocess.run(["vm_stat"], capture_output=True, text=True, timeout=5).stdout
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
        last_system = 0.0
        while not self.stopped:
            time.sleep(self.interval)
            with self.lock:
                pids = list(self.pids)
            if not pids:
                continue
            try:
                out = subprocess.run(["ps", "-o", "pid=,rss=", "-p", ",".join(map(str, pids))],
                                     capture_output=True, text=True, timeout=5).stdout
            except (OSError, subprocess.TimeoutExpired):
                continue
            for line in out.split("\n"):
                f = line.split()
                if len(f) == 2 and f[1].isdigit() and int(f[1]) > self.cap_kb:
                    self.over.add(int(f[0]))
                    self._kill(int(f[0]))
            if time.time() - last_system > 1.0:
                last_system = time.time()
                free = available_gb()
                if free is not None and free < self.keep_gb:
                    self.panic = True
                    for pid in pids:
                        self.over.add(pid)
                        self._kill(pid)


def check_before_start(need_gb=KEEP_GB + 8):
    """Refuse to start heavy work on a machine that is already short of memory."""
    free = available_gb()
    if free is not None and free < need_gb:
        raise SystemExit(f"only {free:.0f} GB of memory are available (this job wants {need_gb} GB to be): not started")
