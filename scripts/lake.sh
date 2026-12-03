#!/usr/bin/env bash
# Run lake with a bounded number of threads, every process of it under the memory guard
# (scripts/guarded.py); low priority if JVM2LEAN_NICE says so.
# (lake runs LEAN_NUM_THREADS jobs, each a lean process with LEAN_NUM_THREADS workers.)
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${JVM2LEAN_THREADS:-2}"
exec python3 "$(dirname "$0")/guarded.py" nice -n "${JVM2LEAN_NICE:-0}" lake "$@"
