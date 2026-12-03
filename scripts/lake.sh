#!/usr/bin/env bash
# Run lake politely: low priority and a bounded number of threads.
# (lake runs LEAN_NUM_THREADS jobs, each a lean process with LEAN_NUM_THREADS workers.)
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${JVM2LEAN_THREADS:-2}"
exec nice -n "${JVM2LEAN_NICE:-0}" lake "$@"
