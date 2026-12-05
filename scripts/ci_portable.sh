#!/usr/bin/env bash
# The gates that do not need the JDK the model is of (scripts/subject.lock): what CI runs on
# every push, on any machine.
#
# The whole pipeline (scripts/ci.sh) — the generated program and its digest, the proofs about
# it, the differential suites against that JDK's runs, mutation testing — runs where that JDK
# runs; REPORT.md names the commit it ran on and what it found.  Here:
#   1. the converter and the harness compile; `jvm2lean compare` passes its self-test
#   2. no sorry / axiom / native_decide in any written Lean source
#   3. the model, the statements about it (JVM/Props.lean, JVM/Steps.lean) and the interpreter
#      build: the kernel checks every proof of the model
#   4. the kernel-level axiom audit of the model, with its self-test
#   5. the list of mutants that are not caught names mutants of the model as it is and is not
#      longer than on main
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. scripts/subject.lock

printf '\n=== 1. the converter and the harness compile ===\n'
GOT_JDK="$(java -XshowSettings:properties -version 2>&1 | sed -n 's/^ *java.version = //p')"
if [ "$GOT_JDK" != "$JDK_VERSION" ]; then
  echo "JDK $GOT_JDK found, the lock file pins $JDK_VERSION" >&2
  exit 1
fi
./scripts/build_tools.sh
for f in scripts/*.py; do python3 -m py_compile "$f"; done
# two versions of a class compared through observer methods (jvm2lean compare)
./scripts/compare_selftest.sh

printf '\n=== 2. no sorry / axiom / native_decide in any written Lean source ===\n'
python3 scripts/forbid.py
python3 scripts/check_log.py

printf '\n=== 3. the model, the statements about it and the interpreter: every proof checked by the kernel ===\n'
./scripts/lake.sh build JVM jvmrun

printf '\n=== 4. kernel-level axiom audit of the model ===\n'
mkdir -p out/audit
./scripts/lake.sh build audit
./scripts/lake.sh exe audit out/audit/theorems.txt JVM Run.Fast | tee out/audit/audit.log
./scripts/audit_selftest.sh

printf '\n=== 5. the list of mutants that are not caught ===\n'
# (GAPS_BASE: the commit a push or a pull request is measured against; otherwise origin/main)
python3 scripts/check_gaps.py "${GAPS_BASE:-origin/main}"

printf '\nTHE PORTABLE GATES PASSED (the whole pipeline: scripts/ci.sh on %s; see REPORT.md)\n' "$JDK_PLATFORM"
