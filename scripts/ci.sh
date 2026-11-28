#!/usr/bin/env bash
# The whole pipeline, in the order CI runs it.  Every step is deterministic; any failure stops it.
#   scripts/ci.sh                 everything; a sample of the lifting proofs and of the mutants
#   LIFT=full scripts/ci.sh       check every lifting proof (hours)
#   MUTATION=full scripts/ci.sh   all mutants
#   LIFT=skip / MUTATION=skip     leave that part out
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. scripts/subject.lock
# A quicker run (CI on every push) may use fewer generated Java programs and fewer inputs per
# subject method than the lock file says; the report states the numbers that were run.
JAVA_PACKAGES="${QUICK_JAVA_PACKAGES:-$JAVA_PACKAGES}"
SUBJECT_CASES="${QUICK_SUBJECT_CASES:-$SUBJECT_CASES}"
step() { printf '\n=== %s ===\n' "$1"; }

step "1. toolchain"
GOT_JDK="$(java -XshowSettings:properties -version 2>&1 | sed -n 's/^ *java.version = //p')"
if [ "$GOT_JDK" != "$JDK_VERSION" ]; then
  echo "JDK $GOT_JDK found, the lock file pins $JDK_VERSION (generated code would not be reproducible)" >&2
  exit 1
fi
./scripts/build_tools.sh
./scripts/fetch_subject.sh

step "2. generate the Lean program; it must be the one recorded in Gen.digest"
./scripts/convert.sh
python3 scripts/gendigest.py --check

step "3. no sorry / axiom / native_decide in any Lean source, written or generated"
python3 scripts/forbid.py

step "4. build the model and the interpreter; regenerate the test-derived theorems"
./scripts/lake.sh build JVM jvmrun
python3 scripts/tests2lean.py "subjects/$SUBJECT_NAME" out/gen/manifest.json .lake/build/bin/jvmrun \
  Specs/TheAlgorithms/Tests.lean out/specs/tests.json
# the committed theorems are the generated ones
git diff --exit-code --stat -- Specs/TheAlgorithms/Tests.lean Specs/TheAlgorithms/Tests
test -z "$(git status --porcelain -- Specs/TheAlgorithms/Tests)"

step "5. check proofs: the program, the specifications, and lifting equivalences"
./scripts/lake.sh build Gen.Base audit
# the kernel replays the subject's unit tests: a few GB per module, so KERNEL_JOBS (default: as
# many as JVM2LEAN_THREADS) says how many of them are checked at a time
JVM2LEAN_THREADS="${KERNEL_JOBS:-${JVM2LEAN_THREADS:-2}}" ./scripts/lake.sh build Specs
SPEC_MODS="$(find Specs -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//; s#/#.#g' | tr '\n' ' ')"
case "${LIFT:-sample}" in
  skip) LIFT_MODS="" ;;
  full) ./scripts/lake.sh build Gen; LIFT_MODS="Gen" ;;
  *)    LIFT_MODS="$(python3 scripts/liftsample.py "${LIFT_SAMPLE:-40}" "$(git rev-parse HEAD)" | tr '\n' ' ')"
        # shellcheck disable=SC2086
        ./scripts/lake.sh build $LIFT_MODS ;;
esac
echo "lifting proofs checked in this run: ${LIFT:-sample} ($(echo $LIFT_MODS | wc -w | tr -d ' ') modules named)"

step "6. kernel-level axiom audit of everything built"
mkdir -p out/audit
# shellcheck disable=SC2086
./scripts/lake.sh exe audit out/audit/theorems.txt JVM Run.Fast Gen.Base $SPEC_MODS $LIFT_MODS | tee out/audit/audit.log
# the gate must have teeth: a module with sorry, an axiom and native_decide has to be rejected
cat > Specs/ZzAuditSelfTest.lean <<'LEAN'
theorem Specs.selftest_sorry : (1 : Nat) = 2 := by sorry
axiom Specs.selftest_axiom : (1 : Nat) = 3
theorem Specs.selftest_uses_axiom : (1 : Nat) = 3 := Specs.selftest_axiom
theorem Specs.selftest_native : (2 : Nat) = 2 := by native_decide
LEAN
cleanup() { rm -f Specs/ZzAuditSelfTest.lean; rm -f .lake/build/lib/lean/Specs/ZzAuditSelfTest.*; }
trap cleanup EXIT
./scripts/lake.sh build Specs.ZzAuditSelfTest >/dev/null 2>&1
if ./scripts/lake.sh exe audit out/audit/selftest.txt Specs.ZzAuditSelfTest > out/audit/selftest.log 2>&1; then
  echo "audit self-test FAILED: forbidden constructs were not detected" >&2; exit 1
fi
for needle in sorryAx "depends on \[Specs.selftest_axiom\]" native_decide; do
  grep -q "$needle" out/audit/selftest.log || { echo "audit self-test FAILED: $needle not reported" >&2; exit 1; }
done
echo "audit self-test: sorry, axiom and native_decide are all rejected"
cleanup; trap - EXIT

step "7. the model agrees with the real JVM on random bytecode"
./scripts/conformance.sh "$CONFORMANCE_SEED" "$CONFORMANCE_CLASSES" "$CONFORMANCE_INPUTS"

step "8. ... on random Java programs compiled by javac"
./scripts/conformance_java.sh "$JAVA_SEED" "$JAVA_PACKAGES" "$JAVA_CASES"

step "9. ... on the feature suite (tests/features)"
./scripts/features.sh "$FEATURE_CASES"
# ... and, for what depends on the classes being the application class loader's, on plain runs
./scripts/direct.sh

step "10. ... and on the subject's methods"
STRICT_GEN=1 ./scripts/subjecttest.sh "$SUBJECT_SEED" "$SUBJECT_CASES"

step "11. every specification is tied to quoted evidence; counterexamples reproduce on the JVM"
python3 scripts/check_evidence.py Specs/TheAlgorithms/registry.json out/specs/tests.json out/audit/theorems.txt

step "12. mutation testing of the model"
case "${MUTATION:-sample}" in
  skip) echo "skipped" ;;
  full) python3 scripts/mutate.py ;;
  *)    python3 scripts/mutate.py --limit "${MUTATION_SAMPLE:-30}" ;;
esac

step "13. report"
python3 scripts/report.py
echo "ALL GATES PASSED"
