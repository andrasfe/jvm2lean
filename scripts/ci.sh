#!/usr/bin/env bash
# The whole pipeline, in the order CI runs it.  Every step is deterministic; any failure stops it.
#   scripts/ci.sh            everything, mutation testing on a sample
#   MUTATION=full scripts/ci.sh   everything, all mutants
#   MUTATION=skip scripts/ci.sh   everything except mutation testing
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. scripts/subject.lock
step() { printf '\n=== %s ===\n' "$1"; }

step "1. no sorry / axiom / native_decide in any Lean source"
python3 scripts/forbid.py

step "2. toolchain"
GOT_JDK="$(java -XshowSettings:properties -version 2>&1 | sed -n 's/^ *java.version = //p')"
if [ "$GOT_JDK" != "$JDK_VERSION" ]; then
  echo "JDK $GOT_JDK found, the lock file pins $JDK_VERSION (generated code would not be reproducible)" >&2
  exit 1
fi
./scripts/build_tools.sh
./scripts/fetch_subject.sh

step "3. the committed Lean is exactly what the converter generates"
java -cp out/tools jvm2lean.Main convert out/subject-classes . "TheAlgorithms/Java@${SUBJECT_COMMIT:0:7}"
git diff --exit-code --stat -- Gen Gen.lean

step "4. build the model and the interpreter; regenerate the test-derived theorems"
./scripts/lake.sh build JVM jvmrun
python3 scripts/tests2lean.py "subjects/$SUBJECT_NAME" out/gen/manifest.json .lake/build/bin/jvmrun \
  Specs/TheAlgorithms/Tests.lean out/specs/tests.json
git diff --exit-code --stat -- Specs/TheAlgorithms/Tests.lean

step "5. check every proof: lifting equivalences, closed forms, specs"
./scripts/lake.sh build Gen Specs audit

step "6. kernel-level axiom audit"
./scripts/audit.sh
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

step "8. the model agrees with the real JVM on the subject's methods"
./scripts/subjecttest.sh "$SUBJECT_SEED" "$SUBJECT_CASES"

step "9. every specification is tied to quoted evidence; counterexamples reproduce on the JVM"
python3 scripts/check_evidence.py Specs/TheAlgorithms/registry.json out/specs/tests.json out/audit/theorems.txt

step "10. mutation testing of the model"
case "${MUTATION:-sample}" in
  skip) echo "skipped" ;;
  full) python3 scripts/mutate.py ;;
  *)    python3 scripts/mutate.py --limit 30 ;;
esac

step "11. report"
python3 scripts/report.py
echo "ALL GATES PASSED"
