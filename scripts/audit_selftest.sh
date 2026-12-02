#!/usr/bin/env bash
# The audit must have teeth: a module with sorry, an axiom and native_decide has to be rejected.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p out/audit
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
