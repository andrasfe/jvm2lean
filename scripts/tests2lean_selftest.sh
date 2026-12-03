#!/usr/bin/env bash
# The forms of assertions that scripts/tests2lean.py reads and the subject's tests do not use
# (assertSame, assertNotNull): the fixture tests/tests2lean is run on the real JVM — each of its
# assertions must hold there — and translated into Specs/Fixture/Tests.lean, whose theorems the
# kernel checks when Specs is built.
#   scripts/tests2lean_selftest.sh [manifest.json] [jvmrun]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
MANIFEST="${1:-out/gen/manifest.json}"
JVMRUN="${2:-.lake/build/bin/jvmrun}"
OUT=out/tests2lean-fixture
rm -rf "$OUT"; mkdir -p "$OUT/classes"
javac -d "$OUT/classes" tests/tests2lean/src/test/java/fixture/*.java
java -cp "$OUT/classes" fixture.JdkLiteralsTest
python3 scripts/tests2lean.py tests/tests2lean "$MANIFEST" "$JVMRUN" Specs/Fixture/Tests.lean "$OUT/tests.json" \
  --jdk --namespace Fixture.Tests
python3 - "$OUT/tests.json" <<'PY'
import json, sys
recs = json.load(open(sys.argv[1]))["assertions"]
bad = [r for r in recs if r["status"] != "established"]
for r in bad:
    print(f"tests2lean fixture: {r['file']}:{r['line']}: {r['status']} ({r['model']})", file=sys.stderr)
print(f"tests2lean fixture: {len(recs) - len(bad)} of {len(recs)} assertions established")
sys.exit(1 if bad or not recs else 0)
PY
