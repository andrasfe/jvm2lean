#!/usr/bin/env bash
# Differential test of the transcribed subject methods: real JVM vs Lean model.
#   scripts/subjecttest.sh [seed] [cases-per-method] [jvmrun-binary]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${1:-20261126}"; K="${2:-120}"; RUN="${3:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/diff"
mkdir -p "$OUT"
nice -n 19 java -Xmx2g -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages --add-opens java.base/java.lang=ALL-UNNAMED -cp "$ROOT/out/tools" jvm2lean.Main harness \
  "$ROOT/out/subject-classes" "$OUT" "$SEED" "$K" "$ROOT"/subjects/deps/*.jar
cp "$ROOT/out/gen/program.ir" "$OUT/subject.ir"
( ulimit -s 65520 2>/dev/null || true; nice -n 19 "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" > "$OUT/subject.actual" )
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual" --no-unsupported
