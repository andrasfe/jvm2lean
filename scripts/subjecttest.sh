#!/usr/bin/env bash
# Differential test of the transcribed subject methods: real JVM vs Lean model.
#   scripts/subjecttest.sh [seed] [cases-per-method] [jvmrun-binary]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${1:-20261126}"; K="${2:-120}"; RUN="${3:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/diff"
mkdir -p "$OUT"
# The harness runs subject code on the real JVM: give it an empty working directory of its own.
WD="$ROOT/out/harness-cwd"; rm -rf "$WD"; mkdir -p "$WD"
( cd "$WD" && nice -n 19 java -Xmx4g -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages \
    --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED \
    -Djvm2lean.ids="$ROOT/Gen/ids.tsv" -cp "$ROOT/out/tools" jvm2lean.Main harness \
    "$ROOT/out/subject-classes" "$OUT" "$SEED" "$K" "$ROOT"/subjects/deps/*.jar )
cp "$ROOT/out/gen/program.ir" "$OUT/subject.ir"
( ulimit -s 65520 2>/dev/null || true; nice -n 19 "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" > "$OUT/subject.actual" )
# A run that reaches something outside the model is reported as unverified, never as agreement.
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual"
