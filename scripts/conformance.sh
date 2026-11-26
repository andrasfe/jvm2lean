#!/usr/bin/env bash
# Conformance of the Lean model against the real JVM on random bytecode programs.
#   scripts/conformance.sh <seed> <classes> <inputs-per-method> [jvmrun-binary]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${1:-7}"; N="${2:-300}"; K="${3:-6}"; RUN="${4:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/diff"
mkdir -p "$OUT"
# -XX:-OmitStackTraceInFastThrow: always give implicit exceptions their message (determinism)
nice -n 19 java -Xmx768m -XX:-OmitStackTraceInFastThrow -cp "$ROOT/out/tools" jvm2lean.Main randgen "$OUT" "$SEED" "$N" "$K"
( ulimit -s 65520 2>/dev/null || true; nice -n 19 "$RUN" "$OUT/conf.ir" "$OUT/conf.cases" > "$OUT/conf.actual" )
python3 "$ROOT/scripts/compare.py" "$OUT/conf.expected" "$OUT/conf.actual" --no-unsupported
