#!/usr/bin/env bash
# Differential test of the transcribed subject methods: real JVM vs Lean model.
#   scripts/subjecttest.sh [seed] [cases-per-method] [jvmrun-binary]
set -euo pipefail
# The reference JVM is started with nothing on its standard input: what descriptor 0 is (a
# terminal, a pipe, a socket of whoever started the script) is something a program can see
# (System.inheritedChannel, System.console), and must not differ from run to run.
exec < /dev/null
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${1:-20261126}"; K="${2:-120}"; RUN="${3:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/diff"
mkdir -p "$OUT"
# The harness runs subject code on the real JVM: give it an empty working directory of its own.
WD="$ROOT/out/harness-cwd"; rm -rf "$WD"; mkdir -p "$WD"
( cd -P "$WD" && nice -n "${JVM2LEAN_NICE:-0}" java -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Xmx4g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true \
    --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED \
    -Djvm2lean.ids="$ROOT/Gen/ids.tsv" -cp "$ROOT/out/tools" jvm2lean.Main harness \
    "$(cd "$ROOT/out/subject-classes" && pwd -P)" "$OUT" "$SEED" "$K" "$ROOT"/subjects/deps/*.jar )
# The harness wrote the program its cases refer to.  It must be the program the proofs are
# about (out/gen/program.ir, written by scripts/convert.sh); STRICT_GEN=1 makes that a gate.
if [ -f "$ROOT/out/gen/program.ir" ] && ! cmp -s <(tail -n +2 "$ROOT/out/gen/program.ir") <(tail -n +2 "$OUT/subject.ir"); then
  echo "note: out/gen/program.ir is not the program the harness tested (the conversion is older than the tools)"
  if [ "${STRICT_GEN:-0}" = 1 ]; then exit 1; fi
fi
python3 "$ROOT/scripts/runcases.py" "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
# A run that reaches something outside the model is reported as unverified, never as agreement.
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual"
