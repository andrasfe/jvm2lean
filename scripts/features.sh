#!/usr/bin/env bash
# The Java feature suite (tests/features): hand-written programs, one per language or library
# feature, run on the real JVM and on the Lean model.
#   scripts/features.sh [cases-per-method] [jvmrun-binary]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
K="${1:-12}"; RUN="${2:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/feat"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/cwd"
javac -d "$OUT/classes" "$ROOT"/tests/features/feat/*.java
JAVA=(nice -n 19 java -Xmx4g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true -Djava.nio.channels.spi.SelectorProvider=sun.nio.ch.PollSelectorProvider
      --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$ROOT/out/tools")
( cd -P "$OUT/cwd" && "${JAVA[@]}" -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Djvm2lean.subjectOnly=1 -Djvm2lean.trusted=1 jvm2lean.Main harness "$OUT/classes" "$OUT" 7 "$K" )
python3 "$ROOT/scripts/runcases.py" "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual"
python3 "$ROOT/scripts/featsum.py" "$OUT"
