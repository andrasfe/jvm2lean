#!/usr/bin/env bash
# Conformance of the Lean model against the real JVM on random Java programs (compiled with javac):
# class hierarchies, interfaces, static state, exceptions, strings, boxes, lambdas, collections.
#   scripts/conformance_java.sh <seed> <packages> <cases-per-method> [jvmrun-binary]
set -euo pipefail
# The reference JVM is started with nothing on its standard input: what descriptor 0 is (a
# terminal, a pipe, a socket of whoever started the script) is something a program can see
# (System.inheritedChannel, System.console), and must not differ from run to run.
exec < /dev/null
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${1:-11}"; N="${2:-40}"; K="${3:-24}"; RUN="${4:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/rj"
rm -rf "$OUT"; mkdir -p "$OUT/cwd"
JAVA=(nice -n "${JVM2LEAN_NICE:-0}" java -Xmx4g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true
      --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$ROOT/out/tools")
"${JAVA[@]}" jvm2lean.Main randjava "$OUT/src" "$OUT/classes" "$SEED" "$N"
# Enum.valueOf goes through reflection (unsupported); javac puts a valueOf into every enum
( cd "$OUT/cwd" && "${JAVA[@]}" -Djvm2lean.subjectOnly=1 -Djvm2lean.trusted=1 -Djvm2lean.skip='\.valueOf:\(Ljava/lang/String;\)' jvm2lean.Main harness "$OUT/classes" "$OUT" "$SEED" "$K" )
"${JAVA[@]}" jvm2lean.Main ir "$OUT/classes" "$OUT/subject.ir"
python3 "$ROOT/scripts/runcases.py" "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual" --no-unsupported
