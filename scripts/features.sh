#!/usr/bin/env bash
# The Java feature suite (tests/features): hand-written programs, one per language or library
# feature, run on the real JVM and on the Lean model.
#   scripts/features.sh [cases-per-method] [jvmrun-binary]
set -euo pipefail
# The reference JVM is started with nothing on its standard input: what descriptor 0 is (a
# terminal, a pipe, a socket of whoever started the script) is something a program can see
# (System.inheritedChannel, System.console), and must not differ from run to run.
exec < /dev/null
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
K="${1:-12}"; RUN="${2:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/feat"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/cwd"
javac -d "$OUT/classes" "$ROOT"/tests/features/feat/*.java
JAVA=(nice -n "${JVM2LEAN_NICE:-0}" java --enable-native-access=ALL-UNNAMED -Xmx4g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true
      --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$ROOT/out/tools")
# The classes the programs make at run time are part of the translated program only once the
# model has reported them (scripts/learn.py): those of earlier runs are in tests/features/defined;
# if a run reports more, the programs are translated and run again.
for round in 1 2 3 4 5 6 7 8; do
  rm -rf "$OUT/cwd"; mkdir -p "$OUT/cwd"
  ( cd -P "$OUT/cwd" && "${JAVA[@]}" -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Djvm2lean.defined="$ROOT/tests/features/defined" -Djvm2lean.subjectOnly=1 -Djvm2lean.trusted=1 jvm2lean.Main harness "$OUT/classes" "$OUT" 7 "$K" )
  python3 "$ROOT/scripts/runcases.py" "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
  if python3 "$ROOT/scripts/learn.py" "$OUT/subject.actual" "$ROOT/tests/features/defined"; then break; fi
  echo "features: the programs made classes at run time that were not part of the translated program; translating again (round $round)"
done
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual"
python3 "$ROOT/scripts/featsum.py" "$OUT"
