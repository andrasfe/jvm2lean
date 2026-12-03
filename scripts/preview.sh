#!/usr/bin/env bash
# The preview features of the JDK (tests/preview): language features and APIs that exist only
# with --enable-preview — the tests are compiled with it and the real JVM is started with it —
# and its incubator module, the vector API, which is there only when asked for (--add-modules),
# run on the real JVM and on the Lean model, as the feature suite is (scripts/features.sh).
#   scripts/preview.sh [cases-per-method] [jvmrun-binary]
set -euo pipefail
# The reference JVM is started with nothing on its standard input: what descriptor 0 is (a
# terminal, a pipe, a socket of whoever started the script) is something a program can see
# (System.inheritedChannel, System.console), and must not differ from run to run.
exec < /dev/null
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
K="${1:-12}"; RUN="${2:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/preview"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/cwd"
RELEASE="$(java -XshowSettings:properties -version 2>&1 | sed -n 's/^ *java.specification.version = //p')"
javac -nowarn --enable-preview --release "$RELEASE" --add-modules jdk.incubator.vector -d "$OUT/classes" "$ROOT"/tests/preview/feat/*.java
JAVA=(nice -n "${JVM2LEAN_NICE:-0}" java --enable-preview --add-modules jdk.incubator.vector --enable-native-access=ALL-UNNAMED -Xmx4g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true
      --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$ROOT/out/tools")
( cd -P "$OUT/cwd" && "${JAVA[@]}" -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Djvm2lean.subjectOnly=1 -Djvm2lean.trusted=1 jvm2lean.Main harness "$OUT/classes" "$OUT" 7 "$K" )
python3 "$ROOT/scripts/runcases.py" "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual"
python3 "$ROOT/scripts/featsum.py" "$OUT"
