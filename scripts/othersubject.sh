#!/usr/bin/env bash
# Another codebase, as it comes: the classes of a jar run method by method on the real JVM
# and on the Lean model, as the subject's are (scripts/subjecttest.sh) — without proofs or
# specifications: what the model says of code it was not written for.
#   scripts/othersubject.sh <jar> <name> [cases-per-method] [jvmrun-binary] [dependency.jar ...]
# The harness does not run a method that can reach files, the network, processes or threads
# (it runs code nobody has read); with TRUSTED=1 it runs every method, for a codebase that is
# known.
set -euo pipefail
# The reference JVM is started with nothing on its standard input: what descriptor 0 is (a
# terminal, a pipe, a socket of whoever started the script) is something a program can see
# (System.inheritedChannel, System.console), and must not differ from run to run.
exec < /dev/null
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
JAR="$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")"; NAME="$2"; K="${3:-6}"; RUN="${4:-$ROOT/.lake/build/bin/jvmrun}"
shift; shift; [ $# -gt 0 ] && shift; [ $# -gt 0 ] && shift
DEPS=(); for d in "$@"; do DEPS+=("$(cd "$(dirname "$d")" && pwd -P)/$(basename "$d")"); done
OUT="$ROOT/out/other/$NAME"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/cwd" "$OUT/defined"
( cd "$OUT/classes" && jar xf "$JAR" && rm -rf META-INF module-info.class )
JAVA=(nice -n "${JVM2LEAN_NICE:-0}" java --enable-native-access=ALL-UNNAMED -Xmx6g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true
      --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$ROOT/out/tools")
# (classes the code makes at run time are learned as for the feature suite, into a directory of this run)
for round in 1 2 3 4 5 6; do
  rm -rf "$OUT/cwd"; mkdir -p "$OUT/cwd"
  ( cd -P "$OUT/cwd" && "${JAVA[@]}" -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Djvm2lean.defined="$OUT/defined" -Djvm2lean.subjectOnly=1 ${TRUSTED:+-Djvm2lean.trusted=1} jvm2lean.Main harness "$OUT/classes" "$OUT" 7 "$K" ${DEPS[@]+"${DEPS[@]}"} )
  python3 "$ROOT/scripts/runcases.py" "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
  if python3 "$ROOT/scripts/learn.py" "$OUT/subject.actual" "$OUT/defined"; then break; fi
  echo "othersubject: the code made classes at run time that were not part of the translated program; translating again (round $round)"
done
python3 "$ROOT/scripts/compare.py" "$OUT/subject.expected" "$OUT/subject.actual" || true
python3 "$ROOT/scripts/featsum.py" "$OUT"
