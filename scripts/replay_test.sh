#!/usr/bin/env bash
# A client of a public HTTP endpoint run in the model and on HotSpot from the same recording of
# its exchanges (issue #12; jvm2lean.Recording):
#   scripts/replay_test.sh [jvmrun-binary]            replay tests/recorded/example.rec
#   scripts/replay_test.sh --record                   record it again (talks to example.com)
# On HotSpot the recorded hosts resolve to the loopback address, where the harness serves the
# recorded replies (port 80 on the wildcard address: macOS lets anyone bind it); in the model the
# test environments answer the connection with them.
set -euo pipefail
exec < /dev/null
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
OUT="$ROOT/out/replay"
REC="$ROOT/tests/recorded/example.rec"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/cwd" "$OUT/defined"
javac -d "$OUT/classes" tests/recorded/recorded/*.java
CP="$ROOT/out/tools:$ROOT/out/tools-replay"
if [ "${1:-}" = "--record" ]; then
  java -cp "$CP" jvm2lean.Main record "$OUT/classes" "$REC" recorded.Fetch example example.com:80
  exit 0
fi
RUN="${1:-$ROOT/.lake/build/bin/jvmrun}"
JAVA=(nice -n "${JVM2LEAN_NICE:-0}" java --enable-native-access=ALL-UNNAMED -Xmx4g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true
      --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$CP")
( cd -P "$OUT/cwd" && "${JAVA[@]}" -Djvm2lean.recording="$REC" -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Djvm2lean.defined="$OUT/defined" -Djvm2lean.subjectOnly=1 -Djvm2lean.trusted=1 -Djvm2lean.extra=0 jvm2lean.Main harness "$OUT/classes" "$OUT" 7 1 )
python3 scripts/runcases.py "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
python3 scripts/compare.py "$OUT/subject.expected" "$OUT/subject.actual"
# the case is the client's, and HotSpot got the recorded reply (a request other than the recorded one gets none)
grep -q " ret str " "$OUT/subject.expected" || { echo "replay: the client did not return on HotSpot" >&2; cat "$OUT/subject.expected" >&2; exit 1; }
python3 - "$OUT/subject.expected" "$OUT/subject.actual" <<'PY'
import sys
sys.path.insert(0, "scripts")
from compare import load, agree
e, a = load(sys.argv[1]), load(sys.argv[2])
bad = [k for k in e if not (k in a and (agree(e[k], a[k]) or a[k].startswith("envdep ") and agree(e[k], a[k][len("envdep "):])))]
print("replay:", len(e) - len(bad), "of", len(e), "cases agree in the typical environment")
sys.exit(1 if bad else 0)
PY
