#!/usr/bin/env bash
# Self-test of the harness's generators of aliased arguments and of sequences of calls (issue #11).
#   scripts/harness_selftest.sh [jvmrun-binary]
# 1. The harness runs on the classes of tests/harness/selftest; the model must agree with the JVM
#    on every case (out/harness).
# 2. Each bug of scripts/seeded_bugs.json, seeded into the model by scripts/mutate.py, must be
#    caught, by a case of the kind it needs — `_a` (arguments that share an object) or `_s`
#    (two calls in sequence) — and by no case of a single call on independent arguments (nor,
#    for a bug that needs two calls, by any single call).
set -euo pipefail
exec < /dev/null
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
RUN="${1:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/harness"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/cwd" "$OUT/defined"
javac -d "$OUT/classes" tests/harness/selftest/*.java
JAVA=(nice -n "${JVM2LEAN_NICE:-0}" java --enable-native-access=ALL-UNNAMED -Xmx6g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true
      --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$ROOT/out/tools")
( cd -P "$OUT/cwd" && "${JAVA[@]}" -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Djvm2lean.defined="$OUT/defined" -Djvm2lean.subjectOnly=1 -Djvm2lean.trusted=1 jvm2lean.Main harness "$OUT/classes" "$OUT" 7 6 )
python3 scripts/runcases.py "$RUN" "$OUT/subject.ir" "$OUT/subject.cases" "$OUT/subject.env" "$OUT/subject.actual" --expected "$OUT/subject.expected"
python3 scripts/compare.py "$OUT/subject.expected" "$OUT/subject.actual"
for kind in _a _s; do
  n="$(grep -c "^case m[0-9]*${kind}" "$OUT/subject.cases" || true)"
  echo "harness self-test: $n cases of kind $kind"
  [ "$n" -gt 0 ] || { echo "harness self-test: no case of kind $kind" >&2; exit 1; }
done
MUTATION_SUITES=harness MUTATION_JOBS=1 python3 scripts/mutate.py --seeded scripts/seeded_bugs.json
python3 - <<'PY'
import json, sys
bugs = {b["name"]: b for b in json.load(open("scripts/seeded_bugs.json"))["bugs"]}
rows = [json.loads(x) for x in open("out/mutation-seeded/progress.jsonl") if x.strip()][1:]
bad = 0
for r in rows:
    b = bugs[r["def"]]
    differs = r.get("differs", [])
    plain = [c for c in differs if c.split("_")[-1][:1].isdigit()]
    # a single call (a plain or an aliased case) cannot need two calls
    wrong = plain if b["needs"] == "_a" else [c for c in differs if "_s" not in c]
    ok = r["status"] == "killed" and any(b["needs"] in c for c in differs) and not wrong
    print(f"harness self-test: seeded bug {r['def']}: {r['status']} ({r.get('killedBy')}), by {len(differs)} case(s) {differs[:6]}"
          + (f"; also by cases that should not catch it: {wrong[:6]}" if wrong else ""))
    bad += not ok
if len(rows) != len(bugs):
    print("harness self-test: not every seeded bug was run", file=sys.stderr); bad += 1
sys.exit(1 if bad else 0)
PY
