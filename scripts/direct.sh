#!/usr/bin/env bash
# The calls of tests/direct/calls.txt, on HotSpot with the classes on the class path (so that
# they are the application class loader's, as the model has them) and in the model: the two must
# give the same strings.  (The differential harness loads its subject through loaders of its
# own; what depends on the identity of the loader is compared here.)
#   scripts/direct.sh [jvmrun-binary]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
RUN="${1:-.lake/build/bin/jvmrun}"
case "$RUN" in /*) ;; *) RUN="$ROOT/$RUN" ;; esac
OUT="$ROOT/out/direct"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/main" "$OUT/cwd"
CALLS="$ROOT/tests/direct/calls.txt"
SRC=()
for c in $(grep -v '^#' "$CALLS" | awk 'NF {print $1}' | LC_ALL=C sort -u); do SRC+=("$ROOT/tests/features/$(echo "$c" | tr . /).java"); done
javac -nowarn -d "$OUT/classes" "${SRC[@]}"
python3 - "$CALLS" "$OUT/main/DirectMain.java" <<'PY'
import sys
calls = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
src = ['public class DirectMain {', '    public static void main(String[] args) {']
for k, c in enumerate(calls):
    src.append('        try { say(%d, %s.%s(%s)); } catch (Throwable e) { System.out.println("x%d threw " + e.getClass().getName()); }'
               % (k, c[0], c[1], ', '.join(c[2:]), k))
src += ['    }', '    static void say(int k, String s) {',
        '        System.out.println("x" + k + " " + java.util.HexFormat.of().formatHex(s.getBytes(java.nio.charset.StandardCharsets.UTF_8)));',
        '    }', '}']
open(sys.argv[2], 'w').write('\n'.join(src) + '\n')
PY
javac -nowarn -cp "$OUT/classes" -d "$OUT/main" "$OUT/main/DirectMain.java"
FLAGS=(-XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations
       --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true)
( cd "$OUT/cwd" && nice -n 19 java "${FLAGS[@]}" -cp "$OUT/classes:$OUT/main" DirectMain ) > "$OUT/hotspot.txt"
# the program, its test environment and the numbers of its methods: from the harness
( cd -P "$OUT/cwd" && nice -n 19 java -Xmx4g -XX:ActiveProcessorCount=3 "${FLAGS[@]}" \
    --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED \
    --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/java.util=ALL-UNNAMED --add-opens java.base/java.math=ALL-UNNAMED \
    --add-opens java.base/java.util.concurrent.atomic=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED \
    -cp "$ROOT/out/tools" -Djvm2lean.sandbox="$PWD" -Djava.io.tmpdir="$PWD" -Djvm2lean.subjectOnly=1 -Djvm2lean.trusted=1 \
    jvm2lean.Main harness "$OUT/classes" "$OUT" 7 1 ) > "$OUT/harness.log" 2>&1
python3 - "$CALLS" "$OUT" <<'PY'
import sys
calls = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
out = sys.argv[2]
ids = {}
for l in open(out + '/subject.summary.tsv'):
    f = l.rstrip('\n').split('\t')
    if len(f) > 1 and ':' in f[1]:
        ids[f[1].split(':')[0]] = f[0]
header = next(l for l in open(out + '/subject.cases') if l.startswith('case ')).split()
lines = []
for k, c in enumerate(calls):
    key = c[0].replace('.', '/') + '.' + c[1]
    lines.append('case x%d %s %s %s' % (k, header[2], ids[key], header[4]))
    lines += ['int ' + a for a in c[2:]]
open(out + '/direct.cases', 'w').write('\n'.join(lines) + '\n')
PY
( ulimit -s 65520 2>/dev/null || true; JVMRUN_SEEDS="1" nice -n 19 "$RUN" "$OUT/subject.ir" "$OUT/direct.cases" "$OUT/subject.env" ) > "$OUT/model.raw" 2> "$OUT/model.err" || true
python3 - "$CALLS" "$OUT" <<'PY'
import sys
calls = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
out = sys.argv[2]
hot = dict(l.rstrip('\n').split(' ', 1) for l in open(out + '/hotspot.txt') if l.startswith('x'))
model = {}
for l in open(out + '/model.raw', errors='replace'):
    f = l.rstrip('\n').split(' ')
    if f[0].startswith('x'):
        model[f[0]] = (f[3] if len(f) > 3 else '') if f[1:3] == ['ret', 'str'] else ' '.join(f[1:])
bad = 0
for k, c in enumerate(calls):
    h, m = hot.get('x%d' % k), model.get('x%d' % k)
    if h is None or m is None or h != m:
        bad += 1
        show = lambda s: s if s is None or not all(ch in '0123456789abcdef' for ch in s) else bytes.fromhex(s).decode('utf-8', 'replace')
        print('MISMATCH %s: HotSpot %r, model %r' % (' '.join(c), show(h), show(m)))
print('direct: %d calls, %d agree, %d mismatch' % (len(calls), len(calls) - bad, bad))
sys.exit(1 if bad else 0)
PY
