#!/usr/bin/env bash
# The calls of tests/direct/calls.txt, on HotSpot with the classes on the class path (so that
# they are the application class loader's, as the model has them) and in the model: the two must
# give the same.  The differential harness loads its subject through loaders of its own, and it
# cannot let the JVM that runs it end; what depends on the identity of the loader, and runs that
# end the JVM (System.exit, Runtime.halt), are compared here.
#   - a plain call: the string the method returns;
#   - a call marked "exit": run in a JVM of its own; the exit status and what was written to
#     standard output and standard error (or, if the method returns, its string and the same).
#   scripts/direct.sh [jvmrun-binary]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
RUN="${1:-.lake/build/bin/jvmrun}"
case "$RUN" in /*) ;; *) RUN="$ROOT/$RUN" ;; esac
OUT="$ROOT/out/direct"
rm -rf "$OUT"; mkdir -p "$OUT/classes" "$OUT/main" "$OUT/cwd" "$OUT/exit"
CALLS="$ROOT/tests/direct/calls.txt"
SRC=()
for c in $(grep -v '^#' "$CALLS" | awk 'NF {print ($1 == "exit" ? $2 : $1)}' | LC_ALL=C sort -u); do SRC+=("$ROOT/tests/features/$(echo "$c" | tr . /).java"); done
javac -nowarn -d "$OUT/classes" "${SRC[@]}"
python3 - "$CALLS" "$OUT/main/DirectMain.java" <<'PY'
import sys
calls = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
src = ['public class DirectMain {',
       '    // no argument: the plain calls, results on standard output; an argument: that one call,',
       '    // its result (if it returns) in the file the property direct.out names',
       '    public static void main(String[] args) throws Exception {',
       '        int only = args.length == 0 ? -1 : Integer.parseInt(args[0]);']
for k, c in enumerate(calls):
    own = c[0] == 'exit'
    if own:
        c = c[1:]
    src.append('        if (only == %s) { try { say(%d, %s.%s(%s)); } catch (Throwable e) { say(%d, null); } }'
               % (k if own else -1, k, c[0], c[1], ', '.join(c[2:]), k))
src += ['    }', '    static void say(int k, String s) throws Exception {',
        '        String line = "x" + k + " " + (s == null ? "threw" : "ret " + java.util.HexFormat.of().formatHex(s.getBytes(java.nio.charset.StandardCharsets.UTF_8)));',
        '        String file = System.getProperty("direct.out");',
        '        if (file == null) System.out.println(line);',
        '        else java.nio.file.Files.writeString(java.nio.file.Path.of(file), line + "\\n");',
        '    }', '}']
open(sys.argv[2], 'w').write('\n'.join(src) + '\n')
PY
javac -nowarn -cp "$OUT/classes" -d "$OUT/main" "$OUT/main/DirectMain.java"
FLAGS=(-XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations
       --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true)
( cd "$OUT/cwd" && nice -n 19 java "${FLAGS[@]}" -cp "$OUT/classes:$OUT/main" DirectMain ) > "$OUT/hotspot.txt"
# the calls that end the JVM: one JVM each
k=0
while read -r first _; do
  case "$first" in ''|'#'*) continue ;; esac
  if [ "$first" = exit ]; then
    status=0
    ( cd "$OUT/cwd" && nice -n 19 java "${FLAGS[@]}" -Ddirect.out="$OUT/exit/$k.ret" -cp "$OUT/classes:$OUT/main" DirectMain "$k" \
        > "$OUT/exit/$k.out" 2> "$OUT/exit/$k.err" < /dev/null ) || status=$?
    echo "$status" > "$OUT/exit/$k.status"
  fi
  k=$((k + 1))
done < "$CALLS"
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
for l in open(out + '/subject.ir', errors='replace'):
    if l.startswith('method '):
        f = l.split(' ')
        ids[bytes.fromhex(f[3].strip()).decode('utf-8', 'replace').split(':')[0]] = f[1]
header = next(l for l in open(out + '/subject.cases') if l.startswith('case ')).split()
lines = []
for k, c in enumerate(calls):
    if c[0] == 'exit':
        c = c[1:]
    key = c[0].replace('.', '/') + '.' + c[1]
    lines.append('case x%d %s %s %s' % (k, header[2], ids[key], header[4]))
    lines += ['int ' + a for a in c[2:]]
open(out + '/direct.cases', 'w').write('\n'.join(lines) + '\n')
PY
( ulimit -s 65520 2>/dev/null || true; JVMRUN_SEEDS="1" nice -n 19 "$RUN" "$OUT/subject.ir" "$OUT/direct.cases" "$OUT/subject.env" ) > "$OUT/model.raw" 2> "$OUT/model.err" || true
python3 - "$CALLS" "$OUT" <<'PY'
import os
import sys
calls = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
out = sys.argv[2]
hot = dict(l.rstrip('\n').split(' ', 1) for l in open(out + '/hotspot.txt') if l.startswith('x'))


def model_line(line):
    """(kind, value, stdout hex, stderr hex) of a line of the interpreter."""
    head, *rest = line.rstrip('\n').split(' | ')
    f = head.split(' ')
    outs = {'out1': '', 'out2': ''}
    for r in rest:
        g = r.split(' ')
        if g[0] in outs:
            outs[g[0]] = g[1] if len(g) > 1 else ''
    if f[1:3] == ['ret', 'str']:
        return ('ret', f[3] if len(f) > 3 else '', outs['out1'], outs['out2'])
    if f[1] == 'exit':
        return ('exit', f[2], outs['out1'], outs['out2'])
    return (' '.join(f[1:]), '', outs['out1'], outs['out2'])


model = {}
for l in open(out + '/model.raw', errors='replace'):
    if l.startswith('x'):
        model[l.split(' ', 1)[0]] = model_line(l)


def text(s):
    return bytes.fromhex(s).decode('utf-8', 'replace') if s is not None else None


bad = 0
for k, c in enumerate(calls):
    key = 'x%d' % k
    m = model.get(key)
    if c[0] == 'exit':
        stdout = open('%s/exit/%d.out' % (out, k), 'rb').read().hex()
        stderr = open('%s/exit/%d.err' % (out, k), 'rb').read().hex()
        status = open('%s/exit/%d.status' % (out, k)).read().strip()
        ret = '%s/exit/%d.ret' % (out, k)
        if os.path.exists(ret):
            f = open(ret).read().split()
            h = ('ret', f[2] if len(f) > 2 else '', stdout, stderr) if f[1:2] == ['ret'] else ('threw', '', stdout, stderr)
        else:
            h = ('exit', status, stdout, stderr)
        if m != h:
            bad += 1
            show = lambda t: None if t is None else (t[0], t[1] if t[0] == 'exit' else text(t[1]), text(t[2]), text(t[3]))
            print('MISMATCH %s: HotSpot %r, model %r' % (' '.join(c), show(h), show(m)))
    else:
        h = hot.get(key)
        hv = h.split(' ')[1] if h is not None and h.startswith('ret') and len(h.split(' ')) > 1 else ('' if h == 'ret' else None)
        mv = m[1] if m is not None and m[0] == 'ret' else None
        if hv is None or mv is None or hv != mv:
            bad += 1
            print('MISMATCH %s: HotSpot %r, model %r' % (' '.join(c), h if hv is None else text(hv), m if mv is None else text(mv)))
print('direct: %d calls, %d agree, %d mismatch' % (len(calls), len(calls) - bad, bad))
sys.exit(1 if bad else 0)
PY
