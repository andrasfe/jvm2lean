#!/usr/bin/env bash
# The calls of tests/direct/calls.txt, on HotSpot with the classes on the class path (so that
# they are the application class loader's, as the model has them) and in the model: the two must
# give the same.  The differential harness loads its subject through loaders of its own, and it
# cannot let the JVM that runs it end; what depends on the identity of the loader, and runs that
# end the JVM (System.exit, Runtime.halt), are compared here.
# This JVM is also the one started with the JDK's portable selector provider (poll(2)), which a
# program chooses with the system property java.nio.channels.spi.SelectorProvider; the other
# suites run with the system's own.
#   - a plain call: the string the method returns;
#   - a call marked "exit": run in a JVM of its own; the exit status and what was written to
#     standard output and standard error (or, if the method returns, its string and the same).
#   scripts/direct.sh [jvmrun-binary]
set -euo pipefail
# The reference JVM is started with nothing on its standard input: what descriptor 0 is (a
# terminal, a pipe, a socket of whoever started the script) is something a program can see
# (System.inheritedChannel, System.console), and must not differ from run to run.
exec < /dev/null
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
       --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true -Djava.nio.channels.spi.SelectorProvider=sun.nio.ch.PollSelectorProvider)
( cd "$OUT/cwd" && nice -n "${JVM2LEAN_NICE:-0}" java "${FLAGS[@]}" -cp "$OUT/classes:$OUT/main" DirectMain ) > "$OUT/hotspot.txt"
# the calls that end the JVM: one JVM each
k=0
while read -r first _; do
  case "$first" in ''|'#'*) continue ;; esac
  if [ "$first" = exit ]; then
    status=0
    ( cd "$OUT/cwd" && nice -n "${JVM2LEAN_NICE:-0}" java "${FLAGS[@]}" -Ddirect.out="$OUT/exit/$k.ret" -cp "$OUT/classes:$OUT/main" DirectMain "$k" \
        > "$OUT/exit/$k.out" 2> "$OUT/exit/$k.err" < /dev/null ) || status=$?
    echo "$status" > "$OUT/exit/$k.status"
  fi
  k=$((k + 1))
done < "$CALLS"
# the program, its test environment and the numbers of its methods: from the harness
( cd -P "$OUT/cwd" && nice -n "${JVM2LEAN_NICE:-0}" java -Xmx4g -XX:ActiveProcessorCount=3 "${FLAGS[@]}" \
    --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED \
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
# what HotSpot did, in the format of the interpreter's outcomes (scripts/compare.py)
python3 - "$CALLS" "$OUT" <<'PY'
import os
import sys
calls = [l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
out = sys.argv[2]
hot = dict(l.rstrip('\n').split(' ', 1) for l in open(out + '/hotspot.txt') if l.startswith('x'))


def outcome(f):
    """'ret str <hex>' or 'threw' from the fields of a line of DirectMain."""
    if f[:1] == ['ret'] and len(f) > 1:
        return 'ret str ' + f[1]
    sys.exit('direct: a call that returns the empty string or throws: ' + ' '.join(f))


lines = []
for k, c in enumerate(calls):
    key = 'x%d' % k
    if c[0] == 'exit':
        written = ''
        for fd, ext in ((1, 'out'), (2, 'err')):
            data = open('%s/exit/%d.%s' % (out, k, ext), 'rb').read()
            if data:
                written += ' | out%d %s' % (fd, data.hex())
        ret = '%s/exit/%d.ret' % (out, k)
        if os.path.exists(ret):
            lines.append(key + ' ' + outcome(open(ret).read().split()[1:]) + written)
        else:
            lines.append('%s exit %s%s' % (key, open('%s/exit/%d.status' % (out, k)).read().strip(), written))
    else:
        if key not in hot:
            sys.exit('direct: no result of HotSpot for ' + ' '.join(c))
        lines.append(key + ' ' + outcome(hot[key].split()))
open(out + '/direct.expected', 'w').write('\n'.join(lines) + '\n')
PY
cp "$OUT/subject.ir" "$OUT/direct.ir"
cp "$OUT/subject.env" "$OUT/direct.env"
( ulimit -s 65520 2>/dev/null || true; nice -n "${JVM2LEAN_NICE:-0}" "$RUN" "$OUT/direct.ir" "$OUT/direct.cases" "$OUT/direct.env" ) > "$OUT/direct.actual" 2> "$OUT/model.err" || true
python3 "$ROOT/scripts/compare.py" "$OUT/direct.expected" "$OUT/direct.actual" --no-unsupported
echo "direct: $(wc -l < "$OUT/direct.expected" | tr -d ' ') calls compared"
