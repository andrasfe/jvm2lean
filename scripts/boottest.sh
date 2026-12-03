#!/usr/bin/env bash
# Development aid: rebuild tools and the private interpreter, run the JVM start-up in the model
# on a three-method program and print what happens.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
./scripts/build_tools.sh 2>&1 | head -20
RUN=$(./scripts/devwork.sh 2>&1 | tail -1)
D=out/boottest
nice -n "${JVM2LEAN_NICE:-0}" java --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED -cp out/tools jvm2lean.Main ir $D/classes $D/t.ir 2>&1 | head -5
nice -n "${JVM2LEAN_NICE:-0}" java --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp out/tools jvm2lean.Main settings $D/t.env
mk() { printf 'case %s %s %s 100000000\nint 5\n' "$1" "$(grep "^C .* T$" $D/t.ir.names | cut -d' ' -f2)" "$(grep "^M .* T.$2:" $D/t.ir.names | cut -d' ' -f2)"; }
(mk c1 one; mk c2 hello; mk c3 prop) > $D/t.cases
( ulimit -s 65520 2>/dev/null; "$RUN" $D/t.ir $D/t.cases $D/t.env 2>&1 | while read -r l; do
    case "$l" in
      *unsupported*) echo "$l" | cut -c1-200; echo "$l" | sed 's/.*unsupported \([0-9a-f]*\).*/\1/' | xxd -r -p; echo ;;
      *) echo "$l" | cut -c1-600 ;;
    esac
  done )
