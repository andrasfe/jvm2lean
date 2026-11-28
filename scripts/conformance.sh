#!/usr/bin/env bash
# Conformance of the Lean model against the real JVM on random bytecode programs.
#   scripts/conformance.sh <seed> <classes> <inputs-per-method> [jvmrun-binary]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SEED="${1:-7}"; N="${2:-300}"; K="${3:-6}"; RUN="${4:-$ROOT/.lake/build/bin/jvmrun}"
OUT="$ROOT/out/diff"
mkdir -p "$OUT"
# -XX:-OmitStackTraceInFastThrow: always give implicit exceptions their message (determinism)
# -XX:-ShowCodeDetailsInExceptionMessages: a NullPointerException's message is its detailMessage field
# -XX:-VMContinuations: virtual threads are bound to platform threads, as in the model (TRUST.md)
# --add-opens: lets the harness read that field of any exception
# -Djdk.reflect.useNativeAccessorOnly=true -Djava.nio.channels.spi.SelectorProvider=sun.nio.ch.PollSelectorProvider: reflective calls take the JVM's own implementation,
#   as they do in the model (TRUST.md)
nice -n 19 java -Xmx2g -XX:ActiveProcessorCount=3 -XX:-OmitStackTraceInFastThrow -XX:-ShowCodeDetailsInExceptionMessages -XX:+UnlockExperimentalVMOptions -XX:-VMContinuations --sun-misc-unsafe-memory-access=allow -Djdk.reflect.useNativeAccessorOnly=true -Djava.nio.channels.spi.SelectorProvider=sun.nio.ch.PollSelectorProvider --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED --add-opens java.base/jdk.internal.util=ALL-UNNAMED -cp "$ROOT/out/tools" jvm2lean.Main randgen "$OUT" "$SEED" "$N" "$K"
( ulimit -s 65520 2>/dev/null || true; nice -n 19 "$RUN" "$OUT/conf.ir" "$OUT/conf.cases" "$OUT/conf.env" > "$OUT/conf.actual" )
python3 "$ROOT/scripts/compare.py" "$OUT/conf.expected" "$OUT/conf.actual" --no-unsupported
# All of these programs run on one thread: the machine with threads (JVM/Threads.lean) must
# give the same as JVM.run, line for line.
( ulimit -s 65520 2>/dev/null || true; JVMRUN_MACHINE=threads nice -n 19 "$RUN" "$OUT/conf.ir" "$OUT/conf.cases" "$OUT/conf.env" > "$OUT/conf.actual.threads" )
cmp "$OUT/conf.actual" "$OUT/conf.actual.threads"
echo "the machine with threads gives the same on all $(wc -l < "$OUT/conf.actual" | tr -d ' ') cases"
