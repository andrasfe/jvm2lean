#!/usr/bin/env bash
# `jvm2lean compare` (two versions of a class through observer methods) on three versions of a
# counter: one with another private representation and the same public behaviour must be
# reported equal; one with a difference callers can see must be reported, with its inputs.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
exec < /dev/null
rm -rf out/compare
for v in same other buggy; do
  mkdir -p "out/compare/$v"
  javac -d "out/compare/$v" "tests/compare/$v/Counter.java"
done
JAVA=(java -cp out/tools jvm2lean.Main compare)
"${JAVA[@]}" tests/compare/other.cmp
if "${JAVA[@]}" tests/compare/buggy.cmp > out/compare/buggy.txt; then
  echo "compare: the version with a difference was reported equal" >&2; exit 1
fi
cat out/compare/buggy.txt
grep -q "^DIFFERENCE" out/compare/buggy.txt
echo "compare: self-test passed"
