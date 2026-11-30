#!/usr/bin/env bash
# The other codebases of scripts/other.lock, each run method by method on the real JVM and on
# the Lean model (scripts/othersubject.sh).  Not a gate of the pipeline: what the model says of
# code it was not written for, for the report.
#   scripts/others.sh [jvmrun-binary] [name ...]      (all, if none is named)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
RUN="${1:-$ROOT/.lake/build/bin/jvmrun}"; [ $# -gt 0 ] && shift
"$ROOT/scripts/fetch_other.sh" > /dev/null
DIR="$ROOT/subjects/other"
grep -v '^#' "$ROOT/scripts/other.lock" | while read -r name mode cases path sha deps; do
  [ -n "$name" ] && [ "$mode" != dep ] || continue
  if [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "$name"; then continue; fi
  DEPS=(); for d in $deps; do DEPS+=("$DIR/$d.jar"); done
  mkdir -p "$ROOT/out/other"
  if [ "$mode" = all ]; then export TRUSTED=1; else unset TRUSTED; fi
  "$ROOT/scripts/othersubject.sh" "$DIR/$name.jar" "$name" "$cases" "$RUN" ${DEPS[@]+"${DEPS[@]}"} > "$ROOT/out/other/$name.log" 2>&1 \
    || echo "others: $name did not run to its end (out/other/$name.log)"
  echo "$name: $(grep -a '^{' "$ROOT/out/other/$name.log" | tail -1)"
done
