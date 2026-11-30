#!/usr/bin/env bash
# Fetch the other codebases of scripts/other.lock (jars of Maven Central) and check them.
#   scripts/fetch_other.sh [name ...]      (all, if none is named)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DIR="$ROOT/subjects/other"; mkdir -p "$DIR"
grep -v '^#' "$ROOT/scripts/other.lock" | while read -r name mode cases path sha deps; do
  [ -n "$name" ] || continue
  if [ $# -gt 0 ] && ! printf '%s\n' "$@" | grep -qx "$name"; then continue; fi
  f="$DIR/$name.jar"
  [ -f "$f" ] || curl -sSfL -o "$f" "https://repo1.maven.org/maven2/$path"
  got="$(shasum -a 256 "$f" | cut -d' ' -f1)"
  if [ "$got" != "$sha" ]; then echo "checksum mismatch for $f" >&2; exit 1; fi
  echo "$name: $f"
done
