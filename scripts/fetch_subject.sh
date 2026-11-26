#!/usr/bin/env bash
# Fetch the pinned subject and compile its main sources with plain javac.
# The subject's own build (Maven plugins) is NOT executed, and annotation processing is off.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
# shellcheck disable=SC1091
. "$ROOT/scripts/subject.lock"
SUBJ="$ROOT/subjects/$SUBJECT_NAME"
DEPS="$ROOT/subjects/deps"
OUT="$ROOT/out/subject-classes"

if [ ! -d "$SUBJ/.git" ]; then
  mkdir -p "$SUBJ"
  git -C "$SUBJ" init -q
  git -C "$SUBJ" remote add origin "$SUBJECT_URL"
fi
if [ "$(git -C "$SUBJ" rev-parse HEAD 2>/dev/null || true)" != "$SUBJECT_COMMIT" ]; then
  git -C "$SUBJ" fetch -q --depth 1 origin "$SUBJECT_COMMIT"
  git -C "$SUBJ" checkout -q --detach FETCH_HEAD
fi
test "$(git -C "$SUBJ" rev-parse HEAD)" = "$SUBJECT_COMMIT"

mkdir -p "$DEPS"
CP=""
fetch_dep() {  # <maven path> <sha256>
  local f="$DEPS/$(basename "$1")"
  [ -f "$f" ] || curl -sSfL -o "$f" "https://repo1.maven.org/maven2/$1"
  local got; got="$(shasum -a 256 "$f" | cut -d' ' -f1)"
  if [ "$got" != "$2" ]; then echo "checksum mismatch for $f" >&2; exit 1; fi
  CP="$CP:$f"
}
fetch_dep "$DEP_1" "$DEP_1_SHA256"
fetch_dep "$DEP_2" "$DEP_2_SHA256"

rm -rf "$OUT"; mkdir -p "$OUT"
find "$SUBJ/src/main/java" -name '*.java' | LC_ALL=C sort > "$ROOT/out/subject-sources.txt"
javac -proc:none -nowarn -g --release "$SUBJECT_RELEASE" -encoding UTF-8 -cp "${CP#:}" -d "$OUT" @"$ROOT/out/subject-sources.txt"
echo "subject $SUBJECT_NAME @ $SUBJECT_COMMIT: $(find "$OUT" -name '*.class' | wc -l | tr -d ' ') classes in $OUT"
