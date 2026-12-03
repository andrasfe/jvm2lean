#!/usr/bin/env bash
# Regenerate GenLang3/ (the second subject, scripts/lang3.lock) and fetch its sources (for the
# evidence of Specs/CommonsLang).  Like scripts/convert.sh for Gen/.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. scripts/subject.lock
. scripts/lang3.lock
JAR="subjects/deps/$(basename "$DEP_1")"
[ -f "$JAR" ] || ./scripts/fetch_subject.sh
SRC="subjects/$NAME"
mkdir -p "$SRC"
if [ ! -f "$SRC/sources.jar" ]; then curl -sSfL -o "$SRC/sources.jar" "https://repo1.maven.org/maven2/$SOURCES"; fi
got="$(shasum -a 256 "$SRC/sources.jar" | cut -d' ' -f1)"
if [ "$got" != "$SOURCES_SHA256" ]; then echo "checksum mismatch for $SRC/sources.jar" >&2; exit 1; fi
rm -rf "$SRC/src"; mkdir -p "$SRC/src"; ( cd "$SRC/src" && unzip -q ../sources.jar )
CLS="out/$NAME-classes"
rm -rf "$CLS"; mkdir -p "$CLS"
# shellcheck disable=SC2086
( cd "$CLS" && unzip -q "$ROOT/$JAR" $CLASSES )
rm -rf "$PACKAGE"/*/ "$PACKAGE"/*.lean "$PACKAGE.lean"
nice -n "${JVM2LEAN_NICE:-0}" java -Xmx6g -XX:ActiveProcessorCount=3 --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED -cp out/tools jvm2lean.Main convert "$CLS" . \
  "$NAME@$VERSION" --lib "$JAR" --lift-only "$LIFT_ONLY|$LIFT_LIB" --lift-lib "$LIFT_LIB" --package "$PACKAGE"
