#!/usr/bin/env bash
# Regenerate GenHttp/ (the third subject, scripts/httpclient.lock) from its sources.  Like
# scripts/convert_lang3.sh for GenLang3/.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. scripts/subject.lock
. scripts/httpclient.lock
CLS="out/$NAME-classes"
rm -rf "$CLS"; mkdir -p "$CLS"
# shellcheck disable=SC2046
javac --release "${JDK_VERSION%%.*}" -d "$CLS" $(find "$SOURCES" -name '*.java' | LC_ALL=C sort)
rm -rf "$PACKAGE"/*/ "$PACKAGE"/*.lean "$PACKAGE.lean"
nice -n "${JVM2LEAN_NICE:-0}" java -Xmx6g -XX:ActiveProcessorCount=3 --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED -cp out/tools jvm2lean.Main convert "$CLS" . \
  "$NAME@$VERSION" --lift-only "$LIFT_LIB" --lift-lib "$LIFT_LIB" --package "$PACKAGE"
