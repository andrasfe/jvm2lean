#!/usr/bin/env bash
# Compile the converter (needs JDK 24+ for java.lang.classfile).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
rm -rf "$ROOT/out/tools"; mkdir -p "$ROOT/out/tools"
find "$ROOT/tools/src" -name '*.java' | LC_ALL=C sort > "$ROOT/out/tools-sources.txt"
javac -Xlint:all -Xlint:-fallthrough -Werror -proc:none -d "$ROOT/out/tools" @"$ROOT/out/tools-sources.txt"
