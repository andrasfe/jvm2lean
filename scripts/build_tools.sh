#!/usr/bin/env bash
# Compile the converter (needs JDK 24+ for java.lang.classfile).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
rm -rf "$ROOT/out/tools"; mkdir -p "$ROOT/out/tools"
find "$ROOT/tools/src" -name '*.java' | LC_ALL=C sort > "$ROOT/out/tools-sources.txt"
# (the converter renames the classes a program made at run time with the JDK's own remapper of class files)
javac -Xlint:all -Xlint:-fallthrough -Werror -proc:none --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED -d "$ROOT/out/tools" @"$ROOT/out/tools-sources.txt"
# The resolver of runs that replay recorded exchanges (jvm2lean.Recording): a class path entry
# of its own, which only such runs have (out/tools-replay)
rm -rf "$ROOT/out/tools-replay"; mkdir -p "$ROOT/out/tools-replay/META-INF/services"
javac -Xlint:all -Werror -proc:none -cp "$ROOT/out/tools" -d "$ROOT/out/tools-replay" "$ROOT/tools/replay/jvm2lean/ReplayResolverProvider.java"
cp "$ROOT/tools/replay/META-INF/services/java.net.spi.InetAddressResolverProvider" "$ROOT/out/tools-replay/META-INF/services/"
# Classes of the model that live in packages of the JDK (tools/rt/<module>/...): compiled as part
# of the module, kept as files next to the converter, which makes them part of a translated
# program (they are not on the converter's own class path as classes).
find "$ROOT/tools/rt/java.base" -name '*.java' | LC_ALL=C sort > "$ROOT/out/tools-rt-sources.txt"
javac -Xlint:all -Werror -proc:none --patch-module java.base="$ROOT/tools/rt/java.base" -d "$ROOT/out/tools/rt/java.base" @"$ROOT/out/tools-rt-sources.txt"
# ... of java.management (which sees the model's class for the environment in java.base, and the
# collector beans of jdk.management, as HotSpot does)
find "$ROOT/tools/rt/java.management" -name '*.java' | LC_ALL=C sort > "$ROOT/out/tools-rt-management-sources.txt"
javac -Xlint:all -Werror -proc:none --patch-module java.base="$ROOT/out/tools/rt/java.base" \
  --patch-module java.management="$ROOT/tools/rt/java.management" \
  --add-modules jdk.management --add-reads java.management=jdk.management --add-exports jdk.management/com.sun.management.internal=java.management \
  -d "$ROOT/out/tools/rt/java.management" @"$ROOT/out/tools-rt-management-sources.txt"
