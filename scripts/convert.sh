#!/usr/bin/env bash
# Regenerate Gen/ (the Lean program, the lifted methods and their proofs) from the pinned subject.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. scripts/subject.lock
LIBS=()
for d in "$DEP_1" "$DEP_2"; do LIBS+=(--lib "subjects/deps/$(basename "$d")"); done
# What an earlier conversion wrote goes first (all of Gen/ but the id registry): Gen.digest is a
# digest of every file there, and one a conversion no longer writes is not part of the program.
rm -rf Gen/*/ Gen/*.lean
nice -n "${JVM2LEAN_NICE:-0}" java -Xmx6g -XX:ActiveProcessorCount=3 --add-exports java.base/jdk.internal.classfile.components=ALL-UNNAMED --add-opens java.base/java.lang=ALL-UNNAMED --add-opens java.base/java.lang.reflect=ALL-UNNAMED --add-opens java.base/java.lang.invoke=ALL-UNNAMED -cp out/tools jvm2lean.Main convert out/subject-classes . \
  "TheAlgorithms/Java@${SUBJECT_COMMIT:0:7}" "${LIBS[@]}" --lift-lib "$LIFT_LIB"
# Where the program has the methods the specifications name by signature (Gen/Entries.lean)
python3 scripts/entries.py
