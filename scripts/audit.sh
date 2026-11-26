#!/usr/bin/env bash
# Kernel-level audit of everything that is built: the model, the generated code and the specs.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p out/audit
MODS="JVM Gen $(find Specs -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//; s#/#.#g' | tr '\n' ' ')"
# shellcheck disable=SC2086
./scripts/lake.sh exe audit out/audit/theorems.txt $MODS | tee out/audit/audit.log
