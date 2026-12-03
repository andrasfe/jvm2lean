#!/usr/bin/env bash
# Build the interpreter from the current JVM/ and Run/ sources in a private copy of the project
# (out/devwork), so that it does not wait for a long `lake build Gen` in the main tree.
# Prints the path of the binary.  DEVWORK_SRC names another directory to take JVM/ and Run/ from
# (to try changes to the model while the main tree must stay as it is for a running build).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SRC="${DEVWORK_SRC:-$ROOT}"
W="$ROOT/out/devwork"
mkdir -p "$W"
cp "$ROOT/lakefile.toml" "$ROOT/lean-toolchain" "$W/"
[ -f "$ROOT/lake-manifest.json" ] && cp "$ROOT/lake-manifest.json" "$W/"
rsync -a --delete "$SRC/JVM/" "$W/JVM/"
rsync -a --delete "$SRC/Run/" "$W/Run/"
cp "$SRC/JVM.lean" "$W/"
export PATH="$HOME/.elan/bin:$PATH"
LOG="$W/build.log"
if ! ( cd "$W" && LEAN_NUM_THREADS="${JVM2LEAN_THREADS:-2}" python3 "$ROOT/scripts/guarded.py" nice -n "${JVM2LEAN_NICE:-0}" lake build jvmrun > "$LOG" 2>&1 ); then
  grep -v "^✔\|^ℹ\|^⚠\|^warning\|^$\|Hint\|apply\]\|Note:\|^trace" "$LOG" >&2
  echo "devwork: BUILD FAILED" >&2
  exit 1
fi
echo "$W/.lake/build/bin/jvmrun"
