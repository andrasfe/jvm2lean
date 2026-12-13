#!/usr/bin/env bash
# The whole pipeline, in the order CI runs it.  Every step is deterministic; any failure stops it.
#   scripts/ci.sh                 everything; a sample of the lifting proofs and of the mutants
#   LIFT=full scripts/ci.sh       check every lifting proof (hours)
#   MUTATION=full scripts/ci.sh   all mutants
#   LIFT=skip / MUTATION=skip     leave that part out
#   FROM=<n> BASE=<commit>        start at step n (9 or later): for a run that stopped there after
#                                 the steps before it passed on BASE (its log says so), when only
#                                 what the later steps read was changed since (tests of the feature
#                                 suites, the list of equivalent mutants, a registry's evidence and lemmas).  Checked: HEAD differs
#                                 from BASE in nothing else, and the tree is as committed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
. scripts/subject.lock
# A quicker run (CI on every push) may use fewer generated Java programs and fewer inputs per
# subject method than the lock file says; the report states the numbers that were run.
JAVA_PACKAGES="${QUICK_JAVA_PACKAGES:-$JAVA_PACKAGES}"
SUBJECT_CASES="${QUICK_SUBJECT_CASES:-$SUBJECT_CASES}"
FEATURE_CASES="${QUICK_FEATURE_CASES:-$FEATURE_CASES}"
FROM="${FROM:-1}"
# step <n> <title>: the heading; false if the step is not run again (FROM)
step() {
  if [ "$1" -lt "$FROM" ]; then printf '\n=== %s. %s === (passed on %s, not repeated)\n' "$1" "$2" "$BASE"; return 1; fi
  printf '\n=== %s. %s ===\n' "$1" "$2"
}
if [ "$FROM" -gt 1 ]; then
  : "${BASE:?FROM needs BASE, the commit on which the steps before it passed}"
  [ "$FROM" -ge 9 ] || { echo "FROM: 9 or later (the steps before it read the same sources as one another)" >&2; exit 1; }
  # what only the steps from 9 on read (and this script, which the run on BASE had as it was then)
  LATER=(':!tests/features' ':!tests/direct' ':!tests/preview' ':!scripts/mutation_equivalent.json' ':!scripts/mutation_gaps.json' ':!scripts/check_evidence.py' ':!scripts/speccover.py' ':!tools/src/jvm2lean/SpecCover.java' ':!scripts/ci.sh' ':!REPORT.md' ':!README.md' ':!TRUST.md' ':(glob,exclude)Specs/*/registry.json')
  # (of a registry, step 2 reads only the methods of the claims, for Gen/Entries.lean (scripts/entries.py):
  # the rest — evidence, lemmas, verdicts — is step 11's)
  for reg in $(git ls-files 'Specs/*/registry.json'; git diff --name-only "$BASE" HEAD -- 'Specs/*/registry.json'); do
    read_by_step2() { python3 -c 'import json,sys; r=json.loads(sys.stdin.read() or "{}"); print("sources" in r, [c.get("method") for c in r.get("claims", [])])'; }
    if [ "$(git show "$BASE:$reg" 2>/dev/null | read_by_step2)" != "$(git show "HEAD:$reg" 2>/dev/null | read_by_step2)" ]; then
      echo "FROM=$FROM: $reg differs from $BASE in the methods of its claims, which step 2 reads" >&2; exit 1
    fi
  done
  if ! git diff --quiet "$BASE" HEAD -- . "${LATER[@]}" || [ -n "$(git status --porcelain --untracked-files=no -- . "${LATER[@]}")" ]; then
    echo "FROM=$FROM: the tree differs from $BASE in what the steps before $FROM read:" >&2
    { git diff --stat "$BASE" HEAD -- . "${LATER[@]}"; git status --porcelain --untracked-files=no -- . "${LATER[@]}"; } >&2
    exit 1
  fi
  for f in out/specs/tests.json out/audit/theorems.txt out/audit/audit.log; do
    [ -s "$f" ] || { echo "FROM=$FROM: $f, which a step before $FROM writes, is not there" >&2; exit 1; }
  done
  echo "steps before $FROM: passed on $(git rev-parse --short "$BASE"); HEAD ($(git rev-parse --short HEAD)) differs from it only in what the later steps read"
  # the tools and the interpreter of this tree (unchanged sources: nothing to rebuild, or the same again)
  ./scripts/build_tools.sh
  ./scripts/lake.sh build JVM jvmrun
fi

if step 1 "toolchain"; then
# The model is of one JDK: the generated program has that JDK's classes, and the suites compare
# the model with that JDK's runs.  Elsewhere: scripts/ci_portable.sh.
if [ "$(uname -s) $(uname -m)" != "$JDK_PLATFORM" ]; then
  echo "this machine is $(uname -s) $(uname -m); the lock file pins the JDK for $JDK_PLATFORM, whose classes and native methods the model is of." >&2
  echo "What does not depend on that JDK: scripts/ci_portable.sh" >&2
  exit 1
fi
GOT_JDK="$(java -XshowSettings:properties -version 2>&1 | sed -n 's/^ *java.version = //p')"
if [ "$GOT_JDK" != "$JDK_VERSION" ]; then
  echo "JDK $GOT_JDK found, the lock file pins $JDK_VERSION (generated code would not be reproducible)" >&2
  exit 1
fi
./scripts/build_tools.sh
./scripts/fetch_subject.sh
fi

if step 2 "generate the Lean program; it must be the one recorded in Gen.digest"; then
./scripts/convert.sh
python3 scripts/gendigest.py --check
# ... and the second subject's (scripts/lang3.lock), recorded in GenLang3.digest
./scripts/convert_lang3.sh
python3 scripts/gendigest.py --package GenLang3 --check
# ... and the third's (scripts/httpclient.lock), recorded in GenHttp.digest
./scripts/convert_http.sh
python3 scripts/gendigest.py --package GenHttp --check
fi

if step 3 "no sorry / axiom / native_decide in any Lean source, written or generated"; then
python3 scripts/forbid.py
# (the log of questions, which runT reads, is written only where questions are asked, and read by no part of the model)
python3 scripts/check_log.py
fi

if step 4 "build the model and the interpreter; regenerate the test-derived theorems"; then
./scripts/lake.sh build JVM jvmrun
python3 scripts/tests2lean.py "subjects/$SUBJECT_NAME" out/gen/manifest.json .lake/build/bin/jvmrun \
  Specs/TheAlgorithms/Tests.lean out/specs/tests.json
# the forms the subject's tests do not use (assertSame, assertNotNull): a fixture of assertions on
# methods of the JDK, run on the JVM first (scripts/tests2lean_selftest.sh)
./scripts/tests2lean_selftest.sh out/gen/manifest.json .lake/build/bin/jvmrun
# the committed theorems are the generated ones
git diff --exit-code --stat -- Specs/TheAlgorithms/Tests.lean Specs/TheAlgorithms/Tests Specs/Fixture
test -z "$(git status --porcelain -- Specs/TheAlgorithms/Tests Specs/Fixture)"
fi

if step 5 "check proofs: the program, the specifications, and lifting equivalences"; then
./scripts/lake.sh build Gen.Base audit
# the second subject's program and every lifting proof of it (a few methods)
./scripts/lake.sh build GenLang3.Base GenLang3
# the third subject's program and the lifting proofs of the JDK's HTTP/1.1 parser
./scripts/lake.sh build GenHttp.Base GenHttp
# the kernel replays the subject's unit tests: a few GB per module, so KERNEL_JOBS (default: as
# many as JVM2LEAN_THREADS) says how many of them are checked at a time
JVM2LEAN_THREADS="${KERNEL_JOBS:-${JVM2LEAN_THREADS:-2}}" ./scripts/lake.sh build Specs
SPEC_MODS="$(find Specs -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//; s#/#.#g' | tr '\n' ' ')"
case "${LIFT:-sample}" in
  skip) LIFT_MODS="" ;;
  full) ./scripts/lake.sh build Gen; LIFT_MODS="Gen" ;;
  *)    LIFT_MODS="$(python3 scripts/liftsample.py "${LIFT_SAMPLE:-40}" "$(git rev-parse HEAD)" | tr '\n' ' ')"
        # shellcheck disable=SC2086
        ./scripts/lake.sh build $LIFT_MODS ;;
esac
echo "lifting proofs checked in this run: ${LIFT:-sample} ($(echo $LIFT_MODS | wc -w | tr -d ' ') modules named)"
fi

if step 6 "kernel-level axiom audit of everything built"; then
mkdir -p out/audit
# shellcheck disable=SC2086
./scripts/lake.sh exe audit out/audit/theorems.txt JVM Run.Fast Gen.Base GenLang3 GenHttp $SPEC_MODS $LIFT_MODS | tee out/audit/audit.log
./scripts/audit_selftest.sh
fi

if step 7 "the model agrees with the real JVM on random bytecode"; then
./scripts/conformance.sh "$CONFORMANCE_SEED" "$CONFORMANCE_CLASSES" "$CONFORMANCE_INPUTS"
fi

if step 8 "... on random Java programs compiled by javac"; then
./scripts/conformance_java.sh "$JAVA_SEED" "$JAVA_PACKAGES" "$JAVA_CASES"
fi

if step 9 "... on the feature suite (tests/features)"; then
./scripts/features.sh "$FEATURE_CASES"
# ... and, for what depends on the classes being the application class loader's, on plain runs
./scripts/direct.sh
# ... and the preview features of this JDK, compiled and run with --enable-preview
./scripts/preview.sh "$FEATURE_CASES"
# ... the harness's own self-test: its aliased and sequence cases find bugs seeded for them
./scripts/harness_selftest.sh
# ... a client of a public endpoint, replayed from a recording in the model and on HotSpot
./scripts/replay_test.sh
fi

if step 10 "... and on the subject's methods"; then
STRICT_GEN=1 ./scripts/subjecttest.sh "$SUBJECT_SEED" "$SUBJECT_CASES"
# ... and every native method the model has is one that a program of these suites can call
python3 scripts/nativecov.py out/feat/subject.ir out/preview/subject.ir out/direct/direct.ir out/direct/subject.ir out/rj/subject.ir out/diff/subject.ir
fi

if step 11 "every specification is tied to quoted evidence; counterexamples reproduce on the JVM"; then
python3 scripts/check_evidence.py Specs/TheAlgorithms/registry.json out/specs/tests.json out/audit/theorems.txt
python3 scripts/check_evidence.py Specs/CommonsLang/registry.json out/specs/none.json out/audit/theorems.txt out/specs/tests.json
python3 scripts/check_evidence.py Specs/HttpClient/registry.json out/specs/none.json out/audit/theorems.txt out/specs/tests.json
# ... and how strong the specifications are: the mutants of the subject's bytecode they admit
# (scripts/spec_gaps.json, a list that may only get shorter)
python3 scripts/speccover.py
fi

if step 12 "mutation testing of the model"; then
# the list of mutants that are known not to be caught names mutants of this model, and is not
# longer than the one on the branch this is to land on
python3 scripts/check_gaps.py
# (6 interpreter processes a suite: each under the memory guard's cap, scripts/guard.py; at 2 the
# feature suite's baseline outgrew mutate.py's two hours)
export MUTATION_JOBS="${MUTATION_JOBS:-6}"
case "${MUTATION:-sample}" in
  skip) echo "skipped" ;;
  full) python3 scripts/mutate.py ;;
  # (which mutants a sample has follows from the commit: another commit, another sample)
  *)    python3 scripts/mutate.py --limit "${MUTATION_SAMPLE:-30}" --offset "${MUTATION_OFFSET:-$((16#$(git rev-parse HEAD | cut -c1-6)))}" ;;
esac
fi

if step 13 "report"; then
python3 scripts/report.py
fi
echo "ALL GATES PASSED"
