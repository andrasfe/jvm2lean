# jvm2lean

Turns the bytecode of a Java codebase into Lean 4, proves each converted method equivalent to
a small model of the JVM, and then checks what the code's own documentation and tests claim
about it: a claim is either **proved**, or **refuted with a counterexample** that is checked by
the Lean kernel and reproduced on a real JVM.

The current run is on [TheAlgorithms/Java](https://github.com/TheAlgorithms/Java) at a pinned
commit. Numbers and findings are in [`REPORT.md`](REPORT.md); what has to be trusted is in
[`TRUST.md`](TRUST.md).

## How it works

```
 .class files ──Transcriber──▶ JVM.Instr arrays (Gen/Code)          trusted, differential-tested
                    │
                    ├─Lifter──▶ typed transition system + proof      untrusted, kernel-checked:
                    │           (Gen/Lift)   theorem `correct`         bytecode ⇔ lifted form
                    │
                    └─Lifter──▶ closed form `fn` for loop-free        untrusted, kernel-checked:
                                methods (Gen/Closed)                   Calls Prog id args h (fn args h)

 Javadoc / tests ──agent──▶ Claim + proof or counterexample          gated by quotes + kernel + JVM
                            (Specs/, registry.json)
```

1. **Model** (`JVM/`): values, heap, 80 instruction kinds, and an executable semantics
   `execFrom`. Integers are `BitVec 32/64`. Anything else is `Instr.unsupported`.
2. **Transcribe** (`tools/`): each JVM opcode maps to one constructor, or to `unsupported`
   with a reason. JDK methods the subject calls are transcribed from the JDK's own bytecode.
3. **Lift**: per method, one constructor per basic block carrying the live locals as typed
   Lean variables (with the source's variable names), and a `step` function. Lean proves
   every block by symbolic execution of the real semantics (`jvm_sim`), and the generic
   theorem `JVM.lift_correct` turns that into: *the bytecode terminates with outcome `o`
   iff the lifted system does*.
4. **Validate the model**: random verifiable bytecode and the subject's methods run on
   HotSpot and in the compiled Lean model; outcomes must be identical. Mutants of the model
   must be caught.
5. **Specify**: every formal claim cites a quote (file, line) from Javadoc, tests or the JDK
   documentation. The subject's unit-test assertions become theorems mechanically.

## Example

`SumOfOddNumbers.sumOfFirstNOddNumbers` is documented as "@return sum of the first n odd
numbers" and implemented as `n * n`. From `Specs/TheAlgorithms/SumOfOddNumbers.lean`:

```lean
theorem holds_without_overflow (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) (hb : n.toInt ≤ 46340) :
    ∃ r : I32, Calls Prog sumOfFirstNOddNumbers.id [.int n] h (.returned (some (.int r)) h) ∧
      r.toInt = sumFirstOdd n.toInt.toNat

theorem counterexample :
    Calls Prog sumOfFirstNOddNumbers.id [.int 46341#32] #[]
      (.returned (some (.int (-2147479015#32))) #[])

theorem claim_refuted : ¬ Claim
```

### Unsupported features stay visible

`BitRotate.rotateLeft` throws `new IllegalArgumentException("Shift amount cannot be negative: " + shift)`
for a negative shift. String concatenation is outside the model, so the lifted method says so
on exactly that path, and is fully lifted on the other (`Gen/Lift/..._BitRotate.lean`):

```lean
def step_b0 (value shift : I32) (h : Heap) : AStep St :=
  bif BitVec.sle 0#32 shift then AStep.jump (St.b8 value shift) h
  else AStep.jump (St.b2 value shift) h

def step_b2 (value shift : I32) (h : Heap) : AStep St :=
  AStep.halt (Outcome.unsupported "invokedynamic makeConcatWithConstants (string concatenation)")
```

Any theorem about `rotateLeft` with a negative shift can only conclude `Outcome.unsupported`:
that case is reported as unverified, not guessed.

## Running it

Requirements: JDK 25.0.2 (the class-file API and the pinned `java.base`), Python 3,
[elan](https://github.com/leanprover/elan) (Lean is installed from `lean-toolchain`), git.

```sh
scripts/ci.sh                  # everything CI does; mutation testing on a sample
MUTATION=full scripts/ci.sh    # ... with all mutants (about 20 minutes more)
```

Individual steps:

| step | command |
|---|---|
| fetch and compile the pinned subject (plain `javac`, no build plugins) | `scripts/fetch_subject.sh` |
| convert to Lean (`Gen/`) | `java -cp out/tools jvm2lean.Main convert out/subject-classes . <label>` |
| check all proofs | `scripts/lake.sh build Gen Specs` |
| axiom audit | `scripts/audit.sh` |
| model vs. JVM on random bytecode | `scripts/conformance.sh <seed> <classes> <inputs>` |
| model vs. JVM on the subject | `scripts/subjecttest.sh` |
| unit-test assertions → theorems | `scripts/tests2lean.py ...` (see `scripts/ci.sh`) |
| citation and counterexample gate | `scripts/check_evidence.py ...` |
| mutation testing | `scripts/mutate.py [--limit N]` |

`scripts/lake.sh` runs Lean at low priority with `JVM2LEAN_THREADS` (default 2) threads.

To point the tool at another codebase: compile it to a directory of class files, run
`convert` on that directory, and look at `out/gen/manifest.json` for what was modelled,
lifted, or reported as unsupported.

## Layout

| path | contents |
|---|---|
| `JVM/Basic.lean`, `Instr.lean`, `Semantics.lean` | the trusted model |
| `JVM/Lift.lean`, `Closed.lean`, `Tactics.lean` | lifting theory and proof automation (kernel-checked) |
| `Gen/` | generated from the subject: bytecode, lifted forms, proofs, closed forms (do not edit) |
| `Specs/` | claims with citations, proofs, counterexamples; `Tests.lean` is generated |
| `Run/`, `Audit/` | interpreter executable for the differential tests; axiom audit |
| `tools/` | the converter and the test harnesses (Java) |
| `scripts/` | pipeline, gates, pinned inputs (`subject.lock`) |
| `agent/` | the spec-deriving agent and its protocol |
