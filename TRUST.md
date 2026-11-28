# What you have to trust

A result of this project has the form *"calling method `m` on arguments `args` terminates
with outcome `o`"* (`JVM.Calls Prog m.id args h o`), proved in Lean 4. This file lists
everything that statement rests on, and how each item is checked. Anything not listed
here is checked by the Lean kernel and does not need to be trusted.

## Trusted

| # | What | Where | How it is checked |
|---|---|---|---|
| 1 | The Lean kernel and the three axioms of Lean's own library (`propext`, `Quot.sound`, `Classical.choice`) | toolchain pinned in `lean-toolchain` | `lake exe audit` walks every constant of the project and fails on any other axiom. `sorry` shows up as `sorryAx`, `native_decide` as an auxiliary `native_decide` axiom, a declared `axiom` as itself: all rejected, since only the three names above are allowed. CI also runs the audit on a module that contains all three, and requires it to fail. |
| 2 | The model of the JVM: `JVM/Float.lean` (IEEE 754 arithmetic), `JVM/Basic.lean`, `JVM/Instr.lean`, `JVM/Native.lean` (hand-written native methods), `JVM/Semantics.lean` | `JVM/` | **Differential testing**: the same definitions, compiled, are run against HotSpot on random verifiable bytecode (every modelled instruction kind) and on the subject's own methods. **Mutation testing**: every single-change mutant of the semantics must be caught by those tests, or be documented as indistinguishable on bytecode the JVM accepts. |
| 3 | The transcription of class files to `JVM.Instr` values (`tools/.../Transcriber.java`, `Ir.java`) | `tools/` | The differential tests run the transcribed code, so a wrong transcription shows up as a disagreement with the JVM. Regeneration is byte-for-byte reproducible and CI fails if the committed `Gen/` differs. |
| 4 | That each formal claim says what the quoted text says | `Specs/**/*.lean`, `registry.json` | Not mechanisable. What *is* checked: the quote exists at the cited file and line of the pinned sources, the theorem exists, and every counterexample reproduces on the real JVM. The `Claim` definitions are short and written to be read. |
| 5 | The Lean compiler and runtime, for the differential tests only | — | Theorems never depend on compiled code (no `native_decide`). In addition, 464 unit-test assertions are evaluated *by the kernel* on the same definitions and agree. |
| 6 | javac and the JVM used (`JDK_VERSION` in `scripts/subject.lock`) | — | They define the behaviour being modelled. |

## Not trusted (checked by the kernel instead)

- **The lifter** (`tools/.../Lifter.java`). It prints a typed transition system for each method
  and a proof script; Lean re-executes the bytecode symbolically with the real semantics and
  checks block by block that the two agree (`BlockSim`), then `JVM.lift_correct` gives the
  equivalence. A wrong lifting makes a proof fail; it cannot make a wrong statement pass.
- **Closed forms** (`fn`), the **generic lifting theory** (`JVM/Lift.lean`, `JVM/Closed.lean`),
  the **proof tactic** (`JVM/Tactics.lean`), and all **spec proofs**.
- **The spec-deriving agent** (`agent/`). Whatever it writes has to pass the same gates.

## Modelling decisions you should know about

- **Unsupported is explicit.** An instruction outside the model is transcribed as
  `Instr.unsupported "<what>"` and executing it yields `Outcome.unsupported "<what>"`.
  Nothing is approximated. Objects and fields, virtual and interface calls, lambdas, string
  operations, reference arrays, exception handlers and static state are unsupported today;
  `REPORT.md` counts them.
- **Floating point** is IEEE 754 binary32/binary64 with round-to-nearest-even, written from
  scratch on bit patterns (`JVM/Float.lean`; Lean's own `Float` is opaque to the kernel).
  The model has exactly one NaN. Which NaN bit pattern an operation produces is the
  hardware's choice (JLS §4.2.3), so `floatToRawIntBits` / `doubleToRawLongBits` *of a NaN*
  yield `Outcome.unsupported`; everything else about NaN is modelled. `java.lang.Math`
  functions that the JDK specifies only to within 1-2 ulp (`sin`, `pow`, `exp`, ...) are
  unsupported: HotSpot runs platform intrinsics for them. `StrictMath` is exact and is
  transcribed like any other bytecode.
- **Native methods** have no bytecode. The four the model implements (`Float`/`Double`
  bit conversions) are in `JVM/Native.lean`; any other native call is unsupported.
- **JDK methods are transcribed, not modelled by hand.** `Math.abs`, `Math.multiplyExact`,
  `Integer.numberOfTrailingZeros`, ... are taken from the bytecode of `java.base` of the pinned
  JDK. HotSpot may run intrinsics instead; the differential tests compare against what it
  actually does.
- **Exceptions.** The observable part of an uncaught exception is its class and its message.
  For exceptions raised by the JVM itself (`/ by zero`, array index, null, negative size) the
  message is `Msg.unspecified`: the JVMS does not fix it and HotSpot varies it. The
  constructors `C()` and `C(String)` of 18 JDK exception classes (`Transcriber.EXN_CLASSES`)
  are modelled as "record the message", which is their documented contract; other classes
  and constructors are unsupported.
- **`ireturn` narrows.** In a method declared to return `boolean`/`byte`/`char`/`short`, the
  returned `int` is narrowed (JVMS §6.5). javac-compiled code never shows the difference; the
  random-bytecode tests found that an earlier version of the model lacked it.
- **Verified bytecode is assumed.** On states the JVM verifier excludes (e.g. `iadd` on a
  reference) the model yields `Outcome.stuck`. The differential tests treat `stuck` as a failure.
- **Not modelled at all:** threads, resource exhaustion (`StackOverflowError`,
  `OutOfMemoryError`), and the effects of class initialisers (theorems assume they completed
  normally; affected methods are listed in the manifest and excluded from differential testing).
- **Fuel.** `execFrom` takes a step budget; `Calls` says "there is a budget for which the run
  ends with `o`". The model is deterministic (`Calls.unique`), so this pins the behaviour down.

## Limits of the evidence

- Differential and mutation testing give confidence in the model; they are not a proof that
  it matches the JVM specification.
- A refuted claim means the *literal reading* of the cited sentence is false for the stated
  counterexample. Whether that is a bug or loose documentation is a judgement for the
  maintainers; the report states the counterexample and the domain on which the claim holds.
