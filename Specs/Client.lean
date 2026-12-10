/-
  The heaps a caller can reach, and `java.lang.Math` initialised in all of them (GitHub #8).

  Specifications of methods that call `Math` (`Specs.JDK.abs_int`, `Specs.GCD.gcd_correct`, ...)
  hold in every heap in which `Math` is initialised (`MathReady`).  A caller of the program
  starts in the heap the JVM's start-up leaves, and from there can only issue requests of the
  model: calls, and whatever else the machine carries out.  `Client env h` says that `h` is
  such a heap; `client_mathReady` derives `MathReady` for all of them, so that a
  specification about a `Client` heap assumes nothing about `Math`.

  How: the start-up (`jvm2lean/Boot.boot`, tools/src/jvm2lean/Boot.java) is millions of
  instructions, but `Math` is initialised among its first ones, before anything it does
  depends on the environment.  The kernel follows the start-up that far in every environment
  (`boot_prefix`, by evaluation: `reqRun`, JVM/Done.lean); from there on no request takes a
  class off the list of completed initialisations (`run_keeps`).
-/
import Specs.Lib
import Specs.JDK
import Specs.TheAlgorithms.GCD
import JVM.Done

open JVM Gen SpecLib

namespace Specs.Client
open Specs.JDK

set_option maxRecDepth 100000

/-- The JVM's start-up: the program's boot method, called in the empty heap. -/
def bootReq : Req := .invoke (.static jvm2lean_Boot.cls bootMethod) [] {}

/-- How far the kernel follows the start-up (`reqRun`), and with how much fuel per sub-request. -/
def bootLinks : Nat := 44
def bootFuel : Nat := 100000

/-- The first `bootLinks` links of the start-up, in every environment: `Math` is initialised
    by then (Boot.java initialises it before `java.lang.Module`, whose initialiser is the first
    part of the start-up that depends on the environment). -/
theorem boot_prefix (env : Env) :
    (match reqRun (Prog env) bootFuel bootLinks bootReq with
     | some r => r.heap.done.contains java_lang_Math.cls
     | none => false) = true := by
  kernel_rfl

/-- The model's native methods keep the list of completed initialisations. -/
theorem prog_keeps (env : Env) : NativeKeepsDone (Prog env) :=
  prog_nativeKeepsDone (Prog env) env refl rfl

/-- The heaps a caller of the program can reach: the one the start-up leaves, and the heap of
    the outcome of any request of the model issued in one of them (a call, an instruction, an
    initialisation, an exception the JVM raises), whether it returned, threw, or ended the JVM. -/
inductive Client (env : Env) : Heap → Prop
  | boot {v : Option Value} {h : Heap} : Runs (Prog env) bootReq (.returned v h) → Client env h
  | returned {r : Req} {v : Option Value} {h : Heap} :
      Client env r.heap → Runs (Prog env) r (.returned v h) → Client env h
  | threw {r : Req} {a : Nat} {h : Heap} :
      Client env r.heap → Runs (Prog env) r (.threw a h) → Client env h

/-- In a heap a caller can reach, the initialisation of `Math` has completed. -/
theorem client_mathDone {env : Env} {h : Heap} (hc : Client env h) : java_lang_Math.cls ∈ h.done := by
  induction hc with
  | boot hr =>
    have hb := boot_prefix env
    split at hb
    · next r hj =>
      have hk := runs_keeps_of_reqRun (prog_keeps env) hj hr
      exact hk (List.contains_iff_mem.mp hb)
    · cases hb
  | returned _ hr ih =>
    obtain ⟨n, hn⟩ := hr
    exact run_keeps (prog_keeps env) n _ _ hn ih
  | threw _ hr ih =>
    obtain ⟨n, hn⟩ := hr
    exact run_keeps (prog_keeps env) n _ _ hn ih

/-- **`MathReady` holds in every heap a caller can reach**: it need not be assumed. -/
theorem client_mathReady {env : Env} {h : Heap} (hc : Client env h) : MathReady h := by
  unfold MathReady Heap.started
  simp [client_mathDone hc]

/-- `Math.abs(int)`, called in a heap a caller can reach. -/
theorem abs_int_client (env : Env) (a : I32) {h : Heap} (hc : Client env h) :
    Calls (Prog env) java_lang_Math.cls java_lang_Math.«abs_I_I».id [.int a] h
      (.returned (some (.int (bif BitVec.sle 0#32 a then a else -a))) h) :=
  abs_int env a h (client_mathReady hc)

/-- `GCD.gcd(a, b)` for non-negative arguments, called in a heap a caller can reach: the
    greatest common divisor, with nothing assumed of the heap. -/
theorem gcd_correct_client (env : Env) (a b : I32) {h : Heap} (hc : Client env h) (ha : 0 ≤ a.toInt)
    (hb : 0 ≤ b.toInt) :
    ∃ r : I32, Calls (Prog env) Gen.com_thealgorithms_maths_GCD.cls Gen.com_thealgorithms_maths_GCD.gcd_II_I.id
      [.int a, .int b] h (.returned (some (.int r)) h) ∧ r.toNat = Nat.gcd a.toNat b.toNat :=
  Specs.GCD.gcd_correct env a b h (client_mathReady hc) ha hb

end Specs.Client
