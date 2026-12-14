/-
  Specs for `com.thealgorithms.maths.GCD.gcd(int, int)` — Euclid's algorithm with a loop.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Specs.JDK
import Gen.Facts.com_thealgorithms_maths_GCD
import Specs.TheAlgorithms.Throws
import Gen.Entries

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_GCD

namespace Specs.GCD
open Specs.JDK

set_option maxRecDepth 100000

/-- The loop of Euclid's algorithm (blocks `b17`/`b21`), by induction on the second argument. -/
theorem loop (Q : Program) (n : Nat) : ∀ (a b : I32) (l2 : Value) (h : Heap), b.toNat = n → 0 ≤ a.toInt → 0 < b.toInt →
    ∃ r : I32, AReaches Q (gcd_II_I.step Q) (.b17 a b l2) h (.returned (some (.int r)) h) ∧
      r.toNat = Nat.gcd a.toNat b.toNat := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro a b l2 h hn ha hb
    have hb0 : b ≠ 0#32 := by rintro rfl; revert hb; decide
    have hbn := toInt_eq_toNat b (by omega)
    have hrem := srem_toNat a b ha (by omega)
    have hblt := toNat_lt_of_nonneg b (by omega)
    by_cases hz : a.srem b = 0#32
    · -- remainder 0: return b
      refine ⟨b, ?_, ?_⟩
      · astep [gcd_II_I.step, gcd_II_I.step_b17, hb0, hz]
        ahalt [gcd_II_I.step, gcd_II_I.step_b30]
      · have : a.toNat % b.toNat = 0 := by rw [← hrem, hz]; rfl
        exact (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero this)).symm
    · -- otherwise continue with (b, a % b)
      have hrpos : 0 < (a.srem b).toNat := by
        rcases Nat.eq_zero_or_pos (a.srem b).toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hz
        · exact h0
      have hrlt : (a.srem b).toNat < b.toNat := by rw [hrem]; exact Nat.mod_lt _ (by omega)
      have hr := toInt_nonneg_of_lt (a.srem b) (by omega)
      obtain ⟨r, hreach, hgcd⟩ := ih (a.srem b).toNat (by omega) b (a.srem b) (.int (a.srem b)) h rfl
        (by omega) (by omega)
      refine ⟨r, ?_, ?_⟩
      · astep [gcd_II_I.step, gcd_II_I.step_b17, hb0, hz]
        astep [gcd_II_I.step, gcd_II_I.step_b21, hb0]
        exact hreach
      · rw [hgcd, hrem, Nat.gcd_comm a.toNat, Nat.gcd_rec b.toNat a.toNat, Nat.gcd_comm]

/-- The same for **any program `Q` that has the method's bytecode** as its method
    `gcd_II_I.id` (`JVM.HasGlue`: entering class `GCD` initialises nothing), with what the
    callee `Math.abs(int)` returns as a hypothesis: nothing else of `Q` is used.  The proof is
    the lifted form's, which is about the bytecode, not about one program. -/
theorem gcd_correct_in (Q : Program) (a b : I32) (h : Heap) (hg : HasGlue Q cls gcd_II_I.id gcd_II_I.method h)
    (habs : ∀ x : I32, Calls Q java_lang_Math.cls java_lang_Math.«abs_I_I».id [.int x] h
      (.returned (some (.int (bif BitVec.sle 0#32 x then x else -x))) h))
    (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    ∃ r : I32, Calls Q cls gcd_II_I.id [.int a, .int b] h (.returned (some (.int r)) h) ∧
      r.toNat = Nat.gcd a.toNat b.toNat := by
  have hs0 : BitVec.slt a 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
  have hs2 : BitVec.sle 0#32 b = true := by simp [BitVec.sle_eq_decide]; omega
  -- the two blocks that check the signs
  have entry : ∀ o, AReaches Q (gcd_II_I.step Q) (.b8 a b) h o →
      Calls Q cls gcd_II_I.id [.int a, .int b] h o := by
    intro o hr
    rw [gcd_II_I.calls_iff_of Q a b h hg]
    astep [gcd_II_I.step, gcd_II_I.step_b0, hs0]
    astep [gcd_II_I.step, gcd_II_I.step_b2, hs2]
    exact hr
  -- `Math.abs(num1 - num2)` when one argument is zero
  have viaAbs : ∀ r : I32, (bif BitVec.sle 0#32 (a - b) then a - b else -(a - b)) = r →
      AReaches Q (gcd_II_I.step Q) (.b12 a b) h (.returned (some (.int r)) h) := by
    intro r hr
    have habs := habs (a - b)
    rw [hr] at habs
    simp only [AReaches, gcd_II_I.step, gcd_II_I.step_b12]
    exact .callRet habs rfl .halt
  by_cases ha0 : a = 0#32
  · -- gcd(0, b) = b
    subst ha0
    refine ⟨b, entry _ ?_, by simp⟩
    astep [gcd_II_I.step, gcd_II_I.step_b8]
    refine viaAbs b ?_
    by_cases hb0 : b = 0#32
    · subst hb0; decide
    · have hbn := toInt_eq_toNat b hb
      have hblt := toNat_lt_of_nonneg b hb
      have hbpos : 0 < b.toNat := by
        rcases Nat.eq_zero_or_pos b.toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hb0
        · exact h0
      have hneg : (-b).toInt = -b.toInt :=
        BitVec.toInt_neg_of_ne_intMin (by rintro rfl; revert hb; decide)
      have hsle : BitVec.sle 0#32 (-b) = false := by simp [BitVec.sle_eq_decide, hneg]; omega
      simp [hsle]
  · by_cases hb0 : b = 0#32
    · -- gcd(a, 0) = a
      subst hb0
      refine ⟨a, entry _ ?_, by simp⟩
      astep [gcd_II_I.step, gcd_II_I.step_b8, ha0]
      astep [gcd_II_I.step, gcd_II_I.step_b10]
      refine viaAbs a ?_
      have hsle : BitVec.sle 0#32 a = true := by simp [BitVec.sle_eq_decide]; omega
      simp [hsle]
    · -- both positive: Euclid's loop
      have hbn := toInt_eq_toNat b hb
      have hbpos : 0 < b.toNat := by
        rcases Nat.eq_zero_or_pos b.toNat with h0 | h0
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hb0
        · exact h0
      obtain ⟨r, hreach, hgcd⟩ := loop Q b.toNat a b .top h rfl ha (by omega)
      refine ⟨r, entry _ ?_, hgcd⟩
      astep [gcd_II_I.step, gcd_II_I.step_b8, ha0]
      astep [gcd_II_I.step, gcd_II_I.step_b10, hb0]
      exact hreach


/-- Evidence `GCD.javadoc.class` ("The Greatest Common Divisor (GCD) of two or more integers is
    the largest positive integer that divides each of the integers without leaving a remainder")
    and `GCD.javadoc.return` ("@return gcd").

    **Verified for all non-negative arguments, in every environment and in every heap in which
    `java.lang.Math` is initialised** (the method calls `Math.abs`): the method terminates,
    leaves the heap unchanged and returns `gcd(num1, num2)` (with `gcd(0, 0) = 0`). -/
theorem gcd_correct (env : Env) (a b : I32) (h : Heap) (hm : MathReady h) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    ∃ r : I32, Calls (Prog env) cls gcd_II_I.id [.int a, .int b] h (.returned (some (.int r)) h) ∧
      r.toNat = Nat.gcd a.toNat b.toNat :=
  gcd_correct_in (Prog env) a b h ⟨gcd_II_I.at_prog env, com_thealgorithms_maths_GCD.init_noop env h⟩
    (fun x => abs_int env x h hm) ha hb

/-- If either argument is negative, the method goes to the statement
    `throw new ArithmeticException()` (block `b4`) in the heap it was called in, in every
    environment and heap. -/
theorem negative_reaches_throw (env : Env) (a b : I32) (h : Heap) (hneg : a.toInt < 0 ∨ b.toInt < 0) (o : Outcome) :
    AReaches (Prog env) (gcd_II_I.step (Prog env)) (.b4 a b) h o →
      Calls (Prog env) cls gcd_II_I.id [.int a, .int b] h o := by
  intro hr
  rw [gcd_II_I.calls_iff]
  by_cases ha : a.toInt < 0
  · have hs0 : BitVec.slt a 0#32 = true := by simp [BitVec.slt_eq_decide]; omega
    astep [gcd_II_I.step, gcd_II_I.step_b0, hs0]
    exact hr
  · have hs0 : BitVec.slt a 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
    have hs2 : BitVec.sle 0#32 b = false := by simp [BitVec.sle_eq_decide]; omega
    astep [gcd_II_I.step, gcd_II_I.step_b0, hs0]
    astep [gcd_II_I.step, gcd_II_I.step_b2, hs2]
    exact hr

/-- Evidence `GCDTest.negative` (three `assertThrows(ArithmeticException.class, ...)` tests):
    the three calls of the tests, each a run of the model evaluated by the kernel (from the
    empty heap, in every environment), throw an `ArithmeticException`. -/
theorem gcd_negative_throws (env : Env) :
    (∃ a h', Calls (Prog env) cls gcd_II_I.id [.int (-1#32), .int 0#32] {} (.threw a h') ∧
      IsExn h' a java_lang_ArithmeticException.cls) ∧
    (∃ a h', Calls (Prog env) cls gcd_II_I.id [.int 10#32, .int (-2#32)] {} (.threw a h') ∧
      IsExn h' a java_lang_ArithmeticException.cls) ∧
    (∃ a h', Calls (Prog env) cls gcd_II_I.id [.int (-5#32), .int (-3#32)] {} (.threw a h') ∧
      IsExn h' a java_lang_ArithmeticException.cls) :=
  ⟨throws_of_run 100000 (by kernel_rfl), throws_of_run 100000 (by kernel_rfl), throws_of_run 100000 (by kernel_rfl)⟩

/-- Evidence `GCDTest.negative`, for every input: **whenever an argument is negative, the
    method throws a new `ArithmeticException`** (without a message), in every environment and
    in every heap in which `ArithmeticException` is initialised and `Throwable`'s statics are
    as its initialiser leaves them; the objects there were are left as they were. -/
theorem gcd_negative_throws_all (env : Env) (a b : I32) (h : Heap) (hneg : a.toInt < 0 ∨ b.toInt < 0)
    (hA : h.started java_lang_ArithmeticException.cls = true) (hT : Throws.ThrowableReady h) :
    ∃ e Y, Calls (Prog env) cls gcd_II_I.id [.int a, .int b] h (.threw e Y) ∧
      Throws.ThrewNew h Y java_lang_ArithmeticException.cls e .null := by
  have hT' : Throws.ThrowableReady (h.alloc (.obj 2173 ((Prog env).fieldsOf 2173))) := hT.of_statics rfl rfl
  obtain ⟨Y, hrun, fs', hY, hm, hother, -, -, -, -⟩ := Throws.arithInit_runs env hT'
    (by rw [Throws.arith_fields]; exact Specs.JDKString.get?_alloc_self _ _)
  refine ⟨h.size, Y, negative_reaches_throw env a b h hneg _ ?_, fs', hY, hm, Nat.le_refl _, fun x hx => ?_⟩
  · simp only [AReaches, gcd_II_I.step, gcd_II_I.step_b4]
    refine ARun.initOk (Specs.JDKString.init_of ⟨_, rfl⟩ hA) ?_
    refine ARun.callRet hrun rfl ?_
    simp only [Heap.withObj, hY]
    exact ARun.halt
  · rw [hother x (by rw [Specs.JDKString.size_alloc]; omega) (by omega), Specs.JDKString.get?_alloc_lt hx]

/-- `gcd_correct`, with the method named by its signature (`JVM.RunsEntry`): the statement
    names no id of the generated program, and reads the same for any program that has the
    method. -/
theorem gcd_correct_by_name (env : Env) (a b : I32) (h : Heap) (hm : MathReady h) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    ∃ r : I32, RunsEntry refl (Prog env) "com/thealgorithms/maths/GCD.gcd:(II)I" [.int a, .int b] h
        (.returned (some (.int r)) h) ∧ r.toNat = Nat.gcd a.toNat b.toNat := by
  obtain ⟨r, hc, hg⟩ := gcd_correct env a b h hm ha hb
  exact ⟨r, (runsEntry_static (Gen.Entries.«com/thealgorithms/maths/GCD.gcd:(II)I» env)).2 hc, hg⟩

end Specs.GCD
