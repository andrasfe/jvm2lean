/-
  Specs for `com.thealgorithms.maths.PronicNumber.isPronic(int)`.
  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Facts.com_thealgorithms_maths_PronicNumber

set_option maxRecDepth 100000

open JVM Gen SpecLib
open Gen.com_thealgorithms_maths_PronicNumber

namespace Specs.PronicNumber

/-- What the loop tests for `i`: `i * (i + 1) == n && i != n`, in `int` arithmetic. -/
def Matches (n : I32) (i : Nat) : Prop := BitVec.ofNat 32 i * BitVec.ofNat 32 (i + 1) = n ∧ BitVec.ofNat 32 i ≠ n

instance (n : I32) (i : Nat) : Decidable (Matches n i) := by unfold Matches; infer_instance

theorem toInt_ofNat_small (i : Nat) (hi : i < 2 ^ 31) : (BitVec.ofNat 32 i).toInt = i := by
  rw [toInt_nonneg_of_lt _ (by simp; omega)]; simp; omega

/-- The loop (blocks `b6` to `b21`), by induction on the candidates left: from `i` (no smaller
    candidate matched) it returns `true` exactly when some candidate up to `n` matches. -/
theorem loop (Q : Program) (h : Heap) (n : I32) (N : Nat) (hN : n.toNat = N) (hn : 0 ≤ n.toInt) (hmax : N < 2147483647)
    (m : Nat) : ∀ i, N + 1 - i = m → i ≤ N + 1 → (∀ j, j < i → ¬ Matches n j) →
    ∃ r, AReaches Q (isPronic.step Q) (.b6 n (BitVec.ofNat 32 i)) h (.returned (some (.int r)) h) ∧
      (r = 1#32 ∨ r = 0#32) ∧ (r = 1#32 ↔ ∃ j, j ≤ N ∧ Matches n j) := by
  have hnI := toInt_eq_toNat n hn
  induction m with
  | zero =>
    intro i hm hi hno
    have hs : BitVec.slt n (BitVec.ofNat 32 i) = true := by
      simp only [BitVec.slt_eq_decide, decide_eq_true_eq, toInt_ofNat_small i (by omega)]; omega
    refine ⟨0#32, ?_, by simp, ?_⟩
    · astep [isPronic.step, isPronic.step_b6, hs]
      ahalt [isPronic.step, isPronic.step_b23]
    · simp only [show (0#32 : I32) ≠ 1#32 by decide, false_iff, not_exists, not_and]
      intro j hj; exact hno j (by omega)
  | succ m ih =>
    intro i hm hi hno
    have hs : BitVec.slt n (BitVec.ofNat 32 i) = false := by
      simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, toInt_ofNat_small i (by omega)]; omega
    have hsucc : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    have next : (¬ Matches n i) → ∃ r, AReaches Q (isPronic.step Q) (.b21 n (BitVec.ofNat 32 i)) h (.returned (some (.int r)) h) ∧
        (r = 1#32 ∨ r = 0#32) ∧ (r = 1#32 ↔ ∃ j, j ≤ N ∧ Matches n j) := by
      intro hni
      obtain ⟨r, hr, h01, hiff⟩ := ih (i + 1) (by omega) (by omega) (fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact hno j hj
        · subst hj; exact hni)
      refine ⟨r, ?_, h01, hiff⟩
      astep [isPronic.step, isPronic.step_b21, hsucc]
      exact hr
    by_cases hp : BitVec.ofNat 32 i * BitVec.ofNat 32 (i + 1) = n
    · by_cases he : BitVec.ofNat 32 i = n
      · obtain ⟨r, hr, h01, hiff⟩ := next (fun hm => hm.2 he)
        refine ⟨r, ?_, h01, hiff⟩
        astep [isPronic.step, isPronic.step_b6, hs]
        astep [isPronic.step, isPronic.step_b9, hsucc, hp]
        astep [isPronic.step, isPronic.step_b16, he]
        rw [he] at hr; exact hr
      · refine ⟨1#32, ?_, by simp, ?_⟩
        · astep [isPronic.step, isPronic.step_b6, hs]
          astep [isPronic.step, isPronic.step_b9, hsucc, hp]
          astep [isPronic.step, isPronic.step_b16, he]
          ahalt [isPronic.step, isPronic.step_b19]
        · simp only [true_iff]; exact ⟨i, by omega, hp, he⟩
    · obtain ⟨r, hr, h01, hiff⟩ := next (fun hm => hp hm.1)
      refine ⟨r, ?_, h01, hiff⟩
      astep [isPronic.step, isPronic.step_b6, hs]
      astep [isPronic.step, isPronic.step_b9, hsucc, hp]
      exact hr

/-- **What `isPronic(n)` computes, for every `n` from 0 to `Integer.MAX_VALUE - 1`, in every
    environment and every heap**: `true` exactly when `n` is 0 or some `i` from 0 to `n` with
    `i != n` has `i * (i + 1) == n` in `int` arithmetic — which wraps around from `i = 46341`
    on; the heap is left as it was.  (For `Integer.MAX_VALUE` the loop `i <= n` can only end by
    finding a match: `i` overflows.) -/
theorem characterisation (env : Env) (n : I32) (h : Heap) (hn : 0 ≤ n.toInt) (hmax : n.toInt < 2147483647) :
    ∃ r, Calls (Prog env) cls isPronic.id [.int n] h (.returned (some (.int r)) h) ∧
      (r = 1#32 ∨ r = 0#32) ∧ (r = 1#32 ↔ n = 0#32 ∨ ∃ j, j ≤ n.toNat ∧ Matches n j) := by
  have hnI := toInt_eq_toNat n hn
  by_cases h0 : n = 0#32
  · refine ⟨1#32, ?_, by simp, by simp [h0]⟩
    rw [isPronic.calls_iff]
    astep [isPronic.step, isPronic.step_b0, h0]
    ahalt [isPronic.step, isPronic.step_b2]
  · obtain ⟨r, hr, h01, hiff⟩ := loop (Prog env) h n n.toNat rfl hn (by omega) _ 0 rfl (by omega) (fun j hj => by omega)
    refine ⟨r, ?_, h01, by rw [hiff]; simp [h0]⟩
    rw [isPronic.calls_iff]
    astep [isPronic.step, isPronic.step_b0, h0]
    astep [isPronic.step, isPronic.step_b4]
    exact hr

/-- Evidence `PronicNumber.javadoc.isPronic`: "@return true if input number is a pronic number,
    false otherwise" (a pronic number is a product `k * (k + 1)`).  Read for every `n ≥ 0`. -/
def Claim : Prop :=
  ∀ (env : Env) (n : I32) (h : Heap), 0 ≤ n.toInt →
    ∃ (r : I32) (h' : Heap), Calls (Prog env) cls isPronic.id [.int n] h (.returned (some (.int r)) h') ∧
      (r = 1#32 ↔ ∃ k : Nat, k * (k + 1) = n.toNat)

/-- **Counterexample** (reproduced on the JVM): `isPronic(196610)` returns `true`, in every
    environment and heap: `65537 * 65538 = 4295163906`, which is `196610` in `int` arithmetic. -/
theorem counterexample (env : Env) (h : Heap) :
    Calls (Prog env) cls isPronic.id [.int 196610#32] h (.returned (some (.int 1#32)) h) := by
  obtain ⟨r, hc, h01, hiff⟩ := characterisation env 196610#32 h (by decide) (by decide)
  have : r = 1#32 := hiff.mpr (Or.inr ⟨65537, by decide, by decide, by decide⟩)
  rw [this] at hc; exact hc

/-- `196610` is not pronic: `442 * 443 = 195806`, `443 * 444 = 196692`. -/
theorem not_pronic : ¬ ∃ k : Nat, k * (k + 1) = 196610 := by
  rintro ⟨k, hk⟩
  have hk444 : k < 444 := by
    rcases Nat.lt_or_ge k 444 with h | h
    · exact h
    · have : 444 * 445 ≤ k * (k + 1) := Nat.mul_le_mul h (by omega)
      omega
  revert hk; revert k
  decide

/-- The claim is false: the product wraps around. -/
theorem claim_refuted : ¬ Claim := by
  intro hc
  obtain ⟨r, h', hcall, hiff⟩ := hc env0 196610#32 {} (by decide)
  have he := Runs.unique hcall (counterexample env0 {})
  injection he with hv
  injection hv with hv
  injection hv with hv
  subst hv
  exact not_pronic (hiff.mp rfl)

/-- `isPronicNumber(0)`: a run evaluated by the kernel. -/
theorem sqrt_0 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 0#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(2)`: a run evaluated by the kernel. -/
theorem sqrt_2 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 2#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(6)`: a run evaluated by the kernel. -/
theorem sqrt_6 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 6#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(12)`: a run evaluated by the kernel. -/
theorem sqrt_12 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 12#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(20)`: a run evaluated by the kernel. -/
theorem sqrt_20 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 20#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(30)`: a run evaluated by the kernel. -/
theorem sqrt_30 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 30#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(42)`: a run evaluated by the kernel. -/
theorem sqrt_42 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 42#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(110)`: a run evaluated by the kernel. -/
theorem sqrt_110 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 110#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(272)`: a run evaluated by the kernel. -/
theorem sqrt_272 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 272#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(380)`: a run evaluated by the kernel. -/
theorem sqrt_380 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 380#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(420)`: a run evaluated by the kernel. -/
theorem sqrt_420 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 420#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(1260)`: a run evaluated by the kernel. -/
theorem sqrt_1260 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 1260#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(2550)`: a run evaluated by the kernel. -/
theorem sqrt_2550 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 2550#32] {} (.returned (some (.int 1#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(1)`: a run evaluated by the kernel. -/
theorem sqrt_1 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 1#32] {} (.returned (some (.int 0#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(4)`: a run evaluated by the kernel. -/
theorem sqrt_4 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 4#32] {} (.returned (some (.int 0#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(21)`: a run evaluated by the kernel. -/
theorem sqrt_21 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 21#32] {} (.returned (some (.int 0#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(36)`: a run evaluated by the kernel. -/
theorem sqrt_36 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 36#32] {} (.returned (some (.int 0#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(150)`: a run evaluated by the kernel. -/
theorem sqrt_150 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 150#32] {} (.returned (some (.int 0#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- `isPronicNumber(2500)`: a run evaluated by the kernel. -/
theorem sqrt_2500 (env : Env) :
    ∃ h', Calls (Prog env) cls isPronicNumber.id [.int 2500#32] {} (.returned (some (.int 0#32)) h') :=
  returns_of_run 100000 (by kernel_rfl)

/-- Evidence `PronicNumberTest.values`: `isPronicNumber` (by `Math.sqrt`) on the test's numbers —
    `true` for the pronic ones, `false` for the others — runs of the model from the empty heap
    evaluated by the kernel, in every environment. -/
theorem sqrt_tests (env : Env) :
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 0#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 2#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 6#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 12#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 20#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 30#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 42#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 110#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 272#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 380#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 420#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 1260#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 2550#32] {} (.returned (some (.int 1#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 1#32] {} (.returned (some (.int 0#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 4#32] {} (.returned (some (.int 0#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 21#32] {} (.returned (some (.int 0#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 36#32] {} (.returned (some (.int 0#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 150#32] {} (.returned (some (.int 0#32)) h')) ∧
    (∃ h', Calls (Prog env) cls isPronicNumber.id [.int 2500#32] {} (.returned (some (.int 0#32)) h')) :=
  ⟨sqrt_0 env, sqrt_2 env, sqrt_6 env, sqrt_12 env, sqrt_20 env, sqrt_30 env, sqrt_42 env, sqrt_110 env, sqrt_272 env, sqrt_380 env, sqrt_420 env, sqrt_1260 env, sqrt_2550 env, sqrt_1 env, sqrt_4 env, sqrt_21 env, sqrt_36 env, sqrt_150 env, sqrt_2500 env⟩

end Specs.PronicNumber
