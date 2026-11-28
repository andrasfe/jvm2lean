/-
  Specs/Lib.lean — helpers shared by the specifications.

  NOT trusted: only definitions used to *state* observations about runs of the model
  (`returnsB`, `throwsB`) and lemmas about them.
-/
import Lean
import JVM

namespace SpecLib
open JVM

open Lean Elab Tactic Meta in
/-- Close a goal `a = b` with `Eq.refl b`, leaving it to the **kernel** to check that `a`
    evaluates to `b`.  Unlike `decide +kernel` this works under hypotheses and with variables
    in the goal (an arbitrary environment `env`): the kernel evaluates as far as the term
    determines, and rejects the proof if that is not all the way to `b`. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  match tgt.eq? with
  | some (ty, _, rhs) =>
    let u ← getLevel ty
    g.assign (mkApp2 (mkConst ``Eq.refl [u]) ty rhs)
    replaceMainGoal []
  | none => throwError "kernel_rfl: the goal is not an equation"

/-- The run `r` returned exactly the value `v`. -/
def returnsB (r : Option Outcome) (v : Value) : Bool :=
  match r with
  | some (.returned (some x) _) => decide (x = v)
  | _ => false

/-- The run `r` ended with an uncaught exception whose class has id `cls`. -/
def throwsB (r : Option Outcome) (cls : Nat) : Bool :=
  match r with
  | some (.threw a h) =>
    (match h.get? a with
     | some (.obj c _) => decide (c = cls)
     | _ => false)
  | _ => false

/-- The exception object at `a` in `h` is an instance of exactly the class with id `cls`. -/
def IsExn (h : Heap) (a : Nat) (cls : Nat) : Prop := ∃ fs, h.get? a = some (.obj cls fs)

/-- A concrete run of the model that returns `v` is a terminating call returning `v`. -/
theorem returns_of_run {P : Program} {c g : Nat} {args : List Value} {h : Heap} {v : Value} (n : Nat)
    (hr : returnsB (run P n (.invoke (.static c g) args h)) v = true) :
    ∃ h', Calls P c g args h (.returned (some v) h') := by
  unfold returnsB at hr
  split at hr
  · rename_i x h' heq
    have hx : x = v := of_decide_eq_true hr
    exact ⟨h', n, by rw [heq, hx]⟩
  · cases hr

/-- A concrete run of the model that throws an instance of `cls` is a terminating call that does. -/
theorem throws_of_run {P : Program} {c g : Nat} {args : List Value} {h : Heap} {cls : Nat} (n : Nat)
    (hr : throwsB (run P n (.invoke (.static c g) args h)) cls = true) :
    ∃ a h', Calls P c g args h (.threw a h') ∧ IsExn h' a cls := by
  unfold throwsB at hr
  split at hr
  · rename_i a h' heq
    split at hr
    · rename_i c' fs hget
      have hc : c' = cls := of_decide_eq_true hr
      exact ⟨a, h', ⟨n, heq⟩, fs, by rw [hget, hc]⟩
    · cases hr
  · cases hr

/-- Follow lifted code whose next steps are determined: jumps, up to a `halt`. -/
macro "arun" : tactic => `(tactic| repeat (first | exact ARun.halt | apply ARun.jump))

/-- One step of lifted code: unfold the block (with the given definitions and facts about its
    branch conditions) and take the jump it makes. -/
macro "astep" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [AReaches, Bool.cond_true, Bool.cond_false, decide_true, decide_false, Bool.not_true,
      Bool.not_false, $ls,*]; apply ARun.jump))

/-- The last step of lifted code: unfold the block and stop at its `halt`. -/
macro "ahalt" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [AReaches, Bool.cond_true, Bool.cond_false, decide_true, decide_false, Bool.not_true,
      Bool.not_false, $ls,*]; exact ARun.halt))

/-- Some environment (to refute a claim it is enough to refute it in one). -/
def env0 : Env := { answer := fun _ _ _ => 0, hash := fun _ => 0, vmProps := [], platformProps := [] }

/-- A concrete run with outcome `o` is a terminating call with outcome `o`. -/
theorem calls_of_run {P : Program} {c g : Nat} {args : List Value} {h : Heap} {o : Outcome} (n : Nat)
    (hr : run P n (.invoke (.static c g) args h) = some o) : Calls P c g args h o := ⟨n, hr⟩

/-! ### `lcmp` followed by a comparison with zero (how javac compiles `long` comparisons) -/

theorem sle_zero_lcmpVal (a b : I64) : BitVec.sle 0#32 (lcmpVal a b) = !a.slt b := by
  unfold lcmpVal
  cases a.slt b <;> cases decide (a = b) <;> rfl

theorem slt_lcmpVal_zero (a b : I64) : BitVec.slt (lcmpVal a b) 0#32 = a.slt b := by
  unfold lcmpVal
  cases a.slt b <;> cases decide (a = b) <;> rfl

/-! ### The bit trick `n & (n - 1) == 0` -/

/-- A positive natural number has `n &&& (n - 1) = 0` exactly when it is a power of two. -/
theorem and_pred_eq_zero_iff (n : Nat) (hn : 0 < n) : n &&& (n - 1) = 0 ↔ ∃ k, n = 2 ^ k := by
  constructor
  · induction n using Nat.strongRecOn with
    | _ n ih =>
      intro h0
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      · have hdiv : n / 2 &&& (n - 1) / 2 = 0 := by rw [← Nat.and_div_two, h0]
        by_cases hpar : n % 2 = 0
        · -- even: halve and recurse
          have hm : (n - 1) / 2 = n / 2 - 1 := by omega
          rw [hm] at hdiv
          obtain ⟨k, hk⟩ := ih (n / 2) (by omega) (by omega) hdiv
          exact ⟨k + 1, by rw [Nat.pow_succ]; omega⟩
        · -- odd and at least 3: n / 2 = (n - 1) / 2 is non-zero, so the AND is non-zero
          have hm : (n - 1) / 2 = n / 2 := by omega
          rw [hm, Nat.and_self] at hdiv
          omega
  · rintro ⟨k, rfl⟩
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

/-- The same for a non-zero 32-bit value, read as an unsigned number. -/
theorem bv_and_pred_eq_zero_iff (x : I32) (hx : x ≠ 0#32) :
    x &&& (x - 1#32) = 0#32 ↔ ∃ k, x.toNat = 2 ^ k := by
  have hpos : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hx
    · exact h
  have hlt := x.isLt
  have hsub : (x - 1#32).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub]; simp; omega
  rw [← and_pred_eq_zero_iff x.toNat hpos, ← hsub, ← BitVec.toNat_and]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq (by simpa using h)

/-- A power of two as a mathematical integer. -/
def IsPow2 (z : Int) : Prop := ∃ k : Nat, z = 2 ^ k

theorem not_isPow2_of_nonpos {z : Int} (hz : z ≤ 0) : ¬ IsPow2 z := by
  rintro ⟨k, rfl⟩
  have : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  omega

/-- A 32-bit pattern with exactly one bit set is a power of two as an `int`, except for
    the sign bit alone, which is `Integer.MIN_VALUE`. -/
theorem toNat_pow2_iff (x : I32) :
    (∃ k, x.toNat = 2 ^ k) ↔ IsPow2 x.toInt ∨ x.toInt = -2147483648 := by
  have hlt := x.isLt
  constructor
  · rintro ⟨k, hk⟩
    have hk32 : k < 32 := by
      rcases Nat.lt_or_ge k 32 with h | h
      · exact h
      · have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
        omega
    rcases Nat.lt_or_ge k 31 with h | h
    · left
      have hle : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      have : x.toInt = (x.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
      exact ⟨k, by rw [this, hk, Int.natCast_pow]; rfl⟩
    · right
      have hk31 : k = 31 := by omega
      subst hk31
      rw [BitVec.toInt_eq_toNat_cond, hk]; decide
  · rintro (⟨k, hk⟩ | hmin)
    · have hpos : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
      have hcond := BitVec.toInt_eq_toNat_cond x
      by_cases hc : 2 * x.toNat < 2 ^ 32
      · simp only [hc, ↓reduceIte] at hcond
        refine ⟨k, ?_⟩
        have : (x.toNat : Int) = ((2 ^ k : Nat) : Int) := by rw [← hcond, hk, Int.natCast_pow]; rfl
        exact Int.ofNat.inj this
      · simp only [hc, ↓reduceIte] at hcond
        omega
    · refine ⟨31, ?_⟩
      have hcond := BitVec.toInt_eq_toNat_cond x
      by_cases hc : 2 * x.toNat < 2 ^ 32
      · simp only [hc, ↓reduceIte] at hcond; omega
      · simp only [hc, ↓reduceIte] at hcond; omega

/-! ### Non-negative `int`s as natural numbers -/

/-- On non-negative `int`s, Java's `%` is the remainder of the natural numbers. -/
theorem srem_toNat (a b : I32) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    (a.srem b).toNat = a.toNat % b.toNat := by
  have ma : a.msb = false := by rw [BitVec.msb_eq_toInt]; simp; omega
  have mb : b.msb = false := by rw [BitVec.msb_eq_toInt]; simp; omega
  simp [BitVec.srem, ma, mb]

theorem toInt_eq_toNat (a : I32) (ha : 0 ≤ a.toInt) : a.toInt = (a.toNat : Int) := by
  have := BitVec.toInt_eq_toNat_cond a
  have := a.isLt
  split at * <;> omega

theorem toNat_lt_of_nonneg (a : I32) (ha : 0 ≤ a.toInt) : a.toNat < 2147483648 := by
  have := BitVec.toInt_eq_toNat_cond a
  have := a.isLt
  split at * <;> omega

theorem toInt_nonneg_of_lt (a : I32) (h : a.toNat < 2147483648) : a.toInt = (a.toNat : Int) :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

end SpecLib
