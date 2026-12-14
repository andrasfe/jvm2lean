/-
  Specs/HttpNumGen.lean — `Long.toString()` and `Integer.toString()` of a number of any number of
  digits (below 10^9), and the boxes `Long.valueOf` and `Integer.valueOf` make (issue #16: the
  limit `jdk.http.maxHeaderSize`, 393216 by default, has six digits).

  NOT trusted.  As `Specs/HttpNum.lean`, with the loops of `DecimalDigits.stringSize` (a power of
  ten per digit) and `DecimalDigits.uncheckedGetCharsLatin1` (two digits per round, from the end)
  proved by induction.  `decStr v` is the list of `v`'s digit characters, the most significant
  first.
-/
import Specs.HttpNum

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpNumGen

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpNull Specs.JDKSubstring Specs.HttpNFE Specs.HttpHeaderMap Specs.HttpNum

/-! ### Decimal digits -/

/-- The digit characters of `v` (`48 + d`), the most significant first, with fuel. -/
def decStrF : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, v => if v < 10 then [48 + v] else decStrF f (v / 10) ++ [48 + v % 10]

/-- The digit characters of `v`, the most significant first: what `Long.toString(v)` gives. -/
def decStr (v : Nat) : List Nat := decStrF (v + 1) v

theorem decStrF_eq : ∀ f g v, v < f → v < g → decStrF f v = decStrF g v
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, g + 1, v, hf, hg => by
    simp only [decStrF]; split
    · rfl
    · rw [decStrF_eq f g (v / 10) (by omega) (by omega)]

theorem decStr_eq (v : Nat) : decStr v = if v < 10 then [48 + v] else decStr (v / 10) ++ [48 + v % 10] := by
  show decStrF (v + 1) v = _
  rw [decStrF.eq_2]; split
  · rfl
  · rw [decStrF_eq v (v / 10 + 1) (v / 10) (by omega) (by omega)]; rfl

theorem decStr_one {v : Nat} (hv : v < 10) : decStr v = [48 + v] := by
  rw [decStr_eq, if_pos hv]

theorem decStr_two {v : Nat} (h1 : 10 ≤ v) (h2 : v < 100) : decStr v = [48 + v / 10, 48 + v % 10] := by
  rw [decStr_eq, if_neg (by omega), decStr_one (by omega)]; rfl

theorem decStr_pair {v : Nat} (hv : 100 ≤ v) :
    decStr v = decStr (v / 100) ++ [48 + v % 100 / 10, 48 + v % 10] := by
  rw [decStr_eq, if_neg (by omega), decStr_eq (v / 10), if_neg (by omega), Nat.div_div_eq_div_mul,
    show v / 10 % 10 = v % 100 / 10 by omega]; simp

/-- The number of digits of `v`. -/
abbrev ndig (v : Nat) : Nat := (decStr v).length

theorem ndig_eq (v : Nat) : ndig v = if v < 10 then 1 else ndig (v / 10) + 1 := by
  simp only [ndig]; rw [decStr_eq]; split <;> simp

theorem ndig_pair {v : Nat} (hv : 100 ≤ v) : ndig v = ndig (v / 100) + 2 := by
  simp only [ndig]; rw [decStr_pair hv]; simp

theorem ndig_pos (v : Nat) : 1 ≤ ndig v := by
  rw [ndig_eq]; split <;> omega

/-- `v` is below 10 to the number of its digits ... -/
theorem ndig_lt (v : Nat) : v < 10 ^ ndig v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [ndig_eq]; split
    · simp; omega
    · have := ih (v / 10) (by omega); rw [Nat.pow_succ]; omega

/-- ... and, with two digits or more, not below 10 to one less. -/
theorem ndig_ge (v : Nat) : 10 ^ (ndig v - 1) ≤ v ∨ v < 10 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [ndig_eq]; split
    · right; assumption
    · left
      rcases ih (v / 10) (by omega) with h | h
      · simp only [Nat.add_sub_cancel]
        have hp := ndig_pos (v / 10)
        rw [show ndig (v / 10) = (ndig (v / 10) - 1) + 1 by omega, Nat.pow_succ]; omega
      · rw [ndig_eq (v / 10), if_pos h]; simp; omega

theorem ndig_le {v k : Nat} (hk : 1 ≤ k) (hv : v < 10 ^ k) : ndig v ≤ k := by
  rcases ndig_ge v with h | h
  · refine Nat.le_of_not_lt fun hc => ?_
    have : 10 ^ k ≤ 10 ^ (ndig v - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [ndig_eq, if_pos h]; exact hk

theorem decStr_chars (v : Nat) : ∀ c ∈ decStr v, 48 ≤ c ∧ c < 58 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [decStr_eq]; split
    · intro c hc; simp at hc; omega
    · intro c hc; simp at hc
      rcases hc with hc | hc
      · exact ih (v / 10) (by omega) c hc
      · omega

/-! ### Arithmetic of `int` and `long` -/

theorem toInt_neg_small {w : Nat} (hw : w < 2 ^ 31) : (-(BitVec.ofNat 32 w)).toInt = -(w : Int) := by
  rw [BitVec.toInt_neg, toInt_ofNat_small hw, Int.bmod_def]
  split <;> omega

theorem slt_negs (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.slt (-(BitVec.ofNat 32 a)) (-(BitVec.ofNat 32 b)) = decide (b < a) := by
  simp only [BitVec.slt, toInt_neg_small ha, toInt_neg_small hb]
  by_cases h : b < a <;> simp [h] <;> omega

theorem sle_negs (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (-(BitVec.ofNat 32 a)) (-(BitVec.ofNat 32 b)) = decide (b ≤ a) := by
  simp only [BitVec.sle, toInt_neg_small ha, toInt_neg_small hb]
  by_cases h : b ≤ a <;> simp [h] <;> omega

theorem neg_lit (k : Nat) (hk : k < 2 ^ 31) : (-(BitVec.ofNat 32 k) : I32) = -(BitVec.ofNat 32 k) := rfl

theorem sdiv_negs (w : Nat) (hw : w < 2 ^ 31) (k : Nat) (hk0 : 0 < k) (hk : k < 2 ^ 31) :
    BitVec.sdiv (-(BitVec.ofNat 32 w)) (BitVec.ofNat 32 k) = -(BitVec.ofNat 32 (w / k)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp [BitVec.sdiv]
    cases (BitVec.ofNat 32 k).msb <;> simp
  have m1 : (-(BitVec.ofNat 32 w)).msb = true := by
    simp [BitVec.msb_eq_decide, BitVec.toNat_neg, BitVec.toNat_ofNat]; omega
  have m2 : (BitVec.ofNat 32 k).msb = false := by
    simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; omega
  simp only [BitVec.sdiv, m1, m2]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have := Nat.div_le_self w k
  simp [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pair_rem (w : Nat) (hw : w < 2 ^ 31) :
    (-(BitVec.ofNat 32 (w / 100))) * 100#32 - -(BitVec.ofNat 32 w) = BitVec.ofNat 32 (w % 100) := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.div_add_mod w 100
  simp [BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

theorem neg_neg_ofNat (w : Nat) : -(-(BitVec.ofNat 32 w)) = BitVec.ofNat 32 w := BitVec.neg_neg

theorem chr_of (w : Nat) (hw : w < 10) : 48#32 - -(BitVec.ofNat 32 w) = BitVec.ofNat 32 (48 + w) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg, BitVec.toNat_ofNat] <;> omega

theorem pos_sub (c k : Nat) (hk : k ≤ c) (hc : c < 2 ^ 31) :
    BitVec.ofNat 32 c + -(BitVec.ofNat 32 k) = BitVec.ofNat 32 (c - k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat] <;> omega

theorem mul10 (i : Nat) (hi : 10 ^ (i + 1) < 2 ^ 31) :
    10#32 * -(BitVec.ofNat 32 (10 ^ i)) = -(BitVec.ofNat 32 (10 ^ (i + 1))) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 10 ^ i < 2 ^ 31 := by rw [Nat.pow_succ] at hi; omega
  simp [BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.pow_succ, Nat.mul_comm]

theorem toInt64_small {n : Nat} (hn : n < 2 ^ 63) : (BitVec.ofNat 64 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega

theorem toInt64_neg_small {w : Nat} (hw : w < 2 ^ 63) : (-(BitVec.ofNat 64 w)).toInt = -(w : Int) := by
  rw [BitVec.toInt_neg, toInt64_small hw, Int.bmod_def]
  split <;> omega

theorem lcmp_negs (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.sle (lcmpVal (-(BitVec.ofNat 64 a)) (-(BitVec.ofNat 64 b))) 0#32 = decide (b ≤ a) := by
  have e1 : BitVec.slt (-(BitVec.ofNat 64 a)) (-(BitVec.ofNat 64 b)) = decide (b < a) := by
    simp only [BitVec.slt, toInt64_neg_small ha, toInt64_neg_small hb]; by_cases h : b < a <;> simp [h] <;> omega
  have e2 : decide ((-(BitVec.ofNat 64 a)) = -(BitVec.ofNat 64 b)) = decide (a = b) := by
    by_cases h : a = b
    · subst h; simp
    · simp only [h, decide_false, decide_eq_false_iff_not]; intro e
      have := congrArg BitVec.toInt e; rw [toInt64_neg_small ha, toInt64_neg_small hb] at this; omega
  simp only [lcmpVal, e1, e2]
  by_cases h1 : b < a
  · rw [decide_eq_true h1, decide_eq_true (show b ≤ a by omega)]; simp only [cond_true]; decide
  · rw [decide_eq_false h1]
    by_cases h2 : a = b
    · rw [decide_eq_true h2, decide_eq_true (show b ≤ a by omega)]; simp only [cond_true, cond_false]; decide
    · rw [decide_eq_false h2, decide_eq_false (show ¬ b ≤ a by omega)]; simp only [cond_false]; decide

theorem lcmp_nonneg (a : Nat) (ha : a < 2 ^ 63) :
    BitVec.slt (lcmpVal (BitVec.ofNat 64 a) 0#64) 0#32 = false ∧ BitVec.sle 0#32 (lcmpVal (BitVec.ofNat 64 a) 0#64) = true := by
  have e1 : BitVec.slt (BitVec.ofNat 64 a) 0#64 = false := by
    simp only [BitVec.slt, toInt64_small ha]; simp
  simp only [lcmpVal, e1, Bool.cond_false]
  generalize decide (BitVec.ofNat 64 a = 0#64) = c
  cases c <;> decide

theorem lcmp_min (a : Nat) (ha : a < 2 ^ 31) :
    BitVec.sle 0#32 (lcmpVal (-(BitVec.ofNat 64 a)) (-2147483648#64)) = true := by
  have e1 : BitVec.slt (-(BitVec.ofNat 64 a)) (-2147483648#64) = false := by
    have := toInt64_neg_small (w := 2147483648) (by omega)
    simp only [BitVec.slt, toInt64_neg_small (show a < 2 ^ 63 by omega)]
    rw [show (-2147483648#64 : I64) = -(BitVec.ofNat 64 2147483648) from rfl, this]; simp; omega
  simp only [lcmpVal, e1, Bool.cond_false]
  generalize decide (-(BitVec.ofNat 64 a) = -2147483648#64) = c
  cases c <;> decide

theorem trunc_neg (a : Nat) (ha : a < 2 ^ 31) : BitVec.setWidth 32 (-(BitVec.ofNat 64 a)) = -(BitVec.ofNat 32 a) := by
  apply BitVec.eq_of_toNat_eq
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · simp
  simp [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_ofNat] <;> omega

theorem mul10_64 (i : Nat) :
    10#64 * -(BitVec.ofNat 64 (10 ^ i)) = -(BitVec.ofNat 64 (10 ^ (i + 1))) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.pow_succ, Nat.mul_comm]

/-! ### `DecimalDigits.stringSize` -/

open GenHttp.jdk_internal_util_DecimalDigits in
/-- The loop of `stringSize(int)` from its `i`-th round on: `-v` is above `-10^i` only from the
    number of digits of `v` on. -/
theorem stringSizeI_loop (env : Env) (h : Heap) {v : Nat} (hv : v < 10 ^ 9) :
    ∀ k i, i + k = ndig v → 1 ≤ i →
      AReaches (GenHttp.Prog env) («stringSize_I_I».step (GenHttp.Prog env))
        (.b13 (-(BitVec.ofNat 32 v)) 0#32 (-(BitVec.ofNat 32 (10 ^ i))) (BitVec.ofNat 32 i)) h
        (.returned (some (.int (BitVec.ofNat 32 (ndig v)))) h) := by
  have hn9 : ndig v ≤ 9 := ndig_le (by omega) hv
  have hv31 : v < 2 ^ 31 := by omega
  intro k
  induction k with
  | zero =>
    intro i hi h1
    have hlt := ndig_lt v
    rw [← hi] at hlt
    have hp : 10 ^ i < 2 ^ 31 := by
      have : 10 ^ i ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega); omega
    simp only [AReaches, «stringSize_I_I».step, «stringSize_I_I».step_b13,
      show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, sle_ofNat' 10 i (by omega) (by omega),
      show decide (10 ≤ i) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«stringSize_I_I».step, «stringSize_I_I».step_b16, sle_negs v (10 ^ i) hv31 hp,
      show decide (10 ^ i ≤ v) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«stringSize_I_I».step, «stringSize_I_I».step_b19, BitVec.add_zero, ← hi, Nat.add_zero]
    exact ARun.halt
  | succ k ih =>
    intro i hi h1
    have hge : 10 ^ i ≤ v := by
      rcases ndig_ge v with h | h
      · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h
      · rw [ndig_eq, if_pos h] at hi; omega
    have hp : 10 ^ (i + 1) < 2 ^ 31 := by
      have : 10 ^ (i + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hp' : 10 ^ i < 2 ^ 31 := by rw [Nat.pow_succ] at hp; omega
    simp only [AReaches, «stringSize_I_I».step, «stringSize_I_I».step_b13,
      show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, sle_ofNat' 10 i (by omega) (by omega),
      show decide (10 ≤ i) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«stringSize_I_I».step, «stringSize_I_I».step_b16, sle_negs v (10 ^ i) hv31 hp',
      show decide (10 ^ i ≤ v) = true by simp; omega, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«stringSize_I_I».step, «stringSize_I_I».step_b23, ← show (10#32 : I32) = BitVec.ofNat 32 10 from rfl,
      mul10 i hp, ofNat_add]
    exact ARun.jump (ih (i + 1) (by omega) (by omega))

open GenHttp.jdk_internal_util_DecimalDigits in
/-- **`DecimalDigits.stringSize(v)`** of an `int` below 10^9: its number of digits. -/
theorem stringSizeI_gen (env : Env) {h : Heap} (hs : h.started 5457 = true) {v : Nat} (hv : v < 10 ^ 9) :
    Calls (GenHttp.Prog env) 5457 «stringSize_I_I».id [.int (BitVec.ofNat 32 v)] h
      (.returned (some (.int (BitVec.ofNat 32 (ndig v)))) h) := by
  rw [«stringSize_I_I».calls_iff env _ h hs]
  simp only [AReaches, «stringSize_I_I».step, «stringSize_I_I».step_b0,
    show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, slt_ofNat v 0 (by omega) (by omega),
    show decide (v < 0) = false by simp, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«stringSize_I_I».step, «stringSize_I_I».step_b4]
  refine ARun.jump ?_
  simp only [«stringSize_I_I».step, «stringSize_I_I».step_b9]
  refine ARun.jump ?_
  exact stringSizeI_loop env h hv (ndig v - 1) 1 (by have := ndig_pos v; omega) (Nat.le_refl _)

open GenHttp.jdk_internal_util_DecimalDigits in
/-- The loop of `stringSize(long)`, as `stringSizeI_loop`. -/
theorem stringSizeJ_loop (env : Env) (h : Heap) {v : Nat} (hv : v < 10 ^ 9) :
    ∀ k i, i + k = ndig v → 1 ≤ i →
      AReaches (GenHttp.Prog env) («stringSize_J_I».step (GenHttp.Prog env))
        (.b15 (-(BitVec.ofNat 64 v)) 0#32 (-(BitVec.ofNat 64 (10 ^ i))) (BitVec.ofNat 32 i)) h
        (.returned (some (.int (BitVec.ofNat 32 (ndig v)))) h) := by
  have hn9 : ndig v ≤ 9 := ndig_le (by omega) hv
  have hv63 : v < 2 ^ 63 := by omega
  intro k
  induction k with
  | zero =>
    intro i hi h1
    have hlt := ndig_lt v
    rw [← hi] at hlt
    have hp : 10 ^ i < 2 ^ 63 := by
      have : 10 ^ i ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega); omega
    simp only [AReaches, «stringSize_J_I».step, «stringSize_J_I».step_b15,
      show (19#32 : I32) = BitVec.ofNat 32 19 from rfl, sle_ofNat' 19 i (by omega) (by omega),
      show decide (19 ≤ i) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«stringSize_J_I».step, «stringSize_J_I».step_b18, lcmp_negs v (10 ^ i) hv63 hp,
      show decide (10 ^ i ≤ v) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«stringSize_J_I».step, «stringSize_J_I».step_b22, BitVec.add_zero, ← hi, Nat.add_zero]
    exact ARun.halt
  | succ k ih =>
    intro i hi h1
    have hge : 10 ^ i ≤ v := by
      rcases ndig_ge v with h | h
      · exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h
      · rw [ndig_eq, if_pos h] at hi; omega
    have hp : 10 ^ (i + 1) < 2 ^ 31 := by
      have : 10 ^ (i + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hp' : 10 ^ i < 2 ^ 63 := by rw [Nat.pow_succ] at hp; omega
    simp only [AReaches, «stringSize_J_I».step, «stringSize_J_I».step_b15,
      show (19#32 : I32) = BitVec.ofNat 32 19 from rfl, sle_ofNat' 19 i (by omega) (by omega),
      show decide (19 ≤ i) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«stringSize_J_I».step, «stringSize_J_I».step_b18, lcmp_negs v (10 ^ i) hv63 hp',
      show decide (10 ^ i ≤ v) = true by simp; omega, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«stringSize_J_I».step, «stringSize_J_I».step_b26, mul10_64 i, ofNat_add]
    exact ARun.jump (ih (i + 1) (by omega) (by omega))

open GenHttp.jdk_internal_util_DecimalDigits in
/-- **`DecimalDigits.stringSize(v)`** of a `long` below 10^9: its number of digits. -/
theorem stringSizeJ_gen (env : Env) {h : Heap} (hs : h.started 5457 = true) {v : Nat} (hv : v < 10 ^ 9) :
    Calls (GenHttp.Prog env) 5457 «stringSize_J_I».id [.long (BitVec.ofNat 64 v)] h
      (.returned (some (.int (BitVec.ofNat 32 (ndig v)))) h) := by
  obtain ⟨c1, -⟩ := lcmp_nonneg v (by omega)
  rw [«stringSize_J_I».calls_iff env _ h hs]
  simp only [AReaches, «stringSize_J_I».step, «stringSize_J_I».step_b0, c1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«stringSize_J_I».step, «stringSize_J_I».step_b6]
  refine ARun.jump ?_
  simp only [«stringSize_J_I».step, «stringSize_J_I».step_b11]
  refine ARun.jump ?_
  exact stringSizeJ_loop env h hv (ndig v - 1) 1 (by have := ndig_pos v; omega) (Nat.le_refl _)


/-! ### `DecimalDigits.uncheckedGetCharsLatin1` -/

theorem rep2 (m : Nat) : List.replicate (m + 2) (0#32 : I32) = List.replicate m 0#32 ++ [0#32, 0#32] := by
  induction m with
  | zero => rfl
  | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, List.replicate_succ, ih, List.replicate_succ]; rfl

/-- Writing a pair of digits just before what is written. -/
theorem set2 (m : Nat) (x y : I32) (T : List I32) :
    (((List.replicate (m + 2) 0#32 ++ T).toArray.setIfInBounds m x).setIfInBounds (m + 1) y) =
      (List.replicate m 0#32 ++ x :: y :: T).toArray := by
  simp only [List.setIfInBounds_toArray]
  congr 1
  rw [rep2, List.append_assoc, List.set_append_right _ _ (by simp), List.set_append_right _ _ (by simp)]
  simp

theorem set1 (x : I32) (T : List I32) :
    (List.replicate 1 0#32 ++ T).toArray.setIfInBounds 0 x = (x :: T).toArray := by
  simp only [List.setIfInBounds_toArray]; rfl

theorem slt_m100 (w : Nat) (hw : w < 2 ^ 31) : BitVec.slt (-100#32) (-(BitVec.ofNat 32 w)) = decide (w < 100) :=
  slt_negs 100 w (by omega) hw

theorem slt_m10 (w : Nat) (hw : w < 2 ^ 31) : BitVec.slt (-10#32) (-(BitVec.ofNat 32 w)) = decide (w < 10) :=
  slt_negs 10 w (by omega) hw

theorem sdiv100 (w : Nat) (hw : w < 2 ^ 31) : BitVec.sdiv (-(BitVec.ofNat 32 w)) 100#32 = -(BitVec.ofNat 32 (w / 100)) :=
  sdiv_negs w hw 100 (by omega) (by omega)

theorem cp2 (c : Nat) (hc2 : 2 ≤ c) (hc : c < 2 ^ 31) : BitVec.ofNat 32 c + -2#32 = BitVec.ofNat 32 (c - 2) :=
  pos_sub c 2 hc2 hc

theorem cp1 (c : Nat) (hc1 : 1 ≤ c) (hc : c < 2 ^ 31) : BitVec.ofNat 32 c + -1#32 = BitVec.ofNat 32 (c - 1) :=
  pos_sub c 1 hc1 hc

theorem digits_len {v w : Nat} {S : List Nat} (hS : decStr v = decStr w ++ S) : ndig v = ndig w + S.length := by
  simp only [ndig, hS, List.length_append]

open GenHttp.jdk_internal_util_DecimalDigits in
/-- The loop of `uncheckedGetCharsLatin1(int)` with `-w` left, its digits to go before what is
    written (`S`, the rest of `v`'s digits): it writes `w`'s digits and returns 0. -/
theorem getCharsI_loop (env : Env) {v a : Nat} (hv : v < 10 ^ 9) (idx : I32) :
    ∀ w (S : List Nat) (H : Heap) (l3 : Value), decStr v = decStr w ++ S → NumReady H →
      H.get? a = some (.iarr .byte ((List.replicate (ndig w) 0#32 ++ S.map (BitVec.ofNat 32)).toArray)) →
      AReaches (GenHttp.Prog env) («uncheckedGetCharsLatin1_IIAB_I».step (GenHttp.Prog env))
        (.b13 (-(BitVec.ofNat 32 w)) idx (.addr a) l3 (BitVec.ofNat 32 (ndig w)) 0#32) H
        (.returned (some (.int 0#32)) (H.put a (.iarr .byte (((decStr v).map (BitVec.ofNat 32)).toArray)))) := by
  have hn9 : ndig v ≤ 9 := ndig_le (by omega) hv
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro S H l3 hS hN ha
    have hlen := digits_len hS
    have hwlt := ndig_lt w
    have hw9 : ndig w ≤ 9 := by omega
    have hw31 : w < 2 ^ 31 := by
      have : 10 ^ ndig w ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) hw9; omega
    have hsz : ((List.replicate (ndig w) (0#32 : I32) ++ S.map (BitVec.ofNat 32)).toArray).size = ndig v := by
      simp [hlen]
    by_cases h100 : 100 ≤ w
    · have hnp := ndig_pair h100
      simp only [AReaches, «uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b13,
        slt_m100 w hw31, show decide (w < 100) = false by simp; omega, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b16,
        show decide ((100#32 : I32) = 0#32) = false by decide, Bool.cond_false, sdiv100 w hw31,
        pair_rem w hw31, cp2 (ndig w) (by omega) (by omega)]
      refine ARun.callRet (putPair_calls env hN ha (by rw [hsz]; omega) (ndig w - 2) (by rw [hsz]; omega) (w % 100)
        (by omega)) rfl ?_
      have hS' : decStr v = decStr (w / 100) ++ ([48 + w % 100 / 10, 48 + w % 10] ++ S) := by
        rw [hS, decStr_pair h100]; simp
      have harr : ((((List.replicate (ndig w) 0#32 ++ S.map (BitVec.ofNat 32)).toArray).setIfInBounds (ndig w - 2)
          (BitVec.ofNat 32 (48 + w % 100 / 10))).setIfInBounds (ndig w - 2 + 1) (BitVec.ofNat 32 (48 + w % 100 % 10))) =
          (List.replicate (ndig (w / 100)) 0#32 ++ ([48 + w % 100 / 10, 48 + w % 10] ++ S).map (BitVec.ofNat 32)).toArray := by
        rw [show ndig w - 2 = ndig (w / 100) by omega, hnp, set2, show w % 100 % 10 = w % 10 by omega]; simp
      rw [harr]
      have := ih (w / 100) (by omega) _ _ (Value.int (-(BitVec.ofNat 32 (w / 100)))) hS' (hN.putBytes ha _)
        (get?_put_self (get?_lt ha))
      rw [Specs.HttpHeadersOf.put_put] at this
      rw [show ndig w - 2 = ndig (w / 100) by omega]
      exact ARun.jump this
    · simp only [AReaches, «uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b13,
        slt_m100 w hw31, show decide (w < 100) = true by simp; omega, Bool.cond_true]
      refine ARun.jump ?_
      by_cases h10 : 10 ≤ w
      · have hn2 : ndig w = 2 := by show (decStr w).length = 2; rw [decStr_two h10 (by omega)]; rfl
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b32,
          slt_m10 w hw31, show decide (w < 10) = false by simp; omega, Bool.cond_false]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b35, neg_neg_ofNat,
          cp2 (ndig w) (by omega) (by omega)]
        refine ARun.callRet (putPair_calls env hN ha (by rw [hsz]; omega) (ndig w - 2) (by rw [hsz]; omega) w
          (by omega)) rfl ?_
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b49, decide_true,
          Bool.cond_true]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b56, Specs.HttpHeadersOf.put_put,
          hn2, show 2 - 2 = 0 from rfl]
        have harr : ((((List.replicate 2 0#32 ++ S.map (BitVec.ofNat 32)).toArray).setIfInBounds 0
            (BitVec.ofNat 32 (48 + w / 10))).setIfInBounds (0 + 1) (BitVec.ofNat 32 (48 + w % 10))) =
            ((decStr v).map (BitVec.ofNat 32)).toArray := by
          rw [show (2 : Nat) = 0 + 2 from rfl, set2, hS, decStr_two h10 (by omega)]; simp
        rw [hn2] at ha
        rw [harr]
        exact ARun.halt
      · have hn1 : ndig w = 1 := by show (decStr w).length = 1; rw [decStr_one (show w < 10 by omega)]; rfl
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b32,
          slt_m10 w hw31, show decide (w < 10) = true by simp; omega, Bool.cond_true]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b42,
          chr_of w (by omega), cp1 (ndig w) (by omega) (by omega)]
        refine ARun.callRet (putChar_calls env hN ha (by rw [hsz]; omega) (ndig w - 1) (by rw [hsz]; omega) (48 + w)
          (by omega)) rfl ?_
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b49, decide_true,
          Bool.cond_true]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b56, hn1,
          show 1 - 1 = 0 from rfl]
        have harr : ((List.replicate 1 0#32 ++ S.map (BitVec.ofNat 32)).toArray).setIfInBounds 0
            (BitVec.ofNat 32 (48 + w)) = ((decStr v).map (BitVec.ofNat 32)).toArray := by
          rw [set1, hS, decStr_one (by omega)]; simp
        rw [hn1] at ha
        rw [harr]
        exact ARun.halt

open GenHttp.jdk_internal_util_DecimalDigits in
/-- The `int` loop of `uncheckedGetCharsLatin1(long)` with `-w` left (as `getCharsI_loop`), its digits to go before what is
    written (`S`, the rest of `v`'s digits): it writes `w`'s digits and returns 0. -/
theorem getCharsJ_loop (env : Env) {v a : Nat} (hv : v < 10 ^ 9) (idx : I32) (iL : I64) (l4 : Value) :
    ∀ w (S : List Nat) (H : Heap) (l3 : Value), decStr v = decStr w ++ S → NumReady H →
      H.get? a = some (.iarr .byte ((List.replicate (ndig w) 0#32 ++ S.map (BitVec.ofNat 32)).toArray)) →
      AReaches (GenHttp.Prog env) («uncheckedGetCharsLatin1_JIAB_I».step (GenHttp.Prog env))
        (.b39 iL idx (.addr a) l4 (BitVec.ofNat 32 (ndig w)) 0#32 l3 (-(BitVec.ofNat 32 w))) H
        (.returned (some (.int 0#32)) (H.put a (.iarr .byte (((decStr v).map (BitVec.ofNat 32)).toArray)))) := by
  have hn9 : ndig v ≤ 9 := ndig_le (by omega) hv
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro S H l3 hS hN ha
    have hlen := digits_len hS
    have hwlt := ndig_lt w
    have hw9 : ndig w ≤ 9 := by omega
    have hw31 : w < 2 ^ 31 := by
      have : 10 ^ ndig w ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) hw9; omega
    have hsz : ((List.replicate (ndig w) (0#32 : I32) ++ S.map (BitVec.ofNat 32)).toArray).size = ndig v := by
      simp [hlen]
    by_cases h100 : 100 ≤ w
    · have hnp := ndig_pair h100
      simp only [AReaches, «uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b39,
        slt_m100 w hw31, show decide (w < 100) = false by simp; omega, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b42,
        show decide ((100#32 : I32) = 0#32) = false by decide, Bool.cond_false, sdiv100 w hw31,
        pair_rem w hw31, cp2 (ndig w) (by omega) (by omega)]
      refine ARun.callRet (putPair_calls env hN ha (by rw [hsz]; omega) (ndig w - 2) (by rw [hsz]; omega) (w % 100)
        (by omega)) rfl ?_
      have hS' : decStr v = decStr (w / 100) ++ ([48 + w % 100 / 10, 48 + w % 10] ++ S) := by
        rw [hS, decStr_pair h100]; simp
      have harr : ((((List.replicate (ndig w) 0#32 ++ S.map (BitVec.ofNat 32)).toArray).setIfInBounds (ndig w - 2)
          (BitVec.ofNat 32 (48 + w % 100 / 10))).setIfInBounds (ndig w - 2 + 1) (BitVec.ofNat 32 (48 + w % 100 % 10))) =
          (List.replicate (ndig (w / 100)) 0#32 ++ ([48 + w % 100 / 10, 48 + w % 10] ++ S).map (BitVec.ofNat 32)).toArray := by
        rw [show ndig w - 2 = ndig (w / 100) by omega, hnp, set2, show w % 100 % 10 = w % 10 by omega]; simp
      rw [harr]
      have := ih (w / 100) (by omega) _ _ (Value.int (-(BitVec.ofNat 32 (w / 100)))) hS' (hN.putBytes ha _)
        (get?_put_self (get?_lt ha))
      rw [Specs.HttpHeadersOf.put_put] at this
      rw [show ndig w - 2 = ndig (w / 100) by omega]
      exact ARun.jump this
    · simp only [AReaches, «uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b39,
        slt_m100 w hw31, show decide (w < 100) = true by simp; omega, Bool.cond_true]
      refine ARun.jump ?_
      by_cases h10 : 10 ≤ w
      · have hn2 : ndig w = 2 := by show (decStr w).length = 2; rw [decStr_two h10 (by omega)]; rfl
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b58,
          slt_m10 w hw31, show decide (w < 10) = false by simp; omega, Bool.cond_false]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b61, neg_neg_ofNat,
          cp2 (ndig w) (by omega) (by omega)]
        refine ARun.callRet (putPair_calls env hN ha (by rw [hsz]; omega) (ndig w - 2) (by rw [hsz]; omega) w
          (by omega)) rfl ?_
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b75, decide_true,
          Bool.cond_true]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b82, Specs.HttpHeadersOf.put_put,
          hn2, show 2 - 2 = 0 from rfl]
        have harr : ((((List.replicate 2 0#32 ++ S.map (BitVec.ofNat 32)).toArray).setIfInBounds 0
            (BitVec.ofNat 32 (48 + w / 10))).setIfInBounds (0 + 1) (BitVec.ofNat 32 (48 + w % 10))) =
            ((decStr v).map (BitVec.ofNat 32)).toArray := by
          rw [show (2 : Nat) = 0 + 2 from rfl, set2, hS, decStr_two h10 (by omega)]; simp
        rw [hn2] at ha
        rw [harr]
        exact ARun.halt
      · have hn1 : ndig w = 1 := by show (decStr w).length = 1; rw [decStr_one (show w < 10 by omega)]; rfl
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b58,
          slt_m10 w hw31, show decide (w < 10) = true by simp; omega, Bool.cond_true]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b68,
          chr_of w (by omega), cp1 (ndig w) (by omega) (by omega)]
        refine ARun.callRet (putChar_calls env hN ha (by rw [hsz]; omega) (ndig w - 1) (by rw [hsz]; omega) (48 + w)
          (by omega)) rfl ?_
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b75, decide_true,
          Bool.cond_true]
        refine ARun.jump ?_
        simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b82, hn1,
          show 1 - 1 = 0 from rfl]
        have harr : ((List.replicate 1 0#32 ++ S.map (BitVec.ofNat 32)).toArray).setIfInBounds 0
            (BitVec.ofNat 32 (48 + w)) = ((decStr v).map (BitVec.ofNat 32)).toArray := by
          rw [set1, hS, decStr_one (by omega)]; simp
        rw [hn1] at ha
        rw [harr]
        exact ARun.halt

open GenHttp.jdk_internal_util_DecimalDigits in
/-- **`DecimalDigits.uncheckedGetCharsLatin1(v, n, buf)`** of an `int` below 10^9, `n` its number
    of digits, into a new byte array of `n`: its digits; it returns 0. -/
theorem getCharsI_gen (env : Env) {h : Heap} (hN : NumReady h) {a v : Nat} (hv : v < 10 ^ 9)
    (ha : h.get? a = some (.iarr .byte (Array.replicate (ndig v) 0#32))) :
    Calls (GenHttp.Prog env) 5457 «uncheckedGetCharsLatin1_IIAB_I».id
      [.int (BitVec.ofNat 32 v), .int (BitVec.ofNat 32 (ndig v)), .ref (.addr a)] h
      (.returned (some (.int 0#32)) (h.put a (.iarr .byte (((decStr v).map (BitVec.ofNat 32)).toArray)))) := by
  rw [«uncheckedGetCharsLatin1_IIAB_I».calls_iff env _ _ _ h hN.dd]
  simp only [AReaches, «uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b0,
    show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, sle_ofNat' 0 v (by omega) (by omega),
    show decide (0 ≤ v) = true by simp, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b6]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b7, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_IIAB_I».step, «uncheckedGetCharsLatin1_IIAB_I».step_b10]
  refine ARun.jump ?_
  exact getCharsI_loop env hv _ v [] h .top (by simp) hN (by simpa using ha)

open GenHttp.jdk_internal_util_DecimalDigits in
/-- **`DecimalDigits.uncheckedGetCharsLatin1(v, n, buf)`** of a `long` below 10^9 (the loop on
    `long`s does not run), as `getCharsI_gen`. -/
theorem getCharsJ_gen (env : Env) {h : Heap} (hN : NumReady h) {a v : Nat} (hv : v < 10 ^ 9)
    (ha : h.get? a = some (.iarr .byte (Array.replicate (ndig v) 0#32))) :
    Calls (GenHttp.Prog env) 5457 «uncheckedGetCharsLatin1_JIAB_I».id
      [.long (BitVec.ofNat 64 v), .int (BitVec.ofNat 32 (ndig v)), .ref (.addr a)] h
      (.returned (some (.int 0#32)) (h.put a (.iarr .byte (((decStr v).map (BitVec.ofNat 32)).toArray)))) := by
  obtain ⟨-, c2⟩ := lcmp_nonneg v (by omega)
  rw [«uncheckedGetCharsLatin1_JIAB_I».calls_iff env _ _ _ h hN.dd]
  simp only [AReaches, «uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b0, c2, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b8]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b9, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b12]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b15,
    lcmp_min v (by omega), Bool.cond_true]
  refine ARun.jump ?_
  simp only [«uncheckedGetCharsLatin1_JIAB_I».step, «uncheckedGetCharsLatin1_JIAB_I».step_b36, trunc_neg v (by omega)]
  refine ARun.jump ?_
  exact getCharsJ_loop env hv _ _ _ v [] h .top (by simp) hN (by simpa using ha)


/-! ### `toString` and the boxes -/

/-- The bytes of `v`'s digits. -/
def digArr (v : Nat) : Array I32 := ((decStr v).map (BitVec.ofNat 32)).toArray

theorem digArr_size (v : Nat) : (digArr v).size = ndig v := by simp [digArr]

theorem digArr_bytes (v : Nat) : ByteVals (digArr v) ∧ lineFrom (digArr v) 0 (digArr v).size = decStr v := by
  have hc := decStr_chars v
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [digArr, List.toList_toArray, List.mem_map] at hx
    obtain ⟨c, hcm, rfl⟩ := hx
    exact sx_small ⟨c, by have := hc c hcm; omega⟩
  · apply List.ext_getElem
    · simp [lineFrom, digArr]
    · intro i h1 h2
      simp only [lineFrom, List.getElem_map, List.getElem_range, ubyte, Nat.zero_add, digArr]
      have hi : i < (decStr v).length := h2
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi]
      simp only [Option.map_some, Option.getD_some, BitVec.toNat_ofNat]
      have := hc _ (List.getElem_mem hi)
      omega

/-- The heap after `toString` of `v`: its digits at `h.size`, the string at `h.size + 1`. -/
def numHeapG (h : Heap) (v : Nat) : Heap :=
  let H2 := h.alloc (.iarr .byte (digArr v))
  ((H2.alloc (.obj 1 Specs.HttpCaps.strF)).put (h.size + 1) (.obj 1 (Specs.HttpCaps.strF.setIfInBounds 0 (.ref (.addr h.size))))).put
    (h.size + 1) (.obj 1 ((Specs.HttpCaps.strF.setIfInBounds 0 (.ref (.addr h.size))).setIfInBounds 1 (.int 0#32)))

theorem numHeapG_facts (h : Heap) {v : Nat} (hv : v < 10 ^ 9) :
    StrFields (numHeapG h v) (h.size + 1) h.size 0#32 (digArr v) ∧ Frame h (numHeapG h v) h.size ∧
      (numHeapG h v).size = h.size + 2 := by
  have hn9 : ndig v ≤ 9 := ndig_le (by omega) hv
  refine ⟨⟨⟨_, get?_put_self (by simp [size_put, size_alloc]), by simp [Specs.HttpCaps.strF], by simp [Specs.HttpCaps.strF]⟩,
    ?_, Or.inl rfl, by rw [digArr_size]; omega, fun e => absurd e (by decide)⟩,
    ⟨rfl, rfl, fun x hx => ?_, by simp only [numHeapG, size_put, size_alloc]; omega, rfl, rfl⟩,
    by simp [numHeapG, size_put, size_alloc]⟩
  · simp only [numHeapG]
    rw [get?_put_ne (by omega), get?_put_ne (by omega), get?_alloc_lt (by simp [size_alloc])]
    exact get?_alloc_self _ _
  · simp only [numHeapG]
    rw [get?_put_ne (by omega), get?_put_ne (by omega), get?_alloc_lt (by simp [size_alloc]; omega), get?_alloc_lt hx]

theorem toNat_ndig {v : Nat} (hv : v < 10 ^ 9) : BitVec.toNat (BitVec.ofNat 32 (ndig v)) = ndig v := by
  have : ndig v ≤ 9 := ndig_le (by omega) hv
  simp [BitVec.toNat_ofNat]; omega

theorem slt_ndig {v : Nat} (hv : v < 10 ^ 9) : BitVec.slt (BitVec.ofNat 32 (ndig v)) 0#32 = false := by
  have : ndig v ≤ 9 := ndig_le (by omega) hv
  rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, slt_ofNat _ _ (by omega) (by omega)]; simp

/-- **`Long.toString(v)`** of `v` below 10^9: a new `LATIN1` string of its digits. -/
theorem longToString_gen (env : Env) {h : Heap} (hr : StringReady h) (hN : NumReady h) (hL : h.started 2248 = true)
    {v : Nat} (hv : v < 10 ^ 9) :
    Calls (GenHttp.Prog env) 2248 GenHttp.java_lang_Long.«toString_J_Ljava_lang_String».id [.long (BitVec.ofNat 64 v)] h
      (.returned (some (.ref (.addr (h.size + 1)))) (numHeapG h v)) := by
  obtain ⟨vs, hvs, hv1⟩ := hr.string
  rw [GenHttp.java_lang_Long.«toString_J_Ljava_lang_String».calls_iff env _ h hL]
  simp only [AReaches, GenHttp.java_lang_Long.«toString_J_Ljava_lang_String».step, GenHttp.java_lang_Long.«toString_J_Ljava_lang_String».step_b0]
  refine ARun.callRet (stringSizeJ_gen env hN.dd hv) rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr.started1) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hv1, RetTy.proj, show decide ((1#32 : I32) = 0#32) = false by decide,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Long.«toString_J_Ljava_lang_String».step, GenHttp.java_lang_Long.«toString_J_Ljava_lang_String».step_b5,
    slt_ndig hv, Bool.cond_false, toNat_ndig hv]
  have g1 : Grown h (h.alloc (.iarr .byte (Array.replicate (ndig v) 0#32))) :=
    ⟨rfl, rfl, fun x hx => get?_alloc_lt hx, by simp [size_alloc], rfl⟩
  refine ARun.callRet (getCharsJ_gen env (hN.keep g1) hv (get?_alloc_self _ _)) rfl ?_
  rw [alloc_put_self]
  refine ARun.initOk (init_of ⟨_, rfl⟩ ((started_of (h := h) rfl rfl 1).trans hr.started1)) ?_
  rw [show (GenHttp.Prog env).fieldsOf 1 = Specs.HttpCaps.strF by kernel_rfl]
  refine ARun.callRet (Specs.HttpCaps.strNew_runs env (get?_alloc_self _ _)) rfl ?_
  simp only [size_alloc]
  exact ARun.halt

/-- **`Integer.toString(v)`** of `v` below 10^9: a new `LATIN1` string of its digits. -/
theorem intToString_gen (env : Env) {h : Heap} (hr : StringReady h) (hN : NumReady h) (hI : h.started 2240 = true)
    {v : Nat} (hv : v < 10 ^ 9) :
    Calls (GenHttp.Prog env) 2240 GenHttp.java_lang_Integer.«toString_I_Ljava_lang_String».id [.int (BitVec.ofNat 32 v)] h
      (.returned (some (.ref (.addr (h.size + 1)))) (numHeapG h v)) := by
  obtain ⟨vs, hvs, hv1⟩ := hr.string
  rw [GenHttp.java_lang_Integer.«toString_I_Ljava_lang_String».calls_iff env _ h hI]
  simp only [AReaches, GenHttp.java_lang_Integer.«toString_I_Ljava_lang_String».step, GenHttp.java_lang_Integer.«toString_I_Ljava_lang_String».step_b0]
  refine ARun.callRet (stringSizeI_gen env hN.dd hv) rfl ?_
  refine ARun.initOk (init_of ⟨_, rfl⟩ hr.started1) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hv1, RetTy.proj, show decide ((1#32 : I32) = 0#32) = false by decide,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Integer.«toString_I_Ljava_lang_String».step, GenHttp.java_lang_Integer.«toString_I_Ljava_lang_String».step_b5,
    slt_ndig hv, Bool.cond_false, toNat_ndig hv]
  have g1 : Grown h (h.alloc (.iarr .byte (Array.replicate (ndig v) 0#32))) :=
    ⟨rfl, rfl, fun x hx => get?_alloc_lt hx, by simp [size_alloc], rfl⟩
  refine ARun.callRet (getCharsI_gen env (hN.keep g1) hv (get?_alloc_self _ _)) rfl ?_
  rw [alloc_put_self]
  refine ARun.initOk (init_of ⟨_, rfl⟩ ((started_of (h := h) rfl rfl 1).trans hr.started1)) ?_
  rw [show (GenHttp.Prog env).fieldsOf 1 = Specs.HttpCaps.strF by kernel_rfl]
  refine ARun.callRet (Specs.HttpCaps.strNew_runs env (get?_alloc_self _ _)) rfl ?_
  simp only [size_alloc]
  exact ARun.halt

theorem lcmp_above (a : Nat) (b : I64) (ha : a < 2 ^ 63) (hb : b.toInt < a) : lcmpVal (BitVec.ofNat 64 a) b = 1#32 := by
  have e1 : BitVec.slt (BitVec.ofNat 64 a) b = false := by
    simp only [BitVec.slt, toInt64_small ha]; simp <;> omega
  have e2 : decide (BitVec.ofNat 64 a = b) = false := by
    simp only [decide_eq_false_iff_not]; intro e; rw [← e, toInt64_small ha] at hb; omega
  simp only [lcmpVal, e1, e2, Bool.cond_false]

/-- **`Long.valueOf(v)`** of `v` from 128 to below 2^31 (no cached box): a new `Long` at the heap's end. -/
theorem longValueOf_gen (env : Env) {h : Heap} (hL : h.started 2248 = true) {v : Nat} (h1 : 128 ≤ v) (h2 : v < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2248 GenHttp.java_lang_Long.«valueOf».id [.long (BitVec.ofNat 64 v)] h
      (.returned (some (.ref (.addr h.size))) (h.alloc (.obj 2248 #[.long (BitVec.ofNat 64 v)]))) := by
  have e1 := lcmp_above v (-128#64) (by omega) (by rw [show (-128#64 : I64).toInt = -128 by decide]; omega)
  have e2 := lcmp_above v 127#64 (by omega) (by rw [show (127#64 : I64).toInt = 127 by decide]; omega)
  rw [GenHttp.java_lang_Long.«valueOf».calls_iff env _ h hL]
  simp only [AReaches, GenHttp.java_lang_Long.«valueOf».step, GenHttp.java_lang_Long.«valueOf».step_b0, e1, show BitVec.slt (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Long.«valueOf».step, GenHttp.java_lang_Long.«valueOf».step_b6, e2, show BitVec.slt (0#32 : I32) 1#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Long.«valueOf».step, GenHttp.java_lang_Long.«valueOf».step_b17]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hL) ?_
  rw [show (GenHttp.Prog env).fieldsOf 2248 = #[.long 0#64] by kernel_rfl]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_Long.«new».at_prog env) rfl ((GenHttp.java_lang_Long.«new».correct _ _ _ _ _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Long.«new».step, GenHttp.java_lang_Long.«new».step_b0]
  refine ARun.callRet (numberInit_runs env _ _) rfl ?_
  simp only [Heap.withObj, get?_alloc_self, alloc_put_self]
  exact ARun.halt

/-- **`Integer.valueOf(v)`** of `v` from 128 to below 2^31, `IntegerCache.high` 127: a new
    `Integer` at the heap's end. -/
theorem intValueOf_gen (env : Env) {h : Heap} (hI : h.started 2240 = true)
    (hC : ∃ cs, h.staticsOf? 2241 = some cs ∧ cs[1]? = some (.int 127#32))
    {v : Nat} (h1 : 128 ≤ v) (h2 : v < 2 ^ 31) :
    Calls (GenHttp.Prog env) 2240 GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».id [.int (BitVec.ofNat 32 v)] h
      (.returned (some (.ref (.addr h.size))) (h.alloc (.obj 2240 #[.int (BitVec.ofNat 32 v)]))) := by
  obtain ⟨cs, hcs, hc1⟩ := hC
  have e3 : BitVec.slt (BitVec.ofNat 32 v) (-128#32) = false := by
    simp only [BitVec.slt, toInt_ofNat_small h2, show (-128#32 : I32).toInt = -128 by decide]; simp <;> omega
  have e4 : BitVec.slt 127#32 (BitVec.ofNat 32 v) = true := by
    simp only [BitVec.slt, toInt_ofNat_small h2, show (127#32 : I32).toInt = 127 by decide]; simp <;> omega
  rw [GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».calls_iff env _ h hI]
  simp only [AReaches, GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».step, GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».step_b0, e3, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».step, GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».step_b3]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hc1, RetTy.proj, e4, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».step, GenHttp.java_lang_Integer.«valueOf_I_Ljava_lang_Integer».step_b12]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hI) ?_
  rw [show (GenHttp.Prog env).fieldsOf 2240 = #[.int 0#32] by kernel_rfl]
  refine ARun.callRet (rv := none) ?_ rfl ARun.halt
  refine runs_special (GenHttp.java_lang_Integer.«new».at_prog env) rfl ((GenHttp.java_lang_Integer.«new».correct _ _ _ _ _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Integer.«new».step, GenHttp.java_lang_Integer.«new».step_b0]
  refine ARun.callRet (numberInit_runs env _ _) rfl ?_
  simp only [Heap.withObj, get?_alloc_self, alloc_put_self]
  exact ARun.halt

/-- A `Long` below 10^9: its `toString()` in every heap that keeps it gives a new string of its
    digits (in the form `stringFormatTwoGen` takes). -/
theorem longTSg (env : Env) {h : Heap} {a : Nat} (hr : BoxReady h) {v : Nat} (hv : v < 10 ^ 9)
    (ha : h.get? a = some (.obj 2248 #[.long (BitVec.ofNat 64 v)])) :
    ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = decStr v := by
  intro G e1 e2 hk
  have hrG := hr.keep e1 e2 hk
  have haG : G.get? a = some (.obj 2248 #[.long (BitVec.ofNat 64 v)]) := by rw [hk a (get?_lt ha)]; exact ha
  obtain ⟨hsf, hfr, -⟩ := numHeapG_facts G hv
  refine ⟨numHeapG G v, G.size + 1, G.size, digArr v, ?_, hfr, hsf, digArr_bytes v⟩
  refine runs_virtual_of_select haG (show (GenHttp.Prog env).select 2248 9337 = some GenHttp.java_lang_Long.«toString__Ljava_lang_String».id by kernel_rfl)
    (GenHttp.java_lang_Long.«toString__Ljava_lang_String».at_prog env) rfl ((GenHttp.java_lang_Long.«toString__Ljava_lang_String».correct _ _ _ _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Long.«toString__Ljava_lang_String».step, GenHttp.java_lang_Long.«toString__Ljava_lang_String».step_b0, Heap.withField, Heap.withObj, haG, RetTy.proj]
  simp only [show (#[Value.long (BitVec.ofNat 64 v)] : Array Value)[0]? = some (.long (BitVec.ofNat 64 v)) from rfl]
  refine ARun.callRet (longToString_gen env hrG.str hrG.num hrG.long hv) rfl ?_
  exact ARun.halt

/-- An `Integer` below 10^9: as `longTSg`. -/
theorem intTSg (env : Env) {h : Heap} {a : Nat} (hr : BoxReady h) {v : Nat} (hv : v < 10 ^ 9)
    (ha : h.get? a = some (.obj 2240 #[.int (BitVec.ofNat 32 v)])) :
    ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = decStr v := by
  intro G e1 e2 hk
  have hrG := hr.keep e1 e2 hk
  have haG : G.get? a = some (.obj 2240 #[.int (BitVec.ofNat 32 v)]) := by rw [hk a (get?_lt ha)]; exact ha
  obtain ⟨hsf, hfr, -⟩ := numHeapG_facts G hv
  refine ⟨numHeapG G v, G.size + 1, G.size, digArr v, ?_, hfr, hsf, digArr_bytes v⟩
  refine runs_virtual_of_select haG (show (GenHttp.Prog env).select 2240 9337 = some GenHttp.java_lang_Integer.«toString__Ljava_lang_String».id by kernel_rfl)
    (GenHttp.java_lang_Integer.«toString__Ljava_lang_String».at_prog env) rfl ((GenHttp.java_lang_Integer.«toString__Ljava_lang_String».correct _ _ _ _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Integer.«toString__Ljava_lang_String».step, GenHttp.java_lang_Integer.«toString__Ljava_lang_String».step_b0, Heap.withField, Heap.withObj, haG, RetTy.proj]
  simp only [show (#[Value.int (BitVec.ofNat 32 v)] : Array Value)[0]? = some (.int (BitVec.ofNat 32 v)) from rfl]
  refine ARun.callRet (intToString_gen env hrG.str hrG.num hrG.int hv) rfl ?_
  exact ARun.halt

end Specs.HttpNumGen
