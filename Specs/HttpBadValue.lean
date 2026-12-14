/-
  Specs/HttpBadValue.lean — `parse(input)` on a header field whose value has a character it may
  not have (issue #16).

  NOT trusted.  `addHeaderFromString(line)` cuts the value after the first `:` and trims it; when
  `Utils.isValidValue(value)` is false (a control character, or DEL), it throws
  `protocolException("Invalid header value \"%s: %s\"", name, value)`.  From
  Specs/HttpHeaderField.lean (the value's loop), Specs/HttpHeaderAdd.lean (the line's steps) and
  Specs/HttpTwoArg.lean (the exception with two arguments).
-/
import Specs.HttpTwoArg

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpBadValue

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps Specs.HttpLong Specs.HttpBadStatus Specs.HttpBadName Specs.HttpChar
  Specs.HttpTwoArg

/-- `Utils.fieldvchar` (static 31) is false at the character `c`. -/
def VcharNot (h : Heap) (c : Nat) : Prop :=
  ∃ us t T, h.staticsOf? 12763 = some us ∧ us[31]? = some (.ref (.addr t)) ∧ h.get? t = some (.iarr .bool T) ∧
    T.getD c 0#32 = 0#32

open GenHttp.jdk_internal_net_http_common_Utils in
theorem value_loop_bad (env : Env) {h : Heap} {a va t j : Nat} {data : Array I32} {us : Array Value} {T : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data)
    (hsU : h.staticsOf? 12763 = some us) (hus : us[31]? = some (.ref (.addr t))) (ht : h.get? t = some (.iarr .bool T))
    (hT : T.size = 256) (hTc : ∀ c, 33 ≤ c → c < 256 → c ≠ 127 → T.getD c 0#32 ≠ 0#32) (hj : j < data.size)
    (hgood : ∀ i < j, ∀ c, (fieldUnits 0#32 data)[i]? = some c → vchar c)
    (hbad : ∀ c, (fieldUnits 0#32 data)[j]? = some c → c ≠ 32 ∧ c ≠ 9 ∧ T.getD c 0#32 = 0#32) :
    ∀ k i (l2 : Value), i + k = j →
      AReaches (GenHttp.Prog env) («isValidValue».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 i) l2) h
        (.returned (some (.int (0#32 &&& 1#32))) h) := by
  have hs := hf.small
  have hlenU : (fieldUnits 0#32 data).length = data.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  have hlen := length_runs (strProg_http env) hr hf
  rw [hlenU] at hlen
  intro k
  induction k with
  | zero =>
    intro i l2 hi
    simp only [Nat.add_zero] at hi
    subst hi
    obtain ⟨c, hc, hca⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    obtain ⟨h32, h9, h0⟩ := hbad c hc
    simp only [AReaches, «isValidValue».step, «isValidValue».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega), show decide (data.size ≤ i) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b6]
    refine ARun.callRet hca rfl ?_
    simp only [show (255#32 : I32) = BitVec.ofNat 32 255 from rfl, Specs.JDKBuffer.sle_ofNat' c 255 (by omega) (by omega),
      show decide (c ≤ 255) = true by simp; omega, Bool.cond_true]
    refine ARun.jump ?_
    have e32 := ofNat_ne_of_lt hc256 (by decide : 32 < 256) h32
    have e9 := ofNat_ne_of_lt hc256 (by decide : 9 < 256) h9
    simp only [«isValidValue».step, «isValidValue».step_b15, show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b18, show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b22]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
    have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
      simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
    have hget : T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32 := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; exact h0
    simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
      hin, hget, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b26]
    exact ARun.halt
  | succ k ih =>
    intro i l2 hi
    have hjn : i < data.size := by omega
    obtain ⟨c, hc, hca⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    have hv := hgood i (by omega) c hc
    simp only [AReaches, «isValidValue».step, «isValidValue».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega), show decide (data.size ≤ i) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidValue».step, «isValidValue».step_b6]
    refine ARun.callRet hca rfl ?_
    simp only [show (255#32 : I32) = BitVec.ofNat 32 255 from rfl, Specs.JDKBuffer.sle_ofNat' c 255 (by omega) (by omega),
      show decide (c ≤ 255) = true by simp; omega, Bool.cond_true]
    refine ARun.jump ?_
    have hnext : ARun (GenHttp.Prog env) («isValidValue».step (GenHttp.Prog env))
        («isValidValue».step (GenHttp.Prog env) (.b2 (.addr a) (BitVec.ofNat 32 i + 1#32) (.int (BitVec.ofNat 32 c))) h)
        (.returned (some (.int (0#32 &&& 1#32))) h) := by
      rw [Specs.JDKBuffer.ofNat_add]; exact ih (i + 1) _ (by omega)
    simp only [«isValidValue».step, «isValidValue».step_b15]
    by_cases h32 : c = 32
    · subst h32
      simp only [show decide (BitVec.ofNat 32 32 = 32#32) = true by decide, Bool.cond_true]
      refine ARun.jump ?_
      simp only [«isValidValue».step, «isValidValue».step_b28]
      exact ARun.jump hnext
    · have e32 := ofNat_ne_of_lt hc256 (by decide : 32 < 256) h32
      simp only [show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32, Bool.cond_false]
      refine ARun.jump ?_
      simp only [«isValidValue».step, «isValidValue».step_b18]
      by_cases h9 : c = 9
      · subst h9
        simp only [show decide (BitVec.ofNat 32 9 = 9#32) = true by decide, Bool.not_true, Bool.cond_false]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b21]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b28]
        exact ARun.jump hnext
      · have e9 := ofNat_ne_of_lt hc256 (by decide : 9 < 256) h9
        have hvis : 33 ≤ c ∧ c ≠ 127 := by
          rcases hv with e | e | e
          · exact absurd e h32
          · exact absurd e h9
          · exact e
        simp only [show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b22]
        refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
        have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
          simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
        have hget : (T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32) = False := by
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
          simpa using hTc c hvis.1 hc256 hvis.2
        simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
          hin, hget, decide_false, Bool.not_false]
        refine ARun.jump ?_
        simp only [«isValidValue».step, «isValidValue».step_b28]
        exact ARun.jump hnext


open GenHttp.jdk_internal_net_http_common_Utils in
/-- **`Utils.isValidValue(value)`** of a `LATIN1` string with a character that is neither a space,
    a tab, nor marked in `Utils.fieldvchar` (at `j`; the ones before it are spaces, tabs or
    visible): false. -/
theorem isValidValue_bad (env : Env) {h : Heap} {a va j : Nat} {data : Array I32}
    (hr : StringReady h) (hT : VcharTable h) (hN : VcharNot h (ubyte data j)) (hf : StrFields h a va 0#32 data)
    (hj : j < data.size) (hgood : ∀ i < j, vchar (ubyte data i)) (h32 : ubyte data j ≠ 32) (h9 : ubyte data j ≠ 9) :
    Calls (GenHttp.Prog env) 12763 «isValidValue».id [.ref (.addr a)] h (.returned (some (.int (0#32 &&& 1#32))) h) := by
  obtain ⟨us, t, T, hsU, hus, ht, hT256, hTc⟩ := hT
  obtain ⟨us', t', T', hsU', hus', ht', hT0⟩ := hN
  rw [hsU] at hsU'; cases hsU'; rw [hus] at hus'; cases hus'; rw [ht] at ht'; cases ht'
  have hunit : ∀ i, i < data.size → (fieldUnits 0#32 data)[i]? = some (ubyte data i) := by
    intro i hi
    simp only [fieldUnits, decide_true, Bool.cond_true, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hi, Option.map_some, ubyte, Array.getD, hi, dite_true]
    rfl
  rw [«isValidValue».calls_iff env _ h (by simp [Heap.started, hsU])]
  simp only [AReaches, «isValidValue».step, «isValidValue».step_b0]
  refine ARun.jump (value_loop_bad env hr hf hsU hus ht hT256 hTc hj ?_ ?_ j 0 .top (by omega))
  · intro i hi c hc; rw [hunit i (by omega)] at hc; cases hc; exact hgood i hi
  · intro c hc; rw [hunit j hj] at hc; cases hc; exact ⟨h32, h9, hT0⟩

end Specs.HttpBadValue
