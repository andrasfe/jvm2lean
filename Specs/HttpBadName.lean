/-
  Specs/HttpBadName.lean — `parse(input)` on a header field whose name is not a token (issue #16).

  NOT trusted.  `addHeaderFromString(line)` cuts the name before the first `:`; when
  `Utils.isValidName(name)` is false (a character that is not a `tchar`), it throws
  `protocolException("Invalid header name \"%s\"", name)`.  From Specs/HttpHeaderField.lean (the
  name's loop), Specs/HttpHeaderAdd.lean (the line's first steps) and Specs/HttpProto.lean (the
  exception).
-/
import Specs.HttpBadStatus

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpBadName

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpBadStatus

/-- `Utils.tchar` (static 30) is false at the character `c`. -/
def TcharNot (h : Heap) (c : Nat) : Prop :=
  ∃ us t T, h.staticsOf? 12763 = some us ∧ us[30]? = some (.ref (.addr t)) ∧ h.get? t = some (.iarr .bool T) ∧
    T.getD c 0#32 = 0#32

open GenHttp.jdk_internal_net_http_common_Utils in
theorem name_loop_bad (env : Env) {h : Heap} {a va t j : Nat} {data : Array I32} {us : Array Value} {T : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data)
    (hsU : h.staticsOf? 12763 = some us) (hus : us[30]? = some (.ref (.addr t))) (ht : h.get? t = some (.iarr .bool T))
    (hT : T.size = 256) (hj : j < data.size)
    (hgood : ∀ i < j, ∀ c, (fieldUnits 0#32 data)[i]? = some c → T.getD c 0#32 ≠ 0#32)
    (hbad : ∀ c, (fieldUnits 0#32 data)[j]? = some c → T.getD c 0#32 = 0#32) :
    ∀ k i (l2 : Value), i + k = j →
      AReaches (GenHttp.Prog env) («isValidName».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 i) l2) h
        (.returned (some (.int (0#32 &&& 1#32))) h) := by
  have hs := hf.small
  have hlenU : (fieldUnits 0#32 data).length = data.size := by rw [fieldUnits_length (Or.inl rfl)]; rfl
  have hlen := length_runs (strProg_http env) hr hf
  rw [hlenU] at hlen
  have step : ∀ i (l2 : Value), i < data.size → ∀ c, (fieldUnits 0#32 data)[i]? = some c →
      ∀ o, ARun (GenHttp.Prog env) («isValidName».step (GenHttp.Prog env))
        (Heap.withStatic h 12763 30 RetTy.ref (fun o => AStep.halt o) (fun x2' =>
          Heap.withIArr h x2' isByteKind
            (AStep.sys SysExn.nullPointer SysMsg.none h 1 (fun e6' h7' => AStep.halt (Outcome.threw e6' h7')))
            (fun o => AStep.halt o)
            (fun _ _ d5' =>
              bif inBounds (BitVec.ofNat 32 c) (Array.size d5') then
                bif !decide ((Array.getD d5' (BitVec.toNat (BitVec.ofNat 32 c)) 0#32) = 0#32) then
                  AStep.jump («isValidName».St.b19 (.addr a) (BitVec.ofNat 32 i) (BitVec.ofNat 32 c)) h
                else
                  AStep.jump («isValidName».St.b17 (.addr a) (BitVec.ofNat 32 i) (BitVec.ofNat 32 c)) h
              else
                AStep.sys SysExn.arrayIndex (aioobeMsg (BitVec.ofNat 32 c) (Array.size d5')) h 1 (fun e8' h9' =>
                  AStep.halt (Outcome.threw e8' h9'))))) o →
      AReaches (GenHttp.Prog env) («isValidName».step (GenHttp.Prog env)) (.b2 (.addr a) (BitVec.ofNat 32 i) l2) h o := by
    intro i l2 hi c hc o hk
    obtain ⟨c', hc', hca⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    rw [hc] at hc'; cases hc'
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    simp only [AReaches, «isValidName».step, «isValidName».step_b2]
    refine ARun.callRet hlen rfl ?_
    simp only [Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega), show decide (data.size ≤ i) = false by simp; omega,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b6]
    refine ARun.callRet hca rfl ?_
    have hslt : BitVec.slt 255#32 (BitVec.ofNat 32 c) = false := by
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp; omega
    simp only [hslt, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b13]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsU])) ?_
    exact hk
  intro k
  induction k with
  | zero =>
    intro i l2 hi
    simp only [Nat.add_zero] at hi
    subst hi
    obtain ⟨c, hc, -⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    refine step i l2 hj c hc _ ?_
    have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
      simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
    have hget : T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32 := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; exact hbad c hc
    simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
      hin, hget, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b17]
    exact ARun.halt
  | succ k ih =>
    intro i l2 hi
    obtain ⟨c, hc, -⟩ := charAt_runs (strProg_http env) hr hf i (by omega)
    have hcm : c ∈ fieldUnits 0#32 data := List.mem_of_getElem? hc
    have hc256 : c < 256 := by
      simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hcm
      obtain ⟨b, -, rfl⟩ := hcm; exact Nat.mod_lt _ (by decide)
    refine step i l2 (by omega) c hc _ ?_
    have hin : inBounds (BitVec.ofNat 32 c) T.size = true := by
      simp only [inBounds, hT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp [BitVec.toNat_ofNat]; omega
    have hget : (T.getD (BitVec.ofNat 32 c).toNat 0#32 = 0#32) = False := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]; simpa using hgood i (by omega) c hc
    simp only [Heap.withStatic, Heap.withStatics, hsU, hus, RetTy.proj, Heap.withIArr, ht, isByteKind, Bool.cond_true,
      hin, hget, decide_false, Bool.not_false]
    refine ARun.jump ?_
    simp only [«isValidName».step, «isValidName».step_b19, Specs.JDKBuffer.ofNat_add]
    exact ARun.jump (ih (i + 1) _ (by omega))

open GenHttp.jdk_internal_net_http_common_Utils in
/-- **`Utils.isValidName(name)`** of a `LATIN1` string with a character that is not a `tchar`
    (at `j`; the ones before it are): false. -/
theorem isValidName_bad (env : Env) {h : Heap} {a va j : Nat} {data : Array I32}
    (hr : StringReady h) (hT : TcharTable h) (hN : TcharNot h (ubyte data j)) (hf : StrFields h a va 0#32 data)
    (hj : j < data.size) (hgood : ∀ i < j, ubyte data i ∈ tchars) :
    Calls (GenHttp.Prog env) 12763 «isValidName».id [.ref (.addr a)] h (.returned (some (.int (0#32 &&& 1#32))) h) := by
  obtain ⟨us, t, T, hsU, hus, ht, hT256, hTc⟩ := hT
  obtain ⟨us', t', T', hsU', hus', ht', hT0⟩ := hN
  rw [hsU] at hsU'; cases hsU'; rw [hus] at hus'; cases hus'; rw [ht] at ht'; cases ht'
  have hunit : ∀ i, i < data.size → (fieldUnits 0#32 data)[i]? = some (ubyte data i) := by
    intro i hi
    simp only [fieldUnits, decide_true, Bool.cond_true, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hi, Option.map_some, ubyte, Array.getD, hi, dite_true]
    rfl
  rw [«isValidName».calls_iff env _ h (by simp [Heap.started, hsU])]
  simp only [AReaches, «isValidName».step, «isValidName».step_b0]
  refine ARun.jump (name_loop_bad env hr hf hsU hus ht hT256 hj ?_ ?_ j 0 .top (by omega))
  · intro i hi c hc; rw [hunit i (by omega)] at hc; cases hc; exact hTc _ (hgood i hi)
  · intro c hc; rw [hunit j hj] at hc; cases hc; exact hT0

end Specs.HttpBadName
