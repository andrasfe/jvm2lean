/-
  Specs for `com.thealgorithms.strings.AlternativeStringArrange.arrange(String, String)` — a proof
  about user code that builds a string: `new StringBuilder()`, then in a loop `charAt(i)` of each
  string and `append(char)`, then `toString()`, each by the lemmas of `Specs/JDKString.lean` and
  `Specs/JDKStringBuilder.lean`.  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.JDKStringBuilder
import Gen.Facts.com_thealgorithms_strings_AlternativeStringArrange

open JVM Gen SpecLib Specs.JDKString

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.AlternativeStringArrange

open Gen.com_thealgorithms_strings_AlternativeStringArrange

/-- A frame for objects below `n` is one for objects below any `m ≤ n`. -/
theorem Frame.weaken {h h' : Heap} {n m : Nat} (fr : Frame h h' n) (hm : m ≤ n) : Frame h h' m :=
  ⟨fr.statics, fr.done, fun a ha => fr.below a (by omega), fr.grows, fr.strings, fr.mirrors⟩

/-- The characters of `as` and `bs` taken in turn: `a0 b0 a1 b1 …` (as far as both go). -/
def alternate (as bs : List Nat) : List Nat := (as.zip bs).flatMap fun p => [p.1, p.2]

theorem alternate_take_succ (as bs : List Nat) (i : Nat) (ha : i < as.length) (hb : i < bs.length) :
    alternate (as.take (i + 1)) (bs.take (i + 1)) = alternate (as.take i) (bs.take i) ++ [as[i], bs[i]] := by
  unfold alternate
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  rw [List.zip_append (by simp; omega)]
  simp [List.flatMap_append]

theorem alternate_take_length (as bs : List Nat) (i : Nat) (ha : i ≤ as.length) (hb : i ≤ bs.length) :
    (alternate (as.take i) (bs.take i)).length = 2 * i := by
  induction i with
  | zero => simp [alternate]
  | succ k ih =>
    rw [alternate_take_succ as bs k (by omega) (by omega), List.length_append, ih (by omega) (by omega)]
    simp; omega

theorem sle_self (x : I32) : BitVec.sle x x = true := by simp [BitVec.sle_eq_decide]

theorem latin1_lt {data : Array I32} {c : Nat} (hc : c ∈ fieldUnits 0#32 data) : c < 256 := by
  simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hc
  obtain ⟨b, _, rfl⟩ := hc
  exact Nat.mod_lt _ (by decide)

/-- **The loop** (blocks `b25`, `b28`): with the characters of the first `i` positions of both
    strings in the builder, it ends (by `b42`, `b52`) at `b61` with the characters of all `L`
    positions, the builder and its array the only objects changed. -/
theorem loop (env : Env) {h : Heap} (hr : SBReady h) {f s vf vs : Nat} {df ds : Array I32}
    (hf : StrFields h f vf 0#32 df) (hs : StrFields h s vs 0#32 ds)
    (hfs : f < h.size) (hss : s < h.size) (hvf : vf < h.size) (hvs : vs < h.size)
    (L : Nat) (hL1 : (fieldUnits 0#32 df).length = L) (hL2 : (fieldUnits 0#32 ds).length = L) (hL7 : L ≤ 7) :
    ∀ (k i : Nat) (H : Heap), i + k = L → SB H h.size (h.size + 1) (alternate ((fieldUnits 0#32 df).take i) ((fieldUnits 0#32 ds).take i)) →
      Frame h H h.size → H.size = h.size + 2 →
      ∃ H', SB H' h.size (h.size + 1) (alternate (fieldUnits 0#32 df) (fieldUnits 0#32 ds)) ∧ Frame h H' h.size ∧
        H'.size = h.size + 2 ∧
        ∀ o, AReaches (Prog env) («arrange».step (Prog env))
            (.b61 (.addr f) (.addr s) (.addr h.size) (BitVec.ofNat 32 L) (BitVec.ofNat 32 L) (BitVec.ofNat 32 L) (BitVec.ofNat 32 L)) H' o →
          AReaches (Prog env) («arrange».step (Prog env))
            (.b25 (.addr f) (.addr s) (.addr h.size) (BitVec.ofNat 32 L) (BitVec.ofNat 32 L) (BitVec.ofNat 32 L) (BitVec.ofNat 32 i)) H o := by
  intro k
  induction k with
  | zero =>
    intro i H hik hsb fr hsz
    have hi : i = L := by omega
    subst hi
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hsb
    refine ⟨H, hsb, fr, hsz, fun o ho => ?_⟩
    simp only [AReaches, «arrange».step, «arrange».step_b25, sle_self, Bool.cond_true] at ho ⊢
    refine ARun.jump ?_
    simp only [«arrange».step, «arrange».step_b42, sle_self, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«arrange».step, «arrange».step_b52, sle_self, Bool.cond_true]
    exact ARun.jump ho
  | succ k ih =>
    intro i H hik hsb fr hsz
    have hrH := hr.of_statics fr.statics fr.done
    have hi1 : i < (fieldUnits 0#32 df).length := by omega
    have hi2 : i < (fieldUnits 0#32 ds).length := by omega
    have hcl : (alternate ((fieldUnits 0#32 df).take i) ((fieldUnits 0#32 ds).take i)).length = 2 * i :=
      alternate_take_length _ _ i (by omega) (by omega)
    -- the first string's character
    obtain ⟨c1, hc1, hr1⟩ := charAt_runs (strProg_gen env) hrH.str (hf.frame fr hfs hvf) i hi1
    have hc1m : c1 < 256 := latin1_lt (List.mem_of_getElem? hc1)
    obtain ⟨H1, hap1, hsb1, fr1, hsz1, -⟩ := sb_append (sbProg_gen env) hrH hsb c1 hc1m (by omega)
    have fr1' : Frame h H1 h.size := fr.trans (by simpa using fr1)
    have hrH1 := hr.of_statics fr1'.statics fr1'.done
    -- the second string's character
    obtain ⟨c2, hc2, hr2⟩ := charAt_runs (strProg_gen env) hrH1.str (hs.frame fr1' hss hvs) i hi2
    have hc2m : c2 < 256 := latin1_lt (List.mem_of_getElem? hc2)
    obtain ⟨H2, hap2, hsb2, fr2, hsz2, -⟩ := sb_append (sbProg_gen env) hrH1 hsb1 c2 hc2m (by simp; omega)
    have fr2' : Frame h H2 h.size := fr1'.trans (by simpa using fr2)
    have hnext : alternate ((fieldUnits 0#32 df).take i) ((fieldUnits 0#32 ds).take i) ++ [c1] ++ [c2] =
        alternate ((fieldUnits 0#32 df).take (i + 1)) ((fieldUnits 0#32 ds).take (i + 1)) := by
      rw [alternate_take_succ _ _ i hi1 hi2]
      rw [List.getElem?_eq_getElem hi1] at hc1; rw [List.getElem?_eq_getElem hi2] at hc2
      cases hc1; cases hc2; simp
    rw [hnext] at hsb2
    obtain ⟨H', hsb', fr', hsz', hcont⟩ := ih (i + 1) H2 (by omega) hsb2 fr2' (by omega)
    refine ⟨H', hsb', fr', hsz', fun o ho => ?_⟩
    have hlt : BitVec.sle (BitVec.ofNat 32 L) (BitVec.ofNat 32 i) = false := by
      simp [BitVec.sle_eq_decide, toInt_ofNat_small (show L < 2 ^ 31 by omega), toInt_ofNat_small (show i < 2 ^ 31 by omega)]
      omega
    simp only [AReaches, «arrange».step, «arrange».step_b25, hlt, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«arrange».step, «arrange».step_b28]
    refine ARun.callRet hr1 rfl ?_
    refine ARun.callRet hap1 rfl ?_
    refine ARun.callRet hr2 rfl ?_
    refine ARun.callRet hap2 rfl ?_
    have hsucc : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    rw [hsucc]
    exact ARun.jump (hcont o ho)


/-- After `new StringBuilder()`: an empty builder at `h.size`, its array at `h.size + 1`. -/
theorem sb_made (h : Heap) : SB (sbMade h) h.size (h.size + 1) [] ∧ Frame h (sbMade h) h.size ∧ (sbMade h).size = h.size + 2 := by
  refine ⟨⟨⟨(#[Value.ref .null, .int 0#32, .int 0#32, .int 0#32].setIfInBounds 0 (.ref (.addr (h.size + 1)))).setIfInBounds 1
      (.int (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))), ?_, ?_, ?_, ?_, ?_⟩, ⟨Array.replicate 16 0#32, ?_, by simp, fun i hi => absurd hi (by simp)⟩, by simp,
    fun c hc => absurd hc (by simp), by omega⟩, ?_, ?_⟩
  · exact get?_put_self (by simp [size_put, size_alloc]; omega)
  · simp
  · simp
  · simp
  · simp
  · simp only [sbMade]
    rw [get?_put_ne (by omega), get?_put_ne (by omega)]
    have := get?_alloc_self (h.alloc (.obj 2314 #[.ref .null, .int 0#32, .int 0#32, .int 0#32])) (.iarr .byte (Array.replicate 16 0#32))
    rw [size_alloc] at this
    exact this
  · exact (((Frame.alloc h _ (Nat.le_refl _)).trans (Frame.alloc _ _ (by rw [size_alloc]; omega))).trans
      (Frame.put _ h.size _ (Nat.le_refl _))).trans (Frame.put _ h.size _ (Nat.le_refl _))
  · simp [sbMade, size_put, size_alloc]

/-- Evidence `AlternativeStringArrange.javadoc.arrange` ("Arranges two strings by alternating
    their characters"): **for two strings of `LATIN1` characters of the same length, 1 to 7**,
    `arrange` returns a new string (at `h.size + 2`, after the builder and its array) of their
    characters taken in turn, and changes no object that was there before — in every environment.
    The classes it uses are initialised (`SBReady`). -/
theorem arrange_correct (env : Env) {h : Heap} (hr : SBReady h) {f s vf vs : Nat} {df ds : Array I32}
    (hf : StrFields h f vf 0#32 df) (hs : StrFields h s vs 0#32 ds)
    (L : Nat) (hL1 : (fieldUnits 0#32 df).length = L) (hL2 : (fieldUnits 0#32 ds).length = L)
    (hL0 : 1 ≤ L) (hL7 : L ≤ 7) :
    ∃ h', Calls (Prog env) 1799 «arrange».id [.ref (.addr f), .ref (.addr s)] h
        (.returned (some (.ref (.addr (h.size + 2)))) h') ∧
      h'.strUnits? (h.size + 2) = some (alternate (fieldUnits 0#32 df) (fieldUnits 0#32 ds)) ∧
      Frame h h' h.size := by
  obtain ⟨hfs, hvf⟩ := hf.lt
  obtain ⟨hss, hvs⟩ := hs.lt
  obtain ⟨hsb0, fr0, hsz0⟩ := sb_made h
  have hr0 : SBReady (sbMade h) := hr.of_statics fr0.statics fr0.done
  obtain ⟨H', hsb', fr', hsz', hcont⟩ := loop env hr hf hs hfs hss hvf hvs L hL1 hL2 hL7 L 0 (sbMade h) (by omega)
    (by simpa [alternate] using hsb0) fr0 hsz0
  have hrH := hr.of_statics fr'.statics fr'.done
  have hne : alternate (fieldUnits 0#32 df) (fieldUnits 0#32 ds) ≠ [] := by
    intro he
    have := alternate_take_length (fieldUnits 0#32 df) (fieldUnits 0#32 ds) L (by omega) (by omega)
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), he] at this
    simp at this; omega
  obtain ⟨h'', data', hts, hsf, hu, fr'', hsz'', -⟩ := sb_toString (sbProg_gen env) hrH hsb' hne
  rw [hsz'] at hts hsf
  refine ⟨h'', ?_, ?_, fr'.trans (Frame.weaken fr'' (by omega))⟩
  · rw [«arrange».calls_iff env (.addr f) (.addr s) h]
    have hnf : decide ((Ref.addr f) = Ref.null) = false := by simp
    have hns : decide ((Ref.addr s) = Ref.null) = false := by simp
    simp only [AReaches, «arrange».step, «arrange».step_b0, hnf, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«arrange».step, «arrange».step_b2, hns, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«arrange».step, «arrange».step_b9]
    refine ARun.initOk (JVM.init_started (P := Prog env) (c := 2314) rfl hr.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_gen env) hr) rfl ?_
    refine ARun.callRet (length_runs (strProg_gen env) hr0.str (hf.frame fr0 hfs hvf)) rfl ?_
    refine ARun.callRet (length_runs (strProg_gen env) hr0.str (hs.frame fr0 hss hvs)) rfl ?_
    rw [hL1, hL2]
    have hm := min_int (sbProg_gen env) (BitVec.ofNat 32 L) (BitVec.ofNat 32 L) hr0.math
    have hsl : BitVec.slt (BitVec.ofNat 32 L) (BitVec.ofNat 32 L) = false := by simp [BitVec.slt_eq_decide]
    simp only [hsl, Bool.cond_false] at hm
    refine ARun.callRet hm rfl ?_
    refine ARun.jump (hcont _ ?_)
    simp only [AReaches, «arrange».step, «arrange».step_b61]
    refine ARun.callRet hts rfl ?_
    exact ARun.halt
  · rw [strUnits_of_fields hsf, hu]

end Specs.AlternativeStringArrange
