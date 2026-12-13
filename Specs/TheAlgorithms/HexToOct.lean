/-
  Specs for `com.thealgorithms.conversions.HexToOct.hexToDecimal(String)` — a proof about user
  code that calls the JDK's string methods: `toUpperCase()` (a hypothesis), then in a loop
  `length()`, `charAt(i)` and `indexOf(ch)` on the literal "0123456789ABCDEF", each by the
  lemmas of `Specs/JDKString.lean`.  Evidence ids refer to `Specs/TheAlgorithms/registry.json`.
-/
import Specs.JDKString
import Gen.Facts.com_thealgorithms_conversions_HexToOct

open JVM Gen SpecLib Specs.JDKString

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HexToOct

open Gen.com_thealgorithms_conversions_HexToOct

/-- The characters of the literal `"0123456789ABCDEF"`. -/
def hexChars : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70]

/-- The value of a hexadecimal digit: its index in `hexChars`. -/
def digitOf (c : Nat) : Nat := (hexChars.findIdx? (· = c)).getD 0

/-- What the method computes from the digits: 16 times the value so far plus the digit, in
    `int` arithmetic (it wraps above 2^31 - 1). -/
def hexValue (cs : List Nat) : I32 := cs.foldl (fun v c => 16#32 * v + BitVec.ofNat 32 (digitOf c)) 0#32

theorem hexChars_findIdx (c : Nat) (hc : c ∈ hexChars) : hexChars.findIdx? (· = c) = some (digitOf c) := by
  simp only [hexChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem hexChars_lt (c : Nat) (hc : c ∈ hexChars) : c < 256 := by
  simp only [hexChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  omega

theorem digitOf_lt (c : Nat) (hc : c ∈ hexChars) : digitOf c < 16 := by
  simp only [hexChars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The loop** of `hexToDecimal` (blocks `b9`, `b13`, `b30`), by induction on the digits left:
    with the value of the first `i` digits, it ends with the value of all of them. -/
theorem loop (env : Env) {h1 : Heap} {t vt L vL : Nat} {ct : I32} {dt dL : Array I32}
    (hr : StringReady h1) (ht : StrFields h1 t vt ct dt) (hL : StrFields h1 L vL 0#32 dL) (hLb : ByteVals dL)
    (hLu : fieldUnits 0#32 dL = hexChars) (hd : ∀ c ∈ fieldUnits ct dt, c ∈ hexChars) :
    ∀ (k i : Nat) (l4 l5 : Value), i + k = (fieldUnits ct dt).length →
      AReaches (Prog env) («hexToDecimal».step (Prog env))
        (.b9 (.addr t) (.addr L) (hexValue ((fieldUnits ct dt).take i)) (BitVec.ofNat 32 i) l4 l5) h1
        (.returned (some (.int (hexValue (fieldUnits ct dt)))) h1) := by
  have hn : (fieldUnits ct dt).length < 2 ^ 31 := by
    rw [fieldUnits_length ht.coder01]; have := ht.small
    rcases ht.coder01 with rfl | rfl <;> simp <;> omega
  intro k
  induction k with
  | zero =>
    intro i l4 l5 hik
    simp only [AReaches, «hexToDecimal».step, «hexToDecimal».step_b9]
    refine ARun.callRet (length_runs (strProg_gen env) hr ht) rfl ?_
    have hle : BitVec.sle (BitVec.ofNat 32 (fieldUnits ct dt).length) (BitVec.ofNat 32 i) = true := by
      rw [show i = (fieldUnits ct dt).length by omega]; simp [BitVec.sle_eq_decide]
    simp only [hle, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«hexToDecimal».step, «hexToDecimal».step_b38]
    rw [show i = (fieldUnits ct dt).length by omega, List.take_length]
    exact ARun.halt
  | succ k ih =>
    intro i l4 l5 hik
    simp only [AReaches, «hexToDecimal».step, «hexToDecimal».step_b9]
    refine ARun.callRet (length_runs (strProg_gen env) hr ht) rfl ?_
    have hlt : BitVec.sle (BitVec.ofNat 32 (fieldUnits ct dt).length) (BitVec.ofNat 32 i) = false := by
      simp [BitVec.sle_eq_decide, toInt_ofNat_small hn, toInt_ofNat_small (show i < 2 ^ 31 by omega)]
      omega
    simp only [hlt, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«hexToDecimal».step, «hexToDecimal».step_b13]
    obtain ⟨c, hc, hcr⟩ := charAt_runs (strProg_gen env) hr ht i (by omega)
    refine ARun.callRet hcr rfl ?_
    have hcm : c ∈ hexChars := hd c (List.mem_of_getElem? hc)
    have hc' : (fieldUnits ct dt)[i]'(by omega) = c := by
      rw [List.getElem?_eq_getElem (by omega)] at hc; exact Option.some.inj hc
    have hc256 := hexChars_lt c hcm
    have hidx := indexOf_latin1_units (strProg_gen env) hr hL hLb (BitVec.ofNat 32 c)
    have hcn : (BitVec.ofNat 32 c).toNat = c := by simp [BitVec.toNat_ofNat]; omega
    have h0 : (BitVec.ofNat 32 c).slt 0#32 = false := by
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]
    have h255 : BitVec.slt 255#32 (BitVec.ofNat 32 c) = false := by
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; omega
    simp only [h0, h255, Bool.not_false, Bool.and_self, Bool.cond_true, hcn, hLu, hexChars_findIdx c hcm,
      indexResult] at hidx
    refine ARun.callRet hidx rfl ?_
    have hd16 := digitOf_lt c hcm
    have hne : decide (BitVec.ofNat 32 (digitOf c) = -1#32) = false := by
      apply decide_eq_false
      intro he
      have := congrArg BitVec.toNat he
      simp [BitVec.toNat_ofNat] at this
      omega
    simp only [hne, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«hexToDecimal».step, «hexToDecimal».step_b30]
    have hstep : 16#32 * hexValue ((fieldUnits ct dt).take i) + BitVec.ofNat 32 (digitOf c) =
        hexValue ((fieldUnits ct dt).take (i + 1)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp [hexValue, List.foldl_append, hc']
    have hsucc : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    rw [hstep, hsucc]
    exact ARun.jump (ih (i + 1) _ _ (by omega))

/-- Evidence `HexToOct.javadoc.hexToDecimal` ("@return The Decimal equivalent as an integer"):
    **for a string whose upper-case form consists of hexadecimal digits**, the method returns their
    value in `int` arithmetic (`hexValue`: exact below 2^31, wrapping above) and leaves the heap
    as `toUpperCase` left it — in every environment.  What `toUpperCase()` does is a hypothesis
    (it depends on the default locale, a question to the environment): it returns a string `t`
    in the field form, in a heap in which the string classes are ready and the literal
    `"0123456789ABCDEF"` the method interns first is the string with those characters. -/
theorem hexToDecimal_correct (env : Env) (h h1 : Heap) (s t vt vL : Nat) (ct : I32) (dt dL : Array I32)
    (hup : Runs (Prog env) (.invoke (.virtual java_lang_String.«toUpperCase__Ljava_lang_String».id) [.ref (.addr s)]
      (h.intern "0123456789ABCDEF").2) (.returned (some (.ref (.addr t))) h1))
    (hr : StringReady h1) (ht : StrFields h1 t vt ct dt) (hd : ∀ c ∈ fieldUnits ct dt, c ∈ hexChars)
    (hL : StrFields h1 (h.intern "0123456789ABCDEF").1 vL 0#32 dL) (hLb : ByteVals dL) (hLu : fieldUnits 0#32 dL = hexChars) :
    Calls (Prog env) cls «hexToDecimal».id [.ref (.addr s)] h (.returned (some (.int (hexValue (fieldUnits ct dt)))) h1) := by
  rw [«hexToDecimal».calls_iff env (.addr s) h]
  simp only [AReaches, «hexToDecimal».step, «hexToDecimal».step_b0]
  refine ARun.callRet hup rfl ?_
  refine ARun.jump ?_
  have := loop env hr ht hL hLb hLu hd (fieldUnits ct dt).length 0 Value.top Value.top (by omega)
  exact this

end Specs.HexToOct
