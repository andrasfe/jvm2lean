import Specs.HttpRepeat
import GenHttp.Facts.java_util_Locale
import GenHttp.Facts.sun_util_locale_BaseLocale

/-!
# The JDK's HTTP/1.1 parser: header names with capitals

`addHeaderFromString` files a field under `name.toLowerCase(Locale.US)`. For a name with a
capital, `StringLatin1.toLowerCase` makes a new string: it finds the first capital, asks the
locale for its language (and compares it with the interned `"tr"`, `"az"` and `"lt"`), copies the
bytes before the capital, lowers the rest one by one (`CharacterDataLatin1.toLowerCase`), and makes
`new String(result, LATIN1)`.
-/

set_option maxRecDepth 100000

namespace Specs.HttpCaps

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne Specs.HttpTwo

/-! ### `CharacterDataLatin1.isUpperCase` of a capital -/

/-- The bits of `CharacterDataLatin1`'s table that say "upper case", for the capitals 'A' to 'Z'. -/
def UpperReady (h : Heap) : Prop :=
  ∃ vs ba B, h.staticsOf? 2194 = some vs ∧ vs[4]? = some (.ref (.addr ba)) ∧ h.get? ba = some (.iarr .char B) ∧
    ∀ c, 65 ≤ c → c ≤ 90 → B.getD c 0#32 &&& 2#32 ≠ 0#32

/-- **`CharacterDataLatin1.isUpperCase(c)`** of a capital 'A' to 'Z': true. -/
theorem isUpperCase_true (env : Env) {h : Heap} {ia : Nat} (hL : LowerReady h) (hU : UpperReady h)
    (hia : ∃ vs fs, h.staticsOf? 2194 = some vs ∧ vs[2]? = some (.ref (.addr ia)) ∧ h.get? ia = some (.obj 2194 fs))
    (c : Nat) (h1 : 65 ≤ c) (h2 : c ≤ 90) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».id)
      [.ref (.addr ia), .int (BitVec.ofNat 32 c)] h) (.returned (some (.int (1#32 &&& 1#32))) h) := by
  obtain ⟨vs, ia', fs', ba, B, hsv, hv2, hia', hv4, hB, hBs, hBs2, hBc⟩ := hL
  obtain ⟨vs', ba', B', hsv', hv4', hB', hcap⟩ := hU
  rw [hsv] at hsv'; cases hsv'
  rw [hv4] at hv4'; cases hv4'
  rw [hB] at hB'; cases hB'
  obtain ⟨vs2, fs, hsv2, hv22, hobj⟩ := hia
  refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».at_prog env) rfl
    ((GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step,
    GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step_b0]
  have hgp : Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».id)
      [.ref (.addr ia), .int (BitVec.ofNat 32 c)] h) (.returned (some (.int (B.getD c 0#32))) h) := by
    refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».at_prog env) rfl
      ((GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».step,
      GenHttp.java_lang_CharacterDataLatin1.«getPropertiesEx».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsv])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsv, hv4, RetTy.proj, Heap.withIArr, hB, isCharKind, Bool.cond_true,
      char_of_byte c (by omega), inBounds_ofNat c B.size (by omega) hBs2, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
    exact ARun.halt
  refine ARun.callRet hgp rfl ?_
  simp only [decide_eq_false (hcap c h1 h2), Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step_b6]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step, GenHttp.java_lang_CharacterDataLatin1.«isUpperCase».step_b9]
  exact ARun.halt

/-! ### The scan for the first capital -/

open GenHttp.java_lang_StringLatin1 in
/-- The loop of `StringLatin1.toLowerCase` (blocks `b11` to `b25`) up to the first capital, at `fi`:
    it goes on at `b30` with `first = fi`. -/
theorem lower_scan (env : Env) {h : Heap} {str va : Nat} {locale : Ref} {data : Array I32} {fi : Nat} {o : Outcome}
    (hL : LowerReady h) (hU : UpperReady h) (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31)
    (hfi : fi < data.size) (hpre : ∀ i < fi, NoCap (ubyte data i)) (h65 : 65 ≤ ubyte data fi) (h90 : ubyte data fi ≤ 90)
    (hnext : AReaches (GenHttp.Prog env) («toLowerCase».step (GenHttp.Prog env))
      (.b30 (.addr str) (.addr va) locale (BitVec.ofNat 32 fi) (BitVec.ofNat 32 data.size)) h o) :
    ∀ k j, j + k = fi →
      AReaches (GenHttp.Prog env) («toLowerCase».step (GenHttp.Prog env))
        (.b11 (.addr str) (.addr va) locale (BitVec.ofNat 32 j) (BitVec.ofNat 32 data.size)) h o := by
  obtain ⟨vs, ia, fs, ba, B, hsv, hv2, hia, hv4, hB, hBs, hBs2, hBc⟩ := id hL
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [Nat.add_zero] at hj
    subst hj
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b11, Specs.JDKBuffer.sle_ofNat' data.size j hs (by omega),
      show decide (data.size ≤ j) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b14]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsv])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsv, hv2, RetTy.proj, Heap.withIArr, harr, isByteKind, Bool.cond_true,
      inBounds_ofNat j data.size hfi hs, byte_at data j (by omega)]
    refine ARun.callRet (isUpperCase_true env hL hU ⟨vs, fs, hsv, hv2, hia⟩ _ h65 h90) rfl ?_
    simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b22]
    refine ARun.jump ?_
    have hne : decide ((BitVec.ofNat 32 j : I32) = BitVec.ofNat 32 data.size) = false := by
      apply decide_eq_false; intro e
      have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
    simp only [«toLowerCase».step, «toLowerCase».step_b25, hne, Bool.not_false, Bool.cond_true]
    exact ARun.jump hnext
  | succ k ih =>
    intro j hj
    have hjn : j < data.size := by omega
    obtain ⟨hc128, hcap⟩ := hpre j (by omega)
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b11, Specs.JDKBuffer.sle_ofNat' data.size j hs (by omega),
      show decide (data.size ≤ j) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b14]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsv])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsv, hv2, RetTy.proj, Heap.withIArr, harr, isByteKind, Bool.cond_true,
      inBounds_ofNat j data.size hjn hs, byte_at data j (by omega)]
    refine ARun.callRet (isUpperCase_false env hL ⟨vs, fs, hsv, hv2, hia⟩ _ hc128 hcap) rfl ?_
    simp only [decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b23, Specs.JDKBuffer.ofNat_add]
    exact ARun.jump (ih (j + 1) (by omega))

/-! ### The locale's language, and the interned `"tr"`, `"az"`, `"lt"` -/

/-- **`locale.getLanguage()`**: its `BaseLocale`'s language. -/
theorem getLanguage_runs (env : Env) {h : Heap} {loc bl lang : Nat} {lfs bfs : Array Value}
    (hl : h.get? loc = some (.obj 3624 lfs)) (hl0 : lfs[0]? = some (.ref (.addr bl)))
    (hb : h.get? bl = some (.obj 6709 bfs)) (hb0 : bfs[0]? = some (.ref (.addr lang))) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 19080) [.ref (.addr loc)] h) (.returned (some (.ref (.addr lang))) h) := by
  have hbl : Runs (GenHttp.Prog env) (.invoke (.virtual 35180) [.ref (.addr bl)] h) (.returned (some (.ref (.addr lang))) h) := by
    refine runs_virtual_of_select hb rfl (GenHttp.sun_util_locale_BaseLocale.«getLanguage».at_prog env) rfl
      ((GenHttp.sun_util_locale_BaseLocale.«getLanguage».correct _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.sun_util_locale_BaseLocale.«getLanguage».step,
      GenHttp.sun_util_locale_BaseLocale.«getLanguage».step_b0, Heap.withField, Heap.withObj, hb, hb0, RetTy.proj]
    exact ARun.halt
  refine runs_virtual_of_select hl rfl (GenHttp.java_util_Locale.«getLanguage».at_prog env) rfl
    ((GenHttp.java_util_Locale.«getLanguage».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Locale.«getLanguage».step, GenHttp.java_util_Locale.«getLanguage».step_b0,
    Heap.withField, Heap.withObj, hl, hl0, RetTy.proj]
  exact ARun.callRet hbl rfl ARun.halt

/-- The interned string `s` is not the object `x`, if the table does not give `x` for `s`. -/
theorem intern_ne {h : Heap} {s : String} {x : Nat} (hx : x < h.size)
    (hs : ∀ a, h.strings.lookup (utf16 s) = some a → a ≠ x) : (h.intern s).1 ≠ x := by
  unfold Heap.intern Heap.internUnits
  split
  · rename_i a ha; exact hs a ha
  · simp only [Heap.newStringUnits, size_alloc]; omega

theorem intern_lookup {h : Heap} {s : String} {u : List Nat} (hu : u ≠ utf16 s) :
    (h.intern s).2.strings.lookup u = h.strings.lookup u := by
  unfold Heap.intern Heap.internUnits
  split
  · rfl
  · simp only [Heap.newStringUnits, List.lookup, show (u == utf16 s) = false by simp [hu]]
    rfl

theorem intern_size {h : Heap} {s : String} : h.size ≤ (h.intern s).2.size := (intern_facts h s).2.2.2.1

/-! ### Lowering the bytes -/

/-- A name's bytes lowered (as `CharacterDataLatin1.toLowerCase` does below 128). -/
def lowered (data : Array I32) : Array I32 := data.map (fun x => BitVec.ofNat 32 (lowc (x.toNat % 256)))

theorem lowered_size (data : Array I32) : (lowered data).size = data.size := by simp [lowered]

theorem lowered_get (data : Array I32) {j : Nat} (hj : j < data.size) :
    (lowered data)[j]? = some (BitVec.ofNat 32 (lowc (ubyte data j))) := by
  simp [lowered, ubyte, Array.getD, hj]

theorem lowc_lt : ∀ u : Fin 128, lowc u.val < 128 := by decide

theorem lowc_nocap : ∀ u : Fin 128, ¬(65 ≤ u.val ∧ u.val ≤ 90) → lowc u.val = u.val := by decide

theorem store_ascii : ∀ v : Fin 128,
    storeNorm .byte (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 v.val))) = BitVec.ofNat 32 v.val := by decide

theorem sext_ascii : ∀ v : Fin 128, BitVec.signExtend 32 (BitVec.ofNat 8 v.val) = BitVec.ofNat 32 v.val := by decide

/-- A byte value (as `ByteVals` keeps them) below 128 is its unsigned value. -/
theorem byte_ascii {x : I32} (hx : BitVec.signExtend 32 (BitVec.setWidth 8 x) = x) (h128 : x.toNat % 256 < 128) :
    x = BitVec.ofNat 32 (x.toNat % 256) := by
  have hw : BitVec.setWidth 8 x = BitVec.ofNat 8 (x.toNat % 256) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  have h2 := sext_ascii ⟨x.toNat % 256, h128⟩
  simp only at h2
  calc x = BitVec.signExtend 32 (BitVec.setWidth 8 x) := hx.symm
    _ = BitVec.signExtend 32 (BitVec.ofNat 8 (x.toNat % 256)) := by rw [hw]
    _ = BitVec.ofNat 32 (x.toNat % 256) := h2

/-- **`CharacterDataLatin1.toLowerCase(c)`** (called as itself) below 128. -/
theorem lowerL_runs (env : Env) {h : Heap} {ia : Nat} {fs : Array Value} {u : Nat} (hia : h.get? ia = some (.obj 2194 fs))
    (hu : u < 128) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 8647) [.ref (.addr ia), .int (BitVec.ofNat 32 u)] h)
      (.returned (some (.int (BitVec.ofNat 32 (lowc u)))) h) := by
  have key : ∀ x : Fin 128,
      BitVec.sle (65#32 : I32) (BitVec.ofNat 32 x.val) = decide (65 ≤ x.val) ∧
      BitVec.sle ((BitVec.ofNat 32 x.val : I32) ||| 32#32) 122#32 = decide (x.val ||| 32 ≤ 122) ∧
      ((BitVec.ofNat 32 x.val : I32) ||| 32#32) = BitVec.ofNat 32 (x.val ||| 32) ∧
      BitVec.slt ((BitVec.ofNat 32 x.val : I32) ||| 32#32) 224#32 = true := by decide
  obtain ⟨k1, k2, k3, k4⟩ := key ⟨u, hu⟩
  refine runs_virtual_of_select hia rfl (GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».at_prog env) rfl
    ((GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step,
    GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b0, k1]
  by_cases h65 : 65 ≤ u
  · simp only [h65, decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b5, k2]
    by_cases h122 : u ||| 32 ≤ 122
    · simp only [h122, decide_true, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b21,
        k3, lowc, show ¬ u < 65 by omega, h122, ite_true, ite_false]
      exact ARun.halt
    · simp only [h122, decide_false, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b12,
        k4, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b23,
        lowc, show ¬ u < 65 by omega, h122, ite_false]
      exact ARun.halt
  · simp only [h65, decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step, GenHttp.java_lang_CharacterDataLatin1.«toLowerCase».step_b3,
      lowc, show u < 65 by omega, ite_true]
    exact ARun.halt

open GenHttp.java_lang_StringLatin1 in
/-- The loop of `StringLatin1.toLowerCase` that lowers the bytes from `first` on (blocks `b60`,
    `b63`), into the new array at `r`: it ends with the whole name lowered. -/
theorem lower_fill (env : Env) {A : Heap} {str va r ia : Nat} {locale lang : Ref} {data : Array I32} {first : I32}
    {vs fs : Array Value} {o : Outcome}
    (hv : A.get? va = some (.iarr .byte data)) (hrv : r ≠ va) (hrl : r < A.size) (hs : data.size < 2 ^ 31)
    (hst : A.staticsOf? 2194 = some vs) (hv2 : vs[2]? = some (.ref (.addr ia))) (hia : A.get? ia = some (.obj 2194 fs))
    (hiar : ia ≠ r) (hascii : ∀ j < data.size, ubyte data j < 128)
    (hnext : AReaches (GenHttp.Prog env) («toLowerCase».step (GenHttp.Prog env))
      (.b76 (.addr str) (.addr va) locale first (BitVec.ofNat 32 data.size) lang (.addr r) (BitVec.ofNat 32 data.size))
      (A.put r (.iarr .byte (lowered data))) o) :
    ∀ k i (arr : Array I32), i + k = data.size → arr.size = data.size →
      (∀ j < i, arr[j]? = some (BitVec.ofNat 32 (lowc (ubyte data j)))) →
      AReaches (GenHttp.Prog env) («toLowerCase».step (GenHttp.Prog env))
        (.b60 (.addr str) (.addr va) locale first (BitVec.ofNat 32 data.size) lang (.addr r) (BitVec.ofNat 32 i))
        (A.put r (.iarr .byte arr)) o := by
  have hvA : ∀ arr : Array I32, (A.put r (.iarr .byte arr)).get? va = some (.iarr .byte data) := fun arr => by
    rw [get?_put_ne (Ne.symm hrv)]; exact hv
  have hiA : ∀ arr : Array I32, (A.put r (.iarr .byte arr)).get? ia = some (.obj 2194 fs) := fun arr => by
    rw [get?_put_ne hiar]; exact hia
  intro k
  induction k with
  | zero =>
    intro i arr hi hsz hpre
    simp only [Nat.add_zero] at hi
    subst hi
    have harr : arr = lowered data := by
      apply Array.ext_getElem?; intro j
      by_cases hj : j < data.size
      · rw [hpre j hj, lowered_get data hj]
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by rw [lowered_size]; omega)]
    subst harr
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b60, Specs.JDKBuffer.sle_ofNat' _ _ hs hs, Nat.le_refl,
      decide_true, Bool.cond_true]
    exact ARun.jump hnext
  | succ k ih =>
    intro i arr hi hsz hpre
    have hin : i < data.size := by omega
    have hu := hascii i hin
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b60, Specs.JDKBuffer.sle_ofNat' data.size i hs (by omega),
      show decide (data.size ≤ i) = false by simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b63]
    have hstA : (A.put r (.iarr .byte arr)).staticsOf? 2194 = some vs := hst
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hstA])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hstA, hv2, RetTy.proj, Heap.withIArr, hvA arr, isByteKind, Bool.cond_true,
      inBounds_ofNat i data.size hin hs, byte_at data i (by omega)]
    refine ARun.callRet (lowerL_runs env (hiA arr) hu) rfl ?_
    have hput : (A.put r (.iarr .byte arr)).get? r = some (.iarr .byte arr) := get?_put_self hrl
    have hlt := lowc_lt ⟨ubyte data i, hu⟩
    simp only [Heap.withIArr, hput, isByteKind, Bool.cond_true, inBounds_ofNat i arr.size (by omega) (by omega),
      show (BitVec.ofNat 32 i : I32).toNat = i by simp [BitVec.toNat_ofNat]; omega, store_ascii ⟨_, hlt⟩, put_put]
    refine ARun.jump ?_
    rw [Specs.JDKBuffer.ofNat_add]
    refine ih (i + 1) _ (by omega) (by simp [hsz]) ?_
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [Array.getElem?_setIfInBounds_self_of_lt (by omega)]
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hji)]; exact hpre j (by omega)

/-- **`new String(value, coder)`**'s constructor, for `LATIN1`. -/
theorem strNew_runs (env : Env) {h : Heap} {s r : Nat} {fs : Array Value} (hs : h.get? s = some (.obj 1 fs)) :
    Runs (GenHttp.Prog env) (.invoke (.special 9566) [.ref (.addr s), .ref (.addr r), .int 0#32] h)
      (.returned none ((h.put s (.obj 1 (fs.setIfInBounds 0 (.ref (.addr r))))).put s
        (.obj 1 ((fs.setIfInBounds 0 (.ref (.addr r))).setIfInBounds 1 (.int 0#32))))) := by
  have hsl := get?_lt hs
  refine runs_special (GenHttp.java_lang_String.«new_ABB_V».at_prog env) rfl
    ((GenHttp.java_lang_String.«new_ABB_V».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«new_ABB_V».step, GenHttp.java_lang_String.«new_ABB_V».step_b0]
  refine ARun.callRet (objectInit_runs env h s) rfl ?_
  simp only [Heap.withObj, hs, get?_put_self hsl, show BitVec.signExtend 32 (BitVec.setWidth 8 (0#32 : I32)) = 0#32 by decide]
  exact ARun.halt

/-! ### `StringLatin1.toLowerCase` of a name with a capital -/

/-- The heap after interning `"tr"`, `"az"` and `"lt"` (each the same object every time). -/
def interned3 (h : Heap) : Heap := (((h.intern "tr").2.intern "az").2.intern "lt").2

/-- `String`'s fields as `new` makes them. -/
def strF : Array Value := #[.ref .null, .int 0#32, .int 0#32, .int 0#32]

/-- The heap after `toLowerCase` made the lowered name: its bytes at `H.size`, the string at
    `H.size + 1`. -/
def lowHeap (H : Heap) (data : Array I32) : Heap :=
  let Hl := (H.alloc (.iarr .byte (Array.replicate data.size 0#32))).put H.size (.iarr .byte (lowered data))
  ((Hl.alloc (.obj 1 strF)).put (H.size + 1) (.obj 1 (strF.setIfInBounds 0 (.ref (.addr H.size))))).put (H.size + 1)
    (.obj 1 ((strF.setIfInBounds 0 (.ref (.addr H.size))).setIfInBounds 1 (.int 0#32)))

theorem interned3_facts (h : Heap) :
    (interned3 h).statics = h.statics ∧ (interned3 h).done = h.done ∧ (interned3 h).mirrors = h.mirrors ∧
    h.size ≤ (interned3 h).size ∧ ∀ a, a < h.size → (interned3 h).get? a = h.get? a := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := intern_facts h "tr"
  obtain ⟨b1, b2, b3, b4, b5⟩ := intern_facts (h.intern "tr").2 "az"
  obtain ⟨c1, c2, c3, c4, c5⟩ := intern_facts ((h.intern "tr").2.intern "az").2 "lt"
  refine ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3), by simp only [interned3]; omega,
    fun a ha => ?_⟩
  simp only [interned3]; rw [c5 a (by omega), b5 a (by omega), a5 a ha]

theorem lowHeap_facts (H : Heap) (data : Array I32) :
    (lowHeap H data).get? H.size = some (.iarr .byte (lowered data)) ∧
    (lowHeap H data).get? (H.size + 1) = some (.obj 1 ((strF.setIfInBounds 0 (.ref (.addr H.size))).setIfInBounds 1 (.int 0#32))) ∧
    (lowHeap H data).size = H.size + 2 ∧ (∀ a, a < H.size → (lowHeap H data).get? a = H.get? a) ∧
    (lowHeap H data).statics = H.statics ∧ (lowHeap H data).done = H.done ∧ (lowHeap H data).mirrors = H.mirrors := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · simp only [lowHeap]
    rw [get?_put_ne (by omega), get?_put_ne (by omega),
      get?_alloc_lt (by simp only [size_put, size_alloc]; omega), get?_put_self (by simp only [size_alloc]; omega)]
  · simp only [lowHeap]
    rw [get?_put_self (by simp only [size_put, size_alloc]; omega)]
  · simp only [lowHeap, size_put, size_alloc]
  · intro a ha; simp only [lowHeap]
    rw [get?_put_ne (by omega), get?_put_ne (by omega),
      get?_alloc_lt (by simp only [size_put, size_alloc]; omega), get?_put_ne (by omega), get?_alloc_lt ha]

open GenHttp.java_lang_StringLatin1 in
/-- **`StringLatin1.toLowerCase(str, value, locale)`** of `ASCII` bytes whose first capital is at
    `fi`, for a locale whose language is not `"tr"`, `"az"` or `"lt"`: a new `LATIN1` string of the
    bytes lowered. -/
theorem latin1Lower_caps (env : Env) {h : Heap} {str va loc bl lang : Nat} {lfs bfs : Array Value}
    {data : Array I32} {fi : Nat}
    (hr : StringReady h) (hL : LowerReady h) (hU : UpperReady h) (hsys : h.started 2322 = true)
    (harr : h.get? va = some (.iarr .byte data)) (hs : data.size < 2 ^ 31) (hbv : ByteVals data)
    (hascii : ∀ j < data.size, ubyte data j < 128)
    (hfi : fi < data.size) (hpre : ∀ i < fi, NoCap (ubyte data i)) (h65 : 65 ≤ ubyte data fi) (h90 : ubyte data fi ≤ 90)
    (hl : h.get? loc = some (.obj 3624 lfs)) (hl0 : lfs[0]? = some (.ref (.addr bl)))
    (hb : h.get? bl = some (.obj 6709 bfs)) (hb0 : bfs[0]? = some (.ref (.addr lang))) (hlang : lang < h.size)
    (htr : ∀ a, h.strings.lookup (utf16 "tr") = some a → a ≠ lang)
    (haz : ∀ a, h.strings.lookup (utf16 "az") = some a → a ≠ lang)
    (hlt : ∀ a, h.strings.lookup (utf16 "lt") = some a → a ≠ lang) :
    Calls (GenHttp.Prog env) 2318 «toLowerCase».id [.ref (.addr str), .ref (.addr va), .ref (.addr loc)] h
      (.returned (some (.ref (.addr ((interned3 h).size + 1)))) (lowHeap (interned3 h) data)) := by
  obtain ⟨vs, ia, fs, ba, B, hsv, hv2, hia, hv4, hB, hBs, hBs2, hBc⟩ := id hL
  obtain ⟨i1, i2, i3, i4, i5⟩ := interned3_facts h
  have hval := get?_lt harr
  have hial := get?_lt hia
  -- the three interned strings are not the language
  have n1 : (h.intern "tr").1 ≠ lang := intern_ne hlang htr
  have n2 : ((h.intern "tr").2.intern "az").1 ≠ lang := by
    refine intern_ne (by have := intern_size (h := h) (s := "tr"); omega) ?_
    intro a ha; rw [intern_lookup (by decide)] at ha; exact haz a ha
  have n3 : (((h.intern "tr").2.intern "az").2.intern "lt").1 ≠ lang := by
    refine intern_ne (by have := intern_size (h := h) (s := "tr"); have := intern_size (h := (h.intern "tr").2) (s := "az"); omega) ?_
    intro a ha; rw [intern_lookup (by decide), intern_lookup (by decide)] at ha; exact hlt a ha
  -- the new array, at (interned3 h).size
  obtain ⟨A, eA⟩ : ∃ y, y = (interned3 h).alloc (.iarr .byte (Array.replicate data.size 0#32)) := ⟨_, rfl⟩
  have hAva : A.get? va = some (.iarr .byte data) := by rw [eA, get?_alloc_lt (by omega), i5 va hval]; exact harr
  have hAr : A.get? (interned3 h).size = some (.iarr .byte (Array.replicate data.size 0#32)) := by rw [eA]; exact get?_alloc_self _ _
  have hAia : A.get? ia = some (.obj 2194 fs) := by rw [eA, get?_alloc_lt (by omega), i5 ia hial]; exact hia
  have hAst : A.staticsOf? 2194 = some vs := by rw [eA]; simp only [Heap.staticsOf?] at hsv ⊢; rw [show (interned3 h).alloc _ = _ from rfl]; simp only [Heap.alloc]; rw [i1]; exact hsv
  have hcp := Specs.JDKSubstring.arraycopy_from (sbProg_http env) (h := A) (by rw [eA, started_alloc'', started_of i1 i2]; exact hsys)
    hAva hAr 0 fi (by omega) (by simp; omega) hs
  -- the bytes before the capital, as they are, are the lowered ones
  have hpre0 : ∀ j < fi, (copyWithin data 0 (Array.replicate data.size 0#32) 0 fi)[j]? =
      some (BitVec.ofNat 32 (lowc (ubyte data j))) := by
    intro j hj
    rw [copyWithin_from_getElem? _ _ _ _ _ (by omega) (by simp; omega)]
    simp only [hj, ↓reduceIte, Nat.zero_add]
    have hjn : j < data.size := by omega
    have hx : data[j]? = some (data.getD j 0#32) := by simp [Array.getD, hjn]
    rw [hx]
    have hb1 := hbv (data.getD j 0#32) (by simp [Array.getD, hjn])
    have hu := hascii j hjn
    have e1 := byte_ascii hb1 (by simpa [ubyte] using hu)
    obtain ⟨_, hcap⟩ := hpre j hj
    have e2 := lowc_nocap ⟨ubyte data j, hu⟩ hcap
    simp only at e2
    rw [e2]; simp only [ubyte]; exact congrArg some e1
  have hfill := lower_fill env (A := A) (str := str) (va := va) (r := (interned3 h).size) (ia := ia) (locale := .addr loc)
    (lang := .addr lang) (first := BitVec.ofNat 32 fi) hAva (by omega) (by rw [eA, size_alloc]; omega) hs hAst hv2 hAia
    (by omega) hascii (o := .returned (some (.ref (.addr ((interned3 h).size + 1)))) (lowHeap (interned3 h) data)) ?_
    (data.size - fi) fi _ (by omega) (by rw [Specs.JDKSubstring.copyWithin_size]; simp) hpre0
  · rw [«toLowerCase».calls_iff env _ _ _ h hr.latin1]
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b0, show decide (Ref.addr loc = Ref.null) = false by simp,
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b6, Heap.withArrLen, harr]
    refine ARun.jump (lower_scan env hL hU harr hs hfi hpre h65 h90 ?_ fi 0 (by omega))
    simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b30]
    refine ARun.callRet (getLanguage_runs env hl hl0 hb hb0) rfl ?_
    simp only [show decide (Ref.addr lang = Ref.addr (h.intern "tr").1) = false by simp [Ne.symm n1], Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b36,
      show decide (Ref.addr lang = Ref.addr ((h.intern "tr").2.intern "az").1) = false by simp [Ne.symm n2], Bool.cond_false]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b39,
      show decide (Ref.addr lang = Ref.addr (((h.intern "tr").2.intern "az").2.intern "lt").1) = false by simp [Ne.symm n3],
      Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [«toLowerCase».step, «toLowerCase».step_b49,
      show BitVec.slt (BitVec.ofNat 32 data.size : I32) 0#32 = false by
        simp [BitVec.slt_eq_decide, toInt_ofNat_small (show data.size < 2 ^ 31 from hs)],
      Bool.cond_false, show (BitVec.ofNat 32 data.size : I32).toNat = data.size by simp [BitVec.toNat_ofNat]; omega]
    rw [show (((h.intern "tr").2.intern "az").2.intern "lt").2 = interned3 h from rfl, ← eA]
    refine ARun.callRet hcp rfl ?_
    exact ARun.jump hfill
  · simp only [AReaches, «toLowerCase».step, «toLowerCase».step_b76]
    have hstA : (A.put (interned3 h).size (.iarr .byte (lowered data))).started 1 = true := by
      rw [started_put'', eA, started_alloc'', started_of i1 i2]; exact hr.started1
    refine ARun.initOk (init_of ⟨_, rfl⟩ hstA) ?_
    have hfl : (GenHttp.Prog env).fieldsOf 1 = strF := by kernel_rfl
    rw [hfl]
    have hsz : (A.put (interned3 h).size (.iarr .byte (lowered data))).size = (interned3 h).size + 1 := by
      rw [size_put, eA, size_alloc]
    refine ARun.callRet (strNew_runs env (get?_alloc_self _ _)) rfl ?_
    rw [hsz]
    have : lowHeap (interned3 h) data = (((A.put (interned3 h).size (.iarr .byte (lowered data))).alloc (.obj 1 strF)).put
        ((interned3 h).size + 1) (.obj 1 (strF.setIfInBounds 0 (.ref (.addr (interned3 h).size))))).put ((interned3 h).size + 1)
        (.obj 1 ((strF.setIfInBounds 0 (.ref (.addr (interned3 h).size))).setIfInBounds 1 (.int 0#32))) := by
      rw [eA, lowHeap]
    rw [this]
    exact ARun.halt

/-- **`name.toLowerCase(locale)`** of a `LATIN1` string of `ASCII` bytes with a capital (the first
    at `fi`), for a locale whose language is not `"tr"`, `"az"` or `"lt"`: a new string of the
    bytes lowered. -/
theorem toLowerCase_caps (env : Env) {h : Heap} {a va loc bl lang : Nat} {lfs bfs : Array Value}
    {data : Array I32} {fi : Nat}
    (hr : StringReady h) (hL : LowerReady h) (hU : UpperReady h) (hsys : h.started 2322 = true)
    (hf : StrFields h a va 0#32 data) (hbv : ByteVals data) (hascii : ∀ j < data.size, ubyte data j < 128)
    (hfi : fi < data.size) (hpre : ∀ i < fi, NoCap (ubyte data i)) (h65 : 65 ≤ ubyte data fi) (h90 : ubyte data fi ≤ 90)
    (hl : h.get? loc = some (.obj 3624 lfs)) (hl0 : lfs[0]? = some (.ref (.addr bl)))
    (hb : h.get? bl = some (.obj 6709 bfs)) (hb0 : bfs[0]? = some (.ref (.addr lang))) (hlang : lang < h.size)
    (htr : ∀ a, h.strings.lookup (utf16 "tr") = some a → a ≠ lang)
    (haz : ∀ a, h.strings.lookup (utf16 "az") = some a → a ≠ lang)
    (hlt : ∀ a, h.strings.lookup (utf16 "lt") = some a → a ≠ lang) :
    Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».id) [.ref (.addr a), .ref (.addr loc)] h)
      (.returned (some (.ref (.addr ((interned3 h).size + 1)))) (lowHeap (interned3 h) data)) := by
  obtain ⟨fs, hobj, h0, _⟩ := hf.obj
  refine runs_virtual_of_select hobj rfl (GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».at_prog env) rfl ((GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step, GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step_b0]
  refine ARun.callRet (isLatin1_runs (strProg_http env) hr hf) rfl ?_
  simp only [decide_true, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step, GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step_b3, Heap.withField, Heap.withObj, hobj, h0, RetTy.proj]
  refine ARun.callRet (latin1Lower_caps env hr hL hU hsys hf.arr hf.small hbv hascii hfi hpre h65 h90 hl hl0 hb hb0 hlang
    htr haz hlt) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step, GenHttp.java_lang_String.«toLowerCase_Ljava_util_Locale_Ljava_lang_String».step_b14]
  exact ARun.halt

/-- What `toLowerCase` gives: a `LATIN1` string of the lowered bytes, its hash not yet computed. -/
theorem lowHeap_str (H : Heap) (data : Array I32) (hs : data.size < 2 ^ 31) :
    StrFields (lowHeap H data) (H.size + 1) H.size 0#32 (lowered data) ∧
    Specs.JDKSubstring.Unhashed (lowHeap H data) (H.size + 1) := by
  obtain ⟨l0, l1, -, -, -, -, -⟩ := lowHeap_facts H data
  refine ⟨⟨⟨_, l1, rfl, rfl⟩, l0, Or.inl rfl, by rw [lowered_size]; exact hs, fun e => absurd e (by decide)⟩, ⟨_, l1, rfl, rfl⟩⟩

end Specs.HttpCaps
