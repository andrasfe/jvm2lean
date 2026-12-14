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

/-- What `addHeaderFromString` leaves for a name with capitals, the parser's map new: as `Filed`,
    but the map's key is the lowered name, a new string at `b + 1` (its bytes at `b`), after the
    strings `toLowerCase` interned; the table, list, node and the list's array follow it. -/
structure FiledC (h' : Heap) (n b p m : Nat) (pfs mfs : Array Value) (mc : I32) (S : I64) (D : Array I32)
    (idx L E : Nat) : Prop where
  parser : h'.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L)))))
  map : h'.get? m = some (.obj 3539 (mapAfter mfs (b + 2) mc))
  table : h'.get? (b + 2) = some (.rarr (.cls 3548) ((Array.replicate 16 .null).setIfInBounds
    ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx))).toNat (.addr (b + 4))))
  node : h'.get? (b + 4) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx)))
    (.addr (b + 1)) (.addr (b + 3)) .null))
  name : StrFields h' (b + 1) b 0#32 (lowered (Specs.JDKSubstring.ranged D 0 idx))
  list : h'.get? (b + 3) = some (.obj 3417 #[.int 1#32, .ref (.addr (b + 5)), .int 1#32])
  elems : h'.get? (b + 5) = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr (n + 4))))
  value : StrFields h' (n + 4) (n + 5) 0#32
    (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)

theorem tchar_lt : ∀ c ∈ tchars, c < 128 := by decide

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`addHeaderFromString(line)`** on a header line whose name has capitals (the first at `fi`),
    the parser's map new: as `addHeaderFromString_runs`, but the name is filed lowered (a new
    string, `toLowerCase_caps`), for a locale whose language is not `"tr"`, `"az"` or `"lt"`. -/
theorem addHeaderFromString_caps (env : Env) {h : Heap} {p m s sva e0 f loc bl lang : Nat} {MAX : I32} {S : I64}
    {mc : I32} {pfs mfs lfs bfs : Array Value} {D : Array I32} {idx L E fi : Nat}
    (hR : FieldReady h e0 f loc MAX) (hU : UpperReady h)
    (hp : h.get? p = some (.obj 12176 pfs)) (hp4 : pfs[4]? = some (.ref (.addr m))) (hp5 : pfs[5]? = some (.long S))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hs : StrFields h s sva 0#32 D) (hbv : ByteVals D)
    (hcolon : ubyte D idx = 58) (hidx : 1 ≤ idx) (hidxn : idx + 1 < D.size)
    (hname : ∀ i < idx, ubyte D i ∈ tchars)
    (hfi : fi < idx) (hpre : ∀ i < fi, NoCap (ubyte D i)) (h65 : 65 ≤ ubyte D fi) (h90 : ubyte D fi ≤ 90)
    (hloc : h.get? loc = some (.obj 3624 lfs)) (hloc0 : lfs[0]? = some (.ref (.addr bl)))
    (hbl : h.get? bl = some (.obj 6709 bfs)) (hbl0 : bfs[0]? = some (.ref (.addr lang))) (hlang : lang < h.size)
    (htr : ∀ a, h.strings.lookup (utf16 "tr") = some a → a ≠ lang)
    (haz : ∀ a, h.strings.lookup (utf16 "az") = some a → a ≠ lang)
    (hlt : ∀ a, h.strings.lookup (utf16 "lt") = some a → a ≠ lang)
    (hcut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) (hL : 1 ≤ L)
    (hval : ∀ i, L ≤ i → i < E → vchar (ubyte D (idx + 1 + i)))
    (hok : BitVec.sle MAX 0#32 = true ∨ BitVec.sle (lcmpVal (grown S idx (E - L)) (BitVec.signExtend 64 MAX)) 0#32 = true) :
    ∃ h' b, Runs (GenHttp.Prog env) (.invoke (.special «addHeaderFromString».id) [.ref (.addr p), .ref (.addr s)] h)
      (.returned none h') ∧ FiledC h' h.size b p m pfs mfs mc S D idx L E ∧ h.size + 6 ≤ b ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ p → x ≠ m → h'.get? x = h.get? x) := by
  have hps := get?_lt hp
  have hms := get?_lt hm
  have npm : p ≠ m := by intro e; rw [e, hm] at hp; cases hp
  have hn := hs.small
  obtain ⟨ws, hws, hw5, Dz, hw6, hDz⟩ := hR.parser
  -- (1) the colon
  have hidx' := colon_at hcolon (by omega) (fun i hi e => colon_not_tchar (e ▸ hname i hi))
  have hio := indexOf_units (strProg_http env) hR.sb.str hs hbv 58#32 (by decide)
  rw [hidx'] at hio
  -- (2) the name
  obtain ⟨hA, hsubA, hfA, frA, hszA, hunA⟩ :=
    Specs.JDKSubstring.substring_runs (subProg_http env) hR.sb hs 0 idx (Or.inr (by omega)) (by omega) (by omega)
  have hsA : StrFields hA s sva 0#32 D := hs.keep (frA.below s (get?_lt (hs.obj.choose_spec.1)))
    (frA.below sva (get?_lt hs.arr))
  have hpA : hA.get? p = some (.obj 12176 pfs) := by rw [frA.below p hps]; exact hp
  have hmA : hA.get? m = some (.obj 3539 mfs) := by rw [frA.below m hms]; exact hm
  have hRA : FieldReady hA e0 f loc MAX := hR.keep hp hm frA.statics frA.done (fun x hx _ _ => frA.below x hx)
  have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; omega
  have hNu : ∀ i < idx, ubyte (Specs.JDKSubstring.ranged D 0 idx) i = ubyte D i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by omega)]; simp
  have hNt : ∀ c ∈ fieldUnits 0#32 (Specs.JDKSubstring.ranged D 0 idx), c ∈ tchars := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := mem_units hc; rw [hNs] at hi; rw [hNu i hi]; exact hname i hi
  have hEmpty := isEmpty_runs env hfA (by omega)
  have hValidN := isValidName_runs env hRA.sb.str hRA.tchar hfA (by omega) hNt
  -- (3) the value
  obtain ⟨hB, hsubB, hfB, frB, hszB, hunB⟩ := substring1_runs env hRA.sb hsA (idx + 1) (by omega) hidxn
  have hpB : hB.get? p = some (.obj 12176 pfs) := by rw [frB.below p (by rw [hszA]; omega)]; exact hpA
  have hmB : hB.get? m = some (.obj 3539 mfs) := by rw [frB.below m (by rw [hszA]; omega)]; exact hmA
  have hRB : FieldReady hB e0 f loc MAX := hRA.keep hpA hmA frB.statics frB.done (fun x hx _ _ => frB.below x hx)
  have hfAB : StrFields hB h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfA.keep (frB.below _ (by rw [hszA]; omega)) (frB.below _ (by rw [hszA]; omega))
  obtain ⟨hC, htrim, hfC, frC, hszC, hunC⟩ := trim_cut env hRB.sb hfB hcut (Or.inl (by omega))
  have hpC : hC.get? p = some (.obj 12176 pfs) := by rw [frC.below p (by rw [hszB, hszA]; omega)]; exact hpB
  have hmC : hC.get? m = some (.obj 3539 mfs) := by rw [frC.below m (by rw [hszB, hszA]; omega)]; exact hmB
  have hRC : FieldReady hC e0 f loc MAX := hRB.keep hpB hmB frC.statics frC.done (fun x hx _ _ => frC.below x hx)
  have hfAC : StrFields hC h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfAB.keep (frC.below _ (by rw [hszB, hszA]; omega)) (frC.below _ (by rw [hszB, hszA]; omega))
  have hunAC : Specs.JDKSubstring.Unhashed hC h.size := by
    obtain ⟨fs, o, r⟩ := hunA
    exact ⟨fs, by rw [frC.below _ (by rw [hszB, hszA]; omega), frB.below _ (by rw [hszA]; omega)]; exact o, r⟩
  have hVs : (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size = E - L := by
    rw [ranged_size]
  have hVu : ∀ i < E - L, ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) i =
      ubyte D (idx + 1 + (L + i)) := by
    intro i hi
    have hle := hcut.le; rw [ranged_size] at hle
    rw [ubyte_ranged _ _ _ _ hi (by rw [ranged_size]; omega), ubyte_ranged _ _ _ _ (by omega) (by omega)]
  have hVv : ∀ c ∈ fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E),
      vchar c := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := mem_units hc; rw [hVs] at hi; rw [hVu i hi]
    exact hval (L + i) (by omega) (by omega)
  have hValidV := isValidValue_runs env hRC.sb.str hRC.vchar hfC hVv
  -- (4) the size; the parser keeps it
  have hszB' : hB.size = h.size + 4 := by rw [hszB, hszA]
  have hszC' : hC.size = h.size + 6 := by rw [hszC, hszB']
  obtain ⟨hD, eD⟩ : ∃ x, x = hC.put p (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))) := ⟨_, rfl⟩
  have hpD : hD.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))) := by
    rw [eD]; exact get?_put_self (by rw [hszC']; omega)
  have hpD4 : (pfs.setIfInBounds 5 (.long (grown S idx (E - L))))[4]? = some (.ref (.addr m)) := by
    rw [setIf_other (by decide)]; exact hp4
  have hmD : hD.get? m = some (.obj 3539 mfs) := by rw [eD, get?_put_ne (Ne.symm npm)]; exact hmC
  have hsD : hD.statics = h.statics := by rw [eD]; exact frC.statics.trans (frB.statics.trans frA.statics)
  have hdD : hD.done = h.done := by rw [eD]; exact frC.done.trans (frB.done.trans frA.done)
  have hszD : hD.size = h.size + 6 := by rw [eD, size_put, hszC']
  have hRD : FieldReady hD e0 f loc MAX := hRC.keep hpC hmC (by rw [eD]; rfl) (by rw [eD]; rfl)
    (fun x _ hxp _ => by rw [eD, get?_put_ne hxp])
  have hfAD : StrFields hD h.size (h.size + 1) 0#32 (Specs.JDKSubstring.ranged D 0 idx) :=
    hfAC.keep (by rw [eD, get?_put_ne (by omega)]) (by rw [eD, get?_put_ne (by omega)])
  have hfCD : StrFields hD hB.size (hB.size + 1) 0#32
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) :=
    hfC.keep (by rw [eD, get?_put_ne (by rw [hszB']; omega)]) (by rw [eD, get?_put_ne (by rw [hszB']; omega)])
  obtain ⟨nfs, hnobj, hn2, hn3⟩ : Specs.JDKSubstring.Unhashed hD h.size := by
    obtain ⟨fs, o, r⟩ := hunAC; exact ⟨fs, by rw [eD, get?_put_ne (by omega)]; exact o, r⟩
  -- (5) the name in lower case: a new string; the lambda's object
  have hND : ∀ x, x < h.size → x ≠ p → hD.get? x = h.get? x := fun x hx hxp => by
    rw [eD, get?_put_ne hxp, frC.below x (by rw [hszB, hszA]; omega), frB.below x (by rw [hszA]; omega), frA.below x hx]
  have hstrD : hD.strings = h.strings := by rw [eD]; exact frC.strings.trans (frB.strings.trans frA.strings)
  have hmiD : hD.mirrors = h.mirrors := by rw [eD]; exact frC.mirrors.trans (frB.mirrors.trans frA.mirrors)
  have hUD : UpperReady hD := by
    obtain ⟨uvs, uba, uB, u1, u2, u3, u4⟩ := hU
    exact ⟨uvs, uba, uB, by simp only [Heap.staticsOf?, hsD]; exact u1, u2,
      by rw [hND uba (get?_lt u3) (ne_iarr u3 hp)]; exact u3, u4⟩
  have hlocD : hD.get? loc = some (.obj 3624 lfs) := by rw [hND loc (get?_lt hloc) (ne_obj hloc hp (by decide))]; exact hloc
  have hblD : hD.get? bl = some (.obj 6709 bfs) := by rw [hND bl (get?_lt hbl) (ne_obj hbl hp (by decide))]; exact hbl
  have hNbv : ByteVals (Specs.JDKSubstring.ranged D 0 idx) := byteVals_ranged hbv 0 idx (by omega) (by omega)
  have hNa : ∀ j < (Specs.JDKSubstring.ranged D 0 idx).size, ubyte (Specs.JDKSubstring.ranged D 0 idx) j < 128 := by
    intro j hj; rw [hNs] at hj; rw [hNu j hj]; exact tchar_lt _ (hname j hj)
  have hlow := toLowerCase_caps env hRD.sb.str hRD.lower hUD hRD.sb.system hfAD hNbv hNa (fi := fi) (by rw [hNs]; exact hfi)
    (fun i hi => by rw [hNu i (by omega)]; exact hpre i hi) (by rw [hNu fi hfi]; exact h65) (by rw [hNu fi hfi]; exact h90)
    hlocD hloc0 hblD hbl0 (by rw [hszD]; omega) (by rw [hstrD]; exact htr) (by rw [hstrD]; exact haz) (by rw [hstrD]; exact hlt)
  obtain ⟨i1, i2, i3, i4, i5⟩ := interned3_facts hD
  obtain ⟨l0, l1, l2, l3, l4, l5, l6⟩ := lowHeap_facts (interned3 hD) (Specs.JDKSubstring.ranged D 0 idx)
  obtain ⟨keyS, keyU⟩ := lowHeap_str (interned3 hD) (Specs.JDKSubstring.ranged D 0 idx) (by rw [hNs]; omega)
  obtain ⟨b0, eb0⟩ : ∃ y, y = (interned3 hD).size := ⟨_, rfl⟩
  obtain ⟨HL, eHL⟩ : ∃ y, y = lowHeap (interned3 hD) (Specs.JDKSubstring.ranged D 0 idx) := ⟨_, rfl⟩
  rw [← eHL] at hlow l0 l1 l2 l3 l4 l5 l6 keyS keyU
  rw [← eb0] at hlow l0 l1 l2 l3 keyS keyU
  rw [← eb0] at i4
  have kL : ∀ x, x < hD.size → HL.get? x = hD.get? x := fun x hx => by rw [l3 x (by omega), i5 x hx]
  have hsL : HL.statics = h.statics := by rw [l4, i1, hsD]
  have hdL : HL.done = h.done := by rw [l5, i2, hdD]
  have hmiL : HL.mirrors = h.mirrors := by rw [l6, i3, hmiD]
  have hRL : FieldReady HL e0 f loc MAX := hRD.keep hpD hmD (by rw [l4, i1]) (by rw [l5, i2]) (fun x hx _ _ => kL x hx)
  obtain ⟨lvs, ffs, hl, hl0, hfo⟩ := hRL.lam
  have hmake := make_cached env hl hl0
  -- (6) the map
  have hP12 : HL.started 12176 = true := by
    rw [started_of hsL hdL]; simp [Heap.started, hws]
  obtain ⟨nfs, hnobj, hn2, hn3⟩ := keyU
  have hmL : HL.get? m = some (.obj 3539 mfs) := by rw [kL m (by rw [hszD]; omega)]; exact hmD
  have hLs : HL.size = b0 + 2 := l2
  obtain ⟨hE, hcia, hEm, hEtab, hEL, hEN, hEname, hEkeep, hEs, hEst, hEd, hEmi⟩ :=
    computeIfAbsent_new env hRL.sb.str hRL.arrays hRL.byte hRL.hashMap hRL.node hP12 hRL.list keyS hnobj hn2 hn3
      hmL hm2 hm4 hm5 hm6 hmsz hfo _ rfl
  -- (7) the value into the new list
  obtain ⟨vfs, hvobj, _⟩ := hfCD.obj
  have hvE : hE.get? hB.size = some (.obj 1 vfs) := by
    rw [hEkeep _ (by rw [hLs]; omega) (by rw [hszB']; omega) (by rw [hszB']; omega), kL _ (by rw [hszD, hszB']; omega)]
    exact hvobj
  have hLE : ListReady hE e0 := by
    obtain ⟨lws, hlw, hlw3, he0⟩ := hRL.list
    have he0s := get?_lt he0
    refine ⟨lws, by simp only [Heap.staticsOf?, hEst] at hlw ⊢; exact hlw, hlw3, ?_⟩
    rw [hEkeep _ he0s (by intro e; rw [e, hmL] at he0; cases he0) (by intro e; rw [e, hnobj] at he0; cases he0)]
    exact he0
  have hMathE : hE.started 2251 = true := by rw [started_of hEst hEd]; exact hRL.sb.math
  have hadd := add_empty env hLE hMathE (b := HL.size + 1) (mc := 0#32) (by rw [hEL]; rfl) hvE
  have hNl : lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 (lowered (Specs.JDKSubstring.ranged D 0 idx)).size = lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx := by
    rw [lowered_size, hNs]
  have hFiled : FiledC (addedHeap (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (HL.size + 1) hB.size e0
      (0#32 + 1#32)) h.size b0 p m pfs mfs mc S D idx L E := by
    have hEs' : hE.size = b0 + 5 := by rw [hEs, hLs]
    have hE's : (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))).size = b0 + 5 := by rw [size_put, hEs']
    have hLs1 : HL.size + 1 < (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))).size := by rw [hE's, hLs]; omega
    have keepF : ∀ x, x < hE.size → x ≠ HL.size + 1 →
        (addedHeap (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (HL.size + 1) hB.size e0
          (0#32 + 1#32)).get? x = hE.get? x := by
      intro x hx hxL
      rw [addedHeap_get_ne hxL (by rw [size_put]; exact hx), get?_put_ne hxL]
    have keepL : ∀ x, x < HL.size → x ≠ m → x ≠ b0 + 1 →
        (addedHeap (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (HL.size + 1) hB.size e0
          (0#32 + 1#32)).get? x = HL.get? x := by
      intro x hx hxm hxn
      rw [keepF x (by rw [hEs]; omega) (by omega), hEkeep x hx hxm hxn]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keepL p (by rw [hLs]; have := get?_lt hpD; rw [hszD] at this; omega) npm (by have := get?_lt hpD; omega),
        kL p (get?_lt hpD)]; exact hpD
    · rw [keepF m (by rw [hEs']; omega) (by rw [hLs]; omega), hEm, hLs]
    · rw [keepF _ (by rw [hEs']; omega) (by rw [hLs]; omega), show b0 + 2 = HL.size by rw [hLs], hEtab, hNl, hLs]
    · rw [show b0 + 4 = HL.size + 2 by rw [hLs], keepF _ (by rw [hEs']; omega) (by omega), hEN, hNl, hLs]
    · obtain ⟨fs, hfo', hf0, hf1⟩ := keyS.obj
      rw [hnobj] at hfo'; cases hfo'
      refine ⟨⟨hashed nfs (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 (lowered (Specs.JDKSubstring.ranged D 0 idx)).size)), ?_,
        by rw [hashed_0]; exact hf0, by rw [hashed_1]; exact hf1⟩, ?_, keyS.coder01, keyS.small, keyS.even⟩
      · rw [keepF _ (by rw [hEs']; omega) (by rw [hLs]; omega)]; exact hEname
      · rw [keepL _ (by rw [hLs]; omega) (by have := get?_lt hmD; rw [hszD] at this; omega) (by omega)]; exact keyS.arr
    · rw [show b0 + 3 = HL.size + 1 by rw [hLs], addedHeap_get_b hLs1, hE's]; rfl
    · rw [show b0 + 5 = (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))).size by rw [hE's],
        addedHeap_get_arr hLs1, hszB']
    · rw [show h.size + 4 = hB.size by rw [hszB'], show h.size + 5 = hB.size + 1 by rw [hszB']]
      refine hfCD.keep ?_ ?_
      · rw [keepL _ (by rw [hLs]; omega) (by rw [hszB']; omega) (by rw [hszB']; omega), kL _ (by rw [hszD, hszB']; omega)]
      · rw [keepL _ (by rw [hLs]; omega) (by rw [hszB']; omega) (by rw [hszB']; omega), kL _ (by rw [hszD, hszB']; omega)]
  -- the run
  have hEs'' : hE.size = b0 + 5 := by rw [hEs, hLs]
  refine ⟨addedHeap (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (HL.size + 1) hB.size e0 (0#32 + 1#32), b0,
    runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_), hFiled,
    by rw [← hszD]; exact i4, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [addedHeap]; show hE.statics = h.statics; rw [hEst, hsL]
  · simp only [addedHeap]; show hE.done = h.done; rw [hEd, hdL]
  · simp only [addedHeap]; show hE.mirrors = h.mirrors; rw [hEmi, hmiL]
  · simp only [addedHeap, size_put, size_alloc]; omega
  · intro x hx hxp hxm
    rw [addedHeap_get_ne (by rw [hLs]; omega) (by rw [size_put]; omega), get?_put_ne (by rw [hLs]; omega),
      hEkeep x (by rw [hLs]; omega) hxm (by omega), kL x (by rw [hszD]; omega), hND x hx hxp]
  simp only [AReaches, «addHeaderFromString».step, «addHeaderFromString».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hws])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hws, hw6, RetTy.proj, noassert hDz, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b10]
  refine ARun.callRet hio rfl ?_
  have hni : decide (indexResult (some idx) = (-1#32 : I32)) = false := by
    apply decide_eq_false; simp only [indexResult]; intro e
    have := congrArg BitVec.toNat e; simp [BitVec.toNat_ofNat] at this; omega
  rw [hni]
  simp only [Bool.not_false, Bool.cond_true, indexResult]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b18]
  refine ARun.callRet (show Runs _ (.invoke _ [_, .int (BitVec.ofNat 32 0), _] h) _ from hsubA) rfl ?_
  refine ARun.callRet hEmpty rfl ?_
  simp only [decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b27]
  refine ARun.callRet hValidN rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b40, Specs.JDKBuffer.ofNat_add]
  refine ARun.callRet hsubB rfl ?_
  rw [hszA]
  refine ARun.callRet (show Runs _ (.invoke _ [.ref (.addr (h.size + 2))] hB) _ by rw [← hszA]; exact htrim) rfl ?_
  rw [hszB']
  refine ARun.callRet (show Calls _ _ _ [.ref (.addr (h.size + 4))] hC _ by rw [← hszB']; exact hValidV) rfl ?_
  simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  have hlenN := length_runs (strProg_http env) hRC.sb.str hfAC
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged D 0 idx)).length = idx by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hNs] at hlenN
  have hfC' := hfC; rw [hszB'] at hfC'
  have hlenV := length_runs (strProg_http env) hRC.sb.str hfC'
  rw [show (fieldUnits 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)).length = E - L by
    rw [fieldUnits_length (Or.inl rfl)]; simpa using hVs] at hlenV
  have hwsC : hC.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?, frC.statics, frB.statics, frA.statics]; exact hws
  simp only [«addHeaderFromString».step, «addHeaderFromString».step_b64, Heap.withField, Heap.withObj, hpC, hp5, RetTy.proj]
  refine ARun.callRet hlenN rfl ?_
  refine ARun.callRet hlenV rfl ?_
  refine ARun.callRet (newSize_runs env hwsC hw5 hok) rfl ?_
  simp only [Heap.withObj, hpC]
  rw [← eD]
  simp only [Heap.withField, Heap.withObj, hpD, hpD4, RetTy.proj]
  obtain ⟨cs, hcs, hcs15⟩ := hRD.locale
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hcs])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hcs, hcs15, RetTy.proj]
  refine ARun.callRet hlow rfl ?_
  refine ARun.callRet hmake rfl ?_
  refine ARun.callRet hcia rfl ?_
  simp only [Heap.withAssignable, Heap.tyOf?, hEL, show (GenHttp.Prog env).subTy (.cls 3417) (.cls 3622) = true from rfl,
    Bool.cond_true]
  rw [hszB'] at hadd
  exact ARun.callRet hadd rfl ARun.halt

/-- What `addHeaderFromString_caps` needs of the line `D`: as `AddPre`, but the name's first capital
    is at `fi`. -/
structure AddPreC (D : Array I32) (idx L E : Nat) (MAX : I32) (S : I64) (fi : Nat) : Prop where
  bv : ByteVals D
  colon : ubyte D idx = 58
  one : 1 ≤ idx
  lt : idx + 1 < D.size
  name : ∀ i < idx, ubyte D i ∈ tchars
  fiLt : fi < idx
  pre : ∀ i < fi, NoCap (ubyte D i)
  c65 : 65 ≤ ubyte D fi
  c90 : ubyte D fi ≤ 90
  cut : Cut (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E
  l1 : 1 ≤ L
  val : ∀ i, L ≤ i → i < E → vchar (ubyte D (idx + 1 + i))
  ok : BitVec.sle MAX 0#32 = true ∨ BitVec.sle (lcmpVal (grown S idx (E - L)) (BitVec.signExtend 64 MAX)) 0#32 = true

/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a CR, with the field's line `cs`
    in the builder and the parser's map new: the line is filed (`addHeaderFromString`), the
    builder is a new one, the state becomes `HEADER_FOUND_CR_LF_CR` (static 11); the buffer moves
    past the CR. -/
theorem resumeOrSecondCR_crC (env : Env) {h : Heap} {p sbA va b hb m e0 f loc bl lang : Nat} {cs : List Nat}
    {pfs vs' fs mfs lfs bfs : Array Value} {S : I64} {MAX mc : I32} {pos lim off : Nat} {data : Array I32} {xcr : Ref}
    {idx L E fi : Nat}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hU : UpperReady h)
    (hloc : h.get? loc = some (.obj 3624 lfs)) (hloc0 : lfs[0]? = some (.ref (.addr bl)))
    (hbl : h.get? bl = some (.obj 6709 bfs)) (hbl0 : bfs[0]? = some (.ref (.addr lang))) (hlang : lang < h.size)
    (htr : ∀ a, h.strings.lookup (utf16 "tr") = some a → a ≠ lang)
    (haz : ∀ a, h.strings.lookup (utf16 "az") = some a → a ≠ lang)
    (hlt3 : ∀ a, h.strings.lookup (utf16 "lt") = some a → a ≠ lang)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null))
    (hm4 : mfs[4]? = some (.int 0#32)) (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32))
    (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hx11 : vs'[11]? = some (.ref xcr)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPreC D idx L E MAX S fi) :
    ∃ h' HA D kb, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ FiledC HA (h.size + 4) kb p m (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) mfs mc S D idx L E ∧
      h.size + 10 ≤ kb ∧
      h' = HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → h'.get? a = h.get? a) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  obtain ⟨npb, nbs, nbv, nhs, nhv⟩ := hne'
  have hps := get?_lt hP.obj
  have hms := get?_lt hm
  have npm : p ≠ m := ne_obj hP.obj hm (by decide)
  have nbm : b ≠ m := ne_obj hB.obj hm (by decide)
  -- (1) the CR
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have k1 : ∀ x, x ≠ b → h1.get? x = h.get? x := fun x hx => by rw [e1, advanced, get?_put_ne hx]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p npb]; exact hP.obj
  have hsb1 : SB h1 sbA va cs := hsb.frame (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) sb.toString()
  obtain ⟨H2, D, hts, hsf2, hu, fr2, hsz2, hbytes⟩ := sb_toString (sbProg_http env) hr1 hsb1 hne
  have hRep : Rep D cs := ⟨hu, hbytes⟩
  have hA := hpre D hRep
  have hr2 : SBReady H2 := hr1.of_statics fr2.statics fr2.done
  -- (3) new StringBuilder(), into field 0
  obtain ⟨fr3, hsz3⟩ := sbMade_frame H2
  obtain ⟨H4, eH4⟩ : ∃ y, y = (sbMade H2).put p (.obj 12176 (pfs.setIfInBounds 0 (.ref (.addr H2.size)))) := ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 2 := by rw [hsz2, s1]
  have sH4 : H4.size = h.size + 4 := by rw [eH4, size_put, hsz3, sH2]
  have k4 : ∀ x, x < h.size → x ≠ p → x ≠ b → H4.get? x = h.get? x := fun x hx hxp hxb => by
    rw [eH4, get?_put_ne hxp, fr3.below x (by omega), fr2.below x (by rw [s1]; exact hx), k1 x hxb]
  have st4 : H4.statics = h.statics ∧ H4.done = h.done ∧ H4.mirrors = h.mirrors := by
    rw [eH4]; refine ⟨?_, ?_, ?_⟩
    · show (sbMade H2).statics = h.statics; rw [fr3.statics, fr2.statics, e1]; rfl
    · show (sbMade H2).done = h.done; rw [fr3.done, fr2.done, e1]; rfl
    · show (sbMade H2).mirrors = h.mirrors; rw [fr3.mirrors, fr2.mirrors, e1]; rfl
  have hR4 : FieldReady H4 e0 f loc MAX := hR.keepG hP.obj hB.obj (by decide) (by decide) (by decide) (by decide)
    st4.1 st4.2.1 (fun x hx hxp hxb => k4 x hx hxp hxb)
  have h4p : H4.get? p = some (.obj 12176 (pfs.setIfInBounds 0 (.ref (.addr H2.size)))) := by
    rw [eH4]; exact get?_put_self (by rw [hsz3]; have := fr2.grows; omega)
  have h4m : H4.get? m = some (.obj 3539 mfs) := by rw [k4 m hms (Ne.symm npm) (Ne.symm nbm)]; exact hm
  have hs4 : StrFields H4 h.size (h.size + 1) 0#32 D := by
    have := hsf2; rw [s1] at this
    exact this.keep (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
      (by rw [eH4, get?_put_ne (by omega), fr3.below _ (by omega)])
  -- (4) addHeaderFromString(line)
  have g4 : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 →
      H4.get? a = some (.obj c fs') := fun ha h1 h2 => by
    rw [k4 _ (get?_lt ha) (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2)]; exact ha
  have hU4 : UpperReady H4 := by
    obtain ⟨uvs, uba, uB, u1, u2, u3, u4⟩ := hU
    exact ⟨uvs, uba, uB, by simp only [Heap.staticsOf?, st4.1]; exact u1, u2,
      by rw [k4 uba (get?_lt u3) (ne_iarr u3 hP.obj) (ne_iarr u3 hB.obj)]; exact u3, u4⟩
  have hstr4 : H4.strings = h.strings := by
    rw [eH4]; show (sbMade H2).strings = h.strings; rw [fr3.strings, fr2.strings, e1]; rfl
  obtain ⟨HA, kb, rA, filed, hkb, sA, dA, mA, gA, kA⟩ := addHeaderFromString_caps env hR4 hU4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hmsz
    hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.fiLt hA.pre hA.c65 hA.c90 (g4 hloc (by decide) (by decide)) hloc0
    (g4 hbl (by decide) (by decide)) hbl0 (by rw [sH4]; omega) (by rw [hstr4]; exact htr) (by rw [hstr4]; exact haz)
    (by rw [hstr4]; exact hlt3) hA.cut hA.l1 hA.val hA.ok
  rw [sH4, sH2] at filed
  rw [sH4] at hkb
  have hAp : HA.get? p = some (.obj 12176 ((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L))))) := filed.parser
  have hpsA : p < HA.size := get?_lt hAp
  refine ⟨HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))), HA, D, kb, ?_, hRep, filed, by omega, rfl, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b10]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [hc, ← e1]
    simp only [show decide (BitVec.ofNat 32 13 = 13#32) = true by decide, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b20, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet (sb_length (sbProg_http env) hsb1 9767 (sbProg_http env).sbLengthSel) rfl ?_
    have hl0 : 0 < cs.length := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
    simp only [show BitVec.sle (BitVec.ofNat 32 cs.length) 0#32 = false by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' _ _ (by have := hsb.short; omega) (by omega)];
      simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b24, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr2.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr2) rfl ?_
    simp only [Heap.withObj, fr3.below p (by have := fr2.grows; omega), fr2.below p (by rw [s1]; exact hps), h1p]
    rw [← eH4]
    rw [s1]
    refine ARun.callRet rA rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b36, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    have hstA : HA.staticsOf? 12181 = some vs' := by simp only [Heap.staticsOf?, sA, st4.1]; exact hP.st
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b39]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hstA])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hstA, hx11, RetTy.proj, Heap.withObj, hAp, sH2]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b115]
    exact ARun.halt
  · have hbl := get?_lt hB.obj
    have hhbl := get?_lt hB.fdata
    have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
    have nmhb : m ≠ hb := by intro e; have := hB.fdata; rw [← e, hm] at this; cases this
    have back : ∀ x, x < h.size → x ≠ p → x ≠ m →
        (HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr)))).get? x = h1.get? x := fun x hx hxp hxm => by
      rw [get?_put_ne hxp, kA x (by rw [sH4]; omega) hxp hxm, eH4, get?_put_ne hxp, fr3.below x (by omega),
        fr2.below x (by rw [s1]; exact hx)]
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b hbl (Ne.symm npb) nbm, e1]
    · rw [back hb hhbl (Ne.symm nphb) (Ne.symm nmhb), e1]
  · have hsbm := sbMade_sb H2
    rw [sH2] at hsbm
    refine hsbm.frame ?_ ?_
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
  · simp only [Heap.put]; rw [sA, st4.1]
  · simp only [Heap.put]; rw [dA, st4.2.1]
  · simp only [Heap.put]; rw [mA, st4.2.2]
  · rw [size_put]; have := gA; omega
  · intro a ha hap hab ham
    rw [get?_put_ne hap, kA a (by rw [sH4]; omega) hap ham, k4 a ha hap hab]


theorem lowc_gt : ∀ c : Fin 128, 32 < c.val → 32 < lowc c.val := by decide

theorem ubyte_lowered {d : Array I32} {j : Nat} (hj : j < d.size) (ha : ubyte d j < 128) :
    ubyte (lowered d) j = lowc (ubyte d j) := by
  have hl := lowc_lt ⟨ubyte d j, ha⟩
  simp only at hl
  have hg : (lowered d).getD j 0#32 = BitVec.ofNat 32 (lowc (ubyte d j)) := by
    simp [lowered, Array.getD, hj, ubyte]
  show ((lowered d).getD j 0#32).toNat % 256 = lowc (ubyte d j)
  rw [hg, BitVec.toNat_ofNat]
  generalize lowc (ubyte d j) = x at hl ⊢
  omega

/-- What `of_one` needs, from a field filed under its lowered name (`FiledC`) and the classes. -/
theorem oneReady_of_filedC {H : Heap} {n kb p m filt e0 cmp noh mo mt mu fi : Nat} {pfsA mfs ffs cfs : Array Value}
    {mc MAX : I32} {S : I64} {D : Array I32} {idx L E : Nat} {xE : Ref}
    (hF : FiledC H n kb p m pfsA mfs mc S D idx L E) (hA : AddPreC D idx L E MAX S fi) (hmsz : 7 ≤ mfs.size)
    (hOf : OfReady H e0 cmp noh) (a1 : H.started 12763 = true) (a2 : H.started 2251 = true)
    (a3 : H.started 11886 = true) (a4 : H.started 3417 = true) (a5 : H.started 3582 = true)
    (a6 : H.started 3588 = true) (a7 : H.started 3424 = true) (a8 : H.started 2322 = true)
    (a9 : H.started 3745 = true) (a10 : H.started 3440 = true) (a11 : H.started 3467 = true)
    (hr : StringReady H) (hf : H.get? filt = some (.obj 12764 ffs)) (hc : H.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs H xE) (hmo : H.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : H.mirrors.lookup (.cls 3742) = some mt) (hmu : H.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    OneReady H m filt (kb + 1) (n + 4) xE := by
  have hNs : (Specs.JDKSubstring.ranged D 0 idx).size = idx := by rw [ranged_size]; have := hA.lt; omega
  have hNu : ∀ i < idx, ubyte (Specs.JDKSubstring.ranged D 0 idx) i = ubyte D i := by
    intro i hi; rw [ubyte_ranged _ _ _ _ (by omega) (by have := hA.lt; omega)]; simp
  have hLs : (lowered (Specs.JDKSubstring.ranged D 0 idx)).size = idx := by rw [lowered_size, hNs]
  have hLu : ∀ i < idx, ubyte (lowered (Specs.JDKSubstring.ranged D 0 idx)) i = lowc (ubyte D i) := by
    intro i hi
    rw [ubyte_lowered (by rw [hNs]; exact hi) (by rw [hNu i hi]; exact tchar_lt _ (hA.name i hi)), hNu i hi]
  have hcut := hA.cut
  have hle := hcut.le; rw [ranged_size] at hle
  have hlt := hcut.lt
  have hVs : (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E).size = E - L := by
    rw [ranged_size]
  have hVu : ∀ i < E - L, ubyte (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) i =
      ubyte (Specs.JDKSubstring.ranged D (idx + 1) D.size) (L + i) := by
    intro i hi; rw [ubyte_ranged _ _ _ _ hi (by rw [ranged_size]; omega)]
  have hone := hA.one
  have g0 := tchar_gt (hA.name 0 (by omega))
  have g1 := tchar_gt (hA.name (idx - 1) (by omega))
  have t0 := tchar_lt _ (hA.name 0 (by omega))
  have t1 := tchar_lt _ (hA.name (idx - 1) (by omega))
  refine ⟨e0, cmp, noh, kb + 2, kb + 4, kb, kb + 3, kb + 5, n + 5, mo, mt, mu, _, mfs, ffs, cfs,
    lowered (Specs.JDKSubstring.ranged D 0 idx), Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E,
    (Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (n + 4)), mc, _, 1#32,
    hOf, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, hr, hf, hc, hF.map, hmsz, hF.table, and15_lt _, hF.node, hF.name,
    by rw [hLs]; omega, ?_, ?_, hF.list, hF.elems, by simp, by simp, by simp, hF.value, by rw [hVs]; omega, ?_, ?_,
    hX, hmo, hmt, hmu, hne⟩
  · rw [hLu 0 (by omega)]; exact lowc_gt ⟨_, t0⟩ g0
  · rw [hLs, hLu (idx - 1) (by omega)]; exact lowc_gt ⟨_, t1⟩ g1
  · rw [hVu 0 (by omega), Nat.add_zero]; exact hcut.first
  · rw [hVs, hVu (E - L - 1) (by omega), show L + (E - L - 1) = E - 1 by omega]; exact hcut.last

end Specs.HttpCaps
