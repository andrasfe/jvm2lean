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

/-- The interned `"tr"`, `"az"` and `"lt"`, if any, are not the language `lang`. -/
def LangSafe (h : Heap) (lang : Nat) : Prop :=
  (∀ a, h.strings.lookup (utf16 "tr") = some a → a ≠ lang) ∧ (∀ a, h.strings.lookup (utf16 "az") = some a → a ≠ lang) ∧
    (∀ a, h.strings.lookup (utf16 "lt") = some a → a ≠ lang)

theorem LangSafe.of_strings {h h' : Heap} {lang : Nat} (hs : LangSafe h lang) (e : h'.strings = h.strings) :
    LangSafe h' lang := by simp only [LangSafe, e]; exact hs

theorem intern_self (h : Heap) (s : String) : (h.intern s).2.strings.lookup (utf16 s) = some (h.intern s).1 := by
  unfold Heap.intern Heap.internUnits
  split
  · rename_i a ha; exact ha
  · simp [Heap.newStringUnits, List.lookup]

theorem langSafe_interned3 {h : Heap} {lang : Nat} (hl : lang < h.size) (hs : LangSafe h lang) :
    LangSafe (interned3 h) lang := by
  obtain ⟨t1, t2, t3⟩ := hs
  have s1 := intern_size (h := h) (s := "tr")
  have s2 := intern_size (h := (h.intern "tr").2) (s := "az")
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [interned3] at ha
    rw [intern_lookup (by decide), intern_lookup (by decide), intern_self] at ha
    cases ha; exact intern_ne hl t1
  · intro a ha
    simp only [interned3] at ha
    rw [intern_lookup (by decide), intern_self] at ha; cases ha
    exact intern_ne (by omega) (fun a' h' => by rw [intern_lookup (by decide)] at h'; exact t2 a' h')
  · intro a ha
    simp only [interned3] at ha
    rw [intern_self] at ha; cases ha
    exact intern_ne (by omega) (fun a' h' => by
      rw [intern_lookup (by decide), intern_lookup (by decide)] at h'; exact t3 a' h')


theorem lowHeap_strings (H : Heap) (data : Array I32) : (lowHeap H data).strings = H.strings := rfl

theorem addedHeap_strings (h : Heap) (b e e0 : Nat) (mc : I32) : (addedHeap h b e e0 mc).strings = h.strings := rfl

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
      (∀ x, x < h.size → x ≠ p → x ≠ m → h'.get? x = h.get? x) ∧
      (∀ lang, lang < h.size → LangSafe h lang → LangSafe h' lang) := by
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
  obtain ⟨hE, hcia, hEm, hEtab, hEL, hEN, hEname, hEkeep, hEs, hEst, hEd, hEmi, hEstr⟩ :=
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
    by rw [← hszD]; exact i4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [addedHeap]; show hE.statics = h.statics; rw [hEst, hsL]
  · simp only [addedHeap]; show hE.done = h.done; rw [hEd, hdL]
  · simp only [addedHeap]; show hE.mirrors = h.mirrors; rw [hEmi, hmiL]
  · simp only [addedHeap, size_put, size_alloc]; omega
  · intro x hx hxp hxm
    rw [addedHeap_get_ne (by rw [hLs]; omega) (by rw [size_put]; omega), get?_put_ne (by rw [hLs]; omega),
      hEkeep x (by rw [hLs]; omega) hxm (by omega), kL x (by rw [hszD]; omega), hND x hx hxp]
  · intro lng hl hs
    refine LangSafe.of_strings ?_ (show (addedHeap (hE.put (HL.size + 1) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (HL.size + 1) hB.size e0
      (0#32 + 1#32)).strings = HL.strings from (addedHeap_strings _ _ _ _ _).trans hEstr)
    rw [eHL]
    exact LangSafe.of_strings (langSafe_interned3 (by rw [hszD]; omega) (LangSafe.of_strings hs hstrD)) (lowHeap_strings _ _)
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
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → h'.get? a = h.get? a) ∧
      (∀ lang, lang < h.size → LangSafe h lang → LangSafe h' lang) := by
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
  obtain ⟨HA, kb, rA, filed, hkb, sA, dA, mA, gA, kA, lsA⟩ := addHeaderFromString_caps env hR4 hU4 h4p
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
      ?_, ?_, ?_⟩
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
  · intro lng hl hs
    exact LangSafe.of_strings (lsA lng (by rw [sH4]; omega) (LangSafe.of_strings hs hstr4)) rfl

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

open Specs.JDKInteger (DigitReady decVal) in
open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`parse(input)`** of a whole response head with one header field whose name has capitals (the
    first at `fi`), on a new parser: as `parse_oneField`, but the field is filed under its name
    lowered, a new string (`k`), for a locale whose language object (a string, not the interned
    `"tr"`, `"az"` or `"lt"`) is the parser's. `parse` returns true, and the parser holds the status
    line, the response code, `FINISHED`, no map, and as headers an `HttpHeaders` with that field. -/
theorem parse_oneFieldC (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu bl lang : Nat}
    {pos lim off n0 n idx L E fi : Nat} {lfs bfs langfs : Array Value} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    {xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX) (hUp : UpperReady h)
    (hloc : h.get? loc = some (.obj 3624 lfs)) (hloc0 : lfs[0]? = some (.ref (.addr bl)))
    (hbl : h.get? bl = some (.obj 6709 bfs)) (hbl0 : bfs[0]? = some (.ref (.addr lang)))
    (hlangO : h.get? lang = some (.obj 1 langfs))
    (htr : ∀ a, h.strings.lookup (utf16 "tr") = some a → a ≠ lang)
    (haz : ∀ a, h.strings.lookup (utf16 "az") = some a → a ≠ lang)
    (hlt3 : ∀ a, h.strings.lookup (utf16 "lt") = some a → a ≠ lang)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs h xE) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : h.mirrors.lookup (.cls 3742) = some mt) (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data)
    -- the status line, its CR LF
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hn016 : n0 < 16)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR LF; then CR LF
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13) (hlf1 : ubyte data (pos + n0 + 3 + n + 1 + off) = 10)
    (hcr2 : ubyte data (pos + n0 + 3 + n + 2 + off) = 13) (hlf2 : ubyte data (pos + n0 + 3 + n + 3 + off) = 10)
    (hroom : pos + n0 + n + 6 < lim) (hn16 : n + 1 < 16)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) →
      AddPreC D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) fi) :
    ∃ h' pf S1 va1 d1 hh k v D, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? ∧
      Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) ∧ OneHeader h' hh k v xE ∧
      (∃ ka, StrFields h' k ka 0#32 (lowered (Specs.JDKSubstring.ranged D 0 idx))) ∧
      StrFields h' v (v + 1) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n0 + n + 7) lim off data) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  have npb : p ≠ b := ne_obj hP.obj hB.obj (by decide)
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  obtain ⟨sbfs, sbo, -⟩ := hsb.obj
  obtain ⟨sbd, sbv, sbsz, -⟩ := hsb.arr
  have nps : p ≠ sbA := ne_obj hP.obj sbo (by decide)
  have npv : p ≠ va := by intro e; have := hP.obj; rw [e, sbv] at this; cases this
  have nbs : b ≠ sbA := ne_obj hB.obj sbo (by decide)
  have nbv : b ≠ va := by intro e; have := hB.obj; rw [e, sbv] at this; cases this
  have nhs : hb ≠ sbA := by intro e; have := hB.fdata; rw [e, sbo] at this; cases this
  -- the states
  obtain ⟨s0, -, v0, -, -⟩ := hS 0 (by omega)
  obtain ⟨s1, -, v1, -, -⟩ := hS 1 (by omega)
  obtain ⟨s2, -, v2, -, -⟩ := hS 2 (by omega)
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  obtain ⟨s4, -, v4, -, -⟩ := hS 4 (by omega)
  obtain ⟨s7, -, v7, -, -⟩ := hS 7 (by omega)
  obtain ⟨s8, -, v8, -, -⟩ := hS 8 (by omega)
  obtain ⟨s9, -, v9, -, -⟩ := hS 9 (by omega)
  obtain ⟨s10, -, v10, -, -⟩ := hS 10 (by omega)
  obtain ⟨s11, -, v11, -, -⟩ := hS 11 (by omega)
  obtain ⟨s12, -, v12, -, -⟩ := hS 12 (by omega)
  -- (0) `requireNonNull(input, "null input")`: the string is interned
  obtain ⟨iS, iD, iM, iG, iO⟩ := intern_facts h "null input"
  obtain ⟨hI, eI⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eI] at iS iD iM iG iO
  have soI : ∀ c, hI.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, iS]
  have kI : Kept h hI p b := ⟨iS, iD, fun a ha _ _ => iO a ha, iG, iM⟩
  have hSI : StatesOK hI vs := hS.keep (fun a fs ha => by rw [iO a (get?_lt ha)]; exact ha)
  have hpI : hI.get? p = some (.obj 12176 pfs) := by rw [iO p (get?_lt hP.obj)]; exact hP.obj
  have hBI : BufAt hI b hb fs pos lim off data :=
    hB.frame (iO b (get?_lt hB.obj)) (iO hb (get?_lt hB.fdata))
  have hsbI : SB hI sbA va [] := hsb.frame (iO sbA (get?_lt sbo)) (iO va (get?_lt sbv))
  have hRI : FieldReady hI e0 f loc MAX := hR.keep hP.obj hm iS iD (fun x hx _ _ => iO x hx)
  -- (1) INITIAL: the state becomes STATUS_LINE
  obtain ⟨H0, eH0⟩ : ∃ y, y = hI.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := ⟨_, rfl⟩
  have h0p : H0.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := by
    rw [eH0]; exact get?_put_self (get?_lt hpI)
  have k0 : ∀ a, a ≠ p → H0.get? a = hI.get? a := fun a hap => by rw [eH0, get?_put_ne hap]
  have hS0 : StatesOK H0 vs := hSI.keep (fun a fs ha => by rw [k0 a (ne_obj ha hpI (by decide))]; exact ha)
  have hB0 : BufAt H0 b hb fs pos lim off data := hBI.frame (k0 b (Ne.symm npb)) (k0 hb (Ne.symm nphb))
  have hsb0 : SB H0 sbA va [] := hsbI.frame (k0 sbA (Ne.symm nps)) (k0 va (Ne.symm npv))
  have st0 : H0.statics = h.statics := by rw [eH0]; exact iS
  have so0 : ∀ c, H0.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st0]
  -- (2) STATUS_LINE: the status line, up to its CR
  obtain ⟨H1, r1, sb1, ⟨fs1, B1⟩, h1p, st1, dn1, o1, mi1, str1⟩ := readResumeStatusLine_runs (n := n0) env
    (hRI.sb.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0 hB0 hsl hscr (by omega) (by simp; omega) (by simpa using hM0)
  simp only [List.nil_append] at sb1
  have sbH : h.get? sbA = some (.obj 2314 sbfs) := sbo
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a hap hab has hav, k0 a hap, iO a ha]
  have stH1 : H1.statics = h.statics := st1.trans st0
  have dnH1 : H1.done = h.done := by rw [dn1, eH0]; exact iD
  have soH1 : ∀ c, H1.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stH1]
  have hS1 : StatesOK H1 vs := hS.keep (fun a fs ha => by
    rw [kh1 a (get?_lt ha) (ne_obj ha hP.obj (by decide)) (ne_obj ha hB.obj (by decide)) (ne_obj ha sbo (by decide))
      (by intro e; rw [e, sbv] at ha; cases ha)]; exact ha)
  have hR1 : FieldReady H1 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv stH1 dnH1 kh1
  have hrD1 : DigitReady H1 := digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeed_runs env hR1.sb hrD1 hR1.arrays hl1 h1p (by simp; omega)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
      (by rw [soH1]; exact hP.st) v3 (by simpa using n12) v4 sb1 (by rw [hlenS]; exact hn0) hpre hdig h100 B1 (by omega)
      (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  rw [hlenS] at f2_5
  have soH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by
    simp only [Heap.staticsOf?, k2.statics, stH1]
  have hP2 : Parser H2 p nsb pfs2 ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) MAX vs :=
    ⟨h2p, f2_0, f2_5, ⟨ws, by rw [soH2]; exact hsp, hmax, D0, hD, hD0⟩, by rw [soH2]; exact hP.st⟩
  have hb1 : b < H1.size := get?_lt B1.obj
  have hhb1 : hb < H1.size := get?_lt B1.fdata
  have nbn : b ≠ nsb := by omega
  have nbv' : b ≠ nva := by omega
  have nhn : hb ≠ nsb := by omega
  have nhv' : hb ≠ nva := by omega
  have hS2 : StatesOK H2 vs := hS1.keep (fun a fs ha => by
    rw [k2.objs a (get?_lt ha) (ne_obj ha h1p (by decide)) (ne_obj ha B1.obj (by decide))]; exact ha)
  -- (4) STATUS_LINE_END: the field's first character
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, t3⟩ := maybeStartHeaders_char env (k2.sbReady hR1.sb) hP2 v7 hsb2 B2
    (by omega) (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp)
    (by simpa using hok) ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide)) (by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (5) HEADER: the rest of its line, up to its CR
  obtain ⟨H4, r4, af4, sb4, ⟨fs4, B4⟩, st4, dn4, o4, mi4, t4⟩ := readResumeHeader_runs (n := n) env
    ((k2.sbReady hR1.sb).of_statics st3 dn3) hP3 v8 sb3 B3 ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + off + i = pos + n0 + 3 + off + i by omega]; exact hline i hi)
    (by rw [show pos + n0 + 1 + 1 + 1 + off + n = pos + n0 + 3 + off + n by omega]; exact hcr) (by omega)
    (by simp; omega) (by simpa using hM)
  have hP4 := hP3.after af4 st4
  simp only [After] at af4
  rw [setIf_twice] at hP4 af4
  have hS4 : StatesOK H4 vs := hS3.keep (fun a fs ha => by
    have h3p : H3.get? p = some (.obj 12176 (pfs2.setIfInBounds 6 (.ref (.addr s7)))) := af3
    rw [o4 a (ne_obj ha h3p (by decide)) (ne_obj ha B3.obj (by decide)) (by obtain ⟨_, o, _⟩ := sb3.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sb3.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (6) HEADER_FOUND_CR: its LF
  have n89 : (s8 : Nat) ≠ s9 := by have := hS.ne (by omega) (by omega) (show 8 ≠ 9 by decide) v8 v9; simpa using this
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, t5⟩ := resumeOrLF_lf env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
    (by simpa using n89) v10 sb4 B4 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + off = pos + n0 + 3 + n + 1 + off by omega]; exact hlf1) ⟨npb, nphb, nbn, nbv'⟩
  have hP5 := hP4.after af5 st5
  simp only [After] at af5
  rw [setIf_twice] at hP5 af5
  have hS5 : StatesOK H5 vs := hS4.keep (fun a fs ha => by
    rw [o5 a (ne_obj ha af4 (by decide)) (ne_obj ha B4.obj (by decide))]; exact ha)
  -- what is unchanged at H5, from h
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh5 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H5.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    rw [o5 a hap hab, o4 a hap hab (by omega) (by omega), o3 a hap hab (by omega) (by omega),
      k2.objs a this hap hab, kh1 a ha hap hab has hav]
  have st5' : H5.statics = h.statics := by rw [st5, st4, st3, k2.statics, stH1]
  have dn5' : H5.done = h.done := by rw [dn5, dn4, dn3, k2.done, dnH1]
  have mi5' : H5.mirrors = h.mirrors := by rw [mi5, mi4, mi3, k2.mirrors, mi1, eH0]; exact iM
  have hR5 : FieldReady H5 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv st5' dn5' kh5
  have hml := get?_lt hm
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have nms : m ≠ sbA := ne_obj hm sbo (by decide)
  have nmv : m ≠ va := by intro e; rw [e, sbv] at hm; cases hm
  have hm5' : H5.get? m = some (.obj 3539 mfs) := by rw [kh5 m hml nmp nmb nms nmv]; exact hm
  -- (7) HEADER_FOUND_CR_LF: the CR; the field is filed
  have e2 : pos + n0 + 1 + 1 + off = pos + n0 + 2 + off := by omega
  have e3 : pos + n0 + 1 + 1 + off + 1 = pos + n0 + 3 + off := by omega
  simp only [List.nil_append, List.singleton_append, e2, e3] at sb5
  have hlook : ∀ u, u ≠ utf16 "HTTP/1." → u ≠ utf16 "null input" → H5.strings.lookup u = h.strings.lookup u := by
    intro u u1 u2
    rw [t5, t4, t3, lk2 u u1, str1, eH0]
    show hI.strings.lookup u = _
    rw [eI]; exact intern_lookup' u2
  have g5 : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 →
      H5.get? a = some (.obj c fs') := fun ha c1 c2 c3 => by
    rw [kh5 _ (get?_lt ha) (ne_obj ha hP.obj c1) (ne_obj ha hB.obj c2) (ne_obj ha sbo c3)
      (by intro e; rw [e, sbv] at ha; cases ha)]; exact ha
  have hU5 : UpperReady H5 := by
    obtain ⟨uvs, uba, uB, u1, u2, u3, u4⟩ := hUp
    exact ⟨uvs, uba, uB, by simp only [Heap.staticsOf?, st5']; exact u1, u2,
      by rw [kh5 uba (get?_lt u3) (ne_iarr u3 hP.obj) (ne_iarr u3 hB.obj) (ne_iarr u3 sbo)
        (by intro e; rw [e, sbv] at u3; cases u3)]; exact u3, u4⟩
  obtain ⟨H6, HA, D, kb, r6, hRep, filed, hkb, eH6, ⟨fs6, B6⟩, hsb6, s6, d6, mi6, gr6, k6, -⟩ :=
    resumeOrSecondCR_crC env hP5 (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      (by simp only [Array.size_setIfInBounds, sz2]; omega) sb5 (by simp) hR5 hU5 (g5 hloc (by decide) (by decide) (by decide))
      hloc0 (g5 hbl (by decide) (by decide) (by decide)) hbl0 (get?_lt (g5 hlangO (by decide) (by decide) (by decide)))
      (by intro a ha; rw [hlook _ (by decide) (by decide)] at ha; exact htr a ha)
      (by intro a ha; rw [hlook _ (by decide) (by decide)] at ha; exact haz a ha)
      (by intro a ha; rw [hlook _ (by decide) (by decide)] at ha; exact hlt3 a ha)
      hm5' hm2 hm4 hm5 hm6 hmsz B5 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + off = pos + n0 + 3 + n + 2 + off by omega]; exact hcr2) v11
      ⟨npb, nbn, nbv', nhn, nhv'⟩ hfield
  have hAD := hfield D hRep
  -- (8) what the last step needs
  have hApl := filed.parser
  have hpA := get?_lt hApl
  have kA6 : ∀ a, a ≠ p → H6.get? a = HA.get? a := fun a hap => by rw [eH6, get?_put_ne hap]
  have stA : HA.statics = h.statics := by have := s6; rw [eH6] at this; exact this.trans st5'
  have dnA : HA.done = h.done := by have := d6; rw [eH6] at this; exact this.trans dn5'
  have miA : HA.mirrors = h.mirrors := by have := mi6; rw [eH6] at this; exact this.trans mi5'
  have stdA : ∀ c, HA.started c = h.started c := fun c => started_of stA dnA c
  have soA : ∀ c, HA.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stA]
  have khA : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → a ≠ m → HA.get? a = h.get? a := by
    intro a ha hap hab has hav ham
    obtain ⟨o, ho⟩ := ex a ha
    have h5a : H5.get? a = some o := (kh5 a ha hap hab has hav).trans ho
    rw [← kA6 a hap, k6 a (get?_lt h5a) hap hab ham, kh5 a ha hap hab has hav]
  have gA : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 → c ≠ 3539 →
      HA.get? a = some (.obj c fs') := fun ha h1 h2 h3 h4 => by
    rw [khA _ (get?_lt ha) (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2) (ne_obj ha sbo h3)
      (by intro e; rw [e, sbv] at ha; cases ha) (ne_obj ha hm h4)]; exact ha
  have hOfA : OfReady HA e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1', v2'⟩⟩ := hOf
    exact ⟨by rw [stdA]; exact r1', by rw [stdA]; exact r2', ⟨svs, by rw [soA]; exact s1', s2'⟩,
      ⟨lws, by rw [soA]; exact l1, l2, by
        rw [khA e0 (get?_lt l3) (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 sbo)
          (by intro e; rw [e, sbv] at l3; cases l3) (ne_rarr l3 hm)]; exact l3⟩,
      by rw [stdA]; exact r5', ⟨hvs', by rw [soA]; exact v1', v2'⟩⟩
  have hOA : OneReady HA m filt (kb + 1) (H5.size + 4 + 4) xE :=
    oneReady_of_filedC filed hAD (by omega) hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
      (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
      (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
      (hR.sb.of_statics stA dnA).str (gA hf (by decide) (by decide) (by decide) (by decide))
      (gA hc (by decide) (by decide) (by decide) (by decide))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [soA]; exact x1, x2⟩)
      (by rw [miA]; exact hmo) (by rw [miA]; exact hmt) (by rw [miA]; exact hmu) hne
  have hbA : HA.get? b = some (.obj 2935 fs6) := by rw [← kA6 b (Ne.symm npb)]; exact B6.obj
  have hO6 := hOA.keep (h' := H6) (by rw [eH6]; rfl) (by rw [eH6]; rfl) (by rw [eH6]; rfl)
    (fun a _ hap _ => kA6 a hap) hApl hbA
  have so6 : ∀ c, H6.staticsOf? c = h.staticsOf? c := fun c => by
    rw [eH6]; simp only [Heap.staticsOf?]; exact congrArg (fun st => st.lookup c) stA
  have hP6 : Parser H6 p (H5.size + 2) ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (H5.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))
      (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) MAX vs := by
    refine ⟨by rw [eH6]; exact get?_put_self hpA, ?_, ?_, ⟨ws, by rw [so6]; exact hsp, hmax, D0, hD, hD0⟩,
      by rw [so6]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  -- (9) HEADER_FOUND_CR_LF_CR: the last LF
  obtain ⟨H7, hh, r7, h7p, oh, ⟨fs7, B7⟩, st7, dn7, k7⟩ := resumeOrEndHeaders_lf env hP6
    (by rw [setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), setIf_other (by decide), f2_4,
        setIf_other (by decide), setIf_other (by decide)]; exact hp4)
    v12 (by rw [so6]; exact hU) hU10 hO6 B6 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + off = pos + n0 + 3 + n + 3 + off by omega]; exact hlf2) npb
  -- the states at the last heaps
  have h6p : H6.get? p = some (.obj 12176 ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (H5.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))) := by rw [eH6]; exact get?_put_self hpA
  have hS6 : StatesOK H6 vs := hS5.keep (fun a fs ha => by
    rw [k6 a (get?_lt ha) (ne_obj ha af5 (by decide)) (ne_obj ha B5.obj (by decide)) (ne_obj ha hm5' (by decide))]; exact ha)
  have hS7 : StatesOK H7 vs := hS6.keep (fun a fs ha => by
    rw [k7 a (get?_lt ha) (ne_obj ha h6p (by decide)) (ne_obj ha B6.obj (by decide))]; exact ha)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
  obtain ⟨q11, o11', k11'⟩ := hS6.at (by omega) v11
  obtain ⟨q12, o12', k12'⟩ := hS7.at (by omega) v12
  have so7 : H7.staticsOf? 12181 = some vs := by simp only [Heap.staticsOf?, st7]; rw [← Heap.staticsOf?, so6]; exact hP.st
  -- the status line's string, kept from H2
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf2.obj
  have hm2' : H2.get? m = some (.obj 3539 mfs) := by
    obtain ⟨o, ho⟩ := ex m hml
    rw [k2.objs m (get?_lt ((kh1 m hml nmp nmb nms nmv).trans ho)) nmp nmb, kh1 m hml nmp nmb nms nmv]; exact hm
  have back : ∀ a o, H2.get? a = some o → a ≠ p → a ≠ b → a ≠ nsb → a ≠ nva → a ≠ m → H7.get? a = some o := by
    intro a o ha hap hab han hav ham
    have e3 : H3.get? a = some o := by rw [o3 a hap hab han hav]; exact ha
    have e4 : H4.get? a = some o := by rw [o4 a hap hab han hav]; exact e3
    have e5 : H5.get? a = some o := by rw [o5 a hap hab]; exact e4
    have e6 : H6.get? a = some o := by rw [k6 a (get?_lt e5) hap hab ham]; exact e5
    rw [k7 a (get?_lt e6) hap hab]; exact e6
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; intro e; have := hsf2.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb2.arr; intro e; have hx := hsf2.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu2, hlenS] at hl1; simp at hl1
    rw [← hx, hdd] at hl1; omega
  have hsfin : StrFields H7 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h2p (by decide)) (ne_obj so B2.obj (by decide)) nSn nSv (ne_obj so hm2' (by decide)),
      sf0, sf1⟩,
      back va1 _ hsf2.arr (ne_iarr hsf2.arr h2p) (ne_iarr hsf2.arr B2.obj) nvn nvv (ne_iarr hsf2.arr hm2'),
      hsf2.coder01, hsf2.small, hsf2.even⟩
  -- the field's name and value, from what was filed
  have fwd : ∀ a o, HA.get? a = some o → a ≠ p → a ≠ b → H7.get? a = some o := by
    intro a o ha hap hab
    have e6 : H6.get? a = some o := by rw [kA6 a hap]; exact ha
    rw [k7 a (get?_lt e6) hap hab]; exact e6
  have sfw : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA a va' 0#32 dd → StrFields H7 a va' 0#32 dd := by
    intro a va' dd hf'
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd a _ fo (ne_obj fo hApl (by decide)) (ne_obj fo hbA (by decide)), f0', f1'⟩,
      fwd va' _ hf'.arr (ne_iarr hf'.arr hApl) (ne_iarr hf'.arr hbA), hf'.coder01, hf'.small, hf'.even⟩
  refine ⟨H7, _, S1, va1, d1, hh, kb + 1, H5.size + 4 + 4, D, ?_, h7p, ?_, hsfin, hu2, ?_, ?_, ?_, ?_, hRep, oh,
    ⟨kb, sfw filed.name⟩, sfw filed.value, ⟨fs7, by rw [show pos + n0 + n + 7 = pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + 1 by omega]; exact B7⟩⟩
  · refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
    rw [← eI]
    refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
    refine ARun.jump ?_
    refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
    rw [← eH0]
    refine iter_1 env h0p (setIf_self (by omega)) o1' k1' hB0 (by omega) r1 ?_
    refine iter_2 env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) r2 ?_
    refine iter_4 env h2p f2_6 o4' k4' B2 (by omega) r3 ?_
    refine iter_7 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4 ?_
    refine iter_8 env af4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o8' k8' B4 (by omega) r5 ?_
    refine iter_10 env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o10' k10' B5 (by omega) r6 ?_
    refine iter_11 env h6p (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o11' k11' B6 (by omega) r7 ?_
    refine iter_fin env h7p ?_ o12' k12' so7 v12
    rw [setIf_other (by decide), setIf_other (by decide)]
    exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · repeat rw [setIf_other (by decide)]
    exact f2_1
  · repeat rw [setIf_other (by decide)]
    exact f2_2
  · rw [setIf_other (by decide)]; exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)
  · rw [setIf_other (by decide), setIf_other (by decide), v12]
    exact setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)


/-- What `addHeaderFromString` leaves for a name with capitals, the map already with a table:
    as `Filed2`, but the map's key is the lowered name, a new string at `b + 1` (its bytes at `b`);
    the list, the node and the list's array follow it. -/
structure Filed2C (h' : Heap) (n b p m tb : Nat) (pfs mfs : Array Value) (mc sz : I32) (S : I64) (D : Array I32)
    (idx L E : Nat) (d : Array Ref) : Prop where
  parser : h'.get? p = some (.obj 12176 (pfs.setIfInBounds 5 (.long (grown S idx (E - L)))))
  map : h'.get? m = some (.obj 3539 ((mfs.setIfInBounds 5 (.int (mc + 1#32))).setIfInBounds 4 (.int (sz + 1#32))))
  table : h'.get? tb = some (.rarr (.cls 3548) (d.setIfInBounds
    ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx))).toNat (.addr (b + 3))))
  node : h'.get? (b + 3) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx))) (.addr (b + 1)) (.addr (b + 2)) .null))
  name : StrFields h' (b + 1) b 0#32 (lowered (Specs.JDKSubstring.ranged D 0 idx))
  list : h'.get? (b + 2) = some (.obj 3417 #[.int 1#32, .ref (.addr (b + 4)), .int 1#32])
  elems : h'.get? (b + 4) = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr (n + 4))))
  value : StrFields h' (n + 4) (n + 5) 0#32
    (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`addHeaderFromString(line)`** on a header line whose name has capitals (the first at `fi`), the
    parser's map with a table (room, and the lowered name's bucket empty): as
    `addHeaderFromString_more`, but the name is filed lowered (`toLowerCase_caps`). -/
theorem addHeaderFromString_moreC (env : Env) {h : Heap} {p m s sva e0 f loc tb bl lang : Nat} {MAX : I32} {S : I64}
    {mc sz thr : I32} {pfs mfs lfs bfs : Array Value} {D : Array I32} {idx L E fi : Nat} {d : Array Ref}
    (hR : FieldReady h e0 f loc MAX) (hU : UpperReady h)
    (hp : h.get? p = some (.obj 12176 pfs)) (hp4 : pfs[4]? = some (.ref (.addr m))) (hp5 : pfs[5]? = some (.long S))
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb))) (hm4 : mfs[4]? = some (.int sz))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int thr)) (hthr : BitVec.slt thr sz = false)
    (hmsz : 7 ≤ mfs.size) (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hempty : d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx))).toNat]? = some .null)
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
      (.returned none h') ∧ Filed2C h' h.size b p m tb pfs mfs mc sz S D idx L E d ∧ h.size + 6 ≤ b ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ p → x ≠ m → x ≠ tb → h'.get? x = h.get? x) ∧
      (∀ lang, lang < h.size → LangSafe h lang → LangSafe h' lang) := by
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
  have htbs := get?_lt htb
  have ntp : tb ≠ p := by intro e; rw [e, hp] at htb; cases htb
  have htbL : HL.get? tb = some (.rarr (.cls 3548) d) := by rw [kL tb (by rw [hszD]; omega), hND tb htbs ntp]; exact htb
  have hP12 : HL.started 12176 = true := by
    rw [started_of hsL hdL]; simp [Heap.started, hws]
  obtain ⟨nfs, hnobj, hn2, hn3⟩ := keyU
  have hmL : HL.get? m = some (.obj 3539 mfs) := by rw [kL m (by rw [hszD]; omega)]; exact hmD
  have hLs : HL.size = b0 + 2 := l2
  have hNl : lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 (lowered (Specs.JDKSubstring.ranged D 0 idx)).size = lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx := by rw [lowered_size, hNs]
  obtain ⟨hE, hcia, hEm, hEtab, hEL, hEN, hEname, hEkeep, hEs, hEst, hEd, hEmi, hEstr⟩ :=
    computeIfAbsent_more env hRL.sb.str hRL.arrays hRL.byte hRL.hashMap hRL.node hP12 hRL.list keyS hnobj hn2 hn3
      hmL hm2 hm4 hm5 hm6 hthr hmsz htbL hd hfo (by rw [hNl]; exact hempty)
  -- (7) the value into the new list
  obtain ⟨vfs, hvobj, _⟩ := hfCD.obj
  have hvE : hE.get? hB.size = some (.obj 1 vfs) := by
    rw [hEkeep _ (by rw [hLs]; omega) (by rw [hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega),
      kL _ (by rw [hszD, hszB']; omega)]
    exact hvobj
  have hLE : ListReady hE e0 := by
    obtain ⟨lws, hlw, hlw3, he0⟩ := hRL.list
    have he0s := get?_lt he0
    refine ⟨lws, by simp only [Heap.staticsOf?, hEst] at hlw ⊢; exact hlw, hlw3, ?_⟩
    rw [hEkeep _ he0s (by intro e; rw [e, hmL] at he0; cases he0) (by intro e; rw [e, hnobj] at he0; cases he0)
      (by intro e; rw [e, htbL] at he0; simp at he0)]
    exact he0
  have hMathE : hE.started 2251 = true := by rw [started_of hEst hEd]; exact hRL.sb.math
  have hadd := add_empty env hLE hMathE (b := HL.size) (mc := 0#32) (by rw [hEL]; rfl) hvE
  have hFiled : Filed2C (addedHeap (hE.put HL.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) HL.size hB.size e0
      (0#32 + 1#32)) h.size b0 p m tb pfs mfs mc sz S D idx L E d := by
    have hEs' : hE.size = b0 + 4 := by rw [hEs, hLs]
    have hE's : (hE.put HL.size (.obj 3417 (emptyList (0#32 + 1#32) e0))).size = b0 + 4 := by rw [size_put, hEs']
    have hLs1 : HL.size < (hE.put HL.size (.obj 3417 (emptyList (0#32 + 1#32) e0))).size := by rw [hE's, hLs]; omega
    have keepF : ∀ x, x < hE.size → x ≠ HL.size →
        (addedHeap (hE.put HL.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) HL.size hB.size e0
          (0#32 + 1#32)).get? x = hE.get? x := by
      intro x hx hxL
      rw [addedHeap_get_ne hxL (by rw [size_put]; exact hx), get?_put_ne hxL]
    have keepL : ∀ x, x < HL.size → x ≠ m → x ≠ b0 + 1 → x ≠ tb →
        (addedHeap (hE.put HL.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) HL.size hB.size e0
          (0#32 + 1#32)).get? x = HL.get? x := by
      intro x hx hxm hxn hxt
      rw [keepF x (by rw [hEs]; omega) (by omega), hEkeep x hx hxm hxn hxt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keepL p (by rw [hLs]; have := get?_lt hpD; rw [hszD] at this; omega) npm (by have := get?_lt hpD; omega)
        (Ne.symm ntp), kL p (get?_lt hpD)]; exact hpD
    · rw [keepF m (by rw [hEs']; omega) (by rw [hLs]; omega), hEm]
    · rw [keepF tb (by rw [hEs']; omega) (by rw [hLs]; omega), hEtab, hNl, hLs]
    · rw [show b0 + 3 = HL.size + 1 by rw [hLs], keepF _ (by rw [hEs']; omega) (by omega), hEN, hNl, hLs]
    · obtain ⟨fs, hfo', hf0, hf1⟩ := keyS.obj
      rw [hnobj] at hfo'; cases hfo'
      refine ⟨⟨hashed nfs (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 (lowered (Specs.JDKSubstring.ranged D 0 idx)).size)), ?_,
        by rw [hashed_0]; exact hf0, by rw [hashed_1]; exact hf1⟩, ?_, keyS.coder01, keyS.small, keyS.even⟩
      · rw [keepF _ (by rw [hEs']; omega) (by rw [hLs]; omega)]; exact hEname
      · rw [keepL _ (by rw [hLs]; omega) (by have := get?_lt hmD; rw [hszD] at this; omega) (by omega) (by omega)]
        exact keyS.arr
    · rw [show b0 + 2 = HL.size by rw [hLs], addedHeap_get_b hLs1, hE's]; rfl
    · rw [show b0 + 4 = (hE.put HL.size (.obj 3417 (emptyList (0#32 + 1#32) e0))).size by rw [hE's],
        addedHeap_get_arr hLs1, hszB']
    · rw [show h.size + 4 = hB.size by rw [hszB'], show h.size + 5 = hB.size + 1 by rw [hszB']]
      refine hfCD.keep ?_ ?_
      · rw [keepL _ (by rw [hLs]; omega) (by rw [hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega),
          kL _ (by rw [hszD, hszB']; omega)]
      · rw [keepL _ (by rw [hLs]; omega) (by rw [hszB']; omega) (by rw [hszB']; omega) (by rw [hszB']; omega),
          kL _ (by rw [hszD, hszB']; omega)]
  have hEs'' : hE.size = b0 + 4 := by rw [hEs, hLs]
  refine ⟨addedHeap (hE.put HL.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) HL.size hB.size e0 (0#32 + 1#32), b0,
    runs_special («addHeaderFromString».at_prog env) rfl ((«addHeaderFromString».correct _ _ _ h _).2 ?_), hFiled,
    by rw [← hszD]; exact i4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [addedHeap]; show hE.statics = h.statics; rw [hEst, hsL]
  · simp only [addedHeap]; show hE.done = h.done; rw [hEd, hdL]
  · simp only [addedHeap]; show hE.mirrors = h.mirrors; rw [hEmi, hmiL]
  · simp only [addedHeap, size_put, size_alloc]; omega
  · intro x hx hxp hxm hxt
    rw [addedHeap_get_ne (by rw [hLs]; omega) (by rw [size_put]; omega), get?_put_ne (by rw [hLs]; omega),
      hEkeep x (by rw [hLs]; omega) hxm (by omega) hxt, kL x (by rw [hszD]; omega), hND x hx hxp]
  · intro lng hl hs
    refine LangSafe.of_strings ?_ (show (addedHeap (hE.put (HL.size) (.obj 3417 (emptyList (0#32 + 1#32) e0))) (HL.size) hB.size e0
      (0#32 + 1#32)).strings = HL.strings from (addedHeap_strings _ _ _ _ _).trans hEstr)
    rw [eHL]
    exact LangSafe.of_strings (langSafe_interned3 (by rw [hszD]; omega) (LangSafe.of_strings hs hstrD)) (lowHeap_strings _ _)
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



/-- As `resumeOrSecondCR_char`, for a previous line whose name has capitals (filed lowered,
    `addHeaderFromString_caps`). **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on the first character of the next
    field's line (not CR, LF, space or tab), with the previous field's line `cs` in the builder
    and the parser's map new: the previous line is filed (`addHeaderFromString`), a new builder
    gets the character, the state becomes `HEADER` (static 7); the buffer moves past it. -/
theorem resumeOrSecondCR_charC (env : Env) {h : Heap} {p sbA va b hb m e0 f loc bl lang : Nat} {cs : List Nat}
    {pfs vs' fs mfs lfs bfs : Array Value} {S : I64} {MAX mc : I32} {pos lim off : Nat} {data : Array I32} {xh : Ref}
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
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10 ∧ ubyte data (pos + off) ≠ 32 ∧ ubyte data (pos + off) ≠ 9)
    (hx7 : vs'[7]? = some (.ref xh)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPreC D idx L E MAX S fi)
    (hok2 : MaxOK MAX (grown S idx (E - L)) (BitVec.ofNat 32 1)) :
    ∃ h' HA D kb, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ FiledC HA (h.size + 4) kb p m (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) mfs mc S D idx L E ∧
      h.size + 10 ≤ kb ∧
      h'.get? p = some (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xh))) ∧
      (∀ a, a ≠ p → a ≠ h.size + 2 → a ≠ h.size + 3 → h'.get? a = HA.get? a) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [ubyte data (pos + off)] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → h'.get? a = h.get? a) ∧
      (∀ lang, lang < h.size → LangSafe h lang → LangSafe h' lang) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  obtain ⟨npb, nbs, nbv, nhs, nhv⟩ := hne'
  obtain ⟨hn13, hn10, hn32, hn9⟩ := hc
  have hps := get?_lt hP.obj
  have hms := get?_lt hm
  have npm : p ≠ m := ne_obj hP.obj hm (by decide)
  have nbm : b ≠ m := ne_obj hB.obj hm (by decide)
  -- (1) the character
  obtain ⟨h1, e1⟩ : ∃ y, y = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have k1 : ∀ x, x ≠ b → h1.get? x = h.get? x := fun x hx => by rw [e1, advanced, get?_put_ne hx]
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [k1 p npb]; exact hP.obj
  have hsb1 : SB h1 sbA va cs := hsb.frame (k1 sbA (Ne.symm nbs)) (k1 va (Ne.symm nbv))
  have hr1 : SBReady h1 := hR.sb.of_statics (by rw [e1]; rfl) (by rw [e1]; rfl)
  -- (2) the previous line: sb.toString()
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
  have hsbN4 : SB H4 (h.size + 2) (h.size + 3) [] := by
    have := sbMade_sb H2; rw [sH2] at this
    exact this.frame (by rw [eH4, get?_put_ne (by omega)]) (by rw [eH4, get?_put_ne (by omega)])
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
  obtain ⟨HA, kb, rA, filed, hkb, sA, dA, mA, gA, kA, lsA⟩ := addHeaderFromString_caps env hR4 hU4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hmsz
    hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.fiLt hA.pre hA.c65 hA.c90 (g4 hloc (by decide) (by decide)) hloc0
    (g4 hbl (by decide) (by decide)) hbl0 (by rw [sH4]; omega) (by rw [hstr4]; exact htr) (by rw [hstr4]; exact haz)
    (by rw [hstr4]; exact hlt3) hA.cut hA.l1 hA.val hA.ok
  rw [sH4, sH2] at filed
  rw [sH4] at hkb
  have hApl := filed.parser
  have hpsA : p < HA.size := get?_lt hApl
  have hsbA : SB HA (h.size + 2) (h.size + 3) [] :=
    hsbN4.frame (kA _ (by omega) (by omega) (by omega)) (kA _ (by omega) (by omega) (by omega))
  have hrA : SBReady HA := hR.sb.of_statics (sA.trans st4.1) (dA.trans st4.2.1)
  -- (5) sb.append(c); checkMaxHeaderSize(sb.length())
  obtain ⟨H5, hap, hsb5, hfr5, hsz5, honly⟩ :=
    sb_append (sbProg_http env) hrA hsbA (ubyte data (pos + off)) (ubyte_lt _ _) (by simp)
  have nps2 : p ≠ h.size + 2 := by omega
  have npv3 : p ≠ h.size + 3 := by omega
  have h5p : H5.get? p = some (.obj 12176 ((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L))))) := by rw [honly p nps2 npv3]; exact hApl
  have hsp5 : H5.staticsOf? 12176 = some ws := by
    simp only [Heap.staticsOf?]; rw [hfr5.statics, sA, st4.1]; exact hsp
  have hst5 : H5.staticsOf? 12181 = some vs' := by
    simp only [Heap.staticsOf?]; rw [hfr5.statics, sA, st4.1]; exact hP.st
  have hps5 : p < H5.size := get?_lt h5p
  refine ⟨H5.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xh))), HA, D, kb, ?_, hRep, filed, by omega, get?_put_self hps5,
    ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b10]
    refine ARun.callRet (get_runs env hB hlt) rfl ?_
    rw [← e1]
    have e13 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 13 < 256) hn13
    have e10 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 10 < 256) hn10
    have e32 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 32 < 256) hn32
    have e9 := ofNat_ne_of_lt (ubyte_lt data (pos + off)) (by decide : 9 < 256) hn9
    simp only [show (13#32 : I32) = BitVec.ofNat 32 13 from rfl, e13, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b17, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10, Bool.not_false,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b56, show (32#32 : I32) = BitVec.ofNat 32 32 from rfl, e32, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b59, show (9#32 : I32) = BitVec.ofNat 32 9 from rfl, e9, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b86, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet (sb_length (sbProg_http env) hsb1 9767 (sbProg_http env).sbLengthSel) rfl ?_
    have hl0 : 0 < cs.length := by cases cs with | nil => exact absurd rfl hne | cons _ _ => simp
    simp only [show BitVec.sle (BitVec.ofNat 32 cs.length) 0#32 = false by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, Specs.JDKBuffer.sle_ofNat' _ _ (by have := hsb.short; omega) (by omega)];
      simp; omega, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b90, Heap.withField, Heap.withObj, h1p, hP.sb, RetTy.proj]
    refine ARun.callRet hts rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr2.sb) ?_
    refine ARun.callRet (rv := none) (sb_new (sbProg_http env) hr2) rfl ?_
    simp only [Heap.withObj, fr3.below p (by have := fr2.grows; omega), fr2.below p (by rw [s1]; exact hps), h1p]
    rw [← eH4, s1]
    refine ARun.callRet rA rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b102, Heap.withField, Heap.withObj, hApl, setIf_other (show 5 ≠ 0 by decide),
      setIf_self (show 0 < pfs.size by omega), RetTy.proj, sH2]
    refine ARun.callRet hap rfl ?_
    simp only [Heap.withField, Heap.withObj, h5p, setIf_other (show 5 ≠ 0 by decide),
      setIf_self (show 0 < pfs.size by omega), RetTy.proj]
    refine ARun.callRet (sb_length (sbProg_http env) hsb5 9767 (sbProg_http env).sbLengthSel) rfl ?_
    refine ARun.callRet (checkMax_runs env h5p (setIf_self (by simp; omega)) hsp5 hmax (by simpa using hok2)) rfl ?_
    refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hst5])) ?_
    simp only [Heap.withStatic, Heap.withStatics, hst5, hx7, RetTy.proj, Heap.withObj, h5p]
    refine ARun.jump ?_
    simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».step_b115]
    exact ARun.halt
  · intro a hap h2 h3; rw [get?_put_ne hap, honly a h2 h3]
  · have back : ∀ x, x < h.size → x ≠ p → x ≠ m →
        (H5.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xh)))).get? x = h1.get? x := fun x hx hxp hxm => by
      rw [get?_put_ne hxp, honly x (by omega) (by omega), kA x (by rw [sH4]; omega) hxp hxm, eH4, get?_put_ne hxp,
        fr3.below x (by omega), fr2.below x (by rw [s1]; exact hx)]
    have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
    have nmhb : m ≠ hb := by intro e; have := hB.fdata; rw [← e, hm] at this; cases this
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b (get?_lt hB.obj) (Ne.symm npb) nbm, e1]
    · rw [back hb (get?_lt hB.fdata) (Ne.symm nphb) (Ne.symm nmhb), e1]
  · exact hsb5.frame (by rw [get?_put_ne (by omega)]) (by rw [get?_put_ne (by omega)])
  · simp only [Heap.put]; rw [hfr5.statics, sA, st4.1]
  · simp only [Heap.put]; rw [hfr5.done, dA, st4.2.1]
  · simp only [Heap.put]; rw [hfr5.mirrors, mA, st4.2.2]
  · rw [size_put, hsz5]; have := gA; omega
  · intro a ha hap hab ham
    rw [get?_put_ne hap, honly a (by omega) (by omega), kA a (by rw [sH4]; omega) hap ham, k4 a ha hap hab]
  · intro lng hl hs
    exact LangSafe.of_strings (lsA lng (by rw [sH4]; omega) (LangSafe.of_strings hs hstr4))
      (show (H5.put p _).strings = HA.strings from hfr5.strings)

/-- **`resumeOrSecondCR(input)`** (state `HEADER_FOUND_CR_LF`) on a CR, with the field's line `cs`
    in the builder and the parser's map new: the line is filed (`addHeaderFromString`), the
    builder is a new one, the state becomes `HEADER_FOUND_CR_LF_CR` (static 11); the buffer moves
    past the CR. -/
theorem resumeOrSecondCR_cr2C (env : Env) {h : Heap} {p sbA va b hb m e0 f loc tb bl lang : Nat} {cs : List Nat}
    {pfs vs' fs mfs lfs bfs : Array Value} {S : I64} {MAX mc sz thr : I32} {pos lim off : Nat} {data : Array I32} {xcr : Ref}
    {idx L E fi : Nat} {d : Array Ref}
    (hP : Parser h p sbA pfs S MAX vs') (hp4 : pfs[4]? = some (.ref (.addr m))) (hpsz : 7 ≤ pfs.size)
    (hsb : SB h sbA va cs) (hne : cs ≠ [])
    (hR : FieldReady h e0 f loc MAX) (hU : UpperReady h)
    (hloc : h.get? loc = some (.obj 3624 lfs)) (hloc0 : lfs[0]? = some (.ref (.addr bl)))
    (hbl : h.get? bl = some (.obj 6709 bfs)) (hbl0 : bfs[0]? = some (.ref (.addr lang))) (hlang : lang < h.size)
    (htr : ∀ a, h.strings.lookup (utf16 "tr") = some a → a ≠ lang)
    (haz : ∀ a, h.strings.lookup (utf16 "az") = some a → a ≠ lang)
    (hlt3 : ∀ a, h.strings.lookup (utf16 "lt") = some a → a ≠ lang)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref (.addr tb)))
    (hm4 : mfs[4]? = some (.int sz)) (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int thr))
    (hthr : BitVec.slt thr sz = false) (hmsz : 7 ≤ mfs.size) (htb : h.get? tb = some (.rarr (.cls 3548) d)) (hd : d.size = 16)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim) (hc : ubyte data (pos + off) = 13)
    (hx11 : vs'[11]? = some (.ref xcr)) (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre : ∀ D, Rep D cs → AddPreC D idx L E MAX S fi ∧
      d[((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx)) 0 idx))).toNat]? =
        some .null) :
    ∃ h' HA D kb, Runs (GenHttp.Prog env) (.invoke (.special GenHttp.jdk_internal_net_http_Http1HeaderParser.«resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none h') ∧
      Rep D cs ∧ Filed2C HA (h.size + 4) kb p m tb (pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))) mfs mc sz S D idx L E d ∧
      h.size + 10 ≤ kb ∧
      h' = HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
        (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))) ∧
      (∃ fs', BufAt h' b hb fs' (pos + 1) lim off data) ∧ SB h' (h.size + 2) (h.size + 3) [] ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h.size ≤ h'.size ∧
      (∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → a ≠ tb → h'.get? a = h.get? a) ∧
      (∀ lang, lang < h.size → LangSafe h lang → LangSafe h' lang) := by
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
  obtain ⟨hA, hemp⟩ := hpre D hRep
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
  have htbs := get?_lt htb
  have ntp : tb ≠ p := by intro e; rw [e, hP.obj] at htb; cases htb
  have ntb : tb ≠ b := by intro e; rw [e, hB.obj] at htb; cases htb
  have h4t : H4.get? tb = some (.rarr (.cls 3548) d) := by rw [k4 tb htbs ntp ntb]; exact htb
  have g4 : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 →
      H4.get? a = some (.obj c fs') := fun ha h1 h2 => by
    rw [k4 _ (get?_lt ha) (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2)]; exact ha
  have hU4 : UpperReady H4 := by
    obtain ⟨uvs, uba, uB, u1, u2, u3, u4⟩ := hU
    exact ⟨uvs, uba, uB, by simp only [Heap.staticsOf?, st4.1]; exact u1, u2,
      by rw [k4 uba (get?_lt u3) (ne_iarr u3 hP.obj) (ne_iarr u3 hB.obj)]; exact u3, u4⟩
  have hstr4 : H4.strings = h.strings := by
    rw [eH4]; show (sbMade H2).strings = h.strings; rw [fr3.strings, fr2.strings, e1]; rfl
  obtain ⟨HA, kb, rA, filed, hkb, sA, dA, mA, gA, kA, lsA⟩ := addHeaderFromString_moreC env hR4 hU4 h4p
    (by rw [setIf_other (by decide)]; exact hp4) (by rw [setIf_other (by decide)]; exact hP.size) h4m hm2 hm4 hm5 hm6 hthr hmsz
    h4t hd hemp hs4 hA.bv hA.colon hA.one hA.lt hA.name hA.fiLt hA.pre hA.c65 hA.c90 (g4 hloc (by decide) (by decide)) hloc0
    (g4 hbl (by decide) (by decide)) hbl0 (by rw [sH4]; omega) (by rw [hstr4]; exact htr) (by rw [hstr4]; exact haz)
    (by rw [hstr4]; exact hlt3) hA.cut hA.l1 hA.val hA.ok
  rw [sH4, sH2] at filed
  rw [sH4] at hkb
  have hAp : HA.get? p = some (.obj 12176 ((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L))))) := filed.parser
  have hpsA : p < HA.size := get?_lt hAp
  refine ⟨HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr))), HA, D, kb, ?_, hRep, filed, by omega, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have back : ∀ x, x < h.size → x ≠ p → x ≠ m → x ≠ tb →
        (HA.put p (.obj 12176 (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
          (.long (grown S idx (E - L)))).setIfInBounds 6 (.ref xcr)))).get? x = h1.get? x := fun x hx hxp hxm hxt => by
      rw [get?_put_ne hxp, kA x (by rw [sH4]; omega) hxp hxm hxt, eH4, get?_put_ne hxp, fr3.below x (by omega),
        fr2.below x (by rw [s1]; exact hx)]
    refine ⟨_, (hB.advance hlt).frame ?_ ?_⟩
    · rw [back b hbl (Ne.symm npb) nbm (Ne.symm ntb), e1]
    · rw [back hb hhbl (Ne.symm nphb) (Ne.symm nmhb) (by intro e; have := hB.fdata; rw [e, htb] at this; cases this), e1]
  · have hsbm := sbMade_sb H2
    rw [sH2] at hsbm
    refine hsbm.frame ?_ ?_
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
    · rw [get?_put_ne (by omega), kA _ (by rw [sH4]; omega) (by omega) (by omega) (by omega), eH4, get?_put_ne (by omega)]
  · simp only [Heap.put]; rw [sA, st4.1]
  · simp only [Heap.put]; rw [dA, st4.2.1]
  · simp only [Heap.put]; rw [mA, st4.2.2]
  · rw [size_put]; have := gA; omega
  · intro a ha hap hab ham hat
    rw [get?_put_ne hap, kA a (by rw [sH4]; omega) hap ham hat, k4 a ha hap hab]
  · intro lng hl hs
    exact LangSafe.of_strings (lsA lng (by rw [sH4]; omega) (LangSafe.of_strings hs hstr4)) rfl

/-! ### Two fields whose names have capitals -/

theorem lowc_tchar : ∀ c ∈ tchars, lowc c ∈ tchars := by decide

theorem lowc_nocap' : ∀ c : Fin 128, NoCap (lowc c.val) := by
  intro c; unfold NoCap; revert c; decide

theorem sx8_ascii : ∀ v : Fin 128,
    BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 v.val)) = BitVec.ofNat 32 v.val := by decide

theorem byteVals_lowered (d : Array I32) (ha : ∀ j < d.size, ubyte d j < 128) : ByteVals (lowered d) := by
  intro x hx
  rw [Array.mem_toList_iff, Array.mem_iff_getElem?] at hx
  obtain ⟨j, hj⟩ := hx
  by_cases hjs : j < d.size
  · rw [lowered_get d hjs] at hj
    cases hj
    have hl := lowc_lt ⟨ubyte d j, ha j hjs⟩
    simp only at hl
    exact sx8_ascii ⟨lowc (ubyte d j), hl⟩
  · rw [Array.getElem?_eq_none (by rw [lowered_size]; omega)] at hj; cases hj

/-- `FieldFacts` of a field filed under its lowered name. -/
theorem fieldFactsC_of {h : Heap} {k ka VL va vs vva : Nat} {D : Array I32} {idx L E fi : Nat} {MAX : I32} {S : I64}
    (hA : AddPreC D idx L E MAX S fi) (name : StrFields h k ka 0#32 (lowered (Specs.JDKSubstring.ranged D 0 idx)))
    (list : h.get? VL = some (.obj 3417 #[.int 1#32, .ref (.addr va), .int 1#32]))
    (elems : h.get? va = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr vs))))
    (value : StrFields h vs vva 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)) :
    FieldFacts h k ka VL va vs vva (lowered (Specs.JDKSubstring.ranged D 0 idx))
      (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D (idx + 1) D.size) L E)
      ((Array.replicate 10 .null).setIfInBounds 0 (.addr vs)) 1#32 := by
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
  refine ⟨name, by rw [hLs]; omega, ?_, ?_, list, elems, by simp, by simp, by simp, value, by rw [hVs]; omega, ?_, ?_,
    byteVals_lowered _ (fun j hj => by rw [hNs] at hj; rw [hNu j hj]; exact tchar_lt _ (hA.name j hj))⟩
  · rw [hLu 0 (by omega)]; exact lowc_gt ⟨_, t0⟩ g0
  · rw [hLs, hLu (idx - 1) (by omega)]; exact lowc_gt ⟨_, t1⟩ g1
  · rw [hVu 0 (by omega), Nat.add_zero]; exact hcut.first
  · rw [hVs, hVu (E - L - 1) (by omega), show L + (E - L - 1) = E - 1 by omega]; exact hcut.last

/-- What `of_two` needs, from two fields filed under their lowered names: the first (`FiledC`,
    carried to `H`) and the second (`Filed2C`, into the first's table). The lowered names are to
    differ first at `kk`. -/
theorem twoReady_of_filed2C {H : Heap} {n1 n2 kb1 kb2 p m filt e0 cmp noh mo mt mu ia kk fi1 fi2 : Nat}
    {pfsB mfs ffs cfs : Array Value} {mc MAX : I32} {S1 S2 : I64} {D1 D2 : Array I32} {idx1 L1 E1 idx2 L2 E2 : Nat}
    {xE : Ref}
    (g1n : H.get? (kb1 + 4) = some (.obj 3548 (nodeFields (spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1)))
      (.addr (kb1 + 1)) (.addr (kb1 + 3)) .null)))
    (g1name : StrFields H (kb1 + 1) kb1 0#32 (lowered (Specs.JDKSubstring.ranged D1 0 idx1)))
    (g1list : H.get? (kb1 + 3) = some (.obj 3417 #[.int 1#32, .ref (.addr (kb1 + 5)), .int 1#32]))
    (g1elems : H.get? (kb1 + 5) = some (.rarr (.cls 0) ((Array.replicate 10 .null).setIfInBounds 0 (.addr (n1 + 4)))))
    (g1value : StrFields H (n1 + 4) (n1 + 5) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx1 + 1) D1.size) L1 E1))
    (hF2 : Filed2C H n2 kb2 p m (kb1 + 2) pfsB (mapAfter mfs (kb1 + 2) mc) (mc + 1#32) (0#32 + 1#32) S2 D2 idx2 L2 E2
      ((Array.replicate 16 .null).setIfInBounds
        ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat (.addr (kb1 + 4))))
    (hmsz : 7 ≤ mfs.size) (hA1 : AddPreC D1 idx1 L1 E1 MAX S1 fi1) (hA2 : AddPreC D2 idx2 L2 E2 MAX S2 fi2)
    (hne12 : ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat ≠
      ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat)
    (hk1 : kk < idx1) (hk2 : kk < idx2) (heq : ∀ i < kk, lowc (ubyte D1 i) = lowc (ubyte D2 i))
    (hdiff : lowc (ubyte D1 kk) ≠ lowc (ubyte D2 kk))
    (hOf : OfReady H e0 cmp noh) (a1 : H.started 12763 = true) (a2 : H.started 2251 = true)
    (a3 : H.started 11886 = true) (a4 : H.started 3417 = true) (a5 : H.started 3582 = true)
    (a6 : H.started 3588 = true) (a7 : H.started 3424 = true) (a8 : H.started 2322 = true)
    (a9 : H.started 3745 = true) (a10 : H.started 3440 = true) (a11 : H.started 3467 = true)
    (hr : StringReady H) (hLR : LatinReady H ia) (hf : H.get? filt = some (.obj 12764 ffs))
    (hc : H.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs H xE) (hmo : H.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : H.mirrors.lookup (.cls 3742) = some mt) (hmu : H.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu) :
    ∃ left, (((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat <
          ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat ∧
        TwoReady H m filt (kb1 + 1) (n1 + 4) (kb2 + 1) (n2 + 4) left xE) ∨
      (((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat <
          ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat ∧
        TwoReady H m filt (kb2 + 1) (n2 + 4) (kb1 + 1) (n1 + 4) left xE) := by
  have F1 := fieldFactsC_of hA1 g1name g1list g1elems g1value
  have F2 := fieldFactsC_of hA2 hF2.name hF2.list hF2.elems hF2.value
  have hNs1 : (Specs.JDKSubstring.ranged D1 0 idx1).size = idx1 := by rw [ranged_size]; have := hA1.lt; omega
  have hNs2 : (Specs.JDKSubstring.ranged D2 0 idx2).size = idx2 := by rw [ranged_size]; have := hA2.lt; omega
  have u1 : ∀ i < idx1, ubyte (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) i = lowc (ubyte D1 i) := by
    intro i hi
    have hn : ubyte (Specs.JDKSubstring.ranged D1 0 idx1) i = ubyte D1 i := by rw [ubyte_ranged _ _ _ _ (by omega) (by have := hA1.lt; omega)]; simp
    rw [ubyte_lowered (by rw [hNs1]; exact hi) (by rw [hn]; exact tchar_lt _ (hA1.name i hi)), hn]
  have u2 : ∀ i < idx2, ubyte (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) i = lowc (ubyte D2 i) := by
    intro i hi
    have hn : ubyte (Specs.JDKSubstring.ranged D2 0 idx2) i = ubyte D2 i := by rw [ubyte_ranged _ _ _ _ (by omega) (by have := hA2.lt; omega)]; simp
    rw [ubyte_lowered (by rw [hNs2]; exact hi) (by rw [hn]; exact tchar_lt _ (hA2.name i hi)), hn]
  have s1 : (lowered (Specs.JDKSubstring.ranged D1 0 idx1)).size = idx1 := by rw [lowered_size, hNs1]
  have s2 : (lowered (Specs.JDKSubstring.ranged D2 0 idx2)).size = idx2 := by rw [lowered_size, hNs2]
  have b1lt := and15_lt (spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1)))
  have b2lt := and15_lt (spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2)))
  have hM := hF2.map
  have hT := hF2.table
  have t1 := lowc_tchar _ (hA1.name kk hk1)
  have t2 := lowc_tchar _ (hA2.name kk hk2)
  have c1 := lowc_nocap' ⟨_, tchar_lt _ (hA1.name kk hk1)⟩
  have c2 := lowc_nocap' ⟨_, tchar_lt _ (hA2.name kk hk2)⟩
  simp only at c1 c2
  have m2 : (((mapAfter mfs (kb1 + 2) mc).setIfInBounds 5 (.int (mc + 1#32 + 1#32))).setIfInBounds 4
      (.int (0#32 + 1#32 + 1#32)))[2]? = some (.ref (.addr (kb1 + 2))) := by simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have m4 : (((mapAfter mfs (kb1 + 2) mc).setIfInBounds 5 (.int (mc + 1#32 + 1#32))).setIfInBounds 4
      (.int (0#32 + 1#32 + 1#32)))[4]? = some (.int (0#32 + 1#32 + 1#32)) := by simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have m5 : (((mapAfter mfs (kb1 + 2) mc).setIfInBounds 5 (.int (mc + 1#32 + 1#32))).setIfInBounds 4
      (.int (0#32 + 1#32 + 1#32)))[5]? = some (.int (mc + 1#32 + 1#32)) := by simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  obtain ⟨hd, d1, d2, dn⟩ := tab2_facts _ _ (kb1 + 4) (kb2 + 3) b1lt b2lt hne12
  rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
  · refine ⟨_, Or.inl ⟨hlt, twoReady_mk hOf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hr hLR hf hc hM m2 m4 (by decide) m5 hT hd hlt
      (by omega) d1 d2 dn g1n hF2.node F1 F2 (by rw [s2]; omega) (by rw [s1]; omega)
      (fun i hi => by rw [u1 i (by omega), u2 i (by omega)]; exact (heq i hi).symm)
      (by rw [u1 kk hk1, u2 kk hk2]; exact Ne.symm hdiff) (by rw [u2 kk hk2]; exact t2) (by rw [u1 kk hk1]; exact t1)
      (by rw [u2 kk hk2]; exact c2) (by rw [u1 kk hk1]; exact c1) hX hmo hmt hmu hne⟩⟩
  · refine ⟨_, Or.inr ⟨hgt, twoReady_mk hOf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hr hLR hf hc hM m2 m4 (by decide) m5 hT hd hgt
      (by omega) d2 d1 (fun j hj h1 h2 => dn j hj h2 h1) hF2.node g1n F2 F1 (by rw [s1]; omega) (by rw [s2]; omega)
      (fun i hi => by rw [u1 i (by omega), u2 i (by omega)]; exact heq i hi)
      (by rw [u1 kk hk1, u2 kk hk2]; exact hdiff) (by rw [u1 kk hk1]; exact t1) (by rw [u2 kk hk2]; exact t2)
      (by rw [u1 kk hk1]; exact c1) (by rw [u2 kk hk2]; exact c2) hX hmo hmt hmu hne⟩⟩

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **The second field and the end of the head**, both names with capitals: as `fieldsTwo_runs`,
    but the fields are filed under their names lowered (`resumeOrSecondCR_charC`,
    `resumeOrSecondCR_cr2C`); the names are compared lowered. -/
theorem fieldsTwoC_runs (env : Env) {h : Heap} {p sbA va b hb m e0 f loc cmp noh filt mo mt mu ia bl lang : Nat} {cs1 : List Nat}
    {pos lim off n2 idx1 L1 E1 idx2 L2 E2 fi1 fi2 : Nat} {lfs bfs langfs : Array Value} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64}
    {MAX mc : I32} {x7 x8 x9 x10 xcr fin xE : Ref}
    (hR : FieldReady h e0 f loc MAX) (hUp : UpperReady h)
    (hloc : h.get? loc = some (.obj 3624 lfs)) (hloc0 : lfs[0]? = some (.ref (.addr bl)))
    (hblo : h.get? bl = some (.obj 6709 bfs)) (hblo0 : bfs[0]? = some (.ref (.addr lang)))
    (hlangO : h.get? lang = some (.obj 1 langfs)) (hLS : LangSafe h lang)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size)
    (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hx7 : vs[7]? = some (.ref x7)) (hx8 : vs[8]? = some (.ref x8)) (hx9 : vs[9]? = some (.ref x9))
    (hx10 : vs[10]? = some (.ref x10)) (h89 : x8 ≠ x9) (hx11 : vs[11]? = some (.ref xcr)) (hfin : vs[12]? = some (.ref fin))
    (hsb : SB h sbA va cs1) (hcs1 : cs1 ≠ [])
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs h xE) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : h.mirrors.lookup (.cls 3742) = some mt) (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data) (hroom : pos + n2 + 4 < lim)
    (hc1 : ubyte data (pos + off) ≠ 13 ∧ ubyte data (pos + off) ≠ 10 ∧ ubyte data (pos + off) ≠ 32 ∧ ubyte data (pos + off) ≠ 9)
    (hline : ∀ i < n2, ubyte data (pos + 1 + off + i) ≠ 13 ∧ ubyte data (pos + 1 + off + i) ≠ 10)
    (hcr : ubyte data (pos + 1 + off + n2) = 13) (hlf : ubyte data (pos + n2 + 2 + off) = 10)
    (hcr2 : ubyte data (pos + n2 + 3 + off) = 13) (hlf2 : ubyte data (pos + n2 + 4 + off) = 10)
    (hne' : p ≠ b ∧ b ≠ sbA ∧ b ≠ va ∧ hb ≠ sbA ∧ hb ≠ va)
    (hpre1 : ∀ D, Rep D cs1 → AddPreC D idx1 L1 E1 MAX S fi1)
    (hok2 : MaxOK MAX (grown S idx1 (E1 - L1)) (BitVec.ofNat 32 1)) (hlen2 : 1 + n2 < 16)
    (hM2 : (n2 : Int) ≤ (readMax MAX (grown S idx1 (E1 - L1)) 1).toInt)
    (hpre2 : ∀ D, Rep D (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) →
      AddPreC D idx2 L2 E2 MAX (grown S idx1 (E1 - L1)) fi2)
    (hpair : ∀ D1 D2, Rep D1 cs1 → Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) →
      ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat ≠ ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat ∧
      ∃ kk, kk < idx1 ∧ kk < idx2 ∧ (∀ i < kk, lowc (ubyte D1 i) = lowc (ubyte D2 i)) ∧
        lowc (ubyte D1 kk) ≠ lowc (ubyte D2 kk)) :
    ∃ g4 g5 g6 g7 g8,
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] h) (.returned none g4) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «readResumeHeader».id) [.ref (.addr p), .ref (.addr b)] g4) (.returned none g5) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrLF».id) [.ref (.addr p), .ref (.addr b)] g5) (.returned none g6) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrSecondCR».id) [.ref (.addr p), .ref (.addr b)] g6) (.returned none g7) ∧
      Runs (GenHttp.Prog env) (.invoke (.special «resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] g7) (.returned none g8) ∧
      (∃ pf4 fs4', g4.get? p = some (.obj 12176 pf4) ∧ pf4[6]? = some (.ref x7) ∧ BufAt g4 b hb fs4' (pos + 1) lim off data) ∧
      (∃ pf5 fs5', g5.get? p = some (.obj 12176 pf5) ∧ pf5[6]? = some (.ref x8) ∧
        BufAt g5 b hb fs5' (pos + n2 + 2) lim off data) ∧
      (∃ pf6 fs6', g6.get? p = some (.obj 12176 pf6) ∧ pf6[6]? = some (.ref x10) ∧
        BufAt g6 b hb fs6' (pos + n2 + 3) lim off data) ∧
      (∃ pf7 fs7', g7.get? p = some (.obj 12176 pf7) ∧ pf7[6]? = some (.ref xcr) ∧
        BufAt g7 b hb fs7' (pos + n2 + 4) lim off data) ∧
      (∀ a sfs, h.get? a = some (.obj 12181 sfs) → g4.get? a = some (.obj 12181 sfs) ∧ g5.get? a = some (.obj 12181 sfs) ∧
        g6.get? a = some (.obj 12181 sfs) ∧ g7.get? a = some (.obj 12181 sfs) ∧ g8.get? a = some (.obj 12181 sfs)) ∧
      ∃ pf hh k1 k2 v1 v2 D1 D2, g8.get? p = some (.obj 12176 pf) ∧ pf[1]? = pfs[1]? ∧ pf[2]? = pfs[2]? ∧
        pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = some (.ref fin) ∧
        Rep D1 cs1 ∧ Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) ∧
        (∃ ka va kb vb left, ((((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat < ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat ∧ ka = k1 ∧ va = v1 ∧ kb = k2 ∧ vb = v2) ∨
            (((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat < ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat ∧ ka = k2 ∧ va = v2 ∧ kb = k1 ∧ vb = v1)) ∧ TwoHeader g8 hh ka va kb vb left xE) ∧
        (∃ ka1, StrFields g8 k1 ka1 0#32 (lowered (Specs.JDKSubstring.ranged D1 0 idx1))) ∧ StrFields g8 v1 (v1 + 1) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx1 + 1) D1.size) L1 E1) ∧
        (∃ ka2, StrFields g8 k2 ka2 0#32 (lowered (Specs.JDKSubstring.ranged D2 0 idx2))) ∧ StrFields g8 v2 (v2 + 1) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D2 (idx2 + 1) D2.size) L2 E2) ∧
        (∃ fs', BufAt g8 b hb fs' (pos + n2 + 5) lim off data) ∧
        (∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ m → g8.get? a = some o) ∧ g8.statics = h.statics := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  obtain ⟨npb, nbs, nbv, nhs, nhv⟩ := hne'
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  have hps := get?_lt hP.obj
  have hbl := get?_lt hB.obj
  have hhbl := get?_lt hB.fdata
  have hml := get?_lt hm
  have npm : p ≠ m := ne_obj hP.obj hm (by decide)
  have nbm : b ≠ m := ne_obj hB.obj hm (by decide)
  have nhm : hb ≠ m := by intro e; have := hB.fdata; rw [e, hm] at this; cases this
  -- (1) the first character of the second line: the first field is filed
  have hlangl := get?_lt hlangO
  obtain ⟨g4, HA, D1, kb1, r4, hRep1, filed1, hkb1, g4p, g4k, ⟨fs4, hB4⟩, sb4, st4, dn4, mi4, gr4, k4, ls4⟩ :=
    resumeOrSecondCR_charC env hP hp4 hpsz hsb hcs1 hR hUp hloc hloc0 hblo hblo0 hlangl hLS.1 hLS.2.1 hLS.2.2 hm hm2 hm4 hm5
      hm6 hmsz hB (by omega) hc1 hx7 ⟨npb, nbs, nbv, nhs, nhv⟩ hpre1 hok2
  have hA1 := hpre1 D1 hRep1
  have hso4 : ∀ c, g4.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st4]
  have P4 : Parser g4 p (h.size + 2) (((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx1 (E1 - L1)))).setIfInBounds 6 (.ref x7)) (grown S idx1 (E1 - L1)) MAX vs := by
    refine ⟨g4p, ?_, ?_, ⟨ws, by rw [hso4]; exact hsp, hmax, D0, hD, hD0⟩, by rw [hso4]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  have hr4 : SBReady g4 := hR.sb.of_statics st4 dn4
  -- (2) the rest of the second line, to its CR
  obtain ⟨g5, r5, af5, sb5, ⟨fs5, hB5⟩, s5, d5, o5, m5, t5⟩ := readResumeHeader_runs (n := n2) env hr4 P4 hx8 sb4 hB4
    ⟨npb, nphb, by omega, by omega, by omega, by omega⟩ hline hcr (by omega) (by simp; omega) (by simpa using hM2)
  have P5 := P4.after af5 s5
  -- (3) its LF
  obtain ⟨g6, r6, af6, sb6, ⟨fs6, hB6⟩, s6, d6, o6, m6, t6⟩ := resumeOrLF_lf env P5 (setIf_self (by simp; omega)) hx9 h89 hx10
    sb5 hB5 (by omega) (by rw [show pos + 1 + n2 + 1 + off = pos + n2 + 2 + off by omega]; exact hlf)
    ⟨npb, nphb, by omega, by omega⟩
  have P6 := P5.after af6 s6
  simp only [After] at af6
  simp only [setIf_twice] at P6 af6
  -- (4) the CR after it: the second field is filed, into the first's table
  have kHA6 : ∀ a, a ≠ p → a ≠ b → a ≠ h.size + 2 → a ≠ h.size + 3 → g6.get? a = HA.get? a := fun a hap hab h2 h3 => by
    rw [o6 a hap hab, o5 a hap hab h2 h3, g4k a hap h2 h3]
  have kh6 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ m → g6.get? a = h.get? a := fun a ha hap hab ham => by
    rw [o6 a hap hab, o5 a hap hab (by omega) (by omega), k4 a ha hap hab ham]
  have hR6 : FieldReady g6 e0 f loc MAX := hR.keep3 hP.obj hB.obj hm (s6.trans (s5.trans st4)) (d6.trans (d5.trans dn4)) kh6
  have hm6' : g6.get? m = some (.obj 3539 (mapAfter mfs (kb1 + 2) mc)) := by
    rw [kHA6 m (Ne.symm npm) (Ne.symm nbm) (by omega) (by omega)]; exact filed1.map
  have htb6 : g6.get? (kb1 + 2) = some (.rarr (.cls 3548) ((Array.replicate 16 .null).setIfInBounds
      ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat (.addr (kb1 + 4)))) := by
    rw [kHA6 _ (by omega) (by omega) (by omega) (by omega)]; exact filed1.table
  have M2 : (mapAfter mfs (kb1 + 2) mc)[2]? = some (.ref (.addr (kb1 + 2))) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M4 : (mapAfter mfs (kb1 + 2) mc)[4]? = some (.int (0#32 + 1#32)) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M5 : (mapAfter mfs (kb1 + 2) mc)[5]? = some (.int (mc + 1#32)) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have M6 : (mapAfter mfs (kb1 + 2) mc)[6]? = some (.int 12#32) := by
    simp [mapAfter, Array.getElem?_setIfInBounds]; omega
  have hpre2' : ∀ D, Rep D ([ubyte data (pos + off)] ++ headerFrom data (pos + 1 + off) n2) →
      AddPreC D idx2 L2 E2 MAX (grown S idx1 (E1 - L1)) fi2 ∧
      ((Array.replicate 16 Ref.null).setIfInBounds ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat (.addr (kb1 + 4)))[
        ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx2)) 0 idx2))).toNat]? =
        some .null := by
    intro D hD
    have hD' : Rep D (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) := by simpa using hD
    refine ⟨hpre2 D hD', ?_⟩
    have hlt := and15_lt (spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D 0 idx2)) 0 idx2)))
    rw [Array.getElem?_setIfInBounds_ne (hpair D1 D hRep1 hD').1, Array.getElem?_replicate]
    simp only [hlt, ↓reduceIte]
  have g6o : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 3539 →
      g6.get? a = some (.obj c fs') := fun ha c1 c2 c3 => by
    rw [kh6 _ (get?_lt ha) (ne_obj ha hP.obj c1) (ne_obj ha hB.obj c2) (ne_obj ha hm c3)]; exact ha
  have hU6 : UpperReady g6 := by
    obtain ⟨uvs, uba, uB, u1, u2, u3, u4⟩ := hUp
    exact ⟨uvs, uba, uB, by simp only [Heap.staticsOf?, s6, s5, st4]; exact u1, u2,
      by rw [kh6 uba (get?_lt u3) (ne_iarr u3 hP.obj) (ne_iarr u3 hB.obj) (ne_iarr u3 hm)]; exact u3, u4⟩
  have hLS6 : LangSafe g6 lang :=
    LangSafe.of_strings (ls4 lang hlangl hLS) (t6.trans t5)
  obtain ⟨g7, HA2, D2, kb2, r7, hRep2, filed2, hkb2, eg7, ⟨fs7, hB7⟩, sb7, s7, d7, mi7, gr7, k7, ls7⟩ :=
    resumeOrSecondCR_cr2C env P6 (by (repeat rw [setIf_other (by decide)]); exact hp4)
      (by simp; omega) sb6 (by simp) hR6 hU6 (g6o hloc (by decide) (by decide) (by decide)) hloc0
      (g6o hblo (by decide) (by decide) (by decide)) hblo0 (get?_lt (g6o hlangO (by decide) (by decide) (by decide)))
      hLS6.1 hLS6.2.1 hLS6.2.2 hm6' M2 M4 M5 M6 (by decide) (by simp [mapAfter]; omega) htb6 (by simp) hB6
      (by omega) (by rw [show pos + 1 + n2 + 1 + 1 + off = pos + n2 + 3 + off by omega]; exact hcr2) hx11
      ⟨npb, by omega, by omega, by omega, by omega⟩ hpre2'
  have hRep2' : Rep D2 (ubyte data (pos + off) :: headerFrom data (pos + 1 + off) n2) := by simpa using hRep2
  have hA2 := hpre2 D2 hRep2'
  obtain ⟨hne12, kk, hk1, hk2, heq, hdiff⟩ := hpair D1 D2 hRep1 hRep2'
  -- (5) what the last step needs: both fields, the classes
  have kA2 : ∀ a, a ≠ p → g7.get? a = HA2.get? a := fun a hap => by rw [eg7, get?_put_ne hap]
  have fwd1 : ∀ a o, HA.get? a = some o → h.size + 4 ≤ a → a ≠ kb1 + 2 → HA2.get? a = some o := by
    intro a o ha h4 h6
    have e6 : g6.get? a = some o := by rw [kHA6 a (by omega) (by omega) (by omega) (by omega)]; exact ha
    rw [← kA2 a (by omega), k7 a (get?_lt e6) (by omega) (by omega) (by omega) h6]; exact e6
  have sfw1 : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA a va' 0#32 dd → h.size + 4 ≤ a → h.size + 4 ≤ va' →
      a ≠ kb1 + 2 → va' ≠ kb1 + 2 → StrFields HA2 a va' 0#32 dd := by
    intro a va' dd hf' h1 h2 h3 h4
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    exact ⟨⟨ffs', fwd1 a _ fo h1 h3, f0', f1'⟩, fwd1 va' _ hf'.arr h2 h4, hf'.coder01, hf'.small, hf'.even⟩
  have back : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ m → HA2.get? a = some o := by
    intro a o ha hap hab ham
    have e6 : g6.get? a = some o := by rw [kh6 a (get?_lt ha) hap hab ham]; exact ha
    rw [← kA2 a hap, k7 a (get?_lt e6) hap hab ham (by have := get?_lt ha; omega)]; exact e6
  have stA2 : HA2.statics = h.statics := by have := s7; rw [eg7] at this; exact this.trans (s6.trans (s5.trans st4))
  have dnA2 : HA2.done = h.done := by have := d7; rw [eg7] at this; exact this.trans (d6.trans (d5.trans dn4))
  have miA2 : HA2.mirrors = h.mirrors := by have := mi7; rw [eg7] at this; exact this.trans (m6.trans (m5.trans mi4))
  have stdA : ∀ c, HA2.started c = h.started c := fun c => started_of stA2 dnA2 c
  have soA : ∀ c, HA2.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stA2]
  have hOfA : OfReady HA2 e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1, v2⟩⟩ := hOf
    exact ⟨by rw [stdA]; exact r1', by rw [stdA]; exact r2', ⟨svs, by rw [soA]; exact s1', s2'⟩,
      ⟨lws, by rw [soA]; exact l1, l2, back e0 _ l3 (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 hm)⟩,
      by rw [stdA]; exact r5', ⟨hvs', by rw [soA]; exact v1, v2⟩⟩
  have hLRA : LatinReady HA2 ia := by
    obtain ⟨l1, l2, lvs, lfs, l3, l4, l5⟩ := hLR
    exact ⟨by rw [stdA]; exact l1, by rw [stdA]; exact l2, lvs, lfs, by rw [soA]; exact l3, l4,
      back ia _ l5 (ne_obj l5 hP.obj (by decide)) (ne_obj l5 hB.obj (by decide)) (ne_obj l5 hm (by decide))⟩
  obtain ⟨left, hcase⟩ := twoReady_of_filed2C (n1 := h.size + 4) (kb1 := kb1) (H := HA2)
    (fwd1 _ _ filed1.node (by omega) (by omega)) (sfw1 filed1.name (by omega) (by omega) (by omega) (by omega))
    (fwd1 _ _ filed1.list (by omega) (by omega)) (fwd1 _ _ filed1.elems (by omega) (by omega))
    (sfw1 filed1.value (by omega) (by omega) (by omega) (by omega)) filed2 (by omega) hA1 hA2 hne12 hk1 hk2 heq hdiff
    hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
    (by rw [stdA]; exact a4) (by rw [stdA]; exact a5) (by rw [stdA]; exact a6) (by rw [stdA]; exact a7)
    (by rw [stdA]; exact a8) (by rw [stdA]; exact a9) (by rw [stdA]; exact a10) (by rw [stdA]; exact a11)
    (hR.sb.of_statics stA2 dnA2).str hLRA
    (back filt _ hf (ne_obj hf hP.obj (by decide)) (ne_obj hf hB.obj (by decide)) (ne_obj hf hm (by decide)))
    (back cmp _ hc (ne_obj hc hP.obj (by decide)) (ne_obj hc hB.obj (by decide)) (ne_obj hc hm (by decide)))
    (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [soA]; exact x1, x2⟩)
    (by rw [miA2]; exact hmo) (by rw [miA2]; exact hmt) (by rw [miA2]; exact hmu) hne
  obtain ⟨ka, va, kb, vb, hord, hT⟩ : ∃ ka va kb vb,
      ((((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat < ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat ∧ ka = kb1 + 1 ∧ va = h.size + 4 + 4 ∧ kb = kb2 + 1 ∧ vb = g6.size + 4 + 4) ∨
      (((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat < ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx1)) 0 idx1))).toNat ∧ ka = kb2 + 1 ∧ va = g6.size + 4 + 4 ∧ kb = kb1 + 1 ∧ vb = h.size + 4 + 4)) ∧
      TwoReady HA2 m filt ka va kb vb left xE := by
    rcases hcase with ⟨hlt, hT⟩ | ⟨hgt, hT⟩
    · exact ⟨_, _, _, _, Or.inl ⟨hlt, rfl, rfl, rfl, rfl⟩, hT⟩
    · exact ⟨_, _, _, _, Or.inr ⟨hgt, rfl, rfl, rfl, rfl⟩, hT⟩
  have hbA2 : HA2.get? b = some (.obj 2935 fs7) := by rw [← kA2 b (Ne.symm npb)]; exact hB7.obj
  have hO7 := hT.keep (h' := g7) (by rw [eg7]; rfl) (by rw [eg7]; rfl) (by rw [eg7]; rfl)
    (fun a _ hap _ => kA2 a hap) filed2.parser hbA2
  -- (6) the final LF
  have hso7 : ∀ c, g7.staticsOf? c = h.staticsOf? c := fun c => by
    rw [eg7]; simp only [Heap.staticsOf?]; exact congrArg (fun st => st.lookup c) stA2
  have hpA := get?_lt filed2.parser
  have P7 : Parser g7 p (g6.size + 2) ((((((pfs.setIfInBounds 0 (.ref (.addr (h.size + 2)))).setIfInBounds 5
      (.long (grown S idx1 (E1 - L1)))).setIfInBounds 6 (.ref x10)).setIfInBounds 0 (.ref (.addr (g6.size + 2)))).setIfInBounds 5
      (.long (grown (grown S idx1 (E1 - L1)) idx2 (E2 - L2)))).setIfInBounds 6 (.ref xcr))
      (grown (grown S idx1 (E1 - L1)) idx2 (E2 - L2)) MAX vs := by
    refine ⟨by rw [eg7]; exact get?_put_self hpA, ?_, ?_, ⟨ws, by rw [hso7]; exact hsp, hmax, D0, hD, hD0⟩,
      by rw [hso7]; exact hP.st⟩
    · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp; omega)
    · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  obtain ⟨g8, hh, r8, g8p, oh, ⟨fs8, hB8⟩, s8, d8, k8⟩ := resumeOrEndHeaders_lf2 env P7
    (by (repeat rw [setIf_other (by decide)]); exact hp4) hfin (by rw [hso7]; exact hU) hU10 hO7 hB7 (by omega)
    (by rw [show pos + 1 + n2 + 1 + 1 + 1 + off = pos + n2 + 4 + off by omega]; exact hlf2) npb
  have sfw8 : ∀ {a va' : Nat} {dd : Array I32}, StrFields HA2 a va' 0#32 dd → StrFields g8 a va' 0#32 dd := by
    intro a va' dd hf'
    obtain ⟨ffs', fo, f0', f1'⟩ := hf'.obj
    have go : ∀ x o, HA2.get? x = some o → x ≠ p → x ≠ b → g8.get? x = some o := fun x o hx hxp hxb => by
      have e7 : g7.get? x = some o := by rw [kA2 x hxp]; exact hx
      rw [k8 x (get?_lt e7) hxp hxb]; exact e7
    exact ⟨⟨ffs', go a _ fo (ne_obj fo filed2.parser (by decide)) (ne_obj fo hbA2 (by decide)), f0', f1'⟩,
      go va' _ hf'.arr (ne_iarr hf'.arr filed2.parser) (ne_iarr hf'.arr hbA2), hf'.coder01, hf'.small, hf'.even⟩
  have st12181 : ∀ a sfs, h.get? a = some (.obj 12181 sfs) → g4.get? a = some (.obj 12181 sfs) ∧
      g5.get? a = some (.obj 12181 sfs) ∧ g6.get? a = some (.obj 12181 sfs) ∧ g7.get? a = some (.obj 12181 sfs) ∧
      g8.get? a = some (.obj 12181 sfs) := by
    intro a sfs ha
    have hal := get?_lt ha
    have hap : a ≠ p := ne_obj ha hP.obj (by decide)
    have hab : a ≠ b := ne_obj ha hB.obj (by decide)
    have ham : a ≠ m := ne_obj ha hm (by decide)
    have e4 : g4.get? a = some (.obj 12181 sfs) := by rw [k4 a hal hap hab ham]; exact ha
    have e5 : g5.get? a = some (.obj 12181 sfs) := by rw [o5 a hap hab (by omega) (by omega)]; exact e4
    have e6 : g6.get? a = some (.obj 12181 sfs) := by rw [o6 a hap hab]; exact e5
    have e7 : g7.get? a = some (.obj 12181 sfs) := by rw [kA2 a hap]; exact back a _ ha hap hab ham
    exact ⟨e4, e5, e6, e7, by rw [k8 a (get?_lt e7) hap hab]; exact e7⟩
  refine ⟨g4, g5, g6, g7, g8, r4, r5, r6, r7, r8, ⟨_, _, g4p, setIf_self (by simp; omega), hB4⟩,
    ⟨_, _, af5, setIf_self (by simp; omega), by rw [show pos + n2 + 2 = pos + 1 + n2 + 1 by omega]; exact hB5⟩,
    ⟨_, _, af6, setIf_self (by simp; omega), by rw [show pos + n2 + 3 = pos + 1 + n2 + 1 + 1 by omega]; exact hB6⟩,
    ⟨_, _, P7.obj, setIf_self (by simp; omega), by rw [show pos + n2 + 4 = pos + 1 + n2 + 1 + 1 + 1 by omega]; exact hB7⟩,
    st12181, _, hh, kb1 + 1, kb2 + 1, h.size + 4 + 4, g6.size + 4 + 4, D1, D2, g8p, ?_, ?_, ?_, ?_, ?_,
    hRep1, hRep2', ⟨ka, va, kb, vb, left, hord, oh⟩, ⟨kb1, sfw8 (sfw1 filed1.name (by omega) (by omega) (by omega) (by omega))⟩,
    sfw8 (sfw1 filed1.value (by omega) (by omega) (by omega) (by omega)), ⟨kb2, sfw8 filed2.name⟩, sfw8 filed2.value,
    ⟨fs8, by rw [show pos + n2 + 5 = pos + 1 + n2 + 1 + 1 + 1 + 1 by omega]; exact hB8⟩, ?_, ?_⟩
  · repeat rw [setIf_other (by decide)]
  · repeat rw [setIf_other (by decide)]
  · rw [setIf_other (by decide)]; exact setIf_self (by simp; omega)
  · exact setIf_self (by simp; omega)
  · rw [setIf_other (by decide), setIf_other (by decide)]; exact setIf_self (by simp; omega)
  · intro a o ha hap hab ham
    have e7 : g7.get? a = some o := by rw [kA2 a hap]; exact back a o ha hap hab ham
    rw [k8 a (get?_lt e7) hap hab]; exact e7
  · rw [s8, eg7]; exact stA2


open Specs.JDKInteger (DigitReady decVal) in
open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`parse(input)`** (virtual) on a whole head with **two header fields whose names have capitals**
    (`Content-Type`, `Content-Length`): as `parse_twoFields`, but each field is filed under its name
    lowered (a new string), for a locale whose language object is a string that is not the interned
    `"tr"`, `"az"` or `"lt"` (`LangSafe`); the names are compared lowered. Otherwise as
    **`parse(input)`** (virtual) on a whole head with **two header fields**, from `INITIAL`: as
    `parse_oneField`, with a second field's line after the first's CR LF. It returns true; the
    parser is `FINISHED` with the status line and code, no map, and as its headers an
    `HttpHeaders` with both fields (`TwoHeader`, the field of the lower bucket at the root); the
    buffer is past the head. The names are to differ and to fall in different buckets
    (`hpair`). -/
theorem parse_twoFieldsC (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu ia bl lang : Nat}
    {pos lim off n0 n n2 idx L E idx2 L2 E2 fi1 fi2 : Nat} {lfs bfs langfs : Array Value} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    {xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX) (hUp : UpperReady h)
    (hloc : h.get? loc = some (.obj 3624 lfs)) (hloc0 : lfs[0]? = some (.ref (.addr bl)))
    (hblo : h.get? bl = some (.obj 6709 bfs)) (hblo0 : bfs[0]? = some (.ref (.addr lang)))
    (hlangO : h.get? lang = some (.obj 1 langfs)) (hLS : LangSafe h lang)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (a1 : h.started 12763 = true) (a2 : h.started 2251 = true)
    (a3 : h.started 11886 = true) (a4 : h.started 3417 = true) (a5 : h.started 3582 = true)
    (a6 : h.started 3588 = true) (a7 : h.started 3424 = true) (a8 : h.started 2322 = true)
    (a9 : h.started 3745 = true) (a10 : h.started 3440 = true) (a11 : h.started 3467 = true)
    (hLR : LatinReady h ia) (hf : h.get? filt = some (.obj 12764 ffs)) (hc : h.get? cmp = some (.obj 2312 cfs))
    (hX : EmptyIs h xE) (hmo : h.mirrors.lookup (.arr (.cls 0)) = some mo)
    (hmt : h.mirrors.lookup (.cls 3742) = some mt) (hmu : h.mirrors.lookup (.cls 3467) = some mu) (hne : mt ≠ mu)
    (hm : h.get? m = some (.obj 3539 mfs)) (hm2 : mfs[2]? = some (.ref .null)) (hm4 : mfs[4]? = some (.int 0#32))
    (hm5 : mfs[5]? = some (.int mc)) (hm6 : mfs[6]? = some (.int 0#32)) (hmsz : 8 ≤ mfs.size)
    (hB : BufAt h b hb fs pos lim off data)
    -- the status line, its CR LF
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hn016 : n0 < 16)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR LF; then CR LF
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13) (hlf1 : ubyte data (pos + n0 + 3 + n + 1 + off) = 10)
    -- the second field's line: its first character, n2 more, CR LF; then CR LF
    (hc1 : ubyte data (pos + n0 + n + 5 + off) ≠ 13 ∧ ubyte data (pos + n0 + n + 5 + off) ≠ 10 ∧ ubyte data (pos + n0 + n + 5 + off) ≠ 32 ∧
      ubyte data (pos + n0 + n + 5 + off) ≠ 9)
    (hline2 : ∀ i < n2, ubyte data (pos + n0 + n + 5 + 1 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + n + 5 + 1 + off + i) ≠ 10)
    (hcr2 : ubyte data (pos + n0 + n + 5 + 1 + off + n2) = 13) (hlf2 : ubyte data (pos + n0 + n + 5 + n2 + 2 + off) = 10)
    (hcr3 : ubyte data (pos + n0 + n + 5 + n2 + 3 + off) = 13) (hlf3 : ubyte data (pos + n0 + n + 5 + n2 + 4 + off) = 10)
    (hroom : pos + n0 + n + n2 + 9 < lim) (hn16 : n + 1 < 16)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) → AddPreC D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) fi1)
    (hok2 : MaxOK MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) (BitVec.ofNat 32 1)) (hlen2 : 1 + n2 < 16)
    (hM2 : (n2 : Int) ≤ (readMax MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) 1).toInt)
    (hfield2 : ∀ D, Rep D (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) → AddPreC D idx2 L2 E2 MAX (grown ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) idx (E - L)) fi2)
    (hpair : ∀ D1 D2, Rep D1 (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) → Rep D2 (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) →
      ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx)) 0 idx))).toNat ≠ ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat ∧
      ∃ kk, kk < idx ∧ kk < idx2 ∧ (∀ i < kk, lowc (ubyte D1 i) = lowc (ubyte D2 i)) ∧
        lowc (ubyte D1 kk) ≠ lowc (ubyte D2 kk)) :
    ∃ h' pf S1 va1 d1 hh k1 k2 v1 v2 D1 D2, Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.returned (some (.int (1#32 &&& 1#32))) h') ∧
      h'.get? p = some (.obj 12176 pf) ∧ pf[1]? = some (.ref (.addr S1)) ∧
      StrFields h' S1 va1 0#32 d1 ∧ fieldUnits 0#32 d1 = lineFrom data (pos + off) n0 ∧
      pf[2]? = some (.int (BitVec.ofNat 32 (decVal (((lineFrom data (pos + off) n0).drop 9).take 3)))) ∧
      pf[3]? = some (.ref (.addr hh)) ∧ pf[4]? = some (.ref .null) ∧ pf[6]? = vs[12]? ∧
      Rep D1 (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) ∧ Rep D2 (ubyte data (pos + n0 + n + 5 + off) :: headerFrom data (pos + n0 + n + 5 + 1 + off) n2) ∧
      (∃ ka va kb vb left, ((((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx)) 0 idx))).toNat < ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat ∧ ka = k1 ∧ va = v1 ∧ kb = k2 ∧ vb = v2) ∨
          (((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D2 0 idx2)) 0 idx2))).toNat < ((16#32 - 1#32) &&& spread (hashFrom 0#32 (lineFrom (lowered (Specs.JDKSubstring.ranged D1 0 idx)) 0 idx))).toNat ∧ ka = k2 ∧ va = v2 ∧ kb = k1 ∧ vb = v1)) ∧ TwoHeader h' hh ka va kb vb left xE) ∧
      (∃ ka1, StrFields h' k1 ka1 0#32 (lowered (Specs.JDKSubstring.ranged D1 0 idx))) ∧ StrFields h' v1 (v1 + 1) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D1 (idx + 1) D1.size) L E) ∧
      (∃ ka2, StrFields h' k2 ka2 0#32 (lowered (Specs.JDKSubstring.ranged D2 0 idx2))) ∧ StrFields h' v2 (v2 + 1) 0#32 (Specs.JDKSubstring.ranged (Specs.JDKSubstring.ranged D2 (idx2 + 1) D2.size) L2 E2) ∧
      (∃ fs', BufAt h' b hb fs' (pos + n0 + n + n2 + 10) lim off data) := by
  obtain ⟨ws, hsp, hmax, D0, hD, hD0⟩ := hP.cls
  have npb : p ≠ b := ne_obj hP.obj hB.obj (by decide)
  have nphb : p ≠ hb := by intro e; have := hB.fdata; rw [← e, hP.obj] at this; cases this
  obtain ⟨sbfs, sbo, -⟩ := hsb.obj
  obtain ⟨sbd, sbv, sbsz, -⟩ := hsb.arr
  have nps : p ≠ sbA := ne_obj hP.obj sbo (by decide)
  have npv : p ≠ va := by intro e; have := hP.obj; rw [e, sbv] at this; cases this
  have nbs : b ≠ sbA := ne_obj hB.obj sbo (by decide)
  have nbv : b ≠ va := by intro e; have := hB.obj; rw [e, sbv] at this; cases this
  have nhs : hb ≠ sbA := by intro e; have := hB.fdata; rw [e, sbo] at this; cases this
  -- the states
  obtain ⟨s0, -, v0, -, -⟩ := hS 0 (by omega)
  obtain ⟨s1, -, v1, -, -⟩ := hS 1 (by omega)
  obtain ⟨s2, -, v2, -, -⟩ := hS 2 (by omega)
  obtain ⟨s3, -, v3, -, -⟩ := hS 3 (by omega)
  obtain ⟨s4, -, v4, -, -⟩ := hS 4 (by omega)
  obtain ⟨s7, -, v7, -, -⟩ := hS 7 (by omega)
  obtain ⟨s8, -, v8, -, -⟩ := hS 8 (by omega)
  obtain ⟨s9, -, v9, -, -⟩ := hS 9 (by omega)
  obtain ⟨s10, -, v10, -, -⟩ := hS 10 (by omega)
  obtain ⟨s11, -, v11, -, -⟩ := hS 11 (by omega)
  obtain ⟨s12, -, v12, -, -⟩ := hS 12 (by omega)
  -- (0) `requireNonNull(input, "null input")`: the string is interned
  obtain ⟨iS, iD, iM, iG, iO⟩ := intern_facts h "null input"
  obtain ⟨hI, eI⟩ : ∃ y, y = (h.intern "null input").2 := ⟨_, rfl⟩
  rw [← eI] at iS iD iM iG iO
  have soI : ∀ c, hI.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, iS]
  have kI : Kept h hI p b := ⟨iS, iD, fun a ha _ _ => iO a ha, iG, iM⟩
  have hSI : StatesOK hI vs := hS.keep (fun a fs ha => by rw [iO a (get?_lt ha)]; exact ha)
  have hpI : hI.get? p = some (.obj 12176 pfs) := by rw [iO p (get?_lt hP.obj)]; exact hP.obj
  have hBI : BufAt hI b hb fs pos lim off data :=
    hB.frame (iO b (get?_lt hB.obj)) (iO hb (get?_lt hB.fdata))
  have hsbI : SB hI sbA va [] := hsb.frame (iO sbA (get?_lt sbo)) (iO va (get?_lt sbv))
  have hRI : FieldReady hI e0 f loc MAX := hR.keep hP.obj hm iS iD (fun x hx _ _ => iO x hx)
  -- (1) INITIAL: the state becomes STATUS_LINE
  obtain ⟨H0, eH0⟩ : ∃ y, y = hI.put p (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := ⟨_, rfl⟩
  have h0p : H0.get? p = some (.obj 12176 (pfs.setIfInBounds 6 (.ref (.addr s1)))) := by
    rw [eH0]; exact get?_put_self (get?_lt hpI)
  have k0 : ∀ a, a ≠ p → H0.get? a = hI.get? a := fun a hap => by rw [eH0, get?_put_ne hap]
  have hS0 : StatesOK H0 vs := hSI.keep (fun a fs ha => by rw [k0 a (ne_obj ha hpI (by decide))]; exact ha)
  have hB0 : BufAt H0 b hb fs pos lim off data := hBI.frame (k0 b (Ne.symm npb)) (k0 hb (Ne.symm nphb))
  have hsb0 : SB H0 sbA va [] := hsbI.frame (k0 sbA (Ne.symm nps)) (k0 va (Ne.symm npv))
  have st0 : H0.statics = h.statics := by rw [eH0]; exact iS
  have so0 : ∀ c, H0.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st0]
  -- (2) STATUS_LINE: the status line, up to its CR
  obtain ⟨H1, r1, sb1, ⟨fs1, B1⟩, h1p, st1, dn1, o1, mi1, str1⟩ := readResumeStatusLine_runs (n := n0) env
    (hRI.sb.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0 hB0 hsl hscr (by omega) (by simp; omega) (by simpa using hM0)
  simp only [List.nil_append] at sb1
  have sbH : h.get? sbA = some (.obj 2314 sbfs) := sbo
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a hap hab has hav, k0 a hap, iO a ha]
  have stH1 : H1.statics = h.statics := st1.trans st0
  have dnH1 : H1.done = h.done := by rw [dn1, eH0]; exact iD
  have soH1 : ∀ c, H1.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stH1]
  have hS1 : StatesOK H1 vs := hS.keep (fun a fs ha => by
    rw [kh1 a (get?_lt ha) (ne_obj ha hP.obj (by decide)) (ne_obj ha hB.obj (by decide)) (ne_obj ha sbo (by decide))
      (by intro e; rw [e, sbv] at ha; cases ha)]; exact ha)
  have hR1 : FieldReady H1 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv stH1 dnH1 kh1
  have hrD1 : DigitReady H1 := digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeed_runs env hR1.sb hrD1 hR1.arrays hl1 h1p (by simp; omega)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.sb)
      (by rw [setIf_other (by decide), setIf_other (by decide)]; exact hP.size) (setIf_self (by simp; omega))
      (by rw [soH1]; exact hP.st) v3 (by simpa using n12) v4 sb1 (by rw [hlenS]; exact hn0) hpre hdig h100 B1 (by omega)
      (by rw [show pos + n0 + 1 + off = pos + n0 + 1 + off from rfl]; exact hlf)
  rw [hlenS] at f2_5
  have soH2 : ∀ c, H2.staticsOf? c = h.staticsOf? c := fun c => by
    simp only [Heap.staticsOf?, k2.statics, stH1]
  have hP2 : Parser H2 p nsb pfs2 ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) MAX vs :=
    ⟨h2p, f2_0, f2_5, ⟨ws, by rw [soH2]; exact hsp, hmax, D0, hD, hD0⟩, by rw [soH2]; exact hP.st⟩
  have hb1 : b < H1.size := get?_lt B1.obj
  have hhb1 : hb < H1.size := get?_lt B1.fdata
  have nbn : b ≠ nsb := by omega
  have nbv' : b ≠ nva := by omega
  have nhn : hb ≠ nsb := by omega
  have nhv' : hb ≠ nva := by omega
  have hS2 : StatesOK H2 vs := hS1.keep (fun a fs ha => by
    rw [k2.objs a (get?_lt ha) (ne_obj ha h1p (by decide)) (ne_obj ha B1.obj (by decide))]; exact ha)
  -- (4) STATUS_LINE_END: the field's first character
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, t3⟩ := maybeStartHeaders_char env (k2.sbReady hR1.sb) hP2 v7 hsb2 B2
    (by omega) (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp)
    (by simpa using hok) ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide)) (by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (5) HEADER: the rest of its line, up to its CR
  obtain ⟨H4, r4, af4, sb4, ⟨fs4, B4⟩, st4, dn4, o4, mi4, t4⟩ := readResumeHeader_runs (n := n) env
    ((k2.sbReady hR1.sb).of_statics st3 dn3) hP3 v8 sb3 B3 ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + off + i = pos + n0 + 3 + off + i by omega]; exact hline i hi)
    (by rw [show pos + n0 + 1 + 1 + 1 + off + n = pos + n0 + 3 + off + n by omega]; exact hcr) (by omega)
    (by simp; omega) (by simpa using hM)
  have hP4 := hP3.after af4 st4
  simp only [After] at af4
  rw [setIf_twice] at hP4 af4
  have hS4 : StatesOK H4 vs := hS3.keep (fun a fs ha => by
    have h3p : H3.get? p = some (.obj 12176 (pfs2.setIfInBounds 6 (.ref (.addr s7)))) := af3
    rw [o4 a (ne_obj ha h3p (by decide)) (ne_obj ha B3.obj (by decide)) (by obtain ⟨_, o, _⟩ := sb3.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sb3.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (6) HEADER_FOUND_CR: its LF
  have n89 : (s8 : Nat) ≠ s9 := by have := hS.ne (by omega) (by omega) (show 8 ≠ 9 by decide) v8 v9; simpa using this
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, t5⟩ := resumeOrLF_lf env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
    (by simpa using n89) v10 sb4 B4 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + off = pos + n0 + 3 + n + 1 + off by omega]; exact hlf1) ⟨npb, nphb, nbn, nbv'⟩
  have hP5 := hP4.after af5 st5
  simp only [After] at af5
  rw [setIf_twice] at hP5 af5
  have hS5 : StatesOK H5 vs := hS4.keep (fun a fs ha => by
    rw [o5 a (ne_obj ha af4 (by decide)) (ne_obj ha B4.obj (by decide))]; exact ha)
  -- what is unchanged at H5, from h
  have ex : ∀ a, a < h.size → ∃ o, h.get? a = some o := fun a ha => by
    unfold Heap.size at ha; exact ⟨h.objs[a]'ha, by unfold Heap.get?; exact Array.getElem?_eq_getElem ha⟩
  have kh5 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H5.get? a = h.get? a := fun a ha hap hab has hav => by
    obtain ⟨o, ho⟩ := ex a ha
    have h1a : H1.get? a = some o := (kh1 a ha hap hab has hav).trans ho
    have := get?_lt h1a
    rw [o5 a hap hab, o4 a hap hab (by omega) (by omega), o3 a hap hab (by omega) (by omega),
      k2.objs a this hap hab, kh1 a ha hap hab has hav]
  have st5' : H5.statics = h.statics := by rw [st5, st4, st3, k2.statics, stH1]
  have dn5' : H5.done = h.done := by rw [dn5, dn4, dn3, k2.done, dnH1]
  have mi5' : H5.mirrors = h.mirrors := by rw [mi5, mi4, mi3, k2.mirrors, mi1, eH0]; exact iM
  have hR5 : FieldReady H5 e0 f loc MAX := hR.keep4 hP.obj hB.obj sbo sbv st5' dn5' kh5
  have hml := get?_lt hm
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have nms : m ≠ sbA := ne_obj hm sbo (by decide)
  have nmv : m ≠ va := by intro e; rw [e, sbv] at hm; cases hm
  have hm5' : H5.get? m = some (.obj 3539 mfs) := by rw [kh5 m hml nmp nmb nms nmv]; exact hm
  -- (7) HEADER_FOUND_CR_LF: the CR; the field is filed
  have e2 : pos + n0 + 1 + 1 + off = pos + n0 + 2 + off := by omega
  have e3 : pos + n0 + 1 + 1 + off + 1 = pos + n0 + 3 + off := by omega
  simp only [List.nil_append, List.singleton_append, e2, e3] at sb5
  -- (7) the readiness facts, after the first line
  have stdg : ∀ c, H5.started c = h.started c := fun c => started_of st5' dn5' c
  have sog : ∀ c, H5.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, st5']
  have kept5 : ∀ a o, h.get? a = some o → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H5.get? a = some o :=
    fun a o ha hap hab has hav => by rw [kh5 a (get?_lt ha) hap hab has hav]; exact ha
  have hOf5 : OfReady H5 e0 cmp noh := by
    obtain ⟨r1', r2', ⟨svs, s1', s2'⟩, ⟨lws, l1, l2, l3⟩, r5', ⟨hvs', v1', v2'⟩⟩ := hOf
    exact ⟨by rw [stdg]; exact r1', by rw [stdg]; exact r2', ⟨svs, by rw [sog]; exact s1', s2'⟩,
      ⟨lws, by rw [sog]; exact l1, l2, kept5 e0 _ l3 (ne_rarr l3 hP.obj) (ne_rarr l3 hB.obj) (ne_rarr l3 sbo)
        (by intro e; rw [e, sbv] at l3; cases l3)⟩,
      by rw [stdg]; exact r5', ⟨hvs', by rw [sog]; exact v1', v2'⟩⟩
  have hLR5 : LatinReady H5 ia := by
    obtain ⟨l1, l2, lvs, lfs, l3, l4, l5⟩ := hLR
    exact ⟨by rw [stdg]; exact l1, by rw [stdg]; exact l2, lvs, lfs, by rw [sog]; exact l3, l4,
      kept5 ia _ l5 (ne_obj l5 hP.obj (by decide)) (ne_obj l5 hB.obj (by decide)) (ne_obj l5 sbo (by decide))
        (by intro e; rw [e, sbv] at l5; cases l5)⟩
  have g5f : ∀ {a c : Nat} {fs' : Array Value}, h.get? a = some (.obj c fs') → c ≠ 12176 → c ≠ 2935 → c ≠ 2314 →
      H5.get? a = some (.obj c fs') := fun ha h1 h2 h3 =>
    kept5 _ _ ha (ne_obj ha hP.obj h1) (ne_obj ha hB.obj h2) (ne_obj ha sbo h3) (by intro e; rw [e, sbv] at ha; cases ha)
  rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 = pos + n0 + n + 5 by omega] at B5
  have hlook : ∀ u, u ≠ utf16 "HTTP/1." → u ≠ utf16 "null input" → H5.strings.lookup u = h.strings.lookup u := by
    intro u u1 u2
    rw [t5, t4, t3, lk2 u u1, str1, eH0]
    show hI.strings.lookup u = _
    rw [eI]; exact intern_lookup' u2
  have hLS5 : LangSafe H5 lang :=
    ⟨fun a ha => by rw [hlook _ (by decide) (by decide)] at ha; exact hLS.1 a ha,
     fun a ha => by rw [hlook _ (by decide) (by decide)] at ha; exact hLS.2.1 a ha,
     fun a ha => by rw [hlook _ (by decide) (by decide)] at ha; exact hLS.2.2 a ha⟩
  have hU5 : UpperReady H5 := by
    obtain ⟨uvs, uba, uB, u1, u2, u3, u4⟩ := hUp
    exact ⟨uvs, uba, uB, by simp only [Heap.staticsOf?, st5']; exact u1, u2,
      by rw [kh5 uba (get?_lt u3) (ne_iarr u3 hP.obj) (ne_iarr u3 hB.obj) (ne_iarr u3 sbo)
        (by intro e; rw [e, sbv] at u3; cases u3)]; exact u3, u4⟩
  -- (8) the second field, and the end of the head
  obtain ⟨g4, g5, g6, g7, g8, r6, r7, r8, r9, r10, ⟨pf4, _, g4p, g4p6, B6⟩, ⟨pf5, _, g5p, g5p6, B7⟩, ⟨pf6, _, g6p, g6p6, B8⟩,
    ⟨pf7, _, g7p, g7p6, B9⟩, st12181, pf, hh, kn1, kn2, vn1, vn2, D1, D2, g8p, pf1, pf2, pf3, pf4', pf6', hRep1, hRep2, hTH,
    n1s, v1s, n2s, v2s, ⟨fs10, B10⟩, back8, st8⟩ := fieldsTwoC_runs (pos := pos + n0 + n + 5) (n2 := n2) env hR5 hU5
      (g5f hloc (by decide) (by decide) (by decide)) hloc0 (g5f hblo (by decide) (by decide) (by decide)) hblo0
      (g5f hlangO (by decide) (by decide) (by decide)) hLS5 hP5
      (by simp only [Array.size_setIfInBounds, sz2]; omega)
      (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      v7 v8 v9 v10 (by simpa using n89) v11 v12 sb5 (by simp) (by rw [sog]; exact hU) hU10 hOf5
      (by rw [stdg]; exact a1) (by rw [stdg]; exact a2) (by rw [stdg]; exact a3)
      (by rw [stdg]; exact a4) (by rw [stdg]; exact a5) (by rw [stdg]; exact a6) (by rw [stdg]; exact a7)
      (by rw [stdg]; exact a8) (by rw [stdg]; exact a9) (by rw [stdg]; exact a10) (by rw [stdg]; exact a11) hLR5
      (g5f hf (by decide) (by decide) (by decide)) (g5f hc (by decide) (by decide) (by decide))
      (by obtain ⟨xw, x1, x2⟩ := hX; exact ⟨xw, by rw [sog]; exact x1, x2⟩)
      (by rw [mi5']; exact hmo) (by rw [mi5']; exact hmt) (by rw [mi5']; exact hmu) hne hm5' hm2 hm4 hm5 hm6 hmsz B5
      (by omega) hc1 hline2 hcr2 hlf2 hcr3 hlf3 ⟨npb, nbn, nbv', nhn, nhv'⟩ hfield hok2 hlen2 hM2 hfield2 hpair
  -- the states at the last heaps
  have hS6 : StatesOK g4 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).1)
  have hS7 : StatesOK g5 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.1)
  have hS8 : StatesOK g6 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.2.1)
  have hS9 : StatesOK g7 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.2.2.1)
  have hS10 : StatesOK g8 vs := hS5.keep (fun a fs ha => (st12181 a fs ha).2.2.2.2)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1''⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
  obtain ⟨r7', p7', j7'⟩ := hS6.at (by omega) v7
  obtain ⟨r8', p8', j8'⟩ := hS7.at (by omega) v8
  obtain ⟨r10', p10', j10'⟩ := hS8.at (by omega) v10
  obtain ⟨r11', p11', j11'⟩ := hS9.at (by omega) v11
  obtain ⟨r12', p12', j12'⟩ := hS10.at (by omega) v12
  have so8 : g8.staticsOf? 12181 = some vs := by simp only [Heap.staticsOf?, st8]; rw [← Heap.staticsOf?, sog]; exact hP.st
  -- the status line's string, kept from H2
  obtain ⟨sfs, so, sf0, sf1⟩ := hsf2.obj
  have hm2' : H2.get? m = some (.obj 3539 mfs) := by
    obtain ⟨o, ho⟩ := ex m hml
    rw [k2.objs m (get?_lt ((kh1 m hml nmp nmb nms nmv).trans ho)) nmp nmb, kh1 m hml nmp nmb nms nmv]; exact hm
  have back : ∀ a o, H2.get? a = some o → a ≠ p → a ≠ b → a ≠ nsb → a ≠ nva → a ≠ m → g8.get? a = some o := by
    intro a o ha hap hab han hav ham
    have e3' : H3.get? a = some o := by rw [o3 a hap hab han hav]; exact ha
    have e4' : H4.get? a = some o := by rw [o4 a hap hab han hav]; exact e3'
    have e5' : H5.get? a = some o := by rw [o5 a hap hab]; exact e4'
    exact back8 a o e5' hap hab ham
  have nSn : S1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj so o (by decide)
  have nSv : S1 ≠ nva := by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at so; cases so
  have nvn : va1 ≠ nsb := by obtain ⟨_, o, _⟩ := hsb2.obj; intro e; have := hsf2.arr; rw [e, o] at this; cases this
  have nvv : va1 ≠ nva := by
    obtain ⟨dd, o, hdd, _⟩ := hsb2.arr; intro e; have hx := hsf2.arr; rw [e, o] at hx; simp at hx
    have hl1 := fieldUnits_length (data := d1) (Or.inl rfl); rw [hu2, hlenS] at hl1; simp at hl1
    rw [← hx, hdd] at hl1; omega
  have hsfin : StrFields g8 S1 va1 0#32 d1 :=
    ⟨⟨sfs, back S1 _ so (ne_obj so h2p (by decide)) (ne_obj so B2.obj (by decide)) nSn nSv (ne_obj so hm2' (by decide)),
      sf0, sf1⟩,
      back va1 _ hsf2.arr (ne_iarr hsf2.arr h2p) (ne_iarr hsf2.arr B2.obj) nvn nvv (ne_iarr hsf2.arr hm2'),
      hsf2.coder01, hsf2.small, hsf2.even⟩
  refine ⟨g8, pf, S1, va1, d1, hh, kn1, kn2, vn1, vn2, D1, D2, ?_, g8p, ?_, hsfin, hu2, ?_, pf3, pf4', by rw [pf6']; exact v12.symm,
    hRep1, hRep2, hTH, n1s, v1s, n2s, v2s,
    ⟨fs10, by rw [show pos + n0 + n + n2 + 10 = pos + n0 + n + 5 + n2 + 5 by omega]; exact B10⟩⟩
  · refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
    rw [← eI]
    refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
    refine ARun.jump ?_
    refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
    rw [← eH0]
    refine iter_1 env h0p (setIf_self (by omega)) o1' k1'' hB0 (by omega) r1 ?_
    refine iter_2 env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) r2 ?_
    refine iter_4 env h2p f2_6 o4' k4' B2 (by omega) r3 ?_
    refine iter_7 env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o7' k7' B3 (by omega) r4 ?_
    refine iter_8 env af4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o8' k8' B4 (by omega) r5 ?_
    refine iter_10 env af5 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o10' k10' B5 (by omega) r6 ?_
    refine iter_7 env g4p g4p6 p7' j7' B6 (by omega) r7 ?_
    refine iter_8 env g5p g5p6 p8' j8' B7 (by omega) r8 ?_
    refine iter_10 env g6p g6p6 p10' j10' B8 (by omega) r9 ?_
    refine iter_11 env g7p g7p6 p11' j11' B9 (by omega) r10 ?_
    exact iter_fin env g8p pf6' p12' j12' so8 v12
  · rw [pf1, setIf_other (by decide)]; repeat rw [setIf_other (by decide)]
    exact f2_1
  · rw [pf2, setIf_other (by decide)]; repeat rw [setIf_other (by decide)]
    exact f2_2


end Specs.HttpCaps
