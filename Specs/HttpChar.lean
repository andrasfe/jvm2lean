/-
  Specs/HttpChar.lean — `%s` of a `Character`, for the parser's messages with a character in
  them (issue #16).

  NOT trusted.  `Character.toString()` is `String.valueOf(value)`: for a `LATIN1` character a new
  string of one byte (`StringLatin1.canEncode`, `StringLatin1.toBytes`, `new String(bytes, LATIN1)`).
-/
import Specs.HttpLong
import GenHttp.Facts.java_lang_StringLatin1

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpChar

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.HttpHeaderLine Specs.HttpHeaderField Specs.HttpHeaderMap
  Specs.HttpHeaderAdd Specs.HttpHeadEnd Specs.HttpHeadersOf Specs.PipeIO Specs.JDKBuffer Specs.JDKInteger Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps

/-- The byte of a `LATIN1` character, as a `byte[]` holds it. -/
abbrev byteOf (c : Nat) : I32 := BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 c))

theorem canEncodeC_runs (env : Env) {h : Heap} (hs : h.started 2318 = true) (c : Nat) (hc : c < 256) :
    Calls (GenHttp.Prog env) 2318 9806 [.int (BitVec.ofNat 32 c)] h (.returned (some (.int (1#32 &&& 1#32))) h) := by
  rw [GenHttp.java_lang_StringLatin1.«canEncode_C_Z».calls_iff env _ h hs]
  have h2 : BitVec.slt 255#32 (BitVec.ofNat 32 c) = false := by
    rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp; omega
  simp only [AReaches, GenHttp.java_lang_StringLatin1.«canEncode_C_Z».step, GenHttp.java_lang_StringLatin1.«canEncode_C_Z».step_b0, h2, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_StringLatin1.«canEncode_C_Z».step, GenHttp.java_lang_StringLatin1.«canEncode_C_Z».step_b3]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_StringLatin1.«canEncode_C_Z».step, GenHttp.java_lang_StringLatin1.«canEncode_C_Z».step_b6]
  exact ARun.halt

/-- The heap after `StringLatin1.toBytes(c)`: a new `byte[1]` at the heap's end holding `c`. -/
abbrev bytesOf (h : Heap) (c : Nat) : Heap :=
  (h.alloc (.iarr .byte (Array.replicate (BitVec.toNat 1#32) 0#32))).put h.size
    (.iarr .byte ((Array.replicate (BitVec.toNat 1#32) 0#32).setIfInBounds (BitVec.toNat 0#32)
      (storeNorm .byte (BitVec.signExtend 32 (BitVec.setWidth 8 (BitVec.ofNat 32 c))))))

theorem bytesOf_eq (h : Heap) (c : Nat) :
    bytesOf h c = (h.alloc (.iarr .byte (Array.replicate (BitVec.toNat 1#32) 0#32))).put h.size (.iarr .byte #[byteOf c]) := by
  simp only [bytesOf, byteOf, storeNorm]
  rw [Specs.JDKString.setWidth_signExtend8]; rfl

theorem toBytesC_runs (env : Env) {h : Heap} (hs : h.started 2318 = true) (c : Nat) :
    Calls (GenHttp.Prog env) 2318 9840 [.int (BitVec.ofNat 32 c)] h (.returned (some (.ref (.addr h.size))) (bytesOf h c)) := by
  rw [GenHttp.java_lang_StringLatin1.«toBytes».calls_iff env _ h hs]
  simp only [AReaches, GenHttp.java_lang_StringLatin1.«toBytes».step, GenHttp.java_lang_StringLatin1.«toBytes».step_b0, show BitVec.slt (1#32 : I32) 0#32 = false by decide, Bool.cond_false,
    Heap.withIArr, get?_alloc_self, isByteKind, Bool.cond_true,
    show inBounds 0#32 (Array.replicate (BitVec.toNat 1#32) (0#32 : I32)).size = true by decide]
  exact ARun.halt

/-- **`String.valueOf(c)`** of a `LATIN1` character (`COMPACT_STRINGS`): a new string at the
    heap's end of one byte, its array next to it. -/
theorem strValueOfC_runs (env : Env) {h : Heap} (hr : StringReady h) (c : Nat) (hc : c < 256) :
    ∃ H, Calls (GenHttp.Prog env) 1 9679 [.int (BitVec.ofNat 32 c)] h (.returned (some (.ref (.addr h.size))) H) ∧
      StrFields H h.size (h.size + 1) 0#32 #[byteOf c] ∧ Frame h H h.size ∧ H.size = h.size + 2 := by
  obtain ⟨vs, hvs, hv1⟩ := hr.string
  have hfl : (GenHttp.Prog env).fieldsOf 1 = #[.ref .null, .int 0#32, .int 0#32, .int 0#32] := by kernel_rfl
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 1 #[.ref .null, .int 0#32, .int 0#32, .int 0#32]) := ⟨_, rfl⟩
  have sH0 : H0.size = h.size + 1 := by rw [eH0, size_alloc]
  have hs0 : H0.get? h.size = some (.obj 1 #[.ref .null, .int 0#32, .int 0#32, .int 0#32]) := by rw [eH0]; exact get?_alloc_self _ _
  have st0 : H0.started 2318 = true := by rw [eH0]; exact hr.latin1
  obtain ⟨H1, eH1⟩ : ∃ y, y = bytesOf H0 c := ⟨_, rfl⟩
  have sH1 : H1.size = h.size + 2 := by rw [eH1, bytesOf, size_put, size_alloc, sH0]
  have hs1 : H1.get? h.size = some (.obj 1 #[.ref .null, .int 0#32, .int 0#32, .int 0#32]) := by
    rw [eH1, bytesOf, get?_put_ne (by omega), get?_alloc_lt (by omega)]; exact hs0
  have ha1 : H1.get? (h.size + 1) = some (.iarr .byte #[byteOf c]) := by
    rw [eH1, bytesOf_eq, ← sH0]; exact get?_put_self (by rw [size_alloc]; omega)
  have hnew := strNew_runs env (r := h.size + 1) hs1
  obtain ⟨H2, eH2⟩ : ∃ y, y = (H1.put h.size (.obj 1 ((#[Value.ref .null, .int 0#32, .int 0#32, .int 0#32] : Array Value).setIfInBounds 0
      (.ref (.addr (h.size + 1)))))).put h.size (.obj 1 (((#[Value.ref .null, .int 0#32, .int 0#32, .int 0#32] : Array Value).setIfInBounds 0
      (.ref (.addr (h.size + 1)))).setIfInBounds 1 (.int 0#32))) := ⟨_, rfl⟩
  rw [← eH2] at hnew
  have sH2 : H2.size = h.size + 2 := by rw [eH2, size_put, size_put, sH1]
  refine ⟨H2, ?_, ⟨⟨_, by rw [eH2]; exact get?_put_self (by rw [size_put]; omega), by simp, by simp⟩, ?_, Or.inl rfl,
      by simp, fun e => absurd e (by decide)⟩,
    ⟨by rw [eH2, eH1, eH0]; rfl, by rw [eH2, eH1, eH0]; rfl, fun x hx => ?_, by omega, by rw [eH2, eH1, eH0]; rfl, by rw [eH2, eH1, eH0]; rfl⟩, sH2⟩
  · rw [GenHttp.java_lang_String.«valueOf_C_Ljava_lang_String».calls_iff env _ h hr.started1]
    simp only [AReaches, GenHttp.java_lang_String.«valueOf_C_Ljava_lang_String».step, GenHttp.java_lang_String.«valueOf_C_Ljava_lang_String».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr.started1) ?_
    simp only [Heap.withStatic, Heap.withStatics, hvs, hv1, RetTy.proj, show decide ((1#32 : I32) = 0#32) = false by decide,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String.«valueOf_C_Ljava_lang_String».step, GenHttp.java_lang_String.«valueOf_C_Ljava_lang_String».step_b2]
    refine ARun.callRet (canEncodeC_runs env hr.latin1 c hc) rfl ?_
    simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_lang_String.«valueOf_C_Ljava_lang_String».step, GenHttp.java_lang_String.«valueOf_C_Ljava_lang_String».step_b5]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hr.started1) ?_
    rw [hfl, ← eH0]
    refine ARun.callRet (toBytesC_runs env st0 c) rfl ?_
    rw [← eH1, sH0]
    refine ARun.callRet (rv := none) hnew rfl ?_
    exact ARun.halt
  · rw [eH2, get?_put_ne (by omega), get?_put_ne (by omega)]; exact ha1
  · rw [eH2, get?_put_ne (by omega), get?_put_ne (by omega), eH1, bytesOf, get?_put_ne (by omega),
      get?_alloc_lt (by omega), eH0, get?_alloc_lt hx]

/-- **`c.toString()`** (through `Object`) of a `Character` holding a `LATIN1` character: a new
    string of one byte at the heap's end. -/
theorem charToString_runs (env : Env) {h : Heap} {a : Nat} {fs : Array Value} (hr : StringReady h)
    (ha : h.get? a = some (.obj 2183 fs)) (c : Nat) (hc : c < 256) (hf0 : fs[0]? = some (.int (BitVec.ofNat 32 c))) :
    ∃ H, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] h) (.returned (some (.ref (.addr h.size))) H) ∧
      StrFields H h.size (h.size + 1) 0#32 #[byteOf c] ∧ Frame h H h.size ∧ H.size = h.size + 2 := by
  obtain ⟨H, hv, hsf, hfr, hsz⟩ := strValueOfC_runs env hr c hc
  refine ⟨H, ?_, hsf, hfr, hsz⟩
  refine runs_virtual_of_select ha (show (GenHttp.Prog env).select 2183 9337 = some 8448 by kernel_rfl)
    (GenHttp.java_lang_Character.«toString__Ljava_lang_String».at_prog env) rfl ((GenHttp.java_lang_Character.«toString__Ljava_lang_String».correct _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_lang_Character.«toString__Ljava_lang_String».step, GenHttp.java_lang_Character.«toString__Ljava_lang_String».step_b0, Heap.withField, Heap.withObj, ha, hf0, RetTy.proj]
  exact ARun.callRet hv rfl ARun.halt

/-- **`print(fmt, arg, l)` of the specifier of `%s`** with any argument that is not
    `Formattable` and whose `toString()` (through `Object`) runs from `h` to `G1` and returns a
    `LATIN1` string (as `specPrint_s`, the case of a string, its own `toString()`). -/
theorem specPrint_gen (env : Env) {h G1 : Heap} {sp fmt b va cap a s sva ca : Nat} {cs : List Nat} {data : Array I32}
    {ffs afs : Array Value} (l : Ref)
    (hsp : h.get? sp = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])))
    (hfm : h.get? fmt = some (.obj 3527 ffs)) (hfa : ffs[0]? = some (.ref (.addr b)))
    (ha : h.get? a = some (.obj ca afs)) (hnf : (GenHttp.Prog env).subTy (.cls ca) (.cls 3526) = false)
    (hfl : h.started 3532 = true)
    (hts : Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] h) (.returned (some (.ref (.addr s))) G1))
    (hfr : Frame h G1 h.size)
    (hr : SBGrowReady h) (hsb : SBC h b va cs cap) (hf : StrFields G1 s sva 0#32 data) (hbv : ByteVals data)
    (hL : cap + max (cs.length + data.size - cap) (cap + 2) ≤ softMax) (hn30 : cs.length + data.size < 2 ^ 30) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.interface 3536 18192) [.ref (.addr sp), .ref (.addr fmt), .ref (.addr a), .ref l] h)
        (.returned none h') ∧
      SBC h' b va' (cs ++ lineFrom data 0 data.size) cap' ∧ cap' ≤ max (cs.length + data.size) (2 * cap + 2) ∧ (va' = va ∨ h.size ≤ va') ∧ h.size ≤ h'.size ∧
      (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done ∧ h'.mirrors = h.mirrors ∧ h'.strings = h.strings := by
  obtain ⟨bfs, hbo, -, -, -, -⟩ := hsb.obj
  obtain ⟨vd, hvo, -, -⟩ := hsb.arr
  have hsb1 : SBC G1 b va cs cap := Specs.HttpFormat.SBC.keep hsb (hfr.below b (get?_lt hbo)) (hfr.below va (get?_lt hvo))
  obtain ⟨h', va', cap', hrun, hsb', hc', hva', hsz, hk, hst, hdn, hmi, hstr⟩ :=
    sbc_appendString env (hr.of_statics hfr.statics hfr.done) hsb1 hf hbv hL hn30
  have hg := hfr.grows
  refine ⟨h', va', cap', ?_, hsb', hc', ?_, by omega,
    fun x hx hxb hxv => by rw [hk x (by omega) hxb hxv, hfr.below x hx], by rw [hst, hfr.statics], by rw [hdn, hfr.done],
    by rw [hmi, hfr.mirrors], by rw [hstr, hfr.strings]⟩
  rotate_left
  · rcases hva' with e | e
    · exact Or.inl e
    · exact Or.inr (by omega)
  have hsp1 : G1.get? sp = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := by
    rw [hfr.below sp (get?_lt hsp)]; exact hsp
  have hfm1 : G1.get? fmt = some (.obj 3527 ffs) := by rw [hfr.below fmt (get?_lt hfm)]; exact hfm
  have hfl1 : G1.started 3532 = true := by
    simp only [Heap.started, Heap.staticsOf?, hfr.statics, hfr.done] at hfl ⊢; exact hfl
  have f1 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[1]? = some (.int 0#32) := rfl
  have f2 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[2]? = some (.int (-1#32)) := rfl
  have f3 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[3]? = some (.int (-1#32)) := rfl
  have f4 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[4]? = some (.int (0#32 &&& 1#32)) := rfl
  have f5 : (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])[5]? = some (.int 115#32) := rfl
  refine runs_interface_of_select hsp rfl (show (GenHttp.Prog env).select 3533 18192 = some 18161 by kernel_rfl)
    (GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».correct _ _ _ _ _ h _).2 ?_)
  simp (config := { decide := true }) only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b0, Heap.withField, Heap.withObj, hsp, f4,
    RetTy.proj, Bool.cond_true]
  refine ARun.jump ?_
  simp (config := { decide := true }) only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b9, Heap.withField, Heap.withObj, hsp, f5, RetTy.proj,
    Bool.cond_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b36]
  refine ARun.callRet (rv := none) (h2 := h') ?_ rfl ?_
  · refine runs_special (GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».correct _ _ _ _ _ h _).2 ?_)
    simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b0, Heap.withAssignable, Heap.tyOf?, ha, hnf, Bool.cond_false, decide_true,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b25, Heap.withField, Heap.withObj, hsp, f1, RetTy.proj]
    refine ARun.callRet (flagsNone_runs env hfl 4#32 (by decide)) rfl ?_
    simp only [decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b34, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b42]
    refine ARun.callRet hts rfl ?_
    refine ARun.callRet (rv := none) (h2 := h') ?_ rfl ?_
    · refine runs_special (GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».correct _ _ _ _ _ G1 _).2 ?_)
      simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step_b0, Heap.withField, Heap.withObj, hsp1, f3, RetTy.proj, decide_true,
        Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step_b15, Heap.withField, Heap.withObj, hsp1, f1, RetTy.proj]
      refine ARun.callRet (flagsNone_runs env hfl1 2#32 (by decide)) rfl ?_
      simp only [decide_true, Bool.cond_true]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_StringLjava_util_Locale_V».step_b25, Heap.withField, Heap.withObj, hfm1, hfa, RetTy.proj]
      refine ARun.callRet (rv := none) ?_ rfl ARun.halt
      refine runs_special (GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».at_prog env) rfl ((GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».correct _ _ _ _ G1 _).2 ?_)
      simp only [AReaches, GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step_b0, Heap.withField, Heap.withObj, hsp1, f2, RetTy.proj, decide_true,
        Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«appendJustified».step_b4]
      exact ARun.callRet hrun rfl ARun.halt
    · refine ARun.jump ?_
      simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«printString».step_b48]
      exact ARun.halt
  · refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step, GenHttp.java_util_Formatter_S_FormatSpecifier.«print_Ljava_util_FormatterLjava_lang_ObjectLjava_util_Locale_V».step_b66]
    exact ARun.halt


/-- **`formatter.format(l, "P%sQ", args)`** with any argument `args[0]` that is not
    `Formattable` and whose `toString()` gives a `LATIN1` string of `units` in every heap that keeps
    the objects it reads (as `format_oneSpec`, the case of a string). -/
theorem format_oneSpecGen (env : Env) {h : Heap} {fm b va cap s sva a ar e0 ia n ca : Nat} {ffs afs : Array Value}
    {cs units : List Nat} {fdata : Array I32} {argv : Array Ref} (l : Ref)
    (hfm : h.get? fm = some (.obj 3527 ffs)) (hfa : ffs[0]? = some (.ref (.addr b)))
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hsb : SBC h b va cs cap) (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hn2 : n + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = none)
    (ha : h.get? a = some (.obj ca afs)) (hnf : (GenHttp.Prog env).subTy (.cls ca) (.cls 3526) = false) (hca : ca ≠ 2314)
    (hts : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → x ≠ b → x ≠ va → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (hargs : argv.size < 2 ^ 31)
    (hsv : sva ≠ va)
    (hL : 8 * (cap + cs.length + fdata.size + units.length) + 16 ≤ softMax) :
    ∃ h' va' cap', Runs (GenHttp.Prog env) (.invoke (.virtual 18202) [.ref (.addr fm), .ref l, .ref (.addr s), .ref (.addr ar)] h)
        (.returned (some (.ref (.addr fm))) h') ∧
      SBC h' b va' (cs ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (fdata.size - (n + 2))) cap' ∧
      h.size ≤ h'.size ∧ (∀ x, x < h.size → x ≠ b → x ≠ va → h'.get? x = h.get? x) ∧
      h'.statics = h.statics ∧ h'.done = h.done := by
  have hL' : 8 * (cap + cs.length + fdata.size + units.length) + 16 ≤ 2147483639 := hL
  have hfits := hsb.fits
  obtain ⟨bfs, hbo, -, -, -, -⟩ := hsb.obj
  obtain ⟨vd, hvo, -, -⟩ := hsb.arr
  obtain ⟨sfs, hso, -, -⟩ := hf.obj
  have hao := ha
  have hsvo := hf.arr
  have ne_of : ∀ {x y : Nat} {o1 o2 : HeapObj}, h.get? x = some o1 → h.get? y = some o2 → o1 ≠ o2 → x ≠ y := by
    intro x y o1 o2 e1 e2 hne e; rw [e, e2] at e1; exact hne (Option.some.inj e1).symm
  have hbs := get?_lt hbo
  have hvs := get?_lt hvo
  have hfms := get?_lt hfm
  have hss := get?_lt hso
  have hsvs := get?_lt hsvo
  have has := get?_lt hao
  have hars := get?_lt har
  have fmb : fm ≠ b := ne_of hfm hbo (by simp)
  have fmv : fm ≠ va := ne_of hfm hvo (by simp)
  have sb : s ≠ b := ne_of hso hbo (by simp)
  have sv : s ≠ va := ne_of hso hvo (by simp)
  have svb : sva ≠ b := ne_of hsvo hbo (by simp)
  have ab : a ≠ b := ne_of hao hbo (by simp; intro e; exact absurd e hca)
  have av : a ≠ va := ne_of hao hvo (by simp)
  have arb : ar ≠ b := ne_of har hbo (by simp)
  have arv : ar ≠ va := ne_of har hvo (by simp)
  -- parse
  obtain ⟨H1, arr, hparse, ⟨lf, hlf, hlf1, hlf2, mc, hlf0⟩, hea, hasz, hp0, hp1, hp2, hfx1, hsp, hfx2, hsz1, hk1, hst1, hdn1⟩ :=
    parse_oneSpec env hR hf hpct hn0 hsl hn2 hrest
  have hits1 : H1.started 3419 = true := by simpa [Heap.started, Heap.staticsOf?, hst1, hdn1] using hits
  obtain ⟨H2, eH2⟩ : ∃ y, y = H1.alloc (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 6 := by rw [eH2, size_alloc, hsz1]
  have k2 : ∀ x, x < H1.size → H2.get? x = H1.get? x := fun x hx => by rw [eH2]; exact get?_alloc_lt hx
  have k2h : ∀ x, x < h.size → H2.get? x = h.get? x := fun x hx => by rw [k2 x (by omega)]; exact hk1 x hx
  have hit2 : H2.get? (h.size + 5) = some (.obj 3419 (itrOf 0#32 (-1#32) mc h.size)) := by
    rw [eH2, ← hsz1]; exact get?_alloc_self _ _
  have st2 : H2.statics = h.statics := by rw [eH2]; exact hst1
  have dn2 : H2.done = h.done := by rw [eH2]; exact hdn1
  have I0 : FmtInv H2 H2 b va (h.size + 5) va := ⟨fun _ _ _ _ _ => rfl, Or.inl rfl, Nat.le_refl _, rfl, rfl⟩
  have stG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → ∀ c, G.started c = h.started c := by
    intro G e1 e2 c; simp [Heap.started, Heap.staticsOf?, e1, e2, st2, dn2]
  have preG : ∀ {G : Heap}, G.statics = H2.statics → ∃ ps, G.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f) := by
    intro G e1; simpa [Heap.staticsOf?, e1, st2] using hpre
  have rG : ∀ {G : Heap}, G.statics = H2.statics → G.done = H2.done → SBGrowReady G := fun e1 e2 =>
    hr.of_statics (by rw [e1, st2]) (by rw [e2, dn2])
  -- the objects below `H2`'s size that the loop reads
  have kI : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → ∀ x, x < h.size → x ≠ b → x ≠ va → G.get? x = h.get? x :=
    fun I x hx h1 h2 => by rw [I.keep x (by omega) h1 h2 (by omega)]; exact k2h x hx
  have kN : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → ∀ x, h.size ≤ x → x < h.size + 5 → G.get? x = H1.get? x :=
    fun I x h1 h2 => by rw [I.keep x (by omega) (by omega) (by omega) (by omega)]; exact k2 x (by omega)
  have hel : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → G.get? h.size = some (.obj 3417 lf) :=
    fun I => by rw [kN I h.size (Nat.le_refl _) (by omega)]; exact hlf
  have hea' : ∀ {G v}, FmtInv H2 G b va (h.size + 5) v → G.get? (h.size + 2) = some (.rarr (.cls 0) arr) :=
    fun I => by rw [kN I (h.size + 2) (by omega) (by omega)]; exact hea
  have g0 : arr.getD 0 .null = .addr (h.size + 1) := by simp [Array.getD_eq_getD_getElem?, hp0]
  have g1 : arr.getD 1 .null = .addr (h.size + 3) := by simp [Array.getD_eq_getD_getElem?, hp1]
  have g2 : arr.getD 2 .null = .addr (h.size + 4) := by simp [Array.getD_eq_getD_getElem?, hp2]
  have ga : argv.getD 0 .null = .addr a := by simp [Array.getD_eq_getD_getElem?, ha0]
  have hj0 : argv.size > 0 := by
    rcases Nat.eq_zero_or_pos argv.size with e | e
    · simp [Array.getElem?_eq_none (show argv.size ≤ 0 by omega)] at ha0
    · exact e
  have hlen1 : (cs ++ lineFrom fdata 0 n).length = cs.length + n := by simp [lineFrom_length]
  have hlen2 : (cs ++ lineFrom fdata 0 n ++ units).length = cs.length + n + units.length := by
    simp [lineFrom_length]; omega
  -- piece 1: `P`
  obtain ⟨G1, eG1⟩ : ∃ y, y = H2.put (h.size + 5) (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) :=
    ⟨_, rfl⟩
  have I0' : FmtInv H2 G1 b va (h.size + 5) va := by rw [eG1]; exact I0.put_it _
  have hfxG1 : G1.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) := by rw [kN I0' _ (by omega) (by omega)]; exact hfx1
  have hsbG1 : SBC G1 b va cs cap := Specs.HttpFormat.SBC.keep hsb (by rw [eG1, get?_put_ne (by omega)]; exact k2h b hbs)
    (by rw [eG1, get?_put_ne (by omega)]; exact k2h va hvs)
  have hfG1 : StrFields G1 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I0' s hss sb sv) (kI I0' sva hsvs svb hsv)
  obtain ⟨G1', v1, c1, hrun1, hsb1, hc1, hv1, hsz1', hk1', hst1', hdn1', -, -⟩ :=
    fixedPrint_runs env .null l hfxG1 (by rw [kI I0' fm hfms fmb fmv]; exact hfm) hfa (rG I0'.statics I0'.done) hsbG1 hfG1 hfb
      (Nat.zero_le n) (by omega) (preG I0'.statics) (by simp only [Nat.sub_zero]; omega)
  simp only [Nat.sub_zero] at hsb1 hc1
  have I1 : FmtInv H2 G1' b va (h.size + 5) v1 := I0'.print hk1' hv1 hsz1' hst1' hdn1'
  have hit1 : G1'.get? (h.size + 5) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (0 + 1)) (BitVec.ofNat 32 0) mc h.size)) := by
    rw [hk1' _ (by have := I0'.size; omega) (by omega) (by omega), eG1]; exact get?_put_self (by rw [sH2]; omega)
  -- piece 2: `%s`
  obtain ⟨G2, eG2⟩ : ∃ y, y = G1'.put (h.size + 5) (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) :=
    ⟨_, rfl⟩
  have I1' : FmtInv H2 G2 b va (h.size + 5) v1 := by rw [eG2]; exact I1.put_it _
  have v1ne := I1.v_ne (by omega) (by omega)
  have hsbG2 : SBC G2 b v1 (cs ++ lineFrom fdata 0 n) c1 := Specs.HttpFormat.SBC.keep hsb1 (by rw [eG2, get?_put_ne (by omega)])
    (by rw [eG2, get?_put_ne v1ne])
  obtain ⟨G2t, st', sva', dt, hrunT, hfrT, hsfT, hbvT, hunT⟩ := hts G2 (by rw [I1'.statics, st2]) (by rw [I1'.done, dn2])
    (fun x hx hxb hxv => kI I1' x hx hxb hxv)
  have hdt : dt.size = units.length := by rw [← hunT, lineFrom_length]
  obtain ⟨G2', v2, c2, hrun2, hsb2, hc2, hv2, hsz2', hk2', hst2', hdn2', -, -⟩ :=
    specPrint_gen env l (by rw [kN I1' (h.size + 3) (by omega) (by omega)]; exact hsp)
      (by rw [kI I1' fm hfms fmb fmv]; exact hfm) hfa (by rw [kI I1' a has ab av]; exact hao) hnf
      (by rw [stG I1'.statics I1'.done]; exact hfl) hrunT hfrT (rG I1'.statics I1'.done) hsbG2 hsfT hbvT
      (by rw [hlen1, hdt]; omega) (by rw [hlen1, hdt]; omega)
  rw [hunT] at hsb2
  rw [hdt] at hc2
  have I2 : FmtInv H2 G2' b va (h.size + 5) v2 := I1'.print hk2' hv2 hsz2' hst2' hdn2'
  have hit2' : G2'.get? (h.size + 5) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (1 + 1)) (BitVec.ofNat 32 1) mc h.size)) := by
    rw [hk2' _ (by have := I1'.size; omega) (by omega) v1ne.symm, eG2]
    exact get?_put_self (by have := I1.size; omega)
  -- piece 3: `Q`
  obtain ⟨G3, eG3⟩ : ∃ y, y = G2'.put (h.size + 5) (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) :=
    ⟨_, rfl⟩
  have I2' : FmtInv H2 G3 b va (h.size + 5) v2 := by rw [eG3]; exact I2.put_it _
  have v2ne := I2.v_ne (by omega) (by omega)
  have hsbG3 : SBC G3 b v2 (cs ++ lineFrom fdata 0 n ++ units) c2 :=
    Specs.HttpFormat.SBC.keep hsb2 (by rw [eG3, get?_put_ne (by omega)]) (by rw [eG3, get?_put_ne v2ne])
  have hfG3 : StrFields G3 s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kI I2' s hss sb sv) (kI I2' sva hsvs svb hsv)
  obtain ⟨G3', v3, c3, hrun3, hsb3, hc3, hv3, hsz3', hk3', hst3', hdn3', -, -⟩ :=
    fixedPrint_runs env .null l (by rw [kN I2' (h.size + 4) (by omega) (by omega)]; exact hfx2)
      (by rw [kI I2' fm hfms fmb fmv]; exact hfm) hfa (rG I2'.statics I2'.done) hsbG3 hfG3 hfb
      (by omega) (Nat.le_refl _) (preG I2'.statics) (by rw [hlen2]; omega)
  have I3 : FmtInv H2 G3' b va (h.size + 5) v3 := I2'.print hk3' hv3 hsz3' hst3' hdn3'
  have hit3 : G3'.get? (h.size + 5) = some (.obj 3419 (itrOf (BitVec.ofNat 32 (2 + 1)) (BitVec.ofNat 32 2) mc h.size)) := by
    rw [hk3' _ (by have := I2'.size; omega) (by omega) v2ne.symm, eG3]
    exact get?_put_self (by have := I2.size; omega)
  refine ⟨G3', v3, c3, ?_, by simpa only [List.append_assoc] using hsb3, by have := I3.size; omega,
    fun x hx h1 h2 => kI I3 x hx h1 h2, by rw [I3.statics, st2], by rw [I3.done, dn2]⟩
  -- the run
  refine runs_virtual_of_select hfm (show (GenHttp.Prog env).select 3527 18202 = some 18202 by kernel_rfl)
    (GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».at_prog env) rfl ((GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».correct _ _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_util_LocaleLjava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b0]
  refine ARun.callRet (ensureOpen_runs env hfm hfa) rfl ?_
  refine ARun.callRet hparse rfl ?_
  refine ARun.callRet (iterator_runs env hlf hlf0 hits1) rfl ?_
  rw [← eH2, hsz1]
  refine ARun.jump ?_
  refine fmtLoop_fixed env (c := 0) (k := 3) hit2 (hel I0) hlf0 hlf1 hlf2 (hea' I0) (by omega) (by omega) (by omega) (by omega)
    g0 (by rw [kN I0 (h.size + 1) (by omega) (by omega)]; exact hfx1) (by omega) (by rw [← eG1]; exact hrun1) ?_
  refine fmtLoop_spec env (c := 1) (k := 3) (j := 0) hit1 (hel I1) hlf0 hlf1 hlf2 (hea' I1) (by omega) (by omega) (by omega)
    (by omega) g1 (by rw [kN I1 (h.size + 3) (by omega) (by omega)]; exact hsp) (by omega) rfl
    (by rw [kI I1 ar hars arb arv]; exact har) (by omega) (by decide) hj0 hargs (by rw [ga, ← eG2]; exact hrun2) ?_
  refine fmtLoop_fixed env (c := 2) (k := 3) hit2' (hel I2) hlf0 hlf1 hlf2 (hea' I2) (by omega) (by omega) (by omega) (by omega)
    g2 (by rw [kN I2 (h.size + 4) (by omega) (by omega)]; exact hfx2) (by omega) (by rw [← eG3]; exact hrun3) ?_
  exact fmtLoop_end env hit3 (hel I3) hlf2

/-- **`String.format("P%sQ", args)`** with any argument as `format_oneSpecGen` takes it (as
    `stringFormat_oneSpec`, the case of a string). -/
theorem stringFormatGen (env : Env) {h : Heap} {s sva a ar e0 ia n loc f ca : Nat} {afs : Array Value}
    {fdata : Array I32} {units : List Nat} {argv : Array Ref}
    (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hn2 : n + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = none)
    (ha : h.get? a = some (.obj ca afs)) (hnf : (GenHttp.Prog env).subTy (.cls ca) (.cls 3526) = false) (hca : ca ≠ 2314)
    (hts : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (hargs : argv.size < 2 ^ 31)
    (hL : 8 * (16 + fdata.size + units.length) + 16 ≤ softMax) :
    ∃ h' r data', Calls (GenHttp.Prog env) 1 9608 [.ref (.addr s), .ref (.addr ar)] h (.returned (some (.ref (.addr r))) h') ∧
      StrFields h' r (r + 1) 0#32 data' ∧
      fieldUnits 0#32 data' = lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (fdata.size - (n + 2)) ∧
      h.size ≤ h'.size ∧ (∀ x, x < h.size → h'.get? x = h.get? x) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨H, eH⟩ : ∃ y, y = h.alloc (.obj 3527 #[.ref .null, .ref .null, .ref .null]) := ⟨_, rfl⟩
  have sH : H.size = h.size + 1 := by rw [eH, size_alloc]
  have hfmH : H.get? h.size = some (.obj 3527 #[.ref .null, .ref .null, .ref .null]) := by rw [eH]; exact get?_alloc_self _ _
  obtain ⟨K, eK⟩ : ∃ y, y = (sbMade H).put h.size (.obj 3527 #[.ref (.addr H.size), .ref (.addr loc), .ref .null]) := ⟨_, rfl⟩
  obtain ⟨frM, sM⟩ := sbMade_frame H
  have sK : K.size = h.size + 3 := by rw [eK, size_put, sM, sH]
  have stK : K.statics = h.statics := by rw [eK, PipeIO.statics_put, frM.statics, eH]; rfl
  have dnK : K.done = h.done := by rw [eK]; show (sbMade H).done = h.done; rw [frM.done, eH]; rfl
  have kK : ∀ x, x < h.size → K.get? x = h.get? x := fun x hx => by
    rw [eK, get?_put_ne (by omega), frM.below x (by omega), eH, get?_alloc_lt hx]
  have hfmK : K.get? h.size = some (.obj 3527 #[.ref (.addr H.size), .ref (.addr loc), .ref .null]) := by
    rw [eK]; exact get?_put_self (by rw [sM]; omega)
  have hsbK : SBC K H.size (H.size + 1) [] 16 :=
    Specs.HttpFormat.SBC.keep (sbMade_sb H).toSBC (by rw [eK, get?_put_ne (by omega)]) (by rw [eK, get?_put_ne (by omega)])
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stK]
  have hstK : ∀ c, K.started c = h.started c := fun c => by simp [Heap.started, hsK, dnK]
  have hrK : SBGrowReady K := hr.of_statics stK dnK
  have hfK : StrFields K s sva 0#32 fdata := Specs.HttpFormat.StrFields.keep hf (kK s (get?_lt hf.obj.choose_spec.1)) (kK sva (get?_lt hf.arr))
  have hsvs := get?_lt hf.arr
  obtain ⟨K', va', cap', hfmt, hsb', hsz', hk', hst', hdn'⟩ :=
    format_oneSpecGen env (.addr loc) hfmK rfl (hR.keep stK dnK kK) hrK (by rw [hstK]; exact hits) (by rw [hstK]; exact hfl)
      (by simp only [hsK]; exact hpre) hsbK hfK hfb hpct hn0 hsl hn2 hrest (by rw [kK a (get?_lt ha)]; exact ha) hnf hca
      (fun G e1 e2 hk => hts G (e1.trans stK) (e2.trans dnK) (fun x hx => (hk x (by omega) (by omega) (by omega)).trans (kK x hx)))
      (by rw [kK ar (get?_lt har)]; exact har) ha0 hargs (by omega) (by simpa using hL)
  have hne : ([] ++ lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (fdata.size - (n + 2))) ≠ [] := by
    intro e; have := congrArg List.length e; simp [lineFrom_length] at this; omega
  obtain ⟨K'', d', hts, hsf, hfu, hfr, hsz''⟩ :=
    fmtToString_runs env (by rw [hk' h.size (by omega) (by omega) (by omega)]; exact hfmK) rfl (hrK.of_statics hst' hdn') hsb' hne
  refine ⟨K'', K'.size, d', ?_, hsf, by rw [hfu]; simp, by have := hfr.grows; omega,
    fun x hx => by rw [hfr.below x (by omega), hk' x (by omega) (by omega) (by omega), kK x hx],
    by rw [hfr.statics, hst', stK], by rw [hfr.done, hdn', dnK]⟩
  rw [GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».calls_iff env _ _ h hR.str.started1]
  simp only [AReaches, GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».step, GenHttp.java_lang_String.«format_Ljava_lang_StringALjava_lang_Object_Ljava_lang_String».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hR.formatter) ?_
  rw [show (GenHttp.Prog env).fieldsOf 3527 = #[.ref .null, .ref .null, .ref .null] by kernel_rfl, ← eH]
  refine ARun.callRet (formatterInit_runs env hfmH (hLR.of_statics (by rw [eH]; rfl) (by rw [eH]; rfl)) (by rw [eH]; exact hff)
    (hr.toSBReady.of_statics (by rw [eH]; rfl) (by rw [eH]; rfl))) rfl ?_
  rw [← eK]
  refine ARun.callRet (rv := some (.ref (.addr h.size))) (h2 := K') ?_ rfl ?_
  · refine runs_virtual_of_select hfmK (show (GenHttp.Prog env).select 3527 18201 = some 18201 by kernel_rfl)
      (GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».at_prog env) rfl ((GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».correct _ _ _ _ K _).2 ?_)
    simp only [AReaches, GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step, GenHttp.java_util_Formatter.«format_Ljava_lang_StringALjava_lang_Object_Ljava_util_Formatter».step_b0, Heap.withField, Heap.withObj, hfmK, RetTy.proj,
      show (#[Value.ref (.addr H.size), .ref (.addr loc), .ref .null])[1]? = some (.ref (.addr loc)) from rfl]
    exact ARun.callRet hfmt rfl ARun.halt
  refine ARun.callRet hts rfl ?_
  exact ARun.halt

/-- **`protocolException("P%sQ", args)`** with any argument as `stringFormatGen` takes it (as
    `protocolException_oneSpec`, the case of a string). -/
theorem protocolExceptionGen (env : Env) {h : Heap} {p s sva a ar e0 ia n loc f ca : Nat} {afs : Array Value}
    {fdata : Array I32} {units : List Nat} {argv : Array Ref}
    (hPR : ProtoReady h) (hR : ParseReady h e0 ia) (hr : SBGrowReady h) (hLR : LocaleReady h loc)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hf : StrFields h s sva 0#32 fdata) (hfb : ByteVals fdata)
    (hpct : scanFrom fdata 37#32 0 fdata.size = some n) (hn0 : 0 < n) (hsl : latin1At fdata (n + 1) = 115)
    (hn2 : n + 2 < fdata.size) (hrest : scanFrom fdata 37#32 (n + 2) (fdata.size - (n + 2)) = none)
    (ha : h.get? a = some (.obj ca afs)) (hnf : (GenHttp.Prog env).subTy (.cls ca) (.cls 3526) = false) (hca : ca ≠ 2314)
    (hts : ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = units)
    (har : h.get? ar = some (.rarr (.cls 0) argv)) (ha0 : argv[0]? = some (.addr a)) (hargs : argv.size < 2 ^ 31)
    (hL : 8 * (16 + fdata.size + units.length) + 16 ≤ softMax) :
    ∃ Y r data' fs', Runs (GenHttp.Prog env) (.invoke (.special 68786) [.ref (.addr p), .ref (.addr s), .ref (.addr ar)] h)
        (.returned (some (.ref (.addr h.size))) Y) ∧
      Y.get? h.size = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧
      StrFields Y r (r + 1) 0#32 data' ∧
      fieldUnits 0#32 data' = lineFrom fdata 0 n ++ units ++ lineFrom fdata (n + 2) (fdata.size - (n + 2)) ∧
      h.size < Y.size ∧ (∀ x, x < h.size → Y.get? x = h.get? x) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨H, eH⟩ : ∃ y, y = h.alloc (.obj 11404 pNew) := ⟨_, rfl⟩
  have sH : H.size = h.size + 1 := by rw [eH, size_alloc]
  have kH : ∀ x, x < h.size → H.get? x = h.get? x := fun x hx => by rw [eH]; exact get?_alloc_lt hx
  have hpH : H.get? h.size = some (.obj 11404 pNew) := by rw [eH]; exact get?_alloc_self _ _
  have stH : H.statics = h.statics := by rw [eH]; rfl
  have dnH : H.done = h.done := by rw [eH]; rfl
  have hsH : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, stH]
  have hstH : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hsH, dnH]
  obtain ⟨K, r, d', hcall, hsf, hfu, hszK, hkK, hstK, hdnK⟩ :=
    stringFormatGen env (hR.keep stH dnH kH) (hr.of_statics stH dnH) (hLR.of_statics stH dnH)
      (by simp only [hsH]; exact hff) (by rw [hstH]; exact hits) (by rw [hstH]; exact hfl) (by simp only [hsH]; exact hpre)
      (Specs.HttpFormat.StrFields.keep hf (kH s (get?_lt hf.obj.choose_spec.1)) (kH sva (get?_lt hf.arr))) hfb hpct hn0 hsl hn2 hrest
      (by rw [kH a (get?_lt ha)]; exact ha) hnf hca
      (fun G e1 e2 hk => hts G (e1.trans stH) (e2.trans dnH) (fun x hx => (hk x (by omega)).trans (kH x hx)))
      (by rw [kH ar (get?_lt har)]; exact har) ha0 hargs hL
  have hpK : K.get? h.size = some (.obj 11404 pNew) := by rw [hkK h.size (by omega)]; exact hpH
  obtain ⟨tw, u, s3, hst, ht1, ht2, ht3⟩ := hPR.thr
  have hsK : ∀ c, K.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, hstK, stH]
  obtain ⟨Y, hinit, fs', hYa, hY1, hYk, hYs, hYst, hYdn, -⟩ := protoInit_runs env (msg := .addr r) hpK
    (by simp [Heap.started, hsK, hst]) (by rw [hsK]; exact hst) ht1 ht2 ht3
  obtain ⟨sfs, hro, -, -⟩ := hsf.obj
  have hrne : r ≠ h.size := by intro e; rw [e, hpK] at hro; cases hro
  have hr1ne : r + 1 ≠ h.size := by intro e; have := hsf.arr; rw [e, hpK] at this; cases this
  refine ⟨Y, r, d', fs', ?_, hYa, hY1, Specs.HttpFormat.StrFields.keep hsf (hYk r (get?_lt hro) hrne)
    (hYk (r + 1) (get?_lt hsf.arr) hr1ne), hfu, by omega,
    fun x hx => by rw [hYk x (by omega) (by omega), hkK x (by omega), kH x hx],
    by rw [hYst, hstK, stH], by rw [hYdn, hdnK, dnH]⟩
  refine runs_special (GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».correct _ _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«protocolException».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hPR.pe) ?_
  rw [show (GenHttp.Prog env).fieldsOf 11404 = pNew by kernel_rfl, ← eH]
  refine ARun.callRet hcall rfl ?_
  refine ARun.callRet (rv := none) hinit rfl ?_
  exact ARun.halt

/-- A `Character` holding a `LATIN1` character `c`: its `toString()` in every heap that keeps it
    gives a new string of `c` (in the form `stringFormatGen` takes). -/
theorem charTS (env : Env) {h : Heap} {a : Nat} {fs : Array Value} (hr : StringReady h)
    (ha : h.get? a = some (.obj 2183 fs)) (c : Nat) (hc : c < 256) (hf0 : fs[0]? = some (.int (BitVec.ofNat 32 c))) :
    ∀ G : Heap, G.statics = h.statics → G.done = h.done → (∀ x, x < h.size → G.get? x = h.get? x) →
      ∃ G1 s' sva' data, Runs (GenHttp.Prog env) (.invoke (.virtual 9337) [.ref (.addr a)] G) (.returned (some (.ref (.addr s'))) G1) ∧
        Frame G G1 G.size ∧ StrFields G1 s' sva' 0#32 data ∧ ByteVals data ∧ lineFrom data 0 data.size = [c] := by
  intro G e1 e2 hk
  have hrG : StringReady G := by
    obtain ⟨⟨s1, s2, s3, s4⟩⟩ := (⟨hr⟩ : Nonempty (StringReady h))
    have hs : ∀ c, G.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, e1]
    have hst : ∀ c, G.started c = h.started c := fun c => by simp [Heap.started, hs, e2]
    exact ⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩
  obtain ⟨H, hrun, hsf, hfr, -⟩ := charToString_runs env hrG (by rw [hk a (get?_lt ha)]; exact ha) c hc hf0
  refine ⟨H, G.size, G.size + 1, #[byteOf c], hrun, hfr, hsf, ?_, ?_⟩
  · intro x hx; simp at hx; subst hx; simp [byteOf, Specs.JDKString.setWidth_signExtend8]
  · have := sx_ubyte ⟨c, hc⟩
    simp only [lineFrom, ubyte, byteOf, Array.size, List.range_one, List.map_cons, List.map_nil]
    simp only at this ⊢
    simpa using this

end Specs.HttpChar
