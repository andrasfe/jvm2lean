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
  Specs.HttpFormat Specs.HttpProto Specs.HttpCaps Specs.HttpLong Specs.HttpBadStatus Specs.HttpBadName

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

/-- The format of the error after the status line's CR. -/
abbrev endCRFmt : String := "Unexpected \"%s\", after status line CR"

theorem endCRFmt_facts : strCoder (utf16 endCRFmt) = 0#32 ∧ (strBytes (utf16 endCRFmt)).size = 37 ∧
    scanFrom (strBytes (utf16 endCRFmt)) 37#32 0 37 = some 12 ∧ latin1At (strBytes (utf16 endCRFmt)) 13 = 115 ∧
    scanFrom (strBytes (utf16 endCRFmt)) 37#32 14 23 = none ∧
    lineFrom (strBytes (utf16 endCRFmt)) 0 12 = utf16 "Unexpected \"" ∧
    lineFrom (strBytes (utf16 endCRFmt)) 14 23 = utf16 "\", after status line CR" := by
  decide +kernel

/-- `Character.valueOf(c)` for `c ≤ 127` reads `CharacterCache.cache`: the classes initialised, the
    array holding at `c` a `Character` of `c`. -/
def CharCached (h : Heap) (c co : Nat) : Prop :=
  h.started 2183 = true ∧ h.started 2184 = true ∧ ∃ vs ca cache cfs, h.staticsOf? 2184 = some vs ∧
    vs[0]? = some (.ref (.addr ca)) ∧ h.get? ca = some (.rarr (.cls 2183) cache) ∧ cache.size = 128 ∧
    cache.getD c .null = .addr co ∧ h.get? co = some (.obj 2183 cfs) ∧ cfs[0]? = some (.int (BitVec.ofNat 32 c))

/-- **`Character.valueOf(c)`** for `c ≤ 127`: the cached `Character`. -/
theorem charValueOf_runs (env : Env) {h : Heap} {c co : Nat} (hC : CharCached h c co) (hc : c < 128) :
    Calls (GenHttp.Prog env) 2183 8455 [.int (BitVec.ofNat 32 c)] h (.returned (some (.ref (.addr co))) h) := by
  obtain ⟨h1, h2, vs, ca, cache, cfs, hv, hv0, hca, hsz, hget, -, -⟩ := hC
  rw [GenHttp.java_lang_Character.«valueOf».calls_iff env _ h h1]
  have hslt : BitVec.slt 127#32 (BitVec.ofNat 32 c) = false := by
    rw [BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]; simp; omega
  have hin : inBounds (BitVec.ofNat 32 c) cache.size = true := by
    simp only [inBounds, hsz, BitVec.slt_eq_decide, toInt_ofNat_small (show c < 2 ^ 31 by omega)]
    simp [BitVec.toNat_ofNat]; omega
  have hcn : (BitVec.ofNat 32 c).toNat = c := by simp [BitVec.toNat_ofNat]; omega
  simp only [AReaches, GenHttp.java_lang_Character.«valueOf».step, GenHttp.java_lang_Character.«valueOf».step_b0, hslt, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.java_lang_Character.«valueOf».step, GenHttp.java_lang_Character.«valueOf».step_b3]
  refine ARun.initOk (init_of ⟨_, rfl⟩ h2) ?_
  simp only [Heap.withStatic, Heap.withStatics, hv, hv0, RetTy.proj, Heap.withRArr, hca, hin, Bool.cond_true, hcn, hget]
  exact ARun.halt

theorem CharCached.keep {h H : Heap} {c co : Nat} (hC : CharCached h c co) (est : H.statics = h.statics)
    (edn : H.done = h.done) (hk : ∀ x, x < h.size →
      (∀ o, h.get? x = some o → (∃ fs, o = .obj 2183 fs) ∨ (∃ arr, o = .rarr (.cls 2183) arr)) → H.get? x = h.get? x) :
    CharCached H c co := by
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  obtain ⟨h1, h2, vs, ca, cache, cfs, hv, hv0, hca, hsz, hget, hco, hc0⟩ := hC
  exact ⟨by rw [hst]; exact h1, by rw [hst]; exact h2, vs, ca, cache, cfs, by rw [hs]; exact hv, hv0,
    by rw [hk ca (get?_lt hca) (fun o e => by rw [hca] at e; cases e; exact Or.inr ⟨_, rfl⟩)]; exact hca, hsz,
    hget, by rw [hk co (get?_lt hco) (fun o e => by rw [hco] at e; cases e; exact Or.inl ⟨_, rfl⟩)]; exact hco, hc0⟩

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`maybeEndHeaders(input)`** (state `STATUS_LINE_END_CR`) on a character other than LF (below
    128): it throws a new `ProtocolException` whose message is `Unexpected "`, the character,
    `", after status line CR`. -/
theorem maybeEndHeaders_bad (env : Env) {h : Heap} {p sbA b hb co e0 ia loc f : Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32} {x y : Ref}
    (hP : Parser h p sbA pfs S MAX vs) (hp6 : pfs[6]? = some (.ref x)) (hy : vs[6]? = some (.ref y)) (hxy : x ≠ y)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc10 : ubyte data (pos + off) ≠ 10) (hc128 : ubyte data (pos + off) < 128)
    (hC : CharCached h (ubyte data (pos + off)) co)
    (hr : SBGrowReady h) (hlF : LatinLitOK h endCRFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0 ia)
    (hLR : LocaleReady h loc) (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «maybeEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Unexpected \"" ++ [ubyte data (pos + off)] ++ utf16 "\", after status line CR" ∧
      (∀ z, z < h.size → z ≠ b → Y.get? z = h.get? z) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  obtain ⟨cc, ecc⟩ : ∃ y, y = ubyte data (pos + off) := ⟨_, rfl⟩
  rw [← ecc] at hc10 hc128 hC ⊢
  have npb : p ≠ b := fun e => by have := hP.obj; rw [e, hB.obj] at this; cases this
  -- (1) the character
  obtain ⟨h1, e1⟩ : ∃ z, z = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have kb1 : ∀ z, z ≠ b → h1.get? z = h.get? z := fun z hz => by rw [e1, advanced, get?_put_ne hz]
  have k1 : Kept h h1 p b := ⟨by rw [e1]; rfl, by rw [e1]; rfl, fun z _ _ hzb => kb1 z hzb, by omega, by rw [e1]; rfl⟩
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [kb1 p npb]; exact hP.obj
  have hs1 : ∀ c, h1.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, k1.statics]
  have hst1 : ∀ c, h1.started c = h.started c := fun c => by simp [Heap.started, hs1, k1.done]
  have hC1 : CharCached h1 cc co := hC.keep k1.statics k1.done (fun z _ hty => kb1 z (fun e => by
    subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
  -- (2) the format interned, `new Object[1]`, `Character.valueOf(c)`
  obtain ⟨cF, hszF, hscan, hlat, hrest, hPf, hQf⟩ := endCRFmt_facts
  obtain ⟨vF, hsfF, stF, dnF, belowF, grF, -⟩ := intern_latin cF (by rw [hszF]; decide)
    (k1.latinLit (by rw [e1]; rfl) hlF hP.obj hB.obj)
  obtain ⟨F, eF⟩ : ∃ z, z = (h1.intern endCRFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ z, z = (h1.intern endCRFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at stF dnF belowF grF
  obtain ⟨A, eA⟩ : ∃ z, z = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) := ⟨_, rfl⟩
  have hsFA : F.size < A.size := by rw [eA, size_alloc]; omega
  have kFA : ∀ z, z < F.size → A.get? z = F.get? z := fun z hz => by rw [eA]; exact get?_alloc_lt hz
  have kA1 : ∀ z, z < h1.size → A.get? z = h1.get? z := fun z hz => by rw [kFA z (by omega), belowF z hz]
  have stA : A.statics = h.statics := by rw [eA]; exact stF.trans k1.statics
  have dnA : A.done = h.done := by rw [eA]; exact dnF.trans k1.done
  have hCA : CharCached A cc co := hC1.keep (by rw [stA, k1.statics]) (by rw [dnA, k1.done]) (fun z hz _ => kA1 z hz)
  have hCA' := hCA
  have hcoh : co < h.size := by
    obtain ⟨-, -, vs0, ca0, cache0, cfs0, -, -, -, -, -, hco0, -⟩ := hC
    exact get?_lt hco0
  obtain ⟨-, -, vsC, caC, cacheC, cfs, -, -, -, -, -, hcoA, hc0⟩ := hCA
  obtain ⟨H8, eH8⟩ : ∃ z, z = A.put F.size (.rarr (.cls 0) #[.addr co]) := ⟨_, rfl⟩
  have k8A : ∀ z, z < F.size → H8.get? z = A.get? z := fun z hz => by rw [eH8, get?_put_ne (by omega)]
  have kh8 : ∀ z, z < h.size → z ≠ b → H8.get? z = h.get? z := fun z hz hzb => by
    rw [k8A z (by omega), kFA z (by omega), belowF z (by omega), kb1 z hzb]
  have st8 : H8.statics = h.statics := by rw [eH8]; exact stA
  have dn8 : H8.done = h.done := by rw [eH8]; exact dnA
  have hs8 : ∀ c, H8.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st8]
  have hst8 : ∀ c, H8.started c = h.started c := fun c => by simp [Heap.started, hs8, dn8]
  have hcoS := get?_lt hcoA
  have hco8 : H8.get? co = some (.obj 2183 cfs) := by
    rw [eH8, get?_put_ne (by have := grF; omega)]; exact hcoA
  have hsfF8 : StrFields H8 fr vF 0#32 (strBytes (utf16 endCRFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (by rw [k8A _ (get?_lt hsfF.obj.choose_spec.1), kFA _ (get?_lt hsfF.obj.choose_spec.1)])
    (by rw [k8A _ (get?_lt hsfF.arr), kFA _ (get?_lt hsfF.arr)])
  have har8 : H8.get? F.size = some (.rarr (.cls 0) #[.addr co]) := by rw [eH8]; exact get?_put_self hsFA
  have k81 : ∀ z, z < h1.size → H8.get? z = h1.get? z := fun z hz => by rw [k8A z (by omega), kA1 z hz]
  have k1' : Kept h1 H8 p b := ⟨by rw [st8, k1.statics], by rw [dn8, k1.done], fun z hz _ _ => k81 z hz,
    by rw [eH8, size_put]; omega, by rw [eH8, eA]; show F.mirrors = h1.mirrors; rw [eF]; exact intern_mirrors h1 endCRFmt⟩
  have hR8 : StringReady H8 := (hr.toSBReady.of_statics st8 dn8).str
  obtain ⟨Y, r, d', fs', hpe, hYa, hY1, hsfY, hfu, hszY, hkY, hstY, hdnY⟩ :=
    protocolExceptionGen env (p := p) (n := 12) (hPR.of_statics st8 dn8) ((k1.parseReady hPa hP.obj hB.obj).keep
      (by rw [st8, k1.statics]) (by rw [dn8, k1.done]) k81)
    (hr.of_statics st8 dn8) (hLR.of_statics st8 dn8) (by simp only [hs8]; exact hff) (by rw [hst8]; exact hits)
    (by rw [hst8]; exact hfl) (by simp only [hs8]; exact hpre5)
    hsfF8 (byteVals_strBytes cF) (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; decide) (by rw [hszF]; exact hrest)
    hco8 (by kernel_rfl) (by decide) (charTS env hR8 hco8 cc (by omega) hc0) har8 rfl (by simp)
    (by simp only [hszF, List.length_singleton]; unfold softMax; omega)
  have hQ' : lineFrom (strBytes (utf16 endCRFmt)) (12 + 2) ((strBytes (utf16 endCRFmt)).size - (12 + 2)) =
      utf16 "\", after status line CR" := by rw [hszF]; exact hQf
  have g8 : h.size < H8.size := by rw [eH8, size_put, eA, size_alloc]; have := grF; omega
  refine ⟨Y, H8.size, r, d', fs', ?_, hYa, hY1, hsfY, by rw [hfu, hPf, hQ'],
    fun z hz hzb => by rw [hkY z (by omega), kh8 z hz hzb], by rw [hstY, st8], by rw [hdnY, dn8]⟩
  have hsub : (GenHttp.Prog env).subTy (.cls 2183) (.cls 0) = true := by kernel_rfl
  have e1r : (Array.replicate (BitVec.toNat 1#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr co) = #[.addr co] := rfl
  refine runs_special («maybeEndHeaders».at_prog env) rfl ((«maybeEndHeaders».correct _ _ _ h _).2 ?_)
  simp only [AReaches, «maybeEndHeaders».step, «maybeEndHeaders».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b14]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b24, Heap.withField, Heap.withObj, hP.obj, hp6, RetTy.proj]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hP.st])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hP.st, hy, RetTy.proj, show decide (x = y) = false by simp [hxy],
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b30]
  refine ARun.callRet (get_runs env hB hlt) rfl ?_
  rw [← ecc, ← e1]
  refine ARun.jump ?_
  have e10 := ofNat_ne_of_lt (show cc < 256 by omega) (by decide : 10 < 256) hc10
  simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b33, show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10,
    Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«maybeEndHeaders».step, «maybeEndHeaders».step_b50, show BitVec.slt (1#32 : I32) 0#32 = false by decide,
    Bool.cond_false]
  rw [← eF, ← efr, ← eA]
  refine ARun.callRet (charValueOf_runs env hCA' (by omega)) rfl ?_
  simp only [Heap.withRArr]
  rw [show A.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) by
    rw [eA]; exact get?_alloc_self _ _]
  simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 1#32) Ref.null).size = true by decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, show A.get? co = some (.obj 2183 cfs) from hcoA, hsub, e1r]
  rw [← eH8]
  refine ARun.callRet hpe rfl ?_
  simp only [Heap.withObj, hYa]
  exact ARun.halt

/-- An iteration of the loop in a state of ordinal 5 whose step (`maybeEndHeaders`) throws:
    `parse` throws the same. -/
theorem iter_5_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat}
    {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 5))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68782) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 5 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 5 : I32) = 5#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b28]
  exact ARun.callThrew hcall ARun.halt

/-- **`parse(input)` on a head whose empty line is a CR and then not an LF**, on a new parser:
    the status line (12 characters or more), CR LF, CR, a character other than LF (below 128).
    `parse` throws a new `ProtocolException` whose message is `Unexpected "`, the character,
    `", after status line CR`. -/
theorem parse_badEndCR (env : Env) {h : Heap} {p b hb sbA va m e0 cmp noh filt co e0' ia locF fF : Nat}
    {pos lim off n0 : Nat} {data : Array I32} {fs pfs vs mfs us : Array Value} {S : I64} {MAX : I32}
    (hrD : DigitReady h) (hl : LitOK h) (hrG : SBGrowReady h)
    (hP : Parser h p sbA pfs S MAX vs) (hpsz : 7 ≤ pfs.size) (hp4 : pfs[4]? = some (.ref (.addr m)))
    (hS : StatesOK h vs) (hp6 : pfs[6]? = vs[0]?) (hsb : SB h sbA va []) (hhv : hb ≠ va)
    (hU : h.staticsOf? 12763 = some us) (hU10 : us[10]? = some (.ref (.addr filt)))
    (hOf : OfReady h e0 cmp noh) (hm : h.get? m = some (.obj 3539 mfs)) (hm4 : mfs[4]? = some (.int 0#32))
    (hB : BufAt h b hb fs pos lim off data)
    (hsl : ∀ i < n0, ubyte data (pos + off + i) ≠ 13 ∧ ubyte data (pos + off + i) ≠ 10)
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hbig : 4 * (16 + n0) + 2 ≤ softMax)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10) (hcr2 : ubyte data (pos + n0 + 2 + off) = 13)
    (hc10 : ubyte data (pos + n0 + 3 + off) ≠ 10) (hc128 : ubyte data (pos + n0 + 3 + off) < 128)
    (hC : CharCached h (ubyte data (pos + n0 + 3 + off)) co) (hroom : pos + n0 + 3 < lim)
    (hlF : LatinLitOK h endCRFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia) (hLR : LocaleReady h locF)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr fF)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Unexpected \"" ++ [ubyte data (pos + n0 + 3 + off)] ++ utf16 "\", after status line CR" := by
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
  have hrI : SBGrowReady hI := hrG.of_statics iS iD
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
  obtain ⟨H1, r1, ⟨vB1, cB1, sb1, hvB1, hcB1⟩, ⟨fs1, B1⟩, h1p, st1, dn1, o1, gr1, mi1, str1⟩ := readResumeStatusLineC (n := n0) env
    (hrI.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0.toSBC hB0 hsl hscr (by omega) (by simp; unfold softMax at hbig; omega)
    (by simpa using hM0)
  simp only [List.nil_append] at sb1
  have sbH : h.get? sbA = some (.obj 2314 sbfs) := sbo
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a (by rw [eH0, size_put]; omega) hap hab has hav, k0 a hap, iO a ha]
  have stH1 : H1.statics = h.statics := st1.trans st0
  have dnH1 : H1.done = h.done := by rw [dn1, eH0]; exact iD
  have soH1 : ∀ c, H1.staticsOf? c = h.staticsOf? c := fun c => by simp only [Heap.staticsOf?, stH1]
  have hS1 : StatesOK H1 vs := hS.keep (fun a fs ha => by
    rw [kh1 a (get?_lt ha) (ne_obj ha hP.obj (by decide)) (ne_obj ha hB.obj (by decide)) (ne_obj ha sbo (by decide))
      (by intro e; rw [e, sbv] at ha; cases ha)]; exact ha)
  have hrD1 : DigitReady H1 := digitReady_keep4 hrD stH1 dnH1 kh1 hP.obj hB.obj sbo sbv sbsz
  have hl1 : LitOK H1 := by
    refine litOK_keep4 (h := hI) (by rw [eI]; exact litOK_intern hl) (by rw [str1, eH0]; rfl) (fun a ha hap hab has hav => ?_) hpI hBI.obj
      (by rw [iO sbA (get?_lt sbo)]; exact sbo) (by rw [iO va (get?_lt sbv)]; exact sbv) sbsz
    rw [o1 a (by rw [eH0, size_put]; exact ha) hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2, gva⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeedC env (hrG.of_statics stH1 dnH1).toSBReady hrD1
      (by rw [started_of stH1 dnH1]; exact hrG.support) hl1 h1p (by simp; omega)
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
  -- (4) STATUS_LINE_END: the CR of the empty line
  obtain ⟨s5, -, v5, -, -⟩ := hS 5 (by omega)
  obtain ⟨s6, -, v6, -, -⟩ := hS 6 (by omega)
  have n56 : (s5 : Nat) ≠ s6 := by have := hS.ne (by omega) (by omega) (show 5 ≠ 6 by decide) v5 v6; simpa using this
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, str3⟩ := maybeStartHeaders_cr env hP2 v5 hsb2 B2 (by omega)
    (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hcr2) ⟨npb, nphb, nbn, nbv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide))]; exact ha)
  -- (5) STATUS_LINE_END_CR: its LF
  have kh3 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H3.get? a = h.get? a := fun a ha hap hab has hav => by
    have := gr1; rw [o3 a hap hab, k2.objs a (by rw [show H0.size = hI.size by rw [eH0, size_put]] at this; omega) hap hab,
      kh1 a ha hap hab has hav]
  have st3' : H3.statics = h.statics := by rw [st3, k2.statics, stH1]
  have dn3' : H3.done = h.done := by rw [dn3, k2.done, dnH1]
  have hso3 : ∀ c, H3.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st3']
  have hstr3 : H3.strings.lookup (utf16 endCRFmt) = h.strings.lookup (utf16 endCRFmt) := by
    rw [str3, lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  have hlF3 : LatinLitOK H3 endCRFmt := latinLit_keep4 hlF hstr3 kh3 hP.obj hB.obj sbo sbv sbsz (by rw [endCRFmt_facts.2.1]; decide)
  have hC3 : CharCached H3 (ubyte data (pos + n0 + 3 + off)) co := by
    refine hC.keep st3' dn3' (fun z hz hty => kh3 z hz ?_ ?_ ?_ ?_)
    · intro e; subst e; rcases hty _ hP.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · intro e; subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · intro e; subst e; rcases hty _ sbo with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    · intro e; subst e; rcases hty _ sbv with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  have nmp : m ≠ p := ne_obj hm hP.obj (by decide)
  have nmb : m ≠ b := ne_obj hm hB.obj (by decide)
  have hPa3 : ParseReady H3 e0' ia := parseReady_keep4 hPa st3' dn3' kh3 hP.obj hB.obj sbo sbv
  obtain ⟨Y, e, r, d', fs', r4, hYe, hY1, hsfY, hfu, -, -, -⟩ := maybeEndHeaders_bad env hP3
    (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v6 (by simpa using n56) B3 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + off = pos + n0 + 3 + off by omega]; exact hc10)
    (by rw [show pos + n0 + 1 + 1 + 1 + off = pos + n0 + 3 + off by omega]; exact hc128)
    (by rw [show pos + n0 + 1 + 1 + 1 + off = pos + n0 + 3 + off by omega]; exact hC3)
    (hrG.of_statics st3' dn3') hlF3 (hPR.of_statics st3' dn3') hPa3 (hLR.of_statics st3' dn3')
    (by simp only [hso3]; exact hff) (by rw [started_of st3' dn3']; exact hits) (by rw [started_of st3' dn3']; exact hfl)
    (by simp only [hso3]; exact hpre5)
  rw [show pos + n0 + 1 + 1 + 1 + off = pos + n0 + 3 + off by omega] at hfu
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q5, o5', k5'⟩ := hS3.at (by omega) v5
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b0]
  rw [← eI]
  refine ARun.callRet (requireNonNull2_runs env hI b _) rfl ?_
  refine ARun.jump ?_
  refine iter_0 env hpI (by rw [hp6]; exact v0) o0' k0' hBI (by omega) (by rw [soI]; exact hP.st) v1 ?_
  rw [← eH0]
  refine iter_1 env h0p (setIf_self (by omega)) o1' k1' hB0 (by omega) r1 ?_
  refine iter_2 env h1p (setIf_self (by simp only [Array.size_setIfInBounds]; omega)) o2' k2' B1 (by omega) r2 ?_
  refine iter_4 env h2p f2_6 o4' k4' B2 (by omega) r3 ?_
  exact iter_5_threw env af3 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o5' k5' B3 (by omega) r4

/-- The format of the error after a head's last CR. -/
abbrev endLFFmt : String := "Unexpected \"%s\", after CR LF CR"

theorem endLFFmt_facts : strCoder (utf16 endLFFmt) = 0#32 ∧ (strBytes (utf16 endLFFmt)).size = 31 ∧
    scanFrom (strBytes (utf16 endLFFmt)) 37#32 0 31 = some 12 ∧ latin1At (strBytes (utf16 endLFFmt)) 13 = 115 ∧
    scanFrom (strBytes (utf16 endLFFmt)) 37#32 14 17 = none ∧
    lineFrom (strBytes (utf16 endLFFmt)) 0 12 = utf16 "Unexpected \"" ∧
    lineFrom (strBytes (utf16 endLFFmt)) 14 17 = utf16 "\", after CR LF CR" := by
  decide +kernel

open GenHttp.jdk_internal_net_http_Http1HeaderParser in
/-- **`resumeOrEndHeaders(input)`** (state `HEADER_FOUND_CR_LF_CR`) on a character other than LF
    (below 128): it throws a new `ProtocolException` whose message is `Unexpected "`, the
    character, `", after CR LF CR`. -/
theorem resumeOrEndHeaders_bad (env : Env) {h : Heap} {p sbA b hb co e0 ia loc f : Nat} {pfs vs fs : Array Value}
    {S : I64} {MAX : I32} {pos lim off : Nat} {data : Array I32}
    (hP : Parser h p sbA pfs S MAX vs)
    (hB : BufAt h b hb fs pos lim off data) (hlt : pos < lim)
    (hc10 : ubyte data (pos + off) ≠ 10) (hc128 : ubyte data (pos + off) < 128)
    (hC : CharCached h (ubyte data (pos + off)) co)
    (hr : SBGrowReady h) (hlF : LatinLitOK h endLFFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0 ia)
    (hLR : LocaleReady h loc) (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr f)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f)) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.special «resumeOrEndHeaders».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Unexpected \"" ++ [ubyte data (pos + off)] ++ utf16 "\", after CR LF CR" ∧
      (∀ z, z < h.size → z ≠ b → Y.get? z = h.get? z) ∧ Y.statics = h.statics ∧ Y.done = h.done := by
  obtain ⟨ws, hsp, hmax, D, hD, hD0⟩ := hP.cls
  obtain ⟨cc, ecc⟩ : ∃ y, y = ubyte data (pos + off) := ⟨_, rfl⟩
  rw [← ecc] at hc10 hc128 hC ⊢
  have npb : p ≠ b := fun e => by have := hP.obj; rw [e, hB.obj] at this; cases this
  -- (1) the character
  obtain ⟨h1, e1⟩ : ∃ z, z = advanced h b fs pos := ⟨_, rfl⟩
  have s1 : h1.size = h.size := by rw [e1, advanced, size_put]
  have kb1 : ∀ z, z ≠ b → h1.get? z = h.get? z := fun z hz => by rw [e1, advanced, get?_put_ne hz]
  have k1 : Kept h h1 p b := ⟨by rw [e1]; rfl, by rw [e1]; rfl, fun z _ _ hzb => kb1 z hzb, by omega, by rw [e1]; rfl⟩
  have h1p : h1.get? p = some (.obj 12176 pfs) := by rw [kb1 p npb]; exact hP.obj
  have hs1 : ∀ c, h1.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, k1.statics]
  have hst1 : ∀ c, h1.started c = h.started c := fun c => by simp [Heap.started, hs1, k1.done]
  have hC1 : CharCached h1 cc co := hC.keep k1.statics k1.done (fun z _ hty => kb1 z (fun e => by
    subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
  -- (2) the format interned, `new Object[1]`, `Character.valueOf(c)`
  obtain ⟨cF, hszF, hscan, hlat, hrest, hPf, hQf⟩ := endLFFmt_facts
  obtain ⟨vF, hsfF, stF, dnF, belowF, grF, -⟩ := intern_latin cF (by rw [hszF]; decide)
    (k1.latinLit (by rw [e1]; rfl) hlF hP.obj hB.obj)
  obtain ⟨F, eF⟩ : ∃ z, z = (h1.intern endLFFmt).2 := ⟨_, rfl⟩
  obtain ⟨fr, efr⟩ : ∃ z, z = (h1.intern endLFFmt).1 := ⟨_, rfl⟩
  rw [← eF, ← efr] at hsfF; rw [← eF] at stF dnF belowF grF
  obtain ⟨A, eA⟩ : ∃ z, z = F.alloc (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) := ⟨_, rfl⟩
  have hsFA : F.size < A.size := by rw [eA, size_alloc]; omega
  have kFA : ∀ z, z < F.size → A.get? z = F.get? z := fun z hz => by rw [eA]; exact get?_alloc_lt hz
  have kA1 : ∀ z, z < h1.size → A.get? z = h1.get? z := fun z hz => by rw [kFA z (by omega), belowF z hz]
  have stA : A.statics = h.statics := by rw [eA]; exact stF.trans k1.statics
  have dnA : A.done = h.done := by rw [eA]; exact dnF.trans k1.done
  have hCA : CharCached A cc co := hC1.keep (by rw [stA, k1.statics]) (by rw [dnA, k1.done]) (fun z hz _ => kA1 z hz)
  have hCA' := hCA
  have hcoh : co < h.size := by
    obtain ⟨-, -, vs0, ca0, cache0, cfs0, -, -, -, -, -, hco0, -⟩ := hC
    exact get?_lt hco0
  obtain ⟨-, -, vsC, caC, cacheC, cfs, -, -, -, -, -, hcoA, hc0⟩ := hCA
  obtain ⟨H8, eH8⟩ : ∃ z, z = A.put F.size (.rarr (.cls 0) #[.addr co]) := ⟨_, rfl⟩
  have k8A : ∀ z, z < F.size → H8.get? z = A.get? z := fun z hz => by rw [eH8, get?_put_ne (by omega)]
  have kh8 : ∀ z, z < h.size → z ≠ b → H8.get? z = h.get? z := fun z hz hzb => by
    rw [k8A z (by omega), kFA z (by omega), belowF z (by omega), kb1 z hzb]
  have st8 : H8.statics = h.statics := by rw [eH8]; exact stA
  have dn8 : H8.done = h.done := by rw [eH8]; exact dnA
  have hs8 : ∀ c, H8.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st8]
  have hst8 : ∀ c, H8.started c = h.started c := fun c => by simp [Heap.started, hs8, dn8]
  have hcoS := get?_lt hcoA
  have hco8 : H8.get? co = some (.obj 2183 cfs) := by
    rw [eH8, get?_put_ne (by have := grF; omega)]; exact hcoA
  have hsfF8 : StrFields H8 fr vF 0#32 (strBytes (utf16 endLFFmt)) := Specs.HttpFormat.StrFields.keep hsfF
    (by rw [k8A _ (get?_lt hsfF.obj.choose_spec.1), kFA _ (get?_lt hsfF.obj.choose_spec.1)])
    (by rw [k8A _ (get?_lt hsfF.arr), kFA _ (get?_lt hsfF.arr)])
  have har8 : H8.get? F.size = some (.rarr (.cls 0) #[.addr co]) := by rw [eH8]; exact get?_put_self hsFA
  have k81 : ∀ z, z < h1.size → H8.get? z = h1.get? z := fun z hz => by rw [k8A z (by omega), kA1 z hz]
  have k1' : Kept h1 H8 p b := ⟨by rw [st8, k1.statics], by rw [dn8, k1.done], fun z hz _ _ => k81 z hz,
    by rw [eH8, size_put]; omega, by rw [eH8, eA]; show F.mirrors = h1.mirrors; rw [eF]; exact intern_mirrors h1 endLFFmt⟩
  have hR8 : StringReady H8 := (hr.toSBReady.of_statics st8 dn8).str
  obtain ⟨Y, r, d', fs', hpe, hYa, hY1, hsfY, hfu, hszY, hkY, hstY, hdnY⟩ :=
    protocolExceptionGen env (p := p) (n := 12) (hPR.of_statics st8 dn8) ((k1.parseReady hPa hP.obj hB.obj).keep
      (by rw [st8, k1.statics]) (by rw [dn8, k1.done]) k81)
    (hr.of_statics st8 dn8) (hLR.of_statics st8 dn8) (by simp only [hs8]; exact hff) (by rw [hst8]; exact hits)
    (by rw [hst8]; exact hfl) (by simp only [hs8]; exact hpre5)
    hsfF8 (byteVals_strBytes cF) (by rw [hszF]; exact hscan) (by decide) hlat (by rw [hszF]; decide) (by rw [hszF]; exact hrest)
    hco8 (by kernel_rfl) (by decide) (charTS env hR8 hco8 cc (by omega) hc0) har8 rfl (by simp)
    (by simp only [hszF, List.length_singleton]; unfold softMax; omega)
  have hQ' : lineFrom (strBytes (utf16 endLFFmt)) (12 + 2) ((strBytes (utf16 endLFFmt)).size - (12 + 2)) =
      utf16 "\", after CR LF CR" := by rw [hszF]; exact hQf
  have g8 : h.size < H8.size := by rw [eH8, size_put, eA, size_alloc]; have := grF; omega
  refine ⟨Y, H8.size, r, d', fs', ?_, hYa, hY1, hsfY, by rw [hfu, hPf, hQ'],
    fun z hz hzb => by rw [hkY z (by omega), kh8 z hz hzb], by rw [hstY, st8], by rw [hdnY, dn8]⟩
  have hsub : (GenHttp.Prog env).subTy (.cls 2183) (.cls 0) = true := by kernel_rfl
  have e1r : (Array.replicate (BitVec.toNat 1#32) Ref.null).setIfInBounds (BitVec.toNat 0#32) (Ref.addr co) = #[.addr co] := rfl
  refine runs_special («resumeOrEndHeaders».at_prog env) rfl ((«resumeOrEndHeaders».correct _ _ _ h _).2 ?_)
  simp only [AReaches, «resumeOrEndHeaders».step, «resumeOrEndHeaders».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ (by simp [Heap.started, hsp])) ?_
  simp only [Heap.withStatic, Heap.withStatics, hsp, hD, RetTy.proj, noassert hD0, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«resumeOrEndHeaders».step, «resumeOrEndHeaders».step_b10]
  refine ARun.callRet (get_runs env hB hlt) rfl ?_
  rw [← ecc, ← e1]
  have e10 := ofNat_ne_of_lt (show cc < 256 by omega) (by decide : 10 < 256) hc10
  simp only [show (10#32 : I32) = BitVec.ofNat 32 10 from rfl, e10, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [«resumeOrEndHeaders».step, «resumeOrEndHeaders».step_b30, show BitVec.slt (1#32 : I32) 0#32 = false by decide,
    Bool.cond_false]
  rw [← eF, ← efr, ← eA]
  refine ARun.callRet (charValueOf_runs env hCA' (by omega)) rfl ?_
  simp only [Heap.withRArr]
  rw [show A.get? F.size = some (.rarr (.cls 0) (Array.replicate (BitVec.toNat 1#32) Ref.null)) by
    rw [eA]; exact get?_alloc_self _ _]
  simp only [show inBounds 0#32 (Array.replicate (BitVec.toNat 1#32) Ref.null).size = true by decide, Bool.cond_true,
    Heap.withAssignable, Heap.tyOf?, show A.get? co = some (.obj 2183 cfs) from hcoA, hsub, e1r]
  rw [← eH8]
  refine ARun.callRet hpe rfl ?_
  simp only [Heap.withObj, hYa]
  exact ARun.halt

theorem ParseReady.keepTy {h H : Heap} {e0 ia : Nat} (hR : ParseReady h e0 ia) (est : H.statics = h.statics)
    (edn : H.done = h.done) (hk : ∀ x, x < h.size → (∀ o, h.get? x = some o → (∃ d, o = .rarr (.cls 0) d) ∨
      (∃ fs, o = .obj 2194 fs) ∨ (∃ d, o = .iarr .char d)) → H.get? x = h.get? x) : ParseReady H e0 ia := by
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, est]
  have hst : ∀ c, H.started c = h.started c := fun c => by simp [Heap.started, hs, edn]
  obtain ⟨⟨s1, s2, s3, s4⟩, m, f, l, fx, sp, cv, lr, lt, lw⟩ := hR
  obtain ⟨ws, hws, hw3, he0⟩ := lr
  obtain ⟨a1, a2, vs, fs, hv, hv2, hia⟩ := lt
  obtain ⟨vs', ia', fs', ba, B, hv', hv2', hia', hv4, hba, hB1, hB2, hB3⟩ := lw
  exact ⟨⟨by simp only [hs]; exact s1, by rw [hst]; exact s2, by simp only [hs]; exact s3, by simp only [hs]; exact s4⟩,
    by rw [hst]; exact m, by rw [hst]; exact f, by rw [hst]; exact l, by rw [hst]; exact fx, by rw [hst]; exact sp,
    by rw [hst]; exact cv,
    ⟨ws, by rw [hs]; exact hws, hw3, by rw [hk _ (get?_lt he0) (fun o e => by rw [he0] at e; cases e; exact Or.inl ⟨_, rfl⟩)]; exact he0⟩,
    ⟨by rw [hst]; exact a1, by rw [hst]; exact a2, vs, fs, by rw [hs]; exact hv, hv2,
      by rw [hk _ (get?_lt hia) (fun o e => by rw [hia] at e; cases e; exact Or.inr (Or.inl ⟨_, rfl⟩))]; exact hia⟩,
    ⟨vs', ia', fs', ba, B, by rw [hs]; exact hv', hv2',
      by rw [hk _ (get?_lt hia') (fun o e => by rw [hia'] at e; cases e; exact Or.inr (Or.inl ⟨_, rfl⟩))]; exact hia', hv4,
      by rw [hk _ (get?_lt hba) (fun o e => by rw [hba] at e; cases e; exact Or.inr (Or.inr ⟨_, rfl⟩))]; exact hba,
      hB1, hB2, hB3⟩⟩

theorem LatinLitOK.keepTy {h H : Heap} {s : String} (hl : LatinLitOK h s)
    (hstr : H.strings.lookup (utf16 s) = h.strings.lookup (utf16 s))
    (hk : ∀ x, x < h.size → (∀ o, h.get? x = some o → (∃ fs, o = .obj 1 fs) ∨
      (∃ d, o = .iarr .byte d ∧ d.size = (strBytes (utf16 s)).size)) → H.get? x = h.get? x) : LatinLitOK H s := by
  unfold LatinLitOK; rw [hstr]
  rcases hl with hn | ⟨a, va, hs, hf⟩
  · exact Or.inl hn
  · obtain ⟨fs, ho, f0, f1⟩ := hf.obj
    exact Or.inr ⟨a, va, hs, ⟨⟨fs, by rw [hk a (get?_lt ho) (fun o e => by rw [ho] at e; cases e; exact Or.inl ⟨_, rfl⟩)]; exact ho,
      f0, f1⟩, by rw [hk va (get?_lt hf.arr) (fun o e => by rw [hf.arr] at e; cases e; exact Or.inr ⟨_, rfl, rfl⟩)]; exact hf.arr,
      hf.coder01, hf.small, hf.even⟩⟩

/-- An iteration of the loop in a state of ordinal 11 whose step (`resumeOrEndHeaders`) throws:
    `parse` throws the same. -/
theorem iter_11_threw (env : Env) {H H' : Heap} {p a b hb e : Nat} {pf fs bfs : Array Value} {pos lim off : Nat}
    {data : Array I32}
    (hp : H.get? p = some (.obj 12176 pf)) (hp6 : pf[6]? = some (.ref (.addr a))) (ha : H.get? a = some (.obj 12181 fs))
    (hk : fs[1]? = some (.int (BitVec.ofNat 32 11))) (hB : BufAt H b hb bfs pos lim off data) (hlt : pos < lim)
    (hcall : Runs (GenHttp.Prog env) (.invoke (.special 68791) [.ref (.addr p), .ref (.addr b)] H) (.threw e H')) :
    AReaches (GenHttp.Prog env) (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step (GenHttp.Prog env)) (.b4 (.addr p) (.addr b)) H (.threw e H') := by
  simp only [AReaches, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b4]
  refine ARun.callRet (canContinue_more env hp hp6 ha hk (by omega) (by omega) (by omega) (by omega) (by omega) hB hlt) rfl ?_
  simp only [show decide ((1#32 &&& 1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b8, Heap.withField, Heap.withObj, hp, hp6, RetTy.proj]
  refine ARun.callRet (ordinal_runs env ha hk) rfl ?_
  simp only [show decide ((BitVec.ofNat 32 11 : I32) = 0#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 1#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 2#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 3#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 4#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 5#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 6#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 7#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 8#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 9#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 10#32) = false by decide, show decide ((BitVec.ofNat 32 11 : I32) = 11#32) = true by decide, Bool.cond_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step, GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».step_b44]
  exact ARun.callThrew hcall ARun.halt

/-- **`parse(input)` on a head with one field whose last CR is followed by something other than
    LF**, on a new parser (as `parse_oneFieldLong`, up to that CR): `parse` throws a new
    `ProtocolException` whose message is `Unexpected "`, the character, `", after CR LF CR`. -/
theorem parse_oneFieldBadEnd (env : Env) {h : Heap} {p b hb sbA va m e0 f loc cmp noh filt mo mt mu co e0' ia locF fF : Nat}
    {pos lim off n0 n idx L E : Nat} {data : Array I32} {fs pfs vs mfs us ffs cfs : Array Value} {S : I64} {MAX mc : I32}
    {xE : Ref}
    (hrD : DigitReady h) (hl : LitOK h) (hR : FieldReady h e0 f loc MAX)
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
    (hscr : ubyte data (pos + off + n0) = 13) (hn0 : 12 ≤ n0) (hbig0 : 4 * (16 + n0) + 2 ≤ softMax)
    (hpre : (lineFrom data (pos + off) n0).take 7 = lit)
    (hdig : ∀ c ∈ ((lineFrom data (pos + off) n0).drop 9).take 3, 48 ≤ c ∧ c < 58)
    (h100 : 100 ≤ decVal (((lineFrom data (pos + off) n0).drop 9).take 3))
    (hM0 : (n0 : Int) ≤ (readMax MAX S 0).toInt)
    (hlf : ubyte data (pos + n0 + 1 + off) = 10)
    -- the field's line: its first character, n more, CR LF; then CR LF
    (hc0 : ubyte data (pos + n0 + 2 + off) ≠ 13 ∧ ubyte data (pos + n0 + 2 + off) ≠ 10)
    (hline : ∀ i < n, ubyte data (pos + n0 + 3 + off + i) ≠ 13 ∧ ubyte data (pos + n0 + 3 + off + i) ≠ 10)
    (hcr : ubyte data (pos + n0 + 3 + off + n) = 13) (hlf1 : ubyte data (pos + n0 + 3 + n + 1 + off) = 10)
    (hcr2 : ubyte data (pos + n0 + 3 + n + 2 + off) = 13)
    (hc10 : ubyte data (pos + n0 + 3 + n + 3 + off) ≠ 10) (hc128 : ubyte data (pos + n0 + 3 + n + 3 + off) < 128)
    (hC : CharCached h (ubyte data (pos + n0 + 3 + n + 3 + off)) co)
    (hlF : LatinLitOK h endLFFmt) (hPR : ProtoReady h) (hPa : ParseReady h e0' ia) (hLR : LocaleReady h locF)
    (hff : ∃ cs, h.staticsOf? 3632 = some cs ∧ cs[1]? = some (.ref (.addr fF)))
    (hits : h.started 3419 = true) (hfl : h.started 3532 = true)
    (hpre5 : ∃ ps, h.staticsOf? 5466 = some ps ∧ ∃ f, ps[2]? = some (.ref f))
    (hroom : pos + n0 + n + 6 < lim) (hbigH : 4 * (17 + n) + 2 ≤ softMax) (hrG : SBGrowReady h)
    (hok : MaxOK MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) (BitVec.ofNat 32 1))
    (hM : (n : Int) ≤ (readMax MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0)) 1).toInt)
    (hfield : ∀ D, Rep D (ubyte data (pos + n0 + 2 + off) :: headerFrom data (pos + n0 + 3 + off) n) →
      AddPre D idx L E MAX ((S + 32#64) + BitVec.signExtend 64 (BitVec.ofNat 32 n0))) :
    ∃ Y e r d' fs', Runs (GenHttp.Prog env) (.invoke (.virtual GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».id) [.ref (.addr p), .ref (.addr b)] h)
        (.threw e Y) ∧
      Y.get? e = some (.obj 11404 fs') ∧ fs'[1]? = some (.ref (.addr r)) ∧ StrFields Y r (r + 1) 0#32 d' ∧
      fieldUnits 0#32 d' = utf16 "Unexpected \"" ++ [ubyte data (pos + n0 + 3 + n + 3 + off)] ++ utf16 "\", after CR LF CR" := by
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
  have hrI : SBGrowReady hI := hrG.of_statics iS iD
  obtain ⟨H1, r1, ⟨vB1, cB1, sb1, hvB1, hcB1⟩, ⟨fs1, B1⟩, h1p, st1, dn1, o1, gr1, mi1, str1⟩ := readResumeStatusLineC (n := n0) env
    (hrI.of_statics (by rw [eH0]; rfl) (by rw [eH0]; rfl)) h0p (by rw [setIf_other (by decide)]; exact hP.sb)
    (by rw [setIf_other (by decide)]; exact hP.size) (by rw [so0]; exact hsp) hmax (by rw [so0]; exact hP.st) v2
    ⟨npb, nps, npv, nphb, nbs, nbv, nhs, hhv⟩ hsb0.toSBC hB0 hsl hscr (by omega) (by simp; unfold softMax at hbig0; omega)
    (by simpa using hM0)
  simp only [List.nil_append] at sb1
  have sbH : h.get? sbA = some (.obj 2314 sbfs) := sbo
  -- what is unchanged, from h
  have kh1 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → H1.get? a = h.get? a := fun a ha hap hab has hav => by
    rw [o1 a (by rw [eH0, size_put]; omega) hap hab has hav, k0 a hap, iO a ha]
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
    rw [o1 a (by rw [eH0, size_put]; exact ha) hap hab has hav, k0 a hap]
  have n12 : (s2 : Nat) ≠ s3 := by have := hS.ne (by omega) (by omega) (show 2 ≠ 3 by decide) v2 v3; simpa using this
  -- (3) STATUS_LINE_FOUND_CR: the status line's LF
  have hlenS := lineFrom_length data (pos + off) n0
  obtain ⟨H2, r2, ⟨pfs2, S1, va1, d1, h2p, f2_1, hsf2, hu2, f2_2, f2_6, sz2, f2_4, f2_5, ⟨nsb, nva, f2_0, hsb2, gn1, gn2, gva⟩⟩,
    ⟨fs2, B2⟩, k2, lk2⟩ := readStatusLineFeedC env hR1.sb hrD1 hR1.arrays hl1 h1p (by simp; omega)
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
  obtain ⟨H3, r3, af3, sb3, ⟨fs3, B3⟩, st3, dn3, o3, mi3, str3⟩ := maybeStartHeaders_char env (k2.sbReady hR1.sb) hP2 v7 hsb2 B2
    (by omega) (by rw [show pos + n0 + 1 + 1 + off = pos + n0 + 2 + off by omega]; exact hc0) (by simp)
    (by simpa using hok) ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
  have hP3 := hP2.after af3 st3
  have hS3 : StatesOK H3 vs := hS2.keep (fun a fs ha => by
    rw [o3 a (ne_obj ha h2p (by decide)) (ne_obj ha B2.obj (by decide)) (by obtain ⟨_, o, _⟩ := hsb2.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := hsb2.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (5) HEADER: the rest of its line, up to its CR
  obtain ⟨H4, r4, af4, ⟨v4b, c4b, sb4, hv4b, hc4b⟩, ⟨fs4, B4⟩, st4, dn4, o4, gr4, mi4, str4⟩ := readResumeHeaderC (n := n) env
    (hrG.of_statics (by rw [st3, k2.statics, stH1]) (by rw [dn3, k2.done, dnH1])) hP3 v8 sb3.toSBC B3
    ⟨npb, nphb, nbn, nbv', nhn, nhv'⟩
    (by intro i hi; rw [show pos + n0 + 1 + 1 + 1 + off + i = pos + n0 + 3 + off + i by omega]; exact hline i hi)
    (by rw [show pos + n0 + 1 + 1 + 1 + off + n = pos + n0 + 3 + off + n by omega]; exact hcr) (by omega)
    (by simp; unfold softMax at hbigH; omega) (by simpa using hM)
  have nbv4 : b ≠ v4b := by
    rcases hv4b with e | e
    · rw [e]; exact nbv'
    · have := get?_lt B3.obj; omega
  have nhv4 : hb ≠ v4b := by
    rcases hv4b with e | e
    · rw [e]; exact nhv'
    · have := get?_lt B3.fdata; omega
  have hP4 := hP3.after af4 st4
  simp only [After] at af4
  rw [setIf_twice] at hP4 af4
  have hS4 : StatesOK H4 vs := hS3.keep (fun a fs ha => by
    have h3p : H3.get? p = some (.obj 12176 (pfs2.setIfInBounds 6 (.ref (.addr s7)))) := af3
    rw [o4 a (get?_lt ha) (ne_obj ha h3p (by decide)) (ne_obj ha B3.obj (by decide)) (by obtain ⟨_, o, _⟩ := sb3.obj; exact ne_obj ha o (by decide))
      (by obtain ⟨_, o, _⟩ := sb3.arr; intro e; rw [e, o] at ha; cases ha)]; exact ha)
  -- (6) HEADER_FOUND_CR: its LF
  have n89 : (s8 : Nat) ≠ s9 := by have := hS.ne (by omega) (by omega) (show 8 ≠ 9 by decide) v8 v9; simpa using this
  obtain ⟨H5, r5, af5, sb5, ⟨fs5, B5⟩, st5, dn5, o5, mi5, str5⟩ := resumeOrLF_lfC env hP4 (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) v9
    (by simpa using n89) v10 sb4 B4 (by omega)
    (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + off = pos + n0 + 3 + n + 1 + off by omega]; exact hlf1) ⟨npb, nphb, nbn, nbv4⟩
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
    have h2a : H2.get? a = some o := (k2.objs a this hap hab).trans h1a
    have h3a : H3.get? a = some o := (o3 a hap hab (by omega) (by omega)).trans h2a
    rw [o5 a hap hab, o4 a (get?_lt h3a) hap hab (by omega) (by omega), h3a, ho]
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
  obtain ⟨H6, HA, D, r6, hRep, filed, eH6, ⟨fs6, B6⟩, hsb6, s6, d6, mi6, gr6, k6, str6⟩ :=
    resumeOrSecondCR_crC env hP5 (by rw [setIf_other (by decide), f2_4, setIf_other (by decide), setIf_other (by decide)]; exact hp4)
      (by simp only [Array.size_setIfInBounds, sz2]; omega) sb5 (by simp) hR5 hm5' hm2 hm4 hm5 hm6 hmsz B5 (by omega)
      (by rw [show pos + n0 + 1 + 1 + 1 + n + 1 + 1 + off = pos + n0 + 3 + n + 2 + off by omega]; exact hcr2) v11
      ⟨npb, nbn, nbv4, nhn, nhv4⟩ hfield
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
  have hOA : OneReady HA m filt (H5.size + 4) (H5.size + 4 + 4) xE :=
    oneReady_of_filed filed hAD (by omega) hOfA (by rw [stdA]; exact a1) (by rw [stdA]; exact a2) (by rw [stdA]; exact a3)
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
  -- (9) HEADER_FOUND_CR_LF_CR: not an LF
  have st6' : H6.statics = h.statics := by rw [eH6]; exact stA
  have dn6' : H6.done = h.done := by rw [eH6]; exact dnA
  have kh6 : ∀ a, a < h.size → a ≠ p → a ≠ b → a ≠ sbA → a ≠ va → a ≠ m → H6.get? a = h.get? a :=
    fun a ha hap hab has hav ham => by rw [kA6 a hap, khA a ha hap hab has hav ham]
  have hstr6 : H6.strings.lookup (utf16 endLFFmt) = h.strings.lookup (utf16 endLFFmt) := by
    rw [str6, str5, str4, str3, lk2 _ (by decide), str1, eH0]
    show hI.strings.lookup _ = _
    rw [eI, intern_lookup' (by decide)]
  have hlF6 : LatinLitOK H6 endLFFmt := LatinLitOK.keepTy hlF hstr6 (fun z hz hty => kh6 z hz
    (by intro e; subst e; rcases hty _ hP.obj with ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbo with ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbv with ⟨_, e⟩ | ⟨_, e, hs⟩
        · cases e
        · cases e; rw [sbsz, endLFFmt_facts.2.1] at hs; cases hs)
    (by intro e; subst e; rcases hty _ hm with ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e))
  have hPa6 : ParseReady H6 e0' ia := ParseReady.keepTy hPa st6' dn6' (fun z hz hty => kh6 z hz
    (by intro e; subst e; rcases hty _ hP.obj with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbo with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbv with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ hm with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
  have hC6 : CharCached H6 (ubyte data (pos + n0 + 3 + n + 3 + off)) co := hC.keep st6' dn6' (fun z hz hty => kh6 z hz
    (by intro e; subst e; rcases hty _ hP.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ hB.obj with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbo with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ sbv with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e)
    (by intro e; subst e; rcases hty _ hm with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e))
  have hrG6 : SBGrowReady H6 := hrG.of_statics st6' dn6'
  have hso6 : ∀ c, H6.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, st6']
  have e9 : pos + n0 + 1 + 1 + 1 + n + 1 + 1 + 1 + off = pos + n0 + 3 + n + 3 + off := by omega
  obtain ⟨Y, e, r, d', fs', r7, hYe, hY1, hsfY, hfu, -, -, -⟩ := resumeOrEndHeaders_bad env hP6 B6 (by omega)
    (by rw [e9]; exact hc10) (by rw [e9]; exact hc128) (by rw [e9]; exact hC6) hrG6 hlF6 (hPR.of_statics st6' dn6') hPa6
    (hLR.of_statics st6' dn6') (by simp only [hso6]; exact hff) (by rw [started_of st6' dn6']; exact hits)
    (by rw [started_of st6' dn6']; exact hfl) (by simp only [hso6]; exact hpre5)
  rw [e9] at hfu
  have hS6 : StatesOK H6 vs := hS5.keep (fun a fs ha => by
    rw [k6 a (get?_lt ha) (ne_obj ha af5 (by decide)) (ne_obj ha B5.obj (by decide)) (ne_obj ha hm5' (by decide))]; exact ha)
  obtain ⟨q0, o0', k0'⟩ := hSI.at (by omega) v0
  obtain ⟨q1, o1', k1'⟩ := hS0.at (by omega) v1
  obtain ⟨q2, o2', k2'⟩ := hS1.at (by omega) v2
  obtain ⟨q4, o4', k4'⟩ := hS2.at (by omega) v4
  obtain ⟨q7, o7', k7'⟩ := hS3.at (by omega) v7
  obtain ⟨q8, o8', k8'⟩ := hS4.at (by omega) v8
  obtain ⟨q10, o10', k10'⟩ := hS5.at (by omega) v10
  obtain ⟨q11, o11', k11'⟩ := hS6.at (by omega) v11
  have h6p : H6.get? p = some (.obj 12176 ((((pfs2.setIfInBounds 6 (.ref (.addr s10))).setIfInBounds 0
      (.ref (.addr (H5.size + 2)))).setIfInBounds 5 (.long (grown ((S + 32#64) + BitVec.signExtend 64
      (BitVec.ofNat 32 n0)) idx (E - L)))).setIfInBounds 6 (.ref (.addr s11)))) := hP6.obj
  refine ⟨Y, e, r, d', fs', ?_, hYe, hY1, hsfY, hfu⟩
  refine runs_virtual_of_select hP.obj rfl (GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».at_prog env) rfl ((GenHttp.jdk_internal_net_http_Http1HeaderParser.«parse».correct _ _ _ h _).2 ?_)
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
  exact iter_11_threw env h6p (setIf_self (by simp only [Array.size_setIfInBounds, sz2]; omega)) o11' k11' B6 (by omega) r7

/-- **`Formatter.parse(s)` of a format `P%sM%sQ`** (`P`, `M`, `Q` not empty and without `%`): a new
    `ArrayList` of five pieces — `P`, the specifier of `%s`, `M`, another, `Q` — in a new `Object[10]`. -/
theorem parse_twoSpec (env : Env) {h : Heap} {s sva e0 ia n n2 : Nat} {data : Array I32} (hR : ParseReady h e0 ia)
    (hf : StrFields h s sva 0#32 data)
    (hpct : scanFrom data 37#32 0 data.size = some n) (hn0 : 0 < n) (hsl : latin1At data (n + 1) = 115)
    (hmid : scanFrom data 37#32 (n + 2) (data.size - (n + 2)) = some n2) (hn12 : n + 2 < n2)
    (hsl2 : latin1At data (n2 + 1) = 115)
    (hn2 : n2 + 2 < data.size) (hrest : scanFrom data 37#32 (n2 + 2) (data.size - (n2 + 2)) = none) :
    ∃ h' arr, Calls (GenHttp.Prog env) 3527 18213 [.ref (.addr s)] h (.returned (some (.ref (.addr h.size))) h') ∧
      (∃ lf, h'.get? h.size = some (.obj 3417 lf) ∧ lf[1]? = some (.ref (.addr (h.size + 2))) ∧
        lf[2]? = some (.int (BitVec.ofNat 32 5)) ∧ ∃ mc, lf[0]? = some (.int mc)) ∧
      h'.get? (h.size + 2) = some (.rarr (.cls 0) arr) ∧ arr.size = 10 ∧
      arr[0]? = some (.addr (h.size + 1)) ∧ arr[1]? = some (.addr (h.size + 3)) ∧ arr[2]? = some (.addr (h.size + 4)) ∧
      arr[3]? = some (.addr (h.size + 5)) ∧ arr[4]? = some (.addr (h.size + 6)) ∧
      h'.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) ∧
      h'.get? (h.size + 3) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) ∧
      h'.get? (h.size + 4) = some (.obj 3531 (fixedOf s (n + 2) n2)) ∧
      h'.get? (h.size + 5) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) ∧
      h'.get? (h.size + 6) = some (.obj 3531 (fixedOf s (n2 + 2) data.size)) ∧
      h'.size = h.size + 7 ∧ (∀ x, x < h.size → h'.get? x = h.get? x) ∧ h'.statics = h.statics ∧ h'.done = h.done := by
  obtain ⟨hstr, hm, hfmt, hl, hfx, hsp, hcv, hL, hLR, hLo⟩ := hR
  have hQ := strProg_http env
  have hsm := hf.small
  have hvl := get?_lt hf.arr
  have hso := get?_lt (hf.obj.choose_spec.1)
  obtain ⟨ws, hsw, hw3, he0⟩ := hL
  have he0l := get?_lt he0
  -- the layers of the heap
  have hfl : (GenHttp.Prog env).fieldsOf 3417 = #[.int 0#32, .ref .null, .int 0#32] := by kernel_rfl
  have hff : (GenHttp.Prog env).fieldsOf 3531 = #[.ref .null, .int 0#32, .int 0#32] := by kernel_rfl
  have hfs : (GenHttp.Prog env).fieldsOf 3533 = #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32] := by
    kernel_rfl
  obtain ⟨H0, eH0⟩ : ∃ y, y = h.alloc (.obj 3417 #[.int 0#32, .ref .null, .int 0#32]) := ⟨_, rfl⟩
  have sH0 : H0.size = h.size + 1 := by rw [eH0, size_alloc]
  obtain ⟨H1, eH1⟩ : ∃ y, y = H0.put h.size (.obj 3417 (emptyList 0#32 e0)) := ⟨_, rfl⟩
  have sH1 : H1.size = h.size + 1 := by rw [eH1, size_put, sH0]
  have k1 : ∀ x, x < h.size → H1.get? x = h.get? x := fun x hx => by
    rw [eH1, get?_put_ne (by omega), eH0, get?_alloc_lt hx]
  have h1al : H1.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by rw [eH1]; exact get?_put_self (by omega)
  have hLk : ∀ X : Heap, X.statics = h.statics → X.get? e0 = h.get? e0 → ListReady X e0 := fun X e g =>
    ⟨ws, by simp only [Heap.staticsOf?, e]; exact hsw, hw3, by rw [g]; exact he0⟩
  have st1 : H1.statics = h.statics := by rw [eH1, eH0]; rfl
  have dn1 : H1.done = h.done := by rw [eH1, eH0]; rfl
  have hinit : Runs (GenHttp.Prog env) (.invoke (.special 17102) [.ref (.addr h.size)] H0) (.returned none H1) := by
    have := arrayListInit_runs env (hLk H0 (by rw [eH0]; rfl) (by rw [eH0, get?_alloc_lt he0l])) (b := h.size)
      (by rw [eH0]; exact get?_alloc_self _ _)
    rw [put_put] at this; rw [eH1]; exact this
  -- the first piece: FixedString(s, 0, n) at h.size + 1, into the list
  obtain ⟨H2, eH2⟩ : ∃ y, y = (H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])).put (h.size + 1) (.obj 3531 (fixedOf s 0 n)) :=
    ⟨_, rfl⟩
  have sH2 : H2.size = h.size + 2 := by rw [eH2, size_put, size_alloc, sH1]
  have k2 : ∀ x, x < h.size + 1 → H2.get? x = H1.get? x := fun x hx => by
    rw [eH2, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have h2f : H2.get? (h.size + 1) = some (.obj 3531 (fixedOf s 0 n)) := by
    rw [eH2]; exact get?_put_self (by rw [size_alloc, sH1]; omega)
  have hfix1 : Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr (h.size + 1)), .ref (.addr s), .int 0#32,
      .int (BitVec.ofNat 32 n)] (H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32]))) (.returned none H2) := by
    have := fixedInit_runs env (h := H1.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])) (b := h.size + 1)
      (by rw [← sH1]; exact get?_alloc_self _ _) (.addr s) 0#32 (BitVec.ofNat 32 n)
    rw [eH2]; exact this
  have st2 : H2.statics = h.statics := by rw [eH2]; exact st1
  have dn2 : H2.done = h.done := by rw [eH2]; exact dn1
  have h2al : H2.get? h.size = some (.obj 3417 (emptyList 0#32 e0)) := by rw [k2 _ (by omega)]; exact h1al
  have he02 : H2.get? e0 = h.get? e0 := by rw [k2 _ (by omega), k1 _ he0l]
  have hadd1 := addV_emptyList env (hLk H2 st2 he02) (by simpa [Heap.started, Heap.staticsOf?, st2, dn2] using hm) h2al h2f
  obtain ⟨H3, eH3⟩ : ∃ y, y = addedHeap (H2.put h.size (.obj 3417 (emptyList (0#32 + 1#32) e0))) h.size (h.size + 1) e0
      (0#32 + 1#32) := ⟨_, rfl⟩
  rw [← eH3] at hadd1
  have sH3 : H3.size = h.size + 3 := by rw [eH3]; simp [addedHeap, size_put, size_alloc, sH2]
  have k3 : ∀ x, x < h.size + 2 → x ≠ h.size → H3.get? x = H2.get? x := fun x hx hxa => by
    rw [eH3]; simp only [addedHeap]
    rw [get?_put_ne hxa, get?_put_ne (by simp [size_put, sH2]; omega), get?_put_ne hxa,
      get?_alloc_lt (by simp [size_put, sH2]; omega), get?_put_ne hxa]
  have h3al : H3.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32) (h.size + 2) 1)) := by
    rw [eH3]; simp only [addedHeap]; rw [get?_put_self (by simp [size_put, size_alloc, sH2]; omega)]
    simp only [size_put, sH2]; rfl
  have h3ea : H3.get? (h.size + 2) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1)))) := by
    rw [eH3]; simp only [addedHeap]; rw [get?_put_ne (by simp [size_put, sH2]), size_put, sH2]
    exact get?_put_self (by simp [size_put, size_alloc, sH2])
  have st3 : H3.statics = h.statics := by rw [eH3]; simp only [addedHeap]; exact st2
  have dn3 : H3.done = h.done := by rw [eH3]; simp only [addedHeap]; exact dn2
  -- the second piece: the specifier of %s at h.size + 3
  obtain ⟨H4, eH4⟩ : ∃ y, y = (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).put
      (h.size + 3) (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := ⟨_, rfl⟩
  have sH4 : H4.size = h.size + 4 := by rw [eH4, size_put, size_alloc, sH3]
  have k4 : ∀ x, x < h.size + 3 → H4.get? x = H3.get? x := fun x hx => by
    rw [eH4, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have st4 : H4.statics = h.statics := by rw [eH4]; exact st3
  have dn4 : H4.done = h.done := by rw [eH4]; exact dn3
  have kh4 : ∀ x, x < h.size → H4.get? x = h.get? x := fun x hx => by
    rw [k4 _ (by omega), k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
  have hspec : Runs (GenHttp.Prog env) (.invoke (.special 18130) [.ref (.addr (h.size + 3)), .int 115#32]
      (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32]))) (.returned none H4) := by
    rw [eH4]
    obtain ⟨hC, hD, vs, fs', hvs, hv2, hia⟩ := hLR
    have hial := get?_lt hia
    have k3' : ∀ x, x < h.size → (H3.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).get? x
        = h.get? x := fun x hx => by
      rw [get?_alloc_lt (by omega), k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
    refine specInit_s env (ia := ia) (by rw [← sH3]; exact get?_alloc_self _ _) ?_ ?_ (by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hcv)
    · exact ⟨by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hC, by simpa [Heap.started, Heap.staticsOf?, st3, dn3] using hD,
        vs, fs', by simpa [Heap.staticsOf?, st3] using hvs, hv2, by rw [k3' _ hial]; exact hia⟩
    · obtain ⟨vs, ia', fs'', ba, B, l1, l2, l3, l4, l5, l6, l7, l8⟩ := hLo
      exact ⟨vs, ia', fs'', ba, B, by simpa [Heap.staticsOf?, st3] using l1, l2, by rw [k3' _ (get?_lt l3)]; exact l3, l4,
        by rw [k3' _ (get?_lt l5)]; exact l5, l6, l7, l8⟩
  -- the specifier into the list
  have h4al : H4.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32) (h.size + 2) 1)) := by rw [k4 _ (by omega)]; exact h3al
  have h4ea : H4.get? (h.size + 2) = some (.rarr (.cls 0) ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1)))) := by
    rw [k4 _ (by omega)]; exact h3ea
  have h4sp : H4.get? (h.size + 3) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := by
    rw [eH4]; exact get?_put_self (by rw [size_alloc, sH3]; omega)
  have hadd2 := addV_roomList env h4al h4ea (by simp) (by simp) h4sp (by omega)
  obtain ⟨arr2, earr2⟩ : ∃ y, y = ((Array.replicate 10 Ref.null).setIfInBounds 0 (.addr (h.size + 1))).setIfInBounds 1
      (.addr (h.size + 3)) := ⟨_, rfl⟩
  have el2 : (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 1).setIfInBounds 2 (.int (BitVec.ofNat 32 1 + 1#32)) =
      listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2 := by simp [listOf]
  obtain ⟨H5, eH5⟩ : ∃ y, y = ((H4.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 1))).put (h.size + 2)
      (.rarr (.cls 0) arr2)).put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2)) := ⟨_, rfl⟩
  rw [el2, ← earr2, ← eH5] at hadd2
  have sH5 : H5.size = h.size + 4 := by rw [eH5]; simp [size_put, sH4]
  have k5 : ∀ x, x < h.size + 4 → x ≠ h.size → x ≠ h.size + 2 → H5.get? x = H4.get? x := fun x _ h1 h2 => by
    rw [eH5, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have h5al : H5.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32) (h.size + 2) 2)) := by
    rw [eH5]; exact get?_put_self (by simp [size_put, sH4])
  have h5ea : H5.get? (h.size + 2) = some (.rarr (.cls 0) arr2) := by
    rw [eH5, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH4])
  have st5 : H5.statics = h.statics := by rw [eH5]; exact st4
  have dn5 : H5.done = h.done := by rw [eH5]; exact dn4
  -- the third piece: FixedString(s, n + 2, n2) at h.size + 4, into the list
  obtain ⟨H6, eH6⟩ : ∃ y, y = (H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])).put (h.size + 4)
      (.obj 3531 (fixedOf s (n + 2) n2)) := ⟨_, rfl⟩
  have sH6 : H6.size = h.size + 5 := by rw [eH6, size_put, size_alloc, sH5]
  have k6 : ∀ x, x < h.size + 4 → H6.get? x = H5.get? x := fun x hx => by
    rw [eH6, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have h6f : H6.get? (h.size + 4) = some (.obj 3531 (fixedOf s (n + 2) n2)) := by
    rw [eH6]; exact get?_put_self (by rw [size_alloc, sH5]; omega)
  have hfix2 : Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr (h.size + 4)), .ref (.addr s),
      .int (BitVec.ofNat 32 (n + 2)), .int (BitVec.ofNat 32 n2)] (H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])))
      (.returned none H6) := by
    have := fixedInit_runs env (h := H5.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])) (b := h.size + 4)
      (by rw [← sH5]; exact get?_alloc_self _ _) (.addr s) (BitVec.ofNat 32 (n + 2)) (BitVec.ofNat 32 n2)
    rw [eH6]; exact this
  have hadd3 := addV_roomList env (h := H6) (b := h.size) (a := h.size + 2) (e := h.size + 4) (by rw [k6 _ (by omega)]; exact h5al)
    (by rw [k6 _ (by omega)]; exact h5ea) (n := 2) (by rw [earr2]; simp) (by rw [earr2]; simp) h6f (by omega)
  obtain ⟨arr3, earr3⟩ : ∃ y, y = arr2.setIfInBounds 2 (.addr (h.size + 4)) := ⟨_, rfl⟩
  have el3 : (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 2).setIfInBounds 2 (.int (BitVec.ofNat 32 2 + 1#32)) =
      listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3 := by simp [listOf]
  obtain ⟨H7, eH7⟩ : ∃ y, y = ((H6.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 2))).put (h.size + 2)
      (.rarr (.cls 0) arr3)).put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3)) := ⟨_, rfl⟩
  rw [el3, ← earr3, ← eH7] at hadd3
  have sH7 : H7.size = h.size + 5 := by rw [eH7]; simp [size_put, sH6]
  have k7 : ∀ x, x ≠ h.size → x ≠ h.size + 2 → H7.get? x = H6.get? x := fun x h1 h2 => by
    rw [eH7, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have h7al : H7.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3)) := by
    rw [eH7]; exact get?_put_self (by simp [size_put, sH6])
  have h7ea : H7.get? (h.size + 2) = some (.rarr (.cls 0) arr3) := by
    rw [eH7, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH6])
  have st7 : H7.statics = h.statics := by rw [eH7, eH6]; exact st5
  have dn7 : H7.done = h.done := by rw [eH7, eH6]; exact dn5
  have kh7 : ∀ x, x < h.size → H7.get? x = h.get? x := fun x hx => by
    rw [k7 _ (by omega) (by omega), k6 _ (by omega), k5 _ (by omega) (by omega) (by omega), kh4 _ hx]
  -- the fourth piece: the specifier of the second %s at h.size + 5, into the list
  obtain ⟨H8, eH8⟩ : ∃ y, y = (H7.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).put
      (h.size + 5) (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := ⟨_, rfl⟩
  have sH8 : H8.size = h.size + 6 := by rw [eH8, size_put, size_alloc, sH7]
  have k8 : ∀ x, x < h.size + 5 → H8.get? x = H7.get? x := fun x hx => by
    rw [eH8, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have st8 : H8.statics = h.statics := by rw [eH8]; exact st7
  have dn8 : H8.done = h.done := by rw [eH8]; exact dn7
  have hspec2 : Runs (GenHttp.Prog env) (.invoke (.special 18130) [.ref (.addr (h.size + 5)), .int 115#32]
      (H7.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32]))) (.returned none H8) := by
    rw [eH8]
    obtain ⟨hC, hD, vs, fs', hvs, hv2, hia⟩ := hLR
    have hial := get?_lt hia
    have k7' : ∀ x, x < h.size → (H7.alloc (.obj 3533 #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])).get? x = h.get? x := fun x hx => by
      rw [get?_alloc_lt (by omega), kh7 _ hx]
    refine specInit_s env (ia := ia) (by rw [← sH7]; exact get?_alloc_self _ _) ?_ ?_ (by simpa [Heap.started, Heap.staticsOf?, st7, dn7] using hcv)
    · exact ⟨by simpa [Heap.started, Heap.staticsOf?, st7, dn7] using hC, by simpa [Heap.started, Heap.staticsOf?, st7, dn7] using hD,
        vs, fs', by simpa [Heap.staticsOf?, st7] using hvs, hv2, by rw [k7' _ hial]; exact hia⟩
    · obtain ⟨vs, ia', fs'', ba, B, l1, l2, l3, l4, l5, l6, l7, l8⟩ := hLo
      exact ⟨vs, ia', fs'', ba, B, by simpa [Heap.staticsOf?, st7] using l1, l2, by rw [k7' _ (get?_lt l3)]; exact l3, l4,
        by rw [k7' _ (get?_lt l5)]; exact l5, l6, l7, l8⟩
  have h8al : H8.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3)) := by
    rw [k8 _ (by omega)]; exact h7al
  have h8ea : H8.get? (h.size + 2) = some (.rarr (.cls 0) arr3) := by rw [k8 _ (by omega)]; exact h7ea
  have h8sp : H8.get? (h.size + 5) = some (.obj 3533 (specS #[.int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32, .int 0#32])) := by
    rw [eH8]; exact get?_put_self (by rw [size_alloc, sH7]; omega)
  have hadd4 := addV_roomList env h8al h8ea (by rw [earr3, earr2]; simp) (by rw [earr3, earr2]; simp) h8sp (by omega)
  obtain ⟨arr4, earr4⟩ : ∃ y, y = arr3.setIfInBounds 3 (.addr (h.size + 5)) := ⟨_, rfl⟩
  have el4 : (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3).setIfInBounds 2 (.int (BitVec.ofNat 32 3 + 1#32)) =
      listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4 := by simp [listOf]
  obtain ⟨H9, eH9⟩ : ∃ y, y = ((H8.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 3))).put (h.size + 2)
      (.rarr (.cls 0) arr4)).put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4)) := ⟨_, rfl⟩
  rw [el4, ← earr4, ← eH9] at hadd4
  have sH9 : H9.size = h.size + 6 := by rw [eH9]; simp [size_put, sH8]
  have k9 : ∀ x, x ≠ h.size → x ≠ h.size + 2 → H9.get? x = H8.get? x := fun x h1 h2 => by
    rw [eH9, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have h9al : H9.get? h.size = some (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4)) := by
    rw [eH9]; exact get?_put_self (by simp [size_put, sH8])
  have h9ea : H9.get? (h.size + 2) = some (.rarr (.cls 0) arr4) := by
    rw [eH9, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH8])
  have st9 : H9.statics = h.statics := by rw [eH9]; exact st8
  have dn9 : H9.done = h.done := by rw [eH9]; exact dn8
  have kh9 : ∀ x, x < h.size → H9.get? x = h.get? x := fun x hx => by
    rw [k9 _ (by omega) (by omega), k8 _ (by omega), kh7 _ hx]
  -- the fifth piece: FixedString(s, n2 + 2, end) at h.size + 6, into the list
  obtain ⟨H10, eH10⟩ : ∃ y, y = (H9.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])).put (h.size + 6)
      (.obj 3531 (fixedOf s (n2 + 2) data.size)) := ⟨_, rfl⟩
  have sH10 : H10.size = h.size + 7 := by rw [eH10, size_put, size_alloc, sH9]
  have k10 : ∀ x, x < h.size + 6 → H10.get? x = H9.get? x := fun x hx => by
    rw [eH10, get?_put_ne (by omega), get?_alloc_lt (by omega)]
  have h10f : H10.get? (h.size + 6) = some (.obj 3531 (fixedOf s (n2 + 2) data.size)) := by
    rw [eH10]; exact get?_put_self (by rw [size_alloc, sH9]; omega)
  have hfix3 : Runs (GenHttp.Prog env) (.invoke (.special 18109) [.ref (.addr (h.size + 6)), .ref (.addr s),
      .int (BitVec.ofNat 32 (n2 + 2)), .int (BitVec.ofNat 32 data.size)] (H9.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])))
      (.returned none H10) := by
    have := fixedInit_runs env (h := H9.alloc (.obj 3531 #[.ref .null, .int 0#32, .int 0#32])) (b := h.size + 6)
      (by rw [← sH9]; exact get?_alloc_self _ _) (.addr s) (BitVec.ofNat 32 (n2 + 2)) (BitVec.ofNat 32 data.size)
    rw [eH10]; exact this
  have hadd5 := addV_roomList env (h := H10) (b := h.size) (a := h.size + 2) (e := h.size + 6) (by rw [k10 _ (by omega)]; exact h9al)
    (by rw [k10 _ (by omega)]; exact h9ea) (n := 4) (by rw [earr4, earr3, earr2]; simp) (by rw [earr4, earr3, earr2]; simp) h10f (by omega)
  obtain ⟨arr5, earr5⟩ : ∃ y, y = arr4.setIfInBounds 4 (.addr (h.size + 6)) := ⟨_, rfl⟩
  obtain ⟨H11, eH11⟩ : ∃ y, y = ((H10.put h.size (.obj 3417 (listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4))).put
      (h.size + 2) (.rarr (.cls 0) arr5)).put h.size (.obj 3417 ((listOf (0#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32) (h.size + 2) 4).setIfInBounds 2
        (.int (BitVec.ofNat 32 4 + 1#32)))) := ⟨_, rfl⟩
  rw [← earr5, ← eH11] at hadd5
  -- the format string, and what strings need, at each heap
  have sf : ∀ X : Heap, (∀ x, x < h.size → X.get? x = h.get? x) → StrFields X s sva 0#32 data := fun X hk => by
    obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
    exact ⟨⟨fs, by rw [hk _ (get?_lt hobj)]; exact hobj, h0, h1⟩, by rw [hk _ hvl]; exact hf.arr, hf.coder01, hf.small, hf.even⟩
  have sr : ∀ X : Heap, X.statics = h.statics → X.done = h.done → StringReady X := fun X e d => by
    obtain ⟨⟨vs, hv, hv1⟩, hl', ⟨ws', hw, hw0, hw1, x, hx⟩, ⟨us, f, hu, hu0⟩⟩ := hstr
    have hs : ∀ c, X.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, e]
    have hst : ∀ c, X.started c = h.started c := fun c => by simp [Heap.started, hs, d]
    exact ⟨⟨vs, by rw [hs]; exact hv, hv1⟩, by rw [hst]; exact hl', ⟨ws', by rw [hs]; exact hw, hw0, hw1, x, hx⟩,
      ⟨us, f, by rw [hs]; exact hu, hu0⟩⟩
  have stt : ∀ (X : Heap) (c : Nat), X.statics = h.statics → X.done = h.done → h.started c = true → X.started c = true :=
    fun X c e d hc => by simpa [Heap.started, Heap.staticsOf?, e, d] using hc
  have kh3 : ∀ x, x < h.size → H3.get? x = h.get? x := fun x hx => by
    rw [k3 _ (by omega) (by omega), k2 _ (by omega), k1 _ hx]
  have kh5 : ∀ x, x < h.size → H5.get? x = h.get? x := fun x hx => by
    rw [k5 _ (by omega) (by omega) (by omega), kh4 _ hx]
  -- the values of the loop
  have hsz : data.size < 2 ^ 31 := hsm
  have hn : n < data.size := by omega
  have e37 : BitVec.signExtend 32 (BitVec.setWidth 8 (37#32 : I32)) = 37#32 := by decide
  have encode : (!(37#32 : I32).slt 0#32 && !BitVec.slt 255#32 (37#32 : I32)) = true := by decide
  have i1 : BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have i2 : BitVec.ofNat 32 (n + 1) + 1#32 = BitVec.ofNat 32 (n + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have ltb : ∀ a b : Nat, a < 2 ^ 31 → b < 2 ^ 31 → BitVec.slt (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a < b) := by
    intro a b ha hb; simp [BitVec.slt_eq_decide, toInt_ofNat_small ha, toInt_ofNat_small hb]
  have leb : ∀ a b : Nat, a < 2 ^ 31 → b < 2 ^ 31 → BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
    intro a b ha hb; simp [BitVec.sle_eq_decide, toInt_ofNat_small ha, toInt_ofNat_small hb]
  have hlen : (fieldUnits 0#32 data).length = data.size := by simp [fieldUnits]
  have i3 : BitVec.ofNat 32 n2 + 1#32 = BitVec.ofNat 32 (n2 + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  have i4 : BitVec.ofNat 32 (n2 + 1) + 1#32 = BitVec.ofNat 32 (n2 + 2) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]; try omega
  refine ⟨H11, arr5, ?run, ?_⟩
  case run =>
    rw [GenHttp.java_util_Formatter.«parse».calls_iff env _ h hfmt]
    simp only [AReaches, GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b0]
    refine ARun.initOk (init_of ⟨_, rfl⟩ hl) ?_
    rw [hfl, ← eH0]
    refine ARun.callRet hinit rfl ?_
    have hlenr := length_runs hQ (sr H1 st1 dn1) (sf H1 k1)
    rw [hlen] at hlenr
    refine ARun.callRet hlenr rfl ?_
    refine ARun.jump ?_
    have m0 : BitVec.sle (BitVec.ofNat 32 data.size) 0#32 = false := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb data.size 0 hsz (by decide)]; simp only [decide_eq_false_iff_not]; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, m0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b14]
    have hix := indexOfFrom_latin1 env (sr H1 st1 dn1) (stt H1 _ st1 dn1 hm) (sf H1 k1) 37#32 0 (by omega)
    simp only [e37, encode, Bool.cond_true, Nat.sub_zero, hpct, indexResult, show BitVec.ofNat 32 0 = 0#32 from rfl] at hix
    refine ARun.callRet hix rfl ?_
    have p0 : BitVec.sle (0#32 : I32) (BitVec.ofNat 32 n) = true := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb 0 n (by decide) (by omega)]; simp
    simp only [p0, Bool.cond_true]
    refine ARun.jump ?_
    have q0 : decide ((0#32 : I32) = BitVec.ofNat 32 n) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b31, q0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b34]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H1 _ st1 dn1 hfx)) ?_
    rw [hff, sH1]
    refine ARun.callRet hfix1 rfl ?_
    refine ARun.callRet hadd1 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b43]
    rw [i1]
    simp only [ltb _ _ (show n + 1 < 2 ^ 31 by omega) hsz, show n + 1 < data.size by omega,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b55]
    have hca := charAt_latin1 hQ (sr H3 st3 dn3) (sf H3 kh3) (BitVec.ofNat 32 (n + 1))
      (by rw [toInt_ofNat_small (show n + 1 < 2 ^ 31 by omega)]; omega)
      (by simp [BitVec.toNat_ofNat]; omega)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n + 1 < 2 ^ 32 by omega), hsl] at hca
    refine ARun.callRet hca rfl ?_
    refine ARun.callRet (isValid_s env (stt H3 _ st3 dn3 hcv)) rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b62]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H3 _ st3 dn3 hsp)) ?_
    rw [hfs, sH3]
    refine ARun.callRet hspec rfl ?_
    refine ARun.callRet hadd2 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b103]
    refine ARun.jump ?_
    rw [i2]
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, leb _ _ hsz (show n + 2 < 2 ^ 31 by omega), show ¬ data.size ≤ n + 2 by omega,
      decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b14]
    have hix2 := indexOfFrom_latin1 env (sr H5 st5 dn5) (stt H5 _ st5 dn5 hm) (sf H5 kh5) 37#32 (n + 2) (by omega)
    simp only [e37, encode, Bool.cond_true, hmid, indexResult] at hix2
    refine ARun.callRet hix2 rfl ?_
    have p1 : BitVec.sle (0#32 : I32) (BitVec.ofNat 32 n2) = true := by
      rw [show (0#32 : I32) = BitVec.ofNat 32 0 from rfl, leb 0 n2 (by decide) (by omega)]; simp
    simp only [p1, Bool.cond_true]
    refine ARun.jump ?_
    have q1 : decide (BitVec.ofNat 32 (n + 2) = BitVec.ofNat 32 n2) = false := by
      apply decide_eq_false; intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofNat] at this; omega
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b31, q1, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b34]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H5 _ st5 dn5 hfx)) ?_
    rw [hff, sH5]
    refine ARun.callRet hfix2 rfl ?_
    refine ARun.callRet hadd3 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b43]
    rw [i3]
    simp only [ltb _ _ (show n2 + 1 < 2 ^ 31 by omega) hsz, show n2 + 1 < data.size by omega,
      decide_true, Bool.cond_true]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b55]
    have hca2 := charAt_latin1 hQ (sr H7 st7 dn7) (sf H7 kh7) (BitVec.ofNat 32 (n2 + 1))
      (by rw [toInt_ofNat_small (show n2 + 1 < 2 ^ 31 by omega)]; omega)
      (by simp [BitVec.toNat_ofNat]; omega)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n2 + 1 < 2 ^ 32 by omega), hsl2] at hca2
    refine ARun.callRet hca2 rfl ?_
    refine ARun.callRet (isValid_s env (stt H7 _ st7 dn7 hcv)) rfl ?_
    simp only [show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b62]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H7 _ st7 dn7 hsp)) ?_
    rw [hfs, sH7]
    refine ARun.callRet hspec2 rfl ?_
    refine ARun.callRet hadd4 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b103]
    refine ARun.jump ?_
    rw [i4]
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b11, leb _ _ hsz (show n2 + 2 < 2 ^ 31 by omega), show ¬ data.size ≤ n2 + 2 by omega,
      decide_false, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b14]
    have hix3 := indexOfFrom_latin1 env (sr H9 st9 dn9) (stt H9 _ st9 dn9 hm) (sf H9 kh9) 37#32 (n2 + 2) (by omega)
    simp only [e37, encode, Bool.cond_true, hrest, indexResult] at hix3
    refine ARun.callRet hix3 rfl ?_
    simp only [show BitVec.sle (0#32 : I32) (-1#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b21]
    refine ARun.initOk (init_of ⟨_, rfl⟩ (stt H9 _ st9 dn9 hfx)) ?_
    rw [hff, sH9]
    refine ARun.callRet hfix3 rfl ?_
    refine ARun.callRet hadd5 rfl ?_
    refine ARun.jump ?_
    simp only [GenHttp.java_util_Formatter.«parse».step, GenHttp.java_util_Formatter.«parse».step_b104]
    exact ARun.halt
  have k11 : ∀ x, x ≠ h.size → x ≠ h.size + 2 → H11.get? x = H10.get? x := fun x h1 h2 => by
    rw [eH11, get?_put_ne h1, get?_put_ne h2, get?_put_ne h1]
  have sH11 : H11.size = h.size + 7 := by rw [eH11]; simp [size_put, sH10]
  refine ⟨⟨_, by rw [eH11]; exact get?_put_self (by simp [size_put, sH10]), by simp [listOf], by simp [listOf],
      0#32 + 1#32 + 1#32 + 1#32 + 1#32 + 1#32, rfl⟩,
    by rw [eH11, get?_put_ne (by omega)]; exact get?_put_self (by simp [size_put, sH10]),
    by rw [earr5, earr4, earr3, earr2]; simp, by rw [earr5, earr4, earr3, earr2]; simp, by rw [earr5, earr4, earr3, earr2]; simp,
    by rw [earr5, earr4, earr3, earr2]; simp, by rw [earr5, earr4, earr3, earr2]; simp, by rw [earr5, earr4, earr3, earr2]; simp,
    ?_, ?_, ?_, ?_, ?_, sH11, ?_, ?_, ?_⟩
  · rw [k11 _ (by omega) (by omega), k10 _ (by omega), k9 _ (by omega) (by omega), k8 _ (by omega), k7 _ (by omega) (by omega),
      k6 _ (by omega), k5 _ (by omega) (by omega) (by omega), k4 _ (by omega), k3 _ (by omega) (by omega)]; exact h2f
  · rw [k11 _ (by omega) (by omega), k10 _ (by omega), k9 _ (by omega) (by omega), k8 _ (by omega), k7 _ (by omega) (by omega),
      k6 _ (by omega), k5 _ (by omega) (by omega) (by omega)]; exact h4sp
  · rw [k11 _ (by omega) (by omega), k10 _ (by omega), k9 _ (by omega) (by omega), k8 _ (by omega), k7 _ (by omega) (by omega)]
    exact h6f
  · rw [k11 _ (by omega) (by omega), k10 _ (by omega), k9 _ (by omega) (by omega)]; exact h8sp
  · rw [k11 _ (by omega) (by omega)]; exact h10f
  · intro x hx; rw [k11 _ (by omega) (by omega), k10 _ (by omega), kh9 _ hx]
  · rw [eH11, eH10]; exact st9
  · rw [eH11, eH10]; exact dn9

end Specs.HttpChar
