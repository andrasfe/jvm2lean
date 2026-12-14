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


end Specs.HttpChar
