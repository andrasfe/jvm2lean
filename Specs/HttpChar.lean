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

end Specs.HttpChar
