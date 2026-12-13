/-
  Specs/JDKString.lean — a string's contents by its fields, and by `length()`/`charAt(i)`.

  NOT trusted.  A specification can describe a `java.lang.String` by what is in its fields
  (`Heap.strUnits?`, the model's decoder: the bytes of `value`, read as `LATIN1` or as
  `UTF16` by `coder`), or by what its methods say.  The first is easy to prove and breaks
  when the representation changes; the second is how callers see a string.  Here, from the
  lifted bytecode of the pinned JDK (`String.length`, `coder`, `isLatin1`, `charAt`,
  `checkIndex`; `StringLatin1.charAt`; `StringUTF16.length`, `checkIndex`, `getChar`,
  `charAt`; `Preconditions.checkIndex` — `LIFT_LIB` in scripts/subject.lock): the two are the
  same (`strUnits_iff_observed`), for a string in a heap in which the classes these methods
  use are initialised with the values the JDK gives them on this platform (`StringReady`).
  The lemmas about runs hold in any program that has the JDK's bytecode for these methods at
  the ids of Gen (`StrProg`, Specs/JDKProg.lean): Gen's (`strProg_gen`), and the other
  subjects', whose ids of the JDK's classes and methods are Gen's.
-/
import Specs.JDKProg

open JVM Gen SpecLib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.JDKString

/-- **The field form** of a string: the object at `a` is a `java.lang.String` whose field
    `value` is the byte array at `va` with the bytes `data`, and whose field `coder` is
    `coder` — 0 (`LATIN1`: a byte per character) or 1 (`UTF16`: two bytes per character, the
    low byte first, as on the platform the model is of) —, with fewer than 2^31 bytes. -/
structure StrFields (h : Heap) (a va : Nat) (coder : I32) (data : Array I32) : Prop where
  obj : ∃ fs : Array Value, h.get? a = some (.obj 1 fs) ∧ fs[0]? = some (.ref (.addr va)) ∧ fs[1]? = some (.int coder)
  arr : h.get? va = some (.iarr .byte data)
  coder01 : coder = 0#32 ∨ coder = 1#32
  small : data.size < 2 ^ 31
  even : coder = 1#32 → data.size % 2 = 0

/-- The classes the methods use are initialised, with the static values the JDK gives them on
    this platform: `String.COMPACT_STRINGS` true; `StringUTF16`'s shifts of the high and the
    low byte 0 and 8 (little-endian); `Preconditions.SIOOBE_FORMATTER` set. -/
structure StringReady (h : Heap) : Prop where
  string : ∃ vs : Array Value, h.staticsOf? 1 = some vs ∧ vs[1]? = some (.int 1#32)
  latin1 : h.started 2318 = true
  utf16 : ∃ vs : Array Value, h.staticsOf? 2320 = some vs ∧ vs[0]? = some (.int 0#32) ∧ vs[1]? = some (.int 8#32) ∧
    ∃ x : I32, vs[3]? = some (.int x)
  pre : ∃ (vs : Array Value) (f : Ref), h.staticsOf? 5466 = some vs ∧ vs[0]? = some (.ref f)

theorem StringReady.started1 {h : Heap} (hr : StringReady h) : h.started 1 = true := by
  obtain ⟨vs, hv, _⟩ := hr.string
  simp [Heap.started, hv]

theorem StringReady.started5466 {h : Heap} (hr : StringReady h) : h.started 5466 = true := by
  obtain ⟨vs, f, hv, _⟩ := hr.pre
  simp [Heap.started, hv]

theorem StringReady.started2320 {h : Heap} (hr : StringReady h) : h.started 2320 = true := by
  obtain ⟨vs, hv, _⟩ := hr.utf16
  simp [Heap.started, hv]

/-- `coder()` returns the field `coder`. -/
theorem coder_runs {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) :
    Runs Q (.invoke (.virtual java_lang_String.«coder».id) [.ref (.addr a)] h) (.returned (some (.int coder)) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  obtain ⟨vs, hvs, hcs⟩ := hr.string
  refine runs_virtual_of_select hobj hQ.coderSel hQ.coder rfl ((java_lang_String.«coder».correct Q _ h _).2 ?_)
  simp only [AReaches, java_lang_String.«coder».step, java_lang_String.«coder».step_b0]
  refine ARun.initOk (init_of hQ.string hr.started1) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hcs, RetTy.proj]
  have hne : decide ((1#32 : I32) = 0#32) = false := by decide
  simp only [hne, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_String.«coder».step, java_lang_String.«coder».step_b2, Heap.withField, Heap.withObj, hobj, h1, RetTy.proj]
  refine ARun.jump ?_
  simp only [java_lang_String.«coder».step, java_lang_String.«coder».step_b6]
  rcases hf.coder01 with rfl | rfl <;> exact ARun.halt

/-- The bytes are the characters (`LATIN1`), or pairs of bytes are (`UTF16`). -/
def fieldUnits (coder : I32) (data : Array I32) : List Nat :=
  bif decide (coder = 0#32) then data.toList.map (fun b => b.toNat % 256)
  else pairUnits (data.toList.map fun b => b.toNat % 256)

/-- The field form is what the model's decoder reads. -/
theorem strUnits_of_fields {h : Heap} {a va : Nat} {coder : I32} {data : Array I32} (hf : StrFields h a va coder data) :
    h.strUnits? a = some (fieldUnits coder data) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  simp [Heap.strUnits?, hobj, h0, h1, hf.arr, fieldUnits, Cls.string]

theorem pairUnits_length : ∀ (l : List Nat), (pairUnits l).length = l.length / 2
  | [] => rfl
  | [_] => by simp [pairUnits]
  | _ :: _ :: rest => by simp only [pairUnits, List.length_cons, pairUnits_length rest]; omega

theorem fieldUnits_length {coder : I32} {data : Array I32} (h01 : coder = 0#32 ∨ coder = 1#32) :
    (fieldUnits coder data).length = bif decide (coder = 0#32) then data.size else data.size / 2 := by
  rcases h01 with rfl | rfl
  · simp [fieldUnits]
  · simp [fieldUnits, pairUnits_length]

/-- `length()`: the number of characters. -/
theorem length_runs {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) :
    Runs Q (.invoke (.virtual java_lang_String.«length».id) [.ref (.addr a)] h)
      (.returned (some (.int (BitVec.ofNat 32 (fieldUnits coder data).length))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj hQ.lengthSel hQ.length rfl ((java_lang_String.«length».correct Q _ h _).2 ?_)
  simp only [AReaches, java_lang_String.«length».step, java_lang_String.«length».step_b0, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr]
  refine ARun.callRet (coder_runs hQ hr hf) rfl ?_
  rw [fieldUnits_length hf.coder01]
  have hs := hf.small
  rcases hf.coder01 with rfl | rfl
  · have : BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((0#32 : I32) &&& 31#32)) = BitVec.ofNat 32 data.size := by
      simp
    simp only [this, decide_true, Bool.cond_true]
    exact ARun.halt
  · have : BitVec.sshiftRight (BitVec.ofNat 32 data.size) (BitVec.toNat ((1#32 : I32) &&& 31#32)) = BitVec.ofNat 32 (data.size / 2) := by
      have hm : (BitVec.ofNat 32 data.size).msb = false := by
        rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
      rw [BitVec.sshiftRight_eq_of_msb_false hm]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega
    have hd : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [this, hd, Bool.cond_false]
    exact ARun.halt

/-- `Preconditions.checkIndex(index, length, oobef)` for an index in range returns it. -/
theorem checkIndex_pre {Q : Program} (hQ : StrProg Q) {h : Heap} (hr : StringReady h) (i n : I32) (f : Ref)
    (hi0 : 0 ≤ i.toInt) (hin : i.toInt < n.toInt) :
    Calls Q 5466 jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».id
      [.int i, .int n, .ref f] h (.returned (some (.int i)) h) := by
  rw [jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».calls_iff_of Q i n f h (glue hQ.preCheckIndex hQ.preconditions hr.started5466)]
  have h1 : BitVec.slt i 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
  have h2 : BitVec.slt i n = true := by simp [BitVec.slt_eq_decide]; omega
  astep [jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».step,
    jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».step_b0, h1]
  astep [jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».step,
    jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».step_b2, h2]
  ahalt [jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».step,
    jdk_internal_util_Preconditions.«checkIndex_IILjava_util_function_BiFunction_I».step_b10]

/-- `String.checkIndex(index, length)` for an index in range returns. -/
theorem checkIndex_string {Q : Program} (hQ : StrProg Q) {h : Heap} (hr : StringReady h) (i n : I32)
    (hi0 : 0 ≤ i.toInt) (hin : i.toInt < n.toInt) :
    Calls Q 1 java_lang_String.«checkIndex».id [.int i, .int n] h (.returned none h) := by
  rw [java_lang_String.«checkIndex».calls_iff_of Q i n h (glue hQ.checkIndex hQ.string hr.started1)]
  obtain ⟨vs, f, hvs, hf0⟩ := hr.pre
  simp only [AReaches, java_lang_String.«checkIndex».step, java_lang_String.«checkIndex».step_b0]
  refine ARun.initOk (init_of hQ.preconditions hr.started5466) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hf0, RetTy.proj]
  exact ARun.callRet (checkIndex_pre hQ hr i n f hi0 hin) rfl ARun.halt


/-- `isLatin1()`: 1 for `LATIN1`, 0 for `UTF16`. -/
theorem isLatin1_runs {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) :
    Runs Q (.invoke (.virtual java_lang_String.«isLatin1».id) [.ref (.addr a)] h)
      (.returned (some (.int (bif decide (coder = 0#32) then 1#32 else 0#32))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  obtain ⟨vs, hvs, hcs⟩ := hr.string
  refine runs_virtual_of_select hobj hQ.isLatin1Sel hQ.isLatin1 rfl ((java_lang_String.«isLatin1».correct Q _ h _).2 ?_)
  simp only [AReaches, java_lang_String.«isLatin1».step, java_lang_String.«isLatin1».step_b0]
  refine ARun.initOk (init_of hQ.string hr.started1) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hcs, RetTy.proj]
  have hne : decide ((1#32 : I32) = 0#32) = false := by decide
  simp only [hne, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_String.«isLatin1».step, java_lang_String.«isLatin1».step_b2, Heap.withField, Heap.withObj, hobj, h1,
    RetTy.proj]
  rcases hf.coder01 with rfl | rfl
  · refine ARun.jump ?_
    simp only [java_lang_String.«isLatin1».step, java_lang_String.«isLatin1».step_b5]
    refine ARun.jump ?_
    simp only [java_lang_String.«isLatin1».step, java_lang_String.«isLatin1».step_b8]
    exact ARun.halt
  · refine ARun.jump ?_
    simp only [java_lang_String.«isLatin1».step, java_lang_String.«isLatin1».step_b7]
    refine ARun.jump ?_
    simp only [java_lang_String.«isLatin1».step, java_lang_String.«isLatin1».step_b8]
    exact ARun.halt

/-- A byte of the array as the character it stands for (`LATIN1`). -/
def latin1At (data : Array I32) (i : Nat) : Nat := (data.getD i 0#32).toNat % 256

/-- `StringLatin1.charAt(value, index)` for an index in range: the byte, as a character. -/
theorem latin1_charAt {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (i : I32) (hi0 : 0 ≤ i.toInt)
    (hin : i.toNat < data.size) :
    Calls Q 2318 java_lang_StringLatin1.«charAt».id [.ref (.addr va), .int i] h
      (.returned (some (.int (BitVec.ofNat 32 (latin1At data i.toNat)))) h) := by
  rw [java_lang_StringLatin1.«charAt».calls_iff_of Q (.addr va) i h (glue hQ.latin1CharAt hQ.stringLatin1 hr.latin1)]
  have hn : (BitVec.ofNat 32 data.size).toInt = data.size := by
    rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
  have hii : i.toInt = i.toNat := toInt_eq_toNat i hi0
  simp only [AReaches, java_lang_StringLatin1.«charAt».step, java_lang_StringLatin1.«charAt».step_b0, Heap.withArrLen, harr]
  refine ARun.callRet (checkIndex_string hQ hr i _ hi0 (by rw [hn, hii]; omega)) rfl ?_
  have hb : inBounds i data.size = true := by
    simp [inBounds, BitVec.slt_eq_decide]; omega
  simp only [Heap.withIArr, harr, isByteKind, Bool.cond_true, hb]
  have hv : BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16
      ((Array.getD data (BitVec.toNat i) 0#32) &&& 255#32)))) = BitVec.ofNat 32 (latin1At data i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hm : ∀ y : Nat, y &&& 255 = y % 256 := fun y => by
      simpa using Nat.and_two_pow_sub_one_eq_mod y 8
    simp [latin1At, BitVec.toNat_setWidth, BitVec.toNat_and, hm]
    omega
  rw [hv]
  exact ARun.halt

/-- `charAt(index)` of a `LATIN1` string. -/
theorem charAt_latin1 {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data) (i : I32) (hi0 : 0 ≤ i.toInt) (hin : i.toNat < data.size) :
    Runs Q (.invoke (.virtual java_lang_String.«charAt».id) [.ref (.addr a), .int i] h)
      (.returned (some (.int (BitVec.ofNat 32 (latin1At data i.toNat)))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj hQ.charAtSel hQ.charAt rfl ((java_lang_String.«charAt».correct Q _ i h _).2 ?_)
  simp only [AReaches, java_lang_String.«charAt».step, java_lang_String.«charAt».step_b0]
  refine ARun.callRet (isLatin1_runs hQ hr hf) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_String.«charAt».step, java_lang_String.«charAt».step_b3, Heap.withField, Heap.withObj, hobj, h0,
    RetTy.proj]
  refine ARun.callRet (latin1_charAt hQ hr hf.arr hf.small i hi0 hin) rfl ?_
  have hv : BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 32 (latin1At data i.toNat))) = BitVec.ofNat 32 (latin1At data i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [latin1At, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hv]
  exact ARun.halt


theorem or_shift8 (p q : Nat) (hp : p < 256) : p ||| q <<< 8 = p + q * 256 := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show p < 2 ^ 8 by omega) q, Nat.shiftLeft_eq]
  omega

/-- Two bytes of the array as the character they stand for (`UTF16`, low byte first). -/
def utf16At (data : Array I32) (i : Nat) : Nat :=
  (data.getD (2 * i) 0#32).toNat % 256 + 256 * ((data.getD (2 * i + 1) 0#32).toNat % 256)

theorem toInt_ofNat_small {n : Nat} (hn : n < 2 ^ 31) : (BitVec.ofNat 32 n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega

theorem half_size {n : Nat} (hs : n < 2 ^ 31) :
    BitVec.sshiftRight (BitVec.ofNat 32 n) (BitVec.toNat ((1#32 : BitVec 32) &&& 31#32)) = BitVec.ofNat 32 (n / 2) := by
  have hm : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]; omega
  rw [BitVec.sshiftRight_eq_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  omega

/-- `StringUTF16.length(value)`: half the bytes. -/
theorem utf16_length {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) :
    Calls Q 2320 java_lang_StringUTF16.«length».id [.ref (.addr va)] h
      (.returned (some (.int (BitVec.ofNat 32 (data.size / 2)))) h) := by
  rw [java_lang_StringUTF16.«length».calls_iff_of Q (.addr va) h (glue hQ.utf16Length hQ.stringUTF16 hr.started2320)]
  simp only [AReaches, java_lang_StringUTF16.«length».step, java_lang_StringUTF16.«length».step_b0, Heap.withArrLen, harr,
    half_size hsmall]
  exact ARun.halt

/-- `StringUTF16.checkIndex(index, value)` for an index in range returns. -/
theorem utf16_checkIndex {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (i : I32) (hi0 : 0 ≤ i.toInt)
    (hin : i.toNat < data.size / 2) :
    Calls Q 2320 java_lang_StringUTF16.«checkIndex».id [.int i, .ref (.addr va)] h (.returned none h) := by
  rw [java_lang_StringUTF16.«checkIndex».calls_iff_of Q i (.addr va) h (glue hQ.utf16CheckIndex hQ.stringUTF16 hr.started2320)]
  simp only [AReaches, java_lang_StringUTF16.«checkIndex».step, java_lang_StringUTF16.«checkIndex».step_b0]
  refine ARun.callRet (utf16_length hQ hr harr hsmall) rfl ?_
  have hii : i.toInt = i.toNat := toInt_eq_toNat i hi0
  refine ARun.callRet (checkIndex_string hQ hr i _ hi0 (by rw [toInt_ofNat_small (by omega), hii]; omega)) rfl ?_
  exact ARun.halt

theorem shl_one {i : I32} (hi0 : 0 ≤ i.toInt) (hsmall : i.toNat < 2 ^ 30) :
    (i <<< ((1#32 : I32) &&& 31#32)).toNat = 2 * i.toNat := by
  have : ((1#32 : I32) &&& 31#32) = 1#32 := by decide
  rw [this, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft]
  simp [Nat.shiftLeft_eq]
  omega

/-- `StringUTF16.getChar(value, index)` for an index in range: the two bytes, as a character. -/
theorem utf16_getChar {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (i : I32) (hi0 : 0 ≤ i.toInt)
    (hin : i.toNat < data.size / 2) :
    Calls Q 2320 java_lang_StringUTF16.«getChar».id [.ref (.addr va), .int i] h
      (.returned (some (.int (BitVec.ofNat 32 (utf16At data i.toNat)))) h) := by
  rw [java_lang_StringUTF16.«getChar».calls_iff_of Q (.addr va) i h (glue hQ.utf16GetChar hQ.stringUTF16 hr.started2320)]
  obtain ⟨vs, hvs, hhi, hlo, x, hx⟩ := hr.utf16
  have hii : i.toInt = i.toNat := toInt_eq_toNat i hi0
  -- the last block: both bytes
  have b13 : AReaches Q (java_lang_StringUTF16.«getChar».step Q) (.b13 (.addr va) i) h
      (.returned (some (.int (BitVec.ofNat 32 (utf16At data i.toNat)))) h) := by
    have hs := shl_one hi0 (show i.toNat < 2 ^ 30 by omega)
    have hb1 : inBounds (i <<< ((1#32 : I32) &&& 31#32)) data.size = true := by
      simp only [inBounds, BitVec.slt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      constructor
      · have hz : (0#32 : I32).toInt = 0 := by decide
        rw [BitVec.toInt_eq_toNat_of_lt (by omega), hs]; omega
      · rw [hs]; omega
    have hs1 : ((i <<< ((1#32 : I32) &&& 31#32)) + 1#32).toNat = 2 * i.toNat + 1 := by
      rw [BitVec.toNat_add, hs]; simp; omega
    have hb2 : inBounds ((i <<< ((1#32 : I32) &&& 31#32)) + 1#32) data.size = true := by
      simp only [inBounds, BitVec.slt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      constructor
      · have hz : (0#32 : I32).toInt = 0 := by decide
        rw [BitVec.toInt_eq_toNat_of_lt (by omega), hs1]; omega
      · rw [hs1]; omega
    simp only [AReaches, java_lang_StringUTF16.«getChar».step, java_lang_StringUTF16.«getChar».step_b13, Heap.withIArr, harr,
      isByteKind, Bool.cond_true, hb1]
    refine ARun.initOk (init_of hQ.stringUTF16 hr.started2320) ?_
    simp only [Heap.withStatic, Heap.withStatics, hvs, hhi, RetTy.proj, harr, isByteKind, Bool.cond_true, hb2]
    refine ARun.initOk (init_of hQ.stringUTF16 hr.started2320) ?_
    simp only [Heap.withStatic, Heap.withStatics, hvs, hlo, RetTy.proj]
    have hv : BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16
        ((((Array.getD data (BitVec.toNat (i <<< ((1#32 : I32) &&& 31#32))) 0#32) &&& 255#32) <<< ((0#32 : I32) &&& 31#32)) |||
          (((Array.getD data (BitVec.toNat ((i <<< ((1#32 : I32) &&& 31#32)) + 1#32)) 0#32) &&& 255#32) <<< ((8#32 : I32) &&& 31#32))))))
        = BitVec.ofNat 32 (utf16At data i.toNat) := by
      rw [hs, hs1]
      apply BitVec.eq_of_toNat_eq
      have hm : ∀ y : Nat, y &&& 255 = y % 256 := fun y => by simpa using Nat.and_two_pow_sub_one_eq_mod y 8
      have h0 : ((0#32 : I32) &&& 31#32) = 0#32 := by decide
      have h8 : ((8#32 : I32) &&& 31#32) = 8#32 := by decide
      rw [h0, h8]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_and,
        BitVec.toNat_ofNat, utf16At, hm]
      have ha : (data.getD (2 * i.toNat) 0#32).toNat % 256 < 256 := Nat.mod_lt _ (by decide)
      have hb : (data.getD (2 * i.toNat + 1) 0#32).toNat % 256 < 256 := Nat.mod_lt _ (by decide)
      generalize (data.getD (2 * i.toNat) 0#32).toNat % 256 = p at ha ⊢
      generalize (data.getD (2 * i.toNat + 1) 0#32).toNat % 256 = q at hb ⊢
      have e0 : (0 : Nat) % 2 ^ 32 = 0 := rfl
      have e8 : (8 : Nat) % 2 ^ 32 = 8 := rfl
      rw [e0, e8, Nat.shiftLeft_zero, Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show q <<< 8 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega), or_shift8 p q ha]
      omega
    rw [hv]
    exact ARun.halt
  simp only [AReaches, java_lang_StringUTF16.«getChar».step, java_lang_StringUTF16.«getChar».step_b0]
  refine ARun.initOk (init_of hQ.stringUTF16 hr.started2320) ?_
  simp only [Heap.withStatic, Heap.withStatics, hvs, hx, RetTy.proj]
  by_cases hx0 : x = 0#32
  · subst hx0
    simp only [decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    have h1 : BitVec.slt i 0#32 = false := by simp [BitVec.slt_eq_decide]; omega
    simp only [java_lang_StringUTF16.«getChar».step, java_lang_StringUTF16.«getChar».step_b2, h1, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_StringUTF16.«getChar».step, java_lang_StringUTF16.«getChar».step_b4]
    refine ARun.callRet (utf16_length hQ hr harr hsmall) rfl ?_
    have h2 : BitVec.slt i (BitVec.ofNat 32 (data.size / 2)) = true := by
      simp [BitVec.slt_eq_decide, toInt_ofNat_small (show data.size / 2 < 2 ^ 31 by omega)]; omega
    simp only [h2, Bool.cond_true]
    exact ARun.jump b13
  · have : decide (x = 0#32) = false := by simp [hx0]
    simp only [this, Bool.not_false, Bool.cond_true]
    exact ARun.jump b13


theorem utf16At_lt (data : Array I32) (i : Nat) : utf16At data i < 65536 := by
  unfold utf16At
  have := Nat.mod_lt (data.getD (2 * i) 0#32).toNat (show 256 > 0 by decide)
  have := Nat.mod_lt (data.getD (2 * i + 1) 0#32).toNat (show 256 > 0 by decide)
  omega

/-- `StringUTF16.charAt(value, index)` for an index in range. -/
theorem utf16_charAt {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (i : I32) (hi0 : 0 ≤ i.toInt)
    (hin : i.toNat < data.size / 2) :
    Calls Q 2320 java_lang_StringUTF16.«charAt».id [.ref (.addr va), .int i] h
      (.returned (some (.int (BitVec.ofNat 32 (utf16At data i.toNat)))) h) := by
  rw [java_lang_StringUTF16.«charAt».calls_iff_of Q (.addr va) i h (glue hQ.utf16CharAt hQ.stringUTF16 hr.started2320)]
  simp only [AReaches, java_lang_StringUTF16.«charAt».step, java_lang_StringUTF16.«charAt».step_b0]
  refine ARun.callRet (utf16_checkIndex hQ hr harr hsmall i hi0 hin) rfl ?_
  refine ARun.callRet (utf16_getChar hQ hr harr hsmall i hi0 hin) rfl ?_
  have hv : BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 32 (utf16At data i.toNat))) = BitVec.ofNat 32 (utf16At data i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := utf16At_lt data i.toNat
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hv]
  exact ARun.halt

/-- `charAt(index)` of a `UTF16` string. -/
theorem charAt_utf16 {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 1#32 data) (i : I32) (hi0 : 0 ≤ i.toInt) (hin : i.toNat < data.size / 2) :
    Runs Q (.invoke (.virtual java_lang_String.«charAt».id) [.ref (.addr a), .int i] h)
      (.returned (some (.int (BitVec.ofNat 32 (utf16At data i.toNat)))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj hQ.charAtSel hQ.charAt rfl ((java_lang_String.«charAt».correct Q _ i h _).2 ?_)
  simp only [AReaches, java_lang_String.«charAt».step, java_lang_String.«charAt».step_b0]
  refine ARun.callRet (isLatin1_runs hQ hr hf) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_String.«charAt».step, java_lang_String.«charAt».step_b8, Heap.withField, Heap.withObj, hobj, h0,
    RetTy.proj]
  refine ARun.callRet (utf16_charAt hQ hr hf.arr hf.small i hi0 hin) rfl ?_
  have hv : BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 32 (utf16At data i.toNat))) = BitVec.ofNat 32 (utf16At data i.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := utf16At_lt data i.toNat
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hv]
  exact ARun.halt

theorem pairUnits_getElem : ∀ (l : List Nat) (i : Nat), 2 * i + 1 < l.length →
    (pairUnits l)[i]? = some (l.getD (2 * i) 0 + 256 * l.getD (2 * i + 1) 0)
  | lo :: hi :: rest, 0, _ => by simp [pairUnits]
  | lo :: hi :: rest, i + 1, hl => by
    simp only [pairUnits, List.getElem?_cons_succ]
    have := pairUnits_getElem rest i (by simp at hl; omega)
    rw [this]
    simp [List.getD, show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by omega]
  | [], _, hl => by simp at hl
  | [_], _, hl => by simp at hl

/-- The `i`-th character of the field form. -/
theorem fieldUnits_getElem {coder : I32} {data : Array I32} (h01 : coder = 0#32 ∨ coder = 1#32) (i : Nat)
    (hi : i < (fieldUnits coder data).length) :
    (fieldUnits coder data)[i]? = some (bif decide (coder = 0#32) then latin1At data i else utf16At data i) := by
  rcases h01 with rfl | rfl
  · simp only [fieldUnits, decide_true, Bool.cond_true] at hi ⊢
    simp only [List.length_map, Array.length_toList] at hi
    simp [latin1At, hi, Array.getD]
  · have hd : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [fieldUnits, hd, Bool.cond_false] at hi ⊢
    rw [pairUnits_length] at hi
    simp only [List.length_map, Array.length_toList] at hi
    rw [pairUnits_getElem _ i (by simp; omega)]
    simp [utf16At, List.getD, Array.getD, show 2 * i < data.size by omega, show 2 * i + 1 < data.size by omega]

/-- `charAt(index)` for an index in range: the character of the field form. -/
theorem charAt_runs {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) (i : Nat) (hi : i < (fieldUnits coder data).length) :
    ∃ c, (fieldUnits coder data)[i]? = some c ∧
      Runs Q (.invoke (.virtual java_lang_String.«charAt».id) [.ref (.addr a), .int (BitVec.ofNat 32 i)] h)
        (.returned (some (.int (BitVec.ofNat 32 c))) h) := by
  have hs := hf.small
  have hi' := hi
  rw [fieldUnits_length hf.coder01] at hi'
  have hi0 : 0 ≤ (BitVec.ofNat 32 i).toInt := by rw [toInt_ofNat_small (by rcases hf.coder01 with rfl | rfl <;> simp at hi' <;> omega)]; omega
  have hiN : (BitVec.ofNat 32 i).toNat = i := by simp [BitVec.toNat_ofNat]; rcases hf.coder01 with rfl | rfl <;> simp at hi' <;> omega
  refine ⟨_, fieldUnits_getElem hf.coder01 i hi, ?_⟩
  rcases hf.coder01 with rfl | rfl
  · simp only [decide_true, Bool.cond_true] at hi' ⊢
    have := charAt_latin1 hQ hr hf (BitVec.ofNat 32 i) hi0 (by rw [hiN]; exact hi')
    rwa [hiN] at this
  · have hd : decide ((1#32 : I32) = 0#32) = false := by decide
    simp only [hd, Bool.cond_false] at hi' ⊢
    have := charAt_utf16 hQ hr hf (BitVec.ofNat 32 i) hi0 (by rw [hiN]; exact hi')
    rwa [hiN] at this


/-- Where Gen's program has `length()` and `charAt(int)` (`Gen/Entries.lean`). -/
theorem length_entry (env : Env) : Resolves refl (Prog env) "java/lang/String.length:()I" 1 java_lang_String.«length».id .virtual :=
  (strEntries_gen env).length
theorem charAt_entry (env : Env) : Resolves refl (Prog env) "java/lang/String.charAt:(I)C" 1 java_lang_String.«charAt».id .virtual :=
  (strEntries_gen env).charAt

/-- **The observer form** of a string's contents `cs`: `length()` returns the number of
    characters and `charAt(i)` the `i`-th, for every `i` in range — calls of the methods named
    by their signatures (in program `Q`, with reflective data `R`), which the model's dispatch
    carries out. -/
def Observed (R : Meta) (Q : Program) (h : Heap) (a : Nat) (cs : List Nat) : Prop :=
  (∀ c ∈ cs, c < 65536) ∧ cs.length < 2 ^ 31 ∧
  RunsEntry R Q "java/lang/String.length:()I" [.ref (.addr a)] h
    (.returned (some (.int (BitVec.ofNat 32 cs.length))) h) ∧
  ∀ (i : Nat) (hi : i < cs.length), RunsEntry R Q "java/lang/String.charAt:(I)C"
    [.ref (.addr a), .int (BitVec.ofNat 32 i)] h (.returned (some (.int (BitVec.ofNat 32 cs[i]))) h)

theorem latin1At_lt (data : Array I32) (i : Nat) : latin1At data i < 256 := Nat.mod_lt _ (by decide)

theorem fieldUnits_lt {coder : I32} {data : Array I32} (h01 : coder = 0#32 ∨ coder = 1#32) :
    ∀ c ∈ fieldUnits coder data, c < 65536 := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have e := fieldUnits_getElem h01 i hi
  rw [List.getElem?_eq_getElem hi] at e
  rw [Option.some.inj e]
  rcases h01 with rfl | rfl
  · have := latin1At_lt data i; simp; omega
  · have := utf16At_lt data i; simp; omega

/-- From the field form to the observer form. -/
theorem observed_of_fields {Q : Program} (hQ : StrProg Q) {R : Meta} (hE : StrEntries R Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) : Observed R Q h a (fieldUnits coder data) := by
  refine ⟨fieldUnits_lt hf.coder01, ?_, (runsEntry_iff hE.length).2 (length_runs hQ hr hf), ?_⟩
  · rw [fieldUnits_length hf.coder01]; have := hf.small
    rcases hf.coder01 with rfl | rfl <;> simp <;> omega
  · intro i hi
    obtain ⟨c, hc, hrun⟩ := charAt_runs hQ hr hf i hi
    rw [List.getElem?_eq_getElem hi] at hc
    rw [Option.some.inj hc]
    exact (runsEntry_iff hE.charAt).2 hrun

theorem ofNat32_inj {m n : Nat} (hm : m < 2 ^ 32) (hn : n < 2 ^ 32) (h : BitVec.ofNat 32 m = BitVec.ofNat 32 n) : m = n := by
  have := congrArg BitVec.toNat h
  simp [BitVec.toNat_ofNat] at this
  omega

/-- From the observer form back to the field form: the observations are the contents. -/
theorem fields_of_observed {Q : Program} (hQ : StrProg Q) {R : Meta} (hE : StrEntries R Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32} {cs : List Nat}
    (hr : StringReady h) (hf : StrFields h a va coder data) (ho : Observed R Q h a cs) : cs = fieldUnits coder data := by
  obtain ⟨hlt, hlen, hl, hc⟩ := ho
  have hf' := observed_of_fields hQ hE hr hf
  obtain ⟨flt, flen, fl, fc⟩ := hf'
  have hlen_eq : cs.length = (fieldUnits coder data).length := by
    have := Runs.unique ((runsEntry_iff hE.length).1 hl) ((runsEntry_iff hE.length).1 fl)
    simp only [Outcome.returned.injEq, Option.some.injEq, Value.int.injEq] at this
    exact ofNat32_inj (by omega) (by omega) this.1
  apply List.ext_getElem hlen_eq
  intro i h1 h2
  have := Runs.unique ((runsEntry_iff hE.charAt).1 (hc i h1)) ((runsEntry_iff hE.charAt).1 (fc i h2))
  simp only [Outcome.returned.injEq, Option.some.injEq, Value.int.injEq] at this
  have a1 := hlt _ (List.getElem_mem h1)
  have a2 := flt _ (List.getElem_mem h2)
  exact ofNat32_inj (by omega) (by omega) this.1

/-- **The bridge**: for a string in its field form, in a heap in which the string classes are
    ready, what the model's decoder reads is what `length()` and `charAt(i)` say. -/
theorem strUnits_iff_observed {Q : Program} (hQ : StrProg Q) {R : Meta} (hE : StrEntries R Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32} {cs : List Nat}
    (hr : StringReady h) (hf : StrFields h a va coder data) : h.strUnits? a = some cs ↔ Observed R Q h a cs := by
  rw [strUnits_of_fields hf]
  constructor
  · intro he; cases he; exact observed_of_fields hQ hE hr hf
  · intro ho; rw [fields_of_observed hQ hE hr hf ho]

/-- **A specification stated through `length`/`charAt`**: two strings are observed to be the
    same — the same length, the same character at every index — exactly when their contents are
    the same.  Proved by going to the field form (`strUnits?`) and back. -/
theorem same_observations_iff {Q : Program} (hQ : StrProg Q) {R : Meta} (hE : StrEntries R Q) {h : Heap} {a b va vb : Nat} {ca cb : I32} {da db : Array I32}
    (hr : StringReady h) (hfa : StrFields h a va ca da) (hfb : StrFields h b vb cb db) :
    (∃ cs, Observed R Q h a cs ∧ Observed R Q h b cs) ↔ h.strUnits? a = h.strUnits? b := by
  constructor
  · rintro ⟨cs, ha, hb⟩
    rw [(strUnits_iff_observed hQ hE hr hfa).2 ha, (strUnits_iff_observed hQ hE hr hfb).2 hb]
  · intro he
    refine ⟨fieldUnits ca da, observed_of_fields hQ hE hr hfa, (strUnits_iff_observed hQ hE hr hfb).1 ?_⟩
    rw [← he, strUnits_of_fields hfa]

/-! ### `indexOf(int)` of a `LATIN1` string: a loop, with its invariant -/


/-- The first index `j` from `i` on, among the next `k`, whose element is `c`. -/
def scanFrom (data : Array I32) (c : I32) (i : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => bif decide (data.getD i 0#32 = c) then some i else scanFrom data c (i + 1) k

/-- What a search's result is as an `int`: the index, or -1. -/
def indexResult : Option Nat → I32
  | some j => BitVec.ofNat 32 j
  | none => -1#32

/-- **The loop** of `StringLatin1.indexOfChar` (blocks `b5`, `b8`, `b15`), by induction on what
    is left of it: from index `i`, with `k` indices to go up to `max`, it returns the first index
    whose byte is `c`, or -1.  (It calls nothing: it holds in any program.) -/
theorem indexOfChar_loop (Q : Program) {h : Heap} {va : Nat} {data : Array I32} (harr : h.get? va = some (.iarr .byte data))
    (hsmall : data.size < 2 ^ 31) (ch c : I32) (fromIndex : I32) :
    ∀ (k i : Nat), i + k ≤ data.size →
      AReaches Q (java_lang_StringLatin1.«indexOfChar».step Q)
        (.b5 (.addr va) ch fromIndex (BitVec.ofNat 32 (i + k)) c (BitVec.ofNat 32 i)) h
        (.returned (some (.int (indexResult (scanFrom data c i k)))) h) := by
  intro k
  induction k with
  | zero =>
    intro i hik
    have hle : BitVec.sle (BitVec.ofNat 32 (i + 0)) (BitVec.ofNat 32 i) = true := by simp [BitVec.sle_eq_decide]
    simp only [AReaches, java_lang_StringLatin1.«indexOfChar».step, java_lang_StringLatin1.«indexOfChar».step_b5, hle,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_StringLatin1.«indexOfChar».step, java_lang_StringLatin1.«indexOfChar».step_b17, scanFrom,
      indexResult]
    exact ARun.halt
  | succ k ih =>
    intro i hik
    have hlt : BitVec.sle (BitVec.ofNat 32 (i + (k + 1))) (BitVec.ofNat 32 i) = false := by
      simp [BitVec.sle_eq_decide, toInt_ofNat_small (show i + (k + 1) < 2 ^ 31 by omega),
        toInt_ofNat_small (show i < 2 ^ 31 by omega)]
      omega
    simp only [AReaches, java_lang_StringLatin1.«indexOfChar».step, java_lang_StringLatin1.«indexOfChar».step_b5, hlt,
      Bool.cond_false]
    refine ARun.jump ?_
    have hb : inBounds (BitVec.ofNat 32 i) data.size = true := by
      simp only [inBounds, BitVec.slt_eq_decide, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      have hz : (0#32 : I32).toInt = 0 := by decide
      constructor
      · rw [toInt_ofNat_small (by omega)]; omega
      · simp [BitVec.toNat_ofNat]; omega
    have hi : (BitVec.ofNat 32 i).toNat = i := by simp [BitVec.toNat_ofNat]; omega
    simp only [java_lang_StringLatin1.«indexOfChar».step, java_lang_StringLatin1.«indexOfChar».step_b8, Heap.withIArr, harr,
      isByteKind, Bool.cond_true, hb, hi]
    by_cases he : data.getD i 0#32 = c
    · simp only [he, decide_true, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [java_lang_StringLatin1.«indexOfChar».step, java_lang_StringLatin1.«indexOfChar».step_b13, scanFrom, he,
        decide_true, Bool.cond_true, indexResult]
      exact ARun.halt
    · have hd : decide (data.getD i 0#32 = c) = false := decide_eq_false he
      simp only [hd, Bool.not_false, Bool.cond_true]
      refine ARun.jump ?_
      simp only [java_lang_StringLatin1.«indexOfChar».step, java_lang_StringLatin1.«indexOfChar».step_b15]
      have h1 : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
      have h2 : BitVec.ofNat 32 (i + (k + 1)) = BitVec.ofNat 32 (i + 1 + k) := by congr 1; omega
      rw [h1, h2]
      have := ih (i + 1) (by omega)
      rw [show scanFrom data c i (k + 1) = scanFrom data c (i + 1) k by simp only [scanFrom, hd, Bool.cond_false]]
      exact ARun.jump this

/-- `StringLatin1.indexOfChar(value, ch, from, max)` for `from ≤ max ≤ value.length`. -/
theorem indexOfChar_calls {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (ch : I32) (i max : Nat)
    (him : i ≤ max) (hmax : max ≤ data.size) :
    Calls Q 2318 java_lang_StringLatin1.«indexOfChar».id
      [.ref (.addr va), .int ch, .int (BitVec.ofNat 32 i), .int (BitVec.ofNat 32 max)] h
      (.returned (some (.int (indexResult (scanFrom data (BitVec.signExtend 32 (BitVec.setWidth 8 ch)) i (max - i))))) h) := by
  rw [java_lang_StringLatin1.«indexOfChar».calls_iff_of Q (.addr va) ch _ _ h (glue hQ.latin1IndexOfChar hQ.stringLatin1 hr.latin1)]
  simp only [AReaches, java_lang_StringLatin1.«indexOfChar».step, java_lang_StringLatin1.«indexOfChar».step_b0]
  refine ARun.jump ?_
  have := indexOfChar_loop Q harr hsmall ch (BitVec.signExtend 32 (BitVec.setWidth 8 ch)) (BitVec.ofNat 32 i) (max - i) i
    (by omega)
  rw [show i + (max - i) = max by omega] at this
  exact this

/-- `StringLatin1.canEncode(int)`: 1 for 0 to 255, 0 otherwise. -/
theorem canEncode_calls {Q : Program} (hQ : StrProg Q) {h : Heap} (hr : StringReady h) (ch : I32) :
    Calls Q 2318 java_lang_StringLatin1.«canEncode_I_Z».id [.int ch] h
      (.returned (some (.int (bif !ch.slt 0#32 && !BitVec.slt 255#32 ch then 1#32 else 0#32))) h) := by
  rw [java_lang_StringLatin1.«canEncode_I_Z».calls_iff_of Q ch h (glue hQ.latin1CanEncode hQ.stringLatin1 hr.latin1)]
  simp only [AReaches, java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b0]
  cases h1 : ch.slt 0#32
  · simp only [Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b2]
    cases h2 : BitVec.slt 255#32 ch
    · simp only [Bool.cond_false]
      refine ARun.jump ?_
      simp only [java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b5]
      refine ARun.jump ?_
      simp only [java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b8]
      exact ARun.halt
    · simp only [Bool.cond_true]
      refine ARun.jump ?_
      simp only [java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b7]
      refine ARun.jump ?_
      simp only [java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b8]
      exact ARun.halt
  · simp only [Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b7]
    refine ARun.jump ?_
    simp only [java_lang_StringLatin1.«canEncode_I_Z».step, java_lang_StringLatin1.«canEncode_I_Z».step_b8]
    exact ARun.halt


/-- `StringLatin1.indexOf(value, ch, from, to)`: -1 for a character that is no byte; otherwise the
    first index from `from` below `to` whose byte is it, or -1. -/
theorem latin1_indexOf_calls {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (ch : I32) (i max : Nat)
    (him : i ≤ max) (hmax : max ≤ data.size) :
    Calls Q 2318 java_lang_StringLatin1.«indexOf_ABIII_I».id
      [.ref (.addr va), .int ch, .int (BitVec.ofNat 32 i), .int (BitVec.ofNat 32 max)] h
      (.returned (some (.int (bif !ch.slt 0#32 && !BitVec.slt 255#32 ch then
        indexResult (scanFrom data (BitVec.signExtend 32 (BitVec.setWidth 8 ch)) i (max - i)) else -1#32))) h) := by
  rw [java_lang_StringLatin1.«indexOf_ABIII_I».calls_iff_of Q (.addr va) ch _ _ h (glue hQ.latin1IndexOf hQ.stringLatin1 hr.latin1)]
  simp only [AReaches, java_lang_StringLatin1.«indexOf_ABIII_I».step, java_lang_StringLatin1.«indexOf_ABIII_I».step_b0]
  refine ARun.callRet (canEncode_calls hQ hr ch) rfl ?_
  cases hc : (!ch.slt 0#32 && !BitVec.slt 255#32 ch)
  · simp
    refine ARun.jump ?_
    simp only [java_lang_StringLatin1.«indexOf_ABIII_I».step, java_lang_StringLatin1.«indexOf_ABIII_I».step_b3]
    exact ARun.halt
  · simp
    refine ARun.jump ?_
    simp only [java_lang_StringLatin1.«indexOf_ABIII_I».step, java_lang_StringLatin1.«indexOf_ABIII_I».step_b5]
    exact ARun.callRet (indexOfChar_calls hQ hr harr hsmall ch i max him hmax) rfl ARun.halt

/-- `indexOf(ch)` of a `LATIN1` string: the first index whose byte is `ch`, or -1. -/
theorem indexOf_latin1 {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data) (ch : I32) :
    Runs Q (.invoke (.virtual java_lang_String.«indexOf_I_I».id) [.ref (.addr a), .int ch] h)
      (.returned (some (.int (bif !ch.slt 0#32 && !BitVec.slt 255#32 ch then
        indexResult (scanFrom data (BitVec.signExtend 32 (BitVec.setWidth 8 ch)) 0 data.size) else -1#32))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj hQ.indexOfSel hQ.indexOf rfl
    ((java_lang_String.«indexOf_I_I».correct Q _ ch h _).2 ?_)
  simp only [AReaches, java_lang_String.«indexOf_I_I».step, java_lang_String.«indexOf_I_I».step_b0]
  refine ARun.callRet (isLatin1_runs hQ hr hf) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_String.«indexOf_I_I».step, java_lang_String.«indexOf_I_I».step_b3, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr]
  have := latin1_indexOf_calls hQ hr hf.arr hf.small ch 0 data.size (Nat.zero_le _) (Nat.le_refl _)
  rw [show BitVec.ofNat 32 0 = 0#32 by rfl, Nat.sub_zero] at this
  refine ARun.callRet this rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_String.«indexOf_I_I».step, java_lang_String.«indexOf_I_I».step_b22]
  exact ARun.halt

/-- The bytes of the array are bytes: each is the sign extension of its low eight bits (what
    `bastore` and the JDK's own strings store). -/
def ByteVals (data : Array I32) : Prop := ∀ x ∈ data.toList, BitVec.signExtend 32 (BitVec.setWidth 8 x) = x

theorem setWidth_signExtend8 : ∀ y : BitVec 8, BitVec.setWidth 8 (BitVec.signExtend 32 y) = y := by decide

theorem byte_eq_iff {x ch : I32} (hx : BitVec.signExtend 32 (BitVec.setWidth 8 x) = x) (h0 : ch.slt 0#32 = false)
    (h255 : BitVec.slt 255#32 ch = false) :
    x = BitVec.signExtend 32 (BitVec.setWidth 8 ch) ↔ x.toNat % 256 = ch.toNat := by
  have hch : ch.toNat < 256 := by
    simp [BitVec.slt_eq_decide] at h0 h255
    have := toInt_eq_toNat ch (by omega)
    omega
  constructor
  · intro he
    have := congrArg (fun y : I32 => (BitVec.setWidth 8 y).toNat) he
    simp only [setWidth_signExtend8] at this
    simp [BitVec.toNat_setWidth] at this
    omega
  · intro he
    rw [← hx]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
    omega

/-- The search on the bytes is the search on the characters of the field form. -/
theorem scanFrom_eq_findIdx (data : Array I32) (hb : ByteVals data) (ch : I32) (h0 : ch.slt 0#32 = false)
    (h255 : BitVec.slt 255#32 ch = false) : ∀ (k i : Nat), i + k = data.size →
    scanFrom data (BitVec.signExtend 32 (BitVec.setWidth 8 ch)) i k =
      (((data.toList.drop i).map fun b => b.toNat % 256).findIdx? (· = ch.toNat)).map (· + i) := by
  intro k
  induction k with
  | zero => intro i hk; simp [scanFrom, show data.toList.drop i = [] by simp; omega]
  | succ k ih =>
    intro i hk
    have hi : i < data.size := by omega
    have hdrop : data.toList.drop i = data[i] :: data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
    have hx := hb data[i] (by simp)
    have hiff := byte_eq_iff hx h0 h255
    simp only [scanFrom, hdrop, List.map_cons]
    rw [List.findIdx?_cons]
    have hg : data.getD i 0#32 = data[i] := by simp [Array.getD, hi]
    rw [hg]
    by_cases he : data[i].toNat % 256 = ch.toNat
    · have hdec : decide (data[i] = BitVec.signExtend 32 (BitVec.setWidth 8 ch)) = true := decide_eq_true (hiff.2 he)
      simp only [hdec, Bool.cond_true]
      simp [he]
    · have hdec : decide (data[i] = BitVec.signExtend 32 (BitVec.setWidth 8 ch)) = false :=
        decide_eq_false (fun e => he (hiff.1 e))
      simp only [hdec, Bool.cond_false]
      rw [ih (i + 1) (by omega)]
      simp only [he, decide_false, List.map_drop]
      simp only [Bool.false_eq_true, ite_false, Option.map_map, Function.comp_def]
      congr 1
      funext x
      omega

/-- **`indexOf(ch)` of a `LATIN1` string**, on its characters: the index of the first occurrence
    of `ch` in the field form, or -1 (also for a `ch` that is no character of the string's
    encoding). -/
theorem indexOf_latin1_units {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 0#32 data) (hb : ByteVals data) (ch : I32) :
    Runs Q (.invoke (.virtual java_lang_String.«indexOf_I_I».id) [.ref (.addr a), .int ch] h)
      (.returned (some (.int (bif !ch.slt 0#32 && !BitVec.slt 255#32 ch then
        indexResult ((fieldUnits 0#32 data).findIdx? (· = ch.toNat)) else -1#32))) h) := by
  have := indexOf_latin1 hQ hr hf ch
  cases h0 : ch.slt 0#32 <;> cases h255 : BitVec.slt 255#32 ch <;> simp only [h0, h255] at this ⊢ <;> try exact this
  rw [scanFrom_eq_findIdx data hb ch h0 h255 data.size 0 (by omega)] at this
  simp only [fieldUnits, decide_true, Bool.cond_true]
  simpa using this

/-! ### `indexOf(int)` of a `UTF16` string, and of either -/


/-- The first index `j` from `i` on, among the next `k`, whose `UTF16` character is `ch`. -/
def scanFrom16 (data : Array I32) (ch : I32) (i : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => bif decide (BitVec.ofNat 32 (utf16At data i) = ch) then some i else scanFrom16 data ch (i + 1) k

/-- **The loop** of `StringUTF16.indexOfChar` (blocks `b2`, `b5`, `b12`). -/
theorem indexOfChar16_loop {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (ch fromIndex : I32) :
    ∀ (k i : Nat), i + k ≤ data.size / 2 →
      AReaches Q (java_lang_StringUTF16.«indexOfChar».step Q)
        (.b2 (.addr va) ch fromIndex (BitVec.ofNat 32 (i + k)) (BitVec.ofNat 32 i)) h
        (.returned (some (.int (indexResult (scanFrom16 data ch i k)))) h) := by
  intro k
  induction k with
  | zero =>
    intro i hik
    have hle : BitVec.sle (BitVec.ofNat 32 (i + 0)) (BitVec.ofNat 32 i) = true := by simp [BitVec.sle_eq_decide]
    simp only [AReaches, java_lang_StringUTF16.«indexOfChar».step, java_lang_StringUTF16.«indexOfChar».step_b2, hle,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_StringUTF16.«indexOfChar».step, java_lang_StringUTF16.«indexOfChar».step_b14, scanFrom16,
      indexResult]
    exact ARun.halt
  | succ k ih =>
    intro i hik
    have hlt : BitVec.sle (BitVec.ofNat 32 (i + (k + 1))) (BitVec.ofNat 32 i) = false := by
      simp [BitVec.sle_eq_decide, toInt_ofNat_small (show i + (k + 1) < 2 ^ 31 by omega),
        toInt_ofNat_small (show i < 2 ^ 31 by omega)]
      omega
    simp only [AReaches, java_lang_StringUTF16.«indexOfChar».step, java_lang_StringUTF16.«indexOfChar».step_b2, hlt,
      Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_StringUTF16.«indexOfChar».step, java_lang_StringUTF16.«indexOfChar».step_b5]
    have hi : (BitVec.ofNat 32 i).toNat = i := by simp [BitVec.toNat_ofNat]; omega
    have hi0 : 0 ≤ (BitVec.ofNat 32 i).toInt := by rw [toInt_ofNat_small (by omega)]; omega
    have hg := utf16_getChar hQ hr harr hsmall (BitVec.ofNat 32 i) hi0 (by rw [hi]; omega)
    rw [hi] at hg
    refine ARun.callRet hg rfl ?_
    by_cases he : BitVec.ofNat 32 (utf16At data i) = ch
    · simp only [he, decide_true, Bool.not_true, Bool.cond_false]
      refine ARun.jump ?_
      simp only [java_lang_StringUTF16.«indexOfChar».step, java_lang_StringUTF16.«indexOfChar».step_b10, scanFrom16, he,
        decide_true, Bool.cond_true, indexResult]
      exact ARun.halt
    · have hd : decide (BitVec.ofNat 32 (utf16At data i) = ch) = false := decide_eq_false he
      simp only [hd, Bool.not_false, Bool.cond_true]
      refine ARun.jump ?_
      simp only [java_lang_StringUTF16.«indexOfChar».step, java_lang_StringUTF16.«indexOfChar».step_b12]
      have h1 : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
      have h2 : BitVec.ofNat 32 (i + (k + 1)) = BitVec.ofNat 32 (i + 1 + k) := by congr 1; omega
      rw [h1, h2]
      rw [show scanFrom16 data ch i (k + 1) = scanFrom16 data ch (i + 1) k by simp only [scanFrom16, hd, Bool.cond_false]]
      exact ARun.jump (ih (i + 1) (by omega))

/-- `StringUTF16.indexOf(value, ch, from, to)` for a `ch` below 65536 (or negative). -/
theorem utf16_indexOf_calls {Q : Program} (hQ : StrProg Q) {h : Heap} {va : Nat} {data : Array I32} (hr : StringReady h)
    (harr : h.get? va = some (.iarr .byte data)) (hsmall : data.size < 2 ^ 31) (ch : I32) (hch : BitVec.sle 65536#32 ch = false)
    (i max : Nat) (him : i ≤ max) (hmax : max ≤ data.size / 2) :
    Calls Q 2320 java_lang_StringUTF16.«indexOf_ABIII_I».id
      [.ref (.addr va), .int ch, .int (BitVec.ofNat 32 i), .int (BitVec.ofNat 32 max)] h
      (.returned (some (.int (indexResult (scanFrom16 data ch i (max - i))))) h) := by
  rw [java_lang_StringUTF16.«indexOf_ABIII_I».calls_iff_of Q (.addr va) ch _ _ h (glue hQ.utf16IndexOf hQ.stringUTF16 hr.started2320)]
  simp only [AReaches, java_lang_StringUTF16.«indexOf_ABIII_I».step, java_lang_StringUTF16.«indexOf_ABIII_I».step_b0, hch,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_StringUTF16.«indexOf_ABIII_I».step, java_lang_StringUTF16.«indexOf_ABIII_I».step_b3]
  have hc : Calls Q 2320 java_lang_StringUTF16.«indexOfChar».id
      [.ref (.addr va), .int ch, .int (BitVec.ofNat 32 i), .int (BitVec.ofNat 32 max)] h
      (.returned (some (.int (indexResult (scanFrom16 data ch i (max - i))))) h) := by
    rw [java_lang_StringUTF16.«indexOfChar».calls_iff_of Q (.addr va) ch _ _ h (glue hQ.utf16IndexOfChar hQ.stringUTF16 hr.started2320)]
    simp only [AReaches, java_lang_StringUTF16.«indexOfChar».step, java_lang_StringUTF16.«indexOfChar».step_b0]
    refine ARun.jump ?_
    have := indexOfChar16_loop hQ hr harr hsmall ch (BitVec.ofNat 32 i) (max - i) i (by omega)
    rw [show i + (max - i) = max by omega] at this
    exact this
  exact ARun.callRet hc rfl ARun.halt

/-- `indexOf(ch)` of a `UTF16` string, for a `ch` below 65536 (or negative). -/
theorem indexOf_utf16 {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va 1#32 data) (ch : I32) (hch : BitVec.sle 65536#32 ch = false) :
    Runs Q (.invoke (.virtual java_lang_String.«indexOf_I_I».id) [.ref (.addr a), .int ch] h)
      (.returned (some (.int (indexResult (scanFrom16 data ch 0 (data.size / 2))))) h) := by
  obtain ⟨fs, hobj, h0, h1⟩ := hf.obj
  refine runs_virtual_of_select hobj hQ.indexOfSel hQ.indexOf rfl
    ((java_lang_String.«indexOf_I_I».correct Q _ ch h _).2 ?_)
  simp only [AReaches, java_lang_String.«indexOf_I_I».step, java_lang_String.«indexOf_I_I».step_b0]
  refine ARun.callRet (isLatin1_runs hQ hr hf) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_String.«indexOf_I_I».step, java_lang_String.«indexOf_I_I».step_b12, Heap.withField, Heap.withObj,
    hobj, h0, RetTy.proj, Heap.withArrLen, hf.arr, half_size hf.small]
  have := utf16_indexOf_calls hQ hr hf.arr hf.small ch hch 0 (data.size / 2) (Nat.zero_le _) (Nat.le_refl _)
  rw [show BitVec.ofNat 32 0 = 0#32 by rfl, Nat.sub_zero] at this
  refine ARun.callRet this rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_String.«indexOf_I_I».step, java_lang_String.«indexOf_I_I».step_b22]
  exact ARun.halt

theorem utf16At_eq_pairUnits (data : Array I32) (j : Nat) (hj : 2 * j + 1 < data.size) :
    (fieldUnits 1#32 data)[j]? = some (utf16At data j) := by
  have hl : j < (fieldUnits 1#32 data).length := by
    rw [fieldUnits_length (Or.inr rfl)]; simp; omega
  have := fieldUnits_getElem (coder := 1#32) (data := data) (Or.inr rfl) j hl
  simpa using this

theorem ofNat_eq_iff_small {u : Nat} {ch : I32} (hu : u < 65536) (hch : BitVec.sle 65536#32 ch = false) :
    BitVec.ofNat 32 u = ch ↔ u = ch.toNat := by
  constructor
  · intro he; rw [← he]; simp [BitVec.toNat_ofNat]; omega
  · intro he; rw [he]; simp

/-- The search over the `UTF16` characters is the search on the characters of the field form. -/
theorem scanFrom16_eq_findIdx (data : Array I32) (ch : I32) (hch : BitVec.sle 65536#32 ch = false) :
    ∀ (k i : Nat), i + k = data.size / 2 →
    scanFrom16 data ch i k = (((fieldUnits 1#32 data).drop i).findIdx? (· = ch.toNat)).map (· + i) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    have : (fieldUnits 1#32 data).drop i = [] := by
      rw [List.drop_eq_nil_iff, fieldUnits_length (Or.inr rfl)]; simp; omega
    simp [scanFrom16, this]
  | succ k ih =>
    intro i hk
    have hj : 2 * i + 1 < data.size := by omega
    have hu := utf16At_eq_pairUnits data i hj
    have hl : i < (fieldUnits 1#32 data).length := by
      rw [fieldUnits_length (Or.inr rfl)]; simp; omega
    have hdrop : (fieldUnits 1#32 data).drop i = utf16At data i :: (fieldUnits 1#32 data).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hl]
      rw [List.getElem?_eq_getElem hl] at hu
      rw [Option.some.inj hu]
    have hiff := ofNat_eq_iff_small (utf16At_lt data i) hch
    simp only [scanFrom16, hdrop]
    rw [List.findIdx?_cons]
    by_cases he : utf16At data i = ch.toNat
    · have hdec : decide (BitVec.ofNat 32 (utf16At data i) = ch) = true := decide_eq_true (hiff.2 he)
      simp only [hdec, Bool.cond_true]
      simp [he]
    · have hdec : decide (BitVec.ofNat 32 (utf16At data i) = ch) = false := decide_eq_false (fun e => he (hiff.1 e))
      simp only [hdec, Bool.cond_false]
      rw [ih (i + 1) (by omega)]
      simp only [he, decide_false, Bool.false_eq_true, ite_false, Option.map_map, Function.comp_def]
      congr 1
      funext x
      omega

/-- **`indexOf(ch)`, on the characters of either encoding**, for a `ch` below 65536 (or
    negative: no character is): the index of the first occurrence of `ch`, or -1. -/
theorem indexOf_units {Q : Program} (hQ : StrProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hr : StringReady h) (hf : StrFields h a va coder data) (hb : ByteVals data) (ch : I32)
    (hch : BitVec.sle 65536#32 ch = false) :
    Runs Q (.invoke (.virtual java_lang_String.«indexOf_I_I».id) [.ref (.addr a), .int ch] h)
      (.returned (some (.int (indexResult ((fieldUnits coder data).findIdx? (· = ch.toNat))))) h) := by
  rcases hf.coder01 with rfl | rfl
  · have := indexOf_latin1_units hQ hr hf hb ch
    cases hc : (!ch.slt 0#32 && !BitVec.slt 255#32 ch)
    · -- no character of a LATIN1 string is `ch`
      simp only [hc, Bool.cond_false] at this
      have hnone : (fieldUnits 0#32 data).findIdx? (· = ch.toNat) = none := by
        rw [List.findIdx?_eq_none_iff]
        intro x hx
        have hx256 : x < 256 := by
          have := fieldUnits_lt (coder := 0#32) (data := data) (Or.inl rfl) x hx
          simp only [fieldUnits, decide_true, Bool.cond_true, List.mem_map] at hx
          obtain ⟨b, -, rfl⟩ := hx
          exact Nat.mod_lt _ (by decide)
        have : ¬ (ch.toNat < 256) := by
          intro hl
          have hn : 0 ≤ ch.toInt := by
            have := BitVec.toInt_eq_toNat_of_lt (x := ch) (by omega); omega
          simp [BitVec.slt_eq_decide] at hc
          have := BitVec.toInt_eq_toNat_of_lt (x := ch) (by omega)
          omega
        simp; omega
      rw [hnone]
      simpa [indexResult] using this
    · simpa [hc] using this
  · have := indexOf_utf16 hQ hr hf ch hch
    rw [scanFrom16_eq_findIdx data ch hch (data.size / 2) 0 (by omega)] at this
    simpa using this

end Specs.JDKString
