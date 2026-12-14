/-
  Specs/HttpNum.lean — `Long.toString()` and `Integer.toString()` of a number of three digits, and
  the boxes `Long.valueOf` and `Integer.valueOf` make (issue #16: "Header size too big: %s > %s").

  NOT trusted.  `Long.toString(v)` asks `DecimalDigits.stringSize(v)` for the number of digits,
  writes them into a new byte array with `DecimalDigits.uncheckedGetCharsLatin1`, two at a time
  from the table `DecimalDigits.DIGITS`, each byte through `Unsafe.putByte`, and makes a `LATIN1`
  string of the array.
-/
import Specs.HttpNFE
import GenHttp.Facts.jdk_internal_util_DecimalDigits
import GenHttp.Facts.java_lang_Long
import GenHttp.Facts.java_lang_Integer
import GenHttp.Facts.java_lang_Number

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.HttpNum

open JVM SpecLib Specs.JDKString Specs.HttpStatusLine Specs.PipeIO Specs.JDKBuffer Specs.HttpHeadOne
  Specs.HttpFormat Specs.HttpProto Specs.HttpNull Specs.JDKSubstring Specs.HttpNFE Specs.HttpHeaderMap

/-! ### `Unsafe.putByte` on a byte array -/

/-- The model's `Unsafe.putByte`, by kernel evaluation: `unsafePut` of a byte. -/
theorem nativeCall_putByte (env : Env) (R : Meta) (P : ClassTable) (h : Heap) (u : Ref) (a : Nat) (off : I64) (v : I32) :
    nativeCall env R P "jdk/internal/misc/Unsafe.putByte:(Ljava/lang/Object;JB)V" [.ref u, .ref (.addr a), .long off, .int v] h =
    NativeResult.keepDone (match (match unsafePut R P h .byte (.addr a) off (.int v) with
        | .ok h' => some (NativeResult.ret none h')
        | .error e => some e) with
     | some r => r
     | none => .fail (.unsupported ("native method " ++ "jdk/internal/misc/Unsafe.putByte:(Ljava/lang/Object;JB)V"))) h := by
  kernel_rfl

theorem sx_small : ∀ k : Fin 128, (BitVec.setWidth 8 (BitVec.ofNat 32 k.val)).signExtend 32 = BitVec.ofNat 32 k.val := by
  decide

theorem unsafePut_byte (R : Meta) (P : ClassTable) {h : Heap} {a : Nat} {d : Array I32} (ha : h.get? a = some (.iarr .byte d))
    (i : Nat) (hi : i < d.size) (hd : d.size < 2 ^ 31) (c : Nat) (hc : c < 128) :
    unsafePut R P h .byte (.addr a) (BitVec.ofNat 64 (16 + i)) (.int (BitVec.ofNat 32 c)) =
      .ok (h.put a (.iarr .byte (d.setIfInBounds i (BitVec.ofNat 32 c)))) := by
  have h1 : (BitVec.ofNat 64 (16 + i)).toNat = 16 + i := by simp [BitVec.toNat_ofNat]; omega
  have h2 : (BitVec.ofNat 32 c).toNat = c := by simp [BitVec.toNat_ofNat]; omega
  simp [unsafePut, ha, h1, h2, unsafeBase, UKind.toBits, HeapObj.writeLE, HeapObj.setByte?, ElemKind.bytes, UKind.bytes]
  rw [if_neg (by omega), Array.getElem?_eq_getElem hi]
  simp only [Nat.mod_one, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mod_mod, Nat.sub_self, Nat.zero_add,
    Nat.mod_eq_of_lt (show c < 256 by omega)]
  have e2 : storeNorm ElemKind.byte (BitVec.ofNat 32 c) = BitVec.ofNat 32 c := by
    simp only [storeNorm]; exact sx_small ⟨c, hc⟩
  rw [e2]

/-- **`unsafe.putByte(buf, 16 + i, c)`** (virtual, native) of a character below 128 into element
    `i` of a byte array. -/
theorem putByte_runs (env : Env) {h : Heap} {u a : Nat} {ufs : Array Value} {d : Array I32}
    (hu : h.get? u = some (.obj 5419 ufs)) (ha : h.get? a = some (.iarr .byte d)) (i : Nat) (hi : i < d.size)
    (hd : d.size < 2 ^ 31) (c : Nat) (hc : c < 128) :
    Runs (GenHttp.Prog env) (.invoke (.virtual 28985) [.ref (.addr u), .ref (.addr a), .long (BitVec.ofNat 64 (16 + i)),
        .int (BitVec.ofNat 32 c)] h)
      (.returned none (h.put a (.iarr .byte (d.setIfInBounds i (BitVec.ofNat 32 c))))) := by
  refine ⟨1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, Heap.dispatchClass, hu, selectFor, thenOk,
    show (GenHttp.Prog env).select 5419 28985 = some 28985 by kernel_rfl]
  rw [show (GenHttp.Prog env).methods 28985 = some GenHttp.jdk_internal_misc_Unsafe.«putByte_Ljava_lang_ObjectJB_V».method by kernel_rfl]
  simp only [GenHttp.jdk_internal_misc_Unsafe.«putByte_Ljava_lang_ObjectJB_V».method, Bool.cond_true]
  rw [show (GenHttp.Prog env).native = nativeCall env GenHttp.refl from rfl, nativeCall_putByte,
    unsafePut_byte _ _ ha i hi hd c hc]
  simp [NativeResult.keepDone]
  rfl

/-! ### `DecimalDigits`: writing digits -/

/-- `DecimalDigits` and `Unsafe` initialised with the JDK's values: `UNSAFE` (static 0) the
    `Unsafe` object, `DIGITS` (static 1) the table of pairs — entry `k` below 100 holds the
    character of `k / 10` in its low byte and that of `k % 10` in its high byte —, assertions
    off (static 2), and `ARRAY_BYTE_BASE_OFFSET` (`Unsafe`'s static 3) the model's 16. -/
structure NumReady (h : Heap) : Prop where
  dd : h.started 5457 = true
  un : h.started 5419 = true
  st : ∃ (vs : Array Value) (u : Nat) (ufs : Array Value) (dg : Nat) (D : Array I32) (x : I32) (us : Array Value),
    h.staticsOf? 5457 = some vs ∧ vs[0]? = some (.ref (.addr u)) ∧ h.get? u = some (.obj 5419 ufs) ∧
    vs[1]? = some (.ref (.addr dg)) ∧ h.get? dg = some (.iarr .short D) ∧ 128 ≤ D.size ∧ D.size < 2 ^ 31 ∧
    (∀ k < 100, D.getD k 0#32 = BitVec.ofNat 32 ((48 + k / 10) + 256 * (48 + k % 10))) ∧
    vs[2]? = some (.int x) ∧ x ≠ 0#32 ∧ h.staticsOf? 5419 = some us ∧ us[3]? = some (.long 16#64)

theorem NumReady.keep {h H : Heap} (hN : NumReady h) (g : Grown h H) : NumReady H := by
  obtain ⟨vs, u, ufs, dg, D, x, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hN.st
  have hs : ∀ c, H.staticsOf? c = h.staticsOf? c := fun c => by simp [Heap.staticsOf?, g.statics]
  refine ⟨by rw [started_of g.statics g.done]; exact hN.dd, by rw [started_of g.statics g.done]; exact hN.un,
    vs, u, ufs, dg, D, x, us, by rw [hs]; exact h1, h2, by rw [g.below u (get?_lt h3)]; exact h3, h4,
    by rw [g.below dg (get?_lt h5)]; exact h5, h6, h7, h8, h9, h10, by rw [hs]; exact h11, h12⟩

/-- `NumReady` after a byte array was written. -/
theorem NumReady.putBytes {h : Heap} (hN : NumReady h) {a : Nat} {d : Array I32} (ha : h.get? a = some (.iarr .byte d))
    (d' : Array I32) : NumReady (h.put a (.iarr .byte d')) := by
  obtain ⟨vs, u, ufs, dg, D, x, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hN.st
  have nua : u ≠ a := by intro e; rw [e, ha] at h3; cases h3
  have nda : dg ≠ a := by intro e; rw [e, ha] at h5; cases h5
  exact ⟨hN.dd, hN.un, vs, u, ufs, dg, D, x, us, h1, h2, by rw [get?_put_ne nua]; exact h3, h4,
    by rw [get?_put_ne nda]; exact h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem pair_facts : ∀ k : Fin 100,
    (BitVec.ofNat 32 ((48 + k.val / 10) + 256 * (48 + k.val % 10)) &&& 255#32) = BitVec.ofNat 32 (48 + k.val / 10) ∧
    BitVec.sshiftRight (BitVec.ofNat 32 ((48 + k.val / 10) + 256 * (48 + k.val % 10))) (BitVec.toNat (8#32 &&& 31#32)) =
      BitVec.ofNat 32 (48 + k.val % 10) ∧
    (BitVec.ofNat 32 k.val &&& 127#32) = BitVec.ofNat 32 k.val := by
  decide

theorem off_facts (i : Nat) (hi : i < 2 ^ 31) :
    16#64 + BitVec.signExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 (16 + i) := by
  have hm : (BitVec.ofNat 32 i).msb = false := by
    simp [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

/-- **`DecimalDigits.uncheckedPutCharLatin1(buf, i, c)`** of a character below 128: element `i`
    of the byte array is `c`. -/
theorem putChar_calls (env : Env) {h : Heap} (hN : NumReady h) {a : Nat} {d : Array I32}
    (ha : h.get? a = some (.iarr .byte d)) (hd : d.size < 2 ^ 31) (i : Nat) (hi : i < d.size) (c : Nat) (hc : c < 128) :
    Calls (GenHttp.Prog env) 5457 GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutCharLatin1».id
      [.ref (.addr a), .int (BitVec.ofNat 32 i), .int (BitVec.ofNat 32 c)] h
      (.returned none (h.put a (.iarr .byte (d.setIfInBounds i (BitVec.ofNat 32 c))))) := by
  obtain ⟨vs, u, ufs, dg, D, x, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hN.st
  rw [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutCharLatin1».calls_iff env _ _ _ h hN.dd]
  simp only [AReaches, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutCharLatin1».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutCharLatin1».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hN.dd) ?_
  simp only [Heap.withStatic, Heap.withStatics, h1, h9, RetTy.proj, decide_eq_false h10, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutCharLatin1».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutCharLatin1».step_b12]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hN.dd) ?_
  simp only [Heap.withStatic, Heap.withStatics, h1, h2, RetTy.proj]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hN.un) ?_
  simp only [Heap.withStatic, Heap.withStatics, h11, h12, RetTy.proj, off_facts i (by omega), sx_small ⟨c, hc⟩]
  refine ARun.callRet (putByte_runs env h3 ha i hi hd c hc) rfl ?_
  exact ARun.halt

/-- **`DecimalDigits.uncheckedPutPairLatin1(buf, i, k)`** of `k` below 100: elements `i` and
    `i + 1` of the byte array are the characters of `k / 10` and `k % 10`. -/
theorem putPair_calls (env : Env) {h : Heap} (hN : NumReady h) {a : Nat} {d : Array I32}
    (ha : h.get? a = some (.iarr .byte d)) (hd : d.size < 2 ^ 31) (i : Nat) (hi : i + 1 < d.size) (k : Nat) (hk : k < 100) :
    Calls (GenHttp.Prog env) 5457 GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutPairLatin1».id
      [.ref (.addr a), .int (BitVec.ofNat 32 i), .int (BitVec.ofNat 32 k)] h
      (.returned none (h.put a (.iarr .byte ((d.setIfInBounds i (BitVec.ofNat 32 (48 + k / 10))).setIfInBounds (i + 1)
        (BitVec.ofNat 32 (48 + k % 10)))))) := by
  obtain ⟨vs, u, ufs, dg, D, x, us, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hN.st
  obtain ⟨f1, f2, f3⟩ := pair_facts ⟨k, hk⟩
  have hb : inBounds (BitVec.ofNat 32 k) D.size = true := by
    simp only [inBounds, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, BitVec.toNat_ofNat]
    refine ⟨?_, by omega⟩
    simp only [BitVec.slt, toInt_ofNat_small (show k < 2 ^ 31 by omega)]; simp
  have hkn : (BitVec.ofNat 32 k).toNat = k := by simp [BitVec.toNat_ofNat]; omega
  rw [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutPairLatin1».calls_iff env _ _ _ h hN.dd]
  simp only [AReaches, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutPairLatin1».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedPutPairLatin1».step_b0]
  refine ARun.initOk (init_of ⟨_, rfl⟩ hN.dd) ?_
  simp only [Heap.withStatic, Heap.withStatics, h1, h4, RetTy.proj, Heap.withIArr, h5, isShortKind, Bool.cond_true, f3,
    hb, hkn, h8 k hk, f1, f2]
  refine ARun.callRet (putChar_calls env hN ha hd i (by omega) _ (by omega)) rfl ?_
  have ha' : (h.put a (.iarr .byte (d.setIfInBounds i (BitVec.ofNat 32 (48 + k / 10))))).get? a =
      some (.iarr .byte (d.setIfInBounds i (BitVec.ofNat 32 (48 + k / 10)))) := get?_put_self (get?_lt ha)
  have hN' := hN.putBytes (a := a) ha (d.setIfInBounds i (BitVec.ofNat 32 (48 + k / 10)))
  rw [Specs.JDKBuffer.ofNat_add]
  refine ARun.callRet (putChar_calls env hN' ha' (by simpa using hd) (i + 1) (by simpa using hi) _ (by omega)) rfl ?_
  rw [Specs.HttpHeadersOf.put_put]
  exact ARun.halt

/-! ### A number of three digits -/

/-- The facts about a number `v` of three digits the proofs need, for each of the 900. -/
theorem num3_facts : ∀ k : Fin 900,
    lcmpVal (BitVec.ofNat 64 (100 + k.val)) 0#64 = 1#32 ∧
    lcmpVal (-(BitVec.ofNat 64 (100 + k.val))) (-10#64) = 4294967295#32 ∧
    BitVec.sle (lcmpVal (-(BitVec.ofNat 64 (100 + k.val))) (-100#64)) 0#32 = true ∧
    lcmpVal (-(BitVec.ofNat 64 (100 + k.val))) (-1000#64) = 1#32 ∧
    lcmpVal (-(BitVec.ofNat 64 (100 + k.val))) (-2147483648#64) = 1#32 ∧
    BitVec.setWidth 32 (-(BitVec.ofNat 64 (100 + k.val))) = -(BitVec.ofNat 32 (100 + k.val)) ∧
    BitVec.slt (-100#32) (-(BitVec.ofNat 32 (100 + k.val))) = false ∧
    BitVec.sdiv (-(BitVec.ofNat 32 (100 + k.val))) 100#32 = -(BitVec.ofNat 32 ((100 + k.val) / 100)) ∧
    (-(BitVec.ofNat 32 ((100 + k.val) / 100))) * 100#32 - -(BitVec.ofNat 32 (100 + k.val)) =
      BitVec.ofNat 32 ((100 + k.val) % 100) ∧
    BitVec.slt (-100#32) (-(BitVec.ofNat 32 ((100 + k.val) / 100))) = true ∧
    BitVec.slt (-10#32) (-(BitVec.ofNat 32 ((100 + k.val) / 100))) = true ∧
    48#32 - -(BitVec.ofNat 32 ((100 + k.val) / 100)) = BitVec.ofNat 32 (48 + (100 + k.val) / 100) := by
  decide +kernel

theorem num3 {v : Nat} (h1 : 100 ≤ v) (h2 : v < 1000) :
    lcmpVal (BitVec.ofNat 64 v) 0#64 = 1#32 ∧
    lcmpVal (-(BitVec.ofNat 64 v)) (-10#64) = 4294967295#32 ∧
    BitVec.sle (lcmpVal (-(BitVec.ofNat 64 v)) (-100#64)) 0#32 = true ∧
    lcmpVal (-(BitVec.ofNat 64 v)) (-1000#64) = 1#32 ∧
    lcmpVal (-(BitVec.ofNat 64 v)) (-2147483648#64) = 1#32 ∧
    BitVec.setWidth 32 (-(BitVec.ofNat 64 v)) = -(BitVec.ofNat 32 v) ∧
    BitVec.slt (-100#32) (-(BitVec.ofNat 32 v)) = false ∧
    BitVec.sdiv (-(BitVec.ofNat 32 v)) 100#32 = -(BitVec.ofNat 32 (v / 100)) ∧
    (-(BitVec.ofNat 32 (v / 100))) * 100#32 - -(BitVec.ofNat 32 v) = BitVec.ofNat 32 (v % 100) ∧
    BitVec.slt (-100#32) (-(BitVec.ofNat 32 (v / 100))) = true ∧
    BitVec.slt (-10#32) (-(BitVec.ofNat 32 (v / 100))) = true ∧
    48#32 - -(BitVec.ofNat 32 (v / 100)) = BitVec.ofNat 32 (48 + v / 100) := by
  have := num3_facts ⟨v - 100, by omega⟩
  simp only [show 100 + (v - 100) = v by omega] at this
  exact this

/-- **`DecimalDigits.stringSize(v)`** of a number of three digits: 3. -/
theorem stringSizeJ_calls (env : Env) {h : Heap} (hs : h.started 5457 = true) {v : Nat} (h1 : 100 ≤ v) (h2 : v < 1000) :
    Calls (GenHttp.Prog env) 5457 GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».id [.long (BitVec.ofNat 64 v)] h (.returned (some (.int 3#32)) h) := by
  obtain ⟨a1, a2, a3, a4, -⟩ := num3 h1 h2
  rw [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».calls_iff env _ h hs]
  simp only [AReaches, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b0, a1, show BitVec.slt (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b6]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b11]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b15, show BitVec.sle (19#32 : I32) 1#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b18, a2, show BitVec.sle (4294967295#32 : I32) 0#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b26, show (10#64 : I64) * -10#64 = -100#64 by decide, show (1#32 : I32) + 1#32 = 2#32 by decide]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b15, show BitVec.sle (19#32 : I32) 2#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b18, a3, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b26, show (10#64 : I64) * -100#64 = -1000#64 by decide, show (2#32 : I32) + 1#32 = 3#32 by decide]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b15, show BitVec.sle (19#32 : I32) 3#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b18, a4, show BitVec.sle (1#32 : I32) 0#32 = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step, GenHttp.jdk_internal_util_DecimalDigits.«stringSize_J_I».step_b22, show (3#32 : I32) + 0#32 = 3#32 by decide]
  exact ARun.halt

/-- The digits `DecimalDigits.uncheckedGetCharsLatin1` writes for a number of three digits. -/
def digits3 (v : Nat) : Array I32 :=
  #[BitVec.ofNat 32 (48 + v / 100), BitVec.ofNat 32 (48 + v / 10 % 10), BitVec.ofNat 32 (48 + v % 10)]

/-- **`DecimalDigits.uncheckedGetCharsLatin1(v, 3, buf)`** of a number of three digits into a
    byte array of 3: its digits; it returns 0. -/
theorem getCharsJ_calls (env : Env) {h : Heap} (hN : NumReady h) {a : Nat} {d : Array I32}
    (ha : h.get? a = some (.iarr .byte d)) (hd : d.size = 3) {v : Nat} (h1 : 100 ≤ v) (h2 : v < 1000) :
    Calls (GenHttp.Prog env) 5457 GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».id [.long (BitVec.ofNat 64 v), .int 3#32, .ref (.addr a)] h
      (.returned (some (.int 0#32)) (h.put a (.iarr .byte ((d.setIfInBounds 1 (BitVec.ofNat 32 (48 + v / 10 % 10))).setIfInBounds 2
        (BitVec.ofNat 32 (48 + v % 10)) |>.setIfInBounds 0 (BitVec.ofNat 32 (48 + v / 100)))))) := by
  obtain ⟨a1, -, -, -, a5, a6, b1, b2, b3, b4, b5, b6⟩ := num3 h1 h2
  rw [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».calls_iff env _ _ _ h hN.dd]
  simp only [AReaches, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b0, a1, show BitVec.sle (0#32 : I32) 1#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b8]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b9, decide_true, Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b12]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b15, a5, show BitVec.sle (0#32 : I32) 1#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b36, a6]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b39, b1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b42, show decide ((100#32 : I32) = 0#32) = false by decide, Bool.cond_false, b2, b3,
    show (3#32 : I32) + -2#32 = BitVec.ofNat 32 1 by decide]
  refine ARun.callRet (putPair_calls env hN ha (by omega) 1 (by omega) (v % 100) (by omega)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b39, b4, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b58, b5, Bool.cond_true]
  refine ARun.jump ?_
  have ha' := get?_put_self (o := .iarr .byte ((d.setIfInBounds 1 (BitVec.ofNat 32 (48 + v % 100 / 10))).setIfInBounds (1 + 1)
    (BitVec.ofNat 32 (48 + v % 100 % 10)))) (get?_lt ha)
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b68, b6, show (BitVec.ofNat 32 1 : I32) + -1#32 = BitVec.ofNat 32 0 by decide]
  refine ARun.callRet (putChar_calls env (hN.putBytes ha _) ha' (by simp; omega) 0 (by simp; omega) _ (by omega)) rfl ?_
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b75, decide_true, Bool.cond_true]
  refine ARun.jump ?_
  simp only [GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step, GenHttp.jdk_internal_util_DecimalDigits.«uncheckedGetCharsLatin1_JIAB_I».step_b82, Specs.HttpHeadersOf.put_put, show 1 + 1 = 2 from rfl,
    show v % 100 / 10 = v / 10 % 10 by omega, show v % 100 % 10 = v % 10 by omega]
  exact ARun.halt

end Specs.HttpNum
