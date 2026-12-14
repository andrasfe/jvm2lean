/-
  Specs/JDKInteger.lean — `Integer.parseInt` of decimal digits (issue #16, stage 1).

  NOT trusted.  Both of the JDK's HTTP clients read the numbers of an HTTP/1.1 message — the
  status code (`Http1HeaderParser.readStatusLineFeed`: `Integer.parseInt(statusLine.substring(9,
  12))`) and `Content-Length` — with `Integer.parseInt`.  Here, from the lifted bytecode of the
  pinned JDK (`Integer.parseInt`, `Character.digit`, `CharacterData.of`,
  `CharacterDataLatin1.digit` — `LIFT_LIB` in scripts/subject.lock): for a string of one to nine
  decimal digits, `parseInt` returns their value (`parseInt_digits`), in a heap in which the
  classes it uses are initialised with the values the JDK gives them (`DigitReady`, with
  `StringReady` of Specs/JDKString.lean for the string's `length()` and `charAt(i)`).  The
  lemmas hold in any program that has the JDK's bytecode for these methods at the ids of Gen
  (`IntProg`, Specs/JDKProg.lean): Gen's (`intProg_gen`), and the other subjects', whose ids
  of the JDK's classes and methods are Gen's — the HTTP client's among them.
-/
import Specs.JDKString

open JVM Gen SpecLib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Specs.JDKInteger
open Specs.JDKString

/-- The classes `Integer.parseInt` uses are initialised, with the values the JDK gives them:
    `Integer` and `Character`, and `CharacterDataLatin1`, whose `DIGITS` (static 0) maps the
    characters '0' to '9' to 0 to 9 — and every other character below 256 to a value that is
    negative or at least 10, so no digit — and whose `instance` (static 2) is an object of the class. -/
structure DigitReady (h : Heap) : Prop where
  integer : h.started 2240 = true
  character : h.started 2183 = true
  latin1 : ∃ (vs : Array Value) (da ia : Nat) (D : Array I32) (fs : Array Value),
    h.staticsOf? 2194 = some vs ∧ vs[0]? = some (.ref (.addr da)) ∧ vs[2]? = some (.ref (.addr ia)) ∧
    h.get? da = some (.iarr .byte D) ∧ 58 ≤ D.size ∧ D.size < 2 ^ 31 ∧
    (∀ k < 10, D.getD (48 + k) 0#32 = BitVec.ofNat 32 k) ∧
    (256 ≤ D.size ∧ ∀ c < 256, (c < 48 ∨ 58 ≤ c) →
      BitVec.slt (D.getD c 0#32) 0#32 = true ∨ BitVec.sle 10#32 (D.getD c 0#32) = true) ∧
    h.get? ia = some (.obj 2194 fs)

theorem DigitReady.started2194 {h : Heap} (hr : DigitReady h) : h.started 2194 = true := by
  obtain ⟨vs, _, _, _, _, hv, _⟩ := hr.latin1
  simp [Heap.started, hv]

/-- The bit-vector facts about the digit characters the proofs need, for each of the ten. -/
theorem digit_facts : ∀ k : Fin 10,
    (BitVec.ofNat 32 (48 + k.val) >>> (8#32 &&& 31#32)) = 0#32 ∧
    inBounds (BitVec.ofNat 32 (48 + k.val)) 58 = true ∧
    (BitVec.ofNat 32 (48 + k.val)).toNat = 48 + k.val ∧
    BitVec.slt (BitVec.ofNat 32 k.val) 0#32 = false ∧
    BitVec.sle 10#32 (BitVec.ofNat 32 k.val) = false ∧
    BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 32 (48 + k.val))) = BitVec.ofNat 32 (48 + k.val) ∧
    decide (BitVec.ofNat 32 (48 + k.val) = 45#32) = false ∧
    decide (BitVec.ofNat 32 (48 + k.val) = 43#32) = false ∧
    BitVec.sle 0#32 (BitVec.ofNat 32 k.val) = true ∧
    (BitVec.ofNat 32 k.val &&& 255#32) = BitVec.ofNat 32 k.val := by
  decide

/-- `CharacterData.of(c)` of a digit character: `CharacterDataLatin1.instance`. -/
theorem of_calls {Q : Program} (hQ : IntProg Q) {h : Heap} {vs : Array Value} {ia : Nat} (h2194 : h.staticsOf? 2194 = some vs)
    (hi : vs[2]? = some (.ref (.addr ia))) (k : Nat) (hk : k < 10) :
    Calls Q 2188 java_lang_CharacterData.«of».id [.int (BitVec.ofNat 32 (48 + k))] h
      (.returned (some (.ref (.addr ia))) h) := by
  have hf := digit_facts ⟨k, hk⟩
  rw [java_lang_CharacterData.«of».calls_iff_of Q _ h ⟨hQ.of, hQ.characterDataInit h⟩]
  simp only [AReaches, java_lang_CharacterData.«of».step, java_lang_CharacterData.«of».step_b0, hf.1, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_CharacterData.«of».step, java_lang_CharacterData.«of».step_b4]
  refine ARun.initOk (init_of hQ.characterDataLatin1 (by simp [Heap.started, h2194])) ?_
  simp only [Heap.withStatic, Heap.withStatics, h2194, hi, RetTy.proj]
  exact ARun.halt

/-- `CharacterDataLatin1.digit(c, 10)` of a digit character, on `instance`: its value. -/
theorem latin1Digit_runs {Q : Program} (hQ : IntProg Q) {h : Heap} {vs : Array Value} {da ia : Nat} {D : Array I32} {fs : Array Value}
    (h2194 : h.staticsOf? 2194 = some vs) (hd : vs[0]? = some (.ref (.addr da))) (hD : h.get? da = some (.iarr .byte D))
    (hsize : 58 ≤ D.size) (hvals : ∀ k < 10, D.getD (48 + k) 0#32 = BitVec.ofNat 32 k)
    (hobj : h.get? ia = some (.obj 2194 fs)) (k : Nat) (hk : k < 10) :
    Runs Q (.invoke (.virtual 8457) [.ref (.addr ia), .int (BitVec.ofNat 32 (48 + k)), .int 10#32] h)
      (.returned (some (.int (BitVec.ofNat 32 k))) h) := by
  have hf := digit_facts ⟨k, hk⟩
  refine runs_virtual_of_select hobj hQ.latin1DigitSel hQ.latin1Digit rfl
    ((java_lang_CharacterDataLatin1.«digit».correct Q _ _ _ h _).2 ?_)
  have hb : inBounds (BitVec.ofNat 32 (48 + k)) D.size = true := by
    have := hf.2.1
    simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    exact ⟨this.1, by omega⟩
  simp only [AReaches, java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b0]
  refine ARun.initOk (init_of hQ.characterDataLatin1 (by simp [Heap.started, h2194])) ?_
  simp only [Heap.withStatic, Heap.withStatics, h2194, hd, RetTy.proj, Heap.withIArr, hD, isByteKind, Bool.cond_true,
    hb, hf.2.2.1, hvals k hk, hf.2.2.2.1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b6, hf.2.2.2.2.1,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b9]
  refine ARun.jump ?_
  simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b12]
  refine ARun.jump ?_
  simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b15]
  refine ARun.jump ?_
  simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b18]
  exact ARun.halt

/-- **`Character.digit(c, 10)`** of a digit character '0' to '9': its value. -/
theorem digit_calls {Q : Program} (hQ : IntProg Q) {h : Heap} (hr : DigitReady h) (k : Nat) (hk : k < 10) :
    Calls Q 2183 java_lang_Character.«digit_CI_I».id [.int (BitVec.ofNat 32 (48 + k)), .int 10#32] h
      (.returned (some (.int (BitVec.ofNat 32 k))) h) := by
  obtain ⟨vs, da, ia, D, fs, h2194, hd, hi, hD, hsize, _, hvals, -, hobj⟩ := hr.latin1
  rw [java_lang_Character.«digit_CI_I».calls_iff_of Q _ _ h (glue hQ.digitCI hQ.character hr.character)]
  simp only [AReaches, java_lang_Character.«digit_CI_I».step, java_lang_Character.«digit_CI_I».step_b0]
  refine ARun.callRet (t := .static 2183 8391) (rv := some (.int (BitVec.ofNat 32 k))) (h2 := h) ?_ rfl ARun.halt
  show Calls Q 2183 java_lang_Character.«digit_II_I».id _ h _
  rw [java_lang_Character.«digit_II_I».calls_iff_of Q _ _ h (glue hQ.digitII hQ.character hr.character)]
  simp only [AReaches, java_lang_Character.«digit_II_I».step, java_lang_Character.«digit_II_I».step_b0]
  refine ARun.callRet (of_calls hQ h2194 hi k hk) rfl ?_
  exact ARun.callRet (latin1Digit_runs hQ h2194 hd hD hsize hvals hobj k hk) rfl ARun.halt

/-! ### `Character.digit(c, 10)` of a character that is no digit -/

/-- The bit-vector facts about a character below 256 the proofs need. -/
theorem char_facts (c : Nat) (hc : c < 256) :
    (BitVec.ofNat 32 c >>> (8#32 &&& 31#32)) = 0#32 ∧ BitVec.slt (BitVec.ofNat 32 c) 0#32 = false ∧
    (BitVec.ofNat 32 c).toNat = c ∧
    BitVec.setWidth 32 (BitVec.setWidth 16 (BitVec.ofNat 32 c)) = BitVec.ofNat 32 c := by
  have hi : (BitVec.ofNat 32 c).toInt = c := toInt_ofNat_small (by omega)
  refine ⟨?_, ?_, by simp [BitVec.toNat_ofNat]; omega, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  · simp only [BitVec.slt, hi]; simp
  · apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem ofNat_ne_lit {c k : Nat} (hc : c < 256) (hk : k < 256) (hne : c ≠ k) :
    decide (BitVec.ofNat 32 c = BitVec.ofNat 32 k) = false := by
  simp only [decide_eq_false_iff_not]; intro e; have := congrArg BitVec.toNat e
  simp [BitVec.toNat_ofNat] at this; omega

/-- `CharacterData.of(c)` of a character below 256: `CharacterDataLatin1.instance`. -/
theorem of_calls_any {Q : Program} (hQ : IntProg Q) {h : Heap} {vs : Array Value} {ia : Nat}
    (h2194 : h.staticsOf? 2194 = some vs) (hi : vs[2]? = some (.ref (.addr ia))) (c : Nat) (hc : c < 256) :
    Calls Q 2188 java_lang_CharacterData.«of».id [.int (BitVec.ofNat 32 c)] h
      (.returned (some (.ref (.addr ia))) h) := by
  have hf := char_facts c hc
  rw [java_lang_CharacterData.«of».calls_iff_of Q _ h ⟨hQ.of, hQ.characterDataInit h⟩]
  simp only [AReaches, java_lang_CharacterData.«of».step, java_lang_CharacterData.«of».step_b0, hf.1, decide_true,
    Bool.not_true, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_CharacterData.«of».step, java_lang_CharacterData.«of».step_b4]
  refine ARun.initOk (init_of hQ.characterDataLatin1 (by simp [Heap.started, h2194])) ?_
  simp only [Heap.withStatic, Heap.withStatics, h2194, hi, RetTy.proj]
  exact ARun.halt

/-- `CharacterDataLatin1.digit(c, 10)` of a character whose `DIGITS` entry is negative or at
    least 10: `-1`. -/
theorem latin1Digit_none {Q : Program} (hQ : IntProg Q) {h : Heap} {vs : Array Value} {da ia : Nat} {D : Array I32}
    {fs : Array Value} (h2194 : h.staticsOf? 2194 = some vs) (hd : vs[0]? = some (.ref (.addr da)))
    (hD : h.get? da = some (.iarr .byte D)) (hsize : 256 ≤ D.size) (hobj : h.get? ia = some (.obj 2194 fs))
    (c : Nat) (hc : c < 256)
    (hv : BitVec.slt (D.getD c 0#32) 0#32 = true ∨ BitVec.sle 10#32 (D.getD c 0#32) = true) :
    Runs Q (.invoke (.virtual 8457) [.ref (.addr ia), .int (BitVec.ofNat 32 c), .int 10#32] h)
      (.returned (some (.int (-1#32))) h) := by
  have hf := char_facts c hc
  refine runs_virtual_of_select hobj hQ.latin1DigitSel hQ.latin1Digit rfl
    ((java_lang_CharacterDataLatin1.«digit».correct Q _ _ _ h _).2 ?_)
  have hb : inBounds (BitVec.ofNat 32 c) D.size = true := by
    simp only [inBounds, hf.2.1, hf.2.2.1, Bool.not_false, Bool.true_and, decide_eq_true_eq]; omega
  simp only [AReaches, java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b0]
  refine ARun.initOk (init_of hQ.characterDataLatin1 (by simp [Heap.started, h2194])) ?_
  simp only [Heap.withStatic, Heap.withStatics, h2194, hd, RetTy.proj, Heap.withIArr, hD, isByteKind, Bool.cond_true,
    hb, hf.2.2.1]
  rcases hv with hv | hv
  · simp only [hv, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b17]
    refine ARun.jump ?_
    simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b18]
    exact ARun.halt
  · by_cases hn : BitVec.slt (D.getD c 0#32) 0#32 = true
    · simp only [hn, Bool.cond_true]
      refine ARun.jump ?_
      simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b17]
      refine ARun.jump ?_
      simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b18]
      exact ARun.halt
    · simp only [Bool.not_eq_true] at hn
      simp only [hn, Bool.cond_false]
      refine ARun.jump ?_
      simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b6, hv,
        Bool.cond_true]
      refine ARun.jump ?_
      simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b17]
      refine ARun.jump ?_
      simp only [java_lang_CharacterDataLatin1.«digit».step, java_lang_CharacterDataLatin1.«digit».step_b18]
      exact ARun.halt

/-- **`Character.digit(c, 10)`** of a character below 256 other than '0' to '9': `-1`. -/
theorem digit_calls_none {Q : Program} (hQ : IntProg Q) {h : Heap} (hr : DigitReady h) (c : Nat) (hc : c < 256)
    (hnd : c < 48 ∨ 58 ≤ c) :
    Calls Q 2183 java_lang_Character.«digit_CI_I».id [.int (BitVec.ofNat 32 c), .int 10#32] h
      (.returned (some (.int (-1#32))) h) := by
  obtain ⟨vs, da, ia, D, fs, h2194, hd, hi, hD, -, _, -, ⟨hsize, hnon⟩, hobj⟩ := hr.latin1
  rw [java_lang_Character.«digit_CI_I».calls_iff_of Q _ _ h (glue hQ.digitCI hQ.character hr.character)]
  simp only [AReaches, java_lang_Character.«digit_CI_I».step, java_lang_Character.«digit_CI_I».step_b0]
  refine ARun.callRet (t := .static 2183 8391) (rv := some (.int (-1#32))) (h2 := h) ?_ rfl ARun.halt
  show Calls Q 2183 java_lang_Character.«digit_II_I».id _ h _
  rw [java_lang_Character.«digit_II_I».calls_iff_of Q _ _ h (glue hQ.digitII hQ.character hr.character)]
  simp only [AReaches, java_lang_Character.«digit_II_I».step, java_lang_Character.«digit_II_I».step_b0]
  refine ARun.callRet (of_calls_any hQ h2194 hi c hc) rfl ?_
  exact ARun.callRet (latin1Digit_none hQ h2194 hd hD hsize hobj c hc (hnon c hc hnd)) rfl ARun.halt

/-! ### `Integer.parseInt(s, 10)`: the loop, with its invariant -/

/-- The value of a list of decimal digit characters. -/
def decVal (l : List Nat) : Nat := l.foldl (fun n c => 10 * n + (c - 48)) 0

theorem foldl_lt (l : List Nat) (hd : ∀ c ∈ l, c < 58) :
    ∀ acc, l.foldl (fun n c => 10 * n + (c - 48)) acc < (acc + 1) * 10 ^ l.length := by
  induction l with
  | nil => intro acc; simp
  | cons c l ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    have hc : c < 58 := hd c (by simp)
    have := ih (fun x hx => hd x (by simp [hx])) (10 * acc + (c - 48))
    have hle : (10 * acc + (c - 48) + 1) * 10 ^ l.length ≤ (acc + 1) * 10 ^ (l.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (10 ^ l.length) 10, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (10 ^ l.length) (show 10 * acc + (c - 48) + 1 ≤ (acc + 1) * 10 by omega)
    omega

theorem decVal_lt (l : List Nat) (hd : ∀ c ∈ l, c < 58) : decVal l < 10 ^ l.length := by
  have := foldl_lt l hd 0; simpa [decVal] using this

theorem decVal_take_succ (l : List Nat) (j c : Nat) (hc : l[j]? = some c) :
    decVal (l.take (j + 1)) = 10 * decVal (l.take j) + (c - 48) := by
  rw [List.take_add_one, hc]; simp [decVal, List.foldl_append]

theorem toInt_neg_small {V : Nat} (hV : V < 2 ^ 31) : (-(BitVec.ofNat 32 V)).toInt = -V := by
  rw [BitVec.toInt_neg_of_ne_intMin, toInt_ofNat_small hV]
  intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega

theorem multmin_lt (V : Nat) (hV : V < 100000000) : BitVec.slt (-214748364#32) (-(BitVec.ofNat 32 V)) = true := by
  have h1 := toInt_neg_small (show V < 2 ^ 31 by omega)
  simp only [BitVec.slt_eq_decide, h1]
  have : (-214748364#32 : BitVec 32).toInt = -214748364 := by decide
  simp only [this]; simp; omega

theorem sle_ofNat (m n : Nat) (hm : m < 2 ^ 31) (hn : n < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 m) (BitVec.ofNat 32 n) = decide (m ≤ n) := by
  rw [BitVec.sle_eq_decide, toInt_ofNat_small hm, toInt_ofNat_small hn]; simp

theorem acc_step (V d : Nat) : 10#32 * -(BitVec.ofNat 32 V) - BitVec.ofNat 32 d = -(BitVec.ofNat 32 (10 * V + d)) := by
  grind

/-- A digit character is `48 + k` for a digit `k`. -/
theorem digit_char {c : Nat} (h48 : 48 ≤ c) (h58 : c < 58) : c = 48 + (c - 48) ∧ c - 48 < 10 := by omega

/-- **The loop** (blocks `b93` to `b124`), by induction on what is left of the string: from
    index `j` on, with the value of the first `j` digits accumulated negatively, it returns the
    value of all of them. -/
theorem parse_loop {Q : Program} (hQ : IntProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hs : StringReady h) (hd : DigitReady h) (hf : StrFields h a va coder data)
    (hdig : ∀ c ∈ fieldUnits coder data, 48 ≤ c ∧ c < 58) (hlen : (fieldUnits coder data).length ≤ 9)
    (fc : I32) (hfc : decide (fc = 45#32) = false) :
    ∀ (k j : Nat) (d : I32), j + k = (fieldUnits coder data).length → 1 ≤ j → BitVec.slt d 0#32 = false →
      AReaches Q (java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step Q)
        (.b93 (.addr a) 10#32 (BitVec.ofNat 32 (fieldUnits coder data).length) d (BitVec.ofNat 32 j) fc
          (-2147483647#32) (-214748364#32) (-(BitVec.ofNat 32 (decVal ((fieldUnits coder data).take j)))) 1#32) h
        (.returned (some (.int (BitVec.ofNat 32 (decVal (fieldUnits coder data))))) h) := by
  intro k
  induction k with
  | zero =>
    intro j d hj _ hd0
    simp only [Nat.add_zero] at hj
    subst hj
    have hsle := sle_ofNat (fieldUnits coder data).length (fieldUnits coder data).length (by omega) (by omega)
    simp only [Nat.le_refl, decide_true] at hsle
    simp only [AReaches, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b93, hsle,
      Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b131, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b133, decide_true, Bool.not_true, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b136, hd0, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b138, hfc, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b141]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b145, BitVec.neg_neg, List.take_length]
    exact ARun.halt
  | succ k ih =>
    intro j d hj h1 _
    have hjl : j < (fieldUnits coder data).length := by omega
    have hsle : BitVec.sle (BitVec.ofNat 32 (fieldUnits coder data).length) (BitVec.ofNat 32 j) = false := by
      rw [sle_ofNat _ _ (by omega) (by omega)]; simp; omega
    simp only [AReaches, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b93, hsle, Bool.cond_false]
    refine ARun.jump ?_
    obtain ⟨c, hc, hrun⟩ := charAt_runs hQ.toStrProg hs hf j hjl
    have hcmem : c ∈ fieldUnits coder data := List.mem_of_getElem? hc
    obtain ⟨hc48, hc58⟩ := hdig c hcmem
    obtain ⟨hce, hk⟩ := digit_char hc48 hc58
    have hf' := digit_facts ⟨c - 48, hk⟩
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b96]
    refine ARun.callRet hrun rfl ?_
    rw [hce]
    refine ARun.callRet (digit_calls hQ hd (c - 48) hk) rfl ?_
    simp only [hf'.2.2.2.1, Bool.cond_false]
    refine ARun.jump ?_
    have hV : decVal ((fieldUnits coder data).take j) < 100000000 := by
      have := decVal_lt ((fieldUnits coder data).take j) (fun x hx => (hdig x (List.mem_of_mem_take hx)).2)
      have hl : ((fieldUnits coder data).take j).length = j := by simp; omega
      rw [hl] at this
      have : 10 ^ j ≤ 10 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b105, multmin_lt _ hV, Bool.cond_true]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b118]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b121, show decide ((1#32 : I32) = 0#32) = false by decide, Bool.cond_false]
    refine ARun.jump ?_
    simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b124]
    refine ARun.jump ?_
    have hacc := acc_step (decVal ((fieldUnits coder data).take j)) (c - 48)
    have hi : BitVec.ofNat 32 j + 1#32 = BitVec.ofNat 32 (j + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
    rw [hacc, hi, ← decVal_take_succ _ j c hc]
    exact ih (j + 1) _ (by omega) (by omega) hf'.2.2.2.1

theorem multmin_eq : BitVec.sdiv (-2147483647#32) 10#32 = -214748364#32 := by decide

/-- **`Integer.parseInt(s, 10)`** of a string of one to nine decimal digits: their value. -/
theorem parseInt_radix10 {Q : Program} (hQ : IntProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hs : StringReady h) (hd : DigitReady h) (hf : StrFields h a va coder data)
    (hdig : ∀ c ∈ fieldUnits coder data, 48 ≤ c ∧ c < 58)
    (hlen1 : 1 ≤ (fieldUnits coder data).length) (hlen : (fieldUnits coder data).length ≤ 9) :
    Calls Q 2240 java_lang_Integer.«parseInt_Ljava_lang_StringI_I».id [.ref (.addr a), .int 10#32] h
      (.returned (some (.int (BitVec.ofNat 32 (decVal (fieldUnits coder data))))) h) := by
  rw [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».calls_iff_of Q _ _ h (glue hQ.parseIntRadix hQ.integer hd.integer)]
  simp only [AReaches, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b0, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b7, show BitVec.sle 2#32 10#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b23, show BitVec.sle 10#32 36#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b39]
  refine ARun.callRet (length_runs hQ.toStrProg hs hf) rfl ?_
  have hnz : decide (BitVec.ofNat 32 (fieldUnits coder data).length = 0#32) = false := by
    simp only [decide_eq_false_iff_not]
    intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
  simp only [hnz, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  obtain ⟨c, hc, hrun⟩ := charAt_runs hQ.toStrProg hs hf 0 (by omega)
  obtain ⟨hc48, hc58⟩ := hdig c (List.mem_of_getElem? hc)
  obtain ⟨hce, hk⟩ := digit_char hc48 hc58
  have hf' := digit_facts ⟨c - 48, hk⟩
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b48]
  refine ARun.callRet hrun rfl ?_
  rw [hce]
  simp only [hf'.2.2.2.2.2.2.1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b60, hf'.2.2.2.2.2.2.2.1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b63]
  refine ARun.callRet (digit_calls hQ hd (c - 48) hk) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b67, hf'.2.2.2.2.2.2.2.2.1, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b75, hf'.2.2.2.2.2.2.1, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b78]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b81, show decide ((10#32 : I32) = 0#32) = false by decide, Bool.cond_false,
    multmin_eq, hf'.2.2.2.2.2.2.2.2.2]
  refine ARun.jump ?_
  have h1 : decVal ((fieldUnits coder data).take 1) = c - 48 := by
    have := decVal_take_succ (fieldUnits coder data) 0 c hc
    simpa [decVal] using this
  have hi : (0#32 : I32) + 1#32 = BitVec.ofNat 32 1 := by decide
  rw [hi]
  have hl := parse_loop hQ hs hd hf hdig hlen _ hf'.2.2.2.2.2.2.1 ((fieldUnits coder data).length - 1) 1 _ (by omega)
    (Nat.le_refl 1) hf'.2.2.2.1
  rw [h1] at hl
  exact hl

/-- **`Integer.parseInt(s)`** of a string of one to nine decimal digits — what the JDK's HTTP
    clients read a status code or a `Content-Length` with —: their value. -/
theorem parseInt_digits {Q : Program} (hQ : IntProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hs : StringReady h) (hd : DigitReady h) (hf : StrFields h a va coder data)
    (hdig : ∀ c ∈ fieldUnits coder data, 48 ≤ c ∧ c < 58)
    (hlen1 : 1 ≤ (fieldUnits coder data).length) (hlen : (fieldUnits coder data).length ≤ 9) :
    Calls Q 2240 java_lang_Integer.«parseInt_Ljava_lang_String_I».id [.ref (.addr a)] h
      (.returned (some (.int (BitVec.ofNat 32 (decVal (fieldUnits coder data))))) h) := by
  rw [java_lang_Integer.«parseInt_Ljava_lang_String_I».calls_iff_of Q _ h (glue hQ.parseInt hQ.integer hd.integer)]
  simp only [AReaches, java_lang_Integer.«parseInt_Ljava_lang_String_I».step,
    java_lang_Integer.«parseInt_Ljava_lang_String_I».step_b0]
  exact ARun.callRet (parseInt_radix10 hQ hs hd hf hdig hlen1 hlen) rfl ARun.halt

/-- **`Integer.parseInt(s, 10)`** of a string whose first character (below 256) is no digit and no
    sign: it throws what `NumberFormatException.forInputString(s, 10)` returns. -/
theorem parseInt_radix10_none {Q : Program} (hQ : IntProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hs : StringReady h) (hd : DigitReady h) (hf : StrFields h a va coder data) {c : Nat}
    (hc : (fieldUnits coder data)[0]? = some c) (hc256 : c < 256) (hnd : c < 48 ∨ 58 ≤ c) (h45 : c ≠ 45) (h43 : c ≠ 43)
    (hlen : (fieldUnits coder data).length < 2 ^ 31) {H : Heap} {e cl : Nat} {efs : Array Value}
    (hfis : Calls Q 2273 9329 [.ref (.addr a), .int 10#32] h (.returned (some (.ref (.addr e))) H))
    (he : H.get? e = some (.obj cl efs)) :
    Calls Q 2240 java_lang_Integer.«parseInt_Ljava_lang_StringI_I».id [.ref (.addr a), .int 10#32] h (.threw e H) := by
  have hlen1 : 1 ≤ (fieldUnits coder data).length := by
    rcases hl : fieldUnits coder data with _ | ⟨x, l⟩
    · rw [hl] at hc; simp at hc
    · simp
  rw [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».calls_iff_of Q _ _ h (glue hQ.parseIntRadix hQ.integer hd.integer)]
  simp only [AReaches, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b0, show decide (Ref.addr a = Ref.null) = false by simp, Bool.not_false,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b7, show BitVec.sle 2#32 10#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b23, show BitVec.sle 10#32 36#32 = true by decide, Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b39]
  refine ARun.callRet (length_runs hQ.toStrProg hs hf) rfl ?_
  have hnz : decide (BitVec.ofNat 32 (fieldUnits coder data).length = 0#32) = false := by
    simp only [decide_eq_false_iff_not]
    intro h0; have := congrArg BitVec.toNat h0; simp [BitVec.toNat_ofNat] at this; omega
  simp only [hnz, Bool.not_false, Bool.cond_true]
  refine ARun.jump ?_
  obtain ⟨c', hc', hrun⟩ := charAt_runs hQ.toStrProg hs hf 0 (by omega)
  rw [hc] at hc'; cases hc'
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b48]
  refine ARun.callRet hrun rfl ?_
  simp only [show (45#32 : I32) = BitVec.ofNat 32 45 from rfl, ofNat_ne_lit hc256 (by decide) h45, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b60, show (43#32 : I32) = BitVec.ofNat 32 43 from rfl, ofNat_ne_lit hc256 (by decide) h43,
    Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b63]
  refine ARun.callRet (digit_calls_none hQ hd c hc256 hnd) rfl ?_
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b67, show BitVec.sle 0#32 (-1#32 : I32) = false by decide, Bool.cond_false]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b69, show decide ((-1#32 : I32) = -256#32) = false by decide, Bool.not_false,
    Bool.cond_true]
  refine ARun.jump ?_
  simp only [java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step, java_lang_Integer.«parseInt_Ljava_lang_StringI_I».step_b146]
  refine ARun.callRet hfis rfl ?_
  simp only [Heap.withObj, he]
  exact ARun.halt

/-- **`Integer.parseInt(s)`** of such a string: as `parseInt_radix10_none`. -/
theorem parseInt_none {Q : Program} (hQ : IntProg Q) {h : Heap} {a va : Nat} {coder : I32} {data : Array I32}
    (hs : StringReady h) (hd : DigitReady h) (hf : StrFields h a va coder data) {c : Nat}
    (hc : (fieldUnits coder data)[0]? = some c) (hc256 : c < 256) (hnd : c < 48 ∨ 58 ≤ c) (h45 : c ≠ 45) (h43 : c ≠ 43)
    (hlen : (fieldUnits coder data).length < 2 ^ 31) {H : Heap} {e cl : Nat} {efs : Array Value}
    (hfis : Calls Q 2273 9329 [.ref (.addr a), .int 10#32] h (.returned (some (.ref (.addr e))) H))
    (he : H.get? e = some (.obj cl efs)) :
    Calls Q 2240 java_lang_Integer.«parseInt_Ljava_lang_String_I».id [.ref (.addr a)] h (.threw e H) := by
  rw [java_lang_Integer.«parseInt_Ljava_lang_String_I».calls_iff_of Q _ h (glue hQ.parseInt hQ.integer hd.integer)]
  simp only [AReaches, java_lang_Integer.«parseInt_Ljava_lang_String_I».step,
    java_lang_Integer.«parseInt_Ljava_lang_String_I».step_b0]
  exact ARun.callThrew (parseInt_radix10_none hQ hs hd hf hc hc256 hnd h45 h43 hlen hfis he) ARun.halt

/-- For instance, the status code of `HTTP/1.1 200 OK`: "200" is 200. -/
example : decVal [50, 48, 48] = 200 := rfl

end Specs.JDKInteger
