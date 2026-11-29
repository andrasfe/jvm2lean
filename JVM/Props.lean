/-
  JVM/Props.lean — properties of definitions of the model that no run can show.

  NOT trusted (theorems).  Where the model leaves a choice to the environment, a differential
  test sees one choice at a time: it cannot tell whether the model allows too few values or
  too many.  The statements here pin such ranges down, and `scripts/mutate.py` counts a
  mutant of the model that breaks one of them as caught.
-/
import JVM.Native

set_option linter.unusedSimpArgs false

namespace JVM.Props

/-! ### The bits of a NaN (`Double.doubleToRawLongBits`, `Float.floatToRawIntBits`) -/

/-- Whatever the environment answers, the raw bits are those of a NaN: all exponent bits set
    and a mantissa that is not zero. -/
theorem nanBits_double (a : BitVec 64) :
    nanBits a 64 52 < 2 ^ 64 ∧ (nanBits a 64 52 / 2 ^ 52) % 2048 = 2047 ∧ nanBits a 64 52 % 2 ^ 52 ≠ 0 := by
  unfold nanBits
  have h1 : a.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have h2 : (a.toNat / 2 ^ 52) % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at *
  cases hp : decide (a.toNat % 4503599627370496 = 0)
  · simp only [decide_eq_false_iff_not] at hp
    simp only [hp, decide_false, Bool.cond_false]
    omega
  · simp only [decide_eq_true_eq] at hp
    simp only [hp, decide_true, Bool.cond_true]
    omega

theorem nanBits_float (a : BitVec 64) :
    nanBits a 32 23 < 2 ^ 32 ∧ (nanBits a 32 23 / 2 ^ 23) % 256 = 255 ∧ nanBits a 32 23 % 2 ^ 23 ≠ 0 := by
  unfold nanBits
  have h1 : a.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have h2 : (a.toNat / 2 ^ 23) % 2 < 2 := Nat.mod_lt _ (by decide)
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at *
  cases hp : decide (a.toNat % 8388608 = 0)
  · simp only [decide_eq_false_iff_not] at hp
    simp only [hp, decide_false, Bool.cond_false]
    omega
  · simp only [decide_eq_true_eq] at hp
    simp only [hp, decide_true, Bool.cond_true]
    omega

/-- The environment can choose the canonical NaN, a negative NaN, and any payload. -/
theorem nanBits_canonical : nanBits 0#64 64 52 = 0x7FF8000000000000 := by decide
theorem nanBits_negative : nanBits (BitVec.ofNat 64 (2 ^ 52)) 64 52 = 0xFFF8000000000000 := by decide
theorem nanBits_payload : nanBits 1#64 64 52 = 0x7FF0000000000001 := by decide
theorem nanBits_all : nanBits (BitVec.ofNat 64 (2 ^ 53 - 1)) 64 52 = 0xFFFFFFFFFFFFFFFF := by decide
theorem nanBits_float_canonical : nanBits 0#64 32 23 = 0x7FC00000 := by decide
theorem nanBits_float_negative : nanBits (BitVec.ofNat 64 (2 ^ 23 + 5)) 32 23 = 0xFF800005 := by decide

/-! ### Classes defined at run time (`definableMatch`)

The class files the translator makes definable today are all in several pieces (their name is
nowhere but in its own constant-pool entries), so no run shows what holds for one in one
piece. -/

/-- A class table with one class, `A`. -/
def oneClass : ClassTable := fun c => if c = 0 then some { name := "A", supers := [], fields := #[] } else none

/-- A class file in one piece is the class under the name it was generated with ... -/
theorem definable_onePiece_ownName : definableMatch oneClass [1, 0, 1, 65] [65] [9, 8, 7] (0, [[9, 8, 7]]) = true := by decide

/-- ... and under no other name, ... -/
theorem definable_onePiece_otherName : definableMatch oneClass [1, 0, 1, 66] [66] [9, 8, 7] (0, [[9, 8, 7]]) = false := by decide

/-- ... while one in pieces is the class under any name that is put between the pieces. -/
theorem definable_pieces_anyName : definableMatch oneClass [1, 0, 1, 66] [66] [9, 1, 0, 1, 66, 7] (0, [[9], [7]]) = true := by decide

/-- Other bytes are not the class. -/
theorem definable_otherBytes : definableMatch oneClass [1, 0, 1, 65] [65] [9, 8, 6] (0, [[9, 8, 7]]) = false := by decide

/-! ### The mark of a flush (`endsWithSync`)

What a deflater has written is the environment's; the test environments never make it exactly
the four bytes of the mark. -/

theorem sync_exactly : endsWithSync #[0, 0, 255, 255] = true := by decide
theorem sync_after : endsWithSync #[120, 156, 0, 0, 0, 255, 255] = true := by decide
theorem sync_short : endsWithSync #[0, 255, 255] = false := by decide
theorem sync_other : endsWithSync #[1, 0, 255, 255, 0] = false := by decide

/-! ### A record of `poll` (`pollRecord`)

The JDK asks `poll` for events of the low byte only (readable, writable), and its descriptors
are small numbers: no run has a second byte that is not zero. -/

theorem pollRecord_bytes : pollRecord 1 2 3 4 5 6 = (1 + 2 * 256 + 3 * 65536 + 4 * 16777216, 5 + 6 * 256) := by decide
theorem pollRecord_low : pollRecord 7 0 0 0 4 0 = (7, 4) := by decide

/-! ### The bound of an answer (`lowBits`)

Where the environment's answer must be a number that is not negative, the model keeps its low
bits.  What is asked for — a time, a size — the test environments answer with small numbers. -/

theorem lowBits_all : lowBits 63 0xFFFFFFFFFFFFFFFF#64 = 0x7FFFFFFFFFFFFFFF#64 := by decide
theorem lowBits_47 : lowBits 47 0xFFFFFFFFFFFFFFFF#64 = 0x7FFFFFFFFFFF#64 := by decide
theorem lowBits_32 : lowBits 32 0x100000005#64 = 5#64 := by decide
theorem lowBits_31 : lowBits 31 0x80000007#64 = 7#64 := by decide
theorem lowBits_small : lowBits 47 1234#64 = 1234#64 := by decide

/-! ### What the environment says of a file store, and of a path

The test environments give a file store blocks of one size, and say the same of a path
whenever they are asked: no run shows that the block size is a power of two of the answer's
choosing, or that every question about a path is a question of its own. -/

theorem storeBlockSize_least : storeBlockSize 0#64 = 512 := by decide
theorem storeBlockSize_usual : storeBlockSize 3#64 = 4096 := by decide
theorem storeBlockSize_most : storeBlockSize 15#64 = 65536 := by decide

/-- An environment that answers every question with 2 (of a path: "a file"). -/
def twoEnv : Env := { answer := fun _ _ _ => 2#64, hash := fun _ => 0#32, vmProps := [], platformProps := [] }

/-- What is at a path the program has not touched is asked of the environment — once: the
    next question is another. -/
theorem fsKind_asks : (({} : Heap).fsKind twoEnv [47, 97]).2.asked = 1 := by decide
theorem fsKind_answer : (({} : Heap).fsKind twoEnv [47, 97]).1 = FsKind.file := by decide

/-! ### The environment's choices (`choice`, `agrees`)

Where the environment chooses among a few possibilities, or says yes or no, the two typical
test environments are often of two minds on purpose: then no run decides anything about the
model's reading of the answer. -/

theorem choice_mod : choice 512 1000#64 = 488 := by decide
theorem choice_three : choice 3 7#64 = 1 := by decide
theorem choice_below : choice 5 4#64 = 4 := by decide
theorem agrees_even : agrees 4#64 = true := by decide
theorem agrees_odd : agrees 5#64 = false := by decide

/-! ### The depth at which the model stops asking whether an initialisation can fail

`ClassTable.canFail` looks at the classes that are initialised before a class, to a depth no
program of the tests reaches: there the answer is "it can". -/

theorem canFail_depth : ClassTable.canFail oneClass 0 0 = true := by decide

/-! ### The environment's description of the network interfaces (`interfacesOk`)

A description is a number of records: a name, an index, addresses with prefix lengths.  The
test environments describe the loopback interface; a malformed description is the model's to
refuse. -/

theorem interfaces_none : interfacesOk [0] = true := by decide
theorem interfaces_empty : interfacesOk [] = false := by decide
/-- One interface, "lo", with index 1, up, without addresses ... -/
theorem interfaces_lo : interfacesOk [1, 2, 108, 111, 1, 1, 0] = true := by decide
/-- ... and with 127.0.0.1/8 (four bytes of address, two of flags, a prefix length of none). -/
theorem interfaces_address : interfacesOk [1, 2, 108, 111, 1, 1, 1, 4, 127, 0, 0, 1, 0, 0, 0] = true := by decide
/-- A name of seventeen characters, a name that is not ASCII, a state that is no state, nine
    addresses, a record cut short, and something after the last record: no descriptions. -/
theorem interfaces_longName :
    interfacesOk ([1, 17] ++ List.replicate 17 97 ++ [1, 1, 0]) = false := by decide
theorem interfaces_name : interfacesOk [1, 1, 200, 1, 1, 0] = false := by decide
theorem interfaces_state : interfacesOk [1, 2, 108, 111, 1, 2, 0] = false := by decide
theorem interfaces_many : interfacesOk [1, 2, 108, 111, 1, 1, 9] = false := by decide
theorem interfaces_short : interfacesOk [1, 2, 108] = false := by decide
theorem interfaces_more : interfacesOk [1, 2, 108, 111, 1, 1, 0, 7] = false := by decide
theorem interfaces_family : interfacesOk [1, 2, 108, 111, 1, 1, 1, 5, 1, 2, 3, 4, 5, 0, 0, 0] = false := by decide

end JVM.Props
