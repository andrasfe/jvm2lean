/-
  JVM/Props.lean — properties of definitions of the model that no run can show.

  NOT trusted (theorems).  Where the model leaves a choice to the environment, a differential
  test sees one choice at a time: it cannot tell whether the model allows too few values or
  too many.  The statements here pin such ranges down, and `scripts/mutate.py` counts a
  mutant of the model that breaks one of them as caught.
-/
import JVM.Native
import JVM.Entry
import JVM.Facts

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

/-- An environment whose answer to a question about a file is the first of the question's
    numbers (of a time: which of the four times it is), in the low bits and above the 31st. -/
def kindEnv : Env :=
  { answer := fun _ _ args => (args.headD 0#64) + 2147483648#64 * (args.headD 0#64 + 5#64),
    hash := fun _ => 0#32, vmProps := [], platformProps := [] }

/-- A time of a file that the environment gives: its low 31 bits are the seconds, what is
    above them the nanoseconds of the second, and each of the four times is a question of its
    own (the test environments know no time the JVM's run had: no run shows any of this). -/
theorem fileTime_access : fileTime kindEnv 0 0 [] = (0#64, 5#64) := by decide
theorem fileTime_birth : fileTime kindEnv 0 3 [] = (3#64, 8#64) := by decide
theorem fileTime_seconds : fileTime twoEnv 7 1 [47#64] = (2#64, 0#64) := by decide

/-- A `stat` is one moment for the environment: the question after it is another. -/
theorem stat_asks : (({} : Heap).statInto twoEnv oneClass 0 [47, 97] .file 3).asked = 1 := by decide

/-- The order in which a class's methods are listed is the environment's: one question, and
    the next question is another (a run cannot show it: the test environments answer most
    questions without looking at their number). -/
theorem declaredExecs_asks :
    ((declaredExecs twoEnv oneClass (fun _ => none) 0 0 [] true false ({} : Heap)).map fun q => q.2.asked) = some 1 := by
  decide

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

/-! ### UTF-8 at the bounds of its forms (`utf8OfCode`, `utf8Of`)

The names of files, of users and of mounted devices, the working directory and the variables
of the process environment become bytes by the model's own encoder.  The first and the last
code point of each form: -/

theorem utf8_one : utf8OfCode 127 = [127] := by decide
theorem utf8_two_first : utf8OfCode 128 = [194, 128] := by decide
theorem utf8_two_last : utf8OfCode 2047 = [223, 191] := by decide
theorem utf8_three_first : utf8OfCode 2048 = [224, 160, 128] := by decide
theorem utf8_three_last : utf8OfCode 65535 = [239, 191, 191] := by decide
theorem utf8_four_first : utf8OfCode 65536 = [240, 144, 128, 128] := by decide
theorem utf8_four_last : utf8OfCode 1114111 = [244, 143, 191, 191] := by decide
/-- A surrogate pair is one code point (U+1F600), a lone surrogate is encoded as it is. -/
theorem utf8_pair : utf8Of [55357, 56832] = [240, 159, 152, 128] := by decide
theorem utf8_lone_high : utf8Of [55357, 97] = [237, 160, 189, 97] := by decide
theorem utf8_lone_low : utf8Of [56832] = [237, 184, 128] := by decide

theorem utf8_two_low : utf8Of [56320, 56320] = [237, 176, 128, 237, 176, 128] := by decide
theorem utf8_two_high : utf8Of [56319, 56319] = [237, 175, 191, 237, 175, 191] := by decide

/-! ### Bytes, hexadecimal digits, and the count of questions

A `byte[]` keeps a byte from 128 on as a negative number; the class files the converter gives
the model are written in hexadecimal; and every question to the environment has a number of
its own, the count of the questions before it. -/

theorem byteOf_small : byteOf 127 = 127#32 := by decide
theorem byteOf_first_negative : byteOf 128 = 0xFFFFFF80#32 := by decide
theorem byteOf_last : byteOf 255 = 0xFFFFFFFF#32 := by decide
theorem byteOf_wraps : byteOf 256 = 0#32 := by decide

theorem hexDigit_digits : ("0123456789".toList.map hexDigit) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
theorem hexDigit_lower : ("abcdef".toList.map hexDigit) = [10, 11, 12, 13, 14, 15] := by decide
theorem hexDigit_upper : ("ABCDEF".toList.map hexDigit) = [10, 11, 12, 13, 14, 15] := by decide
theorem bytesOfHex_pairs : bytesOfHex "00ff7fA0c9".toList = [0, 255, 127, 160, 201] := by decide

theorem hexOf_bytes : hexOf [0, 255, 127, 160, 201] = "00ff7fa0c9" := by decide

theorem ask_counts : ({ asked := 5 } : Heap).ask.asked = 6 := by decide
theorem asks_adds : (({ asked := 5 } : Heap).asks 4).asked = 9 := by decide
theorem asks_none : (({ asked := 5 } : Heap).asks 0).asked = 5 := by decide

/-! ### Class files a JVM refuses (`joinPieces`, `cutShort`, `cutLong`, `wrongName`)

Of a file that is no class of the program's the model says what a JVM says if it is the
beginning of one, one with more after its end, or one of a class with another name. -/

theorem joinPieces_one : joinPieces [1, 0, 1, 65] [[9, 8, 7]] = [9, 8, 7] := by decide
theorem joinPieces_two : joinPieces [1, 0, 1, 65] [[9], [8, 7]] = [9, 1, 0, 1, 65, 8, 7] := by decide
theorem joinPieces_three : joinPieces [1, 0, 1, 65] [[9], [8], [7]] = [9, 1, 0, 1, 65, 8, 1, 0, 1, 65, 7] := by decide

theorem cutShort_beginning : cutShort [[5, 6], [1, 2, 3]] [1, 2] = true := by decide
theorem cutShort_nothing : cutShort [[1, 2, 3]] [] = true := by decide
theorem cutShort_whole : cutShort [[1, 2, 3]] [1, 2, 3] = false := by decide
theorem cutShort_other : cutShort [[1, 2, 3]] [1, 3] = false := by decide
theorem cutShort_longer : cutShort [[1, 2, 3]] [1, 2, 3, 4] = false := by decide

theorem cutLong_more : cutLong [[5, 6], [1, 2, 3]] [1, 2, 3, 4] = true := by decide
theorem cutLong_whole : cutLong [[1, 2, 3]] [1, 2, 3] = false := by decide
theorem cutLong_other : cutLong [[1, 2, 3]] [1, 3, 3, 4] = false := by decide
theorem cutLong_shorter : cutLong [[1, 2, 3]] [1, 2] = false := by decide

/-- The file of class "A" under the name "B"; under its own; with more at its end. -/
theorem wrongName_piece : wrongName [(0, [[9, 8, 7]])] oneClass [66] [9, 8, 7] = some [65] := by decide
theorem wrongName_own : wrongName [(0, [[9, 8, 7]])] oneClass [65] [9, 8, 7] = none := by decide
theorem wrongName_more : wrongName [(0, [[9, 8, 7]])] oneClass [66] [9, 8, 7, 0] = some [65] := by decide
theorem wrongName_cut : wrongName [(0, [[9, 8, 7]])] oneClass [66] [9, 8] = none := by decide
/-- A file in pieces has the name between them: "C" where "B" is asked for. -/
theorem wrongName_pieces : wrongName [(0, [[9], [8, 7]])] oneClass [66] [9, 1, 0, 1, 67, 8, 7] = some [67] := by decide
theorem wrongName_pieces_own : wrongName [(0, [[9], [8, 7]])] oneClass [66] [9, 1, 0, 1, 66, 8, 7] = none := by decide
theorem wrongName_pieces_other : wrongName [(0, [[9], [8, 7]])] oneClass [66] [9, 1, 0, 1, 67, 8, 6] = none := by decide
theorem wrongName_pieces_short : wrongName [(0, [[9], [8, 7]])] oneClass [66] [9, 1, 0, 2, 67] = none := by decide

/-! ### Peers outside the program (`Heap.foreignArrival`)

Nobody outside the program connects or sends to it while the tests run: that somebody does
is an answer only the model's other environments give, and what the model makes of it —
which peers a socket hears, what is noted of a datagram and of a connection — no run shows. -/

/-- An environment in which somebody comes when the question's numbers add up to an odd
    number (the port, and 1 for a datagram socket), named by `d` at the question after that
    one, and in which this machine's address towards a peer is `towards`. -/
def peerEnv (d towards : List Nat) : Env :=
  { answer := fun _ what args => if what = "foreign arrival" then args.foldl (· + ·) 0#64 else 0#64,
    hash := fun _ => 0#32, vmProps := [], platformProps := [],
    text := fun k what _ =>
      if what = "foreign peer" then (if k = 1 then .ok d else .error [])
      else if what = "local address towards" then .ok towards else .error [] }

/-- A socket (descriptor 7) with a port, which the program has not closed: for datagrams, or
    listening; for IPv4 alone, or for IPv6 too; with or without an address of its own. -/
def portHeap (dgram v6 : Bool) (port : Nat) (own : List Nat) : Heap :=
  let h := (((({} : Heap).sset 7 "state" (bif dgram then 1 else 2)).sset 7 "dgram" (bif dgram then 1 else 0)).sset 7 "port" port).sset 7 "ipv6"
    (bif v6 then 1 else 0)
  bif own.isEmpty then h else h.ssetAddr 7 "addr" own

/-- What has come to the socket after the environment was asked: the bytes noted of each
    datagram, and how many questions were asked. -/
def arrivals (d : List Nat) (dgram v6 : Bool) (port : Nat) (own : List Nat) : List (List Nat) × Nat :=
  let h := (portHeap dgram v6 port own).foreignArrival (peerEnv d [192, 168, 0, 5]) 7
  ((h.squeue 7).map h.bytesAt, h.asked)

/-- A datagram from 10.0.0.9, port 258, with two bytes: noted as the peer's address, its
    port in two bytes, the bytes; two questions (does somebody come; who). -/
theorem arrival_datagram : arrivals [4, 10, 0, 0, 9, 1, 2, 65, 66] true false 4000 [] = ([[4, 10, 0, 0, 9, 1, 2, 65, 66]], 2) := by decide
/-- The question says what kind of socket asks (here somebody comes when the numbers add up
    to an odd one): with an odd port nobody comes to a datagram socket, and somebody does to
    a listening one; with an even port it is the other way round. -/
theorem arrival_none : arrivals [4, 10, 0, 0, 9, 1, 2, 65, 66] true false 4001 [] = ([], 1) := by decide
theorem arrival_stream_even : arrivals [4, 10, 0, 0, 9, 1, 2] false false 4000 [] = ([], 1) := by decide
theorem arrival_stream_odd : (arrivals [4, 10, 0, 0, 9, 1, 2] false false 4001 []).1.length = 1 := by decide
/-- A datagram without bytes is one; a peer whose description is cut short is none. -/
theorem arrival_empty : arrivals [4, 10, 0, 0, 9, 1, 2] true false 4000 [] = ([[4, 10, 0, 0, 9, 1, 2]], 2) := by decide
theorem arrival_short : arrivals [4, 10, 0, 0, 9, 1] true false 4000 [] = ([], 2) := by decide
/-- The port is two bytes, the high one first; no peer has port 0. -/
theorem arrival_port : arrivals [4, 10, 0, 0, 9, 200, 7, 1] true false 4000 [] = ([[4, 10, 0, 0, 9, 200, 7, 1]], 2) := by decide
theorem arrival_port_low : arrivals [4, 10, 0, 0, 9, 0, 1] true false 4000 [] = ([[4, 10, 0, 0, 9, 0, 1]], 2) := by decide
theorem arrival_port_high : arrivals [4, 10, 0, 0, 9, 1, 0] true false 4000 [] = ([[4, 10, 0, 0, 9, 1, 0]], 2) := by decide
theorem arrival_port_zero : arrivals [4, 10, 0, 0, 9, 0, 0, 1] true false 4000 [] = ([], 2) := by decide
/-- Bytes are bytes; an address is of four bytes, or of sixteen for a socket that has IPv6;
    nobody has the address 0.0.0.0. -/
theorem arrival_byte : arrivals [4, 10, 0, 0, 9, 1, 2, 255] true false 4000 [] = ([[4, 10, 0, 0, 9, 1, 2, 255]], 2) := by decide
theorem arrival_no_byte : arrivals [4, 10, 0, 0, 9, 1, 2, 256] true false 4000 [] = ([], 2) := by decide
theorem arrival_family : arrivals [5, 10, 0, 0, 9, 1, 1, 2, 3] true true 4000 [] = ([], 2) := by decide
theorem arrival_six :
    arrivals ([16, 32] ++ List.replicate 14 0 ++ [1, 1, 2, 9]) true true 4000 [] = ([[16, 32] ++ List.replicate 14 0 ++ [1, 1, 2, 9]], 2) := by
  decide
theorem arrival_six_four : arrivals ([16, 32] ++ List.replicate 14 0 ++ [1, 1, 2, 9]) true false 4000 [] = ([], 2) := by decide
theorem arrival_any : arrivals [4, 0, 0, 0, 0, 1, 2, 9] true false 4000 [] = ([], 2) := by decide
/-- An address of IPv4 in the form of IPv6 is the address of IPv4. -/
theorem arrival_mapped :
    arrivals ([16] ++ List.replicate 10 0 ++ [255, 255, 10, 0, 0, 9, 1, 2, 9]) true true 4000 [] = ([[4, 10, 0, 0, 9, 1, 2, 9]], 2) := by decide
/-- A socket with the loopback address hears the loopback network alone. -/
theorem arrival_loopback_far : arrivals [4, 10, 0, 0, 9, 1, 2, 9] true false 4000 [127, 0, 0, 1] = ([], 2) := by decide
theorem arrival_loopback_near : arrivals [4, 127, 0, 0, 5, 1, 2, 9] true false 4000 [127, 0, 0, 1] = ([[4, 127, 0, 0, 5, 1, 2, 9]], 2) := by decide

/-- The address of this end of a connection from outside, and how many moments the
    environment was asked about (does somebody come; who; this machine's address towards them,
    asked or not; what they will send; how much they will take). -/
def accepted (d towards : List Nat) (v6 : Bool) (own : List Nat) : List (Option (List Nat)) × Nat :=
  let h := (portHeap false v6 4001 own).foreignArrival (peerEnv d towards) 7
  ((h.squeue 7).map fun m => h.saddr m "addr", h.asked)

/-- From the loopback network: the loopback address of the peer's protocol. -/
theorem accepted_loopback : accepted [4, 127, 0, 0, 5, 1, 2] [9, 9, 9, 9] false [] = ([some [127, 0, 0, 1]], 5) := by decide
theorem accepted_loopback_six :
    accepted ([16] ++ List.replicate 15 0 ++ [1, 1, 2]) [9, 9, 9, 9] true [] = ([some (List.replicate 15 0 ++ [1])], 5) := by decide
/-- From elsewhere: the address the environment says, if it is one of the peer's protocol. -/
theorem accepted_towards : accepted [4, 10, 0, 0, 9, 1, 2] [192, 168, 0, 5] false [] = ([some [192, 168, 0, 5]], 5) := by decide
theorem accepted_towards_byte : accepted [4, 10, 0, 0, 9, 1, 2] [192, 168, 0, 255] false [] = ([some [192, 168, 0, 255]], 5) := by decide
theorem accepted_towards_length : accepted [4, 10, 0, 0, 9, 1, 2] [192, 168, 0] false [] = ([], 3) := by decide
theorem accepted_towards_no_byte : accepted [4, 10, 0, 0, 9, 1, 2] [192, 168, 0, 256] false [] = ([], 3) := by decide
theorem accepted_towards_any : accepted [4, 10, 0, 0, 9, 1, 2] [0, 0, 0, 0] false [] = ([], 3) := by decide
/-- A socket with an address of its own: that address. -/
theorem accepted_own : accepted [4, 127, 0, 0, 5, 1, 2] [9, 9, 9, 9] false [127, 0, 0, 1] = ([some [127, 0, 0, 1]], 5) := by decide

/-- What may come from outside: a socket with a port that listens, or that is for datagrams
    and has no peer; not one the program is closing. -/
theorem takes_listening : (portHeap false false 80 []).takesForeign 7 = true := by decide
theorem takes_datagrams : (portHeap true false 80 []).takesForeign 7 = true := by decide
theorem takes_no_port : ((({} : Heap).sset 7 "state" 2).takesForeign 7) = false := by decide
theorem takes_new : ((portHeap false false 80 []).sset 7 "state" 1).takesForeign 7 = false := by decide
theorem takes_connected : ((portHeap true false 80 []).sset 7 "rport" 9).takesForeign 7 = false := by decide
theorem takes_closing : ((portHeap false false 80 []).sset 7 "preclosed" 1).takesForeign 7 = false := by decide
theorem takes_closing_datagrams : ((portHeap true false 80 []).sset 7 "preclosed" 1).takesForeign 7 = false := by decide
theorem takes_other : (portHeap true false 80 []).takesForeign 8 = false := by decide

theorem loopbackNet_four : isLoopbackNet [127, 9, 9, 9] = true := by decide
theorem loopbackNet_six : isLoopbackNet (List.replicate 15 0 ++ [1]) = true := by decide
theorem loopbackNet_other : isLoopbackNet [128, 0, 0, 1] = false := by decide
theorem loopbackNet_length : isLoopbackNet [127, 0, 0, 1, 0] = false := by decide

/-! ### More of the description of the network interfaces (`interfacesOk`) -/

/-- A broadcast address is of four bytes, all there, all bytes; so are the bytes of an address. -/
theorem interfaces_broadcast :
    interfacesOk [1, 2, 108, 111, 1, 1, 1, 4, 127, 0, 0, 1, 0, 8, 4, 127, 255, 255, 255] = true := by decide
theorem interfaces_broadcast_short :
    interfacesOk [1, 2, 108, 111, 1, 1, 1, 4, 127, 0, 0, 1, 0, 8, 4, 127, 255, 255] = false := by decide
theorem interfaces_broadcast_length :
    interfacesOk [1, 2, 108, 111, 1, 1, 1, 4, 127, 0, 0, 1, 0, 8, 2, 127, 255] = false := by decide
theorem interfaces_broadcast_no_byte :
    interfacesOk [1, 2, 108, 111, 1, 1, 1, 4, 127, 0, 0, 1, 0, 8, 4, 127, 255, 255, 256] = false := by decide
theorem interfaces_address_byte : interfacesOk [1, 2, 108, 111, 1, 1, 1, 4, 127, 0, 0, 255, 0, 8, 0] = true := by decide
theorem interfaces_address_no_byte : interfacesOk [1, 2, 108, 111, 1, 1, 1, 4, 127, 0, 0, 256, 0, 8, 0] = false := by decide
/-- A name has at most sixteen characters, all ASCII. -/
theorem interfaces_name_sixteen : interfacesOk ([1, 16] ++ List.replicate 16 97 ++ [1, 1, 0]) = true := by decide
theorem interfaces_name_last : interfacesOk [1, 1, 127, 1, 1, 0] = true := by decide
theorem interfaces_name_first_other : interfacesOk [1, 1, 128, 1, 1, 0] = false := by decide
/-- At most eight addresses, at most eight interfaces. -/
theorem interfaces_eight_addresses :
    interfacesOk ([1, 2, 108, 111, 1, 1, 8] ++ (List.replicate 8 [4, 10, 0, 0, 1, 0, 8, 0]).flatten) = true := by decide
theorem interfaces_eight : interfacesOk ([8] ++ (List.replicate 8 [0, 1, 0, 0]).flatten) = true := by decide
theorem interfaces_nine : interfacesOk ([9] ++ (List.replicate 9 [0, 1, 0, 0]).flatten) = false := by decide

/-! ### More of UTF-8 (`utf8Of`): where the surrogates begin and end -/

theorem utf8_first_pair : utf8Of [55296, 56320] = [240, 144, 128, 128] := by decide
theorem utf8_last_pair : utf8Of [56319, 57343] = [244, 143, 191, 191] := by decide
theorem utf8_before_surrogates : utf8Of [55295] = [237, 159, 191] := by decide
theorem utf8_after_surrogates : utf8Of [57344] = [238, 128, 128] := by decide
/-- A high surrogate before what is no low one: alone; before another high one: alone, and
    the other waits for its low one. -/
theorem utf8_high_then_other : utf8Of [55296, 57344] = [237, 160, 128, 238, 128, 128] := by decide
theorem utf8_high_then_before : utf8Of [55296, 55295] = [237, 160, 128, 237, 159, 191] := by decide
theorem utf8_high_high_low : utf8Of [55296, 56319, 56320] = [237, 160, 128, 244, 143, 176, 128] := by decide
theorem utf8_high_first_high_low : utf8Of [56319, 55296, 56320] = [237, 175, 191, 240, 144, 128, 128] := by decide
theorem utf8_high_last : utf8Of [97, 56319] = [97, 237, 175, 191] := by decide
/-- What comes after a lone high surrogate and is no surrogate waits for nothing. -/
theorem utf8_high_other_low : utf8Of [55296, 97, 56320] = [237, 160, 128, 97, 237, 176, 128] := by decide

/-! ### The order the environment chooses (`envOrder`)

Every order of a class's methods is the environment's to choose; the test environments
choose in one way each. -/

/-- An environment that answers a question about an order with the number in the question's
    text: `answers[t]` for "order t". -/
def orderEnv (answers : List Nat) : Env :=
  { answer := fun _ what _ => BitVec.ofNat 64 (((List.range answers.length).find? fun t => what = "order " ++ toString t).elim 0 fun t => answers.getD t 0),
    hash := fun _ => 0#32, vmProps := [], platformProps := [] }

/-- The last place takes the element the first answer names among all, the place before it
    the one the second answer names among those before, and so on. -/
theorem envOrder_as_is : envOrder (orderEnv [3, 2, 1, 0]) 0 #[10, 20, 30, 40] = #[10, 20, 30, 40] := by decide
theorem envOrder_first : envOrder (orderEnv [0, 0, 0, 0]) 0 #[10, 20, 30, 40] = #[20, 30, 40, 10] := by decide
theorem envOrder_mixed : envOrder (orderEnv [1, 0, 1, 0]) 0 #[10, 20, 30, 40] = #[30, 40, 10, 20] := by decide
theorem envOrder_wraps : envOrder (orderEnv [7, 7, 7, 7]) 0 #[10, 20, 30, 40] = #[10, 30, 20, 40] := by decide
theorem envOrder_one : envOrder (orderEnv [5]) 0 #[10] = #[10] := by decide
theorem envOrder_none : envOrder (orderEnv []) 0 (#[] : Array Nat) = #[] := by decide
/-- All the answers are answers to the question whose number it is given. -/
theorem envOrder_question :
    envOrder { answer := fun k _ _ => BitVec.ofNat 64 k, hash := fun _ => 0#32, vmProps := [], platformProps := [] } 5 #[10, 20, 30, 40]
      = #[10, 40, 30, 20] := by decide

/-! ### Addresses and ports that sockets of the program have (`addrOverlap`, `Heap.portTaken`) -/

/-- Two local addresses have an address in common: the same; two wildcard addresses; a
    wildcard address and an address of its protocol — the wildcard address of a socket for
    IPv6 stands for the addresses of both protocols. -/
theorem overlap_same : addrOverlap [127, 0, 0, 1] false [127, 0, 0, 1] false = true := by decide
theorem overlap_mapped : addrOverlap (List.replicate 10 0 ++ [255, 255, 127, 0, 0, 1]) true [127, 0, 0, 1] false = true := by decide
theorem overlap_other : addrOverlap [127, 0, 0, 1] false [127, 0, 0, 2] false = false := by decide
theorem overlap_other_six : addrOverlap [127, 0, 0, 1] true [10, 0, 0, 1] true = false := by decide
theorem overlap_wildcards : addrOverlap [0, 0, 0, 0] false (List.replicate 16 0) false = true := by decide
theorem overlap_wildcard_four : addrOverlap [0, 0, 0, 0] false [127, 0, 0, 1] false = true := by decide
theorem overlap_wildcard_four_six : addrOverlap [0, 0, 0, 0] false (List.replicate 15 0 ++ [1]) true = false := by decide
theorem overlap_wildcard_six : addrOverlap (List.replicate 16 0) true (List.replicate 15 0 ++ [1]) true = true := by decide
theorem overlap_four_wildcard : addrOverlap [127, 0, 0, 1] false [0, 0, 0, 0] false = true := by decide
theorem overlap_six_wildcard_four : addrOverlap (List.replicate 15 0 ++ [1]) true [0, 0, 0, 0] false = false := by decide
theorem overlap_six_wildcard : addrOverlap (List.replicate 15 0 ++ [1]) true (List.replicate 16 0) true = true := by decide

/-- Two sockets, 7 and 8: socket 8 has port 80 and is in a state (1 new, 2 listening, 5
    closed, 6 gone to another descriptor) and of a kind; socket 7 is of a kind. -/
def twoSockets (state : Nat) (dgram8 dgram7 : Bool) : Heap :=
  (((({} : Heap).sset 8 "state" state).sset 8 "port" 80).sset 8 "dgram" (bif dgram8 then 1 else 0)).sset 7 "state" 1 |>.sset 7 "dgram"
    (bif dgram7 then 1 else 0)

/-- A port is taken by another open socket of the same kind that has it. -/
theorem port_taken : (twoSockets 2 false false).portTaken 7 80 = true := by decide
theorem port_taken_datagrams : (twoSockets 1 true true).portTaken 7 80 = true := by decide
theorem port_own : (twoSockets 2 false false).portTaken 8 80 = false := by decide
theorem port_closed : (twoSockets 5 false false).portTaken 7 80 = false := by decide
theorem port_gone : (twoSockets 6 false false).portTaken 7 80 = false := by decide
theorem port_other_kind : (twoSockets 1 true false).portTaken 7 80 = false := by decide
theorem port_other_kind_stream : (twoSockets 2 false true).portTaken 7 80 = false := by decide
theorem port_other : (twoSockets 2 false false).portTaken 7 81 = false := by decide

/-! ### Binding a port (`sockBind`)

Whether a port no socket of the program has is free is the environment's word, and so is
which options of a socket let it share an address or a port: the test environments say
what the machine of the tests says. -/

/-- Reflective data of a program that has the model's class for network exceptions (class 0,
    every method of it method 1), and nothing else. -/
def netMeta : Meta :=
  { declared := fun _ _ => some 1, declaring := fun _ => none, simpleName := fun _ => none, enclosing := fun _ => none,
    fields := fun _ => [], execs := fun _ => [], classFlags := fun _ => 0, nestHost := fun _ => none,
    imageHas := fun _ _ => false, imageData := fun _ _ => none, otherClass := fun _ => none,
    classNamed := fun s => if s = "java/net/ModelNet" then some 0 else none }

/-- An environment that answers `x` when asked whether a port is in use.  (The sockets here
    have no options set by number: which of those lets sockets share a port or reuse an
    address is not asked.) -/
def bindEnv (x : Nat) : Env :=
  { answer := fun _ what _ => if what = "port in use" then BitVec.ofNat 64 x else 0#64,
    hash := fun _ => 0#32, vmProps := [], platformProps := [] }

/-- What binding socket 7 comes to: how it ends, the port the socket has then, and how many
    questions the environment was asked. -/
def bindOutcome (r : NativeResult) : String × Option Nat × Nat :=
  match r with
  | .ret _ h => ("bound", h.sget 7 "port", h.asked)
  | .call _ _ h => ("throws", h.sget 7 "port", h.asked)
  | .fail (.unsupported what) => (what, none, 0)
  | _ => ("other", none, 0)

/-- Socket 7, new; `reuse7`: made with `SO_REUSEADDR`. -/
def newSocket (dgram reuse7 : Bool) : Heap :=
  let h := (({} : Heap).sset 7 "state" 1).sset 7 "dgram" (bif dgram then 1 else 0)
  bif reuse7 then h.sset 7 "reuse" 1 else h

/-- The same with socket 8, which has port 8080 at an address, in a state (1 new or for
    datagrams, 2 listening, 3 connected), made with `SO_REUSEADDR` or not. -/
def withHolder (h : Heap) (dgram : Bool) (state : Nat) (addr : List Nat) (reuse8 : Bool) : Heap :=
  let h := ((((h.sset 8 "state" state).sset 8 "dgram" (bif dgram then 1 else 0)).sset 8 "port" 8080).ssetAddr 8 "addr" addr)
  bif reuse8 then h.sset 8 "reuse" 1 else h

/-- A port nobody in the program has: free, in use, or refused, as the environment says
    (one of three answers); one question. -/
theorem bind_free : bindOutcome (sockBind (bindEnv 0) netMeta (newSocket false false) 7 [127, 0, 0, 1] 8080) = ("bound", some 8080, 1) := by decide
theorem bind_in_use : bindOutcome (sockBind (bindEnv 1) netMeta (newSocket false false) 7 [127, 0, 0, 1] 8080) = ("throws", none, 1) := by decide
theorem bind_refused :
    bindOutcome (sockBind (bindEnv 2) netMeta (newSocket false false) 7 [127, 0, 0, 1] 8080)
      = ("a port the system refuses for another reason than its being in use", none, 0) := by decide
theorem bind_free_again : bindOutcome (sockBind (bindEnv 3) netMeta (newSocket false false) 7 [0, 0, 0, 0] 8080) = ("bound", some 8080, 1) := by decide
theorem bind_in_use_again : bindOutcome (sockBind (bindEnv 4) netMeta (newSocket false false) 7 [0, 0, 0, 0] 8080) = ("throws", none, 1) := by decide

/-- A port a listening socket of the program has at the same address: in use, whatever the
    environment would say of the port. -/
theorem bind_held : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false false) false 2 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("throws", none, 1) := by decide
theorem bind_held_reuse : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false true) false 2 [127, 0, 0, 1] true) 7 [127, 0, 0, 1] 8080)
    = ("throws", none, 1) := by decide
/-- Against a socket that does not listen (a datagram socket, a new stream socket), two
    sockets that both reuse addresses are the system's as well. -/
theorem bind_datagrams_reuse_both : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket true true) true 1 [127, 0, 0, 1] true) 7 [127, 0, 0, 1] 8080)
    = ("binding a port that another socket of the program has, with options that leave it to the system", none, 0) := by decide
theorem bind_datagrams_reuse_one : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket true true) true 1 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("throws", none, 1) := by decide
theorem bind_new_reuse_both : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false true) false 1 [127, 0, 0, 1] true) 7 [127, 0, 0, 1] 8080)
    = ("binding a port that another socket of the program has, with options that leave it to the system", none, 0) := by decide
/-- Two wildcard addresses are one address. -/
theorem bind_wildcards : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket true true) true 1 (List.replicate 16 0) false) 7 [0, 0, 0, 0] 8080)
    = ("throws", none, 1) := by decide
/-- At another address (one of the two the wildcard), a socket that reuses addresses: the
    system's. -/
theorem bind_other_reuse : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false true) false 2 [127, 0, 0, 1] false) 7 [0, 0, 0, 0] 8080)
    = ("binding a port that another socket of the program has, with options that leave it to the system", none, 0) := by decide
/-- Addresses without an address in common, sockets of the other kind, and closed sockets are
    not in the way: the environment's word. -/
theorem bind_apart : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false false) false 2 [127, 0, 0, 1] false) 7 (List.replicate 15 0 ++ [1]) 8080)
    = ("bound", some 8080, 1) := by decide
theorem bind_other_kind : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false false) true 1 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("bound", some 8080, 1) := by decide
theorem bind_closed : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false false) false 5 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("bound", some 8080, 1) := by decide
theorem bind_gone : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false false) false 6 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("bound", some 8080, 1) := by decide
/-- If only connections have the port (their listener is closed), a socket that reuses
    addresses may have it where the system lets it: the environment's word, at a second
    question. -/
theorem bind_connections : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false true) false 3 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("bound", some 8080, 2) := by decide
theorem bind_connections_in_use : bindOutcome (sockBind (bindEnv 1) netMeta (withHolder (newSocket false true) false 3 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("throws", none, 2) := by decide
theorem bind_connections_no_reuse : bindOutcome (sockBind (bindEnv 0) netMeta (withHolder (newSocket false false) false 3 [127, 0, 0, 1] false) 7 [127, 0, 0, 1] 8080)
    = ("throws", none, 1) := by decide
/-- Only the wildcard address and the loopback address; a socket is bound once. -/
theorem bind_elsewhere : bindOutcome (sockBind (bindEnv 0) netMeta (newSocket false false) 7 [10, 0, 0, 1] 8080)
    = ("binding a socket to an address other than the wildcard and the loopback address", none, 0) := by decide
theorem bind_twice : bindOutcome (sockBind (bindEnv 0) netMeta ((newSocket false false).sset 7 "port" 9) 7 [127, 0, 0, 1] 8080)
    = ("binding a socket that is bound", none, 0) := by decide

/-! ### Memory outside the Java heap that was not written (`notWritten`)

A JVM promises nothing about new memory; a program that reads it before writing it reads
what the model does not know, and the model says so. -/

/-- The result of `Unsafe.allocateMemory(n)` on the empty heap: the heap, and the address. -/
def allocated (n : Nat) : Option (Heap × I64) :=
  match unsafeCall netMeta oneClass "allocateMemory0" [.ref .null, .long (BitVec.ofNat 64 n)] ({} : Heap) with
  | some (.ret (some (.long a)) h) => some (h, a)
  | _ => none

/-- A byte read from new memory, as a number; `none` where the model has no answer. -/
def readByte (h : Heap) (a : I64) : Option Value :=
  match unsafeGet netMeta oneClass h .byte .null a with
  | .ok v => some v
  | .error _ => none

/-- New memory has no byte the model knows — neither its first nor its last. -/
theorem memory_new : ((allocated 4).bind fun x => readByte x.1 x.2) = none := by decide
theorem memory_new_last : ((allocated 4).bind fun x => readByte x.1 (x.2 + 3#64)) = none := by decide
/-- A byte that was written is there; the bytes beside it are still not. -/
theorem memory_written :
    ((allocated 4).bind fun x => match unsafePut netMeta oneClass x.1 .byte .null (x.2 + 1#64) (.int 200#32) with
      | .ok h => some (readByte h (x.2 + 1#64), readByte h x.2, readByte h (x.2 + 2#64))
      | .error _ => none) = some (some (.int 0xFFFFFFC8#32), none, none) := by decide
/-- A number of several bytes is there when all its bytes were written. -/
theorem memory_part :
    ((allocated 4).bind fun x => match unsafePut netMeta oneClass x.1 .short .null x.2 (.int 0x1234#32) with
      | .ok h => some (match unsafeGet netMeta oneClass h .short .null x.2 with | .ok v => some v | .error _ => none,
                       match unsafeGet netMeta oneClass h .int .null x.2 with | .ok v => some v | .error _ => none)
      | .error _ => none) = some (some (.int 0x1234#32), none) := by decide
/-- A block ends where it was asked to end. -/
theorem memory_end :
    ((allocated 4).map fun x => (match unsafePut netMeta oneClass x.1 .byte .null (x.2 + 3#64) (.int 1#32) with | .ok _ => true | .error _ => false,
                                 match unsafePut netMeta oneClass x.1 .byte .null (x.2 + 4#64) (.int 1#32) with | .ok _ => true | .error _ => false))
      = some (true, false) := by decide
/-- The address of a block tells the block: the second block of a program is not the first. -/
theorem memory_second :
    ((allocated 4).bind fun x =>
      match unsafeCall netMeta oneClass "allocateMemory0" [.ref .null, .long 4#64] x.1 with
      | some (.ret (some (.long a)) _) => some (x.2.toNat, a.toNat)
      | _ => none) = some (2 ^ 52, 2 ^ 52 + 2 ^ 32) := by decide
/-- A block that is made longer: the heap, the new address and the old one. -/
def longer : Option (Heap × I64 × I64) :=
  (allocated 2).bind fun x =>
    match unsafePut netMeta oneClass x.1 .byte .null x.2 (.int 7#32) with
    | .ok h =>
      (match unsafeCall netMeta oneClass "reallocateMemory0" [.ref .null, .long x.2, .long 5#64] h with
       | some (.ret (some (.long a)) h') => some (h', a, x.2)
       | _ => none)
    | .error _ => none

/-- It keeps what was written; what is new in it was not written; the old block is gone. -/
theorem memory_longer :
    (longer.map fun x => [readByte x.1 x.2.1, readByte x.1 (x.2.1 + 1#64), readByte x.1 (x.2.1 + 4#64), readByte x.1 x.2.2])
      = some [some (.int 7#32), none, none, none] := by decide
/-- It is as long as was asked. -/
theorem memory_longer_end :
    (longer.map fun x => (match unsafePut netMeta oneClass x.1 .byte .null (x.2.1 + 4#64) (.int 1#32) with | .ok _ => true | .error _ => false,
                          match unsafePut netMeta oneClass x.1 .byte .null (x.2.1 + 5#64) (.int 1#32) with | .ok _ => true | .error _ => false))
      = some (true, false) := by decide
/-- The mark is no byte: in an array of the program it is a number like any other. -/
theorem memory_mark_bytes : (HeapObj.iarr .byte #[notWritten, 5#32]).byteAt? 0 = none := by decide
theorem memory_mark_beside : (HeapObj.iarr .byte #[notWritten, 5#32]).byteAt? 1 = some 5 := by decide
theorem memory_mark_int : (HeapObj.iarr .int #[notWritten]).byteAt? 1 = some 1 := by decide
theorem memory_mark_short : (HeapObj.iarr .short #[notWritten]).byteAt? 0 = some 0 := by decide
/-- The bytes of the elements of a `long[]`, the low one first. -/
theorem bytes_of_longs_low : (HeapObj.larr false #[0x0807060504030201#64, 0x100F0E0D0C0B0A09#64]).byteAt? 7 = some 8 := by decide
theorem bytes_of_longs_next : (HeapObj.larr false #[0x0807060504030201#64, 0x100F0E0D0C0B0A09#64]).byteAt? 9 = some 10 := by decide
theorem bytes_of_longs_end : (HeapObj.larr false #[0x0807060504030201#64, 0x100F0E0D0C0B0A09#64]).byteAt? 16 = none := by decide
/-- A string that ends before memory that was not written is a string; one that runs into
    such memory is none. -/
theorem memory_string :
    ((allocated 3).bind fun x => (x.1.writeBytes 0 0 [65, 0]).bind fun h => cstring h x.2.toNat) = some [65] := by decide
theorem memory_string_open :
    ((allocated 3).bind fun x => (x.1.writeBytes 0 0 [65, 66]).bind fun h => cstring h x.2.toNat) = none := by decide

/-! ### Keep-alive options and hardware addresses

Which keep-alive values a system refuses, and what hardware address an interface has, are
the system's: the tests see the values of one machine. -/

/-- What setting a keep-alive option of socket 7 comes to: the value the socket has then, or
    why the model has none. -/
def keepSet (h : Heap) (v : I32) : String × Option Nat :=
  match keepAliveSet h 7#32 "keep-alive idle" v with
  | .ret _ h' => ("set", h'.sget 7 "keep-alive idle")
  | .fail (.unsupported what) => (what, none)
  | _ => ("other", none)

/-- The values from 1 to 32767 are set; others are the system's to refuse. -/
theorem keep_least : keepSet (newSocket false false) 1#32 = ("set", some 1) := by decide
theorem keep_most : keepSet (newSocket false false) 32767#32 = ("set", some 32767) := by decide
theorem keep_none : keepSet (newSocket false false) 0#32 = ("a keep-alive value that a system may refuse", none) := by decide
theorem keep_negative : keepSet (newSocket false false) (-1#32) = ("a keep-alive value that a system may refuse", none) := by decide
theorem keep_more : keepSet (newSocket false false) 32768#32 = ("a keep-alive value that a system may refuse", none) := by decide
/-- Of a connection socket: not of a datagram socket, not of what is no socket. -/
theorem keep_datagrams :
    keepSet (newSocket true false) 5#32 = ("a keep-alive option of a socket that is no connection socket", none) := by decide
theorem keep_no_socket : keepSet ({} : Heap) 5#32 = ("a descriptor that is no socket of the model", none) := by decide

/-- A keep-alive option read: the value and the number of questions asked. -/
def keepGet (h : Heap) : String × Option Value × Nat :=
  match keepAliveGet twoEnv h 7#32 "keep-alive idle" with
  | .ret v h' => ("read", v, h'.asked)
  | .fail (.unsupported what) => (what, none, 0)
  | _ => ("other", none, 0)

/-- What the program has set, without a question; the environment's, with one. -/
theorem keep_read_set : keepGet ((newSocket false false).sset 7 "keep-alive idle" 60) = ("read", some (.int 60#32), 0) := by decide
theorem keep_read_own : keepGet (newSocket false false) = ("read", some (.int 2#32), 1) := by decide
theorem keep_read_datagrams :
    keepGet (newSocket true false) = ("a keep-alive option of a socket that is no connection socket", none, 0) := by decide
theorem keep_read_no_socket : keepGet ({} : Heap) = ("a descriptor that is no socket of the model", none, 0) := by decide

/-- An environment in which every interface has the hardware address `mac`. -/
def macEnv (mac : List Nat) : Env :=
  { answer := fun _ _ _ => 0#64, hash := fun _ => 0#32, vmProps := [], platformProps := [],
    text := fun _ what _ => if what = "hardware address of interface" then .ok mac else .error [] }

/-- The hardware address the program gets (none: `null`), and the number of questions. -/
def macOf (env : Env) : Option (Option (List Nat) × Nat) :=
  match netCall env netMeta oneClass "java/net/NetworkInterface.getMacAddr0:([BLjava/lang/String;I)[B"
      [.ref .null, .ref .null, .int 1#32] ({} : Heap) with
  | some (.ret (some (.ref (.addr a))) h) => some (some (h.bytesAt a), h.asked)
  | some (.ret (some (.ref .null)) h) => some (none, h.asked)
  | _ => none

/-- Six bytes that are not all zero are a hardware address; anything else is none. -/
theorem mac_six : macOf (macEnv [0, 27, 99, 255, 1, 2]) = some (some [0, 27, 99, 255, 1, 2], 1) := by decide
theorem mac_zero : macOf (macEnv [0, 0, 0, 0, 0, 0]) = some (none, 1) := by decide
theorem mac_five : macOf (macEnv [1, 2, 3, 4, 5]) = some (none, 1) := by decide
theorem mac_seven : macOf (macEnv [1, 2, 3, 4, 5, 6, 7]) = some (none, 1) := by decide
theorem mac_no_byte : macOf (macEnv [1, 2, 3, 4, 5, 256]) = some (none, 1) := by decide
theorem mac_none : macOf twoEnv = some (none, 1) := by decide

/-! ### Names of one file (`plainUnit`, `foldUnit`, `Heap.fsSpell`)

Whether two names are names of one file is the volume's: the machine of the tests has one
volume, which takes `a` and `A` for one name. -/

/-- The plain characters: ASCII; the letters of Latin-1 from `À` on, but not `ß` (which a
    volume may take for `ss`); the ideographs of the first blocks; the syllables of Hangul. -/
theorem plain_ascii : ([0, 65, 127].map plainUnit, [128, 160, 181, 191].map plainUnit) = ([true, true, true], [false, false, false, false]) := by decide
theorem plain_latin : ([192, 214, 215, 222, 224, 255].map plainUnit, [223, 256, 305].map plainUnit) = ([true, true, true, true, true, true], [false, false, false]) := by decide
theorem plain_ideographs :
    ([13312, 19893, 19968, 40869].map plainUnit, [13311, 19894, 19967, 40870, 12354, 63744].map plainUnit)
      = ([true, true, true, true], [false, false, false, false, false, false]) := by decide
theorem plain_hangul : ([44032, 55203].map plainUnit, [44031, 55204, 4352, 55296].map plainUnit) = ([true, true], [false, false, false, false]) := by decide
/-- A mark by itself, a ligature, a character with a twin (the Kelvin sign) are not plain. -/
theorem plain_not : [769, 64257, 8490, 8364].map plainUnit = [false, false, false, false] := by decide
theorem plain_name : (plainName [99, 97, 102, 233], plainName [99, 97, 102, 101, 769], plainName []) = (true, false, true) := by decide

/-- Capital letters as small ones: `A`–`Z`, `À`–`Þ` without `×`; nothing else changes. -/
theorem fold_ascii : [64, 65, 90, 91, 97, 122].map foldUnit = [64, 97, 122, 91, 97, 122] := by decide
theorem fold_latin : [191, 192, 214, 215, 216, 222, 223, 224, 255].map foldUnit = [191, 224, 246, 215, 248, 254, 223, 224, 255] := by decide
theorem fold_others : [256, 19968, 44032].map foldUnit = [256, 19968, 44032] := by decide

/-- A directory `/d` in which the program has made what the names say, and removed `gone`. -/
def namesHeap (files : List (List Nat)) (gone : List (List Nat)) : Heap :=
  let h := files.foldl (fun (acc : Heap) n => acc.fsRecord ([47, 100, 47] ++ n) "file" 0) ({} : Heap)
  gone.foldl (fun (acc : Heap) n => acc.fsRecord ([47, 100, 47] ++ n) "gone" 0) h

/-- The names the program has made or removed in a directory — not those in another, or below. -/
theorem own_names : (namesHeap [[97], [98, 99]] [[120]]).fsOwnNames [[100]] = [[120], [98, 99], [97]] := by decide
theorem own_names_elsewhere : (namesHeap [[97]] []).fsOwnNames [[101]] = [] := by decide
theorem own_names_above : (namesHeap [[97]] []).fsOwnNames [] = [] := by decide
theorem own_names_below : ((namesHeap [[97]] []).fsRecord [47, 100, 47, 115, 47, 116] "file" 0).fsOwnNames [[100]] = [[97]] := by decide
theorem own_names_root : (({} : Heap).fsRecord [47, 114] "dir" 0).fsOwnNames [] = [[114]] := by decide

/-- The very name; a name in a directory where the program has made nothing. -/
theorem spell_same : (namesHeap [[97, 98]] []).fsSpell true [[100]] [97, 98] = some [97, 98] := by decide
theorem spell_empty : ({} : Heap).fsSpell true [[100]] [233, 769] = some [233, 769] := by decide
/-- Another case of the letters: the name that is there, on a volume that takes them for
    one; a name of its own on another. -/
theorem spell_case : (namesHeap [[97, 98]] []).fsSpell true [[100]] [65, 66] = some [97, 98] := by decide
theorem spell_case_exact : (namesHeap [[97, 98]] []).fsSpell false [[100]] [65, 66] = some [65, 66] := by decide
theorem spell_case_latin : (namesHeap [[99, 233]] []).fsSpell true [[100]] [67, 201] = some [99, 233] := by decide
theorem spell_case_gone : (namesHeap [] [[97, 98]]).fsSpell true [[100]] [65, 66] = some [97, 98] := by decide
theorem spell_other : (namesHeap [[97, 98]] []).fsSpell true [[100]] [97, 99] = some [97, 99] := by decide
theorem spell_ideographs : (namesHeap [[26085, 26412]] []).fsSpell true [[100]] [26085, 35486] = some [26085, 35486] := by decide
/-- A name with other characters, where the program has made something; a plain name where
    the program has made something of such a name: the volume's. -/
theorem spell_mark : (namesHeap [[99, 233]] []).fsSpell true [[100]] [99, 101, 769] = none := by decide
theorem spell_mark_exact : (namesHeap [[99, 233]] []).fsSpell false [[100]] [99, 101, 769] = none := by decide
theorem spell_beside_mark : (namesHeap [[99, 101, 769]] []).fsSpell true [[100]] [120] = none := by decide
theorem spell_kelvin : (namesHeap [[107]] []).fsSpell true [[100]] [8490] = none := by decide

/-! ### A directory under a new name (`Heap.fsMoveTree`, `renameDir`), links without end -/

/-- The paths of the records of one kind, as lists of characters. -/
def recorded (h : Heap) (kind : String) : List (List Char) :=
  h.named.filterMap fun e => bif (kind.toList ++ [' ']).isPrefixOf e.1.toList then some (e.1.toList.drop (kind.toList.length + 1)) else none

/-- The directory `/d` with a file `f`, a directory `s` with a file `g` in it, and beside it
    `/d2` and `/e` (all of the program's making), as the model records them. -/
def treeHeap : Heap :=
  { named := [("mode /d/s", 448), ("dir /e", 0), ("dir /d2", 0), ("file /d/s/g", 0), ("dir /d/s", 0), ("file /d/f", 0), ("dir /d", 0)] }

/-- What is recorded by the directory's path and below it goes to the new path — the
    directory, what it holds at any depth, what is kept about them; a name that only begins
    like the directory's stays. -/
theorem move_dirs : recorded (treeHeap.fsMoveTree [47, 100] [47, 101, 47, 120]) "dir" = ["/e".toList, "/d2".toList, "/e/x/s".toList, "/e/x".toList] := by decide
theorem move_files : recorded (treeHeap.fsMoveTree [47, 100] [47, 101, 47, 120]) "file" = ["/e/x/s/g".toList, "/e/x/f".toList] := by decide
theorem move_modes : recorded (treeHeap.fsMoveTree [47, 100] [47, 101, 47, 120]) "mode" = ["/e/x/s".toList] := by decide
theorem move_inner : recorded (treeHeap.fsMoveTree [47, 100, 47, 115] [47, 116]) "file" = ["/t/g".toList, "/d/f".toList] := by decide

/-- What moving the directory `p` to `q` comes to: the directories and files there are then,
    or the system's error; `none`: outside the model. -/
def moved (h : Heap) (p q : List Nat) : Option (String ⊕ (List (List Char) × List (List Char) × List (List Char))) :=
  (renameDir twoEnv h p q).map fun r =>
    match r with
    | .ok h' => .inr (recorded h' "dir", recorded h' "file", recorded h' "gone")
    | .error (e, _) => .inl e

/-- To a free name; onto an empty directory of the program's; not onto one that holds
    something, not into itself; to its own name: nothing happens. -/
theorem rename_free : moved treeHeap [47, 100, 47, 115] [47, 101, 47, 116] = some (.inr (["/e".toList, "/d2".toList, "/e/t".toList, "/d".toList], ["/e/t/g".toList, "/d/f".toList], ["/d/s".toList])) := by decide
theorem rename_onto_empty : moved treeHeap [47, 100, 47, 115] [47, 101] = some (.inr (["/d2".toList, "/e".toList, "/d".toList], ["/e/g".toList, "/d/f".toList], ["/d/s".toList])) := by decide
theorem rename_onto_full : moved treeHeap [47, 101] [47, 100] = some (.inl "ENOTEMPTY") := by decide
theorem rename_into_itself : moved treeHeap [47, 100] [47, 100, 47, 115, 47, 122] = some (.inl "EINVAL") := by decide
theorem rename_beside : (moved treeHeap [47, 100] [47, 100, 50, 47, 122]).map (fun r => r.isRight) = some true := by decide
theorem rename_same : moved treeHeap [47, 100] [47, 100] = some (.inr (["/e".toList, "/d2".toList, "/d/s".toList, "/d".toList], ["/d/s/g".toList, "/d/f".toList], [])) := by decide
theorem rename_onto_file : moved treeHeap [47, 101] [47, 100, 47, 102] = some (.inl "ENOTDIR") := by decide
theorem rename_no_parent : moved treeHeap [47, 101] [47, 100, 47, 110, 47, 122] = some (.inl "ENOENT") := by decide
/-- A directory the program did not make holds what the environment says, by its path. -/
theorem rename_not_own : moved ({} : Heap) [47, 100] [47, 101] = none := by decide

/-- A walk through links that lead to each other has no end (the system's ELOOP); a walk
    that comes to a name the model cannot spell says so; another gives the path. -/
def linksHeap : Heap :=
  let a := (({} : Heap).newBytes [98]).2          -- "b" at 0
  let b := (a.newBytes [97]).2                    -- "a" at 1
  ((b.fsRecord [47, 97] "link" 0).fsRecord [47, 98] "link" 1).fsRecord [47, 99, 233] "file" 0
/-- Where a walk from the root comes to (`last`: with a link at the end followed), or why
    it comes nowhere (true: links without end). -/
def walked (name : List Nat) (last : Bool) : Option (List Nat) × Option Bool :=
  match linksHeap.fsPath true [47] name last with
  | .ok p => (some p, none)
  | .error loop => (none, some loop)

/-- (Links that lead to each other: however far the walk goes — here forty steps; a path is
    given 4096 —, it is not at an end.) -/
theorem walk_loop :
    (match linksHeap.fsWalk true 40 true [] [[97]] with | .ok _ => none | .error loop => some loop) = some true := by decide
theorem walk_link_itself : walked [97] false = (some [47, 97], none) := by decide
theorem walk_unclear : walked [99, 101, 769] true = (none, some false) := by decide
theorem walk_plain : walked [120, 47, 46, 47, 121, 47, 46, 46, 47, 122] true = (some [47, 120, 47, 122], none) := by decide

/-- The number of the error EPERM is 1, whatever constants the program has. -/
theorem eperm : unixConst netMeta "EPERM" = some 1 := by decide

/-! ### The order of a directory's names (`listed`)

A file system gives the names of a directory in an order of its own; the tests see the order
of one, and sort what they print. -/

/-- Any order, as the environment chooses: also one that is not the model's own order begun
    somewhere else. -/
theorem listed_other : listed (orderEnv [2, 0, 0]) 0 [1, 2, 3] = [2, 1, 3] := by decide
theorem listed_as_is : listed (orderEnv [2, 1, 0]) 0 [1, 2, 3] = [1, 2, 3] := by decide
theorem listed_reversed : listed (orderEnv [0, 1, 0]) 0 [1, 2, 3] = [3, 2, 1] := by decide
/-- One name, or none, is in its order. -/
theorem listed_one : listed (orderEnv [5]) 0 [7] = [7] := by decide
theorem listed_none : listed (orderEnv []) 0 ([] : List Nat) = [] := by decide
theorem listed_two : listed (orderEnv [0, 0]) 0 [1, 2] = [2, 1] := by decide

/-- How many questions a new stream of the names in a directory of the program's asks: one
    for the order of two names or more, none for the order of one. -/
def streamAsks (names : List (List Nat)) : Nat :=
  match dirStream twoEnv ((namesHeap names []).fsRecord [47, 100] "dir" 0) [47, 100] with
  | .ret _ h => h.asked
  | _ => 99
theorem stream_one : streamAsks [[97]] = 0 := by decide
theorem stream_two : streamAsks [[97], [98]] = 1 := by decide
theorem stream_none : streamAsks [] = 0 := by decide

/-! ### Permissions of what is made, times once given, what the system says of itself -/

/-- What the mask of the process leaves of the permissions asked for: the usual mask takes
    writing away from the group and from others; only the nine permission bits count. -/
theorem made_file : madeMode twoEnv 438 = 420 := by decide
theorem made_dir : madeMode twoEnv 511 = 493 := by decide
theorem made_more_bits : madeMode twoEnv 1023 = 493 := by decide
theorem made_no_mask : madeMode { twoEnv with umask := 0 } 438 = 438 := by decide
theorem made_mask_bits : madeMode { twoEnv with umask := 530 } 438 = 420 := by decide
theorem made_all_masked : madeMode { twoEnv with umask := 511 } 511 = 0 := by decide

/-- The times of the last modification and of the making that the environment gives at a
    `stat` are kept for the file (seconds and nanoseconds, as nanoseconds: `stampNat`) — not for a file
    that is mapped into memory, and not in place of a time that is kept already. -/
theorem stat_keeps_modified :
    ((({} : Heap).statInto kindEnv oneClass 0 [47, 97] .file 3 5).named.lookup "mtime@5") = some (stampNat 1000000006) := by decide
theorem stat_keeps_made :
    ((({} : Heap).statInto kindEnv oneClass 0 [47, 97] .file 3 5).named.lookup "btime@5") = some (stampNat 3000000008) := by decide
theorem stat_keeps_not_access :
    ((({} : Heap).statInto kindEnv oneClass 0 [47, 97] .file 3 5).named.lookup "atime@5") = none := by decide
theorem stat_mapped :
    ((({ named := [("mapped@5", 0)] } : Heap).statInto kindEnv oneClass 0 [47, 97] .file 3 5).named.lookup "mtime@5") = none := by decide
theorem stat_kept_already :
    ((({ named := [("mtime@5", 77)] } : Heap).statInto kindEnv oneClass 0 [47, 97] .file 3 5).named.lookup "mtime@5") = some 77 := by decide
theorem stat_keeps_by_path :
    ((({} : Heap).statInto kindEnv oneClass 0 [47, 97] .dir 0).named.lookup "mtime /a") = some (stampNat 1000000006) := by decide

/-- 2^28 bytes are held one by one; one more is outside the model. -/
theorem long_most : tooLong (2 ^ 28) = false := by decide
theorem long_more : tooLong (2 ^ 28 + 1) = true := by decide

/-- An environment that says of the system's load what `says` (an even number: it has
    numbers), and gives the number `bits` at every question for one. -/
def loadEnv (says bits : Nat) : Env :=
  { answer := fun k what _ => if what = "load average" then BitVec.ofNat 64 says else BitVec.ofNat 64 (bits + k),
    hash := fun _ => 0#32, vmProps := [], platformProps := [] }

/-- What asking for `n` numbers into an array of `size` comes to: the result, the array, and
    the number of questions. -/
def loads (says bits : Nat) (n : I32) (size : Nat) : Option (Value × List I64 × Nat) :=
  match loadAverage (loadEnv says bits) (({} : Heap).alloc (.larr true (Array.replicate size 9#64))) 0 n with
  | .ret (some v) h => (match h.get? 0 with | some (.larr _ d) => some (v, d.toList, h.asked) | _ => none)
  | _ => none

/-- Up to three numbers, as many as are asked for and as the array takes, each at a question
    of its own after the first; or none. -/
theorem loads_three : loads 0 100 3#32 4 = some (.int 3#32, [101#64, 102#64, 103#64, 9#64], 4) := by decide
theorem loads_one : loads 0 100 1#32 4 = some (.int 1#32, [101#64, 9#64, 9#64, 9#64], 2) := by decide
theorem loads_more : loads 0 100 7#32 4 = some (.int 3#32, [101#64, 102#64, 103#64, 9#64], 4) := by decide
theorem loads_short : loads 0 100 3#32 2 = some (.int 2#32, [101#64, 102#64], 3) := by decide
theorem loads_none : loads 1 100 3#32 4 = some (.int (-1#32), [9#64, 9#64, 9#64, 9#64], 1) := by decide
/-- A number is not negative and not infinite: the sign goes, and of the largest exponent a bit. -/
theorem loads_sign : loads 0 (2 ^ 63 + 4) 1#32 1 = some (.int 1#32, [5#64], 2) := by decide
theorem loads_infinite : loads 0 (2047 * 2 ^ 52 - 1) 1#32 1 = some (.int 1#32, [BitVec.ofNat 64 (2046 * 2 ^ 52)], 2) := by decide
theorem loads_largest : loads 0 (2047 * 2 ^ 52 - 2) 1#32 1 = some (.int 1#32, [BitVec.ofNat 64 (2047 * 2 ^ 52 - 1)], 2) := by decide
theorem loads_no_array : (match loadAverage (loadEnv 0 0) ({} : Heap) 0 3#32 with | .fail _ => true | _ => false) = true := by decide

/-- An environment that knows users and groups by name: `ids` for "id of user", nothing else. -/
def idEnv (ids : Except (List Nat) (List Nat)) : Env :=
  { answer := fun _ _ _ => 0#64, hash := fun _ => 0#32, vmProps := [], platformProps := [],
    text := fun _ what _ => if what = "id of user" ∨ what = "id of group" then ids else .error [] }

/-- The number the program gets for a name (the name is in memory, as the JDK passes it), and
    the number of questions. -/
def idOf (key : String) (ids : Except (List Nat) (List Nat)) : Option (Value × Nat) :=
  (allocated 3).bind fun x => (x.1.writeBytes 0 0 [114, 0]).bind fun h =>
    match nioCall (idEnv ids) netMeta oneClass key [.long x.2] h with
    | some (.ret (some v) h') => some (v, h'.asked)
    | _ => none

/-- The number the environment has for the name; -1 if it has none, or more than one; a
    number that would read as -1 is the one below it. -/
theorem id_user : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.ok [501]) = some (.int 501#32, 1) := by decide
theorem id_root : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.ok [0]) = some (.int 0#32, 1) := by decide
theorem id_none : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.error []) = some (.int (-1#32), 1) := by decide
theorem id_two : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.ok [1, 2]) = some (.int (-1#32), 1) := by decide
theorem id_last : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.ok [2 ^ 32 - 1]) = some (.int (-2#32), 1) := by decide
theorem id_nobody : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.ok [2 ^ 32 - 2]) = some (.int (-2#32), 1) := by decide
theorem id_wraps : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.ok [2 ^ 32 + 7]) = some (.int 7#32, 1) := by decide
theorem id_wraps_last : idOf "sun/nio/fs/UnixNativeDispatcher.getpwnam0:(J)I" (.ok [2 ^ 33 - 1]) = some (.int (-2#32), 1) := by decide
theorem id_group : idOf "sun/nio/fs/UnixNativeDispatcher.getgrnam0:(J)I" (.ok [20]) = some (.int 20#32, 1) := by decide
theorem id_group_none : idOf "sun/nio/fs/UnixNativeDispatcher.getgrnam0:(J)I" (.error []) = some (.int (-1#32), 1) := by decide
theorem id_group_last : idOf "sun/nio/fs/UnixNativeDispatcher.getgrnam0:(J)I" (.ok [2 ^ 32 - 1]) = some (.int (-2#32), 1) := by decide
theorem id_group_wraps : idOf "sun/nio/fs/UnixNativeDispatcher.getgrnam0:(J)I" (.ok [2 ^ 32 + 7]) = some (.int 7#32, 1) := by decide

/-- The channel a process was started with: a copy of descriptor 0 is looked at, and of no
    other; it is no socket where the environment says so (one question), and a process that
    has one is outside the model. -/
def inherited (key : String) (args : List Value) (says : Nat) : String × Nat :=
  match nioCall (loadEnv says 0) netMeta oneClass key args ({} : Heap) with
  | some (.ret (some (.int v)) h) => (toString v.toInt, h.asked)
  | some (.ret none h) => ("done", h.asked)
  | some (.fail (.unsupported what)) => (what, 0)
  | _ => ("other", 0)
theorem inherited_copy : inherited "sun/nio/ch/InheritedChannel.dup:(I)I" [.int 0#32] 0 = ("3", 0) := by decide
theorem inherited_copy_other :
    inherited "sun/nio/ch/InheritedChannel.dup:(I)I" [.int 1#32] 0 = ("InheritedChannel.dup of another descriptor than standard input", 0) := by decide
theorem inherited_closed : inherited "sun/nio/ch/InheritedChannel.close0:(I)V" [.int 3#32] 0 = ("done", 0) := by decide

/-- The largest packet of an interface: one question; no hardware address where the
    environment has none. -/
theorem mtu_asks :
    (match netCall twoEnv netMeta oneClass "java/net/NetworkInterface.getMTU0:(Ljava/lang/String;I)I" [.ref .null, .int 1#32] ({} : Heap) with
     | some (.ret (some (.int v)) h) => some (v, h.asked)
     | _ => none) = some (2#32, 1) := by decide
theorem mac_unknown : macOf { twoEnv with text := fun _ _ _ => .error [] } = some (none, 1) := by decide

/-! ### `java.lang.Math` where its Javadoc fixes the result -/

/-- One argument: at zeros, infinities, NaN, 1 and outside the domain the result is the one
    the Javadoc of the method names; elsewhere there is none (the environment's, within the
    bound the Javadoc gives). -/
theorem math_sin :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "sin") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_tan :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "tan") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_cos :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "cos") =
    [some 0x3FF0000000000000#64, some 0x3FF0000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_asin :
    [0x0#64, 0x8000000000000000#64, 0x4000000000000000#64, 0xC000000000000000#64, 0x3FF0000000000000#64, 0xBFF0000000000000#64, 0x3FE0000000000000#64, 0x7FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "asin") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, none, none, none, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64] := by decide
theorem math_acos :
    [0x4000000000000000#64, 0xC000000000000000#64, 0x3FF0000000000000#64, 0xBFF0000000000000#64, 0x0#64, 0xFFF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "acos") =
    [some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x0#64, none, none, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64] := by decide
theorem math_atan :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "atan") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x3FF921FB54442D18#64, some 0xbff921fb54442d18#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_exp :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "exp") =
    [some 0x3FF0000000000000#64, some 0x3FF0000000000000#64, some 0x7FF0000000000000#64, some 0x0#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_log :
    [0x0#64, 0x8000000000000000#64, 0xBFF0000000000000#64, 0xFFF0000000000000#64, 0x7FF0000000000000#64, 0x3FF0000000000000#64, 0x4000000000000000#64, 0x7FF8000000000000#64].map (libmExact "log") =
    [some 0xFFF0000000000000#64, some 0xFFF0000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x7FF0000000000000#64, some 0x0#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_log10 :
    [0x0#64, 0x8000000000000000#64, 0xBFF0000000000000#64, 0xFFF0000000000000#64, 0x7FF0000000000000#64, 0x3FF0000000000000#64, 0x4000000000000000#64, 0x7FF8000000000000#64].map (libmExact "log10") =
    [some 0xFFF0000000000000#64, some 0xFFF0000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x7FF0000000000000#64, some 0x0#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_cbrt :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "cbrt") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x7FF0000000000000#64, some 0xFFF0000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_sinh :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "sinh") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x7FF0000000000000#64, some 0xFFF0000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_cosh :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "cosh") =
    [some 0x3FF0000000000000#64, some 0x3FF0000000000000#64, some 0x7FF0000000000000#64, some 0x7FF0000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_tanh :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "tanh") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x3FF0000000000000#64, some 0xBFF0000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_expm1 :
    [0x0#64, 0x8000000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64].map (libmExact "expm1") =
    [some 0x0#64, some 0x8000000000000000#64, some 0x7FF0000000000000#64, some 0xBFF0000000000000#64, none, some 0x7FF8000000000000#64] := by decide
theorem math_log1p :
    [0x0#64, 0x8000000000000000#64, 0xBFF0000000000000#64, 0xC000000000000000#64, 0xFFF0000000000000#64, 0x7FF0000000000000#64, 0x3FF0000000000000#64, 0xBFE0000000000000#64, 0x7FF8000000000000#64].map (libmExact "log1p") =
    [some 0x0#64, some 0x8000000000000000#64, some 0xFFF0000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x7FF0000000000000#64, none, none, some 0x7FF8000000000000#64] := by decide
theorem math_other :
    [0x0#64, 0x3FF0000000000000#64, 0x7FF0000000000000#64].map (libmExact "other") =
    [none, none, none] := by decide

/-- Two arguments: the length of a side that is infinite is infinite (also with NaN); the
    angle of a point with an infinity or one zero among its coordinates is a zero or the
    double closest to a multiple of pi/4, with the sign of the first argument. -/
theorem math_hypot :
    ([(0x7FF0000000000000#64, 0x7FF8000000000000#64), (0x7FF8000000000000#64, 0xFFF0000000000000#64), (0xFFF0000000000000#64, 0x3FF0000000000000#64), (0x3FF0000000000000#64, 0x7FF0000000000000#64), (0x7FF8000000000000#64, 0x3FF0000000000000#64), (0x3FF0000000000000#64, 0x7FF8000000000000#64), (0x7FF8000000000000#64, 0x7FF8000000000000#64), (0x0#64, 0x8000000000000000#64), (0x8000000000000000#64, 0x8000000000000000#64), (0x0#64, 0x3FF0000000000000#64), (0x3FF0000000000000#64, 0x0#64), (0x4000000000000000#64, 0x3FF0000000000000#64)] : List (F64 × F64)).map (fun p => libmExact2 "hypot" p.1 p.2) =
    [some 0x7FF0000000000000#64, some 0x7FF0000000000000#64, some 0x7FF0000000000000#64, some 0x7FF0000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x0#64, some 0x0#64, none, none, none] := by decide
theorem math_atan2 :
    ([(0x7FF8000000000000#64, 0x3FF0000000000000#64), (0x3FF0000000000000#64, 0x7FF8000000000000#64), (0x7FF8000000000000#64, 0x7FF0000000000000#64), (0x7FF0000000000000#64, 0x7FF8000000000000#64), (0x7FF0000000000000#64, 0x7FF0000000000000#64), (0xFFF0000000000000#64, 0x7FF0000000000000#64), (0x7FF0000000000000#64, 0xFFF0000000000000#64), (0xFFF0000000000000#64, 0xFFF0000000000000#64), (0x7FF0000000000000#64, 0x3FF0000000000000#64), (0xFFF0000000000000#64, 0x0#64), (0x7FF0000000000000#64, 0x8000000000000000#64), (0x3FF0000000000000#64, 0x7FF0000000000000#64), (0xBFF0000000000000#64, 0x7FF0000000000000#64), (0x3FF0000000000000#64, 0xFFF0000000000000#64), (0xBFF0000000000000#64, 0xFFF0000000000000#64), (0x0#64, 0x7FF0000000000000#64), (0x8000000000000000#64, 0x7FF0000000000000#64), (0x0#64, 0xFFF0000000000000#64), (0x8000000000000000#64, 0xFFF0000000000000#64), (0x0#64, 0x0#64), (0x8000000000000000#64, 0x0#64), (0x0#64, 0x8000000000000000#64), (0x8000000000000000#64, 0x8000000000000000#64), (0x0#64, 0x3FF0000000000000#64), (0x8000000000000000#64, 0x3FF0000000000000#64), (0x0#64, 0xBFF0000000000000#64), (0x8000000000000000#64, 0xBFF0000000000000#64), (0x3FF0000000000000#64, 0x0#64), (0xBFF0000000000000#64, 0x8000000000000000#64), (0xBFF0000000000000#64, 0x0#64), (0x3FF0000000000000#64, 0x8000000000000000#64), (0x3FF0000000000000#64, 0x3FF0000000000000#64), (0xBFF0000000000000#64, 0x4000000000000000#64)] : List (F64 × F64)).map (fun p => libmExact2 "atan2" p.1 p.2) =
    [some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x7FF8000000000000#64, some 0x3FE921FB54442D18#64, some 0xbfe921fb54442d18#64, some 0x4002D97C7F3321D2#64, some 0xc002d97c7f3321d2#64, some 0x3FF921FB54442D18#64, some 0xbff921fb54442d18#64, some 0x3FF921FB54442D18#64, some 0x0#64, some 0x8000000000000000#64, some 0x400921FB54442D18#64, some 0xc00921fb54442d18#64, some 0x0#64, some 0x8000000000000000#64, some 0x400921FB54442D18#64, some 0xc00921fb54442d18#64, none, none, none, none, some 0x0#64, some 0x8000000000000000#64, some 0x400921FB54442D18#64, some 0xc00921fb54442d18#64, some 0x3FF921FB54442D18#64, some 0xbff921fb54442d18#64, some 0xbff921fb54442d18#64, some 0x3FF921FB54442D18#64, none, none] := by decide
theorem math_two_other : libmExact2 "pow" 0x7FF8000000000000#64 0x0#64 = none := by decide

/-! ### Names of sockets of the Unix domain; pipes -/

/-- A name of 102 bytes is taken, one of 103 is not. -/
theorem unix_name_most : unixNameTooLong (List.replicate 102 122) = false := by decide
theorem unix_name_more : unixNameTooLong (List.replicate 103 122) = true := by decide

/-! ### Descriptors as objects -/

/-- A class table whose one class has the field `fd` (as `java.io.FileDescriptor` has, and
    the streams that hold one). -/
def fdTable : ClassTable :=
  fun c => if c = 0 then some { name := "java/io/FileDescriptor", supers := [], fields := #[.int 0#32], fieldNames := ["fd"] } else none

/-- A heap with a descriptor object at 0 whose number is `n`, and a stream at 1 that holds it. -/
def fdHeap (h : Heap) (n : I32) : Heap := (h.alloc (.obj 0 #[.int n])).alloc (.obj 0 #[.ref (.addr 0)])

/-- The number of a descriptor: none once it is closed (-1). -/
theorem fd_number : fdNum fdTable (fdHeap {} 5#32) (.addr 0) = some 5 := by decide
theorem fd_zero : fdNum fdTable (fdHeap {} 0#32) (.addr 0) = some 0 := by decide
theorem fd_closed : fdNum fdTable (fdHeap {} (-1#32)) (.addr 0) = none := by decide
theorem fd_null : fdNum fdTable (fdHeap {} 5#32) .null = none := by decide

/-- Standard output and standard error are descriptors 1 and 2, and no others. -/
theorem out_fds : [0, 1, 2, 3].map isOutFd = [false, true, true, false] := by decide

/-- A stream writes to standard output or error; one that is closed says so; standard input
    is no closed stream. -/
def written (n : I32) : String × List (Nat × List Nat) :=
  match writeOut fdTable (fdHeap {} n) (.addr 1) [65] with
  | .ok (.ret _ h) => ("written", h.out)
  | .ok _ => ("other", [])
  | .error e => (e, [])
theorem write_out : written 1#32 = ("written", [(1, [65])]) := by decide
theorem write_err : written 2#32 = ("written", [(2, [65])]) := by decide
theorem write_closed : written (-1#32) = ("Stream Closed", []) := by decide
theorem write_in : (written 0#32).1 ≠ "Stream Closed" := by decide

/-- A time to sleep: as many nanoseconds as asked for, none for a negative number. -/
theorem sleep_some : sleepNanos 7#64 = 7 := by decide
theorem sleep_negative : sleepNanos (-1#64) = 0 := by decide

/-- A time the environment gives is kept for what is no file, and for a file whose contents
    the heap has — unless it is mapped into memory. -/
theorem keeps_directory : ({} : Heap).keepsTime false 0 [47, 97] = true := by decide
theorem keeps_unread : ({} : Heap).keepsTime true 0 [47, 97] = false := by decide
theorem keeps_file : ((({} : Heap).alloc (.iarr .byte #[])).fsRecord [47, 97] "file" 0).keepsTime true 5 [47, 97] = true := by decide
theorem keeps_not_recorded : ({} : Heap).keepsTime true 5 [47, 97] = false := by decide
theorem keeps_mapped :
    ((({ named := [("mapped@5", 0)] } : Heap).alloc (.iarr .byte #[])).fsRecord [47, 97] "file" 0).keepsTime true 5 [47, 97] = false := by decide

/-- An environment that answers `x` to everything. -/
def sayEnv (x : Nat) : Env := { answer := fun _ _ _ => BitVec.ofNat 64 x, hash := fun _ => 0#32, vmProps := [], platformProps := [] }

/-- `listen`: the socket listens, with room for as many connections as asked for — one at
    least. -/
def listens (backlog : I32) : Option Nat × Option Nat :=
  match netCall twoEnv netMeta fdTable "sun/nio/ch/Net.listen:(Ljava/io/FileDescriptor;I)V" [.ref (.addr 0), .int backlog]
      (fdHeap ((newSocket false false).sset 7 "port" 8080) 7#32) with
  | some (.ret _ h) => (h.sstate 7, h.sget 7 "backlog")
  | _ => (none, none)
theorem listen_some : listens 50#32 = (some 2, some 50) := by decide
theorem listen_one : listens 1#32 = (some 2, some 1) := by decide
theorem listen_none : listens 0#32 = (some 2, some 1) := by decide
theorem listen_negative : listens (-5#32) = (some 2, some 1) := by decide

/-- Waiting for the answer to a connection that is being made (`connecting` 1): a caller that
    waits without limit (-1) has it, without a question; one that does not wait (0), or waits
    for a time, has it if the environment says it has come — one question. -/
def polled (says : Nat) (timeout : I64) : Option (Option Value × Option Nat × Nat) :=
  match netCall (sayEnv says) netMeta fdTable "sun/nio/ch/Net.pollConnect:(Ljava/io/FileDescriptor;J)Z" [.ref (.addr 0), .long timeout]
      (fdHeap ((newSocket false false).sset 7 "connecting" 1) 7#32) with
  | some (.ret v h) => some (v, h.sget 7 "connecting", h.asked)
  | _ => none
theorem poll_waits : polled 1 (-1#64) = some (some (.int 1#32), none, 0) := by decide
theorem poll_looks_no : polled 1 0#64 = some (some (.int 0#32), some 1, 1) := by decide
theorem poll_looks_yes : polled 0 0#64 = some (some (.int 1#32), none, 1) := by decide
theorem poll_time_no : polled 1 5#64 = some (some (.int 0#32), some 1, 1) := by decide

/-- The time a file was made, when the time of its last modification is set: it stays if it
    is not later, and is that time otherwise; a file whose time of making is not known has
    none afterwards either. -/
def madeAfter (made : Option Nat) (modification : Nat) : Option Nat × Option Nat :=
  let h : Heap := match made with | some t => ({} : Heap).fsKeep (fsAbout "btime" 5 [47, 97]) t | none => {}
  let h' := h.fsModifiedAt 5 [47, 97] modification
  (h'.named.lookup (fsAbout "btime" 5 [47, 97]), h'.named.lookup (fsAbout "mtime" 5 [47, 97]))
theorem made_later : madeAfter (some 100) 200 = (some 100, some 200) := by decide
theorem made_same : madeAfter (some 100) 100 = (some 100, some 100) := by decide
theorem made_earlier : madeAfter (some 100) 99 = (some 99, some 99) := by decide
theorem made_unknown : madeAfter none 99 = (none, some 99) := by decide
/-- `futimens`: both times, and the time of making as above. -/
theorem stamp_both :
    ((({} : Heap).fsKeep (fsAbout "btime" 5 [47, 97]) 100).fsStamp 5 [47, 97] 7 50).named.lookup (fsAbout "atime" 5 [47, 97]) = some 7 := by decide
theorem stamp_made :
    ((({} : Heap).fsKeep (fsAbout "btime" 5 [47, 97]) 100).fsStamp 5 [47, 97] 7 50).named.lookup (fsAbout "btime" 5 [47, 97]) = some 50 := by decide

/-! ### Times before 1970: whole seconds are the file's; parts of a second are outside the model -/

/-- Is the call refused as one with a time before 1970 that is no whole second? -/
def before1970 (refl : Meta) (key : String) (args : List Value) (h : Heap) : Bool :=
  match nioCall twoEnv refl oneClass key args h with
  | some (.fail (.unsupported what)) => what == "a time of a file before 1970 that is no whole second"
  | _ => false

/-- One second before 1970, in nanoseconds. -/
def secBefore : I64 := -1000000000#64

theorem futimens_access_before :
    before1970 netMeta "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V" [.int 3#32, .long (-1#64), .long 0#64] {} = true := by decide
theorem futimens_modification_before :
    before1970 netMeta "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V" [.int 3#32, .long 0#64, .long (-1#64)] {} = true := by decide
theorem futimens_epoch :
    before1970 netMeta "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V" [.int 3#32, .long 0#64, .long 0#64] {} = false := by decide
theorem futimens_second_before :
    before1970 netMeta "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V" [.int 3#32, .long secBefore, .long secBefore] {} = false := by decide

/-- A platform on which the attribute "time of creation" has the number 512. -/
def crtimeMeta : Meta := { netMeta with platformConst := fun name => if name = "sun/nio/fs/UnixConstants.ATTR_CMN_CRTIME" then some 512 else none }
theorem fsetattrlist_before :
    before1970 crtimeMeta "sun/nio/fs/BsdNativeDispatcher.fsetattrlist0:(IIJJJJ)V"
      [.int 3#32, .int 512#32, .long 0#64, .long 0#64, .long (-1#64), .long 0#64] {} = true := by decide
theorem fsetattrlist_epoch :
    before1970 crtimeMeta "sun/nio/fs/BsdNativeDispatcher.fsetattrlist0:(IIJJJJ)V"
      [.int 3#32, .int 512#32, .long 0#64, .long 0#64, .long 0#64, .long 0#64] {} = false := by decide
theorem fsetattrlist_second_before :
    before1970 crtimeMeta "sun/nio/fs/BsdNativeDispatcher.fsetattrlist0:(IIJJJJ)V"
      [.int 3#32, .int 512#32, .long 0#64, .long 0#64, .long secBefore, .long 0#64] {} = false := by decide

/-- `utimensat` of the path `/r` (in memory, as the JDK passes it). -/
def utimens (access modification : I64) : Option Bool :=
  (allocated 3).bind fun x => (x.1.writeBytes 0 0 [47, 114, 0]).map fun h =>
    before1970 netMeta "sun/nio/fs/UnixNativeDispatcher.utimensat0:(IJJJI)V" [.int 0#32, .long x.2, .long access, .long modification, .int 0#32] h
theorem utimensat_access_before : utimens (-1#64) 0#64 = some true := by decide
theorem utimensat_modification_before : utimens 0#64 (-1#64) = some true := by decide
theorem utimensat_epoch : utimens 0#64 0#64 = some false := by decide
theorem utimensat_second_before : utimens secBefore secBefore = some false := by decide

/-- How the heap keeps a time: in the order of the times, and back to its nanoseconds; `stat`'s
    seconds and nanoseconds of the second (rounded down) and `lastModified`'s milliseconds of
    a time 1.5 seconds before 1970. -/
theorem stamp_order : stampNat (-1000000000) < stampNat 0 ∧ stampTime (stampNat (-4000000000)) = -4000000000 := by decide
theorem stamp_parts : (stampTime (stampNat (-1500000000))).fdiv 1000000000 = -2 ∧
    (stampTime (stampNat (-1500000000))).fmod 1000000000 = 500000000 ∧
    (stampTime (stampNat (-1500000000))).fdiv 1000000 = -1500 := by decide
/-- A time of modification before 1970 leaves a time of creation at 1970 as it is; one of
    creation before 1970 is lowered to an earlier one. -/
theorem made_before_epoch : madeAfter (some (stampNat 0)) (stampNat (-1000000000)) = (some (stampNat 0), some (stampNat (-1000000000))) ∧
    madeAfter (some (stampNat (-1000000000))) (stampNat (-4000000000)) = (some (stampNat (-4000000000)), some (stampNat (-4000000000))) := by
  decide

/-- The names of a directory with one name in it have one order, whatever the environment says. -/
theorem listed_single : listed (sayEnv 3) 5 [[97, 98]] = [[97, 98]] := by decide
theorem order_single : (envOrder (sayEnv 3) 5 #[[97, 98]]).toList = [[97, 98]] := by decide

/-- What the system knows of a process, or -1. -/
theorem known_zero : knownOrNot 0#64 = 0#64 := by decide
theorem known_some : knownOrNot 7#64 = 7#64 := by decide
theorem known_not : knownOrNot (-5#64) = -1#64 := by decide

/-- An environment whose answer is the number of the question. -/
def countEnv : Env := { answer := fun k _ _ => BitVec.ofNat 64 k, hash := fun _ => 0#32, vmProps := [], platformProps := [] }

/-- What kind of socket standard input is: none (-1) where the environment says so — its
    answer to this question, not to an earlier one —, and outside the model otherwise. -/
def inputKind (env : Env) (h : Heap) : String × Nat :=
  match nioCall env netMeta oneClass "sun/nio/ch/InheritedChannel.soType0:(I)I" [.int 3#32] h with
  | some (.ret (some (.int v)) h') => (toString v.toInt, h'.asked)
  | some (.fail (.unsupported _)) => ("outside", 0)
  | _ => ("other", 0)
theorem input_no_socket : inputKind (sayEnv 0) {} = ("-1", 1) := by decide
theorem input_socket : inputKind (sayEnv 1) {} = ("outside", 0) := by decide
theorem input_asked_now : inputKind countEnv (({} : Heap).ask) = ("outside", 0) := by decide
theorem input_asked_later : inputKind countEnv ((({} : Heap).ask).ask) = ("-1", 3) := by decide

/-! ### Methods named by their signature (`JVM/Entry.lean`)

Two small programs that both have the method `Demo.twice:(I)I` and the classes `Shape` and
`Square`, at other ids.  One statement, written once, holds for both; nothing in it names an
id.  And a statement about an instance method: the entry `Shape.sides:()I` called on a
`Square` runs what `Square` declares — the model's dispatch.
-/

/-! ### Blocks of question numbers (twin-2kx.45)

Where a native method asks a varying number of questions, it takes a block of numbers for them
and asks each at its place in the block, so that the questions after it have the same numbers
whichever way it went.  No run shows a wrong place: the test environments answer most
questions without looking at their number.  The log of questions (`Heap.log`) shows them. -/

/-- The outcome's value, objects, log and count of questions. -/
def numbered : NativeResult → Option (Option Value × Array HeapObj × List Question × Nat)
  | .ret v h => some (v, h.objs, h.log, h.asked)
  | _ => none

/-- `getProcessPids0`: how many processes at 0, then each column at 1, 2, ... (as far as the
    arrays reach: one here, of the two there are); a block of 1 + 2. -/
theorem processPids_numbers :
    numbered (processPids twoEnv { objs := #[.larr false #[0], .larr false #[0], .larr false #[0]] } 0#64 0
      (.addr 1) (.addr 2)) =
    some (some (.int 2#32), #[.larr false #[3#64], .larr false #[2#64], .larr false #[2#64]],
      [.num 1 "start of process listed" [0#64, 0#64], .num 1 "parent of process listed" [0#64, 0#64],
       .num 1 "process listed" [0#64, 0#64], .num 0 "processes" [0#64]], 3) := by
  decide

/-- ... with arrays that take both processes: the second of each column at 2. -/
theorem processPids_numbers_both :
    numbered (processPids twoEnv { objs := #[.larr false #[0, 0], .larr false #[0, 0], .larr false #[0, 0]] } 0#64 0
      (.addr 1) (.addr 2)) =
    some (some (.int 2#32), #[.larr false #[3#64, 3#64], .larr false #[2#64, 2#64], .larr false #[2#64, 2#64]],
      [.num 2 "start of process listed" [0#64, 1#64], .num 1 "start of process listed" [0#64, 0#64],
       .num 2 "parent of process listed" [0#64, 1#64], .num 1 "parent of process listed" [0#64, 0#64],
       .num 2 "process listed" [0#64, 1#64], .num 1 "process listed" [0#64, 0#64], .num 0 "processes" [0#64]], 3) := by
  decide

/-- `getloadavg`: whether there is one at 0, then each of the three numbers; a block of 1 + 3. -/
theorem loadAverage_numbers :
    numbered (loadAverage twoEnv { objs := #[.larr true #[0, 0, 0]] } 0 3#32) =
    some (some (.int 3#32), #[.larr true #[2#64, 2#64, 2#64]],
      [.num 3 "load" [2#64], .num 2 "load" [1#64], .num 1 "load" [0#64], .num 0 "load average" [3#64]], 4) := by
  decide

/-- `chown` to another owner: who owns it at 0, whether the change is allowed at 1. -/
theorem fsChown_numbers :
    numbered (({} : Heap).fsChown twoEnv netMeta 0 [47, 97] 5#32 6#32) =
    some (none, #[], [.num 1 "change of owner allowed" [5#64, 6#64], .num 0 "file owner" [47#64, 97#64]], 2) := by
  decide

/-- ... to the owner it has: only who owns it is asked; the block is still two. -/
theorem fsChown_same_numbers :
    numbered (({} : Heap).fsChown twoEnv netMeta 0 [47, 97] (-1#32) (-1#32)) =
    some (none, #[], [.num 0 "file owner" [47#64, 97#64]], 2) := by
  decide

/-! ### Instructions, as JVMS §6.5 describes them

Single instructions in a small heap.  The differential tests run instructions as the
interpreter executes them (`Run/Fast.lean`: the stores in place, proved equal to
`stepInstr`); these state, of `stepInstr` itself, what a mutant of it changes. -/

/-- A program without methods, for single instructions. -/
def iProg : Program := { methods := fun _ => none, classes := oneClass, sys := fun _ => none, native := fun _ _ _ h => .ret none h }

/-- The operand stack and objects after instruction `i` (in a fresh frame with stack `st`), or
    the exception the JVM raises. -/
def stepOut (i : Instr) (st : List Value) (h : Heap := {}) : Option ((List Value × Array HeapObj) ⊕ SysExn) :=
  match stepInstr iProg i { pc := 0, locals := [], stack := st } h with
  | .next fr h' => some (.inl (fr.stack, h'.objs))
  | .sys e _ _ => some (.inr e)
  | _ => none

/-- `ishl`, `ishr`, `iushr`: only the low five bits of the count are used (a count of 33 is 1). -/
theorem ishl_count : stepOut .ishl [.int 33#32, .int 1#32] = some (.inl ([.int 2#32], #[])) := by decide
theorem ishr_count : stepOut .ishr [.int 33#32, .int (-8#32)] = some (.inl ([.int (-4#32)], #[])) := by decide
theorem iushr_count : stepOut .iushr [.int 33#32, .int 8#32] = some (.inl ([.int 4#32], #[])) := by decide

/-- `idiv`, `irem`: a divisor of zero raises `ArithmeticException`; of one, it does not. -/
theorem idiv_zero : stepOut .idiv [.int 0#32, .int 5#32] = some (.inr .arithmetic) := by decide
theorem idiv_one : stepOut .idiv [.int 1#32, .int 5#32] = some (.inl ([.int 5#32], #[])) := by decide
theorem irem_zero : stepOut .irem [.int 0#32, .int 5#32] = some (.inr .arithmetic) := by decide
theorem irem_one : stepOut .irem [.int 1#32, .int 5#32] = some (.inl ([.int 0#32], #[])) := by decide

/-- `i2b`: the low eight bits, sign-extended. -/
theorem i2b_sign : stepOut .i2b [.int 128#32] = some (.inl ([.int (-128#32)], #[])) := by decide
theorem i2b_low : stepOut .i2b [.int 0x8000#32] = some (.inl ([.int 0#32], #[])) := by decide

/-- `iaload`: an index equal to the length, or negative, raises `ArrayIndexOutOfBoundsException`. -/
theorem iaload_length : stepOut .iaload [.int 2#32, .ref (.addr 0)] { objs := #[.iarr .int #[7, 8]] } = some (.inr .arrayIndex) := by decide
theorem iaload_negative : stepOut .iaload [.int (-1#32), .ref (.addr 0)] { objs := #[.iarr .int #[7, 8]] } = some (.inr .arrayIndex) := by decide

/-- `fcmpl`/`dcmpl` give -1 when a value is NaN, `fcmpg`/`dcmpg` give 1. -/
theorem fcmpl_nan : stepOut .fcmpl [.float 0x3F800000#32, .float 0x7FC00000#32] = some (.inl ([.int (-1#32)], #[])) := by decide
theorem fcmpg_nan : stepOut .fcmpg [.float 0x3F800000#32, .float 0x7FC00000#32] = some (.inl ([.int 1#32], #[])) := by decide
theorem dcmpl_nan : stepOut .dcmpl [.double 0x3FF0000000000000#64, .double 0x7FF8000000000000#64] = some (.inl ([.int (-1#32)], #[])) := by decide
theorem dcmpg_nan : stepOut .dcmpg [.double 0x3FF0000000000000#64, .double 0x7FF8000000000000#64] = some (.inl ([.int 1#32], #[])) := by decide

/-- `laload` reads a `long[]`, `daload` a `double[]`. -/
theorem laload_long : stepOut .laload [.int 0#32, .ref (.addr 0)] { objs := #[.larr false #[5], .larr true #[6]] } =
    some (.inl ([.long 5#64], #[.larr false #[5], .larr true #[6]])) := by decide
theorem daload_double : stepOut .daload [.int 0#32, .ref (.addr 1)] { objs := #[.larr false #[5], .larr true #[6]] } =
    some (.inl ([.double 6#64], #[.larr false #[5], .larr true #[6]])) := by decide

/-- On `null`, `getfield`, `monitorenter`, `monitorexit`, `arraylength` and `aaload` raise
    `NullPointerException`. -/
theorem getfield_null : stepOut (.getfield 0 .int) [.ref .null] = some (.inr .nullPointer) := by decide
theorem monitorenter_null : stepOut .monitorenter [.ref .null] = some (.inr .nullPointer) := by decide
theorem monitorexit_null : stepOut .monitorexit [.ref .null] = some (.inr .nullPointer) := by decide
theorem arraylength_null : stepOut .arraylength [.ref .null] = some (.inr .nullPointer) := by decide
theorem aaload_null : stepOut .aaload [.int 0#32, .ref .null] = some (.inr .nullPointer) := by decide

/-- The stores write the element at the index, of the array the reference is to (a `byte`
    narrowed: 300 is 44), and an index out of bounds raises `ArrayIndexOutOfBoundsException`. -/
theorem iastore_element : stepOut .iastore [.int 7#32, .int 1#32, .ref (.addr 0)] { objs := #[.iarr .int #[0, 0], .iarr .byte #[0, 0]] } =
    some (.inl ([], #[.iarr .int #[0, 7], .iarr .byte #[0, 0]])) := by decide
theorem bastore_narrows : stepOut .bastore [.int 300#32, .int 0#32, .ref (.addr 1)] { objs := #[.iarr .int #[0, 0], .iarr .byte #[0, 0]] } =
    some (.inl ([], #[.iarr .int #[0, 0], .iarr .byte #[44, 0]])) := by decide
theorem iastore_length : stepOut .iastore [.int 7#32, .int 2#32, .ref (.addr 0)] { objs := #[.iarr .int #[0, 0], .iarr .byte #[0, 0]] } =
    some (.inr .arrayIndex) := by decide
theorem lastore_element : stepOut .lastore [.long 7#64, .int 1#32, .ref (.addr 0)] { objs := #[.larr false #[0, 0], .larr true #[0, 0]] } =
    some (.inl ([], #[.larr false #[0, 7], .larr true #[0, 0]])) := by decide
theorem dastore_element : stepOut .dastore [.double 7#64, .int 1#32, .ref (.addr 1)] { objs := #[.larr false #[0, 0], .larr true #[0, 0]] } =
    some (.inl ([], #[.larr false #[0, 0], .larr true #[0, 7]])) := by decide
theorem fastore_element : stepOut .fastore [.float 7#32, .int 1#32, .ref (.addr 1)] { objs := #[.iarr .int #[0, 0], .iarr .float #[0, 0]] } =
    some (.inl ([], #[.iarr .int #[0, 0], .iarr .float #[0, 7]])) := by decide
theorem aastore_element : stepOut .aastore [.ref (.addr 1), .int 1#32, .ref (.addr 0)] { objs := #[.rarr (.cls 0) #[.null, .null], .obj 0 #[]] } =
    some (.inl ([], #[.rarr (.cls 0) #[.null, .addr 1], .obj 0 #[]])) := by decide
/-- `aastore` of an object not assignable to the component type raises `ArrayStoreException`. -/
theorem aastore_incompatible : stepOut .aastore [.ref (.addr 1), .int 1#32, .ref (.addr 0)] { objs := #[.rarr (.cls 5) #[.null, .null], .obj 0 #[]] } =
    some (.inr .arrayStore) := by decide
theorem aastore_length : stepOut .aastore [.ref (.addr 1), .int 2#32, .ref (.addr 0)] { objs := #[.rarr (.cls 0) #[.null, .null], .obj 0 #[]] } =
    some (.inr .arrayIndex) := by decide

/-- `putfield` writes the field at its index, of the object the reference is to. -/
theorem putfield_field : stepOut (.putfield 0 .int) [.int 7#32, .ref (.addr 1)] { objs := #[.obj 0 #[.int 0#32, .int 0#32], .obj 0 #[.int 0#32, .int 0#32]] } =
    some (.inl ([], #[.obj 0 #[.int 0#32, .int 0#32], .obj 0 #[.int 7#32, .int 0#32]])) := by decide

/-- A character beyond U+FFFF is two UTF-16 code units, a surrogate pair; U+FFFF is one. -/
theorem utf16_pair : utf16 (String.singleton (Char.ofNat 0x1F600)) = [55357, 56832] := by decide
theorem utf16_first_pair : utf16 (String.singleton (Char.ofNat 0x10000)) = [55296, 56320] := by decide
theorem utf16_last_single : utf16 (String.singleton (Char.ofNat 0xFFFF)) = [65535] := by decide

/-- A string's bytes: `LATIN1` (one byte, sign-extended) while every unit is below 256,
    otherwise `UTF16` (two bytes, low first); the coder says which. -/
theorem strBytes_latin1 : strBytes [255] = #[-1#32] := by decide
theorem strBytes_utf16 : strBytes [256] = #[0#32, 1#32] := by decide
theorem strCoder_latin1 : strCoder [255] = 0#32 := by decide
theorem strCoder_utf16 : strCoder [256] = 1#32 := by decide

/-- The bootstrap loader is `null`; another loader is an object. -/
theorem loaderObj_boot : ({} : Heap).loaderObj 0 = (.null, {}) := by decide
theorem loaderObj_other : (({} : Heap).loaderObj 1).1 = .addr 0 := by decide

/-- `multianewarray`'s arrays start out zero. -/
theorem allocMulti_int : Heap.allocMulti (.arr (.prim .int)) [2] {} = (.addr 0, { objs := #[.iarr .int #[0, 0]] }) := by decide
theorem allocMulti_double : Heap.allocMulti (.arr .double) [2] {} = (.addr 0, { objs := #[.larr true #[0, 0]] }) := by decide

/-- `iaload` on `null` raises `NullPointerException`. -/
theorem iaload_null : stepOut .iaload [.int 0#32, .ref .null] = some (.inr .nullPointer) := by decide

/-- `dsub` subtracts the top of the stack from the value under it (3.0 - 1.0 = 2.0). -/
theorem dsub_order : stepOut .dsub [.double 0x3FF0000000000000#64, .double 0x4008000000000000#64] =
    some (.inl ([.double 0x4000000000000000#64], #[])) := by decide

/-! ### IEEE 754 arithmetic against reference values

Vectors whose expected results come from another implementation of IEEE 754 (Python's
binary64 arithmetic: correctly rounded + - * / sqrt fma; binary32 by rounding those, which is
exact for these operations; floor/ceil/rint, the conversions to integers and `Math.round` as
the JVMS and the Javadoc define them on the exact values).  Random arguments with a fixed
seed, and the special cases. -/

/-- `ddiv` (IEEE 754 binary64, round to nearest even): random quotients, exact ones, a subnormal halved, 0/0 and x/0. -/
theorem f64_div :
    ([(0x3D8771A1BE6AFF78#64, 0x3F450E70B3A6ED19#64, 0x3E31D06C1C125AB8#64), (0xBE81C222C384995B#64, 0xC017ABBF2C77F0E2#64, 0x3E5801CACD8A2F25#64), (0xBFA354C394B62376#64, 0x3F386D1205609AA6#64, 0xC05953424A6D29A6#64), (0x3FF5FE15E6B5D893#64, 0xC179C7CA5BB308CE#64, 0xBE6B4C5A3031E021#64), (0xC1076783564F004A#64, 0xC11FAAFA7050DAB4#64, 0x3FD7A6594FB989FB#64), (0xBFEE0EC402474957#64, 0xBDECF6952B1B88BB#64, 0x41F09AC7B114D920#64), (0x3D9758ED9FE3DA4A#64, 0x3EC47D7C6E22C082#64, 0x3EC23B27C1172871#64), (0x41592BF7B61EB48F#64, 0x3E36316AC9B60BDA#64, 0x431225C22641CE47#64), (0xBDFCA6E60C308DDD#64, 0xC1E39BDFA1AE53AE#64, 0x3C0760F5E086DD9B#64), (0x416CD8C137B0C6FB#64, 0xC165BC19AE2CBDDB#64, 0xBFF53C454C443909#64), (0xBFD28183E8F0E7FB#64, 0xC26543F4F74CBB29#64, 0x3D5BD8F48B540609#64), (0xC12C616AB79E8599#64, 0xBE05EC3F20E212A5#64, 0x4314B689931C5762#64), (0xBE4F2EAB10918FAE#64, 0xBD7C7922A1812D05#64, 0x40C185B7F04A8F60#64), (0xBE26D904DBEF7CD2#64, 0x40F20E03382A5F36#64, 0xBD243F5DA2B579C1#64), (0xBEB71CAB808296AC#64, 0x41610A4E30F641CC#64, 0xBD45B379AC57CD1C#64), (0x413001446E1F9800#64, 0x41211D00E9EBAAAE#64, 0x3FFDED71ADCCCA08#64), (0xC22471A8DB829C4C#64, 0x3F73142EC3711B92#64, 0xC2A125148B9E3C07#64), (0xBDE1C5D9E20491D8#64, 0xC0740F2F8D4C0833#64, 0x3D5C5A3BED20B42E#64), (0xC25B1D4F88394EAC#64, 0x3FE186FB30E42A0A#64, 0xC268C0778F053CFE#64), (0x4084CFAEFADCAC88#64, 0xC0364C310D569CBC#64, 0xC03DDDEBD51513E7#64), (0x3D768A32E70942EE#64, 0xC1580835D4FF6B52#64, 0xBC0E0354C612474D#64), (0xBF5A65634BA6EA78#64, 0xBD6FBDE45D465A3C#64, 0x41DA9C5CC6400D57#64), (0x40233BB794734106#64, 0x4175AF331A582D7F#64, 0x3E9C62036AF26DE7#64), (0xC207CB778BAB9402#64, 0xBE6AB6C1077F8836#64, 0x438C80D72C7524C8#64), (0x3FF0000000000000#64, 0x4008000000000000#64, 0x3FD5555555555555#64), (0x4000000000000000#64, 0x4008000000000000#64, 0x3FE5555555555555#64), (0x4024000000000000#64, 0x4010000000000000#64, 0x4004000000000000#64), (0x3FF0000000000000#64, 0x4024000000000000#64, 0x3FB999999999999A#64), (0x401C000000000000#64, 0x4000000000000000#64, 0x400C000000000000#64), (0x0#64, 0x0#64, 0x7FF8000000000000#64), (0x3FF0000000000000#64, 0x0#64, 0x7FF0000000000000#64), (0xBFF0000000000000#64, 0x0#64, 0xFFF0000000000000#64), (0x1#64, 0x4000000000000000#64, 0x0#64), (0x3#64, 0x4000000000000000#64, 0x2#64)] : List _).all (fun (a, b, r) => F64.div a b == r) = true := by decide +kernel

/-- `fdiv` (binary32): random quotients. -/
theorem f32_div :
    ([(0xBF9923B9#32, 0xC71E6E14#32, 0x37F7738F#32), (0xB909353A#32, 0x4836BCA7#32, 0xB04037AB#32), (0xB999A985#32, 0xBBAB53D8#32, 0x3D659AAE#32), (0x3C5E6873#32, 0x443F6E00#32, 0x3794B6B8#32), (0xC02A4DFF#32, 0xC7AEC5E4#32, 0x37F97479#32), (0x3F87500F#32, 0x40A142CB#32, 0x3E56CEBB#32), (0x478F77DF#32, 0x3D196985#32, 0x49EF680F#32), (0xB79F5B71#32, 0xBC84850A#32, 0x3A99EC15#32), (0xB6A834AF#32, 0x426B01AA#32, 0xB3B73B5D#32), (0x475F4E29#32, 0xC4802A0F#32, 0xC25F04E1#32), (0x4435B35B#32, 0xC2EEB49D#32, 0xC0C2DD72#32), (0x3D3660DA#32, 0x41F3B107#32, 0x3ABF9709#32), (0x4788B99D#32, 0xC40E55F1#32, 0xC2F5E8AC#32), (0xC307CE55#32, 0xBD8C5D7B#32, 0x44F7AF56#32), (0xC37454D7#32, 0x459929B9#32, 0xBD4C30C2#32), (0xBF2A838E#32, 0xC034A9AC#32, 0x3E719E75#32)] : List _).all (fun (a, b, r) => F32.div a b == r) = true := by decide +kernel

/-- `Math.sqrt` (correctly rounded): random arguments, squares, a subnormal, -1 (NaN), ±0, ∞. -/
theorem f64_sqrt :
    ([(0x3F205165442B5E5A#64, 0x3F86D9E41781FD52#64), (0x41C57017F30ACC3C#64, 0x40DA311B7090555D#64), (0x40A289D9DE37BAC9#64, 0x40485B3935A04D1E#64), (0x40FA59267F9BDBF6#64, 0x4074883F50E72E14#64), (0x3F85A132B7BC0BDF#64, 0x3FBA4F098A3A4768#64), (0x3F23DB2A753746AA#64, 0x3F893501B2EFA780#64), (0x3F753B939E4CF28D#64, 0x3FB26E7CBC2CEFB2#64), (0x4174DC0F59CBFC06#64, 0x40B244D87F2B628C#64), (0x41474A4F364C7900#64, 0x409B4CCB36842B5A#64), (0x3F227B62147C03C0#64, 0x3F8851B649127995#64), (0x3F37AF62E8DB56DF#64, 0x3F93778933F1BCF9#64), (0x4135058C14D0A8B2#64, 0x409256FA5664F0DC#64), (0x4133E241DD9ECCCB#64, 0x4091D62580F717C8#64), (0x406A4A5A6336CC6D#64, 0x402D014C529C77F3#64), (0x4077ADB204AF6805#64, 0x403376D74ADD903F#64), (0x3E32A29BC8AB322A#64, 0x3F11447431C03B63#64), (0x4010000000000000#64, 0x4000000000000000#64), (0x4000000000000000#64, 0x3FF6A09E667F3BCD#64), (0x3FD0000000000000#64, 0x3FE0000000000000#64), (0x12688B70E62B#64, 0x1FC1297872D9CBAE#64), (0xBFF0000000000000#64, 0x7FF8000000000000#64), (0x0#64, 0x0#64), (0x8000000000000000#64, 0x8000000000000000#64), (0x7FF0000000000000#64, 0x7FF0000000000000#64)] : List _).all (fun (a, r) => F64.sqrt a == r) = true := by decide +kernel

/-- `sqrt` in binary32: random arguments. -/
theorem f32_sqrt :
    ([(0x3C7F0F7D#32, 0x3DFF87A2#32), (0x45ADCC93#32, 0x429526E2#32), (0x3CC1B10D#32, 0x3E1D74D8#32), (0x44C03E17#32, 0x421CDDC8#32), (0x452B4DE4#32, 0x425169C8#32), (0x45A92DE7#32, 0x429327FE#32), (0x4739821C#32, 0x4359EC19#32), (0x488FAF9D#32, 0x44079DCC#32), (0x36C2EBF2#32, 0x3B1DF4A2#32), (0x4189F9CB#32, 0x4084E4F1#32)] : List _).all (fun (a, r) => F32.sqrt a == r) = true := by decide +kernel

/-- `Math.floor`: halves, small fractions of both signs, ±0, large and subnormal values, ∞, NaN (a zero keeps the argument's sign). -/
theorem f64_floor :
    ([(0x4004000000000000#64, 0x4000000000000000#64), (0x400C000000000000#64, 0x4008000000000000#64), (0xC004000000000000#64, 0xC008000000000000#64), (0xC00C000000000000#64, 0xC010000000000000#64), (0x3FD3333333333333#64, 0x0#64), (0xBFD3333333333333#64, 0xBFF0000000000000#64), (0x3FE0000000000000#64, 0x0#64), (0xBFE0000000000000#64, 0xBFF0000000000000#64), (0x3FF8000000000000#64, 0x3FF0000000000000#64), (0x7E37E43C8800759C#64, 0x7E37E43C8800759C#64), (0x8000000000000000#64, 0x8000000000000000#64), (0x0#64, 0x0#64), (0x432FFFFFFFFFFFFF#64, 0x432FFFFFFFFFFFFE#64), (0x401C000000000000#64, 0x401C000000000000#64), (0xC01D000000000000#64, 0xC020000000000000#64), (0x12688B70E62B#64, 0x0#64), (0x7FF0000000000000#64, 0x7FF0000000000000#64), (0x7FF8000000000000#64, 0x7FF8000000000000#64)] : List _).all (fun (a, r) => F64.toIntegral 0 a == r) = true := by decide +kernel

/-- `Math.ceil`: halves, small fractions of both signs, ±0, large and subnormal values, ∞, NaN (a zero keeps the argument's sign). -/
theorem f64_ceil :
    ([(0x4004000000000000#64, 0x4008000000000000#64), (0x400C000000000000#64, 0x4010000000000000#64), (0xC004000000000000#64, 0xC000000000000000#64), (0xC00C000000000000#64, 0xC008000000000000#64), (0x3FD3333333333333#64, 0x3FF0000000000000#64), (0xBFD3333333333333#64, 0x8000000000000000#64), (0x3FE0000000000000#64, 0x3FF0000000000000#64), (0xBFE0000000000000#64, 0x8000000000000000#64), (0x3FF8000000000000#64, 0x4000000000000000#64), (0x7E37E43C8800759C#64, 0x7E37E43C8800759C#64), (0x8000000000000000#64, 0x8000000000000000#64), (0x0#64, 0x0#64), (0x432FFFFFFFFFFFFF#64, 0x4330000000000000#64), (0x401C000000000000#64, 0x401C000000000000#64), (0xC01D000000000000#64, 0xC01C000000000000#64), (0x12688B70E62B#64, 0x3FF0000000000000#64), (0x7FF0000000000000#64, 0x7FF0000000000000#64), (0x7FF8000000000000#64, 0x7FF8000000000000#64)] : List _).all (fun (a, r) => F64.toIntegral 1 a == r) = true := by decide +kernel

/-- `Math.rint`: halves, small fractions of both signs, ±0, large and subnormal values, ∞, NaN (a zero keeps the argument's sign). -/
theorem f64_rint :
    ([(0x4004000000000000#64, 0x4000000000000000#64), (0x400C000000000000#64, 0x4010000000000000#64), (0xC004000000000000#64, 0xC000000000000000#64), (0xC00C000000000000#64, 0xC010000000000000#64), (0x3FD3333333333333#64, 0x0#64), (0xBFD3333333333333#64, 0x8000000000000000#64), (0x3FE0000000000000#64, 0x0#64), (0xBFE0000000000000#64, 0x8000000000000000#64), (0x3FF8000000000000#64, 0x4000000000000000#64), (0x7E37E43C8800759C#64, 0x7E37E43C8800759C#64), (0x8000000000000000#64, 0x8000000000000000#64), (0x0#64, 0x0#64), (0x432FFFFFFFFFFFFF#64, 0x4330000000000000#64), (0x401C000000000000#64, 0x401C000000000000#64), (0xC01D000000000000#64, 0xC01C000000000000#64), (0x12688B70E62B#64, 0x0#64), (0x7FF0000000000000#64, 0x7FF0000000000000#64), (0x7FF8000000000000#64, 0x7FF8000000000000#64)] : List _).all (fun (a, r) => F64.toIntegral 2 a == r) = true := by decide +kernel

/-- Toward −∞ in binary32. -/
theorem f32_floor :
    ([(0x40200000#32, 0x40000000#32), (0xC0200000#32, 0xC0400000#32), (0x3FC00000#32, 0x3F800000#32), (0x3E99999A#32, 0x0#32), (0xBF333333#32, 0xBF800000#32)] : List _).all (fun (a, r) => F32.toIntegral 0 a == r) = true := by decide +kernel

/-- `d2l`: toward zero, saturated at the range's ends, NaN to 0. -/
theorem f64_toI64 :
    ([(0x4415AF1D78B58C40#64, 0x7FFFFFFFFFFFFFFF#64), (0xC415AF1D78B58C40#64, 0x8000000000000000#64), (0xC3E0000000000000#64, 0x8000000000000000#64), (0x43E0000000000000#64, 0x7FFFFFFFFFFFFFFF#64), (0xC1E0000000000000#64, 0xFFFFFFFF80000000#64), (0xC1E0000000200000#64, 0xFFFFFFFF7FFFFFFF#64), (0x41E0000000000000#64, 0x80000000#64), (0xBFF8000000000000#64, 0xFFFFFFFFFFFFFFFF#64), (0x4007333333333333#64, 0x2#64), (0x7FF8000000000000#64, 0x0#64), (0xFFF0000000000000#64, 0x8000000000000000#64)] : List _).all (fun (a, r) => F64.toI64 a == r) = true := by decide +kernel

/-- `d2i`: toward zero, saturated at the range's ends, NaN to 0. -/
theorem f64_toI32 :
    ([(0x4415AF1D78B58C40#64, 0x7FFFFFFF#32), (0xC415AF1D78B58C40#64, 0x80000000#32), (0xC3E0000000000000#64, 0x80000000#32), (0x43E0000000000000#64, 0x7FFFFFFF#32), (0xC1E0000000000000#64, 0x80000000#32), (0xC1E0000000200000#64, 0x80000000#32), (0x41E0000000000000#64, 0x7FFFFFFF#32), (0xBFF8000000000000#64, 0xFFFFFFFF#32), (0x4007333333333333#64, 0x2#32), (0x7FF8000000000000#64, 0x0#32), (0xFFF0000000000000#64, 0x80000000#32)] : List _).all (fun (a, r) => F64.toI32 a == r) = true := by decide +kernel

/-- `Math.round` (F64): floor(x + 1/2) exactly, saturated, NaN to 0. -/
theorem f64_round :
    ([(0x4004000000000000#64, 0x3#64), (0xC004000000000000#64, 0xFFFFFFFFFFFFFFFE#64), (0x3FDFFFFFFFFFFFFF#64, 0x0#64), (0x4415AF1D78B58C40#64, 0x7FFFFFFFFFFFFFFF#64), (0xC415AF1D78B58C40#64, 0x8000000000000000#64), (0x7FF8000000000000#64, 0x0#64), (0x3FF8000000000000#64, 0x2#64), (0xBFF8000000000000#64, 0xFFFFFFFFFFFFFFFF#64), (0x401C000000000000#64, 0x7#64), (0x8000000000000000#64, 0x0#64), (0x7FF0000000000000#64, 0x7FFFFFFFFFFFFFFF#64), (0xFFF0000000000000#64, 0x8000000000000000#64), (0x41E65A0BC0000000#64, 0xB2D05E00#64), (0xC1E65A0BC0000000#64, 0xFFFFFFFF4D2FA200#64)] : List _).all (fun (a, r) => F64.round a == r) = true := by decide +kernel

/-- `Math.round` (F32): floor(x + 1/2) exactly, saturated, NaN to 0. -/
theorem f32_round :
    ([(0x40200000#32, 0x3#32), (0xC0200000#32, 0xFFFFFFFE#32), (0x3F000000#32, 0x1#32), (0x60AD78EC#32, 0x7FFFFFFF#32), (0xE0AD78EC#32, 0x80000000#32), (0x7FC00000#32, 0x0#32), (0x3FC00000#32, 0x2#32), (0xBFC00000#32, 0xFFFFFFFF#32), (0x40E00000#32, 0x7#32), (0x80000000#32, 0x0#32), (0x7F800000#32, 0x7FFFFFFF#32), (0xFF800000#32, 0x80000000#32), (0x4F32D05E#32, 0x7FFFFFFF#32), (0xCF32D05E#32, 0x80000000#32)] : List _).all (fun (a, r) => F32.round a == r) = true := by decide +kernel

/-- `Math.fma` (rounded once): random arguments; exact zeros and their signs; ∞ against ∞ and against finite values. -/
theorem f64_fma :
    ([(0xC22051A38097ADAA#64, 0xC0BA50B68571B3AD#64, 0x41340204CE041AB7#64, 0x42EAD6FC0DB81EE1#64), (0x3DED5A63E6C96642#64, 0x3E5DF719948CC5C2#64, 0xBDC1FF758A2D9F54#64, 0xBDC1FF75533477EE#64), (0xC1B3EDC20934DCF8#64, 0xBEFB7DF9FC9D1921#64, 0x3E268185ABA40B43#64, 0x40C11F1025189C63#64), (0xC181BC15E5641031#64, 0x418621E54D0824A6#64, 0x3D9E11A40E0132CC#64, 0xC318883031EE47D7#64), (0xC0E03D24B6577D53#64, 0x3E87160B02C2AFFD#64, 0x40801C040B3DB38B#64, 0x40801BF8541BB0D4#64), (0xBF34B100F770D824#64, 0x41659118CEA9FFEC#64, 0x41B3DCB77B12C6E5#64, 0x41B3DCA989180DC0#64), (0xC1FCB8D6F3B8DED4#64, 0x3FF74F6379D02A25#64, 0x3EA608AD008B2462#64, 0xC204EC1C1B0556A5#64), (0x40E7CE1B79066CDC#64, 0xC094093C55EEC354#64, 0xC2621C3B3E25225C#64, 0xC2621CB27BA55051#64), (0x3F37C03CF7DABCF2#64, 0xC263B48C12FD826E#64, 0x3EF56BCCFCB6DD42#64, 0xC1AD404B027E2932#64), (0x405345EE892FEC5C#64, 0xC207A9286C8736C0#64, 0xBE7DDDD4DBCC980A#64, 0xC26C804A3E4D2F0B#64), (0x3D87FABA7AC8506C#64, 0xBDB04246074AC2F4#64, 0xC13DA3A1DC55112F#64, 0xC13DA3A1DC55112F#64), (0x4051B2DA8856994C#64, 0x41139F5FBF490019#64, 0x4017F7F5EAF8686C#64, 0x4175B4AF26FAE4A8#64), (0xC0A47583A67B052B#64, 0xC20E10DACBD0F7E1#64, 0xC052D4E90D8C6A1C#64, 0x42C338F210C66052#64), (0x3F922B329093A175#64, 0x3E31D8CC243ED3D0#64, 0x4096F4E10BFFC764#64, 0x4096F4E10BFFC8A8#64), (0xC0DA1249544E3CAB#64, 0x4066FCD5242C6097#64, 0x40BD86DE1E31CD10#64, 0xC152B32E5B16F8DE#64), (0x3D9117CF0D97DE20#64, 0xBE248F3C2C57A01C#64, 0xBEE79A0E26A3BFDA#64, 0xBEE79A0E26A3BFDF#64), (0x8000000000000000#64, 0x3FF0000000000000#64, 0x8000000000000000#64, 0x8000000000000000#64), (0x3FF0000000000000#64, 0xBFF0000000000000#64, 0x3FF0000000000000#64, 0x0#64), (0x0#64, 0xBFF0000000000000#64, 0x8000000000000000#64, 0x8000000000000000#64), (0x8000000000000000#64, 0xBFF0000000000000#64, 0x8000000000000000#64, 0x0#64), (0x3FF0000000000000#64, 0x0#64, 0x8000000000000000#64, 0x0#64), (0x7FF0000000000000#64, 0x7FF0000000000000#64, 0xFFF0000000000000#64, 0x7FF8000000000000#64), (0x7FF0000000000000#64, 0xFFF0000000000000#64, 0xFFF0000000000000#64, 0xFFF0000000000000#64), (0x7FF0000000000000#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64), (0x7FF0000000000000#64, 0x4000000000000000#64, 0xFFF0000000000000#64, 0x7FF8000000000000#64), (0x0#64, 0x7FF0000000000000#64, 0x3FF0000000000000#64, 0x7FF8000000000000#64), (0x4000000000000000#64, 0x4008000000000000#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64), (0x7FF0000000000000#64, 0xBFF0000000000000#64, 0x4014000000000000#64, 0xFFF0000000000000#64), (0x3FF0000000000001#64, 0x3FEFFFFFFFFFFFFF#64, 0xBFF0000000000000#64, 0x3C9FFFFFFFFFFFFE#64)] : List _).all (fun (a, b, c, r) => F64.fma a b c == r) = true := by decide +kernel

/-- A binary32 NaN is one in binary32 (not read as a binary64), and the canonical NaN replaces any other. -/
theorem f32_nan_format : F32.isNaN 0x7FC00000#32 = true ∧ F32.isNaN 0x7F800000#32 = false ∧
    F32.canon 0x7F800001#32 = 0x7FC00000#32 ∧ F32.canon 0x3F800000#32 = 0x3F800000#32 ∧
    F64.canon 0x7FF0000000000001#64 = 0x7FF8000000000000#64 := by decide +kernel

/-- `dadd` at exact halves: ties go to the even neighbour. -/
theorem f64_add_ties :
    ([(0x3FF0000000000000#64, 0x3CA0000000000000#64, 0x3FF0000000000000#64), (0x3FF0000000000001#64, 0x3CA0000000000000#64, 0x3FF0000000000002#64), (0x3FF0000000000000#64, 0x3CB8000000000000#64, 0x3FF0000000000002#64), (0x4340000000000000#64, 0x3FF0000000000000#64, 0x4340000000000000#64), (0x4340000000000001#64, 0x3FF0000000000000#64, 0x4340000000000002#64)] : List _).all (fun (a, b, r) => F64.add a b == r) = true := by decide +kernel

/-- `Math.pow` where its Javadoc fixes the result exactly (special cases, integer powers that are
    doubles); `none` where it only bounds the error. -/
theorem f64_pow :
    ([(0x4000000000000000#64, 0x4024000000000000#64, some 0x4090000000000000#64), (0x4000000000000000#64, 0xC008000000000000#64, some 0x3FC0000000000000#64), (0xC000000000000000#64, 0x4008000000000000#64, some 0xC020000000000000#64), (0xBFF0000000000000#64, 0xC008000000000000#64, some 0xBFF0000000000000#64), (0xBFF0000000000000#64, 0xC000000000000000#64, some 0x3FF0000000000000#64), (0x3FF0000000000000#64, 0x7FF0000000000000#64, some 0x7FF8000000000000#64), (0x3FE0000000000000#64, 0x7FF0000000000000#64, some 0x0#64), (0x4000000000000000#64, 0x7FF0000000000000#64, some 0x7FF0000000000000#64), (0x4000000000000000#64, 0xFFF0000000000000#64, some 0x0#64), (0x3FE0000000000000#64, 0xFFF0000000000000#64, some 0x7FF0000000000000#64), (0xBFE0000000000000#64, 0x7FF0000000000000#64, some 0x0#64), (0xC000000000000000#64, 0x7FF0000000000000#64, some 0x7FF0000000000000#64), (0x4008000000000000#64, 0x403E000000000000#64, some 0x42E76838794F1720#64), (0x4024000000000000#64, 0x4036000000000000#64, some 0x4480F0CF064DD592#64), (0x8000000000000000#64, 0x4008000000000000#64, some 0x8000000000000000#64), (0x8000000000000000#64, 0xC008000000000000#64, some 0xFFF0000000000000#64), (0x8000000000000000#64, 0x4000000000000000#64, some 0x0#64), (0xC000000000000000#64, 0x3FE0000000000000#64, some 0x7FF8000000000000#64), (0x7FF8000000000000#64, 0x3FF0000000000000#64, some 0x7FF8000000000000#64), (0x4014000000000000#64, 0x3FF0000000000000#64, some 0x4014000000000000#64), (0xC008000000000000#64, 0x4000000000000000#64, some 0x4022000000000000#64), (0x4000000000000000#64, 0xC090C80000000000#64, some 0x1#64), (0x4008000000000000#64, 0x4041000000000000#64, none), (0x4000000000000000#64, 0x3FE0000000000000#64, none)] : List (F64 × F64 × Option F64)).all
      (fun (a, b, r) => F64.pow? a b == r) = true := by decide +kernel

/-- Quotients and a root whose truncated form is exactly between two neighbours, with a
    remainder: there the rounding depends on the sticky bit (found by search; the expected
    values are IEEE 754's).  The dividends are subnormal: few significant bits, few guard bits. -/
theorem f32_div_sticky :
    ([(0xA#32, 0x33099387#32, 0x314DCE5#32), (0x1#32, 0xF261601#32, 0x25454BA2#32), (0xD#32, 0x276DAFE0#32, 0xEE00695#32)]
      : List _).all (fun (a, b, r) => F32.div a b == r) = true := by decide +kernel
theorem f64_div_sticky :
    ([(0x1E#64, 0x349C981947C89587#64, 0x870C9627851B96A#64), (0x2#64, 0x40CE36D1573E7CD#64, 0x38C1B92FE653B2B9#64)]
      : List _).all (fun (a, b, r) => F64.div a b == r) = true := by decide +kernel
theorem f32_sqrt_sticky : F32.sqrt 0x3D702086#32 = 0x3E77EFC1#32 := by decide +kernel

/-! ### The class table and the combinators of the step -/

/-- UTF-16 code units from groups of four hexadecimal digits, of either case. -/
theorem unitsOfHex_units : unitsOfHex "1234abCDffff".toList = [0x1234, 0xABCD, 0xFFFF] := by decide

/-- A small class table: 0 a plain class; 1 a hidden class (private: modifiers 0x1A); 2 a class
    defined at run time; 3 a class with a static initialiser; 4 a class after which 3 is
    initialised; 5 a class after which 0 is; 6 a class with static fields. -/
def tTable : ClassTable := fun c =>
  match c with
  | 0 => some { name := "p/A", supers := [], fields := #[], module := "java.base" }
  | 1 => some { name := "p/B", supers := [], fields := #[], hidden := true, modifiers := 0x1A }
  | 2 => some { name := "p/C", supers := [], fields := #[], runtime := true }
  | 3 => some { name := "p/D", supers := [], fields := #[], clinit := some 7 }
  | 4 => some { name := "p/E", supers := [], fields := #[], initFirst := [3] }
  | 5 => some { name := "p/F", supers := [], fields := #[], initFirst := [0] }
  | 6 => some { name := "p/G", supers := [], fields := #[], statics := #[.int 0] }
  | _ => none

/-- Whether an initialisation can fail: yes with a static initialiser or static fields, or
    one before it; no otherwise; yes when the depth is used up or the class is unknown. -/
theorem canFail_cases :
    tTable.canFail 3 3 = true ∧ tTable.canFail 3 4 = true ∧ tTable.canFail 3 5 = false ∧
    tTable.canFail 3 6 = true ∧ tTable.canFail 3 0 = false ∧ tTable.canFail 0 0 = true ∧
    tTable.canFail 3 9 = true ∧ tTable.canFail 1 4 = true := by decide

/-- An unknown class is a subclass of nothing but itself, and neither hidden nor defined at run time. -/
theorem unknown_class : tTable.isSub 9 0 = false ∧ tTable.isHiddenTy (.cls 9) = false ∧
    tTable.isRuntimeTy (.cls 9) = false := by decide

/-- The module and loader of a class, which a hidden class or one defined at run time does not
    show; the message of an `ArrayStoreException` for such a class is not the JVM's to give. -/
theorem placeOf_cases : tTable.placeOf (.cls 0) = some ("java.base", 0) ∧ tTable.placeOf (.cls 1) = none ∧
    tTable.placeOf (.cls 2) = none ∧ tTable.storeMsg (.cls 1) = .opaque ∧ tTable.storeMsg (.cls 2) = .opaque := by
  decide

/-- An array type's `Class` modifiers: `final abstract` and the visibility of its element type
    (private here: 0x1A % 8 = 2). -/
theorem modifiersOf_array : tTable.modifiersOf (.arr (.cls 1)) = 0x412 ∧ tTable.modifiersOf (.arr (.prim .int)) = 0x411 := by decide

/-- HotSpot's place texts: java.* modules of the bootstrap and platform loaders, jdk.* modules
    of any built-in loader, the unnamed module of the application loader; nothing else. -/
theorem placeText_cases :
    ClassTable.placeText ("java.base", 0) = some "module java.base of loader 'bootstrap'" ∧
    ClassTable.placeText ("java.sql", 2) = none ∧ ClassTable.placeText ("com.x", 2) = none ∧
    ClassTable.placeText ("jdk.x", 2) = some "module jdk.x of loader 'app'" ∧
    ClassTable.placeText ("", 2) = some "unnamed module of loader 'app'" := by decide +kernel

/-- Entry 66 of a table in rows of 64 is the third of the second row. -/
theorem tableGet_rows :
    tableGet #[(Array.range 64).map (fun i => some i), #[some 100, some 101, some 102]] 66 = some 102 := by decide

/-- `double` is a primitive type. -/
theorem double_primitive : Ty.isPrimitive .double = true := by decide

/-- An exception or an end of the run is handed on unchanged: after a request that did not
    return (`thenOk`), that did neither return nor throw (`thenCall`), that did not throw (`thenThrew`). -/
theorem then_hand_on :
    thenOk (some (.threw 1 {})) (fun _ => some .stuck) = some (.threw 1 {}) ∧
    thenCall (some (.exited 3#32 {})) .void (fun _ _ => some .stuck) (fun _ _ => some .stuck) = some (.exited 3#32 {}) ∧
    thenThrew (some (.returned none {})) (fun _ _ => some .stuck) = some (.returned none {}) := by decide

/-- An array is not caught by a handler for a class (it is no instance of one, as far as `catches` asks). -/
theorem catches_array : Program.catches iProg { objs := #[.iarr .int #[]] } 0 0 = false := by decide

/-! ### Native methods whose behaviour their Javadoc fixes -/

/-- A native method of the model, in the small class table, the environment that answers 2. -/
def nb (key : String) (args : List Value) (h : Heap := {}) : NativeResult := nativeBody twoEnv netMeta tTable key args h

/-- The exception a native method makes the JVM raise. -/
def sysOf : NativeResult → Option SysExn
  | .sys e _ _ => some e
  | _ => none

/-- A heap with the `Class` object of `int` at 1. -/
def intMirrorHeap : Heap := (({} : Heap).mirror tTable (.prim .int)).2

/-- `System.identityHashCode(null)` is 0 ("The hash code for the null reference is zero"); an
    object's hash code is the environment's, a question of its own. -/
theorem identityHashCode_null :
    numbered (nb "java/lang/System.identityHashCode:(Ljava/lang/Object;)I" [.ref .null]) = some (some (.int 0#32), #[], [], 0) := by
  decide +kernel
theorem hashCode_asks :
    (numbered (nb "java/lang/Object.hashCode:()I" [.ref (.addr 0)] { objs := #[.obj 0 #[]] })).map (·.2.2.2) = some 1 ∧
    (numbered (nb "java/lang/System.identityHashCode:(Ljava/lang/Object;)I" [.ref (.addr 0)] { objs := #[.obj 0 #[]] })).map (·.2.2.2) = some 1 := by
  decide +kernel

/-- `Adler32.update(adler, b)` adds the low eight bits of `b`. -/
theorem adler32_low_byte :
    numbered (nb "java/util/zip/Adler32.update:(II)I" [.int 1#32, .int 0x161#32]) = some (some (.int 0x00620062#32), #[], [], 0) := by
  decide +kernel

/-- `Array.get`: `NullPointerException` for `null`, `ArrayIndexOutOfBoundsException` at the length;
    `Array.set` stores at the index, in the array given. -/
theorem array_get_null :
    sysOf (nb "java/lang/reflect/Array.get:(Ljava/lang/Object;I)Ljava/lang/Object;" [.ref .null, .int 0#32]) = some .nullPointer := by
  decide +kernel
theorem array_get_length :
    sysOf (nb "java/lang/reflect/Array.get:(Ljava/lang/Object;I)Ljava/lang/Object;" [.ref (.addr 0), .int 2#32]
      { objs := #[.rarr (.cls 0) #[.null, .null]] }) = some .arrayIndex := by
  decide +kernel
theorem array_set_element :
    numbered (nb "java/lang/reflect/Array.set:(Ljava/lang/Object;ILjava/lang/Object;)V" [.ref (.addr 1), .int 1#32, .ref .null]
      { objs := #[.rarr (.cls 0) #[.addr 0, .addr 0], .rarr (.cls 0) #[.addr 0, .addr 0]] }) =
    some (none, #[.rarr (.cls 0) #[.addr 0, .addr 0], .rarr (.cls 0) #[.addr 0, .null]], [], 0) := by
  decide +kernel

/-- `Array.newArray`: a negative length raises `NegativeArraySizeException`; zero is a length. -/
theorem newArray_negative :
    sysOf (nb "java/lang/reflect/Array.newArray:(Ljava/lang/Class;I)Ljava/lang/Object;" [.ref (.addr 1), .int (-1#32)] intMirrorHeap) =
      some .negativeArraySize := by
  decide +kernel
theorem newArray_empty :
    (match nb "java/lang/reflect/Array.newArray:(Ljava/lang/Class;I)Ljava/lang/Object;" [.ref (.addr 1), .int 0#32] intMirrorHeap with
     | .ret v h => some (v, h.objs.back?) | _ => none) = some (some (.ref (.addr 2)), some (.iarr .int #[])) := by
  decide +kernel

/-- `Object.notify` without the monitor raises `IllegalMonitorStateException`; with it, nothing. -/
theorem notify_not_owner : sysOf (nb "java/lang/Object.notify:()V" [.ref (.addr 0)] { objs := #[.obj 0 #[]] }) = some .illegalMonitorState := by
  decide +kernel
theorem notify_owner :
    numbered (nb "java/lang/Object.notify:()V" [.ref (.addr 0)] { objs := #[.obj 0 #[]], locks := [(0, 1)] }) = some (none, #[.obj 0 #[]], [], 0) := by
  decide +kernel

/-- `Class.isHidden` of `int.class` is false. -/
theorem isHidden_int :
    (numbered (nb "java/lang/Class.isHidden:()Z" [.ref (.addr 1)] intMirrorHeap)).map (·.1) = some (some (.int 0#32)) := by
  decide +kernel

/-! ### Access control at resolution (JVMS §5.4.4)

Classes of one module "m": 0 `p/A` and 1 `p/B` in one package and one nest; 2 `q/C` public and
3 `q/D` not, of another package; 4 `r/S` public, with the subclasses 5 `s/K` and 6 `t/L`;
7 `u/M` public, of the module "n".  The
callers are the `Class` objects of 0 (at 1) and of 5 (at 2). -/

def aTable : ClassTable := fun c =>
  match c with
  | 0 => some { name := "p/A", supers := [], fields := #[], module := "m" }
  | 1 => some { name := "p/B", supers := [], fields := #[], module := "m" }
  | 2 => some { name := "q/C", supers := [], fields := #[], module := "m" }
  | 3 => some { name := "q/D", supers := [], fields := #[], module := "m" }
  | 4 => some { name := "r/S", supers := [], fields := #[], module := "m" }
  | 5 => some { name := "s/K", supers := [4], fields := #[], module := "m" }
  | 6 => some { name := "t/L", supers := [4], fields := #[], module := "m" }
  | 7 => some { name := "u/M", supers := [], fields := #[], module := "n" }
  | _ => none
def aMeta : Meta :=
  { netMeta with
    classFlags := fun c => if c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 7 then 1 else 0
    nestHost := fun c => if c ≤ 1 then some 0 else none }
def aHeap : Heap := ((({} : Heap).mirror aTable (.cls 0)).2.mirror aTable (.cls 5)).2
/-- May the caller refer through class `c` to a member of `d` with these access flags? -/
def acc (caller : Ref) (c d m : Nat) := memberAccess aMeta aTable aHeap caller c d m

theorem access_cases :
    [acc .null 3 3 0, acc (.addr 1) 1 1 0, acc (.addr 1) 2 2 1, acc (.addr 1) 2 2 0, acc (.addr 1) 3 3 1,
     acc (.addr 1) 1 1 2, acc (.addr 1) 2 2 2, acc (.addr 2) 5 4 4, acc (.addr 2) 4 4 4, acc (.addr 2) 6 4 4,
     acc (.addr 2) 6 4 12, acc (.addr 1) 4 4 4, acc (.addr 1) 1 1 1, acc (.addr 1) 7 7 1] =
    -- no caller; package access; public member of a public class; package member of another
    -- package; public member of a class that is not public; private in the nest; private,
    -- nest unknown; protected through the caller's class, through the declaring class, through
    -- a sibling subclass (not an instance member), the same when static; protected without
    -- being a subclass; public in the package; a public class of another module (whether "m"
    -- reads "n" and "n" exports the package, the model does not know)
    [some true, some true, some true, some false, some false, some true, none, some true, some true,
     some false, some true, some false, some true, none] := by
  decide +kernel

/-! ### Helpers of the native methods -/

/-- `System.arraycopy`'s bounds: no position or length negative, both ranges inside their arrays. -/
theorem copyInRange_cases :
    copyInRange 1#32 0#32 2#32 3 2 = true ∧ copyInRange 2#32 0#32 2#32 3 5 = false ∧ copyInRange 0#32 1#32 2#32 3 2 = false ∧
    copyInRange (-1#32) 0#32 1#32 3 3 = false ∧ copyInRange 0#32 (-1#32) 1#32 3 3 = false ∧
    copyInRange 0#32 0#32 (-1#32) 3 3 = false := by decide

/-- UTF-8 to UTF-16: one, two, three and four bytes (the last a surrogate pair); U+FFFF and
    U+10000 on either side of the pairs. -/
theorem utf16OfUtf8_cases :
    utf16OfUtf8 [0x7F] = [127] ∧ utf16OfUtf8 [0xC2, 0x80] = [128] ∧ utf16OfUtf8 [0xE2, 0x82, 0xAC] = [8364] ∧
    utf16OfUtf8 [0xF0, 0x9F, 0x98, 0x80] = [55357, 56832] := by decide
theorem utf16OfCode_cases : utf16OfCode 65535 = [65535] ∧ utf16OfCode 65536 = [55296, 56320] := by decide

/-- Multicast addresses: IPv4 224.0.0.0 to 239.255.255.255, IPv6 ff00::/8. -/
theorem isGroupAddr_cases :
    isGroupAddr [224, 0, 0, 1] = true ∧ isGroupAddr [239, 255, 255, 255] = true ∧ isGroupAddr [240, 0, 0, 0] = false ∧
    isGroupAddr [223, 0, 0, 0] = false ∧ isGroupAddr ([255] ++ List.replicate 15 0) = true ∧
    isGroupAddr ([254] ++ List.replicate 15 0) = false ∧ isGroupAddr [255, 0, 0, 0] = false := by decide

/-- New arrays (`Array.newInstance`) start out zero. -/
theorem newArrayOf_zero :
    newArrayOf (.prim .int) 2 = some (.iarr .int #[0, 0]) ∧ newArrayOf .long 2 = some (.larr false #[0, 0]) ∧
    newArrayOf .double 2 = some (.larr true #[0, 0]) := by decide

/-- The message of an `ArrayStoreException` of `arraycopy` is not the model's to give when
    either element type is a hidden class or one defined at run time. -/
theorem arraycopyElemMsg_opaque :
    arraycopyElemMsg tTable (.cls 1) (.cls 0) = .opaque ∧ arraycopyElemMsg tTable (.cls 2) (.cls 0) = .opaque ∧
    arraycopyElemMsg tTable (.cls 0) (.cls 1) = .opaque ∧ arraycopyElemMsg tTable (.cls 0) (.cls 2) = .opaque := by decide

/-- Unless a program's reflective data says otherwise, no class has a finalizer and no frame
    is hidden or native. -/
theorem meta_defaults : netMeta.finalizes 0 = false ∧ netMeta.hiddenFrame 0 "x" = false ∧ netMeta.nativeFrame 0 "x" = false := by
  decide

/-- The 4-byte UTF-8 form takes every bit of its last three bytes (U+1F601). -/
theorem utf16OfUtf8_four : utf16OfUtf8 [0xF0, 0x9F, 0x98, 0x81] = [55357, 56833] := by decide

/-- A resource `X.class` of the image: `X` a class the model knows, or a `module-info`. -/
theorem imageClassFile_cases :
    imageClassFile netMeta "java/net/ModelNet.class" = true ∧ imageClassFile netMeta "module-info.class" = true ∧
    imageClassFile netMeta "java/net/Other.class" = false ∧ imageClassFile netMeta "java/net/ModelNet" = false := by
  decide +kernel

/-- A type is assignable to itself and to its supertypes only. -/
theorem assignable_cases : tTable.assignable (.cls 0) (.cls 0) = true ∧ tTable.assignable (.cls 0) (.cls 1) = false := by
  decide

/-- `dcmpg`-based "less than" is false when an operand is NaN (`dcmpl` would say less). -/
theorem ltD_nan : F64.ltD 0x7FF8000000000000#64 0x3FF0000000000000#64 = false ∧
    F64.ltD 0#64 0x3FF0000000000000#64 = true := by decide

/-- `arraycopy` from an object that is no array: the message names its class, unless the class is
    hidden or one of the run time's own. -/
theorem arraycopyKindMsg_cases :
    arraycopyKindMsg tTable { objs := #[.obj 1 #[], .obj 1 #[]] } 0 1 = .opaque ∧
    arraycopyKindMsg tTable { objs := #[.obj 2 #[], .obj 2 #[]] } 0 1 = .opaque ∧
    arraycopyKindMsg tTable { objs := #[.obj 0 #[], .obj 0 #[]] } 0 1 ≠ .opaque := by decide

/-- Socket 7 after a change of its group memberships (the system agrees: `sayEnv 0`). -/
def groupStep (h : Heap) (add : Bool) (list : String) (src : List Nat) : Heap :=
  match groupChange (sayEnv 0) h 7 add list [224, 0, 0, 1] 4 0 src with
  | .ret _ h' => h'
  | _ => {}
def gJoined : Heap := groupStep {} true "members" []

/-- Joining a group for every sender takes their datagrams there; leaving it (which answers 0)
    stops that; blocking one sender stops only that sender's. -/
theorem group_cases :
    gJoined.takesGroup 7 [224, 0, 0, 1] 4 0 [10, 0, 0, 9] = true ∧
    gJoined.takesGroup 7 [224, 0, 0, 2] 4 0 [10, 0, 0, 9] = false ∧
    (groupStep gJoined false "members" []).takesGroup 7 [224, 0, 0, 1] 4 0 [10, 0, 0, 9] = false ∧
    (groupStep gJoined true "blocked" [10, 0, 0, 9]).takesGroup 7 [224, 0, 0, 1] 4 0 [10, 0, 0, 9] = false ∧
    (groupStep gJoined true "blocked" [10, 0, 0, 9]).takesGroup 7 [224, 0, 0, 1] 4 0 [10, 0, 0, 8] = true ∧
    (match groupChange (sayEnv 0) gJoined 7 false "members" [224, 0, 0, 1] 4 0 [] with
     | .ret (some (.int x)) _ => x == 0#32 | _ => false) = true := by decide

/-! ### `MethodHandleNatives.resolve` (HotSpot's `MethodHandles::resolve_MemberName`)

A class table with `p/A` (3), an interface `p/I` (4), `p/B` (5: extends `p/A`, implements
`p/I`), `p/C` (10: its superclass 11 is not in the table), `MemberName` (6), `MethodType` (7),
`ResolvedMethodName` (8), `MethodHandle` (9) and `jvm2lean/Boot` (12). -/

def rTable : ClassTable := fun c =>
  match c with
  | 3 => some { name := "p/A", supers := [], fields := #[] }
  | 4 => some { name := "p/I", supers := [], fields := #[], isInterface := true }
  | 5 => some { name := "p/B", super := some 3, supers := [3, 4], fields := #[] }
  | 6 => some { name := "java/lang/invoke/MemberName", supers := [], fieldNames := ["clazz", "name", "type", "flags", "method"],
                fields := #[.ref .null, .ref .null, .ref .null, .int 0#32, .ref .null] }
  | 7 => some { name := "java/lang/invoke/MethodType", supers := [], fieldNames := ["rtype", "ptypes"],
                fields := #[.ref .null, .ref .null] }
  | 8 => some { name := "java/lang/invoke/ResolvedMethodName", supers := [], fieldNames := ["vmholder"], fields := #[.ref .null] }
  | 9 => some { name := "java/lang/invoke/MethodHandle", supers := [], fields := #[] }
  | 10 => some { name := "p/C", super := some 11, supers := [11], fields := #[] }
  | 12 => some { name := "jvm2lean/Boot", supers := [], fields := #[] }
  | _ => none

def rField (name : String) (mods : Nat) (trusted : Bool := false) : FieldMeta :=
  { name, ty := some (.prim .int), modifiers := mods, trustedFinal := trusted, signature := none, annotated := false }
def rExec (name : String) (mods : Nat) (cs : Bool := false) : ExecMeta :=
  { name, id := none, params := [], ret := some .void, exceptions := [], modifiers := mods, signature := none,
    annotated := false, paramAnnotated := false, hasDefault := false, callerSensitive := cs }

/-- `p/A`: static final `x` (trusted), `y`, static `s`; static caller-sensitive `m`, `public final v`,
    caller-sensitive `w`, a constructor.  `p/I` declares `q` and `z`, `p/B` declares `z`; class
    11 declares `u`.  `Boot`'s helpers that throw the errors of resolution: 1 to 4. -/
def rMeta : Meta :=
  { netMeta with
    fields := fun c => match c with
      | 3 => [rField "x" 24 true, rField "y" 1, rField "s" 8]
      | 4 => [rField "q" 25, rField "z" 25]
      | 5 => [rField "z" 1]
      | _ => []
    execs := fun c => match c with
      | 3 => [rExec "m" 9 true, rExec "v" 17, rExec "w" 1 true, rExec "<init>" 1]
      | 11 => [rExec "u" 1]
      | _ => []
    classNamed := fun s =>
      if s = "jvm2lean/Boot" then some 12 else if s = "java/lang/invoke/ResolvedMethodName" then some 8 else none
    declared := fun c s =>
      if c ≠ 12 then none
      else if s = "noSuchFieldError:(Ljava/lang/String;)V" then some 1
      else if s = "noSuchMethodError:(Ljava/lang/String;)V" then some 2
      else if s = "illegalAccessError:(Ljava/lang/String;)V" then some 3
      else if s = "incompatibleClassChange:(Ljava/lang/String;)V" then some 4 else none }

/-- A heap with a `MemberName` (its address first) for member `name` of class `c` with these
    flags; its type is `int` for a field, `()V` for a method. -/
def rHeap (c : Nat) (name : String) (flags : Nat) : Nat × Heap :=
  let (ca, h1) := ({} : Heap).mirror rTable (.cls c)
  let (na, h2) := h1.newString name
  let tyh : Nat × Heap :=
    bif decide ((flags / 262144) % 2 = 1) then h2.mirror rTable (.prim .int)
    else
      let vh := h2.mirror rTable .void
      let h4 := vh.2.alloc (.rarr (.cls Cls.class_) #[])
      (h4.size, h4.alloc (.obj 7 #[.ref (.addr vh.1), .ref (.addr vh.2.size)]))
  (tyh.2.size, tyh.2.alloc (.obj 6 #[.ref (.addr ca), .ref (.addr na), .ref (.addr tyh.1), .int (BitVec.ofNat 32 flags), .ref .null]))

/-- Resolve that `MemberName` (no caller: no access check), speculatively or not, through the
    native method. -/
def rRes (c : Nat) (name : String) (flags : Nat) (spec : Bool := false) : NativeResult :=
  nativeBody twoEnv rMeta rTable
    "java/lang/invoke/MethodHandleNatives.resolve:(Ljava/lang/invoke/MemberName;Ljava/lang/Class;IZ)Ljava/lang/invoke/MemberName;"
    [.ref (.addr (rHeap c name flags).1), .ref .null, .int 0#32, .int (bif spec then 1#32 else 0#32)] (rHeap c name flags).2

/-- The flags and the class of the resolved `MemberName`. -/
def rOut : NativeResult → Option (Nat × Option Ty)
  | .ret (some (.ref (.addr a))) h =>
    (match h.field? rTable a "flags", h.field? rTable a "clazz" with
     | some (.int f), some (.ref r) => some (f.toNat, h.mirrorTy? r)
     | _, _ => none)
  | _ => none
/-- The helper of `Boot` that throws the `LinkageError`, called with a new message object. -/
def rErr : NativeResult → Option Nat
  | .call (.static 12 g) [.ref (.addr a)] h => (match h.get? a with | some (.opaque _) => some g | _ => none)
  | _ => none
def rFails : NativeResult → Bool
  | .fail _ => true
  | _ => false


/-- Fields: the flags are the field's modifiers, `IS_FIELD`, the reference kind (getfield 1,
    getstatic 2, putfield 3, putstatic 4, by whether the field is static and whether the
    reference writes) and `TRUSTED_FINAL`; a field of the class itself is found even where an
    interface declares one of that name; one only an interface declares is beyond the model;
    no such field: `NoSuchFieldError`, or `null` when resolution is speculative. -/
theorem resolve_fields :
    rOut (rRes 3 "x" (262144 + 2 * 16777216)) = some (24 + 262144 + 2 * 16777216 + 2097152, some (.cls 3)) ∧
    rOut (rRes 3 "x" (262144 + 4 * 16777216)) = some (24 + 262144 + 4 * 16777216 + 2097152, some (.cls 3)) ∧
    rOut (rRes 3 "y" (262144 + 3 * 16777216)) = some (1 + 262144 + 3 * 16777216, some (.cls 3)) ∧
    rOut (rRes 5 "z" (262144 + 1 * 16777216)) = some (1 + 262144 + 1 * 16777216, some (.cls 5)) ∧
    rOut (rRes 3 "s" (262144 + 2 * 16777216)) = some (8 + 262144 + 2 * 16777216, some (.cls 3)) ∧
    rOut (rRes 5 "y" (262144 + 1 * 16777216)) = some (1 + 262144 + 1 * 16777216, some (.cls 3)) ∧
    rFails (rRes 5 "q" (262144 + 1 * 16777216)) = true ∧
    rErr (rRes 5 "nope" (262144 + 1 * 16777216)) = some 1 ∧
    rErr (rRes 3 "nope" (262144 + 2 * 16777216)) = some 1 ∧
    (match rRes 3 "nope" (262144 + 2 * 16777216) true with | .ret (some (.ref .null)) _ => true | _ => false) = true := by
  decide +kernel

/-- Methods: modifiers, `IS_METHOD` or `IS_CONSTRUCTOR`, `CALLER_SENSITIVE`, the reference kind
    (a final method, a constructor: invokespecial 7; else invokevirtual 5), the declaring class
    (here one the table does not have); the JVM's linkers; no such method: `NoSuchMethodError`
    (also for a `linkTo...` of a class the table does not have). -/
theorem resolve_methods :
    rOut (rRes 3 "m" (65536 + 6 * 16777216)) = some (9 + 65536 + 6 * 16777216 + 1048576, some (.cls 3)) ∧
    rOut (rRes 3 "v" (65536 + 5 * 16777216)) = some (17 + 65536 + 7 * 16777216, some (.cls 3)) ∧
    rOut (rRes 3 "w" (65536 + 5 * 16777216)) = some (1 + 65536 + 5 * 16777216 + 1048576, some (.cls 3)) ∧
    rOut (rRes 3 "<init>" (131072 + 7 * 16777216)) = some (1 + 131072 + 7 * 16777216, some (.cls 3)) ∧
    rOut (rRes 10 "u" (65536 + 5 * 16777216)) = some (1 + 65536 + 5 * 16777216, some (.cls 11)) ∧
    rOut (rRes 9 "linkToStatic" (65536 + 6 * 16777216)) = some (4376 + 65536 + 6 * 16777216, some (.cls 9)) ∧
    rErr (rRes 13 "linkToStatic" (65536 + 6 * 16777216)) = some 2 := by
  decide +kernel

/-! ### Finding classes by name -/

/-- `tTable` with `p/H` (20) of loader 2 and a `Reference` class (21). -/
def fTable : ClassTable := fun c =>
  if c = 20 then some { name := "p/H", supers := [], fields := #[], loader := 2 }
  else if c = 21 then some { name := "java/lang/ref/WeakReference", supers := [], fieldNames := ["referent"], fields := #[.ref .null] }
  else tTable c
/-- The program has `p/A` (0), the hidden `p/B` (1) and `p/H`; the run-time image has `p/Q` (of
    the boot loader) and `p/R` (of loader 1) outside the program; `Boot` throws
    `ClassNotFoundException` with helper 5. -/
def fMeta : Meta :=
  { netMeta with
    classNamed := fun s =>
      if s = "p/A" then some 0 else if s = "p/B" then some 1 else if s = "p/H" then some 20
      else if s = "jvm2lean/Boot" then some 12 else none
    otherClass := fun s => if s = "p/Q" then some 0 else if s = "p/R" then some 1 else none
    declared := fun c s => if c = 12 ∧ s = "classNotFound:(Ljava/lang/String;)V" then some 5 else none }

/-- 0: `null`; 1: a `Class` object; 2: `ClassNotFoundException`; 3: beyond the model. -/
def fAns : NativeResult → Nat
  | .ret (some (.ref .null)) _ => 0
  | .ret (some (.ref (.addr _))) _ => 1
  | .call (.static 12 5) _ _ => 2
  | .fail _ => 3
  | _ => 4
/-- Look up name `s` with the loader of number `k` (0: `null`, the bootstrap loader). -/
def fFind (key : String) (s : String) (k : Nat) : Nat :=
  let l := ({} : Heap).loaderObj k
  let n := l.2.newString s
  let args : List Value :=
    if key = "boot" then [.ref (.addr n.1)]
    else if key = "loaded" then [.ref l.1, .ref (.addr n.1)]
    else [.ref (.addr n.1), .ref l.1]
  let key :=
    if key = "boot" then "java/lang/ClassLoader.findBootstrapClass:(Ljava/lang/String;)Ljava/lang/Class;"
    else if key = "loaded" then "java/lang/ClassLoader.findLoadedClass0:(Ljava/lang/String;)Ljava/lang/Class;"
    else "jvm2lean/Boot.findClass:(Ljava/lang/String;Ljava/lang/ClassLoader;)Ljava/lang/Class;"
  fAns (nativeBody twoEnv fMeta fTable key args n.2)

/-- The bootstrap loader finds a class of its own by its binary name (dots), not a hidden class
    and not a name with slashes; a class loaded before is found likewise.  `Class.forName`: an
    array name that is not `[L...;` names no class; a class of the image outside the program
    is beyond the model unless the boot loader may not see it (another loader's) or the name
    has a slash; a class of a loader above the one asked is beyond the model. -/
theorem find_classes :
    [fFind "boot" "p.A" 0, fFind "boot" "p/A" 0, fFind "boot" "p.B" 0,
     fFind "loaded" "p.A" 0, fFind "loaded" "p/A" 0, fFind "loaded" "p.B" 0,
     fFind "forName" "[Ip.Q;" 0, fFind "forName" "[Lp.Q;" 0, fFind "forName" "p.R" 0, fFind "forName" "p.Q" 0,
     fFind "forName" "p/Q" 0, fFind "forName" "p.H" 1] =
    [1, 0, 0, 1, 0, 0, 2, 3, 2, 3, 2, 3] := by decide +kernel

/-- `Reference.refersTo0`, `PhantomReference.refersTo0`: is the argument the referent? -/
def refersTo (o : Ref) (cls : String := "Reference") : Option (Option Value) :=
  match nativeBody twoEnv fMeta fTable ("java/lang/ref/" ++ cls ++ ".refersTo0:(Ljava/lang/Object;)Z") [.ref (.addr 0), .ref o]
      { objs := #[.obj 21 #[.ref (.addr 1)], .obj 0 #[]] } with
  | .ret v _ => some v
  | _ => none
theorem refersTo0_cases : refersTo (.addr 1) = some (boolVal true) ∧ refersTo .null = some (boolVal false) ∧
    refersTo (.addr 1) "PhantomReference" = some (boolVal true) ∧ refersTo .null "PhantomReference" = some (boolVal false) := by
  decide +kernel

/-- `FileInputStream.isRegularFile0`: a descriptor of which the model has the data (other than 0,
    standard input) is a regular file; for others the environment answers (here: no). -/
def regTable : ClassTable := fun c =>
  if c = 22 then some { name := "java/io/FileDescriptor", supers := [], fieldNames := ["fd"], fields := #[.int 0#32] }
  else fTable c
def isRegular (n : Nat) : Option (Option Value) :=
  match nativeBody twoEnv fMeta regTable "java/io/FileInputStream.isRegularFile0:(Ljava/io/FileDescriptor;)Z"
      [.ref .null, .ref (.addr 0)]
      { objs := #[.obj 22 #[.int (BitVec.ofNat 32 n)]], named := [("descriptor 3 data", 0), ("descriptor 0 data", 0)] } with
  | .ret v _ => some v
  | _ => none
theorem isRegularFile0_cases :
    isRegular 3 = some (boolVal true) ∧ isRegular 0 = some (boolVal false) ∧ isRegular 5 = some (boolVal false) := by
  decide +kernel

/-- `FileOutputStream.writeBytes`, `RandomAccessFile.writeBytes0`: a range of the array that is
    not inside it is `IndexOutOfBoundsException` (`Boot`'s helper 6), whatever the stream. -/
def ioMeta : Meta :=
  { fMeta with declared := fun c s => if c = 12 ∧ s = "indexOutOfBounds:(Ljava/lang/String;)V" then some 6 else none }
def writeOOB (key : String) (rest : List Value) : Bool :=
  match nativeBody twoEnv ioMeta fTable key ([.ref .null, .ref (.addr 0)] ++ rest) { objs := #[.iarr .byte #[0#32, 0#32]] } with
  | .call (.static 12 6) _ _ => true
  | _ => false
theorem write_bounds :
    writeOOB "java/io/FileOutputStream.writeBytes:([BIIZ)V" [.int 0#32, .int 5#32, .int 0#32] = true ∧
    writeOOB "java/io/FileOutputStream.writeBytes:([BIIZ)V" [.int 1#32, .int 1#32, .int 0#32] = false ∧
    writeOOB "java/io/RandomAccessFile.writeBytes0:([BII)V" [.int 0#32, .int 5#32] = true ∧
    writeOOB "java/io/RandomAccessFile.writeBytes0:([BII)V" [.int 1#32, .int 1#32] = false := by
  decide +kernel

/-- `FileInputStream.available0` and `readBytes`: standard input and a pipe deliver as much as
    the environment says (here 2, of `available`; 1 + 2 bytes, of a read), a regular file all
    that is left (5 bytes).  Object 0 is the stream, 1 its `FileDescriptor`; descriptor 3 is a
    file of 5 bytes (or a pipe holding them), and standard input holds 5 bytes. -/
def inTable : ClassTable := fun c =>
  if c = 23 then some { name := "java/io/FileInputStream", supers := [], fieldNames := ["fd"], fields := #[.ref .null] }
  else regTable c
def inHeap (fd : Nat) (pipe : Bool) : Heap :=
  { objs := #[.obj 23 #[.ref (.addr 1)], .obj 22 #[.int (BitVec.ofNat 32 fd)],
      .iarr .byte #[0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32, 0#32], .larr false #[0#64],
      .iarr .byte #[1#32, 2#32, 3#32, 4#32, 5#32]],
    named := [("descriptor 3", 3), ("descriptor 3 data", 4)] ++ (if pipe then [("descriptor 3 pipe", 0)] else []) }
def inCount (key : String) (args : List Value) (fd : Nat) (pipe : Bool) : Option Nat :=
  match nativeBody { twoEnv with stdin := [65, 66, 67, 68, 69] } fMeta inTable key (.ref (.addr 0) :: args) (inHeap fd pipe) with
  | .ret (some (.int v)) _ => some v.toNat
  | _ => none
theorem stdin_delivers_choice :
    [inCount "java/io/FileInputStream.available0:()I" [] 0 false,
     inCount "java/io/FileInputStream.available0:()I" [] 3 false,
     inCount "java/io/FileInputStream.available0:()I" [] 3 true,
     inCount "java/io/FileInputStream.readBytes:([BII)I" [.ref (.addr 2), .int 0#32, .int 8#32] 0 false,
     inCount "java/io/FileInputStream.readBytes:([BII)I" [.ref (.addr 2), .int 0#32, .int 8#32] 3 false,
     inCount "java/io/FileInputStream.readBytes:([BII)I" [.ref (.addr 2), .int 0#32, .int 8#32] 3 true] =
    [some 2, some 5, some 2, some 3, some 5, some 3] := by
  decide +kernel

/-- `Thread.sleepNanos0`: the time the run has waited grows by the time slept (from 10 to 17). -/
def sleepTable : ClassTable := fun c =>
  if c = 24 then some { name := "java/lang/Thread", supers := [], fieldNames := ["interrupted"], fields := #[.int 0#32] }
  else tTable c
theorem sleep_waits :
    (match nativeBody twoEnv netMeta sleepTable "java/lang/Thread.sleepNanos0:(J)V" [.long 7#64]
        { objs := #[.obj 24 #[.int 0#32]], thread := some 0, waited := 10 } with
     | .ret none h => h.waited
     | _ => 0) = 17 := by
  decide +kernel

/-- `Array.newArray`, `Array.multiNewArray`: an array type has at most 255 dimensions — an
    array of `int` with 254 dimensions has elements of a type that may be; one with 255 does
    not; 255 lengths make an array type that may be, 256 do not. -/
def arrNews (d : Nat) : Bool :=
  let (a, h) := ({} : Heap).mirror tTable (arrTimes d (.prim .int))
  match nativeBody twoEnv netMeta tTable "java/lang/reflect/Array.newArray:(Ljava/lang/Class;I)Ljava/lang/Object;"
      [.ref (.addr a), .int 0#32] h with
  | .ret _ _ => true
  | _ => false
def arrMulti (n : Nat) : Bool :=
  let (a, h) := ({} : Heap).mirror tTable (.prim .int)
  match nativeBody twoEnv netMeta tTable "java/lang/reflect/Array.multiNewArray:(Ljava/lang/Class;[I)Ljava/lang/Object;"
      [.ref (.addr a), .ref (.addr h.size)] (h.alloc (.iarr .int (Array.replicate n 0#32))) with
  | .ret _ _ => true
  | _ => false
theorem array_dims : arrNews 254 = true ∧ arrNews 255 = false ∧ arrMulti 255 = true ∧ arrMulti 256 = false := by
  decide +kernel

/-- `System.mapLibraryName`: a name of 240 characters is mapped, one of 241 is too long. -/
def libName (n : Nat) : Bool :=
  let (a, h) := ({} : Heap).newStringUnits (List.replicate n 97)
  match nativeBody twoEnv { netMeta with platformConst := fun s => if s = "java/lang/System.mapLibraryName" then some 0 else none }
      tTable "java/lang/System.mapLibraryName:(Ljava/lang/String;)Ljava/lang/String;" [.ref (.addr a)] h with
  | .ret _ _ => true
  | _ => false
theorem libName_length : libName 240 = true ∧ libName 241 = false := by decide +kernel

/-- `Boot.proxyClassFile`: the generated class file with the name in place — its constant-pool
    entry (tag 1, the length in two bytes, the name in internal form) between the pieces; a
    name with a character beyond ASCII (or NUL) is not modelled, DEL is ASCII. -/
def pxMeta : Meta := { netMeta with proxies := [([0], 17, 5)], definable := [(5, [[9], [8]])] }
def pxFile (name : List Nat) : Option (List Nat) :=
  let (m, h1) := ({} : Heap).mirror tTable (.cls 0)
  let (na, h2) := h1.newStringUnits name
  match nativeBody twoEnv pxMeta tTable "jvm2lean/Boot.proxyClassFile:(Ljava/lang/String;[Ljava/lang/Object;I)[B"
      [.ref (.addr na), .ref (.addr h2.size), .int 17#32] (h2.alloc (.rarr (.cls 2) #[.addr m])) with
  | .ret (some (.ref (.addr b))) h =>
    (match h.get? b with
     | some (.iarr _ d) => some ((d.toList.take 4).map fun x => x.toNat % 256)
     | _ => none)
  | _ => none
theorem proxy_names :
    [pxFile [112, 46, 88], pxFile (112 :: 46 :: List.replicate 298 65), pxFile [112, 46, 127],
     pxFile [112, 46, 200], pxFile [112, 0]] =
    [some [9, 1, 0, 3], some [9, 1, 1, 44], some [9, 1, 0, 3], none, none] := by
  decide +kernel

/-- `Boot.reflAllocate` (`Constructor.newInstance`): an interface or an abstract class (modifier
    0x400) is not instantiated, another class is (0x800 is not abstract).  `Boot.reflReturnKind`:
    `boolean` is kind 1.  `p/A` (3) has a constructor and a method returning `boolean`;
    object `a + 1` stands for one of them (class 25, `clazz` and `slot`). -/
def instTable (m : Nat) (iface : Bool) : ClassTable := fun c =>
  if c = 3 then some { name := "p/A", supers := [], fields := #[], modifiers := m, isInterface := iface }
  else if c = 25 then some { name := "java/lang/reflect/Constructor", supers := [], fieldNames := ["clazz", "slot"], fields := #[.ref .null, .int 0#32] }
  else tTable c
def instMeta : Meta := { netMeta with execs := fun c => if c = 3 then [rExec "<init>" 1, { rExec "f" 1 with ret := some (.prim .bool) }] else [] }
def reflOn (key : String) (m : Nat) (iface : Bool) (slot : I32) : NativeResult :=
  let (a, h) := ({} : Heap).mirror (instTable m iface) (.cls 3)
  nativeBody twoEnv instMeta (instTable m iface) key [.ref (.addr h.size)] (h.alloc (.obj 25 #[.ref (.addr a), .int slot]))
def allocates (m : Nat) (iface : Bool) : Bool :=
  match reflOn "jvm2lean/Boot.reflAllocate:(Ljava/lang/reflect/Constructor;)Ljava/lang/Object;" m iface 0#32 with
  | .ret _ _ => true
  | _ => false
theorem reflAllocate_abstract :
    [allocates 0 false, allocates 1024 false, allocates 2048 false, allocates 0 true] = [true, false, true, false] := by
  decide +kernel
theorem reflReturnKind_bool :
    (match reflOn "jvm2lean/Boot.reflReturnKind:(Ljava/lang/reflect/Method;)I" 0 false 1#32 with
     | .ret (some (.int k)) _ => k.toNat
     | _ => 99) = 1 := by
  decide +kernel

/-- `VM.getNanoTimeAdjustment(offset)`: -1 if now (here the epoch) is more than 2^32 seconds
    from `offset`, otherwise the nanoseconds between them — 2^32 seconds exactly is not more. -/
def nanoAdj (off : Int) : Option (BitVec 64) :=
  match nativeBody (sayEnv 0) netMeta tTable "jdk/internal/misc/VM.getNanoTimeAdjustment:(J)J" [.long (BitVec.ofInt 64 off)] {} with
  | .ret (some (.long v)) _ => some v
  | _ => none
theorem nanoAdj_bounds :
    [nanoAdj (-4294967296), nanoAdj (-4294967297), nanoAdj 4294967296, nanoAdj 4294967297] =
    [some (BitVec.ofInt 64 4294967296000000000), some (-1), some (BitVec.ofInt 64 (-4294967296000000000)), some (-1)] := by
  decide +kernel

/-- The native methods of `Inflater` and `Deflater` are the model's (`zipCall`): `Inflater.init`
    makes a stream. -/
theorem inflater_init :
    (match nativeBody twoEnv netMeta tTable "java/util/zip/Inflater.init:(Z)J" [.int 0#32] {} with
     | .ret (some (.long _)) _ => true
     | _ => false) = true := by
  decide +kernel

/-- `Throwable.fillInStackTrace`: `backtrace` refers to a new record of the stack. -/
def btTable : ClassTable := fun c =>
  if c = 26 then some { name := "java/lang/Throwable", supers := [], fieldNames := ["backtrace"], fields := #[.ref .null] }
  else tTable c
theorem fillInStackTrace_record :
    (match nativeBody twoEnv netMeta btTable "java/lang/Throwable.fillInStackTrace:(I)Ljava/lang/Throwable;" [.ref (.addr 1), .int 0#32]
        { objs := #[.obj 0 #[], .obj 26 #[.ref .null]] } with
     | .ret (some (.ref (.addr 1))) h =>
       (match h.get? 1 with
        | some (.obj _ #[.ref (.addr b)]) => (match h.get? b with | some (.opaque _) => b == 2 | _ => false)
        | _ => false)
     | _ => false) = true := by
  decide +kernel

/-- `ClassLoader.defineClass` (`defineNamed`), what it refuses before it reads the file: a
    range beyond the array; a name with a character beyond ASCII (DEL is ASCII); a file of
    fewer than 8 bytes; 8 bytes with another magic number.  (Of the boot loader; the message of
    an exception, or what the model does not cover.) -/
def defOut (name : List Nat) (bytes : List Nat) (off len : Nat) : String :=
  let (na, h1) := ({} : Heap).newStringUnits name
  let (ba, h2) := h1.newBytes bytes
  match defineNamed twoEnv { fMeta with declared := fun _ _ => some 1 } fTable h2 .null (.addr na) (.addr ba)
      (BitVec.ofNat 32 off) (BitVec.ofNat 32 len) .null with
  | .fail (.unsupported s) => s
  | .call _ [.ref (.addr a)] h => (match h.strUnits? a with | some us => String.ofList (us.map Char.ofNat) | none => "?")
  | _ => "other"
theorem defineClass_refusals :
    [defOut [112, 46, 65] [0, 0, 0, 0, 0, 0, 0, 0] 1 8, defOut [112, 46, 65] [0, 0, 0, 0, 0, 0, 0, 0] 0 8,
     defOut [112, 46, 65] [0, 0, 0, 0, 0, 0, 0] 0 7, defOut [112, 46, 127] [0, 0, 0, 0, 0, 0, 0] 0 7,
     defOut [112, 46, 200] [0, 0, 0, 0, 0, 0, 0] 0 7] =
    ["ClassLoader.defineClass with a range outside the array", "Incompatible magic value 0 in class file p/A",
     "Truncated class file", "Truncated class file", "ClassLoader.defineClass of a class with a name that is not in ASCII"] := by
  decide +kernel

/-- `Deflater.deflate*` (`deflateCall`).  A bare deflater (stream 0, level 9, strategy 0) with
    output `out` waiting from position `d`; input at 3, a 4-byte buffer at 4.  What the call
    returns, how much output the stream then has, and its record. -/
def zHeap (out : Array I32) (d ended : Nat) (inp : Array I32) : Heap :=
  { objs := #[.iarr .byte #[], .larr false #[2, 1, BitVec.ofNat 64 d, 0, 9, 0, 2, BitVec.ofNat 64 ended], .iarr .byte out,
      .iarr .byte inp, .iarr .byte #[0, 0, 0, 0]] }
def zRun (out : Array I32) (d ended : Nat) (inp : Array I32) (m params : Nat) : Option (Value × Nat × List Nat) :=
  match deflateCall twoEnv (zHeap out d ended inp) 0 (.inl (.addr 3)) 0 inp.size (.inl (.addr 4)) 0 m 0 params with
  | .ret (some v) h =>
    (match h.get? 1 with
     | some (.larr _ c) => some (v, ((h.zbytes? 2).getD #[]).size, c.toList.map BitVec.toNat)
     | _ => none)
  | _ => none
/-- Output waiting goes out first: if it fills the buffer or more is waiting, nothing else
    happens (and the call's new level and strategy, `params` = 1 + 2·strategy + 8·level, are
    kept); waiting output that ends a finished stream finishes the call. -/
theorem deflate_waiting :
    zRun #[7, 8, 9] 0 0 #[] 2 51 = some (zresult 0 2 false false, 3, [2, 1, 2, 0, 6, 1, 2, 0]) ∧
    zRun #[7, 8, 9] 0 0 #[] 2 0 = some (zresult 0 2 false false, 3, [2, 1, 2, 0, 9, 0, 2, 0]) ∧
    zRun #[7, 8] 0 0 #[] 2 0 = some (zresult 0 2 false false, 2, [2, 1, 2, 0, 9, 0, 2, 0]) ∧
    zRun #[7, 8] 1 1 #[] 4 0 = some (zresult 0 1 true false, 2, [2, 1, 2, 0, 9, 0, 2, 1]) := by
  decide +kernel
/-- Otherwise zlib is asked (here: it takes 2 bytes; its output is the 9 numbers of the
    question): with no room for output either, it still is; zlib may leave input when it
    fills the buffer. -/
theorem deflate_asks :
    (zRun #[] 0 0 #[] 0 0).map (fun r => (r.1, r.2.1)) = some (zresult 0 0 false false, 9) ∧
    (zRun #[] 0 0 #[1, 2, 3] 4 0).map (·.1) = some (zresult 2 4 false false) := by
  decide +kernel
/-- The question tells the environment how much room is left once the waiting output is out
    (here 4 − 1 = 3); an environment that has zlib take that many input bytes (of 3).  zlib
    takes at most the input it is given: an answer beyond the range (4) still names one of
    the 4 numbers 0 to 3. -/
def deflateTaken (answer : BitVec 64 → BitVec 64) : Nat :=
  match deflateCall { twoEnv with answer := fun _ what args => if what = "deflater input taken" then answer (args.getD 1 0) else 2#64 }
      (zHeap #[7] 0 0 #[1, 2, 3]) 0 (.inl (.addr 3)) 0 3 (.inl (.addr 4)) 0 4 0 0 with
  | .ret (some (.long v)) _ => v.toNat % 2 ^ 31
  | _ => 99
theorem deflate_room :
    deflateTaken id = 3 ∧ deflateTaken (fun _ => 4#64) = 0 := by
  decide +kernel

/-- `sendto` on datagram socket 7 (port 5000, the wildcard address) to port 6000, where socket 8
    of the program may be (at address `rcv`): how many datagrams then wait for socket 8, and
    how many questions the environment was asked. -/
def dsHeap (rcv : Option (List Nat)) : Heap :=
  let h := (((({} : Heap).sset 7 "state" 1).sset 7 "dgram" 1).sset 7 "port" 5000).ssetAddr 7 "addr" [0, 0, 0, 0]
  match rcv with
  | some a => (((h.sset 8 "state" 1).sset 8 "dgram" 1).sset 8 "port" 6000).ssetAddr 8 "addr" a
  | none => h
def dsOut (rcv : Option (List Nat)) (dst : List Nat) (len : Nat) : Option (Nat × Nat) :=
  match dgramSend twoEnv netMeta (dsHeap rcv) 7 dst 6000 (List.replicate len 1) false (fun _ _ => .fail .stuck) with
  | .ret _ h => some ((h.squeue 8).length, h.asked)
  | _ => none
/-- To the loopback address: a socket at the wildcard address of IPv4 or at that very address
    takes it, one at another address does not.  To another address: it leaves, unless the
    program itself receives on that port (not modelled). -/
theorem dgram_receivers :
    [dsOut (some [0, 0, 0, 0]) [127, 0, 0, 1] 3, dsOut (some [127, 0, 0, 1]) [127, 0, 0, 1] 3,
     dsOut (some [127, 0, 0, 2]) [127, 0, 0, 1] 3, dsOut (some [0, 0, 0, 0]) [10, 0, 0, 1] 3, dsOut none [10, 0, 0, 1] 3] =
    [some (1, 1), some (1, 1), some (0, 0), none, some (0, 0)] := by
  decide +kernel
/-- A datagram of more than 508 bytes, up to 65507, may be too long for the system (it is
    asked); one of more than 65507 is. -/
theorem dgram_lengths :
    [dsOut none [10, 0, 0, 1] 508, dsOut none [10, 0, 0, 1] 509, dsOut none [10, 0, 0, 1] 65507,
     dsOut none [10, 0, 0, 1] 65508] = [some (0, 0), some (0, 1), some (0, 1), none] := by
  decide +kernel

/-- `Heap.dgramPush`: socket 8 has 3 datagrams waiting (1000–1002), `arr` of them arrived; the
    environment's answer `x` loses the new one (odd) or puts it (`x / 2` modulo the number not
    arrived, plus one) places before the end — never before one that has arrived.  Where it
    is put. -/
def pushAt (arr x : Nat) : Option Nat :=
  let h := (((({} : Heap).sset 8 "state" 1).sset 8 "dgram" 1).sset 8 "arrived" arr).ssetQueue 8 [1000, 1001, 1002]
  ((h.dgramPush (sayEnv x) 8 [127, 0, 0, 1] 5000 [1]).squeue 8).findIdx? (· < 1000)
theorem dgramPush_place :
    [pushAt 0 1, pushAt 0 2, pushAt 0 4, pushAt 0 8, pushAt 1 8] = [none, some 2, some 1, some 3, some 2] := by
  decide +kernel

/-- A pipe of `IOUtil.makePipe` that holds 2 bytes (the environment says so): `write1` puts a
    byte in while there is room (-2, `UNAVAILABLE`, when it is full), `drain1` takes one out
    (0 when it is empty), `drain` takes all (was there anything?). -/
def netOps (env : Env) (h : Heap) : List (String × List Value) → List (Option Value)
  | [] => []
  | (k, a) :: rest =>
    match netCall env netMeta fdTable k a h with
    | some (.ret v h') => v :: netOps env h' rest
    | _ => [none]
def pipeOps : List (Option Value) :=
  match netCall (sayEnv 1) netMeta fdTable "sun/nio/ch/IOUtil.makePipe:(Z)J" [.int 1#32] {} with
  | some (.ret (some (.long rw)) h) =>
    let r := BitVec.ofNat 32 (rw.toNat / 4294967296)
    let w := BitVec.ofNat 32 (rw.toNat % 4294967296)
    let wr := ("sun/nio/ch/IOUtil.write1:(IB)I", [.int w, .int 7#32])
    let d1 := ("sun/nio/ch/IOUtil.drain1:(I)I", [.int r])
    let d := ("sun/nio/ch/IOUtil.drain:(I)Z", [.int r])
    netOps (sayEnv 1) h [wr, wr, wr, d1, d1, d1, wr, d, d]
  | _ => []
theorem pipe_write_drain :
    pipeOps = [some (.int 1#32), some (.int 1#32), some (.int (-2#32)), some (.int 1#32), some (.int 1#32), some (.int 0#32),
               some (.int 1#32), boolVal true, boolVal false] := by
  decide +kernel

/-- `KQueue.register(kq, fd, filter, flags)`: a registration is `4·fd + 2·oneShot + writing`;
    adding replaces one of the descriptor for the same direction, deleting removes it (2 if
    there was none); other filters and flags are not modelled.  `Net.isExclusiveBindAvailable`
    is -1 (not Windows). -/
def kreg (cur : List Nat) (fd : Nat) (filter flags : Int) : Option (Int × List Nat) :=
  match netCall twoEnv netMeta fdTable "sun/nio/ch/KQueue.register:(IIII)I"
      [.int 3#32, .int (BitVec.ofNat 32 fd), .int (BitVec.ofInt 32 filter), .int (BitVec.ofInt 32 flags)]
      ((({} : Heap).sset 3 "state" 7).ssetList 3 "registered" cur) with
  | some (.ret (some (.int v)) h') => some (v.toInt, h'.slist 3 "registered")
  | _ => none
theorem kqueue_register :
    [kreg [] 5 (-1) 1, kreg [20] 5 (-2) 17, kreg [20, 23, 24] 5 (-1) 2, kreg [20, 23] 6 (-1) 2,
     kreg [] 5 (-1) 0, kreg [] 5 (-1) 33, kreg [] 5 (-3) 1] =
    [some (0, [20]), some (0, [20, 23]), some (0, [23, 24]), some (2, [20, 23]), none, none, none] ∧
    netOps twoEnv {} [("sun/nio/ch/Net.isExclusiveBindAvailable:()I", [])] = [some (.int (-1#32))] := by
  decide +kernel

/-- A native of `netCall` on socket `fd` (through a new `FileDescriptor`), and the bytes of the
    array it returns. -/
def onFd (env : Env) (h : Heap) (fd : Nat) (key : String) (rest : List Value) : Option (Option Value × Heap) :=
  match netCall env netMeta fdTable key (.ref (.addr h.size) :: rest) (h.alloc (.obj 0 #[.int (BitVec.ofNat 32 fd)])) with
  | some (.ret v h') => some (v, h')
  | _ => none
def bytesOf : Option (Option Value × Heap) → Option (List Nat)
  | some (some (.ref (.addr a)), h) => some (h.bytesAt a)
  | _ => none
/-- Socket 0 listens at the name `/s`; 7 (named 1, connected to 8, named 2) and 9 (no name)
    were accepted from it (port 65536 + 0); 10 is connected to the environment, 11 new. -/
def uHeap : Heap :=
  let h := (({} : Heap).sset 0 "state" 2).ssetAddr 0 "unixpath" [47, 115]
  let h := (((h.sset 7 "state" 3).sset 7 "port" 65536).sset 7 "peer" 8).ssetAddr 7 "unixpath" [1]
  let h := (h.sset 8 "state" 3).ssetAddr 8 "unixpath" [2]
  (((h.sset 9 "state" 3).sset 9 "port" 65536).sset 10 "state" 4).sset 11 "state" 1
/-- `UnixDomainSockets.localAddress0`: an end's own name, or that of the socket it was accepted
    from; `ModelNet.unixPathOf(fd, remote)`: this end's name or its peer's.  `Net.pollConnect`
    of a socket that is not connecting: is it connected? -/
theorem unix_names_and_connected :
    [bytesOf (onFd twoEnv uHeap 7 "sun/nio/ch/UnixDomainSockets.localAddress0:(Ljava/io/FileDescriptor;)[B" []),
     bytesOf (onFd twoEnv uHeap 9 "sun/nio/ch/UnixDomainSockets.localAddress0:(Ljava/io/FileDescriptor;)[B" []),
     bytesOf (onFd twoEnv uHeap 7 "java/net/ModelNet.unixPathOf:(Ljava/io/FileDescriptor;Z)[B" [.int 0#32]),
     bytesOf (onFd twoEnv uHeap 7 "java/net/ModelNet.unixPathOf:(Ljava/io/FileDescriptor;Z)[B" [.int 1#32])] =
    [some [1], some [47, 115], some [1], some [2]] ∧
    ([7, 10, 11].map fun n => (onFd twoEnv uHeap n "sun/nio/ch/Net.pollConnect:(Ljava/io/FileDescriptor;J)Z" [.long 0#64]).map (·.1)) =
    [some (boolVal true), some (boolVal true), some (boolVal false)] := by
  decide +kernel

/-- `Net.shutdown(fd, 0)` of the reading end of a pipe that holds 2 bytes: not modelled when
    the pipe is full (when its writer goes on is the system's), done when it is not. -/
def shutAfter (writes : Nat) : Bool :=
  match netCall (sayEnv 1) netMeta fdTable "sun/nio/ch/IOUtil.makePipe:(Z)J" [.int 1#32] {} with
  | some (.ret (some (.long rw)) h) =>
    let r := rw.toNat / 4294967296
    let w := BitVec.ofNat 32 (rw.toNat % 4294967296)
    let h := (List.replicate writes ()).foldl (fun h _ =>
      match netCall (sayEnv 1) netMeta fdTable "sun/nio/ch/IOUtil.write1:(IB)I" [.int w, .int 7#32] h with
      | some (.ret _ h') => h'
      | _ => h) h
    (onFd (sayEnv 1) h r "sun/nio/ch/Net.shutdown:(Ljava/io/FileDescriptor;I)V" [.int 0#32]).isSome
  | _ => false
theorem shutdown_full : shutAfter 1 = true ∧ shutAfter 2 = false ∧
    (onFd twoEnv uHeap 11 "sun/nio/ch/Net.shutdown:(Ljava/io/FileDescriptor;I)V" [.int 0#32]).isSome = true := by
  decide +kernel

/-- `Net.joinOrDrop6(join, fd, group, index, source)` on the IPv6 datagram socket 7: joining
    ff02::1 (the system agrees) makes it a member, dropping it again does not. -/
def join6 (h : Heap) (join : I32) : Heap :=
  let (g, h1) := h.newBytes ([255, 2] ++ List.replicate 13 0 ++ [1])
  match netCall (sayEnv 0) netMeta fdTable "sun/nio/ch/Net.joinOrDrop6:(ZLjava/io/FileDescriptor;[BI[B)I"
      [.int join, .ref (.addr h1.size), .ref (.addr g), .int 0#32, .ref .null] (h1.alloc (.obj 0 #[.int 7#32])) with
  | some (.ret _ h') => h'
  | _ => {}
def v6Sock : Heap := ((({} : Heap).sset 7 "state" 1).sset 7 "dgram" 1).sset 7 "ipv6" 1
/-- Natives of `nioCall`: what they return, and the heap after. -/
def nioTable : ClassTable := fun c =>
  if c = 30 then some { name := "sun/nio/fs/UnixMountEntry", supers := [], fieldNames := ["name", "fstype", "opts", "dir", "dev"],
                        fields := #[.ref .null, .ref .null, .ref .null, .ref .null, .long 0#64] }
  else fdTable c
def nio (h : Heap) (key : String) (args : List Value) : Option (Option Value × Heap) :=
  match nioCall twoEnv netMeta nioTable key args h with
  | some (.ret v h') => some (v, h')
  | _ => none
/-- Descriptor 3, a file of 5 bytes read up to 2 (object 0 is its `FileDescriptor`), with the
    extended attributes `a` and `bc`; object 3 is of no class with a field `fd`. -/
def fileHeap : Heap :=
  { objs := #[.obj 0 #[.int 3#32], .larr false #[2#64], .iarr .byte #[1#32, 2#32, 3#32, 4#32, 5#32], .obj 5 #[]],
    named := [("descriptor 3", 1), ("descriptor 3 data", 2), ("xattr@2 a", 0), ("xattr@2 bc", 0)] }
/-- `NativeThread.current0` is one more than the thread's number (0 is no thread); `IOUtil.fdVal`
    the field `fd`, -1 if there is none; `available0` what is left of a file; `flistxattr` with
    size 0 the length of the names (each with a NUL); `force0` and `unmap0` succeed. -/
theorem nio_values :
    [(nio { thread := some 5 } "sun/nio/ch/NativeThread.current0:()J" []).map (·.1),
     (nio fileHeap "sun/nio/ch/IOUtil.fdVal:(Ljava/io/FileDescriptor;)I" [.ref (.addr 0)]).map (·.1),
     (nio fileHeap "sun/nio/ch/IOUtil.fdVal:(Ljava/io/FileDescriptor;)I" [.ref (.addr 3)]).map (·.1),
     (nio fileHeap "sun/nio/ch/UnixFileDispatcherImpl.available0:(Ljava/io/FileDescriptor;)I" [.ref (.addr 0)]).map (·.1),
     (nio fileHeap "sun/nio/fs/UnixNativeDispatcher.flistxattr:(IJI)I" [.int 3#32, .long 0#64, .int 0#32]).map (·.1),
     (nio fileHeap "sun/nio/ch/FileDispatcherImpl.force0:(Ljava/io/FileDescriptor;Z)I" [.ref (.addr 0), .int 1#32]).map (·.1),
     (nio fileHeap "sun/nio/ch/UnixFileDispatcherImpl.unmap0:(JJ)I" [.long 0#64, .long 0#64]).map (·.1)] =
    [some (some (.long 6#64)), some (some (.int 3#32)), some (some (.int (-1#32))), some (some (.int 3#32)),
     some (some (.int 5#32)), some (some (.int 0#32)), some (some (.int 0#32))] := by
  decide +kernel

/-- `getfsstat`, `fsstatEntry`: an iterator over the mounted file systems the program has
    seen (`/` and `/v`), a cell of a `long` (not a `double`); each entry is 0 and moves it on,
    after the last -1.  `readdir0`: the next name, the position moves on in a `long` cell. -/
def fsEntries : Option (List (Option Value) × Option HeapObj) :=
  match nio { named := [("mount /", 0), ("mount /v", 0)] } "sun/nio/fs/BsdNativeDispatcher.getfsstat:()J" [] with
  | some (some (.long it), h) =>
    let h := h.alloc (.obj 30 #[.ref .null, .ref .null, .ref .null, .ref .null, .long 0#64])
    let e := Value.ref (.addr (h.size - 1))
    let step := fun (acc : List (Option Value) × Heap) (_ : Unit) =>
      match nio acc.2 "sun/nio/fs/BsdNativeDispatcher.fsstatEntry:(JLsun/nio/fs/UnixMountEntry;)I" [.long it, e] with
      | some (v, h') => (acc.1 ++ [v], h')
      | none => (acc.1 ++ [none], acc.2)
    let (vs, h') := [(), (), ()].foldl step ([], h)
    some (vs, h'.get? it.toNat)
  | _ => none
theorem fsstat_iterate :
    fsEntries = some ([some (.int 0#32), some (.int 0#32), some (.int (-1#32))], some (.larr false #[2#64])) ∧
    ((nio { objs := #[.rarr (.cls 1) #[.null, .addr 0], .larr false #[0#64]] } "sun/nio/fs/UnixNativeDispatcher.readdir0:(J)[B"
        [.long 0#64]).map fun r => (r.1, r.2.get? 1)) = some (some (.ref .null), some (.larr false #[1#64])) := by
  decide +kernel

/-- `sockEvents` for writing (4): a connected socket without a peer of the program can be
    written to; a new socket that is reset but not connected cannot, nor can a new stream
    socket; a datagram socket can; a socket that is connecting when the answer has come (3),
    not before (2). -/
def evH : Heap :=
  let h := ((({} : Heap).sset 7 "state" 3).sset 8 "state" 1).sset 8 "reset" 1
  let h := ((h.sset 9 "state" 1).sset 12 "state" 1).sset 12 "dgram" 1
  (((h.sset 13 "state" 1).sset 13 "connecting" 2).sset 14 "state" 1).sset 14 "connecting" 3
theorem sockEvents_writable : [7, 8, 9, 12, 13, 14].map (fun n => sockEvents evH n 4) = [4, 0, 0, 4, 0, 4] := by
  decide +kernel

/-- `kqueueAnswer`: kqueue 3 has registrations to write on 7, on 8 for one event only, on 9
    (new: not writable), on 300; memory at `memBase` is object 0.  Three records come — descriptor in
    8 bytes, then the filter -2 — and the one-shot registration is gone. -/
def kqH : Heap :=
  let h : Heap := { objs := #[.iarr .byte (Array.replicate 96 0#32)] }
  let h := (((h.sset 3 "state" 7).sset 7 "state" 3).sset 8 "state" 3).sset 300 "state" 3
  (h.sset 9 "state" 1).ssetList 3 "registered" [29, 35, 37, 1201]
def kqOut (h : Heap) : Option (Nat × List Nat × List (List Nat)) :=
  (kqueueAnswer h 3 memBase 4).map fun r =>
    (r.1, r.2.slist 3 "registered", [0, 32, 64].map fun o => ((r.2.bytesAt 0).drop o).take 10)
/-- (With descriptor 300 too: its number takes two bytes.  When only the one-shot registration
    comes, it is gone as well.) -/
theorem kqueueAnswer_records :
    kqOut kqH = some (3, [29, 37, 1201], [[7, 0, 0, 0, 0, 0, 0, 0, 254, 255], [8, 0, 0, 0, 0, 0, 0, 0, 254, 255],
      [44, 1, 0, 0, 0, 0, 0, 0, 254, 255]]) ∧
    (kqOut (kqH.ssetList 3 "registered" [35, 37])).map (·.2.1) = some [37] := by
  decide +kernel

/-- `MethodHandleNatives.init` of a `MemberName` from a `Method` object (class 25): the flags
    it gets — the modifiers, 65536 (a method), the kind of call × 2^24: 5 virtual, 6 static,
    7 special (private, final, of a final class; a constructor, with 131072), 9 interface.
    `p/A` (3) has public `a`, final `b`, private `c`, static `d`, a constructor; the
    interface `p/I` (4) abstract `q` and final `f`; the final class 13 `g`; class 14, of
    which the table knows nothing, `h`; caller-sensitive `w` of `p/A` has 1048576 too. -/
def imTable : ClassTable := fun c =>
  if c = 25 then some { name := "java/lang/reflect/Method", supers := [], fieldNames := ["clazz", "slot"], fields := #[.ref .null, .int 0#32] }
  else if c = 13 then some { name := "p/F", supers := [], fields := #[] }
  else rTable c
def imMeta : Meta :=
  { rMeta with
    execs := fun c => match c with
      | 3 => [rExec "a" 1, rExec "b" 17, rExec "c" 2, rExec "d" 9, rExec "<init>" 1, rExec "w" 1 true]
      | 4 => [rExec "q" 1025, rExec "f" 17]
      | 13 => [rExec "g" 1]
      | 14 => [rExec "h" 1]
      | _ => []
    classFlags := fun c => if c = 13 then 16 else 0 }
def imFlags (c slot : Nat) : Option Nat :=
  let (ca, h1) := ({} : Heap).mirror imTable (.cls c)
  let h2 := h1.alloc (.obj 25 #[.ref (.addr ca), .int (BitVec.ofNat 32 slot)])
  let h3 := h2.alloc (.obj 6 #[.ref .null, .ref .null, .ref .null, .int 0#32, .ref .null])
  match initMember imMeta imTable h3 h2.size (.addr h1.size) with
  | .ret _ h' =>
    (match h'.get? h2.size with
     | some (.obj _ fs) => (match (fs[3]? : Option Value) with | some (.int v) => some v.toNat | _ => none)
     | _ => none)
  | _ => none
theorem initMember_kinds :
    [imFlags 3 0, imFlags 3 1, imFlags 3 2, imFlags 3 3, imFlags 3 4, imFlags 4 0, imFlags 4 1, imFlags 13 0, imFlags 14 0,
     imFlags 3 5] =
    [some (1 + 65536 + 5 * 16777216), some (17 + 65536 + 7 * 16777216), some (2 + 65536 + 7 * 16777216),
     some (9 + 65536 + 6 * 16777216), some (1 + 131072 + 7 * 16777216), some (1025 + 65536 + 9 * 16777216),
     some (17 + 65536 + 9 * 16777216), some (1 + 65536 + 7 * 16777216), some (1 + 65536 + 5 * 16777216),
     some (1 + 65536 + 5 * 16777216 + 1048576)] := by
  decide +kernel

/-- `ProcessImpl.forkAndExec` (the process starts: `sayEnv 0`; its id is 2): an entry of `fds`
    that is -1 becomes the program's end of a new pipe, one that names a descriptor given to the
    process becomes -1; with `redirectErrorStream` there is no pipe for standard error.  Which
    entries are -1 afterwards. -/
def forkFds (fds : List Int) (redirect : I32) : Option (List Bool) :=
  match forkAndExec (sayEnv 0) netMeta { objs := #[.iarr .int (fds.map (BitVec.ofInt 32)).toArray] } .null 0 redirect with
  | .ret (some (.int 2#32)) h =>
    (match h.get? 0 with
     | some (.iarr _ d) => some (d.toList.map fun x => x == -1#32)
     | _ => none)
  | _ => none
theorem forkAndExec_pipes :
    [forkFds [-1, -1, -1] 0, forkFds [0, 1, 2] 0, forkFds [-1, -1, -1] 1, forkFds [5, -1, 5] 0, forkFds [-1, 5, -1] 0] =
    [some [false, false, false], some [true, true, true], some [false, false, true], some [true, false, true],
     some [false, true, false]] := by
  decide +kernel

/-- `connect` of datagram socket 7 to 127.0.0.1:6000 (one of its 5 datagrams has arrived):
    of those still on their way only the peer's stay — not one from port 6001, nor one from
    10.0.0.1:6000, nor a record that is no datagram. -/
def dgBytes (addr : List Nat) (port : Nat) : HeapObj :=
  .iarr .byte ((addr.length :: addr ++ [port / 256, port % 256, 9]).map (BitVec.ofNat 32)).toArray
def dgConnQueue : Option (List Nat) :=
  let h : Heap := { objs := #[dgBytes [10, 0, 0, 2] 7, dgBytes [127, 0, 0, 1] 6000, dgBytes [127, 0, 0, 1] 6001,
                              dgBytes [10, 0, 0, 1] 6000, .obj 0 #[]] }
  let h := ((((h.sset 7 "state" 1).sset 7 "dgram" 1).sset 7 "port" 5000).ssetAddr 7 "addr" [0, 0, 0, 0]).sset 7 "arrived" 1
  match dgramConnect twoEnv (h.ssetQueue 7 [0, 1, 2, 3, 4]) 7 [127, 0, 0, 1] 6000 with
  | .ret _ h' => some (h'.squeue 7)
  | _ => none
theorem dgramConnect_filters : dgConnQueue = some [0, 1] := by decide +kernel

/-- `Class.isRecord0`: 1 for a record class (here `p/A`, 3), 0 for another class and for a
    primitive type.  `Class.isHidden` of a class the table does not know: false.
    `getIpDontFragment0`: what the program has set.  `BootLoader.getSystemPackageLocation`:
    `jrt:/` and the module of a package (by its name with slashes) of the boot loader. -/
theorem class_and_socket_queries :
    ([(.cls 3 : Ty), .cls 0, .prim .int].map fun t =>
      let (a, h) := ({} : Heap).mirror tTable t
      match nativeBody twoEnv { netMeta with recordComponents := fun c => if c = 3 then some [] else none } tTable
          "java/lang/Class.isRecord0:()Z" [.ref (.addr a)] h with
      | .ret v _ => v
      | _ => none) = [some (.int 1#32), some (.int 0#32), some (.int 0#32)] ∧
    (let (a, h) := ({} : Heap).mirror tTable (.cls 14)
     match nb "java/lang/Class.isHidden:()Z" [.ref (.addr a)] h with | .ret v _ => v | _ => none) = boolVal false ∧
    ([0, 1].map fun v =>
      match nb "jdk/net/MacOSXSocketOptions.getIpDontFragment0:(IZ)Z" [.int 7#32, .int 0#32]
          ((({} : Heap).sset 7 "state" 1).sset 7 "don't fragment" v) with
      | .ret v _ => v
      | _ => none) = [boolVal false, boolVal true] ∧
    (let (a, h) := ({} : Heap).newString "java/lang"
     match nativeBody twoEnv { netMeta with bootPackage := fun s => if s = "java.lang" then some "java.base" else none } tTable
         "jdk/internal/loader/BootLoader.getSystemPackageLocation:(Ljava/lang/String;)Ljava/lang/String;" [.ref (.addr a)] h with
     | .ret (some (.ref (.addr s))) h' => h'.strUnits? s
     | _ => none) = some (utf16 "jrt:/java.base") := by
  decide +kernel

/-- `Unsafe` access: to an element of an `Object[]` (at `unsafeBase` + 4·i, by a reference
    accessor only, inside the array); to an instance field (at 16 + 8·i); to a static field
    (from `staticBase`, through the `Class` object).  `p/A` (3) has the instance field `x` (7)
    and the static field `s` (5).  Whether the access is in the model. -/
def uTable : ClassTable := fun c => if c = 3 then some { name := "p/A", supers := [], fields := #[.int 0#32] } else tTable c
def uMeta : Meta := { netMeta with fields := fun c => if c = 3 then [rField "x" 1, rField "s" 8] else [] }
def uG (h : Heap) (k : UKind) (off : Nat) : Bool :=
  match unsafeGet uMeta uTable h k (.addr 0) (BitVec.ofNat 64 off) with | .ok _ => true | .error _ => false
def uP (h : Heap) (k : UKind) (off : Nat) (v : Value) : Bool :=
  match unsafePut uMeta uTable h k (.addr 0) (BitVec.ofNat 64 off) v with | .ok _ => true | .error _ => false
def uRefs : Heap := { objs := #[.rarr (.cls 0) #[.null, .addr 0]] }
def uObj : Heap := { objs := #[.obj 3 #[.int 7#32]] }
theorem unsafe_in_model :
    [uG uRefs .ref 16, uG uRefs .ref 20, uG uRefs .ref 18, uG uRefs .ref 12, uG uRefs .int 16,
     uP uRefs .ref 20 (.ref .null), uP uRefs .ref 24 (.ref .null), uP uRefs .ref 18 (.ref .null), uP uRefs .int 16 (.ref .null),
     uG { objs := #[.iarr .int #[1#32, 2#32]] } .ref 16,
     uG uObj .int 16, uG uObj .int 8, uP uObj .int 16 (.int 9#32), uP uObj .int 8 (.int 9#32)] =
    [true, true, false, false, false, true, false, false, false, false, true, false, true, false] ∧
    (let (a, h) := ({} : Heap).mirror uTable (.cls 3)
     match unsafePut uMeta uTable { h with statics := [(3, #[.int 5#32])] } .int (.addr a) (BitVec.ofNat 64 staticBase) (.int 6#32) with
     | .ok h' => h'.staticsOf? 3
     | .error _ => none) = some #[.int 6#32] := by
  decide +kernel


/-- `slotPut`: a narrower write replaces the low bytes of the slot; a wider one must fit the
    field (300 does not fit a `byte`, nor 256 a `byte` written as a `short`); only a `boolean`
    field is limited to 0 and 1. -/
theorem slotPut_merge :
    [slotPut .int .byte (.int 0x12345678#32) (.int 0x7F#32), slotPut .byte .int (.int 0#32) (.int 300#32),
     slotPut .byte .short (.int 0#32) (.int 256#32), slotPut .int .byte (.int 0#32) (.int 5#32)] =
    [some (.int 0x1234567F#32), none, none, some (.int 5#32)] := by
  decide +kernel

/-- Small facts of sockets: a connection is pending until its answer (3); a connection to the
    environment can be written to while the other end takes more than it has taken; a
    connected end without a peer of the program, and a socket in another state, can be
    written to and has something (or its end) to read; a new socket gets the first free
    ephemeral port from the environment's choice (49157 is taken: 49158). -/
theorem socket_predicates :
    [2, 3].map (fun k => (({} : Heap).sset 7 "connecting" k).connectPending 7) = [true, false] ∧
    [5, 3].map (fun k => (((({} : Heap).sset 7 "state" 4).sset 7 "takes" k).sset 7 "taken" 3).sockWritable 7) = [true, false] ∧
    [3, 1, 5].map (fun s => (({} : Heap).sset 7 "state" s).sockWritable 7) = [true, true, true] ∧
    [3, 5].map (fun s => (({} : Heap).sset 7 "state" s).sockHas 7) = [true, true] ∧
    [3, 5].map (fun s => (({} : Heap).sset 7 "state" s).sockReady 7) = [true, true] ∧
    ((((({} : Heap).sset 8 "state" 1).sset 8 "port" 49157).sset 7 "state" 1).sockBound (sayEnv 5) 7 [0, 0, 0, 0]).sget 7 "port"
      = some 49158 := by
  decide +kernel

/-- `slotGet`: an accessor narrower than the field reads its low bytes.  `isManagementNumber`:
    the numbers of the four management classes, by their keys.  `inetBytes`: an `Inet4Address`
    by its `int`, an `Inet6Address` by its bytes. -/
def inetTable : ClassTable := fun c =>
  if c = 40 then some { name := "java/net/Inet4Address", supers := [], fieldNames := ["holder"], fields := #[.ref .null] }
  else if c = 41 then some { name := "java/net/InetAddress$InetAddressHolder", supers := [], fieldNames := ["address"], fields := #[.int 0#32] }
  else if c = 42 then some { name := "java/net/Inet6Address", supers := [], fieldNames := ["holder6"], fields := #[.ref .null] }
  else if c = 43 then some { name := "java/net/Inet6Address$Inet6AddressHolder", supers := [], fieldNames := ["ipaddress"], fields := #[.ref .null] }
  else none
theorem slot_management_inet :
    slotGet .int .byte (.int 0x1234#32) = some (.int 0x34#32) ∧
    ["sun/management/VMManagementImpl.getUptime0:()J", "sun/management/GarbageCollectorImpl.getCollectionCount:()J",
     "com/sun/management/internal/OperatingSystemImpl.getFreeMemorySize0:()J", "sun/management/HotspotThread.getInternalThreadCount:()I",
     "java/lang/Runtime.freeMemory:()J"].map isManagementNumber = [true, true, true, true, false] ∧
    inetBytes inetTable { objs := #[.obj 40 #[.ref (.addr 1)], .obj 41 #[.int 0x01020304#32]] } (.addr 0) = some [1, 2, 3, 4] ∧
    inetBytes inetTable { objs := #[.obj 42 #[.ref (.addr 1)], .obj 43 #[.ref (.addr 2)], .iarr .byte #[1#32, 2#32, 255#32]] } (.addr 0)
      = some [1, 2, 255] := by
  decide +kernel

/-- `Heap.fdNext`: 3 and one more for each descriptor open (the records of its contents, of
    appending and of being read-only are not descriptors). -/
theorem fdNext_counts :
    ({ named := [("descriptor 3", 0), ("descriptor 3 data", 0), ("descriptor 3 append", 0), ("descriptor 3 readonly", 0),
                 ("descriptor 4", 0), ("other", 0)] } : Heap).fdNext = 5 := by decide +kernel

/-- `copyChecked` (`System.arraycopy` of references): elements `srcPos + i` go to `dstPos + i`. -/
theorem copyChecked_positions :
    copyChecked tTable { objs := #[.obj 0 #[]] } (.cls 0) #[.addr 0, .null, .null] 1 #[.addr 0, .addr 0, .addr 0] 1 2 =
    some (#[.addr 0, .null, .null], true) := by decide +kernel

/-- Method selection up the superclasses (`selectInClasses`): `q/B` (5, a subclass of `p/A`, 3,
    in another package) overrides a public or protected method of `p/A`, not one of package
    access.  Superinterfaces with a body (`interfaceMethods`, `concrete`): of `p/C` (6), whose
    interfaces are `p/I` (4, `m` abstract) and `p/J` (7, `m` a default method), only `p/J`. -/
def selTable : ClassTable := fun c =>
  match c with
  | 3 => some { name := "p/A", supers := [], fields := #[] }
  | 5 => some { name := "q/B", super := some 3, supers := [3], fields := #[] }
  | 4 => some { name := "p/I", supers := [], fields := #[], isInterface := true }
  | 7 => some { name := "p/J", supers := [], fields := #[], isInterface := true }
  | 6 => some { name := "p/C", supers := [4, 7], fields := #[] }
  | _ => none
def selMeta (mods : Nat) : Meta :=
  { netMeta with execs := fun c => match c with
      | 3 => [rExec "m" mods] | 5 => [rExec "m" mods] | 4 => [rExec "m" 1025] | 7 => [rExec "m" 1] | _ => [] }
theorem select_overriding :
    [1, 4, 0].map (fun mods => (selectInClasses (selMeta mods) selTable 3 (rExec "m" mods) 10 5).map (·.1)) =
      [some 5, some 5, some 3] ∧
    interfaceMethods (selMeta 1) selTable 6 "m" [] .void true = [7] ∧
    interfaceMethods (selMeta 1) selTable 6 "m" [] .void false = [4, 7] := by
  decide +kernel

/-- `sockConnecting` of the new socket 7 to port 80, where socket 8 may listen (with `addr`
    — none: no record of its address —, its backlog and the connections waiting).  Within the
    backlog the connection is made; beyond it the system's choice (1: refused).  The wildcard
    address is this machine's loopback address of its family.  To another machine: not
    modelled where the program listens on that port; otherwise the environment's (0: refused). -/
def connKind : Connecting → String
  | .made _ => "made" | .refused _ => "refused" | .unassignable _ => "unassignable" | .other _ => "other"
def connTo (x : Nat) (addr : Option (List Nat)) (backlog waiting : Nat) (dst : List Nat) (lport : Nat := 80) : String :=
  let h := ((((({} : Heap).sset 7 "state" 1).sset 8 "state" 2).sset 8 "port" lport).sset 8 "backlog" backlog).ssetQueue 8
    (List.replicate waiting 9)
  let h := match addr with | some a => h.ssetAddr 8 "addr" a | none => h
  connKind (sockConnecting (sayEnv x) h 7 dst 80)
theorem connect_cases :
    [connTo 1 (some [0, 0, 0, 0]) 2 0 [127, 0, 0, 1], connTo 1 (some [0, 0, 0, 0]) 1 1 [127, 0, 0, 1],
     connTo 0 (some [127, 0, 0, 1]) 2 0 [0, 0, 0, 0], connTo 0 none 2 0 [127, 0, 0, 1],
     connTo 0 (some [0, 0, 0, 0]) 2 0 [10, 0, 0, 1], connTo 0 (some [0, 0, 0, 0]) 2 0 [10, 0, 0, 1] 81] =
    ["made", "refused", "made", "refused", "other", "refused"] ∧
    connKind (sockConnecting (sayEnv 0) (((({} : Heap).sset 7 "state" 1).sset 9 "state" 1).sset 9 "port" 80) 7 [10, 0, 0, 1] 80)
      = "refused" := by
  decide +kernel

/-- `Inflater.inflate*` (`inflateCall`) on a bare stream (0) of one stored block holding `ABC`
    (8 bytes, at 2), into a buffer of 2 bytes (at 3).  A call: how much input it took, how
    much output it gave, whether the stream ended, the input taken so far, the output handed
    out so far (the stream's record), the buffer. -/
def zinH : Heap :=
  { objs := #[.iarr .byte #[], .larr false #[1, 1, 0, 0, 0, 0, 0, 0],
      .iarr .byte ((([1, 3, 0, 252, 255, 65, 66, 67] : List Nat).map (BitVec.ofNat 32)).toArray), .iarr .byte #[0, 0]] }
def infStep (env : Env) (h : Heap) (k0 m : Nat) : Option ((Nat × Nat × Bool × List Nat × Nat × List Nat) × Heap) :=
  match inflateCall env netMeta tTable h .null 0 (.inl (.addr 2)) k0 (8 - k0) (.inl (.addr 3)) 0 m with
  | .ret (some (.long v)) h' =>
    (match h'.get? 1 with
     | some (.larr false c) =>
       some ((v.toNat % 2 ^ 31, (v.toNat / 2 ^ 31) % 2 ^ 31, decide (2 ^ 62 ≤ v.toNat), ((h'.zbytes? 0).getD #[]).toList,
              (c.getD 2 0).toNat, ((h'.zbytes? 3).getD #[]).toList), h')
     | _ => none)
  | _ => none
/-- With a full buffer zlib may have read ahead (the environment: up to the 7th byte); the
    next call ends the stream.  Taking one byte of output at a time, the environment choosing
    the least input: 6 bytes, then 1. -/
abbrev InfOut := Nat × Nat × Bool × List Nat × Nat × List Nat
def infTwo (env : Env) (m : Nat) : Option (InfOut × InfOut) :=
  (infStep env zinH 0 m).bind fun (r1, h1) => (infStep env h1 r1.1 m).map fun (r2, _) => (r1, r2)
theorem inflate_stored :
    (infTwo twoEnv 2 ==
      some ((7, 2, false, [1, 3, 0, 252, 255, 65, 66], 2, [65, 66]), (1, 1, true, [1, 3, 0, 252, 255, 65, 66, 67], 3, [67, 66]))) = true ∧
    ((infTwo (sayEnv 0) 1).map (fun r => (r.1.1, r.2.1)) == some (6, 1)) = true := by
  decide +kernel

/-- Invalid data and preset dictionaries.  An `Inflater` object (4, class 44) and `Boot`'s
    helper for `DataFormatException`.  A call, in numbers: returned (0) or throws (1), input
    taken by the call, output given, whether a dictionary is needed, input taken by the
    stream, output handed out, and the object's `inputConsumed` and `outputConsumed`. -/
def ziTable : ClassTable := fun c =>
  if c = 44 then some { name := "java/util/zip/Inflater", supers := [], fieldNames := ["inputConsumed", "outputConsumed"],
                        fields := #[.int 0#32, .int 0#32] }
  else tTable c
def bootMeta : Meta := { netMeta with classNamed := fun s => if s = "jvm2lean/Boot" then some 12 else none, declared := fun _ _ => some 1 }
def ziH (nowrap : Nat) (bs : List Nat) : Heap :=
  { objs := #[.iarr .byte #[], .larr false #[1, BitVec.ofNat 64 nowrap, 0, 0, 0, 0, 0, 0], .iarr .byte ((bs.map (BitVec.ofNat 32)).toArray),
      .iarr .byte #[0, 0], .obj 44 #[.int 0#32, .int 0#32]] }
def ziCall (env : Env) (h : Heap) (k0 len m : Nat) : NativeResult :=
  inflateCall env bootMeta ziTable h (.addr 4) 0 (.inl (.addr 2)) k0 len (.inl (.addr 3)) 0 m
def ziSum (r : NativeResult) : List Nat :=
  let st := fun (h : Heap) => [((h.zbytes? 0).getD #[]).size, match h.get? 1 with | some (.larr false c) => (c.getD 2 0).toNat | _ => 99]
  match r with
  | .ret (some (.long v)) h => [0, v.toNat % 2 ^ 31, (v.toNat / 2 ^ 31) % 2 ^ 31, v.toNat / 2 ^ 63] ++ st h
  | .call _ _ h => [1] ++ st h ++ (match h.get? 4 with
      | some (.obj _ fs) => fs.toList.map fun (v : Value) => match v with | .int x => x.toNat | _ => 99
      | _ => [])
  | _ => []
/-- Then the next call, from where the first left the input. -/
def ziThen (env1 env2 : Env) (nowrap : Nat) (bs : List Nat) (len1 m1 m2 : Nat) : List Nat :=
  match ziCall env1 (ziH nowrap bs) 0 len1 m1 with
  | .ret (some (.long v)) h => let k := v.toNat % 2 ^ 31; ziSum (ziCall env2 h k (bs.length - k) m2)
  | _ => []
/-- A stored block `ABC` that is not the last, then a block of the reserved type: the first call
    fills the buffer (zlib took the 7 bytes the output needed: the environment's choice); the
    next hands out `C` and throws, having taken 2 more bytes (the environment's), with the
    numbers in the object.  A zlib header asking for a dictionary, in two pieces: the second
    call takes the rest of the header and says so — with room for output or without.  On the
    invalid data zlib takes at most the input it is given (2 bytes): an answer of the
    environment's beyond that range (3) still names one of the 3 numbers 0 to 2. -/
theorem inflate_bad_and_dictionary :
    ziThen (sayEnv 0) twoEnv 1 [0, 3, 0, 252, 255, 65, 66, 67, 7] 9 2 2 = [1, 9, 3, 2, 1] ∧
    ziThen (sayEnv 0) (sayEnv 3) 1 [0, 3, 0, 252, 255, 65, 66, 67, 7] 9 2 2 = [1, 7, 3, 0, 1] ∧
    ziSum (ziCall twoEnv (ziH 0 [0x78, 0xBB, 0, 0, 0, 1]) 0 3 2) = [0, 3, 0, 0, 3, 0] ∧
    ziThen twoEnv twoEnv 0 [0x78, 0xBB, 0, 0, 0, 1] 3 2 2 = [0, 3, 0, 1, 6, 0] ∧
    ziThen twoEnv twoEnv 0 [0x78, 0xBB, 0, 0, 0, 1] 3 2 0 = [0, 3, 0, 0, 6, 0] := by
  decide +kernel

/-- `Continuation.pin` and `unpin` do nothing: a platform thread has no continuation mounted
    (HotSpot's `Continuation::pin` returns at once), and the model has no virtual threads. -/
theorem linkageOnly_continuation :
    isLinkageOnly "jdk/internal/vm/Continuation.pin:()V" = true ∧
    isLinkageOnly "jdk/internal/vm/Continuation.unpin:()V" = true := by
  decide +kernel

/-- More natives of files: descriptor 3 holds `1 2 3 4 5` read up to 2, descriptor 4 an empty
    file; object 6 is memory (at `memBase + 2^32·6`) holding the name `n`.  `bufferedCopy0` and
    `directCopy0` copy what is left of 3 to 4 (the latter answers 0); `truncate0` answers 0;
    `futimens0` takes a time of 0 (1970) but not one before; `map0` maps a range inside the
    file, at the file's block (2) plus the position, not one beyond its end; `fsetxattr0` of a
    value of length 0 reads no memory; `flistxattr` with room just for the names writes them. -/
def mem6 : Nat := memBase + 2 ^ 32 * 6
def file2 : Heap :=
  { objs := #[.obj 0 #[.int 3#32], .larr false #[2#64], .iarr .byte #[1#32, 2#32, 3#32, 4#32, 5#32], .obj 5 #[],
      .larr false #[0#64], .iarr .byte #[], .iarr .byte (#[110#32, 0#32] ++ Array.replicate 8 0#32)],
    named := [("descriptor 3", 1), ("descriptor 3 data", 2), ("descriptor 4", 4), ("descriptor 4 data", 5),
              ("xattr@2 a", 0), ("xattr@2 bc", 0)] }
def nioRet (key : String) (args : List Value) : Option (Option Value) := (nio file2 key args).map (·.1)
theorem nio_files :
    ((nio file2 "sun/nio/fs/UnixFileSystem.bufferedCopy0:(IIJIJ)V" [.int 4#32, .int 3#32, .long 0#64, .int 0#32, .long 0#64]).map
      fun r => (r.2.fdState 4).map fun s => s.2.2.2.toList.map BitVec.toNat) = some (some [3, 4, 5]) ∧
    ((nio file2 "sun/nio/fs/BsdFileSystem.directCopy0:(IIJ)I" [.int 4#32, .int 3#32, .long 0#64]).map
      fun r => (r.1, (r.2.fdState 4).map fun s => s.2.2.2.toList.map BitVec.toNat)) = some (some (.int 0#32), some [3, 4, 5]) ∧
    [nioRet "sun/nio/ch/UnixFileDispatcherImpl.truncate0:(Ljava/io/FileDescriptor;J)I" [.ref (.addr 0), .long 3#64],
     nioRet "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V" [.int 3#32, .long 0#64, .long 0#64],
     nioRet "sun/nio/fs/UnixNativeDispatcher.futimens0:(IJJ)V" [.int 3#32, .long (-1#64), .long 0#64],
     nioRet "sun/nio/ch/UnixFileDispatcherImpl.map0:(Ljava/io/FileDescriptor;IJJZ)J" [.ref (.addr 0), .int 0#32, .long 1#64, .long 2#64, .int 0#32],
     nioRet "sun/nio/ch/UnixFileDispatcherImpl.map0:(Ljava/io/FileDescriptor;IJJZ)J" [.ref (.addr 0), .int 0#32, .long 2#64, .long 4#64, .int 0#32],
     nioRet "sun/nio/fs/UnixNativeDispatcher.fsetxattr0:(IJJI)V" [.int 3#32, .long (BitVec.ofNat 64 mem6), .long 0#64, .int 0#32],
     nioRet "sun/nio/fs/UnixNativeDispatcher.flistxattr:(IJI)I" [.int 3#32, .long (BitVec.ofNat 64 mem6), .int 5#32]] =
    [some (some (.int 0#32)), some none, none, some (some (.long (BitVec.ofNat 64 (memBase + 2 ^ 32 * 2 + 1)))), none,
     some none, some (some (.int 5#32))] := by
  decide +kernel

/-- `pollLook` of a `poll` for writing (4) on socket 7, which is connecting (no answer yet; the
    environment, `sayEnv 1`, does not give one at the look): a wait without limit that finds
    nothing gets the answer (3: the attempt is answered); a wait with a limit does not.  The
    state of the attempt afterwards. -/
def pollConn (events : Nat) (untimed : Bool) : Option Nat :=
  (pollLook (sayEnv 1) [(7, events)] untimed ((({} : Heap).sset 7 "state" 1).sset 7 "connecting" 1)).sget 7 "connecting"
theorem pollLook_connecting : [pollConn 4 true, pollConn 4 false] = [some 3, some 1] := by decide +kernel

/-- Socket 7 is connected to the environment, which has sent 3 bytes; `pos` of them read, `arr`
    arrived (the environment, `sayEnv 0`, lets none more arrive at a look).  What has arrived
    after the look, and how many questions it asked: a wait for reading without limit that
    finds nothing gets some of what is on its way; one with a limit, or one for writing, does
    not; with all read, nothing is on its way and nothing is asked.  A datagram socket that is
    connecting, waited for reading, does not get the answer. -/
def flightH (pos arr : Nat) : Heap :=
  ({ objs := #[.larr false #[BitVec.ofNat 64 pos], .iarr .byte #[1#32, 2#32, 3#32]],
     named := [("descriptor 7", 0), ("descriptor 7 data", 1)] } : Heap) |>.sset 7 "state" 4 |>.sset 7 "arrived" arr
def flight (events : Nat) (untimed : Bool) (pos arr : Nat) : Nat × Nat :=
  let h := pollLook (sayEnv 0) [(7, events)] untimed (flightH pos arr)
  (h.arrived 7, h.asked)
theorem pollLook_in_flight :
    [flight 1 true 0 0, flight 1 false 0 0, flight 4 true 0 0, flight 1 true 3 3] = [(1, 3), (0, 1), (0, 1), (3, 0)] ∧
    (pollLook (sayEnv 1) [(8, 1)] true ((((({} : Heap).sset 8 "state" 1).sset 8 "dgram" 1).sset 8 "connecting" 1))).sget 8
      "connecting" = some 1 := by
  decide +kernel

/-- `adler32Update` starts from the two sums packed in `adler` (high and low 16 bits);
    `keyChar` moves the UTF-16 surrogates 55296–57343, and only them, out of the way;
    `kindCall` of a static call: an abstract method (0x400) is not called. -/
theorem adler_keyChar_kindCall :
    adler32Update 0x20003 [] = 0x20003 ∧ adler32Update 0x20003 [1] = 6 * 65536 + 4 ∧
    [55295, 55296, 57343, 57344].map (fun u => (keyChar u).toNat) = [55295, 983040 + 55296, 983040 + 57343, 57344] ∧
    [8, 8 + 1024].map (fun m => match kindCall netMeta tTable {} 6 3 { rExec "s" m with id := some 4 } [] with
      | .call _ _ _ => true | _ => false) = [true, false] := by
  decide +kernel

/-- `accept` on socket 8, which listens with 3 connections waiting (20, 21, 22): the first,
    when some have arrived (here 2: then 1), into the `FileDescriptor` at 0; none (-2) when
    none has arrived or the socket is being closed. -/
def acceptH (arr : Nat) (pre : Bool) : Heap :=
  let h := (((({ objs := #[.obj 0 #[.int (-1#32)]] } : Heap).sset 8 "state" 2).ssetQueue 8 [20, 21, 22]).sset 8 "arrived" arr)
  bif pre then h.sset 8 "preclosed" 1 else h
def acceptOut (arr : Nat) (pre : Bool) : Option (Value × Nat × List Nat) :=
  match sockAccept fdTable (acceptH arr pre) 8 0 with
  | .ret (some v) h => some (v, h.arrived 8, h.squeue 8)
  | _ => none
theorem accept_cases :
    [acceptOut 2 false, acceptOut 0 false, acceptOut 2 true] =
    [some (.int 1#32, 1, [21, 22]), some (.int (-2#32), 0, [20, 21, 22]), some (.int (-2#32), 2, [20, 21, 22])] := by
  decide +kernel

/-- Standard input is read from its start, also after `available0` (which makes its record
    without reading): a read of stdin (`ABCDE`) puts `A` first. -/
def stdinFirst (look : Bool) : Nat :=
  let env := { twoEnv with stdin := [65, 66, 67, 68, 69] }
  let h0 := inHeap 0 false
  let h1 := bif look then
      (match nativeBody env fMeta inTable "java/io/FileInputStream.available0:()I" [.ref (.addr 0)] h0 with
       | .ret _ h => h | _ => h0)
    else h0
  match nativeBody env fMeta inTable "java/io/FileInputStream.readBytes:([BII)I" [.ref (.addr 0), .ref (.addr 2), .int 0#32, .int 8#32] h1 with
  | .ret _ h => (match h.get? 2 with | some (.iarr _ d) => (d.getD 0 0#32).toNat | _ => 0)
  | _ => 0
theorem stdin_from_start : stdinFirst false = 65 ∧ stdinFirst true = 65 := by decide +kernel

/-- Reading from socket 7, connected to the environment, which sent 3 bytes, all read: -1 at
    the end of the stream (when the end has arrived, `arr` 4), -2 before; a connection broken
    off (`reset` 2) throws only where the end of the stream would be.  (A throw: 99.) -/
def sockH (arr : Nat) (extra : List (String × Nat)) : Heap :=
  extra.foldl (fun h e => h.sset 7 e.1 e.2)
    ((({ objs := #[.larr false #[3#64], .iarr .byte #[1#32, 2#32, 3#32]],
         named := [("descriptor 7", 0), ("descriptor 7 data", 1)] } : Heap).sset 7 "state" 4).sset 7 "arrived" arr)
def sockReadRes (arr : Nat) (extra : List (String × Nat)) : Int :=
  match sockReadInto twoEnv bootMeta (sockH arr extra) 7 [] false with
  | .ret (some (.int v)) _ => v.toInt
  | _ => 99
theorem sockRead_end :
    [sockReadRes 3 [("eof", 1)], sockReadRes 4 [("eof", 1)], sockReadRes 3 [("reset", 2)], sockReadRes 4 [("reset", 2), ("eof", 1)],
     sockReadRes 3 []] = [-2, -1, -2, 99, -2] := by
  decide +kernel

/-- Writing 3 bytes, blocking, to socket 7, connected to the environment, which takes 10 bytes
    and has taken 2: all go (the count, and 5 taken).  To a connection reset (the environment,
    `sayEnv 1`, says the system answers EPIPE): IOException "Broken pipe". -/
theorem sockWrite_cases :
    (match sockWriteBytes twoEnv bootMeta ((((({} : Heap).sset 7 "state" 4).sset 7 "takes" 10).sset 7 "taken" 2)) 7 [1, 2, 3] false true with
     | .ret v h => (v, h.sget 7 "taken")
     | _ => (none, none)) = (some (.int 3#32), some 5) ∧
    (match sockWriteBytes (sayEnv 1) bootMeta ((({} : Heap).sset 7 "state" 4).sset 7 "reset" 1) 7 [1] false true with
     | .call _ [.ref (.addr a)] h => h.strUnits? a
     | _ => none) = some (utf16 "Broken pipe") := by
  decide +kernel

/-- `pollAnswer`: the events found go into the records (`revents`, at 6 of each 8 bytes); the
    answer is how many records have some.  Sockets 7 and 8 can be written to, socket 9 not. -/
theorem pollAnswer_records :
    ((pollAnswer ((((({ objs := #[.iarr .byte (Array.replicate 24 0#32)] } : Heap).sset 7 "state" 3).sset 8 "state" 3).sset 9 "state" 1))
        memBase [(7, 4), (9, 4), (8, 4)]).map fun r => (r.1, r.2.bytesAt 0)) =
      some (2, [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0]) := by
  decide +kernel

/-- `openFile` of a device (the environment, `sayEnv 1`, says what is at the path is neither a
    file nor a directory): `/dev/urandom` and `/dev/random` can be opened for writing (what is
    written goes into the system's pool), another device not (in the model); any can be read. -/
def opensDevice (path : String) (write : Bool) : Bool :=
  match openFile (sayEnv 1) bootMeta fdTable { objs := #[.obj 0 #[.int (-1#32)]] } 0 (utf16 path) (utf16 path) write false false false with
  | .ret _ _ => true
  | _ => false
theorem open_devices :
    [opensDevice "/dev/urandom" true, opensDevice "/dev/random" true, opensDevice "/dev/foo" true, opensDevice "/dev/foo" false] =
    [true, true, false, true] := by
  decide +kernel

/-- `Boot.reflCheck(method, obj, args)` before a reflective call of the instance method `f` of
    `p/A`: `null` is NullPointerException; an object of another class, or at an address with
    no object, is not an instance of the declaring class (not modelled: here a failure); an
    instance of `p/A` passes. -/
def reflCheckOn (obj : Option Ref) : String :=
  let (a, h) := ({} : Heap).mirror (instTable 0 false) (.cls 3)
  let h := h.alloc (.obj 25 #[.ref (.addr a), .int 1#32])
  let m := h.size - 1
  let h := (h.alloc (.rarr (.cls 0) #[])).alloc (.obj 3 #[])
  let o := obj.getD (.addr (h.size - 1))
  match nativeBody twoEnv instMeta (instTable 0 false) "jvm2lean/Boot.reflCheck:(Ljava/lang/reflect/Executable;Ljava/lang/Object;[Ljava/lang/Object;)V"
      [.ref (.addr m), .ref o, .ref (.addr (h.size - 2))] h with
  | .ret _ _ => "ok"
  | .sys .nullPointer _ _ => "npe"
  | .sys _ _ _ => "sys"
  | _ => "fail"
theorem reflCheck_receiver :
    [reflCheckOn none, reflCheckOn (some .null), reflCheckOn (some (.addr 1000))] = ["ok", "npe", "fail"] := by
  decide +kernel

/-- `ModelHandles.call*` with a `null` member name or arguments: NullPointerException. -/
theorem handleCall_null :
    [handleCall rMeta rTable {} .null 5 (.addr 0), handleCall rMeta rTable {} (.addr 0) 5 .null].map
      (fun r => match r with | .sys .nullPointer _ _ => true | _ => false) = [true, true] := by
  decide +kernel

/-- `Deflater.setDictionary`: only before any input and any output. -/
def zsetOn (taken out : Array I32) : Bool :=
  match zsetDictionary bootMeta { objs := #[.iarr .byte taken, .larr false #[2, 1, 0, 0, 9, 0, 2, 0], .iarr .byte out, .iarr .byte #[7#32, 8#32]] }
      0 (.inl (.addr 3)) 0 2 with
  | .ret _ _ => true
  | _ => false
theorem deflater_dictionary : [zsetOn #[] #[], zsetOn #[5#32] #[], zsetOn #[] #[1#32]] = [true, false, false] := by decide +kernel

/-- The deflater's output where the stream must be whole (the environment gives it: zlib's).
    At the end (flush 4): one that decompresses to the input taken, and has nothing after its
    end.  At a flush (2): one that decompresses to the input taken so far and ends with an
    empty stored block (its last 4 bytes 0 0 255 255; 4 bytes in all can be that, when there
    was no input).  Whether the call is in the model. -/
def dEnv (x : Nat) (bs : List Nat) : Env :=
  { twoEnv with answer := fun _ _ _ => BitVec.ofNat 64 x, text := fun _ what _ => if what = "deflate" then .ok bs else .ok [] }
def deflates (inp : Array I32) (flush : Nat) (bs : List Nat) : Bool :=
  match deflateCall (dEnv inp.size bs) (zHeap #[] 0 0 inp) 0 (.inl (.addr 3)) 0 inp.size (.inl (.addr 4)) 0 4 flush 0 with
  | .ret _ _ => true
  | _ => false
def abc : Array I32 := #[65#32, 66#32, 67#32]
theorem deflate_whole :
    [deflates abc 4 [1, 3, 0, 252, 255, 65, 66, 67], deflates abc 4 [1, 3, 0, 252, 255, 65, 66, 67, 0],
     deflates abc 2 [0, 3, 0, 252, 255, 65, 66, 67, 0, 0, 0, 255, 255], deflates abc 2 [0, 3, 0, 252, 255, 65, 66, 67],
     deflates abc 2 [0, 3, 0, 252, 255, 65, 66, 68, 0, 0, 0, 255, 255], deflates #[] 2 [0, 0, 255, 255]] =
    [true, false, true, false, false, true] := by
  decide +kernel

/-- A datagram to the group 224.0.0.1:6000 from socket 7 (port 5000, the wildcard address,
    groups by the interface 5) goes to the sockets of the program that have joined the group
    there — socket 8 —, not to socket 7, nor to socket 9 (port 6000, not a member), nor to
    socket 10 (a member without a record of its address).  An IPv6 socket sends to a group by
    the interface set for IPv6 (to an IPv4 group too); without one, not in the model.  To the
    loopback address: socket 12 (port 7000) without a record of its address takes nothing. -/
def dgS (h : Heap) (n port : Nat) (addr : Option (List Nat)) : Heap :=
  let h := ((h.sset n "state" 1).sset n "dgram" 1).sset n "port" port
  match addr with | some a => h.ssetAddr n "addr" a | none => h
def joinG (h : Heap) (n : Nat) : Heap :=
  match groupChange (sayEnv 0) h n true "members" [224, 0, 0, 1] 4 5 [] with | .ret _ h' => h' | _ => {}
def gH : Heap :=
  let h := (dgS {} 7 5000 (some [0, 0, 0, 0])).sset 7 "interface4" 5
  let h := joinG (dgS h 8 6000 (some [0, 0, 0, 0])) 8
  let h := dgS h 9 6000 (some [0, 0, 0, 0])
  dgS (joinG (dgS h 10 6000 none) 10) 12 7000 none
def gSend (h : Heap) (n : Nat) (dst : List Nat) (port : Nat) : Option (List Nat) :=
  match dgramSend twoEnv netMeta h n dst port [1] false (fun _ _ => .fail .stuck) with
  | .ret _ h => some ([7, 8, 9, 10, 12].map fun m => (h.squeue m).length)
  | _ => none
/-- (The environment names the interface's address: of the length of the group's.) -/
def ifEnv : Env :=
  { twoEnv with text := fun _ what arg =>
      if what = "address of interface" then .ok (if arg.getD 1 0 = 16 then List.replicate 15 0 ++ [9] else [10, 0, 0, 9]) else .ok arg }
def v6S (i6 : Nat) : Heap :=
  ((dgS {} 11 5001 (some (List.replicate 16 0))).sset 11 "ipv6" 1).sset 11 "interface6" i6
def gSend6 (i6 : Nat) (dst : List Nat) : Option Unit :=
  match dgramSend ifEnv netMeta (v6S i6) 11 dst 6000 [1] false (fun _ _ => .fail .stuck) with
  | .ret _ _ => some ()
  | _ => none
theorem group_delivery :
    gSend gH 7 [224, 0, 0, 1] 6000 = some [0, 1, 0, 0, 0] ∧
    gSend gH 7 [127, 0, 0, 1] 7000 = some [0, 0, 0, 0, 0] ∧
    [(gSend6 3 ([255, 2] ++ List.replicate 13 0 ++ [1])).isSome, (gSend6 0 ([255, 2] ++ List.replicate 13 0 ++ [1])).isSome,
     (gSend6 3 [224, 0, 0, 1]).isSome] = [true, false, true] := by
  decide +kernel

/-- `recvfrom` on datagram socket 7 with 3 datagrams waiting, 2 of them arrived: it takes the
    first, and 1 of those that wait has arrived. -/
def rcvH : Heap :=
  let h : Heap := { objs := #[dgBytes [10, 0, 0, 2] 7, dgBytes [10, 0, 0, 2] 7, dgBytes [10, 0, 0, 2] 7] }
  (((h.sset 7 "state" 1).sset 7 "dgram" 1).ssetQueue 7 [0, 1, 2]).sset 7 "arrived" 2
theorem dgramReceive_arrived :
    (match dgramReceive twoEnv netMeta rcvH 7 [] none false false false with
     | .ret _ h => (h.squeue 7, h.arrived 7)
     | _ => ([], 99)) = ([1, 2], 1) := by
  decide +kernel

/-- Small functions: `keyUnit` undoes `keyChar`'s move from 983040 on; the bits of a `boolean`
    are its low bit; a `short` is sign-extended; a reference accessor does not fit an `int`
    field; what is on its way to a datagram socket is what waits minus what has arrived, and
    at most all that waits has arrived; the room in a connection to the environment is what it
    takes minus what it has taken; a kqueue registration for writing (odd) waits for event 4;
    classes not in the table are in no package with another; a line number table (start pc,
    line, ...) gives the line of the last entry at or before the pc. -/
theorem small_functions :
    keyUnit (Char.ofNat 983040) = 0 ∧ keyUnit (Char.ofNat 983041) = 1 ∧ keyUnit 'a' = 97 ∧
    UKind.toBits .bool (.int 1#32) = some 1 ∧ UKind.ofBits .short 0xFFFF = .int (-1#32) ∧ UKind.fits .ref (.int 0#32) = false ∧
    (let h := (((({} : Heap).sset 7 "state" 1).sset 7 "dgram" 1).ssetQueue 7 [20, 21]).sset 7 "arrived" 1
     (h.inFlight 7, (h.sset 7 "arrived" 5).arrived 7)) = (1, 2) ∧
    (((({} : Heap).sset 7 "state" 4).sset 7 "takes" 10).sset 7 "taken" 3).sockSpace 7 = 7 ∧
    ((({} : Heap).sset 3 "state" 7).ssetList 3 "registered" [29, 32]).kqueueFds 3 = [(7, 4), (8, 1)] ∧
    samePackage tTable 3 99 = false ∧
    lineAt [0, 10, 5, 20] 5 = 20 ∧ lineAt [0, 10, 5, 20] 4 = 10 := by
  decide +kernel

/-- The bytecode index of an instruction, by the converter's table (index, bytecode index, ...):
    that of its own entry; an instruction the model added (no entry) has none. -/
theorem bci_table :
    bciAt [0, 0, 1, 3, 3, 7] 1 = some 3 ∧ bciAt [0, 0, 1, 3, 3, 7] 3 = some 7 ∧ bciAt [0, 0, 1, 3, 3, 7] 2 = none ∧
    bciAt [0, 0, 1, 3, 3, 7] 0 = some 0 := by
  decide

/-- Null where a native wants an object: `MethodHandle.linkTo*` with a null member name, and a
    read into a null array, are NullPointerException. -/
theorem null_arguments :
    [linkCall rMeta rTable {} 5 [.ref .null], readInto twoEnv fMeta inTable (inHeap 3 false) 0 .null 0#32 1#32].map
      (fun r => match r with | .sys .nullPointer _ _ => true | _ => false) = [true, true] := by
  decide +kernel

/-- Interfaces in resolution.  `p/I` (4) and its subinterface `p/J` (7) both have a default
    method `m`; class `p/C` (6) implements both; class 8 has a superinterface 98 the table
    does not know (which `execs` says declares `m`); `Object` has a public `m`; class 99 is
    not in the table.  The maximally specific default method is `p/J`'s; a superinterface not
    in the table is no interface; nor is a class not in the table (a virtual call, and its
    method is not looked for in `Object`). -/
def resTable : ClassTable := fun c =>
  match c with
  | 0 => some { name := "java/lang/Object", supers := [], fields := #[] }
  | 4 => some { name := "p/I", supers := [], fields := #[], isInterface := true }
  | 7 => some { name := "p/J", supers := [4], fields := #[], isInterface := true }
  | 6 => some { name := "p/C", supers := [4, 7], fields := #[] }
  | 8 => some { name := "p/D", supers := [98], fields := #[] }
  | _ => none
def resMeta : Meta :=
  { netMeta with execs := fun c => match c with
      | 0 => [rExec "m" 1] | 4 => [rExec "m" 1] | 7 => [rExec "m" 1] | 98 => [rExec "m" 1] | _ => [] }
theorem interfaces_in_resolution :
    (match resolveMethod resMeta resTable 6 "m" [] .void with | .ok (d, _) => some d | .error _ => none) = some 7 ∧
    (match resolveMethod resMeta resTable 99 "m" [] .void with | .ok (d, _) => some d | .error _ => none) = none ∧
    interfaceDeclares resTable 8 (fun _ => true) = false ∧ interfaceDeclares resTable 99 (fun _ => true) = false ∧
    interfaceMethods resMeta resTable 8 "m" [] .void false = [] ∧
    (match reflTarget resTable 99 (rExec "m" 1) 5 with | .virtual _ => true | _ => false) = true := by
  decide +kernel

/-- Class files and their pieces: no pieces match nothing; the entry with the name must be
    between the pieces; a class in one piece that the table does not know is no class file of
    the program (`definableMatch`, `knownFiles`); a known file is the class's only under its
    own name; the name a file in pieces has is in ASCII without NUL (`wrongName`). -/
theorem class_file_pieces :
    matchPieces [1, 0, 1, 66] [] [9] = false ∧
    matchPieces [1, 0, 1, 66] [[9], [7]] [9, 1, 0, 1, 65, 7] = false ∧
    definableMatch oneClass [1, 0, 1, 65] [65] [9, 8, 7] (5, [[9, 8, 7]]) = false ∧
    knownFiles [(5, [[9, 8, 7]])] oneClass [1, 0, 1, 65] [65] = [] ∧
    knownFiles [(0, [[9, 8, 7]])] oneClass [1, 0, 1, 65] [65] = [[9, 8, 7]] ∧
    knownFiles [(0, [[9, 8, 7]])] oneClass [1, 0, 1, 66] [66] = [] ∧
    [0, 128, 66].map (fun x => wrongName [(0, [[9], [7]])] oneClass [65] [9, 1, 0, 1, x, 7]) = [none, none, some [66]] := by
  decide +kernel

/-- `programLoader`: an object of a subclass of `ClassLoader` (31 of 30) is a loader of the
    program; an array, or `null`, is not.  `Heap.setFd` records whether a descriptor appends.
    `withFile`: a stream whose descriptor is -1 is closed ("Stream Closed"); descriptor 0
    without a record is not modelled. -/
def ldTable : ClassTable := fun c =>
  if c = 30 then some { name := "java/lang/ClassLoader", supers := [], fields := #[] }
  else if c = 31 then some { name := "p/L", super := some 30, supers := [30], fields := #[] }
  else if c = 32 then some { name := "java/io/FileDescriptor", supers := [], fieldNames := ["fd", "append"], fields := #[.int 0#32, .int 0#32] }
  else none
def ldMeta : Meta := { netMeta with classNamed := fun s => if s = "java/lang/ClassLoader" then some 30 else none }
def withFileOn (fd : I32) : String :=
  match withFile bootMeta inTable { objs := #[.obj 23 #[.ref (.addr 1)], .obj 22 #[.int fd]] } 0 (fun _ _ _ _ => .ret none {}) with
  | .call _ _ _ => "throws" | .fail _ => "fail" | _ => "other"
theorem loaders_fds_streams :
    [programLoader ldMeta ldTable { objs := #[.obj 31 #[], .iarr .byte #[]] } (.addr 0),
     programLoader ldMeta ldTable { objs := #[.obj 31 #[], .iarr .byte #[]] } (.addr 1),
     programLoader ldMeta ldTable { objs := #[.obj 31 #[], .iarr .byte #[]] } .null] = [true, false, false] ∧
    (({ objs := #[.obj 32 #[.int 0#32, .int 7#32]] } : Heap).setFd ldTable 0 5 (some false)).get? 0 = some (.obj 32 #[.int 5#32, .int 0#32]) ∧
    [withFileOn (-1#32), withFileOn 0#32] = ["throws", "fail"] := by
  decide +kernel

/-- More nulls that are NullPointerException: the member name of a linker call, the handle of
    `invokeBasic`, the class of `Boot.allocate`, the name of a proxy class. -/
theorem more_null_arguments :
    [callMember rMeta rTable [.ref .null] false {}, invokeBasic rMeta rTable "java/lang/invoke/MethodHandle.invokeBasic:()V" [.ref .null] {},
     nb "jvm2lean/Boot.allocate:(Ljava/lang/Class;)Ljava/lang/Object;" [.ref .null],
     nb "jvm2lean/Boot.proxyClassFile:(Ljava/lang/String;[Ljava/lang/Object;I)[B" [.ref .null, .ref .null, .int 0#32]].map
      (fun r => match r with | .sys .nullPointer _ _ => true | _ => false) = [true, true, true, true] := by
  decide +kernel

/-- `connect` that is made at once answers 1; to another machine, the environment's 1 is a
    connection made.  `getAdler` of a zlib deflater with a dictionary: the dictionary's
    checksum before any input, that of the input after. -/
def connH : Heap :=
  ((((({} : Heap).sset 7 "state" 1).sset 8 "state" 2).sset 8 "port" 80).sset 8 "backlog" 2).ssetAddr 8 "addr" [0, 0, 0, 0]
def zdH (taken : Array I32) : Heap :=
  { objs := #[.iarr .byte taken, .larr false #[2, 0, 0, 4, 9, 0, 2, 0], .iarr .byte #[], .iarr .byte #[5#32]] }
theorem connect_and_adler :
    (match sockConnect (sayEnv 1) bootMeta connH 7 [127, 0, 0, 1] 80 with | .ret v _ => v | _ => none) = some (.int 1#32) ∧
    connTo 1 (some [0, 0, 0, 0]) 2 0 [10, 0, 0, 1] 81 = "made" ∧
    zadler (zdH #[]) 0 = some (Zip.adler32 1 #[5]) ∧ zadler (zdH #[1#32, 2#32]) 0 = some (Zip.adler32 1 #[1, 2]) := by
  decide +kernel

theorem join6_drop6 :
    ((join6 v6Sock 1).slist 7 "members").length = 1 ∧ ((join6 (join6 v6Sock 1) 0).slist 7 "members").length = 0 := by
  decide +kernel

/-- `ModelNet.addressesOf(host, families)`: the environment's bytes are addresses, each its
    length (4 or 16) and its bytes, up to one that is not; those of the families asked for
    (1 IPv4, 2 IPv6).  None: `UnknownHostException` (here a call of `ModelNet`). -/
def resolveHost (bs : List Nat) (ch : Nat) : Option (List (List Nat)) :=
  let (a, h) := ({} : Heap).newString "h"
  match netCall { twoEnv with text := fun _ _ _ => .ok bs } netMeta fdTable "java/net/ModelNet.addressesOf:(Ljava/lang/String;I)[[B"
      [.ref (.addr a), .int (BitVec.ofNat 32 ch)] h with
  | some (.ret (some (.ref (.addr r))) h') =>
    (match h'.get? r with
     | some (.rarr _ rs) => some (rs.toList.map fun x => match x with | .addr b => h'.bytesAt b | .null => [])
     | _ => none)
  | _ => none
def v6one : List Nat := List.replicate 15 0 ++ [1]
theorem resolver_addresses :
    [resolveHost ([4, 1, 2, 3, 4, 16] ++ v6one ++ [4, 9, 9, 9, 9]) 3, resolveHost ([4, 1, 2, 3, 4, 16] ++ v6one ++ [4, 9, 9, 9, 9]) 1,
     resolveHost ([4, 1, 2, 3, 4, 16] ++ v6one) 2, resolveHost [4, 1, 2, 3] 3, resolveHost [5, 1, 2, 3, 4, 5, 4, 1, 1, 1, 1] 3,
     resolveHost [4, 1, 2, 3, 4, 7, 4, 1, 1, 1, 1] 3] =
    [some [[1, 2, 3, 4], v6one, [9, 9, 9, 9]], some [[1, 2, 3, 4], [9, 9, 9, 9]], some [v6one], none, none, some [[1, 2, 3, 4]]] := by
  decide +kernel

/-- The model's JVM has no CDS archive: its configuration status is 0 and so is the seed for
    dumping one; `intBitsToFloat`, `longBitsToDouble` give the model's one NaN for every NaN. -/
theorem cds_and_nan_bits :
    nb "jdk/internal/misc/CDS.getCDSConfigStatus:()I" [] matches .ret (some (.int 0#32)) _ ∧
    nb "jdk/internal/misc/CDS.getRandomSeedForDumping:()J" [] matches .ret (some (.long 0#64)) _ ∧
    nb "java/lang/Float.intBitsToFloat:(I)F" [.int 0x7F800001#32] matches .ret (some (.float 0x7FC00000#32)) _ ∧
    nb "java/lang/Double.longBitsToDouble:(J)D" [.long 0x7FF0000000000001#64] matches .ret (some (.double 0x7FF8000000000000#64)) _ := by
  decide +kernel

/-- `copySwapMemory0` reverses the bytes of each whole element: 3 bytes of elements of 2 are
    one element (the third byte is not copied). -/
theorem copySwap_whole_elements :
    (match unsafeCall netMeta oneClass "copySwapMemory0"
        [.ref .null, .ref (.addr 0), .long 16#64, .ref (.addr 1), .long 16#64, .long 3#64, .long 2#64]
        { objs := #[HeapObj.iarr .byte #[1#32, 2#32, 3#32], HeapObj.iarr .byte #[0#32, 0#32, 0#32, 0#32]] } with
     | some (.ret _ h) => (h.get? 1).map fun o => match o with | HeapObj.iarr _ a => a.toList.map BitVec.toNat | _ => []
     | _ => none) = some [2, 1, 0, 0] := by
  decide +kernel

/-- A table with `Field` (0: only `trustedFinal`, 7 before it is set) and `p/A` (1). -/
def nfTable : ClassTable := fun c =>
  if c = 0 then some { name := "java/lang/reflect/Field", supers := [], fieldNames := ["trustedFinal"], fields := #[.int 7#32] }
  else if c = 1 then some { name := "p/A", supers := [], fields := #[] } else none

/-- A new `Field` says whether the field is trusted final (0 or 1); `Class.forName` of an array
    of a class takes the class's binary name, with dots, not its internal one; a `MemberName`
    is called through only when it is a method (`IS_METHOD`) of reference kind 6
    (`invokeStatic`): not a method of kind 5, nor kind 6 without the method flag. -/
theorem field_forName_member :
    ([false, true].map fun t =>
      match newField nfTable (fun _ => none) 0 1 0 (rField "x" 16 t) {} with
      | some (a, h) => h.field? nfTable a "trustedFinal"
      | none => none) = [some (.int 0#32), some (.int 1#32)] ∧
    [forNameTy rMeta "[Ljvm2lean/Boot;".toList, forNameTy rMeta "[Ljvm2lean.Boot;".toList] = [none, some (.arr (.cls 12))] ∧
    ([65536 + 5 * 16777216, 6 * 16777216, 65536 + 6 * 16777216].map fun f =>
      match memberTarget rMeta rTable (rHeap 3 "v" f).2 (rHeap 3 "v" f).1 with
      | .ok _ => "ok" | .error e => e) =
    ["call through a MemberName that is not a static method: v", "call through a MemberName that is not a static method: v",
     "call through a MemberName of a method that is not part of the translated program: v"] := by
  decide +kernel

/-- `close` of a connected socket that is no file of the program's: nothing unread here, so
    the other end is not reset.  While a file is mapped its times of access and modification
    are the system's, its time of birth is not.  `access` tells the environment the file's
    bits plus one (3: 4, which an environment answering the bits agrees with). -/
theorem close_times_access :
    (((({} : Heap).sset 7 "state" 3).sset 7 "peer" 8).sockClose twoEnv 7).sget 8 "reset" = none ∧
    (let h : Heap := { named := [("mapped@5", 1), (fsAbout "atime" 5 [97], 7), (fsAbout "btime" 5 [97], 9)] }
     (h.fsStampOf "atime" 5 [97], h.fsStampOf "btime" 5 [97])) = (none, some 9) ∧
    (({ named := [(fsKey "mode" [97], 3)] } : Heap).fsAccess { twoEnv with answer := fun _ _ args => args.getD 1 0 } [97] 4).1 = true := by
  decide +kernel

/-- `ModelHandles.call*` of `p/A.m` (static, not translated) with kind 6: no receiver, so no
    arguments is right (the call is reached) and one is one too many. -/
def hcOn (name : String) (kind : Nat) (objs : Array Ref) : String :=
  let (m, h) := rHeap 3 name 65536
  match handleCall rMeta rTable (h.alloc (.rarr (.cls 0) objs)) (.addr m) kind (.addr h.size) with
  | .fail .stuck => "stuck" | .fail (.unsupported _) => "unsupported" | .call _ _ _ => "call" | _ => "other"
theorem handleCall_arity : [hcOn "m" 6 #[], hcOn "m" 6 #[.null]] = ["unsupported", "stuck"] := by decide +kernel

/-- Classes `q/X` (5) and `q/Y` (6), both defined at run time, as is 7, which is not in the table. -/
def fcTable : ClassTable := fun c =>
  if c = 5 then some { name := "q/X", supers := [], fields := #[] }
  else if c = 6 then some { name := "q/Y", supers := [], fields := #[] } else none
def fcHeap : Heap := let (a, h) := ({} : Heap).newString "x"; { h with named := [("defined 5", a), ("defined 6", a), ("defined 7", a)] }

/-- `open` of a link where the platform's flags are not known: none of them is set (the link
    is not refused as `EEXIST`).  A frame's class defined at run time is the one of its name.
    The thread-id cell answers only its own address and only `compareAndSetLong` there. -/
theorem open_frame_tid :
    (match openNamed twoEnv netMeta { objs := #[HeapObj.iarr .byte #[98#32]], named := [(fsKey "link" [97], 0)] } 0#32 0 (fun _ => some [97]) with
     | some (.fail (.unsupported s)) => s | some _ => "other" | none => "none") =
      "the flags of `open` on this platform are not known to the program" ∧
    fcHeap.frameClass { netMeta with definable := [(5, []), (6, []), (7, [])] } fcTable "q/X" = some 5 ∧
    ([tidAccess twoEnv "jdk/internal/misc/Unsafe.compareAndSetLong:(Ljava/lang/Object;JJJ)Z"
        [.ref .null, .ref .null, .long (tidAddress + 8#64), .long 0#64, .long 1#64] {},
      tidAccess twoEnv "jdk/internal/misc/Unsafe.getAndAddLong:(Ljava/lang/Object;JJ)J"
        [.ref .null, .ref .null, .long tidAddress, .long 0#64, .long 1#64] {}].map Option.isSome) = [false, false] := by
  decide +kernel

/-- Cells that hold nothing are at 0: an iterator over the mounted file systems at its first
    (`/`; then at 1), a directory stream at its first name.  A read of nothing leaves the
    position's cell as it is. -/
theorem nio_cells_at_zero :
    ((nio { named := [("mount /", 0)], objs := #[.larr false #[], .obj 30 #[.ref .null, .ref .null, .ref .null, .ref .null, .long 0#64]] }
        "sun/nio/fs/BsdNativeDispatcher.fsstatEntry:(JLsun/nio/fs/UnixMountEntry;)I" [.long 0#64, .ref (.addr 1)]).map fun r => (r.1, r.2.get? 0))
      = some (some (.int 0#32), some (.larr false #[1#64])) ∧
    ((nio { objs := #[.rarr (.cls 1) #[.addr 5, .null], .larr false #[]] } "sun/nio/fs/UnixNativeDispatcher.readdir0:(J)[B" [.long 0#64]).map (·.1))
      = some (some (.ref (.addr 5))) ∧
    ((nio { fileHeap with objs := (fileHeap.objs.set! 1 (.larr true #[2#64])).push (.iarr .byte #[0#32]) }
        "sun/nio/ch/UnixFileDispatcherImpl.read0:(Ljava/io/FileDescriptor;JI)I"
        [.ref (.addr 0), .long (BitVec.ofNat 64 (memBase + 2 ^ 32 * 4)), .int 0#32]).map fun r => (r.1, r.2.get? 1))
      = some (some (.int 0#32), some (.larr true #[2#64])) := by
  decide +kernel

/-- `Module.defineModule0` of a module of a loader of the program's (no loader of the JVM's):
    its packages are recorded under the loader's own number, 1000000 + its address. -/
def mdTable : ClassTable := fun c =>
  if c = 40 then some { name := "java/lang/Module", supers := [], fieldNames := ["name", "loader"], fields := #[.ref .null, .ref .null] } else none
def dmRun : Bool :=
  let (na, h) := ({} : Heap).newString "m"
  let (pa, h) := h.newString "p"
  let la := h.size
  let h := h.alloc (.obj 40 #[.ref .null, .ref .null])
  let arr := h.size
  let h := h.alloc (.rarr (.cls 0) #[.addr pa])
  let m := h.size
  let h := h.alloc (.obj 40 #[.ref (.addr na), .ref (.addr la)])
  let h := { h with named := ("class loader 2", 999) :: h.named }
  match defineModule mdTable m (.addr arr) h with
  | .ret _ h' => h'.named.lookup ("package " ++ toString (1000000 + la) ++ " p") == some m
  | _ => false
theorem module_of_program_loader : dmRun = true := by decide +kernel

/-- `/l`, a link to the file `/f` (its contents at 2); the name `/l` in memory (block 0). -/
def lnHeap : Heap :=
  let h : Heap := { objs := #[.iarr .byte #[47#32, 108#32, 0#32], .iarr .byte #[47#32, 102#32], .iarr .byte #[1#32]] }
  (h.fsRecord [47, 102] "file" 2).fsRecord [47, 108] "link" 1
def stTable : ClassTable := fun c =>
  if c = 31 then some { name := "sun/nio/fs/UnixFileAttributes", supers := [], fieldNames := ["st_mode"], fields := #[.int 0#32] }
  else nioTable c
/-- `utimensat` with flags 0 follows the link (the times are the file's, not the link's); with
    a flag, the times are the link's own.  `fstatat` with flags 0 is of the file (a regular
    file, 0x8000), with a flag (`AT_SYMLINK_NOFOLLOW`) of the link (0xA000). -/
theorem link_follow_flags :
    ([0#32, 1#32].map fun f => (nio lnHeap "sun/nio/fs/UnixNativeDispatcher.utimensat0:(IJJJI)V"
       [.int 0#32, .long (BitVec.ofNat 64 memBase), .long 5#64, .long 6#64, .int f]).map fun r => r.2.fsStampOf "atime" 0 [47, 108])
      = [some none, some (some (stampNat 5))] ∧
    ([0#32, 1#32].map fun f => (nioCall twoEnv netMeta stTable "sun/nio/fs/UnixNativeDispatcher.fstatat0:(IJILsun/nio/fs/UnixFileAttributes;)V"
       [.int 0#32, .long (BitVec.ofNat 64 memBase), .int f, .ref (.addr 3)] (lnHeap.alloc (.obj 31 #[.int 0#32]))).map fun r =>
         match r with | .ret _ h => h.field? stTable 3 "st_mode" | _ => none)
      = [some (some (.int 0x8002#32)), some (some (.int 0xA002#32))] := by
  decide +kernel

/-- macOS `clonefile` of the file `/f` to `/g`, which the program removed (the directory `/`
    is the environment's, `sayEnv 3`): 0, and `/g` is a file. -/
def ucConst (s : String) : Option Int :=
  if s = "sun/nio/fs/UnixConstants.ENOENT" then some 2 else if s = "sun/nio/fs/UnixConstants.EEXIST" then some 17
  else if s = "sun/nio/fs/UnixConstants.ENOTSUP" then some 45 else none
def clHeap : Heap :=
  let h : Heap := { objs := #[.iarr .byte #[47#32, 102#32, 0#32], .iarr .byte #[47#32, 103#32, 0#32], .iarr .byte #[1#32]] }
  (h.fsRecord [47, 102] "file" 2).fsRecord [47, 103] "gone" 0
theorem clonefile_made :
    (match nioCall (sayEnv 3) { netMeta with platformConst := ucConst } nioTable "sun/nio/fs/BsdNativeDispatcher.clonefile0:(JJI)I"
        [.long (BitVec.ofNat 64 memBase), .long (BitVec.ofNat 64 (memBase + 2 ^ 32)), .int 0#32] clHeap with
     | some (.ret v h) => some (v, (h.named.lookup (fsKey "file" [47, 103])).isSome)
     | _ => none) = some (some (.int 0#32), true) := by
  decide +kernel

/-- `access0` of the program's file `/f` for writing (mode 2): 0 when the environment allows
    it (an even answer), `EACCES` (13 here) when it does not. -/
def acConst (s : String) : Option Int :=
  if s = "sun/nio/fs/UnixConstants.EACCES" then some 13 else ucConst s
theorem access_refused :
    ([0, 1].map fun x =>
      match nioCall (sayEnv x) { netMeta with platformConst := acConst } nioTable "sun/nio/fs/UnixNativeDispatcher.access0:(JI)I"
          [.long (BitVec.ofNat 64 memBase), .int 2#32] clHeap with
      | some (.ret v _) => v
      | _ => none) = [some (.int 0#32), some (.int 13#32)] := by
  decide +kernel

/-! ### `ClassLoader.defineClass` of a class of the program (`defineNamed`)

`p/A` has the file `pAfile` (one piece: the class only under its own name).  Classes 50 and
51 are both `p/A` of a loader of the program's (3), learned in groups. -/

def pAfile : List Nat := [202, 254, 186, 190, 0, 0, 0, 0]
def dnTable : ClassTable := fun c =>
  if c = Cls.class_ then some { name := "java/lang/Class", supers := [], fieldNames := ["classLoader", "module"], fields := #[.ref .null, .ref .null] }
  else if c = 30 then some { name := "java/lang/ClassLoader", supers := [], fieldNames := ["unnamedModule"], fields := #[.ref .null] }
  else if c = 50 ∨ c = 51 then some { name := "p/A", supers := [], fields := #[], loader := 3 }
  else fTable c
def dnNamed (s : String) : Option Nat := if s = "java/lang/ClassLoader" then some 30 else fMeta.classNamed s
/-- The definable classes (their file: `pAfile`), those generated for one way of defining them
    (`refs`), and their groups. -/
def dnMeta (definable : List Nat) (refs : List Nat) (group : List (Nat × Nat)) : Meta :=
  { fMeta with
    declared := (fun _ _ => some 1)
    nestHost := (fun c => some c)
    classNamed := dnNamed
    definable := definable.map (fun c => (c, [pAfile]))
    refs := refs.map (fun c => (c, []))
    group := group }
/-- A loader of the program's at 1 (its unnamed module: 2); `extra`: more of the heap's names. -/
def dnHeap (extra : List (String × Nat)) : Heap :=
  let h := ((({} : Heap).alloc (.obj 30 #[.ref .null])).alloc (.obj 30 #[.ref (.addr 2)])).alloc (.obj 30 #[.ref .null])
  { h with named := extra ++ h.named }
/-- Define `p.A` with the file: the class and its module, and the group the loader 1 now has;
    or what the model says. -/
def dnRun (refl : Meta) (h0 : Heap) (loader : Ref) (nest : Option Nat := none) (early : Bool := false) : String × Option Value × Option Nat :=
  let (na, h1) := h0.newStringUnits [112, 46, 65]
  let (ba, h2) := h1.newBytes pAfile
  match defineNamed twoEnv refl dnTable h2 loader (.addr na) (.addr ba) 0#32 8#32 .null (nest := nest) (early := early) with
  | .ret (some (.ref (.addr a))) h =>
    (match h.mirrorTy? (.addr a) with | some (.cls c) => "class " ++ toString c | _ => "?",
     h.field? dnTable a "module", h.named.lookup "group of loader 1")
  | .fail (.unsupported s) => (s, none, none)
  | _ => ("other", none, none)

/-- Only a loader of the program's may be asked early (the boot loader defines `p/A`, in the
    module `java.base` of the class table); a class generated for a definition in no nest is
    no nestmate.  A loader's first class is one of the group with the least number, and the
    loader is then of that group; of two in one group, the first; the module is the one the
    loader defined the package in (`1000000 + 1`), else its unnamed module.  A loader of a
    class learned by itself (group 0) defines no class of a group, nor does a loader of group 5 one of group 1. -/
theorem defineNamed_groups :
    (dnRun (dnMeta [0] [] []) (dnHeap [("module java.base", 7)]) .null (early := true)).2.1 = some (.ref (.addr 7)) ∧
    (dnRun (dnMeta [0] [] []) (dnHeap [("module java.base", 7)]) .null (nest := some 0)).2.1 = none ∧
    dnRun (dnMeta [50, 51] [50, 51] [(50, 2), (51, 1)]) (dnHeap []) (.addr 1) = ("class 51", some (.ref (.addr 2)), some 1) ∧
    dnRun (dnMeta [50, 51] [50, 51] [(50, 1), (51, 1)]) (dnHeap [("package 1000001 p", 7)]) (.addr 1) = ("class 50", some (.ref (.addr 7)), some 1) ∧
    (dnRun (dnMeta [50, 51] [50, 51] [(50, 1), (51, 1)]) (dnHeap [("group of loader 1", 0)]) (.addr 1)).2.1 = none ∧
    (dnRun (dnMeta [50, 51] [50, 51] [(50, 1), (51, 1)]) (dnHeap [("group of loader 1", 5)]) (.addr 1)).2.1 = none := by
  decide +kernel

/-- The number of a class in the heap's name `defined <number>`: decimal digits only. -/
theorem digitsNat_cases :
    ["120".toList, "7".toList, [], "1a".toList, "a1".toList].map digitsNat? = [some 120, some 7, none, none, none] := by
  decide +kernel

/-- The system's choice of an ephemeral port, among 4: from the first it chose (2), round to
    the start; if all are taken, the one it chose. -/
theorem freePort_round :
    [freePort (fun p => p == 49154) 4 2, freePort (fun p => p == 49154 || p == 49155) 4 2, freePort (fun _ => true) 4 2,
     freePort (fun _ => false) 4 2] = [49155, 49152, 49154, 49154] := by
  decide +kernel

/-- `p/A` defined by the boot loader (its mirror says so). -/
def dnDefined : Heap :=
  let (_, h) := (dnHeap []).mirror dnTable (.cls 0)
  let (s, h) := h.newString "p.A"
  { h with named := ("defined 0", s) :: h.named }
/-- The boot loader has defined `p/A`; a file of no class of the program's: the message does
    not list the classes the loader has defined (it does that only of a loader of the
    program's). -/
theorem defineNamed_boot_message :
    (dnRun (dnMeta [] [] []) dnDefined .null).1 =
      "a class defined at run time that is not part of the translated program (p.A), loader 0: cafebabe00000000" ∧
    (dnDefined.definedBy dnTable .null).map (·.1) = [0] := by
  decide +kernel

/-- `defineClass` without a name: the name is that of the class whose file it is, exactly
    (`p/A`), before one whose file it begins (`q/X`, 41: its file has one more byte) — `p.A`
    is defined (and the boot loader's module of `p` is not known). -/
def dcTable : ClassTable := fun c => if c = 41 then some { name := "q/X", supers := [], fields := #[] } else dnTable c
theorem defineClass_own_name :
    (let (ba, h) := (dnHeap []).newBytes pAfile
     match defineClass twoEnv { dnMeta [] [] [] with definable := [(41, [pAfile ++ [9]]), (0, [pAfile])] } dcTable h .null .null (.addr ba)
         0#32 8#32 .null with
     | .fail (.unsupported s) => s
     | _ => "other") = "a class defined at run time in a package whose module the model does not know" := by
  decide +kernel

namespace Entries

/-- The bytecode of `static int twice(int x) { return x + x; }`. -/
def twiceCode : Method := { name := "Demo.twice:(I)I", maxLocals := 1, code := #[.iload 0, .iload 0, .iadd, .ireturn .int] }
/-- `int sides()` of `Shape`: 0; of `Square`: 4. -/
def shapeSides : Method := { name := "Shape.sides:()I", maxLocals := 1, code := #[.iconst 0#32, .ireturn .int] }
def squareSides : Method := { name := "Square.sides:()I", maxLocals := 1, code := #[.iconst 4#32, .ireturn .int] }

/-- What reflection knows of a method: its name, its id, its access flags (9: `public static`;
    1: `public`). -/
def execOf (name : String) (g : Nat) (mods : Nat) : ExecMeta :=
  { name := name, id := some g, params := [], ret := some (.prim .int), exceptions := [], modifiers := mods,
    signature := none, annotated := false, paramAnnotated := false, hasDefault := false }

/-- A program with classes `Demo`, `Shape` and `Square` at `d`, `s` and `q`, the methods
    `twice`, `Shape.sides` and `Square.sides` at `t`, `ss` and `qs` — the rest of its tables
    empty. -/
def prog (d s q t ss qs : Nat) : Program where
  methods := fun g => if g = t then some twiceCode else if g = ss then some shapeSides else if g = qs then some squareSides else none
  classes := fun c =>
    if c = d then some { name := "Demo", supers := [0], fields := #[] }
    else if c = s then some { name := "Shape", supers := [0], fields := #[], vtable := [(ss, ss)] }
    else if c = q then some { name := "Square", super := some s, supers := [s, 0], fields := #[], vtable := [(ss, qs), (qs, qs)] }
    else none
  sys := fun _ => none
  native := fun _ _ _ _ => .fail .stuck

/-- Its reflective data: the classes by name, and what each declares. -/
def metaOf (d s q t ss qs : Nat) : Meta :=
  { declared := fun _ _ => none, declaring := fun _ => none, simpleName := fun _ => none, enclosing := fun _ => none,
    fields := fun _ => [], classFlags := fun _ => 0, nestHost := fun _ => none, imageHas := fun _ _ => false,
    imageData := fun _ _ => none, otherClass := fun _ => none,
    classNamed := fun n => if n = "Demo" then some d else if n = "Shape" then some s else if n = "Square" then some q else none,
    execs := fun c => if c = d then [execOf "twice" t 9] else if c = s then [execOf "sides" ss 1]
                      else if c = q then [execOf "sides" qs 1] else [] }

/-- Two programs: the same methods, other ids. -/
def progA : Program := prog 7 8 9 3 4 5
def metaA : Meta := metaOf 7 8 9 3 4 5
def progB : Program := prog 120 31 45 2001 17 640
def metaB : Meta := metaOf 120 31 45 2001 17 640

/-- **The statement, once**: `Demo.twice` returns twice its argument (as an `int`), and leaves
    the heap as it is. -/
def TwiceSpec (refl : Meta) (P : Program) : Prop :=
  ∀ x : I32, RunsEntry refl P "Demo.twice:(I)I" [.int x] {} (.returned (some (.int (x + x))) {})

/-- **And once for an instance method**: `Shape.sides` called on a `Square` returns 4. -/
def SidesSpec (refl : Meta) (P : Program) (sq : Nat) : Prop :=
  ∀ h : Heap, h.get? 0 = some (.obj sq #[]) → RunsEntry refl P "Shape.sides:()I" [.ref (.addr 0)] h (.returned (some (.int 4#32)) h)

/-- Where each program has the methods — the lemmas `scripts/entries.py` writes for a
    generated program, here by hand. -/
theorem twiceA : Resolves metaA progA "Demo.twice:(I)I" 7 3 .static := Resolves.intro (by kernel_rfl)
theorem twiceB : Resolves metaB progB "Demo.twice:(I)I" 120 2001 .static := Resolves.intro (by kernel_rfl)
theorem sidesA : Resolves metaA progA "Shape.sides:()I" 8 4 .virtual := Resolves.intro (by kernel_rfl)
theorem sidesB : Resolves metaB progB "Shape.sides:()I" 31 17 .virtual := Resolves.intro (by kernel_rfl)

theorem twice_A : TwiceSpec metaA progA := by
  intro x
  exact runsEntry_of_run twiceA 10 (by kernel_rfl)

theorem twice_B : TwiceSpec metaB progB := by
  intro x
  exact runsEntry_of_run twiceB 10 (by kernel_rfl)

/-- Dispatch: the entry names `Shape.sides`; the receiver is a `Square`; what runs is
    `Square.sides`. -/
theorem sides_A : SidesSpec metaA progA 9 := by
  intro h h0
  refine runsEntry_of_run sidesA 10 ?_
  simp only [run, invokeStep, EntryKind.target, resolve, Heap.dispatchClass, h0, selectFor]
  rfl

theorem sides_B : SidesSpec metaB progB 45 := by
  intro h h0
  refine runsEntry_of_run sidesB 10 ?_
  simp only [run, invokeStep, EntryKind.target, resolve, Heap.dispatchClass, h0, selectFor]
  rfl

/-- A virtual call from what the class table says (`runs_virtual_of_select`): the receiver is
    a `Square`, `Square` selects its own `sides` for `Shape.sides`, and that method returns 4 —
    so the call returns 4.  A proof about a caller takes these as its hypotheses about `Q`. -/
theorem virtual_by_table (h : Heap) (h0 : h.get? 0 = some (.obj 9 #[])) :
    Runs progA (.invoke (.virtual 4) [.ref (.addr 0)] h) (.returned (some (.int 4#32)) h) :=
  runs_virtual_of_select (g' := 5) (m' := squareSides) h0 rfl rfl rfl ⟨5, rfl⟩

/-- The owner of an entry is what comes before the dot. -/
theorem owner_plain : entryOwner "Demo.twice:(I)I" = "Demo" := by decide
theorem owner_nested : entryOwner "a/b/Outer$Inner.<init>:(La/b/Outer;)V" = "a/b/Outer$Inner" := by decide

/-- A class that is an interface. -/
def ifaceProg : Program :=
  { prog 7 8 9 3 4 5 with classes := fun c => if c = 8 then some { name := "Shape", isInterface := true, supers := [0], fields := #[] } else none }

/-- The way in follows the access flags (8 static, 2 private) and the name of a constructor;
    an instance method of an interface is entered by `invokeinterface`; static comes first. -/
theorem kind_static : entryKind progA 8 (execOf "sides" 4 9) = .static := by decide
theorem kind_static_private : entryKind progA 8 (execOf "sides" 4 10) = .static := by decide
theorem kind_constructor : entryKind progA 8 (execOf "<init>" 4 1) = .special := by decide
theorem kind_private : entryKind progA 8 (execOf "sides" 4 2) = .special := by decide
theorem kind_virtual : entryKind progA 8 (execOf "sides" 4 1) = .virtual := by decide
theorem kind_interface : entryKind ifaceProg 8 (execOf "sides" 4 1) = .interface := by decide
theorem kind_interface_static : entryKind ifaceProg 8 (execOf "sides" 4 9) = .static := by decide
theorem kind_interface_private : entryKind ifaceProg 8 (execOf "sides" 4 2) = .special := by decide

/-- What each kind calls. -/
theorem targets : [EntryKind.static, .special, .virtual, .interface].map (·.target 8 4) =
    [.static 8 4, .special 4, .virtual 4, .interface 8 4] := by decide

/-- A name the program does not have, or has in another class, resolves to nothing; so does
    one whose method is not part of the program. -/
theorem unknown_class : entryOf metaA progA "Nothing.twice:(I)I" = none := by decide
theorem unknown_method : entryOf metaA progA "Demo.thrice:(I)I" = none := by decide
theorem other_class : entryOf metaA progA "Shape.twice:(I)I" = none := by decide
theorem not_in_program :
    entryOf { metaA with execs := fun c => if c = 7 then [{ execOf "twice" 3 9 with id := none }] else [] } progA "Demo.twice:(I)I" = none := by
  decide

end Entries

end JVM.Props
