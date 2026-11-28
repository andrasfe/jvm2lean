/-
Decompression of the "deflate" format (RFC 1951) and of its zlib wrapping (RFC 1950): what
`java.util.zip.Inflater` computes.

The decompressed data is a function of the compressed data, and this file is that function.
It also says, as zlib does, why data is not valid (the texts are zlib's messages, which the JDK
puts in a `DataFormatException`), and how many bytes are needed for a given amount of output.

What zlib does beyond that — how far it reads ahead when its output buffer is full — is not
specified by the format or by the Java API; the natives in `JVM/Native.lean` leave it to the
environment.

Nothing here is used by the bytecode semantics; `JVM.Native` imports it for the natives of
`java.util.zip`.
-/
namespace JVM.Zip

/-- A decoder at work: the data, the position in it in bits, and what precedes the next byte
    of output (the preset dictionary, then the output so far). -/
structure St where
  inp : Array Nat
  pos : Nat
  out : Array Nat
  /-- How many bytes at the start of `out` are the dictionary. -/
  skip : Nat := 0

/-- Why decoding stops before the end of the stream. -/
inductive Halt where
  /-- The data ends here. -/
  | more
  /-- As much output as was asked for is there. -/
  | full
  /-- The data is not valid. -/
  | bad (msg : String)
  /-- A preset dictionary is needed (the Adler-32 checksum the stream names it by). -/
  | needDict (id : Nat)

abbrev M := StateT St (Except (Halt × St))

def halt {α : Type} (why : Halt) : M α := fun s => .error (why, s)

/-- The next `n` bits as a number, least significant bit first (RFC 1951 §3.1.1). -/
def bits (n : Nat) : M Nat := fun s =>
  if s.pos + n ≤ 8 * s.inp.size then
    .ok ((List.range n).foldl (fun acc i => acc + ((s.inp.getD ((s.pos + i) / 8) 0 >>> ((s.pos + i) % 8)) % 2) <<< i) 0,
         { s with pos := s.pos + n })
  else .error (.more, s)

/-- Go on to the next byte boundary. -/
def align : M Unit := fun s => .ok ((), { s with pos := (s.pos + 7) / 8 * 8 })

/-- Stop if the output has reached `limit` (counted with the dictionary). -/
def room (limit : Nat) : M Unit := fun s => if limit ≤ s.out.size then .error (.full, s) else .ok ((), s)

def emit (b : Nat) : M Unit := fun s => .ok ((), { s with out := s.out.push b })

def copyLoop (out : Array Nat) (d : Nat) : Nat → Array Nat
  | 0 => out
  | n + 1 => copyLoop (out.push (out.getD (out.size - d) 0)) d n

/-- Repeat `len` bytes from `d` bytes back (which may overlap what is being written). -/
def copyBack (d len dmax : Nat) : M Unit := fun s =>
  if s.out.size < d || dmax < d then .error (.bad "invalid distance too far back", s)
  else .ok ((), { s with out := copyLoop s.out d len })

/-- A canonical Huffman code (RFC 1951 §3.2.2): how many codes there are of each length
    (1 to 15), and the symbols in the order of their codes. -/
structure Huff where
  count : Array Nat
  symbol : Array Nat
  /-- The greatest length of a code. -/
  max : Nat

/-- The code for symbols with these code lengths (0: the symbol has no code), and what is left
    of the code space: 0 for a complete code, positive for an incomplete one, negative if the
    lengths ask for more codes than there are. -/
def construct (lengths : List Nat) : Huff × Int :=
  let count := lengths.foldl (fun (c : Array Nat) l => c.modify l (· + 1)) (Array.replicate 16 0)
  let left := (List.range 15).foldl (fun (acc : Int) i => if acc < 0 then acc else acc * 2 - (count.getD (i + 1) 0 : Nat)) 1
  let symbol := (List.range 15).foldl (fun (acc : Array Nat) i =>
    (lengths.zipIdx).foldl (fun a p => if p.1 == i + 1 then a.push p.2 else a) acc) #[]
  let max := (List.range 16).foldl (fun m l => if l != 0 && count.getD l 0 != 0 then l else m) 0
  ({ count := count, symbol := symbol, max := max }, left)

/-- Read a code bit by bit (codes are packed most significant bit first), up to the greatest
    length the code has: `code` is the bits so far, `first` the first code of the current
    length, `index` the position of its symbol. -/
def decodeFrom (h : Huff) (msg : String) (code first index len : Nat) : Nat → M Nat
  | 0 => halt (.bad msg)
  | fuel + 1 => do
    let code := code + (← bits 1)
    let count := h.count.getD len 0
    if code < first + count then pure (h.symbol.getD (index + (code - first)) 0)
    else decodeFrom h msg ((code) * 2) ((first + count) * 2) (index + count) (len + 1) fuel

/-- The next symbol.  A sequence of bits that is no code is an error (`msg`); zlib notices it
    after as many bits as the longest code has (one bit, if there is no code at all). -/
def decode (h : Huff) (msg : String) : M Nat := decodeFrom h msg 0 0 0 1 (Nat.max h.max 1)

def lbase : Array Nat := #[3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
def lext : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]
def dbase : Array Nat := #[1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073,
  4097, 6145, 8193, 12289, 16385, 24577]
def dext : Array Nat := #[0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

/-- The symbols of a block of compressed data, up to its end-of-block symbol (RFC 1951 §3.2.3).
    `fuel` bounds the number of symbols (each takes at least one bit). -/
def codes (lit dist : Huff) (dmax limit : Nat) : Nat → M Unit
  | 0 => halt .more
  | fuel + 1 => do
    room limit
    let sym ← decode lit "invalid literal/length code"
    if sym < 256 then
      emit sym
      codes lit dist dmax limit fuel
    else if sym == 256 then pure ()
    else if 285 < sym then halt (.bad "invalid literal/length code")
    else
      let len := lbase.getD (sym - 257) 0 + (← bits (lext.getD (sym - 257) 0))
      let dsym ← decode dist "invalid distance code"
      if 29 < dsym then halt (.bad "invalid distance code")
      else
        let d := dbase.getD dsym 0 + (← bits (dext.getD dsym 0))
        copyBack d len dmax
        codes lit dist dmax limit fuel

/-- The bytes of a stored block. -/
def storedBytes (limit : Nat) : Nat → M Unit
  | 0 => pure ()
  | n + 1 => do
    room limit
    emit (← bits 8)
    storedBytes limit n

/-- A stored block (RFC 1951 §3.2.4). -/
def stored (limit : Nat) : M Unit := do
  align
  let len ← bits 16
  let nlen ← bits 16
  if len != nlen ^^^ 0xFFFF then halt (.bad "invalid stored block lengths")
  else storedBytes limit len

/-- The fixed codes (RFC 1951 §3.2.6). -/
def fixedLit : Huff :=
  (construct ((List.replicate 144 8) ++ (List.replicate 112 9) ++ (List.replicate 24 7) ++ (List.replicate 8 8))).1
def fixedDist : Huff := (construct (List.replicate 30 5)).1

/-- The order in which a dynamic block gives the lengths of the code-length code. -/
def lenOrder : List Nat := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

/-- The code lengths of a dynamic block, themselves coded (RFC 1951 §3.2.7).  With a
    code-length code that has no code at all, zlib reads each length as 0, taking one bit. -/
def codeLengths (lencode : Huff) (total : Nat) (acc : Array Nat) : Nat → M (Array Nat)
  | 0 => pure acc
  | fuel + 1 =>
    if total ≤ acc.size then pure acc
    else do
      let sym ← (if lencode.max == 0 then (do let _ ← bits 1; pure 0) else decode lencode "invalid code lengths set")
      if sym < 16 then codeLengths lencode total (acc.push sym) fuel
      else
        let prev := acc.getD (acc.size - 1) 0
        if sym == 16 && acc.size == 0 then halt (.bad "invalid bit length repeat")
        else
          let rep ← (if sym == 16 then (do pure (3 + (← bits 2))) else if sym == 17 then (do pure (3 + (← bits 3)))
                     else (do pure (11 + (← bits 7))))
          if total < acc.size + rep then halt (.bad "invalid bit length repeat")
          else codeLengths lencode total (acc ++ Array.replicate rep (if sym == 16 then prev else 0)) fuel

/-- A block with codes of its own (RFC 1951 §3.2.7), with zlib's checks in zlib's order. -/
def dynamic (dmax limit fuel : Nat) : M Unit := do
  let nlen := (← bits 5) + 257
  let ndist := (← bits 5) + 1
  let ncode := (← bits 4) + 4
  if 286 < nlen || 30 < ndist then halt (.bad "too many length or distance symbols")
  else
    let raw ← (List.range ncode).foldlM (fun (acc : Array Nat) _ => do pure (acc.push (← bits 3))) #[]
    let lens := (lenOrder.zipIdx).foldl (fun (a : Array Nat) p => a.set! p.1 (raw.getD p.2 0)) (Array.replicate 19 0)
    let lc := construct lens.toList
    -- (a code-length code must be complete, unless it has no code at all)
    if lc.1.max != 0 && lc.2 != 0 then halt (.bad "invalid code lengths set")
    else
      let all ← codeLengths lc.1 (nlen + ndist) #[] (nlen + ndist + 1)
      if all.getD 256 0 == 0 then halt (.bad "invalid code -- missing end-of-block")
      else
        let lit := construct (all.toList.take nlen)
        let dist := construct ((all.toList.drop nlen).take ndist)
        -- (an incomplete code is accepted only if it is a single code of one bit)
        if lit.2 < 0 || (0 < lit.2 && lit.1.max != 1) then halt (.bad "invalid literal/lengths set")
        else if dist.2 < 0 || (0 < dist.2 && 1 < dist.1.max) then halt (.bad "invalid distances set")
        else codes lit.1 dist.1 dmax limit fuel

/-- The blocks of a deflate stream, up to and with the last (RFC 1951 §3.2.3). -/
def blocks (dmax limit : Nat) : Nat → M Unit
  | 0 => halt .more
  | fuel + 1 => do
    room limit
    let last ← bits 1
    let type ← bits 2
    (match type with
     | 0 => stored limit
     | 1 => do
       let size ← (fun s => .ok (s.inp.size, s) : M Nat)
       codes fixedLit fixedDist dmax limit (8 * size + 1)
     | 2 => do
       let size ← (fun s => .ok (s.inp.size, s) : M Nat)
       dynamic dmax limit (8 * size + 1)
     | _ => halt (.bad "invalid block type"))
    if last == 1 then pure () else blocks dmax limit fuel

/-- The Adler-32 checksum (RFC 1950 §8.2), continued from `adler`. -/
def adler32 (adler : Nat) (bytes : Array Nat) : Nat :=
  let r := bytes.foldl (fun (acc : Nat × Nat) b => ((acc.1 + b) % 65521, (acc.2 + (acc.1 + b) % 65521) % 65521))
    (adler % 65536, (adler / 65536) % 65536)
  r.2 * 65536 + r.1

/-- Four bytes as a number, most significant first. -/
def be32 : M Nat := do
  let a ← bits 8
  let b ← bits 8
  let c ← bits 8
  let d ← bits 8
  pure (((a * 256 + b) * 256 + c) * 256 + d)

/-- A zlib stream (RFC 1950): the header (with zlib's checks in zlib's order), the deflate
    stream, the checksum of the output.  `haveDict`: a preset dictionary has been given (the
    output starts with it); it is part of the history only if the header asks for one. -/
def zlibStream (haveDict : Bool) (limit : Nat) : M Unit := do
  let cmf ← bits 8
  let flg ← bits 8
  if (cmf * 256 + flg) % 31 != 0 then halt (.bad "incorrect header check")
  else if cmf % 16 != 8 then halt (.bad "unknown compression method")
  else if 15 < cmf / 16 + 8 then halt (.bad "invalid window size")
  else
    (if (flg / 32) % 2 == 1 then do
       let id ← be32
       if haveDict then pure () else halt (.needDict id)
     else modify fun s => { s with out := #[], skip := 0 })
    let size ← (fun s => .ok (s.inp.size, s) : M Nat)
    let skip ← (fun s => .ok (s.skip, s) : M Nat)
    blocks (2 ^ (cmf / 16 + 8)) (limit + skip) (8 * size + 1)
    align
    let check ← be32
    let sum ← (fun s => .ok (adler32 1 (s.out.extract s.skip s.out.size), s) : M Nat)
    if check != sum then halt (.bad "incorrect data check") else pure ()

/-- How decompression of the data at hand ends. -/
inductive Status where
  /-- The data ends before the stream does. -/
  | more
  /-- As much output as was asked for is there. -/
  | full
  /-- The stream is complete. -/
  | done
  | needDict (id : Nat)
  | bad (msg : String)
deriving DecidableEq, Repr

/-- The result of decompressing: the output, how it ended, and the number of bytes of the data
    read to get there (for `done`: up to the end of the stream; for `full`: the bytes that hold
    the bits decoded for this much output). -/
structure Result where
  out : Array Nat
  status : Status
  used : Nat

/-- Decompress `inp`: a zlib stream, or (`nowrap`) a bare deflate stream; with the preset
    dictionary `dict` if one has been given; stopping once `limit` bytes of output are there. -/
def inflate (nowrap : Bool) (dict : Option (Array Nat)) (limit : Nat) (inp : Array Nat) : Result :=
  let d := dict.getD #[]
  let run : M Unit :=
    if nowrap then (do blocks 32768 (limit + d.size) (8 * inp.size + 1); align)
    else zlibStream dict.isSome limit
  match run { inp := inp, pos := 0, out := d, skip := d.size } with
  | .ok ((), s) => { out := s.out.extract s.skip s.out.size, status := .done, used := (s.pos + 7) / 8 }
  | .error (why, s) =>
    { out := s.out.extract s.skip s.out.size, used := (s.pos + 7) / 8,
      status := match why with | .more => .more | .full => .full | .bad m => .bad m | .needDict id => .needDict id }

end JVM.Zip
