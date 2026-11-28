/-
  JVM/Float.lean — IEEE 754 binary32 / binary64 arithmetic as the JVM uses it.

  TRUSTED.  Java `float` and `double` are IEEE 754 binary32 and binary64 with
  round-to-nearest-even and no traps (JLS §4.2.3, §15.4; JVMS §2.8).  A value is
  represented by its bit pattern (`F32 = BitVec 32`, `F64 = BitVec 64`); the
  operations decode it to an exact number `± m · 2^e`, compute exactly with
  integers, and round once.

  NaN: the JVM does not specify which NaN bit pattern an operation produces
  (JLS §4.2.3; it is the hardware's choice).  The model keeps exactly one NaN,
  the canonical quiet NaN (`Float.NaN` / `Double.NaN`); every operation that
  creates a float value returns it for "some NaN".  The only way a program can
  observe the payload, `floatToRawIntBits` / `doubleToRawLongBits` of a NaN, is
  reported as unsupported (see `JVM/Native.lean`).

  Validated like the rest of the model: differential tests against HotSpot on
  random bit patterns and boundary values, and mutation testing of this file.
-/
namespace JVM

namespace Fp

/-- A binary interchange format: width of the exponent field and of the fraction field. -/
structure Fmt where
  ebits : Nat
  mbits : Nat

def b32 : Fmt := ⟨8, 23⟩
def b64 : Fmt := ⟨11, 52⟩

def Fmt.bias (f : Fmt) : Nat := 2 ^ (f.ebits - 1) - 1
def Fmt.signBit (f : Fmt) : Nat := 2 ^ (f.ebits + f.mbits)
/-- Bit pattern of `+∞`: exponent field all ones, fraction zero. -/
def Fmt.infBits (f : Fmt) : Nat := (2 ^ f.ebits - 1) * 2 ^ f.mbits
/-- The canonical quiet NaN (`0x7fc00000`, `0x7ff8000000000000`). -/
def Fmt.nanBits (f : Fmt) : Nat := f.infBits + 2 ^ (f.mbits - 1)
/-- Exponent of the least significant bit of a subnormal number. -/
def Fmt.emin (f : Fmt) : Int := 1 - (f.bias : Int) - (f.mbits : Int)

/-- A decoded floating-point datum. `fin neg m e` is `(-1)^neg · m · 2^e` (zero when `m = 0`). -/
inductive Num where
  | nan
  | inf (neg : Bool)
  | fin (neg : Bool) (m : Nat) (e : Int)

def decode (f : Fmt) (b : Nat) : Num :=
  let frac := b % 2 ^ f.mbits
  let ex := (b / 2 ^ f.mbits) % 2 ^ f.ebits
  let neg := (b / f.signBit) % 2 == 1
  if ex == 2 ^ f.ebits - 1 then (if frac == 0 then .inf neg else .nan)
  else if ex == 0 then .fin neg frac f.emin
  else .fin neg (frac + 2 ^ f.mbits) ((ex : Int) - (f.bias : Int) - (f.mbits : Int))

/-- Attach a sign to a magnitude bit pattern. -/
def signed (f : Fmt) (neg : Bool) (mag : Nat) : Nat :=
  if neg then mag + f.signBit else mag

/-- Magnitude bits of the float nearest to `m · 2^e` (ties to even); `infBits` on overflow.
    `q` is the exponent of the result's least significant bit: the one that leaves
    `mbits + 1` significant bits, but never below the subnormal exponent. Because the
    encoding is contiguous, adding the rounded significand to the exponent field also
    handles a carry out of the significand and the step from subnormal to normal. -/
def roundPack (f : Fmt) (m : Nat) (e : Int) : Nat :=
  if m == 0 then 0 else
  let nb : Int := (Nat.log2 m + 1 : Nat)
  let q : Int := max (e + nb - 1 - (f.mbits : Int)) f.emin
  let sh : Int := q - e
  let m' : Nat :=
    if sh ≤ 0 then m <<< (-sh).toNat
    else
      let s := sh.toNat
      let t := m >>> s
      let r := m % 2 ^ s
      let half := 2 ^ (s - 1)
      if r > half || (r == half && t % 2 == 1) then t + 1 else t
  let bits := (q - f.emin).toNat * 2 ^ f.mbits + m'
  if bits ≥ f.infBits then f.infBits else bits

/-- The signed integer `(-1)^neg · m`. -/
def sint (neg : Bool) (m : Nat) : Int := if neg then -(m : Int) else (m : Int)

def add (f : Fmt) (x y : Nat) : Nat :=
  match decode f x, decode f y with
  | .nan, _ => f.nanBits
  | _, .nan => f.nanBits
  | .inf a, .inf b => if a == b then signed f a f.infBits else f.nanBits
  | .inf a, .fin _ _ _ => signed f a f.infBits
  | .fin _ _ _, .inf b => signed f b f.infBits
  | .fin sa ma ea, .fin sb mb eb =>
    let e := min ea eb
    let s := sint sa (ma <<< (ea - e).toNat) + sint sb (mb <<< (eb - e).toNat)
    -- an exact zero sum is +0, except (-0) + (-0) = -0 (IEEE 754 §6.3, round to nearest)
    if s == 0 then signed f (sa && sb) 0
    else signed f (decide (s < 0)) (roundPack f s.natAbs e)

/-- Flip the sign (`fneg`, `dneg`); a NaN stays the NaN. -/
def neg (f : Fmt) (x : Nat) : Nat :=
  match decode f x with
  | .nan => f.nanBits
  | _ => if x ≥ f.signBit then x - f.signBit else x + f.signBit

def sub (f : Fmt) (x y : Nat) : Nat := add f x (neg f y)

def mul (f : Fmt) (x y : Nat) : Nat :=
  match decode f x, decode f y with
  | .nan, _ => f.nanBits
  | _, .nan => f.nanBits
  | .inf a, .inf b => signed f (a != b) f.infBits
  | .inf a, .fin sb mb _ => if mb == 0 then f.nanBits else signed f (a != sb) f.infBits
  | .fin sa ma _, .inf b => if ma == 0 then f.nanBits else signed f (sa != b) f.infBits
  | .fin sa ma ea, .fin sb mb eb => signed f (sa != sb) (roundPack f (ma * mb) (ea + eb))

def div (f : Fmt) (x y : Nat) : Nat :=
  match decode f x, decode f y with
  | .nan, _ => f.nanBits
  | _, .nan => f.nanBits
  | .inf _, .inf _ => f.nanBits
  | .inf a, .fin sb _ _ => signed f (a != sb) f.infBits
  | .fin sa _ _, .inf b => signed f (sa != b) 0
  | .fin sa ma ea, .fin sb mb eb =>
    if mb == 0 then (if ma == 0 then f.nanBits else signed f (sa != sb) f.infBits)
    else
      -- quotient with at least `mbits + 5` significant bits, plus a sticky bit for the remainder
      let k := 2 * f.mbits + 5
      let n := ma <<< k
      let sticky := if n % mb == 0 then 0 else 1
      signed f (sa != sb) (roundPack f (2 * (n / mb) + sticky) (ea - eb - (k : Int) - 1))

/-- `frem` / `drem`: the remainder of truncating division (C `fmod`), which is exact.
    JLS §15.17.3: NaN if the dividend is infinite or the divisor zero; the dividend itself
    if the divisor is infinite; the sign of a zero result is the sign of the dividend. -/
def rem (f : Fmt) (x y : Nat) : Nat :=
  match decode f x, decode f y with
  | .nan, _ => f.nanBits
  | _, .nan => f.nanBits
  | .inf _, _ => f.nanBits
  | .fin _ _ _, .inf _ => x
  | .fin sa ma ea, .fin _ mb eb =>
    if mb == 0 then f.nanBits
    else
      let e := min ea eb
      signed f sa (roundPack f ((ma <<< (ea - e).toNat) % (mb <<< (eb - e).toNat)) e)

/-- Order-preserving key of a non-NaN datum (sign-magnitude; `-0` and `+0` coincide). -/
def key (f : Fmt) (x : Nat) : Int :=
  if x ≥ f.signBit then -((x - f.signBit : Nat) : Int) else (x : Int)

def isNaN (f : Fmt) (x : Nat) : Bool :=
  match decode f x with
  | .nan => true
  | _ => false

/-- `fcmpl`/`fcmpg`/`dcmpl`/`dcmpg` (JVMS §6.5): `-1`, `0`, `1`; `unordered` if either is NaN. -/
def cmp (f : Fmt) (unordered : Int) (x y : Nat) : Int :=
  if isNaN f x || isNaN f y then unordered
  else if key f x < key f y then -1
  else if key f x == key f y then 0
  else 1

/-- Integer to float (`i2f`, `i2d`, `l2f`, `l2d`): round to nearest. -/
def ofInt (f : Fmt) (v : Int) : Nat :=
  signed f (decide (v < 0)) (roundPack f v.natAbs 0)

/-- Float to integer (`f2i`, `f2l`, `d2i`, `d2l`; JLS §5.1.3): NaN gives 0, otherwise round
    toward zero and saturate to the `bits`-bit signed range. -/
def toInt (f : Fmt) (bits : Nat) (x : Nat) : Int :=
  let lo : Int := -((2 ^ (bits - 1) : Nat) : Int)
  let hi : Int := ((2 ^ (bits - 1) - 1 : Nat) : Int)
  match decode f x with
  | .nan => 0
  | .inf neg => if neg then lo else hi
  | .fin neg m e =>
    let mag : Nat := if e ≥ 0 then m <<< e.toNat else m >>> (-e).toNat
    let v := sint neg mag
    if v < lo then lo else if v > hi then hi else v

/-- Change of format (`f2d` exact, `d2f` rounding). -/
def convert (src dst : Fmt) (x : Nat) : Nat :=
  match decode src x with
  | .nan => dst.nanBits
  | .inf neg => signed dst neg dst.infBits
  | .fin neg m e => signed dst neg (roundPack dst m e)

/-- The value with every NaN replaced by the canonical one. -/
def canon (f : Fmt) (x : Nat) : Nat := if isNaN f x then f.nanBits else x

end Fp

/-- Java `float`, as its IEEE 754 binary32 bit pattern. -/
abbrev F32 := BitVec 32
/-- Java `double`, as its IEEE 754 binary64 bit pattern. -/
abbrev F64 := BitVec 64

namespace F32
def add (a b : F32) : F32 := BitVec.ofNat 32 (Fp.add Fp.b32 a.toNat b.toNat)
def sub (a b : F32) : F32 := BitVec.ofNat 32 (Fp.sub Fp.b32 a.toNat b.toNat)
def mul (a b : F32) : F32 := BitVec.ofNat 32 (Fp.mul Fp.b32 a.toNat b.toNat)
def div (a b : F32) : F32 := BitVec.ofNat 32 (Fp.div Fp.b32 a.toNat b.toNat)
def rem (a b : F32) : F32 := BitVec.ofNat 32 (Fp.rem Fp.b32 a.toNat b.toNat)
def neg (a : F32) : F32 := BitVec.ofNat 32 (Fp.neg Fp.b32 a.toNat)
/-- `fcmpl`: NaN compares as `-1`. -/
def cmpl (a b : F32) : BitVec 32 := BitVec.ofInt 32 (Fp.cmp Fp.b32 (-1) a.toNat b.toNat)
/-- `fcmpg`: NaN compares as `1`. -/
def cmpg (a b : F32) : BitVec 32 := BitVec.ofInt 32 (Fp.cmp Fp.b32 1 a.toNat b.toNat)
def ofI32 (v : BitVec 32) : F32 := BitVec.ofNat 32 (Fp.ofInt Fp.b32 v.toInt)
def ofI64 (v : BitVec 64) : F32 := BitVec.ofNat 32 (Fp.ofInt Fp.b32 v.toInt)
def toI32 (a : F32) : BitVec 32 := BitVec.ofInt 32 (Fp.toInt Fp.b32 32 a.toNat)
def toI64 (a : F32) : BitVec 64 := BitVec.ofInt 64 (Fp.toInt Fp.b32 64 a.toNat)
def toF64 (a : F32) : BitVec 64 := BitVec.ofNat 64 (Fp.convert Fp.b32 Fp.b64 a.toNat)
def isNaN (a : F32) : Bool := Fp.isNaN Fp.b32 a.toNat
def canon (a : F32) : F32 := BitVec.ofNat 32 (Fp.canon Fp.b32 a.toNat)
end F32

namespace F64
def add (a b : F64) : F64 := BitVec.ofNat 64 (Fp.add Fp.b64 a.toNat b.toNat)
def sub (a b : F64) : F64 := BitVec.ofNat 64 (Fp.sub Fp.b64 a.toNat b.toNat)
def mul (a b : F64) : F64 := BitVec.ofNat 64 (Fp.mul Fp.b64 a.toNat b.toNat)
def div (a b : F64) : F64 := BitVec.ofNat 64 (Fp.div Fp.b64 a.toNat b.toNat)
def rem (a b : F64) : F64 := BitVec.ofNat 64 (Fp.rem Fp.b64 a.toNat b.toNat)
def neg (a : F64) : F64 := BitVec.ofNat 64 (Fp.neg Fp.b64 a.toNat)
/-- `dcmpl`: NaN compares as `-1`. -/
def cmpl (a b : F64) : BitVec 32 := BitVec.ofInt 32 (Fp.cmp Fp.b64 (-1) a.toNat b.toNat)
/-- `dcmpg`: NaN compares as `1`. -/
def cmpg (a b : F64) : BitVec 32 := BitVec.ofInt 32 (Fp.cmp Fp.b64 1 a.toNat b.toNat)
def ofI32 (v : BitVec 32) : F64 := BitVec.ofNat 64 (Fp.ofInt Fp.b64 v.toInt)
def ofI64 (v : BitVec 64) : F64 := BitVec.ofNat 64 (Fp.ofInt Fp.b64 v.toInt)
def toI32 (a : F64) : BitVec 32 := BitVec.ofInt 32 (Fp.toInt Fp.b64 32 a.toNat)
def toI64 (a : F64) : BitVec 64 := BitVec.ofInt 64 (Fp.toInt Fp.b64 64 a.toNat)
def toF32 (a : F64) : BitVec 32 := BitVec.ofNat 32 (Fp.convert Fp.b64 Fp.b32 a.toNat)
def isNaN (a : F64) : Bool := Fp.isNaN Fp.b64 a.toNat
def canon (a : F64) : F64 := BitVec.ofNat 64 (Fp.canon Fp.b64 a.toNat)
end F64

end JVM
