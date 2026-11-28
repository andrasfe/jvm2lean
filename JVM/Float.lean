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

/-- Integer square root: the largest `r` with `r * r ≤ n`, found bit by bit. -/
def isqrtFrom (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | i+1, r => if (r + 2 ^ i) * (r + 2 ^ i) ≤ n then isqrtFrom n i (r + 2 ^ i) else isqrtFrom n i r

def isqrt (n : Nat) : Nat := isqrtFrom n (Nat.log2 n / 2 + 1) 0

/-- Correctly rounded square root (IEEE 754 squareRoot; `Math.sqrt`). -/
def sqrt (f : Fmt) (x : Nat) : Nat :=
  match decode f x with
  | .nan => f.nanBits
  | .inf neg => if neg then f.nanBits else x
  | .fin neg m e =>
    if m == 0 then x
    else if neg then f.nanBits
    else
      -- scale by an even power of two so that the root has at least `mbits + 4` bits
      let k := 2 * (f.mbits + 3)
      let odd := e % 2 != 0
      let m2 := if odd then m <<< (k + 1) else m <<< k
      let e2 : Int := if odd then e - (k : Int) - 1 else e - (k : Int)
      let s := isqrt m2
      roundPack f (2 * s + (if s * s == m2 then 0 else 1)) (e2 / 2 - 1)

/-- Round to an integral value in the same format: `mode` 0 toward −∞ (`Math.floor`),
    1 toward +∞ (`Math.ceil`), otherwise to nearest with ties to even (`Math.rint`).
    A zero result keeps the sign of the argument. -/
def toIntegral (f : Fmt) (mode : Nat) (x : Nat) : Nat :=
  match decode f x with
  | .nan => f.nanBits
  | .inf _ => x
  | .fin neg m e =>
    if e ≥ 0 || m == 0 then x
    else
      let s := (-e).toNat
      let q := m >>> s
      let r := m % 2 ^ s
      if r == 0 then x
      else
        let up : Bool :=
          if mode == 0 then neg
          else if mode == 1 then !neg
          else r > 2 ^ (s - 1) || (r == 2 ^ (s - 1) && q % 2 == 1)
        signed f neg (roundPack f (if up then q + 1 else q) 0)

/-- `Math.round`: the closest integer, ties toward +∞ (that is, `floor(x + 1/2)`), saturated
    to the `bits`-bit signed range; NaN gives 0. -/
def roundHalfUp (f : Fmt) (bits : Nat) (x : Nat) : Int :=
  let lo : Int := -((2 ^ (bits - 1) : Nat) : Int)
  let hi : Int := ((2 ^ (bits - 1) - 1 : Nat) : Int)
  match decode f x with
  | .nan => 0
  | .inf neg => if neg then lo else hi
  | .fin neg m e =>
    let v : Int :=
      if e ≥ 0 then sint neg (m <<< e.toNat)
      else Int.fdiv (2 * sint neg m + ((2 ^ (-e).toNat : Nat) : Int)) ((2 ^ ((-e).toNat + 1) : Nat) : Int)
    if v < lo then lo else if v > hi then hi else v

/-- Fused multiply-add `x * y + z`, rounded once (IEEE 754 fusedMultiplyAdd; `Math.fma`). -/
def fma (f : Fmt) (x y z : Nat) : Nat :=
  match decode f x, decode f y, decode f z with
  | .nan, _, _ => f.nanBits
  | _, .nan, _ => f.nanBits
  | _, _, .nan => f.nanBits
  | .inf a, .inf b, .inf c => if (a != b) == c then z else f.nanBits
  | .inf a, .inf b, .fin _ _ _ => signed f (a != b) f.infBits
  | .inf a, .fin sb mb _, .inf c =>
    if mb == 0 then f.nanBits else if (a != sb) == c then z else f.nanBits
  | .inf a, .fin sb mb _, .fin _ _ _ => if mb == 0 then f.nanBits else signed f (a != sb) f.infBits
  | .fin sa ma _, .inf b, .inf c =>
    if ma == 0 then f.nanBits else if (sa != b) == c then z else f.nanBits
  | .fin sa ma _, .inf b, .fin _ _ _ => if ma == 0 then f.nanBits else signed f (sa != b) f.infBits
  | .fin _ _ _, .fin _ _ _, .inf _ => z
  | .fin sa ma ea, .fin sb mb eb, .fin sc mc ec =>
    let e := min (ea + eb) ec
    let s := sint (sa != sb) ((ma * mb) <<< (ea + eb - e).toNat) + sint sc (mc <<< (ec - e).toNat)
    if s == 0 then signed f (decide (ma * mb = 0) && decide (mc = 0) && (sa != sb) && sc) 0
    else signed f (decide (s < 0)) (roundPack f s.natAbs e)

/-- The non-negative integer a finite datum's magnitude is, if it is one. -/
def magInt? (m : Nat) (e : Int) : Option Nat :=
  if e ≥ 0 then some (m <<< e.toNat)
  else if m % 2 ^ (-e).toNat == 0 then some (m >>> (-e).toNat)
  else none

/-- The float that is exactly `n`, if there is one. -/
def exactNat? (f : Fmt) (n : Nat) : Option Nat :=
  let b := roundPack f n 0
  match decode f b with
  | .fin _ m e => if e ≥ 0 && m <<< e.toNat == n then some b else if e < 0 && m == n <<< (-e).toNat then some b else none
  | _ => none

/-- `Math.pow` in the cases whose result its Javadoc fixes exactly (the special cases, and
    integer arguments whose power is representable); `none` where the Javadoc only bounds
    the error ("within 1 ulp of the exact result"). -/
def pow? (f : Fmt) (x y : Nat) : Option Nat :=
  let one := f.bias * 2 ^ f.mbits
  match decode f x, decode f y with
  | _, .fin _ 0 _ => some one                                   -- second argument ±0
  | _, .nan => some f.nanBits
  | .nan, _ => if y == one then some x else some f.nanBits
  | .fin sa ma ea, .inf yneg =>
    -- |x| compared with 1
    if ma == 0 then some (if yneg then f.infBits else 0)
    else if x % f.signBit == one then some f.nanBits
    else if (x % f.signBit > one) != yneg then some f.infBits else some 0
  | .inf _, .inf yneg => some (if yneg then 0 else f.infBits)
  | .fin sa ma ea, .fin sb mb eb =>
    if y == one then some x
    else
      let yInt := magInt? mb eb
      let yOdd := match yInt with | some n => n % 2 == 1 | none => false
      if ma == 0 then
        -- ±0: a negative zero keeps its sign only for an odd integer exponent
        some (signed f (sa && yOdd) (if sb then f.infBits else 0))
      else
        match magInt? ma ea, yInt with
        | some xi, some n =>
          -- both arguments are integers
          if sb then
            -- x^(-n) = 1 / x^n is a float only if x is a power of two
            if xi == 2 ^ Nat.log2 xi && Nat.log2 xi * n ≤ (-f.emin).toNat then
              some (signed f (sa && yOdd) (roundPack f 1 (-((Nat.log2 xi * n : Nat) : Int))))
            else if xi == 1 then some (signed f (sa && yOdd) one)
            else none
          else if Nat.log2 xi * n > 2 ^ f.ebits then none
          else (exactNat? f (xi ^ n)).map fun b => signed f (sa && yOdd) b
        | _, none => if sa then some f.nanBits else none            -- negative base, non-integer exponent
        | _, _ => none
  | .inf xneg, .fin sb mb eb =>
    if y == one then some x
    else
      let yOdd := match magInt? mb eb with | some n => n % 2 == 1 | none => false
      some (signed f (xneg && yOdd) (if sb then 0 else f.infBits))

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
def sqrt (a : F32) : F32 := BitVec.ofNat 32 (Fp.sqrt Fp.b32 a.toNat)
def toIntegral (mode : Nat) (a : F32) : F32 := BitVec.ofNat 32 (Fp.toIntegral Fp.b32 mode a.toNat)
/-- `Math.round(float)`. -/
def round (a : F32) : BitVec 32 := BitVec.ofInt 32 (Fp.roundHalfUp Fp.b32 32 a.toNat)
def fma (a b c : F32) : F32 := BitVec.ofNat 32 (Fp.fma Fp.b32 a.toNat b.toNat c.toNat)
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
def sqrt (a : F64) : F64 := BitVec.ofNat 64 (Fp.sqrt Fp.b64 a.toNat)
def toIntegral (mode : Nat) (a : F64) : F64 := BitVec.ofNat 64 (Fp.toIntegral Fp.b64 mode a.toNat)
/-- `Math.round(double)`. -/
def round (a : F64) : BitVec 64 := BitVec.ofInt 64 (Fp.roundHalfUp Fp.b64 64 a.toNat)
def fma (a b c : F64) : F64 := BitVec.ofNat 64 (Fp.fma Fp.b64 a.toNat b.toNat c.toNat)
def pow? (a b : F64) : Option F64 := (Fp.pow? Fp.b64 a.toNat b.toNat).map (BitVec.ofNat 64)
def isNaN (a : F64) : Bool := Fp.isNaN Fp.b64 a.toNat
def canon (a : F64) : F64 := BitVec.ofNat 64 (Fp.canon Fp.b64 a.toNat)
end F64

end JVM
