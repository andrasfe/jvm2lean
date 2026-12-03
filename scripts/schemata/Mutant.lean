/-!
# Mutant schemata (not part of the model)

`scripts/schemata.py` copies the model, puts every mutant it can into the copy at once — each
behind a switch — and adds this file to it.  The interpreter built from the copy runs the
model (no switch on), records which switches a run comes by, or runs with one switch on: a
mutant, without building an interpreter for it.  The kernel sees every switch off
(`mutantIs n = false`), so the copy's definitions are the model's.
-/

/-- The switch that is on (0: none).  `JVMRUN_MUTANT=<n>`: from the very start — also where the
    program computes a constant before `main` runs. -/
initialize mutActive : IO.Ref Nat ← do IO.mkRef (((← IO.getEnv "JVMRUN_MUTANT").getD "0").toNat!)
/-- Are the switches a run comes by recorded?  (From the start, when the switches of the
    start-up or of the cases are asked for.) -/
initialize mutRecord : IO.Ref Bool ← do
  IO.mkRef ((← IO.getEnv "JVMRUN_MUTBOOT").isSome || (← IO.getEnv "JVMRUN_MUTCOVER").isSome)
/-- The switches a run came by (a byte per switch; `JVMRUN_MUTSITES`: how many there are). -/
initialize mutHits : IO.Ref ByteArray ← do
  IO.mkRef (ByteArray.mk (Array.replicate (((← IO.getEnv "JVMRUN_MUTSITES").getD "0").toNat! + 1) 0))

@[never_extract, noinline] unsafe def mutantIsImpl (n : Nat) : Bool :=
  match unsafeBaseIO (do
    let a ← mutActive.get
    if a != 0 then return a == n
    if (← mutRecord.get) then mutHits.modify fun b => if n < b.size then b.set! n 1 else b
    return false) with
  | b => b

/-- Is mutant `n` switched on? -/
@[implemented_by mutantIsImpl] def mutantIs (_ : Nat) : Bool := false

/-- `mutC% n a b`: `a`, or — as mutant `n` — `b`; one of them is evaluated. -/
syntax "mutC% " num ppSpace term:max ppSpace term:max : term
macro_rules | `(mutC% $n $a $b) => `(match mutantIs $n with | true => $b | false => $a)

@[inline] def mutNotF (n : Nat) (c : Bool) : Bool := match mutantIs n with | true => !c | false => c

/-- `mutNot% n c`: the condition `c`, or — as mutant `n` — its negation. -/
syntax "mutNot% " num ppSpace term:max : term
macro_rules | `(mutNot% $n $c) => `(mutNotF $n $c)

/-- A negation that mutant `n` drops. -/
@[inline] def mutDropNot (n : Nat) (c : Bool) : Bool := match mutantIs n with | true => c | false => !c
syntax:max "!⟪" num "⟫" term:40 : term
macro_rules | `(!⟪$n⟫ $c) => `(mutDropNot $n $c)

/-- `decide p`, which mutant `n` negates. -/
@[inline] def mutDecideNot (n : Nat) (p : Prop) [Decidable p] : Bool :=
  match mutantIs n with | true => !decide p | false => decide p

/-! Operators with two operands of one type, and the operator a mutant puts in their place. -/

@[inline] def mutOp2 {α : Type u} {β : Type v} (n : Nat) (f g : α → α → β) (a b : α) : β :=
  match mutantIs n with | true => g a b | false => f a b

@[inline] def mutShift {α : Type u} {β : Type v} (n : Nat) (f g : α → β → α) (a : α) (b : β) : α :=
  match mutantIs n with | true => g a b | false => f a b

@[inline] def mutAndOr (n : Nat) (a : Bool) (b : Unit → Bool) : Bool :=
  match mutantIs n with | true => (a || b ()) | false => (a && b ())
@[inline] def mutOrAnd (n : Nat) (a : Bool) (b : Unit → Bool) : Bool :=
  match mutantIs n with | true => (a && b ()) | false => (a || b ())

def mutLtLe {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) : Prop := if mutantIs n then a ≤ b else a < b
def mutLeLt {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) : Prop := if mutantIs n then a < b else a ≤ b
def mutGtGe {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) : Prop := if mutantIs n then a ≥ b else a > b
def mutGeGt {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) : Prop := if mutantIs n then a > b else a ≥ b
instance {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) [Decidable (a < b)] [Decidable (a ≤ b)] : Decidable (mutLtLe n a b) := by
  unfold mutLtLe; split <;> infer_instance
instance {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) [Decidable (a < b)] [Decidable (a ≤ b)] : Decidable (mutLeLt n a b) := by
  unfold mutLeLt; split <;> infer_instance
instance {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) [Decidable (a > b)] [Decidable (a ≥ b)] : Decidable (mutGtGe n a b) := by
  unfold mutGtGe; split <;> infer_instance
instance {α : Type u} [LT α] [LE α] (n : Nat) (a b : α) [Decidable (a > b)] [Decidable (a ≥ b)] : Decidable (mutGeGt n a b) := by
  unfold mutGeGt; split <;> infer_instance

syntax:65 term:65 " +⟪" num "⟫- " term:66 : term
macro_rules | `($a +⟪$n⟫- $b) => `(mutOp2 $n (· + ·) (· - ·) $a $b)
syntax:65 term:65 " -⟪" num "⟫+ " term:66 : term
macro_rules | `($a -⟪$n⟫+ $b) => `(mutOp2 $n (· - ·) (· + ·) $a $b)
syntax:70 term:70 " *⟪" num "⟫+ " term:71 : term
macro_rules | `($a *⟪$n⟫+ $b) => `(mutOp2 $n (· * ·) (· + ·) $a $b)
syntax:70 term:70 " /⟪" num "⟫* " term:71 : term
macro_rules | `($a /⟪$n⟫* $b) => `(mutOp2 $n (· / ·) (· * ·) $a $b)
syntax:70 term:70 " %⟪" num "⟫/ " term:71 : term
macro_rules | `($a %⟪$n⟫/ $b) => `(mutOp2 $n (· % ·) (· / ·) $a $b)
syntax:60 term:60 " &&&⟪" num "⟫||| " term:61 : term
macro_rules | `($a &&&⟪$n⟫||| $b) => `(mutOp2 $n (· &&& ·) (· ||| ·) $a $b)
syntax:55 term:55 " |||⟪" num "⟫&&& " term:56 : term
macro_rules | `($a |||⟪$n⟫&&& $b) => `(mutOp2 $n (· ||| ·) (· &&& ·) $a $b)
syntax:58 term:58 " ^^^⟪" num "⟫&&& " term:59 : term
macro_rules | `($a ^^^⟪$n⟫&&& $b) => `(mutOp2 $n (· ^^^ ·) (· &&& ·) $a $b)
syntax:75 term:75 " <<<⟪" num "⟫>>> " term:76 : term
macro_rules | `($a <<<⟪$n⟫>>> $b) => `(mutShift $n (· <<< ·) (· >>> ·) $a $b)
syntax:75 term:75 " >>>⟪" num "⟫<<< " term:76 : term
macro_rules | `($a >>>⟪$n⟫<<< $b) => `(mutShift $n (· >>> ·) (· <<< ·) $a $b)
syntax:50 term:51 " ==⟪" num "⟫!= " term:51 : term
macro_rules | `($a ==⟪$n⟫!= $b) => `(mutOp2 $n (· == ·) (· != ·) $a $b)
syntax:50 term:51 " !=⟪" num "⟫== " term:51 : term
macro_rules | `($a !=⟪$n⟫== $b) => `(mutOp2 $n (· != ·) (· == ·) $a $b)
syntax:50 term:51 " <⟪" num "⟫≤ " term:51 : term
macro_rules | `($a <⟪$n⟫≤ $b) => `(mutLtLe $n $a $b)
syntax:50 term:51 " ≤⟪" num "⟫< " term:51 : term
macro_rules | `($a ≤⟪$n⟫< $b) => `(mutLeLt $n $a $b)
syntax:50 term:51 " >⟪" num "⟫≥ " term:51 : term
macro_rules | `($a >⟪$n⟫≥ $b) => `(mutGtGe $n $a $b)
syntax:50 term:51 " ≥⟪" num "⟫> " term:51 : term
macro_rules | `($a ≥⟪$n⟫> $b) => `(mutGeGt $n $a $b)
syntax:35 term:35 " &&⟪" num "⟫|| " term:36 : term
macro_rules | `($a &&⟪$n⟫|| $b) => `(mutAndOr $n $a (fun _ => $b))
syntax:30 term:30 " ||⟪" num "⟫&& " term:31 : term
macro_rules | `($a ||⟪$n⟫&& $b) => `(mutOrAnd $n $a (fun _ => $b))

/-- A method of a bit vector with one more argument (`x.slt y`), and those that mutants call
    in its place.  Not inlined, and the mutants are asked about one by one with `x` and `y` in
    hand: a search of the list of mutants — a constant — with a function is something the
    compiler computes once, before the program runs and with no switch on, and the mutants
    were then never switched on while cases ran. -/
@[noinline] def BitVec.mutM {w : Nat} {γ : Type u} {β : Type v} (x : BitVec w) (alts : List (Nat × (BitVec w → γ → β)))
    (f : BitVec w → γ → β) (y : γ) : β :=
  match alts with
  | [] => f x y
  | p :: rest => match mutantIs p.1 with | true => p.2 x y | false => BitVec.mutM x rest f y

/-- `x.signExtend v`, or — as mutant `n` — `x.setWidth v`; and the other way round. -/
@[inline] def BitVec.mutSignZero {w : Nat} (x : BitVec w) (n : Nat) (v : Nat) : BitVec v :=
  match mutantIs n with | true => x.setWidth v | false => x.signExtend v
@[inline] def BitVec.mutZeroSign {w : Nat} (x : BitVec w) (n : Nat) (v : Nat) : BitVec v :=
  match mutantIs n with | true => x.signExtend v | false => x.setWidth v
