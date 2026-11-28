/-
  JVM/Semantics.lean — executable semantics of the modelled instruction set.

  TRUSTED.  This is the definition every theorem ultimately refers to; it is
  validated against a real JVM by differential testing (random bytecode programs
  and the subject's own methods) and by mutation testing of this very file.

  Shape: `stepInstr` executes one instruction; `execFrom` iterates it with a
  step budget ("fuel") and handles calls.  `none` means the budget ran out.
-/
import JVM.Native

namespace JVM

/-! ### Exceptions raised by the JVM itself -/

inductive JExn where
  | arithmetic | nullPointer | arrayIndex | negativeArraySize
deriving DecidableEq, Repr

def JExn.cls : JExn → String
  | .arithmetic => "java/lang/ArithmeticException"
  | .nullPointer => "java/lang/NullPointerException"
  | .arrayIndex => "java/lang/ArrayIndexOutOfBoundsException"
  | .negativeArraySize => "java/lang/NegativeArraySizeException"

/-- The outcome "the JVM raised `e`" (uncaught). -/
def JExn.outcome (e : JExn) (h : Heap) : Outcome := .threw ⟨e.cls, .unspecified⟩ h

/-! ### Result of one instruction -/

inductive StepResult where
  /-- Continue in the same method. -/
  | next (fr : Frame) (h : Heap)
  /-- The method terminated. -/
  | done (o : Outcome)
  /-- Call method `m`; `fr` is the caller frame with the arguments popped and the pc advanced. -/
  | call (m : Nat) (args : List Value) (ret : RetTy) (fr : Frame) (h : Heap)

def StepResult.resume (r : StepResult) (kNext : Frame → Heap → Option Outcome)
    (kCall : Nat → List Value → RetTy → Frame → Heap → Option Outcome) : Option Outcome :=
  match r with
  | .next fr h => kNext fr h
  | .done o => some o
  | .call m args ret fr h => kCall m args ret fr h

/-! ### Helpers -/

/-- Advance to the next instruction with operand stack `st`. -/
def Frame.advance (fr : Frame) (st : List Value) : Frame :=
  { pc := fr.pc + 1, locals := fr.locals, stack := st }

/-- Jump to `t` with operand stack `st`. -/
def Frame.jump (fr : Frame) (t : Nat) (st : List Value) : Frame :=
  { pc := t, locals := fr.locals, stack := st }

def Value.isCat2 : Value → Bool
  | .long _ => true
  | .double _ => true
  | _ => false

/-- `-1`, `0` or `1` as `a` is less than, equal to or greater than `b` (signed): the `lcmp` instruction. -/
def lcmpVal (a b : I64) : I32 :=
  bif a.slt b then 4294967295#32 else bif decide (a = b) then 0#32 else 1#32

/-- Array index check: `0 ≤ i < n` for a signed `i`. -/
def inBounds (i : I32) (n : Nat) : Bool := !i.slt 0#32 && decide (i.toNat < n)

/-- Narrowing of an `int` to a component or return type (JVMS §6.5 `bastore`, `castore`,
    `sastore`, `ireturn`): truncation to the type; `boolean` keeps bit 0. -/
def storeNorm : ElemKind → I32 → I32
  | .bool, v => v &&& 1#32
  | .byte, v => (v.setWidth 8).signExtend 32
  | .char, v => (v.setWidth 16).setWidth 32
  | .short, v => (v.setWidth 16).signExtend 32
  | .int, v => v
  | .float, v => v

/-- Pop `n` call arguments (last argument on top). Returns them in declaration order. -/
def splitArgs : Nat → List Value → List Value → Option (List Value × List Value)
  | 0, st, acc => some (acc, st)
  | _+1, [], _ => none
  | n+1, v :: st, acc => splitArgs n st (v :: acc)

/-- Reference comparison for `if_acmp<cond>`. String constants are interned, so two
    `ldc` strings are the same object iff they have the same contents (JLS §3.10.5). -/
def refEq : Value → Value → Option Bool
  | .ref a, .ref b => some (decide (a = b))
  | .str a, .str b => some (decide (a = b))
  | .ref _, .str _ => some false
  | .str _, .ref _ => some false
  | _, _ => none

def isNull : Value → Option Bool
  | .ref r => some (decide (r = .null))
  | .str _ => some false
  | _ => none

namespace Heap

/-- Dereference `r` as an `int`-like array whose kind satisfies `ok`. -/
def withIArr {β : Type} (h : Heap) (r : Ref) (ok : ElemKind → Bool) (onNull onBad : β)
    (k : Nat → ElemKind → Array I32 → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.iarr kind data) => bif ok kind then k a kind data else onBad
    | _ => onBad

/-- Dereference `r` as a `long[]` (`dbl = false`) or a `double[]` (`dbl = true`). -/
def withLArr {β : Type} (h : Heap) (r : Ref) (dbl : Bool) (onNull onBad : β) (k : Nat → Array I64 → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.larr d data) => bif decide (d = dbl) then k a data else onBad
    | _ => onBad

/-- Length of the array `r` refers to. -/
def withArrLen {β : Type} (h : Heap) (r : Ref) (onNull onBad : β) (k : Nat → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.iarr _ data) => k data.size
    | some (.larr _ data) => k data.size
    | _ => onBad

/-- Dereference `r` as a not yet initialised exception object. -/
def withUninit {β : Type} (h : Heap) (r : Ref) (onBad : β) (k : Nat → String → β) : β :=
  match r with
  | .null => onBad
  | .addr a =>
    match h.get? a with
    | some (.uninit cls) => k a cls
    | _ => onBad

/-- Dereference `r` as an initialised exception object. -/
def withExn {β : Type} (h : Heap) (r : Ref) (onNull onBad : β) (k : Exn → β) : β :=
  match r with
  | .null => onNull
  | .addr a =>
    match h.get? a with
    | some (.exn cls msg) => k ⟨cls, msg⟩
    | _ => onBad

end Heap

def isIntKind : ElemKind → Bool
  | .int => true
  | _ => false
/-- `baload`/`bastore` operate on both `byte[]` and `boolean[]` (JVMS §6.5). -/
def isByteKind : ElemKind → Bool
  | .byte => true
  | .bool => true
  | _ => false
def isCharKind : ElemKind → Bool
  | .char => true
  | _ => false
def isShortKind : ElemKind → Bool
  | .short => true
  | _ => false
def isFloatKind : ElemKind → Bool
  | .float => true
  | _ => false

/-- `<t>aload` for `int`-like arrays. -/
def arrLoad (ok : ElemKind → Bool) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int i :: .ref r :: st =>
    h.withIArr r ok (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun _ _ data =>
      bif inBounds i data.size then .next (fr.advance (.int (data.getD i.toNat 0#32) :: st)) h
      else .done (JExn.arrayIndex.outcome h)
  | _ => .done .stuck

/-- `<t>astore` for `int`-like arrays. -/
def arrStore (ok : ElemKind → Bool) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int v :: .int i :: .ref r :: st =>
    h.withIArr r ok (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun a k data =>
      bif inBounds i data.size then
        .next (fr.advance st) (h.put a (.iarr k (data.setIfInBounds i.toNat (storeNorm k v))))
      else .done (JExn.arrayIndex.outcome h)
  | _ => .done .stuck

def ibin (f : I32 → I32 → I32) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int b :: .int a :: st => .next (fr.advance (.int (f a b) :: st)) h
  | _ => .done .stuck

def lbin (f : I64 → I64 → I64) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .long b :: .long a :: st => .next (fr.advance (.long (f a b) :: st)) h
  | _ => .done .stuck

/-- Long shifts take an `int` shift count. -/
def lshift (f : I64 → I32 → I64) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int b :: .long a :: st => .next (fr.advance (.long (f a b) :: st)) h
  | _ => .done .stuck

def iun (f : I32 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .int a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def lun (f : I64 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .long a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def fbin (f : F32 → F32 → F32) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .float b :: .float a :: st => .next (fr.advance (.float (f a b) :: st)) h
  | _ => .done .stuck

def dbin (f : F64 → F64 → F64) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .double b :: .double a :: st => .next (fr.advance (.double (f a b) :: st)) h
  | _ => .done .stuck

def fun_ (f : F32 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .float a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def dun (f : F64 → Value) (fr : Frame) (h : Heap) : StepResult :=
  match fr.stack with
  | .double a :: st => .next (fr.advance (f a :: st)) h
  | _ => .done .stuck

def stackOp (st : Option (List Value)) (fr : Frame) (h : Heap) : StepResult :=
  match st with
  | some st => .next (fr.advance st) h
  | none => .done .stuck

/-- Branch to `t` if `b`, else fall through; operand stack becomes `st`. -/
def branch (b : Bool) (t : Nat) (st : List Value) (fr : Frame) (h : Heap) : StepResult :=
  bif b then .next (fr.jump t st) h else .next (fr.advance st) h

def switchStep (v : I32) (st : List Value) (fr : Frame) (h : Heap) : List (I32 × Nat) → Nat → StepResult
  | [], d => .next (fr.jump d st) h
  | (c, t) :: rest, d => bif decide (v = c) then .next (fr.jump t st) h else switchStep v st fr h rest d

/-! ### One instruction -/

def stepInstr (i : Instr) (fr : Frame) (h : Heap) : StepResult :=
  match i with
  | .nop => .next (fr.advance fr.stack) h
  -- constants
  | .aconst_null => .next (fr.advance (.ref .null :: fr.stack)) h
  | .iconst v => .next (fr.advance (.int v :: fr.stack)) h
  | .lconst v => .next (fr.advance (.long v :: fr.stack)) h
  | .fconst v => .next (fr.advance (.float v :: fr.stack)) h
  | .dconst v => .next (fr.advance (.double v :: fr.stack)) h
  | .ldc_str s => .next (fr.advance (.str s :: fr.stack)) h
  -- locals
  | .iload n =>
    match getLocal fr.locals n with
    | .int v => .next (fr.advance (.int v :: fr.stack)) h
    | _ => .done .stuck
  | .lload n =>
    match getLocal fr.locals n with
    | .long v => .next (fr.advance (.long v :: fr.stack)) h
    | _ => .done .stuck
  | .fload n =>
    match getLocal fr.locals n with
    | .float v => .next (fr.advance (.float v :: fr.stack)) h
    | _ => .done .stuck
  | .dload n =>
    match getLocal fr.locals n with
    | .double v => .next (fr.advance (.double v :: fr.stack)) h
    | _ => .done .stuck
  | .aload n =>
    match getLocal fr.locals n with
    | .ref r => .next (fr.advance (.ref r :: fr.stack)) h
    | .str s => .next (fr.advance (.str s :: fr.stack)) h
    | _ => .done .stuck
  | .istore n =>
    match fr.stack with
    | .int v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.int v), stack := st } h
    | _ => .done .stuck
  | .lstore n =>
    match fr.stack with
    | .long v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.long v), stack := st } h
    | _ => .done .stuck
  | .fstore n =>
    match fr.stack with
    | .float v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.float v), stack := st } h
    | _ => .done .stuck
  | .dstore n =>
    match fr.stack with
    | .double v :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.double v), stack := st } h
    | _ => .done .stuck
  | .astore n =>
    match fr.stack with
    | .ref r :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.ref r), stack := st } h
    | .str s :: st => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.str s), stack := st } h
    | _ => .done .stuck
  | .iinc n c =>
    match getLocal fr.locals n with
    | .int v => .next { pc := fr.pc + 1, locals := setLocal fr.locals n (.int (v + c)), stack := fr.stack } h
    | _ => .done .stuck
  -- operand stack (JVMS forms depend on the computational category)
  | .pop =>
    stackOp (match fr.stack with
      | v :: st => bif v.isCat2 then none else some st
      | _ => none) fr h
  | .pop2 =>
    stackOp (match fr.stack with
      | v1 :: st =>
        bif v1.isCat2 then some st else
        match st with
        | v2 :: st' => bif v2.isCat2 then none else some st'
        | _ => none
      | _ => none) fr h
  | .dup =>
    stackOp (match fr.stack with
      | v :: st => bif v.isCat2 then none else some (v :: v :: st)
      | _ => none) fr h
  | .dup_x1 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st => bif v1.isCat2 || v2.isCat2 then none else some (v1 :: v2 :: v1 :: st)
      | _ => none) fr h
  | .dup_x2 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st =>
        bif v1.isCat2 then none else
        bif v2.isCat2 then some (v1 :: v2 :: v1 :: st) else
        match st with
        | v3 :: st' => bif v3.isCat2 then none else some (v1 :: v2 :: v3 :: v1 :: st')
        | _ => none
      | _ => none) fr h
  | .dup2 =>
    stackOp (match fr.stack with
      | v1 :: st =>
        bif v1.isCat2 then some (v1 :: v1 :: st) else
        match st with
        | v2 :: st' => bif v2.isCat2 then none else some (v1 :: v2 :: v1 :: v2 :: st')
        | _ => none
      | _ => none) fr h
  | .dup2_x1 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st =>
        bif v1.isCat2 then (bif v2.isCat2 then none else some (v1 :: v2 :: v1 :: st)) else
        bif v2.isCat2 then none else
        match st with
        | v3 :: st' => bif v3.isCat2 then none else some (v1 :: v2 :: v3 :: v1 :: v2 :: st')
        | _ => none
      | _ => none) fr h
  | .dup2_x2 =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st =>
        bif v1.isCat2 then
          (bif v2.isCat2 then some (v1 :: v2 :: v1 :: st) else
           match st with
           | v3 :: st' => bif v3.isCat2 then none else some (v1 :: v2 :: v3 :: v1 :: st')
           | _ => none)
        else bif v2.isCat2 then none else
          match st with
          | v3 :: st' =>
            bif v3.isCat2 then some (v1 :: v2 :: v3 :: v1 :: v2 :: st') else
            match st' with
            | v4 :: st'' => bif v4.isCat2 then none else some (v1 :: v2 :: v3 :: v4 :: v1 :: v2 :: st'')
            | _ => none
          | _ => none
      | _ => none) fr h
  | .swap =>
    stackOp (match fr.stack with
      | v1 :: v2 :: st => bif v1.isCat2 || v2.isCat2 then none else some (v2 :: v1 :: st)
      | _ => none) fr h
  -- int arithmetic (JLS §15.17-15.22: two's complement, wrapping)
  | .iadd => ibin (fun a b => a + b) fr h
  | .isub => ibin (fun a b => a - b) fr h
  | .imul => ibin (fun a b => a * b) fr h
  | .idiv =>
    match fr.stack with
    | .int b :: .int a :: st =>
      bif decide (b = 0#32) then .done (JExn.arithmetic.outcome h)
      else .next (fr.advance (.int (a.sdiv b) :: st)) h
    | _ => .done .stuck
  | .irem =>
    match fr.stack with
    | .int b :: .int a :: st =>
      bif decide (b = 0#32) then .done (JExn.arithmetic.outcome h)
      else .next (fr.advance (.int (a.srem b) :: st)) h
    | _ => .done .stuck
  | .ineg => iun (fun a => .int (-a)) fr h
  | .ishl => ibin (fun a b => a <<< (b &&& 31#32)) fr h
  | .ishr => ibin (fun a b => a.sshiftRight (b &&& 31#32).toNat) fr h
  | .iushr => ibin (fun a b => a >>> (b &&& 31#32)) fr h
  | .iand => ibin (fun a b => a &&& b) fr h
  | .ior => ibin (fun a b => a ||| b) fr h
  | .ixor => ibin (fun a b => a ^^^ b) fr h
  -- long arithmetic
  | .ladd => lbin (fun a b => a + b) fr h
  | .lsub => lbin (fun a b => a - b) fr h
  | .lmul => lbin (fun a b => a * b) fr h
  | .ldiv =>
    match fr.stack with
    | .long b :: .long a :: st =>
      bif decide (b = 0#64) then .done (JExn.arithmetic.outcome h)
      else .next (fr.advance (.long (a.sdiv b) :: st)) h
    | _ => .done .stuck
  | .lrem =>
    match fr.stack with
    | .long b :: .long a :: st =>
      bif decide (b = 0#64) then .done (JExn.arithmetic.outcome h)
      else .next (fr.advance (.long (a.srem b) :: st)) h
    | _ => .done .stuck
  | .lneg => lun (fun a => .long (-a)) fr h
  | .lshl => lshift (fun a b => a <<< (b &&& 63#32)) fr h
  | .lshr => lshift (fun a b => a.sshiftRight (b &&& 63#32).toNat) fr h
  | .lushr => lshift (fun a b => a >>> (b &&& 63#32)) fr h
  | .land => lbin (fun a b => a &&& b) fr h
  | .lor => lbin (fun a b => a ||| b) fr h
  | .lxor => lbin (fun a b => a ^^^ b) fr h
  -- float and double arithmetic (IEEE 754, round to nearest; never throws)
  | .fadd => fbin F32.add fr h
  | .fsub => fbin F32.sub fr h
  | .fmul => fbin F32.mul fr h
  | .fdiv => fbin F32.div fr h
  | .frem => fbin F32.rem fr h
  | .fneg => fun_ (fun a => .float (F32.neg a)) fr h
  | .dadd => dbin F64.add fr h
  | .dsub => dbin F64.sub fr h
  | .dmul => dbin F64.mul fr h
  | .ddiv => dbin F64.div fr h
  | .drem => dbin F64.rem fr h
  | .dneg => dun (fun a => .double (F64.neg a)) fr h
  -- conversions
  | .i2f => iun (fun a => .float (F32.ofI32 a)) fr h
  | .i2d => iun (fun a => .double (F64.ofI32 a)) fr h
  | .l2f => lun (fun a => .float (F32.ofI64 a)) fr h
  | .l2d => lun (fun a => .double (F64.ofI64 a)) fr h
  | .f2i => fun_ (fun a => .int (F32.toI32 a)) fr h
  | .f2l => fun_ (fun a => .long (F32.toI64 a)) fr h
  | .f2d => fun_ (fun a => .double (F32.toF64 a)) fr h
  | .d2i => dun (fun a => .int (F64.toI32 a)) fr h
  | .d2l => dun (fun a => .long (F64.toI64 a)) fr h
  | .d2f => dun (fun a => .float (F64.toF32 a)) fr h
  | .fcmpl =>
    match fr.stack with
    | .float b :: .float a :: st => .next (fr.advance (.int (F32.cmpl a b) :: st)) h
    | _ => .done .stuck
  | .fcmpg =>
    match fr.stack with
    | .float b :: .float a :: st => .next (fr.advance (.int (F32.cmpg a b) :: st)) h
    | _ => .done .stuck
  | .dcmpl =>
    match fr.stack with
    | .double b :: .double a :: st => .next (fr.advance (.int (F64.cmpl a b) :: st)) h
    | _ => .done .stuck
  | .dcmpg =>
    match fr.stack with
    | .double b :: .double a :: st => .next (fr.advance (.int (F64.cmpg a b) :: st)) h
    | _ => .done .stuck
  | .i2l => iun (fun a => .long (a.signExtend 64)) fr h
  | .l2i => lun (fun a => .int (a.setWidth 32)) fr h
  | .i2b => iun (fun a => .int ((a.setWidth 8).signExtend 32)) fr h
  | .i2c => iun (fun a => .int ((a.setWidth 16).setWidth 32)) fr h
  | .i2s => iun (fun a => .int ((a.setWidth 16).signExtend 32)) fr h
  | .lcmp =>
    match fr.stack with
    | .long b :: .long a :: st => .next (fr.advance (.int (lcmpVal a b) :: st)) h
    | _ => .done .stuck
  -- control flow
  | .if_ c t =>
    match fr.stack with
    | .int a :: st => branch (c.eval a 0#32) t st fr h
    | _ => .done .stuck
  | .if_icmp c t =>
    match fr.stack with
    | .int b :: .int a :: st => branch (c.eval a b) t st fr h
    | _ => .done .stuck
  | .if_acmp eq t =>
    match fr.stack with
    | b :: a :: st =>
      match refEq a b with
      | some e => branch (bif eq then e else !e) t st fr h
      | none => .done .stuck
    | _ => .done .stuck
  | .ifnull t =>
    match fr.stack with
    | a :: st =>
      match isNull a with
      | some e => branch e t st fr h
      | none => .done .stuck
    | _ => .done .stuck
  | .ifnonnull t =>
    match fr.stack with
    | a :: st =>
      match isNull a with
      | some e => branch (!e) t st fr h
      | none => .done .stuck
    | _ => .done .stuck
  | .goto t => .next (fr.jump t fr.stack) h
  | .tableswitch cases d =>
    match fr.stack with
    | .int v :: st => switchStep v st fr h cases d
    | _ => .done .stuck
  | .lookupswitch cases d =>
    match fr.stack with
    | .int v :: st => switchStep v st fr h cases d
    | _ => .done .stuck
  -- returns
  | .ireturn k =>
    -- JVMS §6.5 ireturn: a method declared to return boolean, byte, char or short
    -- returns the value narrowed to that type
    match fr.stack with
    | .int v :: _ => .done (.returned (some (.int (storeNorm k v))) h)
    | _ => .done .stuck
  | .lreturn =>
    match fr.stack with
    | .long v :: _ => .done (.returned (some (.long v)) h)
    | _ => .done .stuck
  | .freturn =>
    match fr.stack with
    | .float v :: _ => .done (.returned (some (.float v)) h)
    | _ => .done .stuck
  | .dreturn =>
    match fr.stack with
    | .double v :: _ => .done (.returned (some (.double v)) h)
    | _ => .done .stuck
  | .areturn =>
    match fr.stack with
    | .ref r :: _ => .done (.returned (some (.ref r)) h)
    | .str s :: _ => .done (.returned (some (.str s)) h)
    | _ => .done .stuck
  | .return_ => .done (.returned none h)
  -- calls
  | .invokestatic m nargs ret =>
    match splitArgs nargs fr.stack [] with
    | some (args, st) => .call m args ret (fr.advance st) h
    | none => .done .stuck
  -- arrays
  | .newarray k =>
    match fr.stack with
    | .int n :: st =>
      bif n.slt 0#32 then .done (JExn.negativeArraySize.outcome h)
      else .next (fr.advance (.ref (.addr h.size) :: st)) (h.alloc (.iarr k (Array.replicate n.toNat 0#32)))
    | _ => .done .stuck
  | .newarray_long =>
    match fr.stack with
    | .int n :: st =>
      bif n.slt 0#32 then .done (JExn.negativeArraySize.outcome h)
      else .next (fr.advance (.ref (.addr h.size) :: st)) (h.alloc (.larr false (Array.replicate n.toNat 0#64)))
    | _ => .done .stuck
  | .newarray_double =>
    match fr.stack with
    | .int n :: st =>
      bif n.slt 0#32 then .done (JExn.negativeArraySize.outcome h)
      else .next (fr.advance (.ref (.addr h.size) :: st)) (h.alloc (.larr true (Array.replicate n.toNat 0#64)))
    | _ => .done .stuck
  | .arraylength =>
    match fr.stack with
    | .ref r :: st =>
      h.withArrLen r (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun n =>
        .next (fr.advance (.int (BitVec.ofNat 32 n) :: st)) h
    | _ => .done .stuck
  | .iaload => arrLoad isIntKind fr h
  | .baload => arrLoad isByteKind fr h
  | .caload => arrLoad isCharKind fr h
  | .saload => arrLoad isShortKind fr h
  | .laload =>
    match fr.stack with
    | .int i :: .ref r :: st =>
      h.withLArr r false (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun _ data =>
        bif inBounds i data.size then .next (fr.advance (.long (data.getD i.toNat 0#64) :: st)) h
        else .done (JExn.arrayIndex.outcome h)
    | _ => .done .stuck
  | .daload =>
    match fr.stack with
    | .int i :: .ref r :: st =>
      h.withLArr r true (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun _ data =>
        bif inBounds i data.size then .next (fr.advance (.double (data.getD i.toNat 0#64) :: st)) h
        else .done (JExn.arrayIndex.outcome h)
    | _ => .done .stuck
  | .faload =>
    match fr.stack with
    | .int i :: .ref r :: st =>
      h.withIArr r isFloatKind (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun _ _ data =>
        bif inBounds i data.size then .next (fr.advance (.float (data.getD i.toNat 0#32) :: st)) h
        else .done (JExn.arrayIndex.outcome h)
    | _ => .done .stuck
  | .iastore => arrStore isIntKind fr h
  | .bastore => arrStore isByteKind fr h
  | .castore => arrStore isCharKind fr h
  | .sastore => arrStore isShortKind fr h
  | .lastore =>
    match fr.stack with
    | .long v :: .int i :: .ref r :: st =>
      h.withLArr r false (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun a data =>
        bif inBounds i data.size then
          .next (fr.advance st) (h.put a (.larr false (data.setIfInBounds i.toNat v)))
        else .done (JExn.arrayIndex.outcome h)
    | _ => .done .stuck
  | .dastore =>
    match fr.stack with
    | .double v :: .int i :: .ref r :: st =>
      h.withLArr r true (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun a data =>
        bif inBounds i data.size then
          .next (fr.advance st) (h.put a (.larr true (data.setIfInBounds i.toNat v)))
        else .done (JExn.arrayIndex.outcome h)
    | _ => .done .stuck
  | .fastore =>
    match fr.stack with
    | .float v :: .int i :: .ref r :: st =>
      h.withIArr r isFloatKind (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun a k data =>
        bif inBounds i data.size then
          .next (fr.advance st) (h.put a (.iarr k (data.setIfInBounds i.toNat v)))
        else .done (JExn.arrayIndex.outcome h)
    | _ => .done .stuck
  -- exception objects of the modelled JDK classes
  | .new_exn cls => .next (fr.advance (.ref (.addr h.size) :: fr.stack)) (h.alloc (.uninit cls))
  | .init_exn false =>
    match fr.stack with
    | .ref r :: st =>
      h.withUninit r (.done .stuck) fun a cls => .next (fr.advance st) (h.put a (.exn cls .none))
    | _ => .done .stuck
  | .init_exn true =>
    match fr.stack with
    | .str s :: .ref r :: st =>
      h.withUninit r (.done .stuck) fun a cls => .next (fr.advance st) (h.put a (.exn cls (.some s)))
    | .ref .null :: .ref r :: st =>
      h.withUninit r (.done .stuck) fun a cls => .next (fr.advance st) (h.put a (.exn cls .none))
    | _ => .done .stuck
  | .athrow =>
    match fr.stack with
    | .ref r :: _ =>
      h.withExn r (.done (JExn.nullPointer.outcome h)) (.done .stuck) fun e => .done (.threw e h)
    | _ => .done .stuck
  | .unsupported what => .done (.unsupported what)

/-! ### Calls -/

/-- The Lean type carrying a return value of kind `t`. -/
@[reducible] def RetTy.Carrier : RetTy → Type
  | .void => Unit
  | .int => I32
  | .long => I64
  | .float => F32
  | .double => F64
  | .ref => Ref

/-- Check a returned value against the call site's return kind. -/
def RetTy.proj : (t : RetTy) → Option Value → Option t.Carrier
  | .void, none => some ()
  | .int, some (.int v) => some v
  | .long, some (.long v) => some v
  | .float, some (.float v) => some v
  | .double, some (.double v) => some v
  | .ref, some (.ref r) => some r
  | _, _ => none

/-- Push a return value onto the caller's operand stack. -/
def RetTy.pushTo : (t : RetTy) → t.Carrier → List Value → List Value
  | .void, _, st => st
  | .int, v, st => .int v :: st
  | .long, v, st => .long v :: st
  | .float, v, st => .float v :: st
  | .double, v, st => .double v :: st
  | .ref, r, st => .ref r :: st

/-- Lay out arguments in the local variable array: a `long` or `double` takes two slots;
    the rest up to `maxLocals` is unassigned. -/
def mkLocals : Nat → List Value → List Value
  | 0, _ => []
  | n+1, [] => .top :: mkLocals n []
  | n+2, .long v :: vs => .long v :: .top :: mkLocals n vs
  | n+2, .double v :: vs => .double v :: .top :: mkLocals n vs
  | n+1, v :: vs => v :: mkLocals n vs

/-- The caller frame after the callee returned `x`. -/
def Frame.pushRet (fr : Frame) (ret : RetTy) (x : ret.Carrier) : Frame :=
  { pc := fr.pc, locals := fr.locals, stack := ret.pushTo x fr.stack }

def entryFrame (m : Method) (args : List Value) : Frame :=
  { pc := 0, locals := mkLocals m.maxLocals args, stack := [] }

/-- Continue after a call: only a normal return resumes the caller. An exception
    propagates (methods with exception handlers are never transcribed as callers
    of throwing code: see the transcriber), and so do `unsupported`/`stuck`. -/
def callThen (r : Option Outcome) (k : Option Value → Heap → Option Outcome) : Option Outcome :=
  match r with
  | none => none
  | some (.returned rv h) => k rv h
  | some o => some o

def retK (ret : RetTy) (k : ret.Carrier → Heap → Option Outcome) (rv : Option Value) (h : Heap) :
    Option Outcome :=
  match ret.proj rv with
  | some x => k x h
  | none => some .stuck

/-! ### Execution -/

/-- Run `code` from frame `fr` with at most `n` nested steps.
    `none`: budget exhausted (says nothing about termination). -/
def execFrom (P : Program) : Nat → Array Instr → Frame → Heap → Option Outcome
  | 0, _, _, _ => none
  | n+1, code, fr, h =>
    match code[fr.pc]? with
    | none => some .stuck
    | some i =>
      (stepInstr i fr h).resume (execFrom P n code) fun g args ret fr' h' =>
        callThen
          (match P g with
            | none => some .stuck
            | some gm =>
              bif gm.native then some (nativeCall gm.name args h')
              else execFrom P n gm.code (entryFrame gm args) h')
          (retK ret fun x h'' => execFrom P n code (fr'.pushRet ret x) h'')

/-- Invoke method `g` on `args` in heap `h` with budget `n`. -/
def invoke (P : Program) (n : Nat) (g : Nat) (args : List Value) (h : Heap) : Option Outcome :=
  match P g with
  | none => some .stuck
  | some gm =>
    bif gm.native then some (nativeCall gm.name args h)
    else execFrom P n gm.code (entryFrame gm args) h

/-- `Calls P g args h o`: invoking method `g` on `args` in heap `h` terminates with outcome `o`. -/
def Calls (P : Program) (g : Nat) (args : List Value) (h : Heap) (o : Outcome) : Prop :=
  ∃ n, invoke P n g args h = some o

/-- Running `code` from `fr` in heap `h` terminates with outcome `o`. -/
def Terminates (P : Program) (code : Array Instr) (fr : Frame) (h : Heap) (o : Outcome) : Prop :=
  ∃ n, execFrom P n code fr h = some o

end JVM
