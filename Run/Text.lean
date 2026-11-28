/-
  Run/Text.lean — text format for programs and test cases, read by the differential tester.

  NOT part of the proof chain.  It lets the *same* `JVM.execFrom` that the theorems are
  about be executed on (a) randomly generated programs and (b) the transcribed subject
  methods, without recompiling Lean.  The format is written by `tools/` (Java).
-/
import JVM.Semantics

namespace JVM.Text

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Hex of the UTF-8 encoding. The empty string is written as `-`. -/
def hex (s : String) : String :=
  if s.isEmpty then "-" else
  s.toUTF8.foldl (fun acc b => (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) ""

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def unhex (s : String) : Option String :=
  if s == "-" then some "" else
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | [_], _ => none
    | a :: b :: rest, acc => do
      let x ← hexVal a
      let y ← hexVal b
      go rest (acc.push (UInt8.ofNat (x * 16 + y)))
  do
    let bytes ← go s.toList ByteArray.empty
    String.fromUTF8? bytes

def parseCond : String → Option Cond
  | "eq" => some .eq | "ne" => some .ne | "lt" => some .lt
  | "ge" => some .ge | "gt" => some .gt | "le" => some .le
  | _ => none

def parseKind : String → Option ElemKind
  | "bool" => some .bool | "byte" => some .byte | "char" => some .char
  | "short" => some .short | "int" => some .int | "float" => some .float
  | _ => none

def kindName : ElemKind → String
  | .bool => "bool" | .byte => "byte" | .char => "char" | .short => "short" | .int => "int"
  | .float => "float"

def parseRet : String → Option RetTy
  | "V" => some .void | "I" => some .int | "J" => some .long | "A" => some .ref
  | "F" => some .float | "D" => some .double
  | _ => none

def i32? (s : String) : Option I32 := s.toInt?.map (BitVec.ofInt 32)
def i64? (s : String) : Option I64 := s.toInt?.map (BitVec.ofInt 64)

def parseCases (toks : List String) : Option (List (I32 × Nat)) :=
  toks.mapM fun t =>
    match t.splitOn ":" with
    | [k, tgt] => do
      let k ← i32? k
      let tgt ← tgt.toNat?
      pure (k, tgt)
    | _ => none

def parseInstr (toks : List String) : Option Instr :=
  match toks with
  | ["nop"] => some .nop
  | ["aconst_null"] => some .aconst_null
  | ["iconst", v] => (i32? v).map .iconst
  | ["lconst", v] => (i64? v).map .lconst
  | ["fconst", v] => (i32? v).map .fconst
  | ["dconst", v] => (i64? v).map .dconst
  | ["ldc_str", s] => (unhex s).map .ldc_str
  | ["fload", n] => n.toNat?.map .fload
  | ["dload", n] => n.toNat?.map .dload
  | ["fstore", n] => n.toNat?.map .fstore
  | ["dstore", n] => n.toNat?.map .dstore
  | ["fadd"] => some .fadd | ["fsub"] => some .fsub | ["fmul"] => some .fmul
  | ["fdiv"] => some .fdiv | ["frem"] => some .frem | ["fneg"] => some .fneg
  | ["dadd"] => some .dadd | ["dsub"] => some .dsub | ["dmul"] => some .dmul
  | ["ddiv"] => some .ddiv | ["drem"] => some .drem | ["dneg"] => some .dneg
  | ["i2f"] => some .i2f | ["i2d"] => some .i2d | ["l2f"] => some .l2f | ["l2d"] => some .l2d
  | ["f2i"] => some .f2i | ["f2l"] => some .f2l | ["f2d"] => some .f2d
  | ["d2i"] => some .d2i | ["d2l"] => some .d2l | ["d2f"] => some .d2f
  | ["fcmpl"] => some .fcmpl | ["fcmpg"] => some .fcmpg
  | ["dcmpl"] => some .dcmpl | ["dcmpg"] => some .dcmpg
  | ["freturn"] => some .freturn | ["dreturn"] => some .dreturn
  | ["newarray_double"] => some .newarray_double
  | ["faload"] => some .faload | ["daload"] => some .daload
  | ["fastore"] => some .fastore | ["dastore"] => some .dastore
  | ["iload", n] => n.toNat?.map .iload
  | ["lload", n] => n.toNat?.map .lload
  | ["aload", n] => n.toNat?.map .aload
  | ["istore", n] => n.toNat?.map .istore
  | ["lstore", n] => n.toNat?.map .lstore
  | ["astore", n] => n.toNat?.map .astore
  | ["iinc", n, c] => do pure (.iinc (← n.toNat?) (← i32? c))
  | ["pop"] => some .pop | ["pop2"] => some .pop2
  | ["dup"] => some .dup | ["dup_x1"] => some .dup_x1 | ["dup_x2"] => some .dup_x2
  | ["dup2"] => some .dup2 | ["dup2_x1"] => some .dup2_x1 | ["dup2_x2"] => some .dup2_x2
  | ["swap"] => some .swap
  | ["iadd"] => some .iadd | ["isub"] => some .isub | ["imul"] => some .imul
  | ["idiv"] => some .idiv | ["irem"] => some .irem | ["ineg"] => some .ineg
  | ["ishl"] => some .ishl | ["ishr"] => some .ishr | ["iushr"] => some .iushr
  | ["iand"] => some .iand | ["ior"] => some .ior | ["ixor"] => some .ixor
  | ["ladd"] => some .ladd | ["lsub"] => some .lsub | ["lmul"] => some .lmul
  | ["ldiv"] => some .ldiv | ["lrem"] => some .lrem | ["lneg"] => some .lneg
  | ["lshl"] => some .lshl | ["lshr"] => some .lshr | ["lushr"] => some .lushr
  | ["land"] => some .land | ["lor"] => some .lor | ["lxor"] => some .lxor
  | ["i2l"] => some .i2l | ["l2i"] => some .l2i | ["i2b"] => some .i2b
  | ["i2c"] => some .i2c | ["i2s"] => some .i2s
  | ["lcmp"] => some .lcmp
  | ["if_", c, t] => do pure (.if_ (← parseCond c) (← t.toNat?))
  | ["if_icmp", c, t] => do pure (.if_icmp (← parseCond c) (← t.toNat?))
  | ["if_acmp", "eq", t] => t.toNat?.map (.if_acmp true)
  | ["if_acmp", "ne", t] => t.toNat?.map (.if_acmp false)
  | ["ifnull", t] => t.toNat?.map .ifnull
  | ["ifnonnull", t] => t.toNat?.map .ifnonnull
  | ["goto", t] => t.toNat?.map .goto
  | "tableswitch" :: d :: cs => do pure (.tableswitch (← parseCases cs) (← d.toNat?))
  | "lookupswitch" :: d :: cs => do pure (.lookupswitch (← parseCases cs) (← d.toNat?))
  | ["ireturn", k] => (parseKind k).map .ireturn
  | ["lreturn"] => some .lreturn
  | ["areturn"] => some .areturn | ["return_"] => some .return_
  | ["invokestatic", m, n, r] => do pure (.invokestatic (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["newarray", k] => (parseKind k).map .newarray
  | ["newarray_long"] => some .newarray_long
  | ["arraylength"] => some .arraylength
  | ["iaload"] => some .iaload | ["laload"] => some .laload | ["baload"] => some .baload
  | ["caload"] => some .caload | ["saload"] => some .saload
  | ["iastore"] => some .iastore | ["lastore"] => some .lastore | ["bastore"] => some .bastore
  | ["castore"] => some .castore | ["sastore"] => some .sastore
  | ["new_exn", c] => (unhex c).map .new_exn
  | ["init_exn", "0"] => some (.init_exn false)
  | ["init_exn", "1"] => some (.init_exn true)
  | ["athrow"] => some .athrow
  | ["unsupported", w] => (unhex w).map .unsupported
  | _ => none

def tokens (line : String) : List String :=
  (line.splitOn " ").filter (· ≠ "")

/-- Parse a program file: `method <id> <maxLocals> <hexname>`, instructions, `end`. -/
def parseProgram (text : String) : Except String (Array (Option Method)) := do
  let mut prog : Array (Option Method) := #[]
  let mut cur : Option (Nat × Nat × String) := none
  let mut code : Array Instr := #[]
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    let toks := tokens line
    match toks with
    | [] => pure ()
    | t :: _ =>
      if t.startsWith "#" then pure ()
      else match cur, toks with
        | none, ["native", id, nm] =>
          match id.toNat?, unhex nm with
          | some id, some nm =>
            if prog.size ≤ id then
              prog := prog ++ Array.replicate (id + 1 - prog.size) none
            prog := prog.setIfInBounds id (some { name := nm, maxLocals := 0, code := #[], native := true })
          | _, _ => throw s!"line {lineNo}: bad native header"
        | none, ["method", id, ml, nm] =>
          match id.toNat?, ml.toNat?, unhex nm with
          | some id, some ml, some nm => cur := some (id, ml, nm); code := #[]
          | _, _, _ => throw s!"line {lineNo}: bad method header"
        | none, _ => throw s!"line {lineNo}: expected 'method'"
        | some (id, ml, nm), ["end"] =>
          if prog.size ≤ id then
            prog := prog ++ Array.replicate (id + 1 - prog.size) none
          prog := prog.setIfInBounds id (some { name := nm, maxLocals := ml, code := code })
          cur := none
        | some _, _ =>
          match parseInstr toks with
          | some i => code := code.push i
          | none => throw s!"line {lineNo}: bad instruction: {line}"
  if cur.isSome then throw "unterminated method"
  return prog

/-! ### Test cases and outcomes -/

inductive Arg where
  | int (v : I32)
  | long (v : I64)
  | float (v : F32)
  | double (v : F64)
  | null
  | iarr (k : ElemKind) (data : Array I32)
  | larr (dbl : Bool) (data : Array I64)

structure Case where
  id : String
  method : Nat
  fuel : Nat
  args : Array Arg

def parseArg (toks : List String) : Option Arg :=
  match toks with
  | ["int", v] => (i32? v).map .int
  | ["long", v] => (i64? v).map .long
  | ["float", v] => (i32? v).map .float
  | ["double", v] => (i64? v).map .double
  | ["null"] => some .null
  | "iarr" :: k :: _n :: vs => do
    let k ← parseKind k
    let vs ← vs.mapM i32?
    pure (.iarr k vs.toArray)
  | "larr" :: _n :: vs => do
    let vs ← vs.mapM i64?
    pure (.larr false vs.toArray)
  | "darr" :: _n :: vs => do
    let vs ← vs.mapM i64?
    pure (.larr true vs.toArray)
  | _ => none

def parseCasesFile (text : String) : Except String (Array Case) := do
  let mut out : Array Case := #[]
  let mut cur : Option Case := none
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    match tokens line with
    | [] => pure ()
    | ["case", id, m, fuel] =>
      if let some c := cur then out := out.push c
      match m.toNat?, fuel.toNat? with
      | some m, some fuel => cur := some { id := id, method := m, fuel := fuel, args := #[] }
      | _, _ => throw s!"line {lineNo}: bad case header"
    | toks =>
      match cur, parseArg toks with
      | some c, some a => cur := some { c with args := c.args.push a }
      | _, _ => throw s!"line {lineNo}: bad argument line: {line}"
  if let some c := cur then out := out.push c
  return out

def showI32 (v : I32) : String := toString v.toInt
def showI64 (v : I64) : String := toString v.toInt

def showObj : HeapObj → String
  | .iarr k d => s!"iarr {kindName k} {d.size}" ++ d.foldl (fun acc v => acc ++ " " ++ showI32 v) ""
  | .larr dbl d => (if dbl then "darr" else "larr") ++ s!" {d.size}" ++ d.foldl (fun acc v => acc ++ " " ++ showI64 v) ""
  | .uninit c => s!"uninit {c}"
  | .exn c _ => s!"exn {c}"

def showMsg : Msg → String
  | .unspecified => "?"
  | .none => "null"
  | .some s => "msg:" ++ hex s

/-- Build the initial heap (array arguments at addresses 0,1,...) and the argument values. -/
def setup (args : Array Arg) : Heap × List Value × Array (Nat × Nat) := Id.run do
  let mut h : Heap := #[]
  let mut vs : Array Value := #[]
  let mut arrs : Array (Nat × Nat) := #[]   -- (argument index, address)
  let mut idx := 0
  for a in args do
    match a with
    | .int v => vs := vs.push (.int v)
    | .long v => vs := vs.push (.long v)
    | .float v => vs := vs.push (.float v)
    | .double v => vs := vs.push (.double v)
    | .null => vs := vs.push (.ref .null)
    | .iarr k d =>
      arrs := arrs.push (idx, h.size); vs := vs.push (.ref (.addr h.size)); h := h.push (.iarr k d)
    | .larr dbl d =>
      arrs := arrs.push (idx, h.size); vs := vs.push (.ref (.addr h.size)); h := h.push (.larr dbl d)
    idx := idx + 1
  return (h, vs.toList, arrs)

def showArrays (h : Heap) (arrs : Array (Nat × Nat)) : String :=
  arrs.foldl (fun acc (i, a) =>
    acc ++ s!" | a{i} " ++ (match h[a]? with | some o => showObj o | none => "missing")) ""

/-- Canonical one-line rendering of an outcome; the Java harness prints the same format. -/
def showOutcome (arrs : Array (Nat × Nat)) : Option Outcome → String
  | none => "outoffuel"
  | some .stuck => "stuck"
  | some (.unsupported w) => "unsupported " ++ hex w
  | some (.threw e h) => s!"threw {e.cls} {showMsg e.msg}" ++ showArrays h arrs
  | some (.returned rv h) =>
    (match rv with
      | none => "ret void"
      | some (.int v) => "ret int " ++ showI32 v
      | some (.long v) => "ret long " ++ showI64 v
      | some (.float v) => "ret float " ++ showI32 v
      | some (.double v) => "ret double " ++ showI64 v
      | some (.ref .null) => "ret null"
      | some (.ref (.addr a)) =>
        "ret " ++ (match h[a]? with | some o => showObj o | none => "missing")
      | some (.str s) => "ret str " ++ hex s
      | some .top => "ret top") ++ showArrays h arrs

def runCase (P : Program) (c : Case) : String :=
  let (h, vs, arrs) := setup c.args
  c.id ++ " " ++ showOutcome arrs (invoke P c.fuel c.method vs h)

end JVM.Text

namespace JVM.Text

/-- `execFrom` with an instruction counter.  Only used to decide which runs are short enough
    to be replayed by the Lean kernel; it plays no role in any proof or comparison. -/
def execCount (P : Program) : Nat → Array Instr → Frame → Heap → Nat → Option Outcome × Nat
  | 0, _, _, _, c => (none, c)
  | n+1, code, fr, h, c =>
    match code[fr.pc]? with
    | none => (some .stuck, c)
    | some i =>
      match stepInstr i fr h with
      | .next fr' h' => execCount P n code fr' h' (c + 1)
      | .done o => (some o, c + 1)
      | .call g args ret fr' h' =>
        match P g with
        | none => (some .stuck, c + 1)
        | some gm =>
          match (if gm.native then (some (nativeCall gm.name args h'), c + 1)
                 else execCount P n gm.code (entryFrame gm args) h' (c + 1)) with
          | (none, c') => (none, c')
          | (some (.returned rv h''), c') =>
            (match ret.proj rv with
             | some x => execCount P n code (fr'.pushRet ret x) h'' c'
             | none => (some .stuck, c'))
          | (some o, c') => (some o, c')

/-- Number of instructions the model executes for a case. -/
def countCase (P : Program) (c : Case) : String :=
  let (h, vs, _) := setup c.args
  match P c.method with
  | none => c.id ++ " 0"
  | some m => c.id ++ " " ++ toString (execCount P c.fuel m.code (entryFrame m vs) h 0).2

end JVM.Text
