/-
  Run/Text.lean — text format for programs and test cases, read by the differential tester.

  NOT part of the proof chain.  It lets the *same* `JVM.run` that the theorems are
  about be executed on (a) randomly generated programs and (b) the transcribed subject
  methods, without recompiling Lean.  The format is written by `tools/` (Java).
-/
import JVM.Exec
import JVM.Native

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

def parseFTy : String → Option FTy
  | "Z" => some .bool | "B" => some .byte | "C" => some .char | "S" => some .short | "I" => some .int
  | "J" => some .long | "F" => some .float | "D" => some .double | "A" => some .ref
  | _ => none

/-- A type: `[` prefixes, then a primitive letter or `L<class id>`. -/
def parseTyChars : List Char → Option Ty
  | '[' :: rest => (parseTyChars rest).map .arr
  | ['Z'] => some (.prim .bool) | ['B'] => some (.prim .byte) | ['C'] => some (.prim .char)
  | ['S'] => some (.prim .short) | ['I'] => some (.prim .int) | ['F'] => some (.prim .float)
  | ['J'] => some .long | ['D'] => some .double | ['V'] => some .void
  | 'L' :: rest => (String.ofList rest).toNat?.map .cls
  | _ => none

def parseTy (s : String) : Option Ty := parseTyChars s.toList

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
  | ["ldc_class", t] => (parseTy t).map .ldc_class
  | ["iload", n] => n.toNat?.map .iload
  | ["lload", n] => n.toNat?.map .lload
  | ["fload", n] => n.toNat?.map .fload
  | ["dload", n] => n.toNat?.map .dload
  | ["aload", n] => n.toNat?.map .aload
  | ["istore", n] => n.toNat?.map .istore
  | ["lstore", n] => n.toNat?.map .lstore
  | ["fstore", n] => n.toNat?.map .fstore
  | ["dstore", n] => n.toNat?.map .dstore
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
  | ["fadd"] => some .fadd | ["fsub"] => some .fsub | ["fmul"] => some .fmul
  | ["fdiv"] => some .fdiv | ["frem"] => some .frem | ["fneg"] => some .fneg
  | ["dadd"] => some .dadd | ["dsub"] => some .dsub | ["dmul"] => some .dmul
  | ["ddiv"] => some .ddiv | ["drem"] => some .drem | ["dneg"] => some .dneg
  | ["i2l"] => some .i2l | ["l2i"] => some .l2i | ["i2b"] => some .i2b
  | ["i2c"] => some .i2c | ["i2s"] => some .i2s
  | ["i2f"] => some .i2f | ["i2d"] => some .i2d | ["l2f"] => some .l2f | ["l2d"] => some .l2d
  | ["f2i"] => some .f2i | ["f2l"] => some .f2l | ["f2d"] => some .f2d
  | ["d2i"] => some .d2i | ["d2l"] => some .d2l | ["d2f"] => some .d2f
  | ["lcmp"] => some .lcmp
  | ["fcmpl"] => some .fcmpl | ["fcmpg"] => some .fcmpg
  | ["dcmpl"] => some .dcmpl | ["dcmpg"] => some .dcmpg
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
  | ["freturn"] => some .freturn | ["dreturn"] => some .dreturn
  | ["areturn"] => some .areturn | ["return_"] => some .return_
  | ["getstatic", c, i, t] => do pure (.getstatic (← c.toNat?) (← i.toNat?) (← parseRet t))
  | ["putstatic", c, i, t] => do pure (.putstatic (← c.toNat?) (← i.toNat?) (← parseFTy t))
  | ["getfield", i, t] => do pure (.getfield (← i.toNat?) (← parseRet t))
  | ["putfield", i, t] => do pure (.putfield (← i.toNat?) (← parseFTy t))
  | ["invokestatic", c, m, n, r] => do pure (.invokestatic (← c.toNat?) (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["invokespecial", m, n, r] => do pure (.invokespecial (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["invokevirtual", m, n, r] => do pure (.invokevirtual (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["invokeinterface", c, m, n, r] =>
    do pure (.invokeinterface (← c.toNat?) (← m.toNat?) (← n.toNat?) (← parseRet r))
  | ["new", c] => c.toNat?.map .new
  | ["newarray", k] => (parseKind k).map .newarray
  | ["newarray_long"] => some .newarray_long
  | ["newarray_double"] => some .newarray_double
  | ["anewarray", t] => (parseTy t).map .anewarray
  | ["multianewarray", t, d] => do pure (.multianewarray (← parseTy t) (← d.toNat?))
  | ["arraylength"] => some .arraylength
  | ["iaload"] => some .iaload | ["laload"] => some .laload | ["baload"] => some .baload
  | ["caload"] => some .caload | ["saload"] => some .saload
  | ["faload"] => some .faload | ["daload"] => some .daload | ["aaload"] => some .aaload
  | ["iastore"] => some .iastore | ["lastore"] => some .lastore | ["bastore"] => some .bastore
  | ["castore"] => some .castore | ["sastore"] => some .sastore
  | ["fastore"] => some .fastore | ["dastore"] => some .dastore | ["aastore"] => some .aastore
  | ["athrow"] => some .athrow
  | ["checkcast", t] => (parseTy t).map .checkcast
  | ["instanceof", t] => (parseTy t).map .instanceof
  | ["monitorenter"] => some .monitorenter | ["monitorexit"] => some .monitorexit
  | ["unsupported", w] => (unhex w).map .unsupported
  | _ => none

def tokens (line : String) : List String :=
  (line.splitOn " ").filter (· ≠ "")

def zeroOf : String → Option Value
  | "I" => some (.int 0#32) | "J" => some (.long 0#64) | "F" => some (.float 0#32)
  | "D" => some (.double 0#64) | "A" => some (.ref .null)
  | _ => none

/-- Initial value of a static field: a zero (`I`, `J`, `F`, `D`, `A`) or `<kind>:<number>`. -/
def parseStatic (t : String) : Option Value :=
  match t.splitOn ":" with
  | [k] => zeroOf k
  | ["I", v] => (i32? v).map .int
  | ["J", v] => (i64? v).map .long
  | ["F", v] => (i32? v).map .float
  | ["D", v] => (i64? v).map .double
  | _ => none

def parseSysExn : String → Option SysExn
  | "arithmetic" => some .arithmetic | "nullPointer" => some .nullPointer
  | "arrayIndex" => some .arrayIndex | "negativeArraySize" => some .negativeArraySize
  | "classCast" => some .classCast | "arrayStore" => some .arrayStore
  | "illegalMonitorState" => some .illegalMonitorState | "cloneNotSupported" => some .cloneNotSupported
  | _ => none

def setAt {α : Type} (a : Array (Option α)) (i : Nat) (x : α) : Array (Option α) :=
  let a := if a.size ≤ i then a ++ Array.replicate (i + 1 - a.size) none else a
  a.setIfInBounds i (some x)

structure Loaded where
  methods : Array (Option Method) := #[]
  classes : Array (Option Class) := #[]
  sys : List (SysExn × SysInfo) := []

def Loaded.program (l : Loaded) : Program where
  methods := fun i => (l.methods[i]?).join
  classes := fun i => (l.classes[i]?).join
  sys := fun e => (l.sys.find? fun p => decide (p.1 = e)).map (·.2)
  native := nativeCall

/-- Parse a program file (see `tools/.../Emit.java` for the format). -/
def parseProgram (text : String) : Except String Loaded := do
  let mut out : Loaded := {}
  let mut curM : Option (Nat × Nat × String) := none
  let mut code : Array Instr := #[]
  let mut handlers : Array Handler := #[]
  let mut curC : Option (Nat × Class) := none
  let mut lineNo := 0
  for line in text.splitOn "\n" do
    lineNo := lineNo + 1
    let toks := tokens line
    match toks with
    | [] => pure ()
    | t :: rest =>
      if t.startsWith "#" then pure ()
      else match curM, curC with
        | some (id, ml, nm), _ =>
          match toks with
          | ["end"] =>
            let m : Method := { name := nm, maxLocals := ml, code := code, handlers := handlers.toList }
            out := { out with methods := setAt out.methods id m }
            curM := none
          | ["handler", s, e, tg, c] =>
            match s.toNat?, e.toNat?, tg.toNat? with
            | some s, some e, some tg =>
              handlers := handlers.push { start := s, stop := e, target := tg, catchType := c.toNat? }
            | _, _, _ => throw s!"line {lineNo}: bad handler"
          | _ =>
            match parseInstr toks with
            | some i => code := code.push i
            | none => throw s!"line {lineNo}: bad instruction: {line}"
        | none, some (id, C) =>
          match t with
          | "endclass" => out := { out with classes := setAt out.classes id C }; curC := none
          | "supers" => curC := some (id, { C with supers := rest.filterMap (·.toNat?) })
          | "super" => curC := some (id, { C with super := (rest.head?).bind (·.toNat?) })
          | "interface" => curC := some (id, { C with isInterface := rest.head? == some "1" })
          | "hidden" => curC := some (id, { C with hidden := rest.head? == some "1" })
          | "fields" => curC := some (id, { C with fields := (rest.filterMap zeroOf).toArray })
          | "fieldnames" => curC := some (id, { C with fieldNames := rest.filterMap unhex })
          | "vtable" =>
            let vt := rest.filterMap fun p =>
              match p.splitOn ":" with
              | [a, b] => do pure ((← a.toNat?), (← b.toNat?))
              | _ => none
            curC := some (id, { C with vtable := vt })
          | "clinit" => curC := some (id, { C with clinit := (rest.head?).bind (·.toNat?) })
          | "statics" => curC := some (id, { C with statics := (rest.filterMap parseStatic).toArray })
          | "sstr" =>
            let ss := rest.filterMap fun p =>
              match p.splitOn ":" with
              | [a, b] => do pure ((← a.toNat?), (← unhex b))
              | _ => none
            curC := some (id, { C with staticStrings := ss })
          | "initfirst" => curC := some (id, { C with initFirst := rest.filterMap (·.toNat?) })
          | _ => throw s!"line {lineNo}: bad class line: {line}"
        | none, none =>
          match toks with
          | ["method", id, ml, nm] =>
            match id.toNat?, ml.toNat?, unhex nm with
            | some id, some ml, some nm => curM := some (id, ml, nm); code := #[]; handlers := #[]
            | _, _, _ => throw s!"line {lineNo}: bad method header"
          | ["native", id, nm] =>
            match id.toNat?, unhex nm with
            | some id, some nm =>
              let m : Method := { name := nm, maxLocals := 0, code := #[], native := true }
              out := { out with methods := setAt out.methods id m }
            | _, _ => throw s!"line {lineNo}: bad native header"
          | ["class", id, nm] =>
            match id.toNat?, unhex nm with
            | some id, some nm => curC := some (id, { name := nm, supers := [], fields := #[] })
            | _, _ => throw s!"line {lineNo}: bad class header"
          | ["sys", e, c, g0, g1] =>
            match parseSysExn e, c.toNat?, g0.toNat?, g1.toNat? with
            | some e, some c, some g0, some g1 =>
              let info : SysInfo := { cls := c, init0 := g0, init1 := g1 }
              out := { out with sys := (e, info) :: out.sys }
            | _, _, _, _ => throw s!"line {lineNo}: bad sys line"
          | _ => throw s!"line {lineNo}: unexpected line: {line}"
  if curM.isSome || curC.isSome then throw "unterminated method or class"
  return out

/-! ### Test cases and outcomes -/

inductive Arg where
  | int (v : I32)
  | long (v : I64)
  | float (v : F32)
  | double (v : F64)
  | null
  | iarr (k : ElemKind) (data : Array I32)
  | larr (dbl : Bool) (data : Array I64)
  /-- A `String` (a fresh object, not interned). -/
  | str (s : String)

structure Case where
  id : String
  cls : Nat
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
  | ["str", s] => (unhex s).map .str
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
    | ["case", id, c, m, fuel] =>
      if let some c := cur then out := out.push c
      match c.toNat?, m.toNat?, fuel.toNat? with
      | some c, some m, some fuel => cur := some { id := id, cls := c, method := m, fuel := fuel, args := #[] }
      | _, _, _ => throw s!"line {lineNo}: bad case header"
    | toks =>
      match cur, parseArg toks with
      | some c, some a => cur := some { c with args := c.args.push a }
      | _, _ => throw s!"line {lineNo}: bad argument line: {line}"
  if let some c := cur then out := out.push c
  return out

def showI32 (v : I32) : String := toString v.toInt
def showI64 (v : I64) : String := toString v.toInt

/-- UTF-16 code units to a string; an unpaired surrogate becomes `?` (as Java's UTF-8 encoder does). -/
partial def ofUtf16 : List Nat → List Char → String
  | [], acc => String.ofList acc.reverse
  | u :: rest, acc =>
    if 55296 ≤ u ∧ u < 56320 then
      match rest with
      | v :: rest' =>
        if 56320 ≤ v ∧ v < 57344 then ofUtf16 rest' (Char.ofNat (65536 + (u - 55296) * 1024 + (v - 56320)) :: acc)
        else ofUtf16 rest ('?' :: acc)
      | [] => ofUtf16 [] ('?' :: acc)
    else if 56320 ≤ u ∧ u < 57344 then ofUtf16 rest ('?' :: acc)
    else ofUtf16 rest (Char.ofNat u :: acc)

/-- Contents of the `java.lang.String` object at `a`, if the heap has one there. -/
def stringAt (h : Heap) (a : Nat) : Option String :=
  (h.strUnits? a).map fun us => ofUtf16 us []

def className (P : Program) (c : Nat) : String :=
  match P.classes c with
  | some C => if C.hidden then "<hidden>" else C.name
  | none => s!"class#{c}"

/-- One-line rendering of the object at `a`; reference arrays are followed to depth `d`. -/
def showAt (P : Program) (h : Heap) : Nat → Nat → String
  | d, a =>
    match h.get? a with
    | some (.iarr k data) => s!"iarr {kindName k} {data.size}" ++ data.foldl (fun acc v => acc ++ " " ++ showI32 v) ""
    | some (.larr dbl data) =>
      (if dbl then "darr" else "larr") ++ s!" {data.size}" ++ data.foldl (fun acc v => acc ++ " " ++ showI64 v) ""
    | some (.rarr _ data) =>
      match d with
      | 0 => s!"rarr {data.size} ..."
      | d' + 1 =>
        s!"rarr {data.size}" ++ data.foldl (fun acc r =>
          acc ++ " [" ++ (match r with | .null => "null" | .addr b => showAt P h d' b) ++ "]") ""
    | some (.obj c _) =>
      if c == Cls.string then
        match stringAt h a with
        | some s => "str " ++ hex s
        | none => "str ?"
      else "obj " ++ className P c
    | some (.mirror _) => "obj java/lang/Class"
    | some (.opaque _) => "opaque"
    | none => "missing"

/-- Detail message of the exception object at `a`: `null`, `msg:<hex>`, or `?` if the model does not know it. -/
def showMsg (P : Program) (h : Heap) (a : Nat) : String :=
  match h.get? a with
  | some (.obj c fs) =>
    match P.classes c with
    | some C =>
      match C.fieldNames.idxOf? "detailMessage" with
      | some i =>
        match fs[i]? with
        | some (.ref .null) => "null"
        | some (.ref (.addr m)) => (match stringAt h m with | some s => "msg:" ++ hex s | none => "?")
        | _ => "?"
      | none => "?"
    | none => "?"
  | _ => "?"

/-- Build the initial heap (array and string arguments at the first addresses) and the argument values. -/
def setup (args : Array Arg) : Heap × List Value × Array (Nat × Nat) := Id.run do
  let mut h : Heap := {}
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
      arrs := arrs.push (idx, h.size); vs := vs.push (.ref (.addr h.size)); h := h.alloc (.iarr k d)
    | .larr dbl d =>
      arrs := arrs.push (idx, h.size); vs := vs.push (.ref (.addr h.size)); h := h.alloc (.larr dbl d)
    | .str s =>
      let p := h.newString s
      vs := vs.push (.ref (.addr p.1)); h := p.2
    idx := idx + 1
  return (h, vs.toList, arrs)

def showArrays (P : Program) (h : Heap) (arrs : Array (Nat × Nat)) : String :=
  arrs.foldl (fun acc (i, a) => acc ++ s!" | a{i} " ++ showAt P h 0 a) ""

/-- Canonical one-line rendering of an outcome; the Java harness prints the same format. -/
def showOutcome (P : Program) (arrs : Array (Nat × Nat)) : Option Outcome → String
  | none => "outoffuel"
  | some .stuck => "stuck"
  | some (.unsupported w) => "unsupported " ++ hex w
  | some (.threw a h) =>
    (match h.get? a with
     | some (.obj c _) => s!"threw {className P c} {showMsg P h a}"
     | _ => "threw ?") ++ showArrays P h arrs
  | some (.returned rv h) =>
    (match rv with
      | none => "ret void"
      | some (.int v) => "ret int " ++ showI32 v
      | some (.long v) => "ret long " ++ showI64 v
      | some (.float v) => "ret float " ++ showI32 v
      | some (.double v) => "ret double " ++ showI64 v
      | some (.ref .null) => "ret null"
      | some (.ref (.addr a)) => "ret " ++ showAt P h 2 a
      | some .top => "ret top") ++ showArrays P h arrs

def runCase (P : Program) (c : Case) : String :=
  let (h, vs, arrs) := setup c.args
  c.id ++ " " ++ showOutcome P arrs (run P c.fuel (.invoke (.static c.cls c.method) vs h))

end JVM.Text
