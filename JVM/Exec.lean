/-
  JVM/Exec.lean — running methods: calls, class initialisation, exceptions.

  TRUSTED.  `run P n r` carries out request `r` with a budget of `n` nested steps
  ("fuel"); `none` means the budget ran out and says nothing about termination.

  Requests:
    * `exec m fr h`      run method `m` from frame `fr`;
    * `invoke t args h`  a call (JVMS §6.5 invoke*): find the method, initialise its class
                         if the call is static, run it (or its native implementation);
    * `init c h`         initialise class `c` (JVMS §5.5); answers `returned none h'`, or
                         `threw a h'` with the exception of a failed initialisation;
    * `sys e msg h`      the JVM raises an exception: create the object by running the
                         constructor of the exception class, as HotSpot does; answers
                         `threw a h'` with the new object.

  An exception (`threw a h`) coming back from an instruction or a call is offered to the
  handlers of the current method that cover the current pc, in table order (JVMS §2.10).
-/
import JVM.Semantics

namespace JVM

inductive Req where
  | exec (m : Method) (fr : Frame) (h : Heap)
  | invoke (t : Target) (args : List Value) (h : Heap)
  | init (c : Nat) (h : Heap)
  | sys (e : SysExn) (msg : SysMsg) (h : Heap)

/-! ### Sequencing of outcomes -/

/-- Continue after a request that answers `returned _ h`; anything else is the outcome. -/
def thenOk (r : Option Outcome) (k : Heap → Option Outcome) : Option Outcome :=
  match r with
  | none => none
  | some (.returned _ h) => k h
  | some o => some o

/-- Continue after a call: a value of the expected kind resumes the caller, an exception goes
    to `kx`, and `unsupported`/`stuck` are the outcome. -/
def thenCall (r : Option Outcome) (ret : RetTy) (k : ret.Carrier → Heap → Option Outcome)
    (kx : Nat → Heap → Option Outcome) : Option Outcome :=
  match r with
  | none => none
  | some (.returned rv h) =>
    (match ret.proj rv with
     | some x => k x h
     | none => some .stuck)
  | some (.threw a h) => kx a h
  | some o => some o

/-- Continue with the exception a request produced. -/
def thenThrew (r : Option Outcome) (kx : Nat → Heap → Option Outcome) : Option Outcome :=
  match r with
  | none => none
  | some (.threw a h) => kx a h
  | some o => some o

/-! ### Exception handlers -/

/-- The rows of an exception table that protect instruction `pc`, as (catch type, target). -/
def covering (hs : List Handler) (pc : Nat) : List (Option Nat × Nat) :=
  (hs.filter fun x => decide (x.start ≤ pc) && decide (pc < x.stop)).map fun x => (x.catchType, x.target)

/-- Is the exception object at `a` an instance of class `c`? -/
def Program.catches (P : Program) (h : Heap) (a c : Nat) : Bool :=
  match h.get? a with
  | some (.obj k _) => P.isSub k c
  | _ => false

/-- The first row that catches the exception at `a` decides (`k target`); if none does, `dflt`. -/
def dispatch {β : Type} (P : Program) (h : Heap) (a : Nat) (dflt : β) (k : Nat → β) :
    List (Option Nat × Nat) → β
  | [] => dflt
  | (none, t) :: _ => k t
  | (some c, t) :: rest => bif P.catches h a c then k t else dispatch P h a dflt k rest

/-- An exception reaches frame `fr` of method `m`: continue in a handler (same locals, the
    exception alone on the operand stack), or leave the method with it. -/
def catchAt (P : Program) (m : Method) (fr : Frame) (k : Req → Option Outcome) (a : Nat) (h : Heap) :
    Option Outcome :=
  dispatch P h a (some (.threw a h))
    (fun t => k (.exec m { pc := t, locals := fr.locals, stack := [.ref (.addr a)] } h))
    (covering m.handlers fr.pc)

/-! ### Carrying out the result of one instruction -/

/-- `k` carries out sub-requests (with the remaining budget). `fr` is the frame the
    instruction was executed in: its pc and locals are what a handler sees. -/
def StepResult.resume (r : StepResult) (P : Program) (m : Method) (fr : Frame)
    (k : Req → Option Outcome) : Option Outcome :=
  match r with
  | .next fr' h => k (.exec m fr' h)
  | .done o => some o
  | .raise a h => catchAt P m fr k a h
  | .sys e msg h => thenThrew (k (.sys e msg h)) (catchAt P m fr k)
  | .call t args ret fr' h =>
    thenCall (k (.invoke t args h)) ret (fun x h' => k (.exec m (fr'.pushRet ret x) h')) (catchAt P m fr k)
  | .init c h f =>
    -- (the exception of a failed initialisation is thrown at the instruction)
    thenCall (k (.init c h)) .void (fun _ h' => (f h').resume P m fr k) (catchAt P m fr k)

/-! ### Calls -/

/-- Outcome of finding the method a call runs. -/
inductive Resolved where
  /-- Method `g`; `init` is the class to initialise first, if any. -/
  | ok (init : Option Nat) (g : Nat)
  /-- The receiver is `null`. -/
  | npe
  | fail (o : Outcome)

/-- The class whose method table serves a receiver: its own class; `Object` for an array
    (JLS §10.7); `java.lang.Class` for a class object. -/
def Heap.dispatchClass (h : Heap) (a : Nat) : Except Outcome Nat :=
  match h.get? a with
  | some (.obj c _) => .ok c
  | some (.iarr _ _) => .ok Cls.object
  | some (.larr _ _) => .ok Cls.object
  | some (.rarr _ _) => .ok Cls.object
  | o => .error (badObj o)

def selectFor (P : Program) (c g : Nat) : Resolved :=
  match P.select c g with
  | some g' => .ok none g'
  | none => .fail (.unsupported "no method is selected for the receiver's class (AbstractMethodError, or a class outside the program)")

def resolve (P : Program) (t : Target) (args : List Value) (h : Heap) : Resolved :=
  match t, args with
  | .static c g, _ => .ok (some c) g
  | _, .ref .null :: _ => .npe
  | .special g, .ref (.addr _) :: _ => .ok none g
  | .virtual g, .ref (.addr a) :: _ =>
    (match h.dispatchClass a with
     | .ok c => selectFor P c g
     | .error o => .fail o)
  | .interface i g, .ref (.addr a) :: _ =>
    (match h.dispatchClass a with
     | .ok c =>
       bif P.isSub c i then selectFor P c g
       else .fail (.unsupported "invokeinterface on an object that does not implement the interface (IncompatibleClassChangeError)")
     | .error o => .fail o)
  | _, _ => .fail .stuck

/-! ### Class initialisation -/

/-- A class has initialisation state to record if it has a static initialiser or static fields. -/
def Class.hasState (C : Class) : Bool := C.clinit.isSome || !C.statics.isEmpty

/-- The static fields of class `c` as its initialisation finds them (JVMS §5.5 step 6). -/
def Heap.prepare (h : Heap) (c : Nat) (C : Class) : Heap :=
  C.staticStrings.foldl
    (fun h' p => (h'.intern p.2).2.setStatics c
      ((((h'.intern p.2).2.staticsOf? c).getD #[]).setIfInBounds p.1 (.ref (.addr (h'.intern p.2).1))))
    (h.setStatics c C.statics)

/-- Initialise the classes `cs` in order with `init`. -/
def initAll (init : Nat → Heap → Option Outcome) : List Nat → Heap → Option Outcome
  | [], h => some (.returned none h)
  | c :: cs, h => thenOk (init c h) (initAll init cs)

/-! ### Execution

Each kind of request is one step of the machine, given a way `k` to carry out the requests
it issues in turn. -/

/-- Run method `m` from frame `fr`: execute one instruction and carry on. -/
def execStep (P : Program) (k : Req → Option Outcome) (m : Method) (fr : Frame) (h : Heap) : Option Outcome :=
  match m.code[fr.pc]? with
  | none => some .stuck
  | some i => (stepInstr P i fr h).resume P m fr k

/-- A call (JVMS §6.5 `invoke*`). -/
def invokeStep (P : Program) (k : Req → Option Outcome) (t : Target) (args : List Value) (h : Heap) :
    Option Outcome :=
  match resolve P t args h with
  | .fail o => some o
  | .npe => k (.sys .nullPointer .none h)
  | .ok ci g =>
    thenOk (match ci with
            | none => some (.returned none h)
            | some c => k (.init c h)) fun h1 =>
      match P.methods g with
      | none => some (.unsupported "call of a method that is not part of the program")
      | some gm =>
        bif gm.native then
          (match P.native P.classes gm.name args h1 with
           | .ret v h2 => some (.returned v h2)
           | .sys e msg h2 => k (.sys e msg h2)
           | .call t' args' h2 => k (.invoke t' args' h2)
           | .init c h2 => k (.init c h2)
           | .fail o => some o)
        else k (.exec gm (entryFrame gm args) h1)

/-! A failed initialisation (JVMS §5.5 steps 5, 7, 10 and 11).  What the JVM then does —
record that the class is erroneous, wrap the exception in an `ExceptionInInitializerError`
unless it is an `Error`, throw `NoClassDefFoundError` at later attempts — is Java code of the
model (`java.lang.ModelInit`, `P.initFail`), which the step calls.  The record is an object
the JVM keeps (`Heap.named`), and the class no longer counts as started. -/

/-- The name under which the heap keeps the record of the failed initialisation of class `c`. -/
def Heap.failedKey (c : Nat) : String := "failed initialisation " ++ toString c

/-- Has the initialisation of class `c` failed? -/
def Heap.initFailed (h : Heap) (c : Nat) : Bool := (h.named.lookup (Heap.failedKey c)).isSome

/-- How deep `ClassTable.canFail` looks. -/
def failDepth : Nat := 64

/-- The outcome of a method of the model's code for failed initialisations: they always throw. -/
def thrown : Option Outcome → Option Outcome
  | some (.returned _ _) => some .stuck
  | o => o

/-- Call method `how` of that code for class `c` with these further arguments. -/
def initFailure (P : Program) (k : Req → Option Outcome) (how : InitFail → Nat) (c : Nat) (args : List Value)
    (h : Heap) : Option Outcome :=
  match P.initFail with
  | none => some (.unsupported "a failed class initialisation (ExceptionInInitializerError, NoClassDefFoundError)")
  | some f =>
    thrown (k (.invoke (.static f.cls (how f)) (.ref (.addr (h.mirror P.classes (.cls c)).1) :: args)
                (h.mirror P.classes (.cls c)).2))

/-- Initialise class `c` (JVMS §5.5). With one thread, "initialisation in progress" and
    "initialised" are the same state: started. A class without static initialiser and static
    fields has no state to record, so initialising it only initialises what comes before it.
    A class whose initialisation cannot fail (`ClassTable.canFail`) is never erroneous. -/
def initStep (P : Program) (k : Req → Option Outcome) (c : Nat) (h : Heap) : Option Outcome :=
  match P.classes c with
  | none => some (.unsupported "initialisation of a class that is not part of the program")
  | some C =>
    bif h.started c then some (.returned none h)
    else bif P.classes.canFail failDepth c && h.initFailed c then initFailure P k (·.erroneous) c [] h
    else
      thenCall (initAll (fun s h' => k (.init s h')) C.initFirst
                 (bif C.hasState then h.prepare c C else h)) .void
        (fun _ h2 =>
          match C.clinit with
          | none => some (.returned none h2)
          | some g =>
            match P.methods g with
            | none => some (.unsupported "static initialiser that is not part of the program")
            | some gm =>
              thenCall (k (.exec gm (entryFrame gm []) h2)) .void (fun _ h3 => some (.returned none h3))
                (fun a h3 => initFailure P k (·.failed) c [.ref (.addr a)] h3))
        (fun a h2 =>
          bif P.classes.canFail failDepth c then initFailure P k (·.superFailed) c [.ref (.addr a)] h2
          else some (.unsupported "a failed initialisation before a class whose initialisation cannot fail"))

/-- The JVM raises an exception of class `e`: initialise the class, allocate the object (at
    address `h1.size`), run the constructor `<init>()` or `<init>(String)`, and answer
    `threw` with the new object. -/
def sysStep (P : Program) (k : Req → Option Outcome) (e : SysExn) (msg : SysMsg) (h : Heap) : Option Outcome :=
  match P.sys e with
  | none => some (.unsupported "the class of an exception raised by the JVM is not part of the program")
  | some info =>
    thenOk (k (.init info.cls h)) fun h1 =>
      match msg with
      | .none =>
        thenOk (k (.invoke (.special info.init0) [.ref (.addr h1.size)]
                  (h1.alloc (.obj info.cls (P.fieldsOf info.cls)))))
          fun h3 => some (.threw h1.size h3)
      | .text s =>
        thenOk (k (.invoke (.special info.init1)
                  [.ref (.addr h1.size), .ref (.addr ((h1.alloc (.obj info.cls (P.fieldsOf info.cls))).newString s).1)]
                  ((h1.alloc (.obj info.cls (P.fieldsOf info.cls))).newString s).2))
          fun h3 => some (.threw h1.size h3)
      | .opaque =>
        thenOk (k (.invoke (.special info.init1)
                  [.ref (.addr h1.size), .ref (.addr (h1.size + 1))]
                  ((h1.alloc (.obj info.cls (P.fieldsOf info.cls))).alloc
                    (.opaque "the detail message of an exception raised by the JVM"))))
          fun h3 => some (.threw h1.size h3)

/-- Carry out request `r` with a budget of `n` nested steps. -/
def run (P : Program) : Nat → Req → Option Outcome
  | 0, _ => none
  | n+1, .exec m fr h => execStep P (run P n) m fr h
  | n+1, .invoke t args h => invokeStep P (run P n) t args h
  | n+1, .init c h => initStep P (run P n) c h
  | n+1, .sys e msg h => sysStep P (run P n) e msg h

/-! ### What theorems are about -/

/-- Request `r` terminates with outcome `o`. -/
def Runs (P : Program) (r : Req) (o : Outcome) : Prop := ∃ n, run P n r = some o

/-- Running method `m` from frame `fr` in heap `h` terminates with outcome `o`. -/
def Terminates (P : Program) (m : Method) (fr : Frame) (h : Heap) (o : Outcome) : Prop :=
  Runs P (.exec m fr h) o

/-- `Calls P c g args h o`: the static method `g` of class `c`, called on `args` in heap `h`
    (as `invokestatic` does, initialising `c` first if necessary), terminates with outcome `o`. -/
def Calls (P : Program) (c g : Nat) (args : List Value) (h : Heap) (o : Outcome) : Prop :=
  Runs P (.invoke (.static c g) args h) o

end JVM
