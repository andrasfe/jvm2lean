/-
  JVM/Steps.lean — the requests of `JVM.run`, one step at a time.

  `JVM.run` carries out a request by recursion: a call is carried out inside the step of the
  calling instruction.  Here the same four steps (`execStep`, `invokeStep`, `initStep`,
  `sysStep`) are written so that they stop at every sub-request and say what is to be done
  with its outcome (`Next`).  `run_succ` proves that carrying out the sub-requests with `run`
  gives exactly `run`: this file adds nothing to the semantics, it re-states it in a form
  from which a machine with an explicit stack — and with several threads, `JVM/Threads.lean`
  — can be built.

  NOT trusted as far as `JVM.run` is concerned (the equalities are proved); the definitions
  are what the threaded machine executes.
-/
import JVM.Exec

namespace JVM

/-- What carrying out a request amounts to: its outcome, or a request to carry out first
    together with what to do with that request's outcome. -/
inductive Next where
  | done (o : Outcome)
  /-- `keeps`: the values the continuation holds — what the frame that waits for the request
      keeps alive (nothing the outcome depends on: a machine that has a collector asks). -/
  | sub (r : Req) (k : Outcome → Next) (keeps : List Value)
  /-- The outcome of request `r` as it is: nothing is left to do with it (a machine that
      keeps a stack needs no frame for it). -/
  | tail (r : Req)

namespace Next

/-- Carry out the sub-requests with `k` (which may run out of budget: `none`). -/
def interp (k : Req → Option Outcome) : Next → Option Outcome
  | .done o => some o
  | .sub r f _ =>
    match k r with
    | none => none
    | some o => (f o).interp k
  | .tail r => k r

/-- The outcome of request `r`. -/
def req (r : Req) : Next := .tail r

/-- The outcome of request `r`, with a frame of its own on a machine that keeps a stack
    (a native method that calls back into the program). -/
def frame (r : Req) : Next := .sub r .done []

/-- Continue after a request that answers `returned _ h` (`thenOk`). -/
def ok (r : Req) (k : Heap → Next) (keeps : List Value := []) : Next :=
  .sub r (fun o =>
    match o with
    | .returned _ h => k h
    | o => .done o) keeps

/-- Continue after a call (`thenCall`). -/
def call (r : Req) (ret : RetTy) (k : ret.Carrier → Heap → Next) (kx : Nat → Heap → Next)
    (keeps : List Value := []) : Next :=
  .sub r (fun o =>
    match o with
    | .returned rv h =>
      (match ret.proj rv with
       | some x => k x h
       | none => .done .stuck)
    | .threw a h => kx a h
    | o => .done o) keeps

/-- Continue with the exception a request produced (`thenThrew`). -/
def threw (r : Req) (kx : Nat → Heap → Next) (keeps : List Value := []) : Next :=
  .sub r (fun o =>
    match o with
    | .threw a h => kx a h
    | o => .done o) keeps

theorem interp_req (k : Req → Option Outcome) (r : Req) : (req r).interp k = k r := rfl

theorem interp_frame (k : Req → Option Outcome) (r : Req) : (frame r).interp k = k r := by
  unfold frame
  cases hk : k r <;> simp only [interp, hk]

theorem interp_ok (k : Req → Option Outcome) (r : Req) (g : Heap → Next) (keeps : List Value) :
    (ok r g keeps).interp k = thenOk (k r) (fun h => (g h).interp k) := by
  unfold ok thenOk
  simp only [interp]
  cases k r with
  | none => rfl
  | some o => cases o <;> simp only [interp]

theorem interp_call (k : Req → Option Outcome) (r : Req) (ret : RetTy) (g : ret.Carrier → Heap → Next)
    (gx : Nat → Heap → Next) (keeps : List Value) :
    (call r ret g gx keeps).interp k = thenCall (k r) ret (fun x h => (g x h).interp k) (fun a h => (gx a h).interp k) := by
  unfold call thenCall
  simp only [interp]
  cases k r with
  | none => rfl
  | some o =>
    cases o with
    | returned rv h => simp only; cases ret.proj rv <;> simp only [interp]
    | threw a h => rfl
    | unsupported w => simp only [interp]
    | stuck => simp only [interp]
    | exited st h => simp only [interp]

theorem interp_threw (k : Req → Option Outcome) (r : Req) (gx : Nat → Heap → Next) (keeps : List Value) :
    (threw r gx keeps).interp k = thenThrew (k r) (fun a h => (gx a h).interp k) := by
  unfold threw thenThrew
  simp only [interp]
  cases k r with
  | none => rfl
  | some o => cases o <;> simp only [interp]

end Next

/-! ### The four steps -/

/-- `catchAt`: an exception reaches frame `fr` of method `m`. -/
def catchNext (P : Program) (m : Method) (fr : Frame) (a : Nat) (h : Heap) : Next :=
  dispatch P h a (.done (.threw a h))
    (fun t => .req (.exec m { pc := t, locals := fr.locals, stack := [.ref (.addr a)] } h))
    (covering m.handlers fr.pc)

/-- `StepResult.resume`. -/
def StepResult.toNext (r : StepResult) (P : Program) (m : Method) (fr : Frame) : Next :=
  match r with
  | .next fr' h => .req (.exec m fr' h)
  | .done o => .done o
  | .raise a h => catchNext P m fr a h
  -- (what the frame keeps while it waits: its local variables and what is on its stack)
  | .sys e msg h => .threw (.sys e msg h) (catchNext P m fr) (fr.locals ++ fr.stack)
  | .call t args ret fr' h =>
    .call (.invoke t args h) ret (fun x h' => .req (.exec m (fr'.pushRet ret x) h')) (catchNext P m fr)
      (fr.locals ++ fr'.locals ++ fr'.stack)
  | .init c h f => .call (.init c h) .void (fun _ h' => (f h').toNext P m fr) (catchNext P m fr) (fr.locals ++ fr.stack)

/-- `execStep`. -/
def execNext (P : Program) (m : Method) (fr : Frame) (h : Heap) : Next :=
  match m.code[fr.pc]? with
  | none => .done .stuck
  | some i => (stepInstr P i fr h).toNext P m fr

/-- What a call does once the class of a static method is initialised. -/
def enterNext (P : Program) (g : Nat) (args : List Value) (h1 : Heap) : Next :=
  match P.methods g with
  | none => .done (.unsupported "call of a method that is not part of the program")
  | some gm =>
    bif gm.native then
      (match P.native P.classes gm.name args h1 with
       | .ret v h2 => .done (.returned v h2)
       -- (an exception the JVM raises in a native method, and what a native method calls,
       -- have the native method's frame under them: it is in their stack traces)
       | .sys e msg h2 => .frame (.sys e msg h2)
       | .call t' args' h2 => .frame (.invoke t' args' h2)
       | .init c h2 => .req (.init c h2)
       | .fail o => .done o)
    else .req (.exec gm (entryFrame gm args) h1)

/-- `invokeStep`. -/
def invokeNext (P : Program) (t : Target) (args : List Value) (h : Heap) : Next :=
  match resolve P t args h with
  | .fail o => .done o
  | .npe => .req (.sys .nullPointer .none h)
  | .ok ci g =>
    match ci with
    | none => enterNext P g args h
    | some c => .ok (.init c h) (enterNext P g args) args

/-- `initAll`, then `k`; `kx` if one of the initialisations throws. -/
def initAllNext (cs : List Nat) (h : Heap) (k : Heap → Next) (kx : Nat → Heap → Next) : Next :=
  match cs with
  | [] => k h
  | c :: cs =>
    .sub (.init c h) (fun o =>
      match o with
      | .returned _ h' => initAllNext cs h' k kx
      | .threw a h' => kx a h'
      | o => .done o) []

/-- `thrown` on the outcome of a request. -/
def thrownNext (r : Req) : Next :=
  .sub r (fun o =>
    match o with
    | .returned _ _ => .done .stuck
    | o => .done o) []

/-- `initFailure`. -/
def initFailureNext (P : Program) (how : InitFail → Nat) (c : Nat) (args : List Value) (h : Heap) : Next :=
  match P.initFail with
  | none => .done (.unsupported "a failed class initialisation (ExceptionInInitializerError, NoClassDefFoundError)")
  | some f =>
    thrownNext (.invoke (.static f.cls (how f)) (.ref (.addr (h.mirror P.classes (.cls c)).1) :: args)
                  (h.mirror P.classes (.cls c)).2)

/-- `initStep`. -/
def initNext (P : Program) (c : Nat) (h : Heap) : Next :=
  match P.classes c with
  | none => .done (.unsupported "initialisation of a class that is not part of the program")
  | some C =>
    bif h.started c then .done (.returned none h)
    else bif P.classes.canFail failDepth c && h.initFailed c then initFailureNext P (·.erroneous) c [] h
    else
      initAllNext C.initFirst (bif C.hasState then h.prepare c C else h)
        (fun h2 =>
          match C.clinit with
          | none => .done (.returned none (bif C.hasState then h2.markDone c else h2))
          | some g =>
            match P.methods g with
            | none => .done (.unsupported "static initialiser that is not part of the program")
            | some gm =>
              .call (.exec gm (entryFrame gm []) h2) .void (fun _ h3 => .done (.returned none (h3.markDone c)))
                (fun a h3 => initFailureNext P (·.failed) c [.ref (.addr a)] h3))
        (fun a h2 =>
          bif P.classes.canFail failDepth c then initFailureNext P (·.superFailed) c [.ref (.addr a)] h2
          else .done (.unsupported "a failed initialisation before a class whose initialisation cannot fail"))

/-- `sysStep`. -/
def sysNext (P : Program) (e : SysExn) (msg : SysMsg) (h : Heap) : Next :=
  match P.sys e with
  | none => .done (.unsupported "the class of an exception raised by the JVM is not part of the program")
  | some info =>
    .ok (.init info.cls h) fun h1 =>
      match msg with
      | .none =>
        .ok (.invoke (.special info.init0) [.ref (.addr h1.size)]
              (h1.alloc (.obj info.cls (P.fieldsOf info.cls))))
          (fun h3 => .done (.threw h1.size h3)) [.ref (.addr h1.size)]
      | .text s =>
        .ok (.invoke (.special info.init1)
              [.ref (.addr h1.size), .ref (.addr ((h1.alloc (.obj info.cls (P.fieldsOf info.cls))).newString s).1)]
              ((h1.alloc (.obj info.cls (P.fieldsOf info.cls))).newString s).2)
          (fun h3 => .done (.threw h1.size h3)) [.ref (.addr h1.size)]
      | .opaque =>
        .ok (.invoke (.special info.init1)
              [.ref (.addr h1.size), .ref (.addr (h1.size + 1))]
              ((h1.alloc (.obj info.cls (P.fieldsOf info.cls))).alloc
                (.opaque "the detail message of an exception raised by the JVM")))
          (fun h3 => .done (.threw h1.size h3)) [.ref (.addr h1.size)]

/-- One step of a request. -/
def stepNext (P : Program) : Req → Next
  | .exec m fr h => execNext P m fr h
  | .invoke t args h => invokeNext P t args h
  | .init c h => initNext P c h
  | .sys e msg h => sysNext P e msg h

/-! ### They are the steps of `JVM.run` -/

theorem interp_dispatch (k : Req → Option Outcome) (P : Program) (h : Heap) (a : Nat) (d : Next) (f : Nat → Next)
    (rows : List (Option Nat × Nat)) :
    (dispatch P h a d f rows).interp k = dispatch P h a (d.interp k) (fun t => (f t).interp k) rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨c, t⟩ := row
    cases c with
    | none => rfl
    | some c =>
      simp only [dispatch]
      cases P.catches h a c
      · exact ih
      · rfl

theorem interp_catchNext (k : Req → Option Outcome) (P : Program) (m : Method) (fr : Frame) (a : Nat) (h : Heap) :
    (catchNext P m fr a h).interp k = catchAt P m fr k a h := by
  unfold catchNext catchAt
  rw [interp_dispatch]
  simp only [Next.interp_req]
  rfl

theorem interp_next (k : Req → Option Outcome) (P : Program) (m : Method) (fr : Frame) (r : StepResult) :
    (r.toNext P m fr).interp k = r.resume P m fr k := by
  induction r with
  | next fr' h => simp only [StepResult.toNext, StepResult.resume, Next.interp_req]
  | done o => rfl
  | raise a h => simp only [StepResult.toNext, StepResult.resume, interp_catchNext]
  | sys e msg h =>
    simp only [StepResult.toNext, StepResult.resume, Next.interp_threw, interp_catchNext]
  | call t args ret fr' h =>
    simp only [StepResult.toNext, StepResult.resume, Next.interp_call, Next.interp_req, interp_catchNext]
  | init c h f ih =>
    simp only [StepResult.toNext, StepResult.resume, Next.interp_call, ih, interp_catchNext]

theorem interp_execNext (k : Req → Option Outcome) (P : Program) (m : Method) (fr : Frame) (h : Heap) :
    (execNext P m fr h).interp k = execStep P k m fr h := by
  unfold execNext execStep
  cases m.code[fr.pc]? with
  | none => rfl
  | some i => exact interp_next k P m fr _

theorem interp_enterNext (k : Req → Option Outcome) (P : Program) (g : Nat) (args : List Value) (h1 : Heap) :
    (enterNext P g args h1).interp k =
      (match P.methods g with
       | none => some (.unsupported "call of a method that is not part of the program")
       | some gm =>
         bif gm.native then
           (match P.native P.classes gm.name args h1 with
            | .ret v h2 => some (.returned v h2)
            | .sys e msg h2 => k (.sys e msg h2)
            | .call t' args' h2 => k (.invoke t' args' h2)
            | .init c h2 => k (.init c h2)
            | .fail o => some o)
         else k (.exec gm (entryFrame gm args) h1)) := by
  unfold enterNext
  cases P.methods g with
  | none => rfl
  | some gm =>
    simp only
    cases gm.native
    · simp only [Bool.cond_false, Next.interp_req]
    · simp only [Bool.cond_true]
      cases P.native P.classes gm.name args h1 <;> simp only [Next.interp_req, Next.interp_frame] <;> rfl

theorem interp_invokeNext (k : Req → Option Outcome) (P : Program) (t : Target) (args : List Value) (h : Heap) :
    (invokeNext P t args h).interp k = invokeStep P k t args h := by
  unfold invokeNext invokeStep
  cases resolve P t args h with
  | fail o => rfl
  | npe => simp only [Next.interp_req]
  | ok ci g =>
    cases ci with
    | none => simp only [interp_enterNext, thenOk]; rfl
    | some c => simp only [Next.interp_ok, interp_enterNext]; rfl

theorem interp_initAllNext (k : Req → Option Outcome) (cs : List Nat) (h : Heap) (g : Heap → Next)
    (gx : Nat → Heap → Next) :
    (initAllNext cs h g gx).interp k =
      thenCall (initAll (fun s h' => k (.init s h')) cs h) .void (fun _ h' => (g h').interp k)
        (fun a h' => (gx a h').interp k) := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih =>
    simp only [initAllNext, initAll, Next.interp]
    cases k (.init c h) with
    | none => rfl
    | some o =>
      cases o with
      | returned rv h' => exact ih h'
      | threw a h' => rfl
      | unsupported w => rfl
      | stuck => rfl
      | exited st h' => rfl

theorem interp_thrownNext (k : Req → Option Outcome) (r : Req) : (thrownNext r).interp k = thrown (k r) := by
  unfold thrownNext thrown
  simp only [Next.interp]
  cases k r with
  | none => rfl
  | some o => cases o <;> rfl

theorem interp_initFailureNext (k : Req → Option Outcome) (P : Program) (how : InitFail → Nat) (c : Nat)
    (args : List Value) (h : Heap) :
    (initFailureNext P how c args h).interp k = initFailure P k how c args h := by
  unfold initFailureNext initFailure
  cases P.initFail with
  | none => rfl
  | some f => exact interp_thrownNext k _

theorem interp_initNext (k : Req → Option Outcome) (P : Program) (c : Nat) (h : Heap) :
    (initNext P c h).interp k = initStep P k c h := by
  unfold initNext initStep
  cases P.classes c with
  | none => rfl
  | some C =>
    simp only
    cases h.started c
    · simp only [Bool.cond_false]
      cases (P.classes.canFail failDepth c && h.initFailed c)
      · simp only [Bool.cond_false, interp_initAllNext]
        congr 1
        · funext _ h2
          cases C.clinit with
          | none => rfl
          | some g =>
            simp only
            cases P.methods g with
            | none => rfl
            | some gm =>
              simp only [Next.interp_call, interp_initFailureNext]
              rfl
        · funext a h2
          cases P.classes.canFail failDepth c
          · rfl
          · simp only [Bool.cond_true, interp_initFailureNext]
      · simp only [Bool.cond_true, interp_initFailureNext]
    · rfl

theorem interp_sysNext (k : Req → Option Outcome) (P : Program) (e : SysExn) (msg : SysMsg) (h : Heap) :
    (sysNext P e msg h).interp k = sysStep P k e msg h := by
  unfold sysNext sysStep
  cases P.sys e with
  | none => rfl
  | some info =>
    simp only [Next.interp_ok]
    congr 1
    funext h1
    cases msg <;> simp only [Next.interp_ok] <;> rfl

/-- `run` carries out a request by taking its step and carrying out the sub-requests with
    one unit of budget less. -/
theorem run_succ (P : Program) (n : Nat) (r : Req) : run P (n + 1) r = (stepNext P r).interp (run P n) := by
  cases r with
  | exec m fr h => simp only [run, stepNext, interp_execNext]
  | invoke t args h => simp only [run, stepNext, interp_invokeNext]
  | init c h => simp only [run, stepNext, interp_initNext]
  | sys e msg h => simp only [run, stepNext, interp_sysNext]

end JVM
