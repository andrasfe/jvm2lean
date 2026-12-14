/-
  JVM/Threads.lean — several threads.

  TRUSTED.  A machine in which every thread has its work as data: the request it is carrying
  out (or the outcome it is about to hand back) and a stack of continuations.  One step of
  the machine is one step of one thread — `JVM.stepNext`, the step of `JVM.run` (see
  `JVM/Steps.lean`: on one thread the machine does what `run` does) — and the environment
  says whose turn it is (`"schedule"`), so a statement proved for every environment holds
  for every interleaving of the threads' steps.

  What the JVM does for threads and `java.lang.Thread` leaves to native code is here:
    * starting a thread (`Thread.start0`): its work is a call of `run()`; when that ends the
      JVM calls `Thread.exit()` (after `dispatchUncaughtException` if `run` threw), marks the
      thread terminated and wakes the threads waiting on the `Thread` object (`join`);
    * monitors: a thread that wants a monitor another thread holds is blocked (JVMS §6.5
      `monitorenter`); every thread has its own entry counts, so the one-thread rules for
      `monitorexit`, `Thread.holdsLock`, `notify` apply to the running thread unchanged;
    * `Object.wait` / `notify` / `notifyAll`, `Unsafe.park` / `unpark`, `Thread.sleep`,
      `yield`, `interrupt` (JLS §17.2).  A waiting or parked thread may wake up without a
      reason (JLS §17.2.1 "spurious wake-ups"; `LockSupport.park`): the environment may
      schedule it;
    * class initialisation (JVMS §5.5): a thread that needs a class another thread is
      initialising waits for it.
  Time is not modelled: a sleeping thread, or one waiting with a time-out, may go on whenever
  it is scheduled.

  The outcome of the machine is the outcome of the first thread's work; what other threads
  do after that is not part of it.
-/
import JVM.Steps
import JVM.Native

namespace JVM

/-- Where a thread is in a method: the method (`owner.name:descriptor`) and the index of the
    instruction that waits for the work above (`nativeSite` in a native method). -/
abbrev Site := String × Nat

/-- A frame of a thread's stack: what happens to the outcome of the work above it. -/
inductive Kont where
  /-- A continuation of the one-thread semantics; `site`: of the instruction (or native
      method) that is carried on with. -/
  | fn (k : Outcome → Next) (site : Option Site) (keeps : List Value)
  /-- The initialisation of class `c` by this thread ends here. -/
  | endInit (c : Nat)
  /-- `run()` of a started thread ends here. -/
  | endRun
  /-- `dispatchUncaughtException` ends here. -/
  | endUncaught
  /-- `Thread.exit()` ends here, and with it the thread. -/
  | endExit

/-- What a thread does next: carry out a request, or hand an outcome to the frame on top. -/
inductive Pending where
  | req (r : Req)
  | out (o : Outcome)

/-! A request or an outcome a thread has pending is kept without its heap: when the thread
goes on, the heap is the configuration's (`Req.setHeap`, `Outcome.setHeap`), which other
threads may have changed in between. -/

def Req.setHeap (h : Heap) : Req → Req
  | .exec m fr _ => .exec m fr h
  | .invoke t args _ => .invoke t args h
  | .init c _ => .init c h
  | .sys e msg _ => .sys e msg h

def Req.heap : Req → Heap
  | .exec _ _ h => h
  | .invoke _ _ h => h
  | .init _ h => h
  | .sys _ _ h => h

def Outcome.setHeap (h : Heap) : Outcome → Outcome
  | .returned v _ => .returned v h
  | .threw a _ => .threw a h
  | o => o

/-- The request, as a thread keeps it while it is pending. -/
def Pending.ofReq (r : Req) : Pending := .req (r.setHeap {})

/-- The outcome, as a thread keeps it while it is pending. -/
def Pending.ofOut (o : Outcome) : Pending := .out (o.setHeap {})

inductive ThreadStatus where
  | runnable
  /-- Wants the monitor of the object at `a`. -/
  | blocked (a : Nat)
  /-- Wants class `c`, which another thread is initialising. -/
  | blockedInit (c : Nat)
  /-- In `accept`, `read`, `write` or `poll` on socket `n`, waiting for `events` (1: something
      to read; 4: room to write); `timed`: `poll` with a time-out. -/
  | blockedFd (n : Nat) (events : Nat) (timed : Bool)
  /-- In a selector's `poll` on these sockets, each with the events waited for (16: a kqueue,
      for whatever is registered with it). -/
  | blockedFds (fds : List (Nat × Nat)) (timed : Bool)
  /-- In `Object.wait` on the object at `a`, having given up `count` entries of its monitor. -/
  | waiting (a count : Nat) (timed : Bool)
  /-- Left the wait set of `a` (`notified`: by `notify`; otherwise by an interrupt, the
      time-out or for no reason) and needs the monitor back. -/
  | waking (a count : Nat) (notified : Bool)
  | parked (timed : Bool)
  | sleeping
  | terminated
deriving DecidableEq

structure ThreadRec where
  /-- The `java.lang.Thread` object. -/
  obj : Nat
  pending : Pending
  stack : List Kont
  status : ThreadStatus := .runnable
  /-- The monitors the thread holds, with entry counts (while it is not the running thread). -/
  locks : List (Nat × Nat) := []
  /-- The permit of `LockSupport`. -/
  permit : Bool := false
  /-- `Thread.scopedValueCache()`. -/
  scopedCache : Ref := .null
  /-- While it sleeps, waits or is parked with a time-out: what `Heap.waited` is when its
      time is up. -/
  deadline : Nat := 0
  /-- How often it has had to wait for a monitor that another thread held, and how often it
      has waited, been parked or slept (the JVM's counts, for `ThreadInfo`). -/
  blocked : Nat := 0
  waited : Nat := 0

structure Config where
  threads : Array ThreadRec
  /-- The running thread. `heap.locks` and the JVM's "current thread" are its. -/
  cur : Nat := 0
  heap : Heap
  /-- Classes being initialised, with the thread that does it. -/
  initing : List (Nat × Nat) := []
  /-- The JVM's records of stacks (`Throwable.fillInStackTrace`), by the address of the
      throwable: the frames, innermost first, and whether the program's callers follow (the
      record was made on the first thread). -/
  traces : List (Nat × List Site × Bool) := []

/-- Values of `Thread.FieldHolder.threadStatus` (HotSpot's `JavaThreadStatus`). -/
def ThreadStatus.code : ThreadStatus → Nat
  | .runnable => 5
  | .blocked _ => 1025
  | .blockedInit _ => 401
  -- (a thread in a system call is RUNNABLE to Java)
  | .blockedFd _ _ _ => 5
  | .blockedFds _ _ => 5
  | .waiting _ _ false => 401
  | .waiting _ _ true => 417
  | .waking _ _ _ => 1025
  | .parked false => 657
  | .parked true => 673
  | .sleeping => 225
  | .terminated => 2

/-- Record in the `Thread` object at `t` what the JVM records about its state. -/
def Heap.setThreadStatus (h : Heap) (P : ClassTable) (t : Nat) (s : ThreadStatus) : Heap :=
  h.setThreadStatusCode P t s.code

/-- Is the `Thread` object's interrupt status set? -/
def Heap.interrupted (h : Heap) (P : ClassTable) (t : Nat) : Bool :=
  match h.field? P t "interrupted" with
  | some (.int v) => decide (v ≠ 0#32)
  | _ => false

namespace Config

def thread? (cfg : Config) (i : Nat) : Option ThreadRec := cfg.threads[i]?

def setThread (cfg : Config) (i : Nat) (t : ThreadRec) : Config :=
  { cfg with threads := cfg.threads.setIfInBounds i t }

def modifyThread (cfg : Config) (i : Nat) (f : ThreadRec → ThreadRec) : Config :=
  match cfg.threads[i]? with
  | some t => cfg.setThread i (f t)
  | none => cfg

/-- The index of the thread whose `Thread` object is at `a`. -/
def indexOf? (cfg : Config) (a : Nat) : Option Nat :=
  (List.range cfg.threads.size).find? fun i =>
    match cfg.threads[i]? with
    | some t => decide (t.obj = a)
    | none => false

/-- Does a thread other than `i` hold the monitor of the object at `a`?  (The running
    thread's entries are in the heap, those of the others in their records.) -/
def heldByOther (cfg : Config) (i a : Nat) : Bool :=
  (List.range cfg.threads.size).any fun j =>
    !decide (j = i) &&
    (bif decide (j = cfg.cur) then decide (0 < cfg.heap.lockCount a)
     else match cfg.threads[j]? with
          | some t => (t.locks.lookup a).isSome
          | none => false)

/-- Set the status of thread `i`, in the machine and in its `Thread` object. -/
def setStatus (cfg : Config) (P : Program) (i : Nat) (s : ThreadStatus) : Config :=
  match cfg.threads[i]? with
  | some t =>
    { cfg.setThread i { t with status := s
                             , blocked := t.blocked + (match s with | .blocked _ => 1 | _ => 0)
                             , waited := t.waited + (match s with | .waiting _ _ _ => 1 | .parked _ => 1 | .sleeping => 1 | _ => 0) }
      with heap := cfg.heap.setThreadStatus P.classes t.obj s }
  | none => cfg

/-- Why a thread can take a step. -/
inductive Ready where
  /-- It is runnable, or what it was blocked on is free. -/
  | now
  /-- It sleeps, or waits or is parked with a time-out: it goes on when the time is up. -/
  | timed
  /-- It waits or is parked without a time-out: it can only wake up without a reason. -/
  | spurious
deriving DecidableEq

/-- Can thread `i` take a step, and why? -/
def readiness (cfg : Config) (P : Program) (i : Nat) : Option Ready :=
  match cfg.threads[i]? with
  | none => none
  | some t =>
    match t.status with
    | .runnable => some .now
    | .sleeping => bif cfg.heap.interrupted P.classes t.obj then some .now else some .timed
    | .blocked a => bif cfg.heldByOther i a then none else some .now
    | .blockedInit c => bif (cfg.initing.lookup c).isSome then none else some .now
    -- (a reader at a socket to which something may come from outside the program: when the
    -- environment lets it look again)
    | .blockedFd n events timed =>
      bif cfg.heap.sockWakes n events then some .now else bif timed then some .timed
      else bif decide (events % 2 = 1) && cfg.heap.takesForeign n then some .spurious else none
    | .blockedFds fds timed =>
      bif (cfg.heap.waitedFds fds).any fun x => cfg.heap.sockWakes x.1 x.2 then some .now else bif timed then some .timed
      else bif (cfg.heap.waitedFds fds).any fun x => decide (x.2 % 2 = 1) && cfg.heap.takesForeign x.1 then some .spurious else none
    | .waiting _ _ timed =>
      bif cfg.heap.interrupted P.classes t.obj then some .now else bif timed then some .timed else some .spurious
    | .waking a _ _ => bif cfg.heldByOther i a then none else some .now
    | .parked timed =>
      bif t.permit || cfg.heap.interrupted P.classes t.obj then some .now
      else bif timed then some .timed else some .spurious
    | .terminated => none

end Config

/-! ### Whose turn it is -/

/-- `x` before the first element whose key is not less. -/
def insertByKey (key : Nat → Nat) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => bif decide (key x ≤ key y) then x :: y :: ys else y :: insertByKey key x ys

/-- The list in the order of the keys (elements with the same key stay in their order). -/
def sortByKey (key : Nat → Nat) (l : List Nat) : List Nat := l.foldr (insertByKey key) []

/-- When the time of thread `i` is up, should it wait for a time-out. -/
def Config.deadlineOf (cfg : Config) (i : Nat) : Nat :=
  match cfg.threads[i]? with
  | some t => t.deadline
  | none => 0

/-- Thread `i`, which waits for a time-out and for which nothing else has happened, goes on
    (`timed`): its time is up, so at least that much time has passed. -/
def Config.timeUp (cfg : Config) (timed : Bool) (i : Nat) : Config :=
  bif timed then { cfg with heap := cfg.heap.waitedTo (cfg.deadlineOf i) } else cfg

/-- Make thread `j` the running thread: the heap gets its monitors and it becomes the JVM's
    current thread. -/
def Config.switchTo (cfg : Config) (j : Nat) : Config :=
  bif decide (j = cfg.cur) then cfg
  else
    match cfg.threads[j]? with
    | none => cfg
    | some t =>
      let cfg1 := cfg.modifyThread cfg.cur fun c => { c with locks := cfg.heap.locks }
      { cfg1 with cur := j,
                  heap := { cfg1.heap with locks := t.locks, thread := some t.obj } }

/-- The threads that can take a step: those that are ready, then those whose time-out may be
    up, then those that could only wake up without a reason.  The environment picks one by
    its position in this list (it is told how many there are of each kind, and where the
    running thread is among the ready ones).  Time passes: if no thread is ready, one that
    waits for a time-out goes on.  If all a program has left are threads that wait or are
    parked without a time-out, it is stuck for good, unless the environment wakes one.
    Where there is no choice the environment is not asked.  `none`: no thread runs. -/
def Config.pick (env : Env) (P : Program) (cfg : Config) : Option Config :=
  -- (what each thread can do, looked at once)
  let all := (List.range cfg.threads.size).map fun i => (i, cfg.readiness P i)
  let ready := (all.filter fun p => p.2 == some .now).map (·.1)
  -- (those that wait for a time-out: the one whose time is up first, first)
  let timed := sortByKey cfg.deadlineOf ((all.filter fun p => p.2 == some .timed).map (·.1))
  let spurious := (all.filter fun p => p.2 == some .spurious).map (·.1)
  let cands := ready ++ timed ++ spurious
  -- may the environment let nothing happen?
  let idle := ready.isEmpty && timed.isEmpty
  match cands with
  | [] => none
  | [i] => bif idle then
             (match cfg.heap.answerUnlogged env "schedule" [0#64, 0#64, 1#64, 0#64] with
              | (x, h) => bif agrees x then some ({ cfg with heap := h }.switchTo i) else none)
           else some ((cfg.timeUp (timed.contains i) i).switchTo i)
  | _ =>
    let pos := (ready.idxOf? cfg.cur).getD ready.length
    let (a, h) := cfg.heap.answerUnlogged env "schedule" [u64 ready.length, u64 timed.length, u64 spurious.length, u64 pos]
    let a := a.toNat
    match cands[a % (cands.length + (bif idle then 1 else 0))]? with
    | some i => some (({ cfg with heap := h }.timeUp (timed.contains i) i).switchTo i)
    | none => none

/-! ### What the machine does itself -/

/-- The id of the method `name` with `n` parameters that class `c` declares. -/
def methodNamed (refl : Meta) (c : Nat) (name : String) (n : Nat) : Option Nat :=
  ((refl.execs c).find? fun e => e.name == name && e.params.length == n).bind (·.id)

/-- A request that throws a new `InterruptedException` with this message (`none`: without one),
    by way of `jvm2lean/Boot.interruptedException`. -/
def interruptedReq (refl : Meta) (msg : Option String) (h : Heap) : Option Req :=
  match refl.classNamed "jvm2lean/Boot" with
  | some b =>
    (match msg with
     | some s =>
       (refl.declared b "interruptedException:(Ljava/lang/String;)V").map fun g =>
         .invoke (.static b g) [.ref (.addr (h.newString s).1)] (h.newString s).2
     | none =>
       (refl.declared b "interrupted:(Ljava/lang/String;)V").map fun g => .invoke (.static b g) [.ref .null] h)
  | none => none

/-- The result of a step of the running thread: the machine goes on, or the program has its outcome. -/
abbrev Stepped := Except Outcome Config

/-- The heap is the one the outcome carries, if it carries one. -/
def Config.withHeapOf (c : Config) : Outcome → Config
  | .returned _ h => { c with heap := h }
  | .threw _ h => { c with heap := h }
  | _ => c

/-- The running thread hands `o` back to its caller. -/
def Config.finish (cfg : Config) (o : Outcome) : Stepped :=
  .ok ((cfg.modifyThread cfg.cur fun t => { t with pending := .ofOut o }).withHeapOf o)

/-- The running thread's next work is request `r` (in the heap `r` carries). -/
def Config.continueWith (cfg : Config) (r : Req) : Stepped :=
  .ok { cfg.modifyThread cfg.cur (fun t => { t with pending := .ofReq r }) with heap := r.heap }

def Config.returnVoid (cfg : Config) : Stepped := cfg.finish (.returned none cfg.heap)

/-- The running thread's native method has done its work: this is the result. -/
def Config.afterNative (cfg : Config) (r : NativeResult) : Stepped :=
  match r with
  | .ret v h => { cfg with heap := h }.finish (.returned v h)
  | .sys e msg h => { cfg with heap := h }.continueWith (.sys e msg h)
  | .call t args h => { cfg with heap := h }.continueWith (.invoke t args h)
  | .init c h => { cfg with heap := h }.continueWith (.init c h)
  | .fail o => .error o

/-- The running thread is in the native method `own` while something is done for it: the
    method has a frame, which the stack trace of an exception raised there begins with
    (`java.lang.Object.wait0(Native Method)`). -/
def Config.inNative (cfg : Config) (own : String) : Config :=
  cfg.modifyThread cfg.cur fun t => { t with stack := .fn .done (some (own, nativeSite)) [] :: t.stack }

/-- The JVM raises an exception in the native method `own` of the running thread. -/
def Config.raiseSys (cfg : Config) (own : String) (e : SysExn) (msg : SysMsg) : Stepped :=
  (cfg.inNative own).continueWith (.sys e msg cfg.heap)

def Config.raiseInterrupted (cfg : Config) (own : String) (refl : Meta) (msg : Option String) : Stepped :=
  match interruptedReq refl msg cfg.heap with
  | some r => (cfg.inNative own).continueWith r
  | none => .error (.unsupported "InterruptedException: its class is not part of the program")

/-- The threads in the wait set of the object at `a`. -/
def Config.waiters (cfg : Config) (a : Nat) : List Nat :=
  (List.range cfg.threads.size).filter fun i =>
    match cfg.threads[i]? with
    | some t => (match t.status with | .waiting b _ _ => decide (b = a) | _ => false)
    | none => false

/-- Wake the threads in the wait set of the object at `a`: all of them, or the one at position
    `which` among them. -/
def Config.wake (cfg : Config) (P : Program) (a : Nat) (which : Option Nat) : Config :=
  let waiters := cfg.waiters a
  let chosen := match which with
    | none => waiters
    | some k => (waiters[k % max waiters.length 1]?).toList
  chosen.foldl (fun c i =>
    match c.threads[i]? with
    | some t =>
      (match t.status with
       | .waiting b n _ => c.setStatus P i (.waking b n true)
       | _ => c)
    | none => c) cfg

/-- The sites of the frames of thread `i`, innermost first. -/
def Config.sites (cfg : Config) (i : Nat) : List Site :=
  match cfg.threads[i]? with
  | some t => t.stack.filterMap fun k => match k with | .fn _ site _ => site | _ => none
  | none => []

/-- The frames the JVM records for the throwable at `a` when the stack is `sites` (HotSpot's
    `java_lang_Throwable::fill_in_stack_trace`): without the frames of `fillInStackTrace` and
    of the constructors of the throwable's classes on top, without hidden frames (of classes
    the JVM generates at run time, of methods marked `@Hidden`, of the translator's helper
    classes, and of the JVM's linkers of method handles), and at most 1024
    (`MaxJavaStackTraceDepth`). -/
def traceOf (refl : Meta) (P : Program) (h : Heap) (a : Nat) (sites : List Site) : List Site :=
  let isA := fun (key : String) =>
    match refl.classNamed (keyOwner key), h.get? a with
    | some c, some (.obj tc _) => P.isSub tc c
    | _, _ => false
  let hidden := fun (key : String) =>
    keyOwner key == "jvm2lean/Boot" ||
    -- (the JVM's linkers of method handles are not methods with frames)
    (keyOwner key == "java/lang/invoke/MethodHandle" && (keyName key == "invokeBasic" || (keyName key).startsWith "linkTo")) ||
    keyOwner key == "java/lang/ModelInit" ||
    (match refl.classNamed (keyOwner key) with
     | some c => refl.hiddenFrame c (keyMember key) || (match P.classes c with | some C => C.hidden | none => false)
     | none => false)
  let s1 := sites.dropWhile fun s => keyName s.1 == "fillInStackTrace" && isA s.1
  let s2 := s1.dropWhile fun s => keyName s.1 == "<init>" && isA s.1
  (s2.filter fun s => !hidden s.1).take 1024

/-- The record of the stack that belongs to the object the JVM stored in the field
    `backtrace` of a throwable. -/
def Config.traceFor (cfg : Config) (P : Program) (b : Nat) : Option (List Site × Bool) :=
  (cfg.traces.find? fun e =>
    match cfg.heap.field? P.classes e.1 "backtrace" with
    | some (.ref (.addr b')) => decide (b' = b)
    | _ => false).map (·.2)

/-- The frames of the program's callers that a record ends with. -/
def callersOf (env : Env) (tr : List Site × Bool) : List CallerFrame :=
  bif tr.2 then env.callers.take (1024 - tr.1.length) else []

def fillInStackTraceKey : String := "java/lang/Throwable.fillInStackTrace:(I)Ljava/lang/Throwable;"
def elementsOfKey : String := "java/lang/StackTraceElement.of:(Ljava/lang/Object;I)[Ljava/lang/StackTraceElement;"

/-! ### Stack walks (`java.lang.StackWalker`)

The JVM's part of a stack walk (HotSpot: stackwalk.cpp): `callStackWalk` fills the buffer the
JDK made with the first frames and calls `doStackWalk`, which consumes them and asks for more
with `fetchStackFrames`.  The frames are those of the thread, innermost first, below the frames
of the stack walker itself.  A walk in progress is recorded in the heap by the walker object:
how deep the stack was when it began (`stack walk <walker> depth`) and how many of its frames
have been dealt with (`stack walk <walker> next`). -/

/-- Is the frame at this site one of the stack walker's own (which a walk starts below)? -/
def walkerFrame (refl : Meta) (P : Program) (key : String) : Bool :=
  match refl.classNamed (keyOwner key), refl.classNamed "java/lang/StackStreamFactory$AbstractStackWalker" with
  | some c, some w =>
    decide (c = w) || refl.classNamed "java/lang/StackWalker" == some c ||
      (match P.classes c with | some C => C.super == some w | none => false)
  | _, _ => false

/-- Does the JVM hide the frame of this method from a walk (a method marked `@Hidden`, a class
    the JVM generates at run time; in the model also its own helper classes and the linkers of
    method handles)? -/
def hiddenSite (refl : Meta) (P : Program) (key : String) : Bool :=
  keyOwner key == "jvm2lean/Boot" ||
  (keyOwner key == "java/lang/invoke/MethodHandle" && (keyName key == "invokeBasic" || (keyName key).startsWith "linkTo")) ||
    keyOwner key == "java/lang/ModelInit" ||
  (match refl.classNamed (keyOwner key) with
   | some c => refl.hiddenFrame c (keyMember key) || (match P.classes c with | some C => C.hidden | none => false)
   | none => false)

/-- Does the JVM pass over the frame of this method when it looks for the caller of a
    caller-sensitive method (HotSpot: `Method::is_ignored_by_security_stack_walk` —
    `Method.invoke`, the classes that carry out reflective calls, the JVM's own frames for
    method handles; in the model, for the last, the frames of the JDK's interpreter of lambda
    forms and of the model's class that runs it)? -/
def securityIgnored (refl : Meta) (P : Program) (key : String) : Bool :=
  (keyOwner key == "java/lang/reflect/Method" && keyName key == "invoke") ||
  keyOwner key == "java/lang/invoke/ModelHandles" || keyOwner key == "jvm2lean/Boot" ||
  (keyOwner key == "java/lang/invoke/MethodHandle" && (keyName key == "invokeBasic" || (keyName key).startsWith "linkTo")) ||
  (match refl.classNamed (keyOwner key), refl.classNamed "jdk/internal/reflect/MethodAccessorImpl" with
   | some c, some acc => decide (c = acc) || P.classes.isSub c acc
   | _, _ => false) ||
  (match refl.classNamed (keyOwner key) with
   | some c => refl.hiddenFrame c (keyMember key)
   | none => false)

/-- The descriptor of a method as the class file has it. -/
def execDescriptor (P : Program) (e : ExecMeta) : Option String :=
  match allSome e.params, e.ret with
  | some ps, some r => some ("(" ++ String.join (ps.map P.classes.descOf) ++ ")" ++ P.classes.descOf r)
  | _, _ => none

/-- Fill the frame object at `f` for the frame at `site` (`JavaFrameStream::fill_frame`): with
    `classOnly`, its class and the method's flags; else a `ResolvedMethodName` for the method,
    the flags, and where the frame is in the method — and (which the JVM does when asked,
    `StackFrameInfo.expandStackFrameInfo`) the method's name and descriptor. -/
def fillWalkFrame (refl : Meta) (P : Program) (h : Heap) (f : Nat) (site : Site) (classOnly : Bool) : Option Heap :=
  match refl.classNamed (keyOwner site.1) with
  | none => none
  | some c =>
    let name := keyName site.1
    let desc := String.ofList (((keyMember site.1).toList.dropWhile (· != ':')).drop 1)
    let e := (refl.execs c).find? fun x => x.name == name && execDescriptor P x == some desc
    let mods := match e with | some x => x.modifiers % 8192 | none => 0
    let flags := mods + (bif name == "<init>" then 131072 else 65536) +
      (bif (match e with | some x => x.callerSensitive | none => false) then 1048576 else 0) +
      (bif hiddenSite refl P site.1 then 4194304 else 0)
    let cl := h.mirror P.classes (.cls c)
    let old := match cl.2.field? P.classes f "flags" with | some (.int v) => v.toNat | _ => 0
    let h1 := cl.2.setFieldOf P.classes f "flags" (.int (BitVec.ofNat 32 (old ||| flags)))
    bif classOnly then some (h1.setFieldOf P.classes f "classOrMemberName" (.ref (.addr cl.1)))
    else
      (match refl.classNamed "java/lang/invoke/ResolvedMethodName" with
       | some rc =>
         let rm := h1.size
         let h2 := h1.alloc (.obj rc (P.classes.setField rc (P.classes.fieldsOf rc) "vmholder" (.ref (.addr cl.1))))
         let nm := h2.intern name
         let ty := nm.2.newString desc
         some ((((ty.2.setFieldOf P.classes f "classOrMemberName" (.ref (.addr rm))).setFieldOf P.classes f "name" (.ref (.addr nm.1))).setFieldOf
                  P.classes f "type" (.ref (.addr ty.1))).setFieldOf P.classes f "bci" (.int (BitVec.ofNat 32 site.2)))
       | none => none)

/-- Fill the frame object at `f` for a frame of the program's caller: the method's name is
    known; its class is the class of that name if the program has it, and otherwise an object
    of which only the identity is known (as is the method's type). -/
def fillCallerFrame (refl : Meta) (P : Program) (h : Heap) (f : Nat) (cf : CallerFrame) (classOnly : Bool) : Option Heap :=
  let cl : Nat × Heap :=
    match refl.classNamed (cf.declaringClass.replace "." "/") with
    | some c => h.mirror P.classes (.cls c)
    | none => (h.size, h.alloc (.opaque "the class of a frame of the program's caller"))
  let old := match cl.2.field? P.classes f "flags" with | some (.int v) => v.toNat | _ => 0
  let flags := 65536 + (bif decide (cf.lineNumber = -2) then 256 else 0)
  let h1 := cl.2.setFieldOf P.classes f "flags" (.int (BitVec.ofNat 32 (old ||| flags)))
  bif classOnly then some (h1.setFieldOf P.classes f "classOrMemberName" (.ref (.addr cl.1)))
  else
    (match refl.classNamed "java/lang/invoke/ResolvedMethodName" with
     | some rc =>
       let rm := h1.size
       let h2 := h1.alloc (.obj rc (P.classes.setField rc (P.classes.fieldsOf rc) "vmholder" (.ref (.addr cl.1))))
       let nm := h2.intern cf.methodName
       let ty := nm.2.size
       let h3 := nm.2.alloc (.opaque "the type of a method of the program's caller")
       some (((h3.setFieldOf P.classes f "classOrMemberName" (.ref (.addr rm))).setFieldOf P.classes f "name" (.ref (.addr nm.1))).setFieldOf
                P.classes f "type" (.ref (.addr ty)))
     | none => none)

/-- Fill up to `count` frame objects of `frames` from index `start` with the frames of the
    thread — those of the program (`stream`), then those of its caller — from position `next`
    on (`StackWalk::fill_in_frames`): hidden frames are passed over unless the mode shows them.
    Gives the heap, the number filled and the new position; `none` if a frame cannot be
    described. -/
def fillWalk (refl : Meta) (P : Program) (mode : Nat) (stream : List Site) (callers : List CallerFrame) (frames : Array Ref)
    (start : Nat) : Nat → Nat → Nat → Nat → Heap → Option (Heap × Nat × Nat)
  | 0, _, filled, next, h => some (h, filled, next)
  | fuel + 1, count, filled, next, h =>
    bif decide (count ≤ filled) then some (h, filled, next)
    else
      match stream[next]? with
      | some site =>
        bif decide ((mode / 32) % 2 = 0) && hiddenSite refl P site.1 then
          fillWalk refl P mode stream callers frames start fuel count filled (next + 1) h
        else
          (match frames[start + filled]? with
           | some (.addr f) =>
             (match fillWalkFrame refl P h f site (decide ((mode / 2) % 2 = 1)) with
              | some h' => fillWalk refl P mode stream callers frames start fuel count (filled + 1) (next + 1) h'
              | none => none)
           | _ => none)
      | none =>
        (match callers[next - stream.length]?, frames[start + filled]? with
         | some cf, some (.addr f) =>
           (match fillCallerFrame refl P h f cf (decide ((mode / 2) % 2 = 1)) with
            | some h' => fillWalk refl P mode stream callers frames start fuel count (filled + 1) (next + 1) h'
            | none => none)
         | some _, _ => none
         | none, _ => some (h, filled, next))

/-- The call of a reader (`accept`, `read`, `receive`) of thread `me` on socket `n`; `go` is
    the call in the heap after the look or the wait.  First the world outside the program
    may have sent something (`Heap.foreignArrival`).  On a socket that does not block the
    reader looks at what has arrived; on one that blocks it goes on when something is there
    or on its way, and waits otherwise. -/
def Config.readerCall (env : Env) (P : Program) (cfg : Config) (me n : Nat) (go : Heap → NativeResult) : Stepped :=
  let cfgf : Config := { cfg with heap := cfg.heap.foreignArrival env n }
  let run := cfgf.setStatus P me .runnable
  bif (cfgf.heap.sget n "nonblocking").isSome then run.afterNative (go (run.heap.sockArrive env n false))
  else bif cfgf.heap.sockReady n then run.afterNative (go (run.heap.sockAwait env n))
  else .ok (cfgf.setStatus P me (.blockedFd n 1 false))

/-- The frames of the thread with the `Thread` object at `t` as they are now, as a new array
    of `StackTraceElement`: where it runs — in the native method `own` if it is the running
    thread, which asks —, then the methods that wait for it, and below those of the first
    thread the frames of the program's caller; without hidden frames, 1024 at most.  `null`
    for a thread that is not alive or has no frame yet. -/
def Config.framesOf (env : Env) (refl : Meta) (P : Program) (cfg : Config) (own : String) (h : Heap) (t : Nat) :
    Except Outcome (Ref × Heap) :=
  match cfg.indexOf? t, refl.classNamed "java/lang/StackTraceElement" with
  | some j, some ec =>
    (match cfg.threads[j]?, P.classes ec with
     | some x, some EC =>
       let top : List Site := bif decide (j = cfg.cur) then [(own, nativeSite)] else
         (match x.pending with
          | .req (.exec m fr _) => [(m.name, fr.pc)]
          | .req (.invoke tg args' _) =>
            (match resolve P tg args' cfg.heap with
             | .ok _ g => (match P.methods g with
                           | some gm => bif gm.native then [(gm.name, nativeSite)] else []
                           | none => [])
             | _ => [])
          | _ => [])
       let frames := ((top ++ cfg.sites j).filter fun s => !hiddenSite refl P s.1).take 1024
       (match x.status with
        | .terminated => .ok (.null, h)
        | _ =>
          bif frames.isEmpty then .ok (.null, h)
          else
            -- (the elements, then the array of them)
            let made := frames.foldl (fun (acc : Option (Heap × List Ref)) s =>
              acc.bind fun (h', es) =>
                ((h'.alloc (.obj ec EC.fields)).fillFrame refl P.classes h'.size s.1 s.2).map fun h'' => (h'', es ++ [.addr h'.size]))
              (some (h, []))
            -- (a class of the application, for the callers: that of the outermost frame)
            let standIn := (frames.getLast?.bind fun s => refl.classNamed (keyOwner s.1)).getD Cls.object
            let callers := bif decide (j = 0) then env.callers.take (1024 - frames.length) else []
            (match made with
             | some (h1, es) =>
               let all := callers.foldl (fun (acc : Heap × List Ref) f =>
                 ((acc.1.alloc (.obj ec EC.fields)).fillCaller P.classes acc.1.size f standIn, acc.2 ++ [.addr acc.1.size])) (h1, es)
               .ok (.addr all.1.size, all.1.alloc (.rarr (.cls ec) all.2.toArray))
             | none => .error (.unsupported ("a stack trace with a frame of a class that is not part of the program" ++
                 (match frames.find? (fun s => (refl.classNamed (keyOwner s.1)).isNone) with
                  | some s => ": " ++ keyOwner s.1
                  | none => "")))))
     | _, _ => .error .stuck)
  -- (a thread that was never started, or the machine has forgotten)
  | none, _ => .ok (.null, h)
  | _, none => .error (.unsupported "a stack trace in a program without the class StackTraceElement")

/-- The monitors a frame of method `m` has entered and not yet left, at `pc` with the local
    variables `locals`: the objects of the synchronized regions that cover `pc`, the most
    recently entered first.  A region is known by its handler for every exception that gives the
    monitor back, `aload y; monitorexit`: javac's (`astore z` first, JLS §14.19, JVMS §3.14), the
    translator's for the body of a synchronized method (`Transcriber.synchronizedBody`); its
    object is in local `y`.  (An inner region's rows come before an outer one's in the exception
    table.)  The JVM has the frame's monitors in the frame (HotSpot: `javaVFrame::monitors`). -/
def frameMonitors (m : Method) (pc : Nat) (locals : List Value) : List Value :=
  let slots := m.handlers.filterMap fun hd =>
    bif decide (hd.catchType = none) && decide (hd.start ≤ pc) && decide (pc < hd.stop) then
      (match m.code[hd.target]?, m.code[hd.target + 1]?, m.code[hd.target + 2]? with
       | some (Instr.aload y), some Instr.monitorexit, _ => some y
       | some (Instr.astore _), some (Instr.aload y), some Instr.monitorexit => some y
       | _, _, _ => none)
    else none
  slots.eraseDups.map (getLocal locals)

/-- The monitors thread `j` has (`locks`: the entries of each), each with the depth in its stack
    trace (as `framesOf` makes it) of the frame that entered it: innermost frame first, in a frame
    the most recently entered first, and a monitor entered twice once for each (HotSpot:
    `ThreadStackTrace::dump_stack_at_safepoint`, `javaVFrame::locked_monitors`, which leaves out
    the monitor the thread waits on where it comes first in a frame).  `none` when the frames do
    not account for the monitors the thread has, with the entries of the one it waits on that it
    gave up — a frame of code that is not javac's or the translator's — or one of them is
    entered in a frame below `maxDepth` (non-negative): the JVM then finds it in its list of
    monitors in use, which the model does not have. -/
def Config.monitorsHeld (cfg : Config) (refl : Meta) (P : Program) (own : String) (j : Nat)
    (locks : List (Nat × Nat)) (maxDepth : I32) : Option (List (Nat × Nat)) :=
  match cfg.threads[j]? with
  | none => some []
  | some x =>
    -- (the monitor it waits on, and the entries of it it gave up: its frames still have them)
    let waitsOn : Option (Nat × Nat) := match x.status with
      | .waiting a n _ => some (a, n)
      | .waking a n _ => some (a, n)
      | _ => none
    let entered := locks ++ (match waitsOn with | some p => [p] | none => [])
    -- (the frames as `framesOf` has them, with their local variables)
    let top : List (String × Nat × List Value) := bif decide (j = cfg.cur) then [(own, nativeSite, [])] else
      (match x.pending with
       | .req (.exec m fr _) => [(m.name, fr.pc, fr.locals)]
       | .req (.invoke tg args' _) =>
         (match resolve P tg args' cfg.heap with
          | .ok _ g => (match P.methods g with
                        | some gm => bif gm.native then [(gm.name, nativeSite, [])] else []
                        | none => [])
          | _ => [])
       | _ => [])
    let below := x.stack.filterMap fun k => match k with
      | .fn _ (some s) keeps => some (s.1, s.2, keeps)
      | _ => none
    let frames := ((top ++ below).filter fun f => !hiddenSite refl P f.1).take 1024
    let perFrame : List (List Value × Nat) := (frames.zip (List.range frames.length)).map fun (fd : (String × Nat × List Value) × Nat) =>
      let f := fd.1
      (match (refl.classNamed (keyOwner f.1)).bind (fun c => refl.declared c (keyMember f.1)) |>.bind P.methods with
       | some m => bif m.native then [] else frameMonitors m f.2.1 f.2.2
       | none => [], fd.2)
    let all : List (Value × Nat) := perFrame.flatMap fun (md : List Value × Nat) => md.1.map fun v => (v, md.2)
    let addrs := all.filterMap fun p => match p.1 with | .ref (.addr a) => some (a, p.2) | _ => none
    -- (what the JVM lists: in each frame without the monitor waited on where it comes first)
    let listed : List (Nat × Nat) := perFrame.flatMap fun (md : List Value × Nat) =>
      let ms := match waitsOn with
        | some p => md.1.dropWhile fun v => decide (v = Value.ref (.addr p.1))
        | none => md.1
      ms.filterMap fun v => match v with | .ref (.addr a) => some (a, md.2) | _ => none
    bif decide (addrs.length = all.length) &&
        entered.all (fun p => decide ((addrs.filter fun q => decide (q.1 = p.1)).length = p.2)) &&
        addrs.all (fun q => entered.any fun p => decide (p.1 = q.1)) &&
        (maxDepth.slt 0#32 || listed.all fun q => decide (q.2 < maxDepth.toNat)) then
      some listed
    else none

/-! ### A collection, when the program asks for one

`Runtime.gc()`.  The model's JVM has all the memory a run asks for and collects only when the
program asks.  Then what nothing holds — no static field, no frame of a thread, no object
that something holds — may be reclaimed, and the references to it (`java.lang.ref`) are
cleared and put in their queues: which of it the collector reclaims is the environment's, by
the kind of the references (soft, then weak, then phantom), and what it keeps is held with
all it refers to.  Between the weak and the phantom references come the objects that wait
for a finalizer (`FinalReference`, which the JVM makes when `Object`'s constructor returns for
an object of a class with a finalizer: `JVM.created`): one that nothing else holds is held
on, with all it holds, and its reference is put in the queue of the JDK's finalizer thread —
if the collector has found it, which is the environment's too.  A frame holds its local
variables and its operand stack for as long as it is there (as HotSpot's interpreter has it;
compiled code may let go of a variable it does not read again).  Only a reference that is
held itself is cleared or put in a queue. -/

/-- The addresses among some values. -/
def addrsOf (vs : List Value) : List Nat :=
  vs.filterMap fun v => match v with | .ref (.addr a) => some a | _ => none

/-- Which kind of reference an object of class `c` is — 1 soft, 2 weak, 3 phantom, 4 one for
    an object that waits for a finalizer, 0 none — given the four classes of `java.lang.ref`. -/
def refKind (P : ClassTable) (soft weak phantom waits : Option Nat) (c : Nat) : Nat :=
  let is := fun (r : Option Nat) => match r with | some r => decide (c = r) || P.isSub c r | none => false
  bif is soft then 1 else bif is weak then 2 else bif is phantom then 3 else bif is waits then 4 else 0

/-- What a collection knows of `java.lang.ref`: the kind of reference an object of a class is
    (`refKind`), and where a reference has its field `next`. -/
structure RefShape where
  kind : Nat → Nat
  next : Option Nat

/-- Is the reference with fields `fs` no longer active: has a collection found its object
    (`next` is set)?  The reference of an object that waits for its finalizer then holds the
    object like any field, until the finalizer has run and the reference is cleared. -/
def RefShape.found (rs : RefShape) (fs : Array Value) : Bool :=
  match rs.next.bind fun i => fs[i]? with
  | some (.ref (.addr _)) => true
  | _ => false

/-- What the object at `a` holds: its fields or elements, but not what a reference of one of
    the kinds `apart` refers to as such (one that waits for a finalizer: while it is active). -/
def Heap.holds (P : ClassTable) (rs : RefShape) (apart : List Nat) (h : Heap) (a : Nat) : List Nat :=
  match h.get? a with
  | some (.obj c fs) =>
    let k := rs.kind c
    let skip := bif apart.contains k && !(decide (k = 4) && rs.found fs) then P.fieldIdx? c "referent" else none
    fs.toList.zipIdx.filterMap fun p =>
      bif skip == some p.2 then none else (match p.1 with | .ref (.addr x) => some x | _ => none)
  | some (.rarr _ d) => d.toList.filterMap fun r => match r with | .addr x => some x | .null => none
  | _ => []

/-- Mark what is held from the addresses `todo` on (`fuel`: at least the number of addresses
    ever in `todo`). -/
def Heap.mark (P : ClassTable) (rs : RefShape) (apart : List Nat) (h : Heap) : Nat → List Nat → Array Bool → Array Bool
  | 0, _, m => m
  | _, [], m => m
  | n + 1, a :: rest, m =>
    -- (marked already, or no address of the heap)
    bif m.getD a true then Heap.mark P rs apart h n rest m
    else Heap.mark P rs apart h n (h.holds P rs apart a ++ rest) (m.setIfInBounds a true)

/-- What the heap holds by itself: static fields, constant strings, `Class` objects, what the
    JVM keeps under a name (a number under a name that is no address is none), the monitors
    of the running thread. -/
def Heap.roots (h : Heap) : List Nat :=
  h.statics.flatMap (fun p => addrsOf p.2.toList) ++ h.strings.map (·.2) ++ h.mirrors.map (·.2) ++
    h.named.map (·.2) ++ h.failed.map (·.2) ++ h.locks.map (·.1) ++ (match h.thread with | some t => [t] | none => [])

/-- What a thread holds: its `Thread` object, what its frames keep and what it is about to
    work on, the monitors it has or waits for. -/
def ThreadRec.roots (t : ThreadRec) : List Nat :=
  t.obj :: addrsOf (match t.pending with
      | .req (.exec _ fr _) => fr.locals ++ fr.stack
      | .req (.invoke _ args _) => args
      | .req _ => []
      | .out (.returned (some v) _) => [v]
      | .out (.threw a _) => [.ref (.addr a)]
      | .out _ => []) ++
    t.stack.flatMap (fun k => match k with | .fn _ _ keeps => addrsOf keeps | _ => []) ++
    t.locks.map (·.1) ++ (match t.scopedCache with | .addr a => [a] | .null => []) ++
    (match t.status with
     | .blocked a => [a]
     | .waiting a _ _ => [a]
     | .waking a _ _ => [a]
     | _ => [])

/-- The references of one kind that are held themselves (and, if they wait for a finalizer,
    are active) and whose referents are not: each with its referent. -/
def Heap.unheld (P : ClassTable) (rs : RefShape) (h : Heap) (m : Array Bool) (kind : Nat) : List (Nat × Nat) :=
  (List.range h.size).filterMap fun a =>
    match h.get? a with
    | some (.obj c fs) =>
      bif decide (rs.kind c = kind) && m.getD a false && !rs.found fs then
        (match (P.fieldIdx? c "referent").bind fun i => fs[i]? with
         | some (.ref (.addr x)) => bif m.getD x true then none else some (a, x)
         | _ => none)
      else none
    | _ => none

/-- One stage of a collection, for the references of one kind.  Of each object that only they
    refer to, the environment says whether the collector reclaims it; if not, the object is
    held, with what it holds — also through a reference that is only found now, unless its
    kind is one of `apart`, the kinds of the stages to come.  The references to what is
    reclaimed are cleared, all at once.  The state: the heap, the marks, and the references
    cleared so far. -/
def Heap.collectStage (env : Env) (P : ClassTable) (rs : RefShape) (fuel kind : Nat) (apart : List Nat)
    (st : Heap × Array Bool × List Nat) : Heap × Array Bool × List Nat :=
  let cands := st.1.unheld P rs st.2.1 kind
  let said := (cands.map (·.2)).eraseDups.foldl (fun (acc : Heap × Array Bool × List Nat) x =>
    -- (held meanwhile by one that the collector kept)
    bif acc.2.1.getD x true then acc
    else (match acc.1.answer env "collector reclaims" [BitVec.ofNat 64 kind] with
          | (y, h) => bif agrees y then (h, acc.2.1, x :: acc.2.2)
                      else (h, Heap.mark P rs apart acc.1 fuel [x] acc.2.1, acc.2.2))) (st.1, st.2.1, [])
  -- (what one of those kept holds is not reclaimed either)
  let gone := said.2.2.filter fun x => !said.2.1.getD x true
  let cleared := (cands.filter fun p => gone.contains p.2).map (·.1)
  (cleared.foldl (fun (h : Heap) a =>
      match h.get? a with
      | some (.obj c fs) => h.put a (.obj c (P.setField c fs "referent" (.ref .null)))
      | _ => h) said.1,
   said.2.1, st.2.2 ++ cleared)

/-- The stage for the objects that wait for a finalizer and that nothing else holds.  Each is
    held on, with all it holds or refers to: its finalizer is to run on it.  Of each the
    environment says whether the collector has found it this time; then its reference is no
    longer active (its `next` is the reference itself) and goes to its queue — the JDK's
    finalizer thread takes it from there and calls `finalize()`. -/
def Heap.finalStage (env : Env) (P : ClassTable) (rs : RefShape) (fuel : Nat)
    (st : Heap × Array Bool × List Nat) : Heap × Array Bool × List Nat :=
  (st.1.unheld P rs st.2.1 4).foldl (fun (acc : Heap × Array Bool × List Nat) p =>
    let m := Heap.mark P rs [] acc.1 fuel [p.2] acc.2.1
    match acc.1.answer env "collector reclaims" [4#64] with
    | (y, h) =>
      bif agrees y then
        (match acc.1.get? p.1, rs.next with
         | some (.obj c fs), some i => (h.put p.1 (.obj c (fs.setIfInBounds i (.ref (.addr p.1)))), m, acc.2.2 ++ [p.1])
         | _, _ => (h, m, acc.2.2))
      else (h, m, acc.2.2)) st

/-- A collection: the heap after it, the references to put in their queues (in the order of
    the stages, and of their addresses), and whether one of them is of an object that waits
    for a finalizer. -/
def Config.collect (env : Env) (refl : Meta) (P : ClassTable) (cfg : Config) : Heap × List Nat × Bool :=
  let h := cfg.heap
  let rs : RefShape :=
    { kind := refKind P (refl.classNamed "java/lang/ref/SoftReference") (refl.classNamed "java/lang/ref/WeakReference")
        (refl.classNamed "java/lang/ref/PhantomReference") (refl.classNamed "java/lang/ref/FinalReference"),
      next := (refl.classNamed "java/lang/ref/Reference").bind fun rc => P.fieldIdx? rc "next" }
  let roots := h.roots ++ cfg.threads.toList.flatMap ThreadRec.roots
  -- (every object once, with what it holds — and its `next`, which the stage of the finalizers sets)
  let fuel := roots.length + 2 * h.size + (List.range h.size).foldl (fun n a => n + (h.holds P rs [] a).length) 0
  let marked := Heap.mark P rs [1, 2, 3, 4] h fuel roots (Array.replicate h.size false)
  let st := Heap.collectStage env P rs fuel 1 [2, 3, 4] (h, marked, [])
  let st := Heap.collectStage env P rs fuel 2 [3, 4] st
  let waiting := st.2.2.length
  let st := Heap.finalStage env P rs fuel st
  let found := decide (waiting < st.2.2.length)
  let st := Heap.collectStage env P rs fuel 3 [] st
  (st.1, st.2.2, found)

/-! ### The JVM's account of its threads (`ThreadMXBean`) -/

/-- Is the object at `a` of the class named `name`, or of a subclass? -/
def Config.isA (cfg : Config) (refl : Meta) (P : Program) (a : Nat) (name : String) : Bool :=
  match cfg.heap.get? a, refl.classNamed name with
  | some (.obj c _), some d => decide (c = d) || P.classes.isSub c d
  | _, _ => false

/-- A virtual thread (also one that has a platform thread to itself): the JVM's account of
    threads is of platform threads. -/
def Config.isVirtual (cfg : Config) (refl : Meta) (P : Program) (t : Nat) : Bool :=
  cfg.isA refl P t "java/lang/BaseVirtualThread"

/-- The thread that runs finalizers, once the model has it: one of the JVM's own. -/
def Config.isFinalizer (cfg : Config) (refl : Meta) (t : Nat) : Bool :=
  match cfg.heap.get? t, refl.classNamed "java/lang/ref/Finalizer$FinalizerThread" with
  | some (.obj c _), some o => decide (c = o)
  | _, _ => false

/-- The live platform thread with the identifier `id`: its number. -/
def Config.liveThread (refl : Meta) (P : Program) (cfg : Config) (id : I64) : Option Nat :=
  (List.range cfg.threads.size).find? fun j =>
    match cfg.threads[j]? with
    | some t => !decide (t.status = .terminated) && cfg.heap.field? P.classes t.obj "tid" == some (.long id) &&
                !cfg.isVirtual refl P t.obj
    | none => false

/-- The thread that has the monitor of the object at `a`: its number. -/
def Config.ownerOf (cfg : Config) (a : Nat) : Option Nat :=
  (List.range cfg.threads.size).find? fun j =>
    bif decide (j = cfg.cur) then decide (0 < cfg.heap.lockCount a)
    else (match cfg.threads[j]? with | some t => (t.locks.lookup a).isSome | none => false)

/-- `Thread.getThreads`, `ThreadImpl.getThreads` (`JVM_GetAllThreads`): the threads that are
    alive.  The model has the program's; whether the JVM lists threads of its own with them
    (the handler of references, the finalizer, the dispatcher of signals) is the
    environment's, and if it does the model does not know them.  (The finalizer thread,
    once the model has it, is one of the JVM's own.) -/
def Config.allThreads (cfg : Config) (refl : Meta) (env : Env) : Stepped :=
  let h := cfg.heap
  match refl.classNamed "java/lang/Thread" with
  | some tc =>
    let (x, h1) := h.answer env "threads of the JVM's own listed" []
    bif !agrees x then
      .error (.unsupported "the JVM's own threads among all threads (Thread.getAllStackTraces, ThreadGroup.enumerate)")
    else
      let alive := (cfg.threads.toList.filter fun x => !(x.status == .terminated) && !cfg.isFinalizer refl x.obj).map fun x => Ref.addr x.obj
      let h1 := h1.alloc (.rarr (.cls tc) alive.toArray)
      { cfg with heap := h1 }.finish (.returned (some (.ref (.addr h.size))) h1)
  | none => .error .stuck

/-- What the JVM knows of some threads (`none`: no such thread), as seven arrays that follow
    one another in the heap from the address returned: the `Thread` objects; their states;
    what each is blocked on, waits on or is parked for; which thread has that; how often
    each was blocked and has waited; its frames to the depth `maxDepth` (negative: all). -/
def Config.snapshots (cfg : Config) (env : Env) (refl : Meta) (P : Program) (key : String) (found : List (Option Nat))
    (maxDepth : I32) : Except Outcome (Heap × Nat) :=
  let h := cfg.heap
  match refl.classNamed "java/lang/StackTraceElement" with
  | none => .error (.unsupported "a stack trace in a program without the class StackTraceElement")
  | some ec =>
    let found := found.map fun fj => fj.bind fun j => cfg.threads[j]?
    let holder : Nat → Ref := fun a =>
      match (cfg.ownerOf a).bind fun j => cfg.threads[j]? with
      | some t => .addr t.obj
      | none => .null
    -- (what a thread is blocked on, waits on or is parked for; and who has it)
    let lockOf : ThreadRec → Ref × Ref := fun t =>
      match t.status with
      | .blocked a => (.addr a, holder a)
      | .waiting a _ _ => (.addr a, holder a)
      | .waking a _ _ => (.addr a, holder a)
      | .parked _ =>
        (match h.field? P.classes t.obj "parkBlocker" with
         | some (.ref (.addr b)) =>
           (.addr b, bif cfg.isA refl P b "java/util/concurrent/locks/AbstractOwnableSynchronizer" then
                       (match h.field? P.classes b "exclusiveOwnerThread" with | some (.ref r) => r | _ => .null)
                     else .null)
         | _ => (.null, .null))
      | _ => (.null, .null)
    -- (a thread in a system call is in native code to the JVM)
    let stateOf : ThreadRec → Nat := fun t =>
      t.status.code + (match t.status with | .blockedFd _ _ _ => 4194304 | .blockedFds _ _ => 4194304 | _ => 0)
    -- the frames of each, in the heap that grows with them
    let stacks := found.foldl (fun (acc : Except Outcome (Heap × List Ref)) (ft : Option ThreadRec) =>
      match acc, ft with
      | .error o, _ => .error o
      | .ok (h', rs), none => .ok (h', rs ++ [.null])
      | .ok (h', rs), some t =>
        bif decide (maxDepth = 0#32) then .ok (h'.alloc (.rarr (.cls ec) #[]), rs ++ [.addr h'.size])
        else
          (match cfg.framesOf env refl P key h' t.obj with
           | .error o => .error o
           | .ok (.null, h'') => .ok (h''.alloc (.rarr (.cls ec) #[]), rs ++ [.addr h''.size])
           | .ok (.addr fa, h'') =>
             bif maxDepth.slt 0#32 then .ok (h'', rs ++ [.addr fa])
             else
               (match h''.get? fa with
                | some (.rarr e d) => .ok (h''.alloc (.rarr e (d.extract 0 maxDepth.toNat)), rs ++ [.addr h''.size])
                | _ => .error .stuck))) (.ok (h, []))
    match stacks with
    | .error o => .error o
    | .ok (h1, frames) =>
      let objs := fun (rs : List Ref) => HeapObj.rarr (.cls Cls.object) rs.toArray
      let threads := objs (found.map fun ft => match ft with | some t => .addr t.obj | none => .null)
      let states := HeapObj.iarr .int (found.map fun ft => BitVec.ofNat 32 (match ft with | some t => stateOf t | none => 0)).toArray
      let locks := objs (found.map fun ft => match ft with | some t => (lockOf t).1 | none => .null)
      let owners := objs (found.map fun ft => match ft with | some t => (lockOf t).2 | none => .null)
      let blocked := HeapObj.larr false (found.map fun ft => BitVec.ofNat 64 (match ft with | some t => t.blocked | none => 0)).toArray
      let waited := HeapObj.larr false (found.map fun ft => BitVec.ofNat 64 (match ft with | some t => t.waited | none => 0)).toArray
      .ok (((((((h1.alloc threads).alloc states).alloc locks).alloc owners).alloc blocked).alloc waited).alloc (objs frames), h1.size)

/-- Whom thread `j` waits for, as HotSpot's search for deadlocks has it
    (`ThreadService::find_deadlocks_at_safepoint`).  `none`: it waits for nothing.  Otherwise
    the thread that has the monitor it wants to enter — or, with `locks`, the owner of the
    lock of java.util.concurrent it is parked for (`Thread.parkBlocker`, if that is an
    `AbstractOwnableSynchronizer`) —, if there is one that is alive.  A thread that has
    waited on an object and wants its monitor back waits for nothing here: HotSpot does not
    look at it. -/
def Config.waitsFor (cfg : Config) (refl : Meta) (P : Program) (locks : Bool) (j : Nat) : Option (Option Nat) :=
  match cfg.threads[j]? with
  | none => none
  | some t =>
    (match t.status with
     | .blocked a => some (cfg.ownerOf a)
     | _ =>
       bif locks then
         (match cfg.heap.field? P.classes t.obj "parkBlocker" with
          | some (.ref (.addr b)) =>
            some (bif cfg.isA refl P b "java/util/concurrent/locks/AbstractOwnableSynchronizer" then
                    (match cfg.heap.field? P.classes b "exclusiveOwnerThread" with
                     | some (.ref (.addr o)) => cfg.indexOf? o
                     | _ => none)
                  else none)
          | _ => none)
       else none)

/-- One walk of that search, from thread `cur` on: the threads passed (`path`), the numbers
    given to the threads seen so far (`seen`, `next`; the walk began with the number `first`).
    It ends with a circle — then all of `path` is reported, also the threads that only lead
    to the circle — or without one. -/
def Config.deadlockWalk (waits : Nat → Option (Option Nat)) (eligible : Nat → Bool) (first : Nat) :
    Nat → Nat → List Nat → Array (Option Nat) → Nat → Array (Option Nat) × Nat × Option (List Nat)
  | 0, _, _, seen, next => (seen, next, none)
  | fuel + 1, cur, path, seen, next =>
    match waits cur with
    | none => (seen, next, none)
    | some none => (seen, next, none)
    | some (some o) =>
      bif !eligible o then (seen, next, none)
      else
        (match seen.getD o none with
         | none => Config.deadlockWalk waits eligible first fuel o (path ++ [cur]) (seen.setIfInBounds o (some next)) (next + 1)
         | some d =>
           -- (seen on an earlier walk; or the thread itself)
           bif decide (d < first) || decide (o = cur) then (seen, next, none)
           else (seen, next, some (path ++ [cur])))

/-- The deadlocked threads, as HotSpot reports them: a walk from each live platform thread
    not seen before, the oldest first. -/
def Config.deadlocked (cfg : Config) (refl : Meta) (P : Program) (locks : Bool) : List Nat :=
  let n := cfg.threads.size
  let eligible := fun (j : Nat) =>
    match cfg.threads[j]? with
    | some t => !decide (t.status = .terminated) && !cfg.isVirtual refl P t.obj
    | none => false
  ((List.range n).foldl (fun (st : Array (Option Nat) × Nat × List Nat) i =>
    bif !eligible i || (st.1.getD i none).isSome then st
    else
      let r := Config.deadlockWalk (cfg.waitsFor refl P locks) eligible st.2.1 (n + 1) i [] (st.1.setIfInBounds i (some st.2.1)) (st.2.1 + 1)
      (r.1, r.2.1, st.2.2 ++ r.2.2.getD [])) (Array.replicate n none, 0, [])).2.2

def Config.deadlockNative (cfg : Config) (refl : Meta) (P : Program) (locks : Bool) : Stepped :=
  let h := cfg.heap
  match cfg.deadlocked refl P locks, refl.classNamed "java/lang/Thread" with
  | [], _ => cfg.finish (.returned (some (.ref .null)) h)
  | js, some tc =>
    let h1 := h.alloc (.rarr (.cls tc) (js.filterMap fun j => (cfg.threads[j]?).map fun t => Ref.addr t.obj).toArray)
    { cfg with heap := h1 }.finish (.returned (some (.ref (.addr h.size))) h1)
  | _, none => .error .stuck

def Config.threadNumber (cfg : Config) (refl : Meta) (P : Program) (env : Env) (kind : Nat) (id : I64) : Stepped :=
  let h := cfg.heap
  bif decide (id = 0#64) || (cfg.liveThread refl P id).isSome then
    let (v, h) := threadNumberOf env h kind id
    { cfg with heap := h }.finish (.returned (some (.long v)) h)
  else cfg.finish (.returned (some (.long (-1#64))) h)

def Config.threadNumbers (cfg : Config) (refl : Meta) (P : Program) (env : Env) (kind ia ra : Nat) : Stepped :=
  let h := cfg.heap
  match h.get? ia, h.get? ra with
  | some (.larr _ ids), some (.larr b out) =>
    let st := (List.range (min ids.size out.size)).foldl (fun (acc : Heap × Array I64) i =>
      let id := ids.getD i 0#64
      bif (cfg.liveThread refl P id).isSome then
        (match threadNumberOf env acc.1 kind id with | (v, h') => (h', acc.2.setIfInBounds i v))
      else (acc.1, acc.2.setIfInBounds i (-1#64))) (h, out)
    let h1 := st.1.put ra (.larr b st.2)
    { cfg with heap := h1 }.finish (.returned none h1)
  | _, _ => .error .stuck

/-- A native method of the list `isThreadNative`, called by the running thread with `args`. -/
def threadNative (env : Env) (refl : Meta) (P : Program) (cfg : Config) (key : String) (args : List Value) : Stepped :=
  let h := cfg.heap
  let me := cfg.cur
  match cfg.threads[me]? with
  | none => .error .stuck
  | some self =>
  -- the handshake before a shared memory session is closed: with no other thread alive there is
  -- nobody to stop; with others, whether one is inside an access of the session (a method
  -- marked `@Scoped`, which would then fail) is what the model does not keep track of
  bif key == closeScopeKey then
    (bif (List.range cfg.threads.size).all fun j => decide (j = me) ||
           (match cfg.threads[j]? with | some t => decide (t.status = .terminated) | none => true) then
       cfg.returnVoid
     else .error (.unsupported "closing a shared memory session while other threads run (the JVM's handshake)"))
  else
  match key, args with
  -- Runtime.gc(): a collection; the references it cleared are put in their queues by the
  -- thread that asked (ModelRefs, tools/rt: `Reference.enqueue` of each) before it goes on —
  -- one of the orders a JVM has, whose own thread for it may be as quick
  | "java/lang/Runtime.gc:()V", [_] =>
    (match Config.collect env refl P.classes cfg with
     | (h1, [], _) => { cfg with heap := h1 }.returnVoid
     | (h1, cleared, found) =>
       (match refl.classNamed "java/lang/ref/ModelRefs" with
        | some mr =>
          -- (with an object that waits for a finalizer among them: `found`, which first
          -- starts the JDK's finalizer thread if this is the first time)
          (match refl.declared mr (bif found then "found:([Ljava/lang/Object;)V" else "collected:([Ljava/lang/Object;)V") with
           | some g =>
             { cfg with heap := h1 }.continueWith
               (.invoke (.static mr g) [.ref (.addr h1.size)]
                 (h1.alloc (.rarr (.cls Cls.object) (cleared.map Ref.addr).toArray)))
           | none => .error (.unsupported "a collection that clears references (the model's class for it is not part of the program)"))
        | none => .error (.unsupported "a collection that clears references (the model's class for it is not part of the program)")))
  -- Thread.start0: a new thread whose work is `this.run()`; the JVM marks the Thread object
  -- as started (`eetop`) and runnable
  | "java/lang/Thread.start0:()V", [.ref (.addr t)] =>
    (match refl.classNamed "java/lang/Thread" with
     | some tc =>
       (match methodNamed refl tc "run" 0 with
        | some run =>
          let h1 := (h.setFieldOf P.classes t "eetop" (.long (BitVec.ofNat 64 (cfg.threads.size + 1)))).setThreadStatus P.classes t .runnable
          let rec0 : ThreadRec := { obj := t, pending := .ofReq (.invoke (.virtual run) [.ref (.addr t)] h1), stack := [.endRun] }
          { cfg with threads := cfg.threads.push rec0, heap := h1 }.returnVoid
        | none => .error (.unsupported "Thread.start: Thread.run() is not part of the program"))
     | none => .error (.unsupported "Thread.start: java.lang.Thread is not part of the program"))
  | "java/lang/Thread.yield0:()V", [] => cfg.returnVoid
  -- Thread.sleepNanos0: InterruptedException("sleep interrupted") if the thread is or gets
  -- interrupted (the interrupt status is cleared); otherwise it goes on when it is scheduled
  | "java/lang/Thread.sleepNanos0:(J)V", [.long nanos] =>
    bif h.interrupted P.classes self.obj then
      let cfg1 := cfg.setStatus P me .runnable
      { cfg1 with heap := cfg1.heap.setFieldOf P.classes self.obj "interrupted" (.int 0#32) }.raiseInterrupted key refl (some "sleep interrupted")
    else
      (match self.status with
       | .sleeping => (cfg.setStatus P me .runnable).returnVoid
       | _ => .ok ((cfg.setStatus P me .sleeping).modifyThread me fun t => { t with deadline := h.waited + sleepNanos nanos }))
  -- Object.wait0 (JLS §17.2.1)
  | "java/lang/Object.wait0:(J)V", [.ref (.addr a), .long timeout] =>
    (match self.status with
     | .waking b n notified =>
       -- back from the wait set, and the monitor is free: take it again
       let cfg1 := { cfg with heap := { h with locks := (b, n) :: h.locks.filter fun p => !decide (p.1 = b) } }.setStatus P me .runnable
       bif !notified && cfg1.heap.interrupted P.classes self.obj then
         { cfg1 with heap := cfg1.heap.setFieldOf P.classes self.obj "interrupted" (.int 0#32) }.raiseInterrupted key refl none
       else cfg1.returnVoid
     | .waiting b n _ =>
       -- scheduled while waiting: an interrupt, the time-out, or a wake-up without a reason
       .ok (cfg.setStatus P me (.waking b n false))
     | _ =>
       bif timeout.slt 0#64 then
         .error (.unsupported "Object.wait with a negative time-out (IllegalArgumentException)")
       else bif decide (h.lockCount a = 0) then cfg.raiseSys key .illegalMonitorState (.text "current thread is not owner")
       else bif h.interrupted P.classes self.obj then
         { cfg with heap := h.setFieldOf P.classes self.obj "interrupted" (.int 0#32) }.raiseInterrupted key refl none
       else
         .ok (({ cfg with heap := { h with locks := h.locks.filter fun p => !decide (p.1 = a) } }.setStatus P me
                (.waiting a (h.lockCount a) (decide (timeout ≠ 0#64)))).modifyThread me fun t =>
                  { t with deadline := h.waited + timeout.toNat * 1000000 }))
  -- Object.notify / notifyAll: the caller must own the monitor; which waiting thread notify
  -- wakes is not specified (the environment is asked when there is a choice)
  | "java/lang/Object.notify:()V", [.ref (.addr a)] =>
    bif decide (h.lockCount a = 0) then cfg.raiseSys key .illegalMonitorState (.text "current thread is not owner")
    else bif decide ((cfg.waiters a).length ≤ 1) then (cfg.wake P a (some 0)).returnVoid
    else
      let (x, h) := h.answer env "notify" []
      ({ cfg with heap := h }.wake P a (some x.toNat)).returnVoid
  | "java/lang/Object.notifyAll:()V", [.ref (.addr a)] =>
    bif decide (h.lockCount a = 0) then cfg.raiseSys key .illegalMonitorState (.text "current thread is not owner")
    else (cfg.wake P a none).returnVoid
  -- Unsafe.park: returns at once if the permit is available (consuming it) or the thread is
  -- interrupted; otherwise the thread is parked until it is scheduled again
  | "jdk/internal/misc/Unsafe.park:(ZJ)V", [.ref _, .int absolute, .long time] =>
    (match self.status with
     | .parked _ => ((cfg.modifyThread me fun t => { t with permit := false }).setStatus P me .runnable).returnVoid
     | _ =>
       bif self.permit then (cfg.modifyThread me fun t => { t with permit := false }).returnVoid
       else bif h.interrupted P.classes self.obj then cfg.returnVoid
       -- (a relative time-out is in nanoseconds; an absolute one is a time of the
       -- environment's clock, of which the model knows nothing)
       else .ok ((cfg.setStatus P me (.parked (decide (absolute ≠ 0#32) || decide (time ≠ 0#64)))).modifyThread me fun t =>
                   { t with deadline := h.waited + (bif decide (absolute ≠ 0#32) then 0 else sleepNanos time) }))
  | "jdk/internal/misc/Unsafe.unpark:(Ljava/lang/Object;)V", [.ref _, .ref r] =>
    (match r with
     | .null => cfg.returnVoid
     | .addr t =>
       (match cfg.indexOf? t with
        | some i => (cfg.modifyThread i fun x => { x with permit := true }).returnVoid
        -- a thread that has not been started: HotSpot does nothing
        | none => cfg.returnVoid))
  -- Thread.interrupt0: the Java code has set the interrupt status; the JVM wakes the thread
  -- from wait (readiness looks at the status for sleep and park)
  | "java/lang/Thread.interrupt0:()V", [.ref (.addr t)] =>
    (match cfg.indexOf? t with
     | some i =>
       (match cfg.threads[i]? with
        | some x =>
          (match x.status with
           | .waiting b n _ => (cfg.setStatus P i (.waking b n false)).returnVoid
           | _ => cfg.returnVoid)
        | none => cfg.returnVoid)
     | none => cfg.returnVoid)
  -- Sockets.  `accept`, `read` and `receive` on a socket that blocks wait until something has
  -- arrived for them (a connection, bytes or the end of the stream, a datagram) or the socket
  -- is closed under them; `poll` waits for that or for its time-out.  On a socket that does
  -- not block they answer at once, with what has arrived by then (`Heap.sockArrive`).
  | "java/net/ModelNet.accept0:(Ljava/io/FileDescriptor;Ljava/io/FileDescriptor;)I", [.ref fd, .ref (.addr newfd)] =>
    (match fdNum P.classes h fd with
     | some n => cfg.readerCall env P me n fun h' => sockAccept P.classes h' n newfd
     | none => .error (.unsupported "a socket operation on a closed descriptor"))
  | "sun/nio/ch/SocketDispatcher.read0:(Ljava/io/FileDescriptor;JI)I", [.ref fd, .long addr, .int len] =>
    (match fdNum P.classes h fd with
     | some n => cfg.readerCall env P me n fun h' => sockRead env refl h' n addr.toNat len.toNat
     | none => .error (.unsupported "a socket operation on a closed descriptor"))
  | "sun/nio/ch/SocketDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J", [.ref fd, .long addr, .int len] =>
    (match fdNum P.classes h fd, iovecs h addr.toNat len.toNat with
     | some n, some bufs => cfg.readerCall env P me n fun h' => sockReadInto env refl h' n bufs true
     | some _, none => .error .stuck
     | none, _ => .error (.unsupported "a socket operation on a closed descriptor"))
  -- `write` and `writev` on a connection: on a socket that blocks the call takes all the
  -- bytes, waiting for room as long as it must (`sockWriteBytes`: while the socket's record
  -- says how far the call has come, it has not returned)
  | "sun/nio/ch/SocketDispatcher.write0:(Ljava/io/FileDescriptor;JI)I", [.ref fd, .long addr, .int len] =>
    (match fdNum P.classes h fd with
     | some n =>
       bif h.sstate n == some 6 then .error (.unsupported "a descriptor whose socket was given to another descriptor")
       else
         (match sockWrite env refl (cfg.setStatus P me .runnable).heap n addr.toNat len.toNat with
          | .ret v h' =>
            bif (h'.sget n "writing").isSome then .ok ({ cfg with heap := h' }.setStatus P me (.blockedFd n 4 false))
            else (cfg.setStatus P me .runnable).afterNative (.ret v h')
          | r => (cfg.setStatus P me .runnable).afterNative r)
     | none => .error (.unsupported "a socket operation on a closed descriptor"))
  -- `Net.sendOOB(fd, b)`: one byte sent "out of turn" (urgent, `MSG_OOB`) on a connection.  When
  -- the other end has asked to read such bytes among the others (`SO_OOBINLINE`: which option
  -- that is, in the system's numbering, is the environment's to say), it is a byte written like
  -- any other (the probe `Probe6_.urgent` sees it there on the JVM's machine); what an end that
  -- has not asked for that sees is outside the model.
  | "sun/nio/ch/Net.sendOOB:(Ljava/io/FileDescriptor;B)I", [.ref fd, .int d] =>
    (match fdNum P.classes h fd with
     | some n =>
       (match h.sstate n, h.sget n "peer" with
        | some 3, some m =>
          let (inline, h1) := h.anyAt env h.asked "option puts urgent data inline"
            ((h.soptions m).map fun o => [BitVec.ofNat 64 o.1, BitVec.ofNat 64 o.2]) fun x => !agrees x
          bif !inline then .error (.unsupported "urgent data to a socket that does not read it among the others")
          else
            let cfg1 := { cfg with heap := h1 }.setStatus P me .runnable
            (match sockWriteBytes env refl cfg1.heap n [d.toNat % 256] false (!(h1.sget n "nonblocking").isSome) with
             | .ret v h' =>
               bif (h'.sget n "writing").isSome then .ok ({ cfg1 with heap := h' }.setStatus P me (.blockedFd n 4 false))
               else cfg1.afterNative (.ret v h')
             | r => cfg1.afterNative r)
        | _, _ => .error (.unsupported "urgent data on what is no connection of the program's"))
     | none => .error (.unsupported "a socket operation on a closed descriptor"))
  | "sun/nio/ch/SocketDispatcher.writev0:(Ljava/io/FileDescriptor;JI)J", [.ref fd, .long addr, .int len] =>
    (match fdNum P.classes h fd, iovecs h addr.toNat len.toNat with
     | some n, some bufs =>
       bif h.sstate n == some 6 then .error (.unsupported "a descriptor whose socket was given to another descriptor")
       else
         (match sockWritev env refl (cfg.setStatus P me .runnable).heap n bufs true with
          | .ret v h' =>
            bif (h'.sget n "writing").isSome then .ok ({ cfg with heap := h' }.setStatus P me (.blockedFd n 4 false))
            else (cfg.setStatus P me .runnable).afterNative (.ret v h')
          | r => (cfg.setStatus P me .runnable).afterNative r)
     | some _, none => .error .stuck
     | none, _ => .error (.unsupported "a socket operation on a closed descriptor"))
  -- Datagrams: `receive0`, and `read0` and `readv0` on a connected socket
  | "sun/nio/ch/DatagramChannelImpl.receive0:(Ljava/io/FileDescriptor;JIJZ)I",
      [.ref fd, .long addr, .int len, .long sender, .int connected] =>
    (match fdNum P.classes h fd with
     | some n =>
       bif !h.isDgram n then .error (.unsupported "a datagram operation on a stream socket")
       else cfg.readerCall env P me n fun h' =>
         dgramReceive env refl h' n [(addr.toNat, len.toNat)] (some sender.toNat) (!decide (connected = 0#32)) false false
     | none => .error (.unsupported "a socket operation on a closed descriptor"))
  | "sun/nio/ch/DatagramDispatcher.read0:(Ljava/io/FileDescriptor;JI)I", [.ref fd, .long addr, .int len] =>
    (match fdNum P.classes h fd with
     | some n =>
       bif !h.isDgram n then .error (.unsupported "a datagram operation on a stream socket")
       else cfg.readerCall env P me n fun h' => dgramReceive env refl h' n [(addr.toNat, len.toNat)] none true false true
     | none => .error (.unsupported "a socket operation on a closed descriptor"))
  | "sun/nio/ch/DatagramDispatcher.readv0:(Ljava/io/FileDescriptor;JI)J", [.ref fd, .long addr, .int len] =>
    (match fdNum P.classes h fd, iovecs h addr.toNat len.toNat with
     | some n, some bufs =>
       bif !h.isDgram n then .error (.unsupported "a datagram operation on a stream socket")
       else cfg.readerCall env P me n fun h' => dgramReceive env refl h' n bufs none true true true
     | some _, none => .error .stuck
     | none, _ => .error (.unsupported "a socket operation on a closed descriptor"))
  -- Net.poll(fd, events, timeout): the events that have come (0: the time-out passed);
  -- timeout 0 does not wait, a negative one waits without limit.  It looks at what has arrived;
  -- waiting without limit, it finds something of what is on its way.
  | "sun/nio/ch/Net.poll:(Ljava/io/FileDescriptor;IJ)I", [.ref fd, .int events, .long timeout] =>
    (match fdNum P.classes h fd with
     | some n =>
       let cfg1 := cfg.setStatus P me .runnable
       let h1 := ((cfg1.heap.foreignArrival env n).connectAnswer env n false).sockArrive env n false
       let h2 := bif decide (sockEvents h1 n events.toNat = 0) && timeout.slt 0#64 then
           (bif h1.connectPending n && decide (events.toNat / 4 % 2 = 1) then h1.connectAnswer env n true
            else bif decide (events.toNat % 2 = 1) then h1.sockArrive env n true
            else h1)
         else h1
       let now := sockEvents h2 n events.toNat
       let answer := { cfg1 with heap := h2 }.finish (.returned (some (.int (BitVec.ofNat 32 now))) h2)
       bif !decide (now = 0) || decide (timeout = 0#64) then answer
       else
         (match self.status with
          -- (woken with nothing there: the time-out)
          | .blockedFd _ _ true => answer
          | _ => .ok (({ cfg with heap := h2 }.setStatus P me (.blockedFd n events.toNat (!timeout.slt 0#64))).modifyThread me fun t =>
                        { t with deadline := h2.waited + sleepNanos timeout * 1000000 }))
     | none => .error (.unsupported "a socket operation on a closed descriptor"))
  -- PollSelectorImpl.poll(address, numfds, timeout): `poll(2)` over the selector's sockets (the
  -- first is the pipe that wakes it): how many have events, which are written into the
  -- records; 0 after the time-out (0: no waiting; negative: no limit).  It looks at what has
  -- arrived at each; waiting without limit, and nothing there, it finds something of what is
  -- on its way to one of them (which: the environment's choice).
  | "sun/nio/ch/PollSelectorImpl.poll:(JII)I", [.long addr, .int numfds, .int timeout] =>
    (match pollFds h addr.toNat numfds.toNat with
     | some fds =>
       let cfg1 := cfg.setStatus P me .runnable
       let h2 := pollLook env fds (timeout.slt 0#32) cfg1.heap
       (match pollAnswer h2 addr.toNat fds with
        | some (count, h3) =>
          let answer := { cfg1 with heap := h3 }.finish (.returned (some (.int (BitVec.ofNat 32 count))) h3)
          bif !decide (count = 0) || decide (timeout = 0#32) then answer
          else
            (match self.status with
             | .blockedFds _ true => answer
             | _ => .ok (({ cfg with heap := h2 }.setStatus P me (.blockedFds fds (!timeout.slt 0#32))).modifyThread me fun t =>
                           { t with deadline := h2.waited + (bif timeout.slt 0#32 then 0 else timeout.toNat) * 1000000 }))
        | none => .error .stuck)
     | none => .error .stuck)
  -- KQueue.poll(kqfd, address, nevents, timeout): the events of the kqueue's registrations
  -- that have come, as records in memory; 0 after the time-out (0: no waiting; negative: no
  -- limit).  It looks and waits as `PollSelectorImpl.poll` does.
  | "sun/nio/ch/KQueue.poll:(IJIJ)I", [.int kq, .long addr, .int nevents, .long timeout] =>
    bif !(h.sstate kq.toNat == some 7) then .error (.unsupported "a descriptor that is no kqueue of the model")
    else
      let cfg1 := cfg.setStatus P me .runnable
      let fds := cfg1.heap.kqueueFds kq.toNat
      let h2 := pollLook env fds (timeout.slt 0#64) cfg1.heap
      (match kqueueAnswer h2 kq.toNat addr.toNat nevents.toNat with
       | some (count, h3) =>
         let answer := { cfg1 with heap := h3 }.finish (.returned (some (.int (BitVec.ofNat 32 count))) h3)
         bif !decide (count = 0) || decide (timeout = 0#64) then answer
         else
           (match self.status with
            | .blockedFds _ true => answer
            -- (it waits for the registrations the kqueue has then: `Heap.waitedFds`)
            | _ => .ok (({ cfg with heap := h2 }.setStatus P me (.blockedFds [(kq.toNat, 16)] (!timeout.slt 0#64))).modifyThread me fun t =>
                          { t with deadline := h2.waited + sleepNanos timeout * 1000000 }))
       | none => .error .stuck)
  | "java/lang/Thread.scopedValueCache:()[Ljava/lang/Object;", [] => cfg.finish (.returned (some (.ref self.scopedCache)) h)
  | "java/lang/Thread.setScopedValueCache:([Ljava/lang/Object;)V", [.ref r] =>
    (cfg.modifyThread me fun t => { t with scopedCache := r }).returnVoid
  -- Reflection.getCallerClass (`JVM_GetCallerClass`): the class of the method that called the
  -- method that asks — the frame below the asking one, or the first below it that is not one
  -- of reflection's or of a method handle's own (`Method::is_ignored_by_security_stack_walk`;
  -- in the model also the frames of its interpreter of lambda forms).  Below the program's
  -- frames are those of its caller, whose classes the model does not have.
  | "jdk/internal/reflect/Reflection.getCallerClass:()Ljava/lang/Class;", [] =>
    (match ((cfg.sites me).drop 1).find? (fun s => !securityIgnored refl P s.1) with
     | some s =>
       (match h.frameClass refl P.classes (keyOwner s.1) with
        | some c =>
          let mir := h.mirror P.classes (.cls c)
          { cfg with heap := mir.2 }.finish (.returned (some (.ref (.addr mir.1))) mir.2)
        | none => .error (.unsupported ("the caller of a caller-sensitive method, of a class that is not part of the program: " ++ keyOwner s.1)))
     | none => .error (.unsupported "use of the class of a frame of the program's caller"))
  -- VM.latestUserDefinedLoader0 (`JVM_LatestUserDefinedLoader`): the loader of the innermost
  -- frame whose class neither the boot loader nor the platform loader defined.  The program's
  -- classes that qualify are the application's; then come the frames of the program's caller.
  | "jdk/internal/misc/VM.latestUserDefinedLoader0:()Ljava/lang/ClassLoader;", [] =>
    bif (cfg.sites me).any (fun s =>
          match refl.classNamed (keyOwner s.1) with
          | some c => decide (P.classes.loaderOf (.cls c) = 2)
          | none => false) then
      (match h.named.lookup "class loader 2" with
       | some a => cfg.finish (.returned (some (.ref (.addr a))) h)
       | none => .error (.unsupported "the application class loader before the JVM has made it"))
    else
      (match env.callers.find? (fun f => f.classLoaderName.isSome && f.classLoaderName != some "platform") with
       | some f =>
         bif f.classLoaderName == some "app" then
           (match h.named.lookup "class loader 2" with
            | some a => cfg.finish (.returned (some (.ref (.addr a))) h)
            | none => .error (.unsupported "the application class loader before the JVM has made it"))
         else .error (.unsupported "a class loader of the program's caller")
       | none => cfg.finish (.returned (some (.ref .null)) h))
  -- AbstractStackWalker.callStackWalk(mode, skip, scope, continuation, size, start, frames)
  -- (`JVM_CallStackWalk`): the walk begins below the stack walker's own frames and `skip` more;
  -- the first frames are filled in; then the walker's `doStackWalk` consumes them, and what it
  -- returns is the result.  Below the program's frames are those of its caller (on the first
  -- thread), as the environment has them.
  | "java/lang/StackStreamFactory$AbstractStackWalker.callStackWalk:(IILjdk/internal/vm/ContinuationScope;Ljdk/internal/vm/Continuation;II[Ljava/lang/Object;)Ljava/lang/Object;",
      [.ref (.addr w), .int mode, .int skip, .ref _, .ref cont, .int count, .int start, .ref (.addr fa)] =>
    let sites := cfg.sites me
    let own := sites.dropWhile fun s => walkerFrame refl P s.1
    let stream := own.drop skip.toNat
    (match cont, h.get? fa, (refl.classNamed "java/lang/StackStreamFactory$AbstractStackWalker").bind fun wc =>
             methodNamed refl wc "doStackWalk" 5 with
     | .null, some (.rarr _ frames), some g =>
       -- (the first thread runs what the program's caller called)
       let callers := bif decide (me = 0) then env.callers else []
       -- (the buffer has room for frames from `start` up to its size `count`)
       (match fillWalk refl P mode.toNat stream callers frames start.toNat (stream.length + callers.length + 1) (count.toNat - start.toNat) 0 0 h with
        | some (h1, filled, next) =>
          bif decide (mode.toNat / 256 % 2 = 1) then .error (.unsupported "a stack walk with the frames' local variables (LiveStackFrame)")
          else
            let h2 := { h1 with named := ("stack walk " ++ toString w ++ " depth", stream.length) ::
                                         ("stack walk " ++ toString w ++ " next", next) ::
                                         h1.named.filter fun p => !p.1.startsWith ("stack walk " ++ toString w ++ " ") }
            cfg.continueWith (.invoke (.special g)
              [.ref (.addr w), .long (BitVec.ofNat 64 (w + 1)), .int skip, .int (BitVec.ofNat 32 filled), .int start,
               .int (BitVec.ofNat 32 (start.toNat + filled))] h2)
        | none => .error (.unsupported "a stack walk with a frame of a class that is not part of the program"))
     | .addr _, _, _ => .error (.unsupported "a stack walk of a continuation")
     | _, _, none => .error (.unsupported "a stack walk (StackStreamFactory.AbstractStackWalker.doStackWalk is not part of the program)")
     | _, _, _ => .error .stuck)
  -- fetchStackFrames(mode, anchor, lastBatchCount, count, start, frames): the next frames of
  -- the walk the walker began (the frames of the thread below where it began are as they were)
  | "java/lang/StackStreamFactory$AbstractStackWalker.fetchStackFrames:(IJIII[Ljava/lang/Object;)I",
      [.ref (.addr w), .int mode, .long _, .int _, .int count, .int start, .ref (.addr fa)] =>
    (match h.named.lookup ("stack walk " ++ toString w ++ " depth"), h.named.lookup ("stack walk " ++ toString w ++ " next"), h.get? fa with
     | some depth, some next, some (.rarr _ frames) =>
       let sites := cfg.sites me
       let stream := sites.drop (sites.length - depth)
       bif decide (count.toNat ≤ start.toNat) then cfg.finish (.returned (some (.int 0#32)) h)
       else
         let callers := bif decide (me = 0) then env.callers else []
         (match fillWalk refl P mode.toNat stream callers frames start.toNat (stream.length + callers.length + 1) (count.toNat - start.toNat) 0 next h with
          | some (h1, filled, next') =>
            cfg.finish (.returned (some (.int (BitVec.ofNat 32 filled)))
              { h1 with named := ("stack walk " ++ toString w ++ " next", next') ::
                                 h1.named.filter fun p => p.1 != "stack walk " ++ toString w ++ " next" })
          | none => .error (.unsupported "a stack walk with a frame of a class that is not part of the program"))
     | _, _, _ => .error (.unsupported "a stack walk the machine has no record of"))
  -- Thread.getStackTrace0 (`JVM_GetStackTrace`): the frames of a thread as they are now, as
  -- new `StackTraceElement`s — the innermost first: the native method it is in or the method
  -- it runs, then the methods that wait for it, and below those of the first thread the
  -- frames of the program's caller; without hidden frames, 1024 at most.  `null` for a thread
  -- that is not alive or has no frame yet.
  | "java/lang/Thread.getStackTrace0:()Ljava/lang/Object;", [.ref (.addr t)] =>
    (match cfg.framesOf env refl P "java/lang/Thread.getStackTrace0:()Ljava/lang/Object;" h t with
     | .ok (r, h1) => { cfg with heap := h1 }.finish (.returned (some (.ref r)) h1)
     | .error o => .error o)
  -- ThreadImpl.getThreadInfo1(ids, maxDepth, result): for each id the JVM's account of the
  -- live platform thread that has it (HotSpot: ThreadSnapshot) — its state, what it is
  -- blocked on, waits on or is parked for and which thread has that, how often it was blocked
  -- and has waited, its frames to the depth asked for (-1: all) — as a `ThreadInfo`, which
  -- the model's class in sun.management makes of them as the JVM does (ModelManagement,
  -- tools/rt); null for an id no such thread has.
  | "sun/management/ThreadImpl.getThreadInfo1:([JI[Ljava/lang/management/ThreadInfo;)V", [.ref (.addr ia), .int maxDepth, .ref result] =>
    (match h.get? ia, refl.classNamed "sun/management/ModelManagement" with
     | some (.larr _ ids), some mm =>
       (match refl.declared mm "threadInfos:([Ljava/lang/Object;[I[Ljava/lang/Object;[Ljava/lang/Object;[J[J[Ljava/lang/Object;[Ljava/lang/management/ThreadInfo;)V" with
        | some g =>
          (match cfg.snapshots env refl P key (ids.toList.map (cfg.liveThread refl P)) maxDepth with
           | .error o => .error o
           | .ok (h2, base) =>
             let made := fun (k : Nat) => Value.ref (.addr (base + k))
             { cfg with heap := h2 }.continueWith
               (.invoke (.static mm g) [made 0, made 1, made 2, made 3, made 4, made 5, made 6, .ref result] h2))
        | none => .error (.unsupported "ThreadMXBean.getThreadInfo (the model's class for it is not part of the program)"))
     | some _, _ => .error (.unsupported "ThreadMXBean.getThreadInfo (the model's class for it is not part of the program)")
     | none, _ => .error .stuck)
  -- ThreadImpl.dumpThreads0(ids, lockedMonitors, lockedSynchronizers, maxDepth): the same
  -- account, as an array the JVM makes (HotSpot: jmm_DumpThreads) — of the threads with the
  -- ids, or of all (`null`): then, as for Thread.getThreads, the JVM's own would be among
  -- them.  With `lockedSynchronizers`, the locks of java.util.concurrent a thread has (every
  -- `AbstractOwnableSynchronizer` whose owner it is: the JVM looks through all objects, and in
  -- which order it lists them is the environment's).  With `lockedMonitors`, the monitors a
  -- thread has, each with the depth of the frame that entered it (`Config.monitorsHeld`): a
  -- thread whose frames do not account for its monitors is outside the model.
  | "sun/management/ThreadImpl.dumpThreads0:([JZZI)[Ljava/lang/management/ThreadInfo;", [.ref ids, .int monitors, .int syncs, .int maxDepth] =>
    (match refl.classNamed "sun/management/ModelManagement" with
     | some mm =>
       (match refl.declared mm "threadDump:([Ljava/lang/Object;[I[Ljava/lang/Object;[Ljava/lang/Object;[J[J[Ljava/lang/Object;[Ljava/lang/Object;[Ljava/lang/Object;[Ljava/lang/Object;)[Ljava/lang/management/ThreadInfo;" with
        | some g =>
          let listed : Except Outcome (List (Option Nat) × Heap) :=
            match ids with
            | .null =>
              let (x, h1) := h.answer env "threads of the JVM's own listed" []
              bif !agrees x then
                .error (.unsupported "the JVM's own threads among all threads (ThreadMXBean.dumpAllThreads)")
              else .ok (((List.range cfg.threads.size).filter fun j =>
                  match cfg.threads[j]? with
                  | some t => !decide (t.status = .terminated) && !cfg.isVirtual refl P t.obj && !cfg.isFinalizer refl t.obj
                  | none => false).map some, h1)
            | .addr ia =>
              (match h.get? ia with
               | some (.larr _ d) => .ok (d.toList.map (cfg.liveThread refl P), h)
               | _ => .error .stuck)
          (match listed with
           | .error o => .error o
           | .ok (found, h0) =>
             let cfg0 := { cfg with heap := h0 }
             let locksOf := fun (j : Nat) => bif decide (j = cfg.cur) then h.locks else (match cfg.threads[j]? with | some t => t.locks | none => [])
             let depth : I32 := bif decide (maxDepth = 2147483647#32) then (-1 : I32) else maxDepth
             -- (the monitors each has, with the depths of the frames that entered them)
             let held := found.map fun ft => match ft with
               | some j => bif decide (monitors = 0#32) then some [] else cfg.monitorsHeld refl P key j (locksOf j) depth
               | none => some []
             bif held.any Option.isNone then
               .error (.unsupported "the frames in which a thread has locked the monitors it has (ThreadInfo.getLockedMonitors)")
             else
               (match cfg0.snapshots env refl P key found depth with
                | .error o => .error o
                | .ok (h2, base) =>
                  -- the locks each has: one array for each thread, then the array of them
                  let aos := refl.classNamed "java/util/concurrent/locks/AbstractOwnableSynchronizer"
                  let owned := fun (t : Nat) => (List.range h2.size).filter fun a =>
                    match h2.get? a, aos with
                    | some (.obj c _), some d =>
                      (decide (c = d) || P.classes.isSub c d) && h2.field? P.classes a "exclusiveOwnerThread" == some (.ref (.addr t))
                    | _, _ => false
                  let st := found.foldl (fun (acc : Heap × List Ref) ft =>
                    match ft.bind fun j => cfg.threads[j]? with
                    | some t =>
                      let mine := bif decide (syncs = 0#32) then (#[], acc.1) else acc.1.orderAt env acc.1.asked (owned t.obj).toArray
                      (((mine.2.asks mine.1.size).alloc (.rarr (.cls Cls.object) (mine.1.map Ref.addr))), acc.2 ++ [.addr acc.1.size])
                    | none => (acc.1, acc.2 ++ [.null])) (h2, [])
                  let h3 := st.1.alloc (.rarr (.cls Cls.object) st.2.toArray)
                  -- the monitors: for each thread an array of them and one of the depths
                  let ms := (held.map (·.getD [])).foldl (fun (acc : Heap × List Ref × List Ref) l =>
                    let h4 := acc.1.alloc (.rarr (.cls Cls.object) (l.map fun p => Ref.addr p.1).toArray)
                    (h4.alloc (.iarr .int (l.map fun p => BitVec.ofNat 32 p.2).toArray),
                      acc.2.1 ++ [.addr acc.1.size], acc.2.2 ++ [.addr h4.size])) (h3, [], [])
                  let h5 := (ms.1.alloc (.rarr (.cls Cls.object) ms.2.1.toArray)).alloc (.rarr (.cls Cls.object) ms.2.2.toArray)
                  let made := fun (k : Nat) => Value.ref (.addr (base + k))
                  { cfg with heap := h5 }.continueWith
                    (.invoke (.static mm g) [made 0, made 1, made 2, made 3, made 4, made 5, made 6, .ref (.addr st.1.size),
                      .ref (.addr ms.1.size), .ref (.addr (ms.1.size + 1))] h5)))
        | none => .error (.unsupported "ThreadMXBean.getThreadInfo (the model's class for it is not part of the program)"))
     | none => .error (.unsupported "ThreadMXBean.getThreadInfo (the model's class for it is not part of the program)"))
  -- ThreadImpl.findMonitorDeadlockedThreads0, findDeadlockedThreads0: the threads that wait
  -- for one another in a circle, and those that wait for one of these (`Config.deadlocked`);
  -- `null` if there is no circle
  | "sun/management/ThreadImpl.findMonitorDeadlockedThreads0:()[Ljava/lang/Thread;", [] => cfg.deadlockNative refl P false
  | "sun/management/ThreadImpl.findDeadlockedThreads0:()[Ljava/lang/Thread;", [] => cfg.deadlockNative refl P true
  -- ThreadImpl.getThreadTotalCpuTime0(id), getThreadUserCpuTime0(id), getThreadAllocatedMemory0(id):
  -- a number of the JVM's about the live platform thread with the id (0: the one that
  -- asks) — the environment's; -1 for an id no such thread has
  | "sun/management/ThreadImpl.getThreadTotalCpuTime0:(J)J", [.long id] => cfg.threadNumber refl P env 0 id
  | "sun/management/ThreadImpl.getThreadUserCpuTime0:(J)J", [.long id] => cfg.threadNumber refl P env 1 id
  | "sun/management/ThreadImpl.getThreadAllocatedMemory0:(J)J", [.long id] => cfg.threadNumber refl P env 2 id
  -- ... and for several ids at once
  | "sun/management/ThreadImpl.getThreadTotalCpuTime1:([J[J)V", [.ref (.addr ia), .ref (.addr ra)] => cfg.threadNumbers refl P env 0 ia ra
  | "sun/management/ThreadImpl.getThreadUserCpuTime1:([J[J)V", [.ref (.addr ia), .ref (.addr ra)] => cfg.threadNumbers refl P env 1 ia ra
  | "sun/management/ThreadImpl.getThreadAllocatedMemory1:([J[J)V", [.ref (.addr ia), .ref (.addr ra)] => cfg.threadNumbers refl P env 2 ia ra
  -- Thread.getThreads (`JVM_GetAllThreads`): the threads that are alive.  The model has the
  -- program's; whether the JVM lists threads of its own with them (the handler of references,
  -- the finalizer, the dispatcher of signals) is the environment's, and if it does the model
  -- does not know them.  (The finalizer thread, once the model has it, is one of the JVM's own.)
  | "java/lang/Thread.getThreads:()[Ljava/lang/Thread;", [] => cfg.allThreads refl env
  | "sun/management/ThreadImpl.getThreads:()[Ljava/lang/Thread;", [] => cfg.allThreads refl env
  -- Thread.dumpThreads(threads) (`JVM_DumpThreads`): the frames of each, as `getStackTrace0`
  -- gives them (`null` for one that is not alive)
  | "java/lang/Thread.dumpThreads:([Ljava/lang/Thread;)[[Ljava/lang/StackTraceElement;", [.ref (.addr arr)] =>
    (match h.get? arr, refl.classNamed "java/lang/StackTraceElement" with
     | some (.rarr _ ts), some ec =>
       let step := fun (acc : Except Outcome (List Ref × Heap)) (r : Ref) =>
         acc.bind fun (rs, h') =>
           match r with
           | .addr t =>
             (cfg.framesOf env refl P "java/lang/Thread.dumpThreads:([Ljava/lang/Thread;)[[Ljava/lang/StackTraceElement;" h' t).map
               fun (x, h'') => (rs ++ [x], h'')
           | .null => .error (.unsupported "Thread.dumpThreads of no thread (NullPointerException)")
       (match ts.toList.foldl step (.ok ([], h)) with
        | .ok (rs, h1) =>
          let h2 := h1.alloc (.rarr (.arr (.cls ec)) rs.toArray)
          { cfg with heap := h2 }.finish (.returned (some (.ref (.addr h1.size))) h2)
        | .error o => .error o)
     | some _, none => .error (.unsupported "a stack trace in a program without the class StackTraceElement")
     | _, _ => .error .stuck)
  -- StackTraceElement.initStackTraceElements(elements, backtrace, depth): the elements of the
  -- record that belongs to `backtrace`, then those of the program's callers
  | "java/lang/StackTraceElement.initStackTraceElements:([Ljava/lang/StackTraceElement;Ljava/lang/Object;I)V",
      [.ref (.addr arr), .ref (.addr b), .int _] =>
    (match cfg.traceFor P b, h.get? arr with
     | some tr, some (.rarr _ elems) =>
       -- (a class of the application, for the callers: that of the outermost frame)
       let standIn := (tr.1.getLast?.bind fun s => refl.classNamed (keyOwner s.1)).getD Cls.object
       let filled := (tr.1.zip elems.toList).foldl (fun (acc : Option Heap) p =>
         match acc, p.2 with
         | some h', .addr e => h'.fillFrame refl P.classes e p.1.1 p.1.2
         | _, _ => none) (some h)
       (match filled with
        | some h1 =>
          let h2 := ((callersOf env tr).zip (elems.toList.drop tr.1.length)).foldl (fun (h' : Heap) p =>
            match p.2 with
            | .addr e => h'.fillCaller P.classes e p.1 standIn
            | .null => h') h1
          { cfg with heap := h2 }.returnVoid
        | none => .error (.unsupported ("a stack trace with a frame of a class that is not part of the program" ++
            (match tr.1.find? (fun s => (refl.classNamed (keyOwner s.1)).isNone) with
             | some s => ": " ++ keyOwner s.1
             | none => ""))))
     | _, _ => .error (.unsupported "a stack trace the machine has no record of"))
  | _, _ => .error .stuck

/-! ### One step of the running thread -/

/-- The running thread carries out the step `nx` of its work; `site`: where in a method it is. -/
def Config.after (cfg : Config) (nx : Next) (site : Option Site) : Stepped :=
  match nx with
  -- (an outcome that ends the run ends it at once; so the new configuration never has the
  -- heap of the old one)
  | .done (.unsupported w) => .error (.unsupported w)
  | .done .stuck => .error .stuck
  -- (the JVM ended: no thread goes on)
  | .done (.exited st h) => .error (.exited st h)
  | .done o => .ok ((cfg.modifyThread cfg.cur fun t => { t with pending := .ofOut o }).withHeapOf o)
  | .sub r k keeps =>
    .ok ({ cfg.modifyThread cfg.cur (fun t => { t with pending := .ofReq r, stack := .fn k site keeps :: t.stack }) with heap := r.heap })
  | .tail r => .ok ({ cfg.modifyThread cfg.cur (fun t => { t with pending := .ofReq r }) with heap := r.heap })

/-- The JVM's end of a thread (with the monitor of the `Thread` object): terminated, no longer
    alive, and the threads waiting on the object are woken (`Thread.join`). -/
def Config.endThread (cfg : Config) (P : Program) (i : Nat) : Config :=
  match cfg.threads[i]? with
  | some t =>
    let cfg1 := cfg.setStatus P i .terminated
    let cfg2 := { cfg1 with heap := cfg1.heap.setFieldOf P.classes t.obj "eetop" (.long 0#64) }
    cfg2.wake P t.obj none
  | none => cfg

/-- The running thread is runnable (again). -/
def Config.resume (cfg : Config) (P : Program) : Config :=
  match cfg.threads[cfg.cur]? with
  | some t => bif decide (t.status = .runnable) then cfg else cfg.setStatus P cfg.cur .runnable
  | none => cfg

/-- Take the step of request `r` in the heap as it is now.  `sn` is the step of a request:
    `stepNext P`, or something proved equal to it.  (The functions below take this function,
    with `sn` filled in, as `r1`: the test interpreter passes one that is proved equal and
    does not keep the heap alive in the configuration while the step is taken.) -/
def Config.run1 (sn : Req → Next) (c : Config) (r : Req) (site : Option Site) : Stepped :=
  c.after (sn (r.setHeap c.heap)) site

/-- The running thread (`self`) hands the outcome `o` to the frame on top of its stack. -/
def Config.stepOut (refl : Meta) (P : Program) (cfg : Config) (self : ThreadRec) (o : Outcome) : Stepped :=
  match o with
  | .unsupported w => .error (.unsupported w)
  | .stuck => .error .stuck
  | .exited st h => .error (.exited st h)
  | _ =>
    match self.stack with
    | [] =>
      -- the first thread's work is done: the outcome of the program
      bif decide (cfg.cur = 0) then .error o else .error .stuck
    | .fn k site _ :: rest => (cfg.modifyThread cfg.cur fun t => { t with stack := rest }).after (k o) site
    | .endInit c :: rest =>
      .ok ({ cfg.modifyThread cfg.cur (fun t => { t with stack := rest }) with
             initing := cfg.initing.erase (c, cfg.cur) })
    | .endRun :: _ =>
      (match refl.classNamed "java/lang/Thread" with
       | some tc =>
         (match o with
          | .threw a h' =>
            (match methodNamed refl tc "dispatchUncaughtException" 1 with
             | some g =>
               .ok (cfg.modifyThread cfg.cur fun t =>
                 { t with stack := [.endUncaught],
                          pending := .ofReq (.invoke (.special g) [.ref (.addr self.obj), .ref (.addr a)] h') })
             | none => .error (.unsupported "an uncaught exception in a thread: Thread.dispatchUncaughtException is not part of the program"))
          | _ =>
            (match methodNamed refl tc "exit" 0 with
             | some g =>
               .ok (cfg.modifyThread cfg.cur fun t =>
                 { t with stack := [.endExit], pending := .ofReq (.invoke (.special g) [.ref (.addr self.obj)] cfg.heap) })
             | none => .error (.unsupported "the end of a thread: Thread.exit is not part of the program")))
       | none => .error .stuck)
    | .endUncaught :: _ =>
      -- whatever the handler did (HotSpot ignores an exception it throws), the thread exits
      (match (refl.classNamed "java/lang/Thread").bind fun tc => methodNamed refl tc "exit" 0 with
       | some g =>
         .ok (cfg.modifyThread cfg.cur fun t =>
           { t with stack := [.endExit], pending := .ofReq (.invoke (.special g) [.ref (.addr self.obj)] cfg.heap) })
       | none => .error (.unsupported "the end of a thread: Thread.exit is not part of the program"))
    | .endExit :: _ =>
      -- the JVM ends the thread holding the monitor of its `Thread` object (HotSpot's
      -- `ensure_join`): a thread that is between `isAlive()` and `wait()` in `join`
      -- cannot miss the wake-up
      bif cfg.heldByOther cfg.cur self.obj then .ok (cfg.setStatus P cfg.cur (.blocked self.obj))
      else .ok (cfg.endThread P cfg.cur)

/-- The running thread's request is the initialisation of class `c`: it waits while another
    thread initialises the class; if it starts the initialisation itself, a frame marks the
    end of it. -/
def Config.stepInit (P : Program) (r1 : Config → Req → Option Site → Stepped) (cfg : Config) (c : Nat) : Stepped :=
  let r := Req.init c cfg.heap
  bif cfg.heap.started c then
    (match cfg.initing.lookup c with
     | some j =>
       bif decide (j = cfg.cur) then r1 (cfg.resume P) r none
       else .ok (cfg.setStatus P cfg.cur (.blockedInit c))
     | none => r1 (cfg.resume P) r none)
  else
    (match P.classes c with
     | some C =>
       bif C.hasState then
         r1 { (cfg.resume P).modifyThread cfg.cur (fun t => { t with stack := .endInit c :: t.stack }) with
                          initing := (c, cfg.cur) :: cfg.initing } r none
       else r1 cfg r none
     | none => r1 cfg r none)

/-- The running thread's request is an instruction: before `monitorenter` it waits while
    another thread holds the monitor. -/
def Config.stepExec (P : Program) (r1 : Config → Req → Option Site → Stepped) (cfg : Config) (m : Method) (fr : Frame) : Stepped :=
  let r := Req.exec m fr cfg.heap
  match m.code[fr.pc]?, fr.stack with
  | some .monitorenter, .ref (.addr a) :: _ =>
    bif cfg.heldByOther cfg.cur a then .ok (cfg.setStatus P cfg.cur (.blocked a))
    else r1 (cfg.resume P) r (some (m.name, fr.pc))
  | _, _ => r1 cfg r (some (m.name, fr.pc))

/-- Is there nothing left to do to initialise class `c`: it is initialised, or it has no
    state and no initialiser of its own and the same holds of what is initialised before it? -/
def Heap.initDone (h : Heap) (T : ClassTable) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, c =>
    h.started c ||
      (match T c with
       | some C => C.clinit.isNone && !C.hasState && C.initFirst.all (h.initDone T fuel)
       | none => false)

/-- The running thread's request is a call.  The machine carries out the native methods of
    the list `isThreadNative` itself (a static method's class is initialised by the call
    first, as by any call of a static method: then the call is the machine's).  It keeps the JVM's record of the stack
    when `Throwable.fillInStackTrace` is called (the native method stores an object of
    which only the identity is known: `JVM.nativeCall`), and tells `StackTraceElement.of`
    how many frames a record has (the JVM keeps that number in the field `depth` of the
    throwable, where the model leaves 0). -/
def Config.stepInvoke (env : Env) (refl : Meta) (P : Program) (r1 : Config → Req → Option Site → Stepped) (cfg : Config)
    (t : Target) (args : List Value) : Stepped :=
  let r := Req.invoke t args cfg.heap
  match resolve P t args cfg.heap with
  | .ok ci g =>
    (match P.methods g with
     | some gm =>
       bif gm.native && isThreadNative gm.name then
         (match ci with
          | some c =>
            bif cfg.heap.initDone P.classes failDepth c then threadNative env refl P cfg gm.name args
            else
              cfg.after (.sub (.init c cfg.heap) (fun o =>
                match o with
                | .returned _ h' => .tail (.invoke t args h')
                | o => .done o) args) none
          | none => threadNative env refl P cfg gm.name args)
       else bif gm.name == elementsOfKey then
         (match args with
          | [.ref (.addr b), .int _] =>
            (match cfg.traceFor P b with
             | some tr =>
               r1 cfg (.invoke t [.ref (.addr b), .int (BitVec.ofNat 32 (tr.1.length + (callersOf env tr).length))] cfg.heap) none
             | none => r1 cfg r none)
          | _ => r1 cfg r none)
       else bif gm.name == fillInStackTraceKey then
         (match args with
          | .ref (.addr a) :: _ =>
            r1 { cfg with traces := (a, traceOf refl P cfg.heap a (cfg.sites cfg.cur), decide (cfg.cur = 0)) ::
                                               cfg.traces.filter fun e => !decide (e.1 = a) } r none
          | _ => r1 cfg r none)
       else
         -- (a native method that calls back into the program, or in which the JVM raises an
         -- exception, has a frame of its own — once its class needs nothing more to be
         -- initialised: what initialises the class runs before the method has one)
         r1 cfg r (bif gm.native && (match ci with | some c => cfg.heap.initDone P.classes failDepth c | none => true) then
                          some (gm.name, nativeSite) else none)
     | none => r1 cfg r none)
  | _ => r1 cfg r none

/-- One step of the running thread: it hands an outcome to the frame on top of its stack, or
    takes the step of its request in the heap as it is now (a thread woken from wait, sleep
    or park, or a blocked thread whose turn has come, takes its native method or instruction
    up again). -/
def Config.step (env : Env) (refl : Meta) (P : Program) (r1 : Config → Req → Option Site → Stepped) (cfg : Config) : Stepped :=
  match cfg.threads[cfg.cur]? with
  | none => .error .stuck
  | some self =>
    match self.pending with
    | .out o => cfg.stepOut refl P self (o.setHeap cfg.heap)
    | .req (.init c _) => cfg.stepInit P r1 c
    | .req (.exec m fr _) => cfg.stepExec P r1 m fr
    | .req (.invoke t args _) => cfg.stepInvoke env refl P r1 t args
    | .req (.sys e msg _) => r1 cfg (.sys e msg cfg.heap) none

/-- Run the machine: `n` steps at most. -/
def runThreadsWith (env : Env) (refl : Meta) (P : Program) (r1 : Config → Req → Option Site → Stepped) :
    Nat → Config → Option Outcome
  | 0, _ => none
  | n+1, cfg =>
    match cfg.pick env P with
    | none => none
    | some cfg1 =>
      match cfg1.step env refl P r1 with
      | .error o => some o
      | .ok cfg2 => runThreadsWith env refl P r1 n cfg2

/-- The machine with the steps of `JVM.run`. -/
def runThreads (env : Env) (refl : Meta) (P : Program) : Nat → Config → Option Outcome :=
  runThreadsWith env refl P (Config.run1 (stepNext P))

/-- The machine at the start of request `r`: one thread, the JVM's current thread. -/
def Config.start (r : Req) : Option Config :=
  match r.heap.thread with
  | some t => some { threads := #[{ obj := t, pending := .ofReq r, stack := [] }], heap := r.heap }
  | none => none

end JVM
