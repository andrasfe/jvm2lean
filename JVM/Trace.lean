/-
  What a run asked of its environment (GitHub #4, stage 1).

  The model asks its environment (`Env` in `JVM/Native.lean`) where the JVM specification leaves
  something open: the time, a file's contents, a connection's arrival, ...  Every such question
  goes through the helpers next to `Heap.ask` (`Heap.answer`, `Heap.answerText`, ...), which
  also write it to `Heap.log` — all but the schedule of the machine with threads
  (`Heap.answerUnlogged`, asked in `Config.pick` only), which `run` never asks.  The model never reads the log (scripts/check_log.py keeps it so:
  `env.answer` and `env.text` are called only in those helpers, and `.log` is read only by them
  and here), so the log changes no outcome but the log itself.

  `runT` is `run` with the questions the run asked, oldest first: a theorem about a call can say
  which questions it asks, with their arguments, in which order (`Asks`).

  Stage 2, the machine with threads: what a program sends on a stream socket is no question to
  the environment (the bytes go to the other end, which the model does not keep).
  `runThreadsT` is `runThreads` with the native methods the run called, in order: each with its
  arguments and, for a write, the bytes of memory it is to send (`NativeCall`); `runThreadsT_fst`
  shows it runs exactly as `runThreads`.  `SendsT` states which calls a run makes and which
  questions it asks.
-/
import JVM.Exec
import JVM.RelyGuarantee   -- (`Req.heap`, `RunsT`: stage 2 is about the machine with threads)

namespace JVM

/-- The heap an outcome ends with (none if the run did not end in one). -/
def Outcome.heap? : Outcome → Option Heap
  | .returned _ h => some h
  | .threw _ h => some h
  | .exited _ h => some h
  | .unsupported _ => none
  | .stuck => none

/-- The questions in the log of `h'` that are not in that of `h`, oldest first. -/
def Heap.askedSince (h h' : Heap) : List Question :=
  (h'.log.take (h'.log.length - h.log.length)).reverse

/-- `run`, with the questions the run asked, oldest first (none if it did not end in a heap). -/
def runT (P : Program) (n : Nat) (r : Req) : Option Outcome × List Question :=
  let o := run P n r
  (o, match o.bind Outcome.heap? with
      | some h' => r.heap.askedSince h'
      | none => [])

/-- `runT` runs as `run` does. -/
theorem runT_fst (P : Program) (n : Nat) (r : Req) : (runT P n r).1 = run P n r := rfl

/-- `Asks P r o qs`: request `r` terminates with outcome `o`, having asked the questions `qs`
    of its environment, in this order. -/
def Asks (P : Program) (r : Req) (o : Outcome) (qs : List Question) : Prop :=
  ∃ n, runT P n r = (some o, qs)

/-- What asks also runs. -/
theorem Asks.runs {P : Program} {r : Req} {o : Outcome} {qs : List Question} (h : Asks P r o qs) :
    Runs P r o := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← runT_fst, hn]⟩


/-! ### Stage 2: the native methods the machine with threads calls -/

/-- The keys of the native methods that write the bytes of one piece of memory (address and
    length), and of those that write several pieces (address and number of `iovec`s). -/
def writeKeys : List String :=
  [socketWriteKey, "sun/nio/ch/UnixFileDispatcherImpl.write0:(Ljava/io/FileDescriptor;JI)I",
   "sun/nio/ch/DatagramDispatcher.write0:(Ljava/io/FileDescriptor;JI)I"]
def writevKeys : List String :=
  [socketWritevKey, "sun/nio/ch/UnixFileDispatcherImpl.writev0:(Ljava/io/FileDescriptor;JI)J",
   "sun/nio/ch/DatagramDispatcher.writev0:(Ljava/io/FileDescriptor;JI)J"]

/-- The bytes a write is to send: the memory its arguments name (none for other calls). -/
def callBytes (h : Heap) (key : String) (args : List Value) : List Nat :=
  match args with
  | [.ref _, .long addr, .int len] =>
    bif writeKeys.contains key then (h.gather [(addr.toNat, len.toNat)]).getD []
    else bif writevKeys.contains key then ((iovecs h addr.toNat len.toNat).bind h.gather).getD []
    else []
  | _ => []

/-- A call of a native method, as the running thread makes it: the method, the arguments,
    whether the thread takes up a call that had to wait (a write that waited for room, ...:
    the thread was not runnable), and the bytes a write is to send (`callBytes`). -/
structure NativeCall where
  key : String
  args : List Value
  resumed : Bool
  bytes : List Nat
deriving DecidableEq, Repr

/-- The native method the running thread calls in its next step, if it calls one: its request
    is a call of a native method whose class needs nothing more to be initialised (otherwise
    the step initialises the class, and the call is made in a later step). -/
def Config.nativeCall? (P : Program) (c : Config) : Option NativeCall :=
  match c.threads[c.cur]? with
  | some self =>
    (match self.pending with
     | .req (.invoke t args _) =>
       (match resolve P t args c.heap with
        | .ok ci g =>
          (match P.methods g with
           | some gm =>
             bif gm.native && (match ci with | some k => c.heap.initDone P.classes failDepth k | none => true) then
               some { key := gm.name, args := args, resumed := !decide (self.status = .runnable),
                      bytes := callBytes c.heap gm.name args }
             else none
           | none => none)
        | _ => none)
     | _ => none)
  | none => none

/-- `runThreads`, with the native methods the run called, in order. -/
def runThreadsT (env : Env) (refl : Meta) (P : Program) : Nat → Config → Option Outcome × List NativeCall
  | 0, _ => (none, [])
  | n+1, cfg =>
    match cfg.pick env P with
    | none => (none, [])
    | some cfg1 =>
      let call := (cfg1.nativeCall? P).toList
      match cfg1.step env refl P (Config.run1 (stepNext P)) with
      | .error o => (some o, call)
      | .ok cfg2 => ((runThreadsT env refl P n cfg2).1, call ++ (runThreadsT env refl P n cfg2).2)

/-- `runThreadsT` runs as `runThreads` does. -/
theorem runThreadsT_fst (env : Env) (refl : Meta) (P : Program) (n : Nat) (c : Config) :
    (runThreadsT env refl P n c).1 = runThreads env refl P n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [runThreadsT, runThreads, runThreadsWith]
    cases c.pick env P with
    | none => rfl
    | some c1 =>
      simp only
      cases c1.step env refl P (Config.run1 (stepNext P)) with
      | error o => rfl
      | ok c2 => exact ih c2

/-- `SendsT env refl P c o calls qs`: the machine with threads, from `c`, ends with outcome `o`,
    having called the native methods `calls` and asked its environment the questions `qs`
    (all but the schedule: `Config.pick`), in this order. -/
def SendsT (env : Env) (refl : Meta) (P : Program) (c : Config) (o : Outcome) (calls : List NativeCall)
    (qs : List Question) : Prop :=
  ∃ n, runThreadsT env refl P n c = (some o, calls) ∧ o.heap?.map c.heap.askedSince = some qs

/-- What sends also runs. -/
theorem SendsT.runs {env : Env} {refl : Meta} {P : Program} {c : Config} {o : Outcome}
    {calls : List NativeCall} {qs : List Question} (h : SendsT env refl P c o calls qs) :
    RunsT env refl P c o := by
  obtain ⟨n, hn, _⟩ := h
  exact ⟨n, by rw [← runThreadsT_fst, hn]⟩

end JVM
