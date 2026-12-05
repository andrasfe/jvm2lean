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
-/
import JVM.Exec
import JVM.Threads   -- (`Req.heap`; stage 2 is about the machine with threads)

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

end JVM
