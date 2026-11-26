/-
  Specs/Lib.lean — helpers shared by the specifications.

  NOT trusted: only definitions used to *state* observations about runs of the model
  (`returnsB`, `throwsB`) and lemmas about them.
-/
import JVM

namespace SpecLib
open JVM

/-- The run `r` returned exactly the value `v`. -/
def returnsB (r : Option Outcome) (v : Value) : Bool :=
  match r with
  | some (.returned (some x) _) => decide (x = v)
  | _ => false

/-- The run `r` ended with an uncaught exception of class `cls`. -/
def throwsB (r : Option Outcome) (cls : String) : Bool :=
  match r with
  | some (.threw e _) => decide (e.cls = cls)
  | _ => false

/-- A concrete run of the model that returns `v` is a terminating call returning `v`. -/
theorem returns_of_run {P : Program} {g : Nat} {args : List Value} {h : Heap} {v : Value} (n : Nat)
    (hr : returnsB (invoke P n g args h) v = true) :
    ∃ h', Calls P g args h (.returned (some v) h') := by
  unfold returnsB at hr
  split at hr
  · rename_i x h' heq
    have hx : x = v := of_decide_eq_true hr
    exact ⟨h', n, by rw [heq, hx]⟩
  · cases hr

/-- A concrete run of the model that throws `cls` is a terminating call throwing `cls`. -/
theorem throws_of_run {P : Program} {g : Nat} {args : List Value} {h : Heap} {cls : String} (n : Nat)
    (hr : throwsB (invoke P n g args h) cls = true) :
    ∃ m h', Calls P g args h (.threw { cls := cls, msg := m } h') := by
  unfold throwsB at hr
  split at hr
  · rename_i e h' heq
    have hc : e.cls = cls := of_decide_eq_true hr
    exact ⟨e.msg, h', n, by rw [heq, ← hc]⟩
  · cases hr

/-- A concrete run with outcome `o` is a terminating call with outcome `o`. -/
theorem calls_of_run {P : Program} {g : Nat} {args : List Value} {h : Heap} {o : Outcome} (n : Nat)
    (hr : invoke P n g args h = some o) : Calls P g args h o := ⟨n, hr⟩

end SpecLib
