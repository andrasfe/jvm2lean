/-
  JVM/Facts.lean — from "call this method" to "run its body".

  NOT trusted.  `Calls P c g args h o` is what `invokestatic` does: initialise class `c`
  if necessary, then run method `g`.  The lemmas here split it into those two parts, and
  show that initialising a class without static state (and whose superclasses have none)
  does nothing at all.
-/
import JVM.Lift

namespace JVM

/-- Every class of the list initialises without changing the heap, whatever the heap. -/
def InitNoop (P : Program) : List Nat → Prop
  | [] => True
  | c :: cs => (∀ h, Runs P (.init c h) (.returned none h)) ∧ InitNoop P cs

theorem initAll_noop {P : Program} : ∀ {cs : List Nat}, InitNoop P cs → ∀ h : Heap,
    ∃ n, ∀ m, n ≤ m → initAll (fun s h' => run P m (.init s h')) cs h = some (.returned none h) := by
  intro cs
  induction cs with
  | nil => intro _ h; exact ⟨0, fun _ _ => rfl⟩
  | cons c cs ih =>
    intro hf h
    obtain ⟨n1, hn1⟩ := hf.1 h
    obtain ⟨n2, hn2⟩ := ih hf.2 h
    refine ⟨max n1 n2, fun m hm => ?_⟩
    show thenOk (run P m (.init c h)) (initAll (fun s h' => run P m (.init s h')) cs) = _
    rw [run_mono_le P hn1 (Nat.le_trans (Nat.le_max_left n1 n2) hm)]
    exact hn2 m (Nat.le_trans (Nat.le_max_right n1 n2) hm)

/-- Initialising a class that has neither a static initialiser nor static fields, and whose
    predecessors (superclass, superinterfaces with default methods) have none either and
    initialise without effect, leaves the heap as it is. -/
theorem init_noop {P : Program} {c : Nat} {C : Class} (hc : P.classes c = some C) (hs : C.hasState = false)
    (hcf : P.classes.canFail failDepth c = false)
    (hf : InitNoop P C.initFirst) (h : Heap) : Runs P (.init c h) (.returned none h) := by
  obtain ⟨n, hn⟩ := initAll_noop hf h
  refine ⟨n + 1, ?_⟩
  rw [run_init_succ]
  unfold initStep
  rw [hc]
  dsimp only
  have hcl : C.clinit = none := by
    cases hcc : C.clinit with
    | none => rfl
    | some g => simp [Class.hasState, hcc] at hs
  cases hst : h.started c with
  | true => rfl
  | false =>
    simp only [hs, hcf, hn n (Nat.le_refl n), thenCall, RetTy.proj, hcl, Bool.cond_false, Bool.false_and]

/-- A static call is: initialise the class, then run the method. -/
theorem calls_of_init_exec {P : Program} {c g : Nat} {m : Method} (hm : P.methods g = some m)
    (hn : m.native = false) {args : List Value} {h h1 : Heap} {rv : Option Value} {o : Outcome}
    (hi : Runs P (.init c h) (.returned rv h1)) (hx : Terminates P m (entryFrame m args) h1 o) :
    Calls P c g args h o := by
  obtain ⟨n1, e1⟩ := hi
  obtain ⟨n2, e2⟩ := hx
  refine ⟨max n1 n2 + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, run_mono_le P e1 (Nat.le_max_left n1 n2), thenOk, hm, hn, Bool.cond_false]
  exact run_mono_le P e2 (Nat.le_max_right n1 n2)

/-- Initialising a class whose initialisation has started does nothing. -/
theorem init_started {P : Program} {c : Nat} {C : Class} (hc : P.classes c = some C) {h : Heap}
    (hs : h.started c = true) : Runs P (.init c h) (.returned none h) := by
  refine ⟨1, ?_⟩
  rw [run_init_succ]
  unfold initStep
  rw [hc]
  simp only [hs, Bool.cond_true]

/-- Where initialising the class does nothing (it has no static state, or it is initialised
    already), calling a static method is running its body. -/
theorem calls_iff_terminates {P : Program} {c g : Nat} {m : Method} (hm : P.methods g = some m)
    (hn : m.native = false) (args : List Value) {h : Heap} (hi : Runs P (.init c h) (.returned none h))
    (o : Outcome) :
    Calls P c g args h o ↔ Terminates P m (entryFrame m args) h o := by
  constructor
  · rintro ⟨n, e⟩
    cases n with
    | zero => rw [run_zero] at e; cases e
    | succ n =>
      rw [run_invoke_succ] at e
      simp only [invokeStep, resolve] at e
      cases hr : run P n (.init c h) with
      | none => rw [hr] at e; simp [thenOk] at e
      | some o1 =>
        have := Runs.unique ⟨n, hr⟩ hi
        subst this
        rw [hr] at e
        simp only [thenOk, hm, hn, Bool.cond_false] at e
        exact ⟨n, e⟩
  · exact fun hx => calls_of_init_exec hm hn hi hx

/-- A terminating run found by evaluation. -/
theorem Runs.of_run {P : Program} {r : Req} {o : Outcome} (n : Nat) (e : run P n r = some o) : Runs P r o := ⟨n, e⟩

/-! ### A lifted method in any program that contains it

The lifted form of a method and its block certificates (`BlockSim`) are about any program `P`:
they speak of the method's bytecode `m`, whatever program it is in.  What ties a proof to one
program is only the glue: that the program has `m` as its method `g`, and what calling into its
class `c` initialises.  A proof that takes the glue — and what the method's callees do — as
hypotheses holds in every program that has the same bytecode: the next version of the subject,
for one, if the method and the ids it refers to did not change (ids are never reused:
`Gen/ids.tsv`). -/

/-- Program `Q` has the bytecode `m` as its method `g`, and calling into class `c` in heap `h`
    initialises nothing (`c` has no static state, or it is initialised already). -/
structure HasGlue (Q : Program) (c g : Nat) (m : Method) (h : Heap) : Prop where
  method : Q.methods g = some m
  init : Runs Q (.init c h) (.returned none h)

/-- Calling the method is running its bytecode, in any program that has the glue. -/
theorem HasGlue.calls_iff {Q : Program} {c g : Nat} {m : Method} {h : Heap} (hg : HasGlue Q c g m h)
    (hn : m.native = false) (args : List Value) (o : Outcome) :
    Calls Q c g args h o ↔ Terminates Q m (entryFrame m args) h o :=
  calls_iff_terminates hg.method hn args hg.init o

/-- A virtual call, given what the class table selects: if the receiver is an object of class
    `c`, class `c` selects method `g'` for `g` (`Program.select`), and that method's bytecode
    `m'` ends with `o` on the arguments, the call ends with `o`.  A proof about a caller takes
    such facts about its callees as hypotheses. -/
theorem runs_virtual_of_select {Q : Program} {g g' c a : Nat} {fs : Array Value} {m' : Method}
    {rest : List Value} {h : Heap} {o : Outcome}
    (hobj : h.get? a = some (.obj c fs)) (hsel : Q.select c g = some g') (hm : Q.methods g' = some m')
    (hn : m'.native = false) (ht : Terminates Q m' (entryFrame m' (.ref (.addr a) :: rest)) h o) :
    Runs Q (.invoke (.virtual g) (.ref (.addr a) :: rest) h) o := by
  obtain ⟨n, hrun⟩ := ht
  refine ⟨n + 1, ?_⟩
  rw [run_invoke_succ]
  simp only [invokeStep, resolve, Heap.dispatchClass, hobj, selectFor, hsel, thenOk, hm, hn, Bool.cond_false]
  exact hrun

end JVM
