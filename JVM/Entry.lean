/-
  JVM/Entry.lean — methods named by their signature.

  Part of what a statement means (like `Calls`): read it with the statements.  A theorem names
  a method as the program's text does, `owner.name:descriptor`
  (`com/thealgorithms/maths/GCD.gcd:(II)I`), not by the numbers the converter gave the class
  and the method — numbers that change when a class is added to the program.  The same
  statement is then a statement about any program that has the method.

  * `entryOf refl P e`: where program `P` has the method `e`.  The class is the one the program
    has under the name before the dot (`Meta.classNamed`, the table by which the program's
    reflection finds classes by name); the method is the one of the methods that class
    declares (`Meta.execs`) whose name in the program is `e`.  A class declares at most one
    method with a name and a descriptor (JVMS §4.6), and `entryOf` is a function: there is
    exactly one answer or none.
  * `Resolves refl P e c g k`: `e` is method `g` of class `c`, entered as `k` says.
  * `RunsEntry refl P e args h o`: calling `e` on `args` (for an instance method the receiver
    first) in heap `h` ends with `o` — a static method by its class (`invokestatic`: the class
    is initialised first), a constructor or private method directly (`invokespecial`), any
    other instance method by the class of the receiver (`invokevirtual`, `invokeinterface`):
    which method runs is the model's dispatch.

  `Gen/Entries.lean` (written by `scripts/entries.py`) proves `Resolves` for the methods the
  specifications are about; `kernel_rfl` (below) checks such a lemma by evaluation in the
  kernel.
-/
import Lean
import JVM.Native
import JVM.Exec

namespace JVM

/-- The class part of an entry `owner.name:descriptor` (no class or method name of the JVM
    has a dot: JVMS §4.2.1, §4.2.2). -/
def entryOwner (e : String) : String := String.ofList (e.toList.takeWhile (· != '.'))

/-- How a method is entered. -/
inductive EntryKind where
  /-- `invokestatic`: a static method, by its class. -/
  | static
  /-- `invokespecial`: a constructor or a private method, on the receiver, directly. -/
  | special
  /-- `invokevirtual`: a method of a class; the class of the receiver selects what runs. -/
  | virtual
  /-- `invokeinterface`: a method of an interface; the class of the receiver selects. -/
  | interface
deriving DecidableEq, Repr, Inhabited

/-- What the call instruction names for an entry of kind `k`: method `g` of class `c`. -/
def EntryKind.target (k : EntryKind) (c g : Nat) : Target :=
  match k with
  | .static => .static c g
  | .special => .special g
  | .virtual => .virtual g
  | .interface => .interface c g

/-- The kind of entry the method `x` of class `c` is: by its access flags, and whether `c` is
    an interface. -/
def entryKind (P : Program) (c : Nat) (x : ExecMeta) : EntryKind :=
  bif x.isStatic then .static
  else bif x.isPrivate || x.name == "<init>" then .special
  else bif (match P.classes c with | some C => C.isInterface | none => false) then .interface
  else .virtual

/-- The class that has the name before the dot, and of the methods it declares the one whose
    name in the program is `e`. -/
def entryMeta (refl : Meta) (P : Program) (e : String) : Option (Nat × ExecMeta) :=
  (refl.classNamed (entryOwner e)).bind fun c =>
    ((refl.execs c).find? fun x => (x.id.bind P.methods).map (·.name) == some e).map (c, ·)

/-- Where program `P` has the method `e`: its class, its id, and how it is entered. -/
def entryOf (refl : Meta) (P : Program) (e : String) : Option (Nat × Nat × EntryKind) :=
  (entryMeta refl P e).bind fun p => p.2.id.map fun g => (p.1, g, entryKind P p.1 p.2)

/-- `e` is method `g` of class `c` of program `P`, entered as `k`. -/
def Resolves (refl : Meta) (P : Program) (e : String) (c g : Nat) (k : EntryKind) : Prop :=
  entryOf refl P e = some (c, g, k)

/-- Calling the method `e` of `P` on `args` in heap `h` ends with outcome `o`. -/
def RunsEntry (refl : Meta) (P : Program) (e : String) (args : List Value) (h : Heap) (o : Outcome) : Prop :=
  ∃ c g k, entryOf refl P e = some (c, g, k) ∧ Runs P (.invoke (k.target c g) args h) o

theorem Resolves.intro {refl : Meta} {P : Program} {e : String} {c g : Nat} {k : EntryKind}
    (h : entryOf refl P e = some (c, g, k)) : Resolves refl P e c g k := h

/-- A name has one class, one method and one way in. -/
theorem Resolves.unique {refl : Meta} {P : Program} {e : String} {c g c' g' : Nat} {k k' : EntryKind}
    (h1 : Resolves refl P e c g k) (h2 : Resolves refl P e c' g' k') : c = c' ∧ g = g' ∧ k = k' := by
  unfold Resolves at h1 h2
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl, rfl⟩

/-- The method is the program's method `g`, and its name is `e`. -/
theorem Resolves.method {refl : Meta} {P : Program} {e : String} {c g : Nat} {k : EntryKind}
    (h : Resolves refl P e c g k) : ∃ m, P.methods g = some m ∧ m.name = e := by
  unfold Resolves entryOf entryMeta at h
  cases hc : refl.classNamed (entryOwner e) with
  | none => rw [hc] at h; cases h
  | some c0 =>
    rw [hc] at h
    simp only [Option.bind_some] at h
    cases hf : (refl.execs c0).find? (fun x => (x.id.bind P.methods).map (·.name) == some e) with
    | none => rw [hf] at h; cases h
    | some x =>
      rw [hf] at h
      have hp := List.find?_some hf
      simp only [Option.map_some, Option.bind_some] at h
      cases hid : x.id with
      | none => rw [hid] at h; cases h
      | some g0 =>
        rw [hid] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        rw [hid] at hp
        simp only [Option.bind_some] at hp
        cases hm : P.methods g0 with
        | none => rw [hm] at hp; cases hp
        | some m =>
          rw [hm] at hp
          simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hp
          exact ⟨m, rfl, hp⟩

/-- The class is the one the program has under the owner's name. -/
theorem Resolves.cls {refl : Meta} {P : Program} {e : String} {c g : Nat} {k : EntryKind}
    (h : Resolves refl P e c g k) : refl.classNamed (entryOwner e) = some c := by
  unfold Resolves entryOf entryMeta at h
  cases hc : refl.classNamed (entryOwner e) with
  | none => rw [hc] at h; cases h
  | some c0 =>
    rw [hc] at h
    simp only [Option.bind_some] at h
    cases hf : (refl.execs c0).find? (fun x => (x.id.bind P.methods).map (·.name) == some e) with
    | none => rw [hf] at h; cases h
    | some x =>
      rw [hf] at h
      simp only [Option.map_some, Option.bind_some] at h
      cases hid : x.id with
      | none => rw [hid] at h; cases h
      | some g0 =>
        rw [hid] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [h.1]

/-- Calling an entry is running the call its kind names. -/
theorem runsEntry_iff {refl : Meta} {P : Program} {e : String} {c g : Nat} {k : EntryKind}
    {args : List Value} {h : Heap} {o : Outcome} (hr : Resolves refl P e c g k) :
    RunsEntry refl P e args h o ↔ Runs P (.invoke (k.target c g) args h) o := by
  constructor
  · rintro ⟨c', g', k', he, hrun⟩
    have := Resolves.unique hr he
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact hrun
  · intro hrun
    exact ⟨c, g, k, hr, hrun⟩

/-- Calling a static entry is calling the method of its class (`Calls`). -/
theorem runsEntry_static {refl : Meta} {P : Program} {e : String} {c g : Nat}
    {args : List Value} {h : Heap} {o : Outcome} (hr : Resolves refl P e c g .static) :
    RunsEntry refl P e args h o ↔ Calls P c g args h o :=
  runsEntry_iff hr

/-- A concrete run of the model with fuel `n` is a run of the entry. -/
theorem runsEntry_of_run {refl : Meta} {P : Program} {e : String} {c g : Nat} {k : EntryKind}
    {args : List Value} {h : Heap} {o : Outcome} (hr : Resolves refl P e c g k) (n : Nat)
    (hrun : run P n (.invoke (k.target c g) args h) = some o) : RunsEntry refl P e args h o :=
  (runsEntry_iff hr).2 ⟨n, hrun⟩

open Lean Elab Tactic Meta in
/-- Close a goal `a = b` with `Eq.refl b`, leaving it to the **kernel** to check that `a`
    evaluates to `b`.  Unlike `decide +kernel` this works under hypotheses and with variables
    in the goal (an arbitrary environment `env`): the kernel evaluates as far as the term
    determines, and rejects the proof if that is not all the way to `b`. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  match tgt.eq? with
  | some (ty, _, rhs) =>
    let u ← getLevel ty
    g.assign (mkApp2 (mkConst ``Eq.refl [u]) ty rhs)
    replaceMainGoal []
  | none => throwError "kernel_rfl: the goal is not an equation"

end JVM
