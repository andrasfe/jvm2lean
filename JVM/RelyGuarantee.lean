/-
  JVM/RelyGuarantee.lean — statements about the machine with threads (issue #14, first stage).

  NOT trusted: definitions over `JVM/Threads.lean` and theorems about them, checked by the kernel.

  The machine with threads (`runThreads`) is what a program with threads, or with stream
  sockets, runs on: at each move the environment picks a thread (`Config.pick`), which takes
  one step (`Config.step`).  Here:
  * `Move`, `Ends`, `Reach`: one move, a move that ends the run, the moves from one
    configuration to another; `RunsT`: a run of the machine ends with an outcome
    (the `Runs` of `JVM.run`), and `runsT_iff`: that is reaching a configuration from which a
    move ends it;
  * `runsT_of_runs`: a run of `JVM.run` that does not ask for threads is one of the machine
    (`runThreads_one`), so what is proved about `JVM.run` holds on it;
  * an invariant of every move holds in every configuration the machine reaches
    (`Reach.inv`), and its form for interference — **rely and guarantee** (`rg_inv`,
    `rg_ends`): a property that the moves of one thread keep (its guarantee) and that the
    moves of the others keep (what it relies on) holds all along the run, and of its outcome.
-/
import JVM.ThreadsOne

namespace JVM

section
variable (env : Env) (refl : Meta) (P : Program)

/-- One move of the machine: the environment picks a thread, which takes a step. -/
def Move (c c' : Config) : Prop :=
  ∃ c1, c.pick env P = some c1 ∧ c1.step env refl P (Config.run1 (stepNext P)) = .ok c'

/-- The move of thread `i` (the thread the environment picked). -/
def MoveBy (i : Nat) (c c' : Config) : Prop :=
  ∃ c1, c.pick env P = some c1 ∧ c1.cur = i ∧ c1.step env refl P (Config.run1 (stepNext P)) = .ok c'

/-- A move that ends the run with `o` (by thread `i`). -/
def EndsBy (i : Nat) (c : Config) (o : Outcome) : Prop :=
  ∃ c1, c.pick env P = some c1 ∧ c1.cur = i ∧ c1.step env refl P (Config.run1 (stepNext P)) = .error o

def Ends (c : Config) (o : Outcome) : Prop :=
  ∃ c1, c.pick env P = some c1 ∧ c1.step env refl P (Config.run1 (stepNext P)) = .error o

/-- The machine gets from `c` to `c'` in moves. -/
inductive Reach : Config → Config → Prop
  | refl (c : Config) : Reach c c
  | step {c1 c2 c3 : Config} : Move env refl P c1 c2 → Reach c2 c3 → Reach c1 c3

/-- A run of the machine from `c` ends with `o`. -/
def RunsT (c : Config) (o : Outcome) : Prop := ∃ n, runThreads env refl P n c = some o

theorem Move.moveBy {c c' : Config} (h : Move env refl P c c') : ∃ i, MoveBy env refl P i c c' := by
  obtain ⟨c1, hp, hs⟩ := h
  exact ⟨c1.cur, c1, hp, rfl, hs⟩

theorem Ends.endsBy {c : Config} {o : Outcome} (h : Ends env refl P c o) : ∃ i, EndsBy env refl P i c o := by
  obtain ⟨c1, hp, hs⟩ := h
  exact ⟨c1.cur, c1, hp, rfl, hs⟩

theorem Reach.trans {c1 c2 c3 : Config} (h12 : Reach env refl P c1 c2) (h23 : Reach env refl P c2 c3) :
    Reach env refl P c1 c3 := by
  induction h12 with
  | refl => exact h23
  | step hm _ ih => exact .step hm (ih h23)

theorem runThreads_succ (n : Nat) (c : Config) :
    runThreads env refl P (n + 1) c =
      match c.pick env P with
      | none => none
      | some c1 =>
        match c1.step env refl P (Config.run1 (stepNext P)) with
        | .error o => some o
        | .ok c2 => runThreads env refl P n c2 := rfl

/-- **A run is moves, then a move that ends it.** -/
theorem runsT_iff {c : Config} {o : Outcome} :
    RunsT env refl P c o ↔ ∃ c', Reach env refl P c c' ∧ Ends env refl P c' o := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing c with
    | zero => simp [runThreads, runThreadsWith] at hn
    | succ n ih =>
      rw [runThreads_succ] at hn
      cases hp : c.pick env P with
      | none => simp [hp] at hn
      | some c1 =>
        rw [hp] at hn
        simp only at hn
        cases hs : c1.step env refl P (Config.run1 (stepNext P)) with
        | error o' =>
          rw [hs] at hn
          simp only [Option.some.injEq] at hn
          subst hn
          exact ⟨c, .refl c, c1, hp, hs⟩
        | ok c2 =>
          rw [hs] at hn
          obtain ⟨c', hr, he⟩ := ih hn
          exact ⟨c', .step ⟨c1, hp, hs⟩ hr, he⟩
  · rintro ⟨c', hr, c1, hp, hs⟩
    induction hr with
    | refl c =>
      refine ⟨1, ?_⟩
      rw [runThreads_succ, hp]
      simp only [hs]
    | step hm _ ih =>
      obtain ⟨n, hn⟩ := ih hp
      obtain ⟨d1, hd, hds⟩ := hm
      refine ⟨n + 1, ?_⟩
      rw [runThreads_succ, hd]
      simp only [hds]
      exact hn

/-- **What `JVM.run` does, the machine does**: a run of `JVM.run` that does not ask for threads
    (`quietRun`) is a run of the machine started with the same request, with the same outcome. -/
theorem runsT_of_runs {n : Nat} {r : Req} {o : Outcome} (hr : run P n r = some o) (hq : quietRun P n r = true)
    {cfg : Config} (hc : Config.start r = some cfg) : RunsT env refl P cfg o := by
  obtain ⟨m, hm⟩ := runThreads_one env refl P n r o hr hq cfg hc
  exact ⟨m, hm m (Nat.le_refl m)⟩

/-! ### Invariants, rely and guarantee -/

/-- A property that every move keeps holds in every configuration the machine reaches. -/
theorem Reach.inv (I : Config → Prop) (hI : ∀ c c', I c → Move env refl P c c' → I c')
    {c c' : Config} (hr : Reach env refl P c c') (h0 : I c) : I c' := by
  induction hr with
  | refl => exact h0
  | step hm _ ih => exact ih (hI _ _ h0 hm)

/-- Thread `i` **guarantees** `G`: each of its moves is a step of `G`. -/
def Guarantees (i : Nat) (G : Config → Config → Prop) : Prop :=
  ∀ c c', MoveBy env refl P i c c' → G c c'

/-- The other threads keep to `R`, which thread `i` **relies** on: each of their moves is a
    step of `R`. -/
def ReliesOn (i : Nat) (R : Config → Config → Prop) : Prop :=
  ∀ j c c', j ≠ i → MoveBy env refl P j c c' → R c c'

/-- `I` is **stable** under `R`: a step of `R` keeps it. -/
def Stable (I : Config → Prop) (R : Config → Config → Prop) : Prop := ∀ c c', I c → R c c' → I c'

/-- **Rely and guarantee.** If thread `i`'s moves are steps of `G`, the other threads' moves
    are steps of `R`, and both keep `I`, then `I` holds in every configuration the machine
    reaches from one in which it holds — whatever the environment schedules. -/
theorem rg_inv (i : Nat) (I : Config → Prop) (G R : Config → Config → Prop)
    (hg : Guarantees env refl P i G) (hr : ReliesOn env refl P i R) (hgI : Stable I G) (hrI : Stable I R)
    {c c' : Config} (hreach : Reach env refl P c c') (h0 : I c) : I c' := by
  refine Reach.inv env refl P I (fun c c' hc hm => ?_) hreach h0
  obtain ⟨j, hj⟩ := hm.moveBy
  by_cases hji : j = i
  · subst hji
    exact hgI c c' hc (hg c c' hj)
  · exact hrI c c' hc (hr j c c' hji hj)

/-- ... and of the outcome: if each move that ends the run, from a configuration in which
    `I` holds, ends it with an outcome of `Q`, then every outcome of the machine from a
    configuration in which `I` holds is one of `Q`. -/
theorem rg_ends (i : Nat) (I : Config → Prop) (G R : Config → Config → Prop) (Q : Outcome → Prop)
    (hg : Guarantees env refl P i G) (hr : ReliesOn env refl P i R) (hgI : Stable I G) (hrI : Stable I R)
    (hQ : ∀ c o, I c → Ends env refl P c o → Q o)
    {c : Config} {o : Outcome} (h0 : I c) (hrun : RunsT env refl P c o) : Q o := by
  obtain ⟨c', hreach, he⟩ := (runsT_iff env refl P).1 hrun
  exact hQ c' o (rg_inv env refl P i I G R hg hr hgI hrI hreach h0) he

end

end JVM
