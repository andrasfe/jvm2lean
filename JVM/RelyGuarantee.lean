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
    moves of the others keep (what it relies on) holds all along the run, and of its outcome;
  * the frame of a step (`step_frames`, `moveBy_frames`): a plain step of the running thread
    (an instruction, an exception of the JVM, an outcome handed to its continuation) leaves the
    other threads' records, the running thread and the classes being initialised as they were —
    what a thread's guarantee is stated with, move by move.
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

/-! ### What a step of the running thread leaves alone -/

theorem setThread_other (cfg : Config) {i j : Nat} (t : ThreadRec) (h : j ≠ i) :
    (cfg.setThread i t).threads[j]? = cfg.threads[j]? := by
  simp [Config.setThread, Ne.symm h]

theorem modifyThread_other (cfg : Config) {i j : Nat} (f : ThreadRec → ThreadRec) (h : j ≠ i) :
    (cfg.modifyThread i f).threads[j]? = cfg.threads[j]? := by
  unfold Config.modifyThread; split
  · exact setThread_other cfg _ h
  · rfl

theorem modifyThread_cur (cfg : Config) (i : Nat) (f : ThreadRec → ThreadRec) :
    (cfg.modifyThread i f).cur = cfg.cur := by
  unfold Config.modifyThread; split <;> rfl

theorem modifyThread_initing (cfg : Config) (i : Nat) (f : ThreadRec → ThreadRec) :
    (cfg.modifyThread i f).initing = cfg.initing := by
  unfold Config.modifyThread; split <;> rfl

theorem setStatus_other (cfg : Config) (P : Program) {i j : Nat} (s : ThreadStatus) (h : j ≠ i) :
    (cfg.setStatus P i s).threads[j]? = cfg.threads[j]? := by
  unfold Config.setStatus; split
  · exact setThread_other cfg _ h
  · rfl

theorem setStatus_cur (cfg : Config) (P : Program) (i : Nat) (s : ThreadStatus) : (cfg.setStatus P i s).cur = cfg.cur := by
  unfold Config.setStatus; split <;> rfl

theorem setStatus_initing (cfg : Config) (P : Program) (i : Nat) (s : ThreadStatus) :
    (cfg.setStatus P i s).initing = cfg.initing := by
  unfold Config.setStatus; split <;> rfl

theorem resume_other (cfg : Config) (P : Program) {j : Nat} (h : j ≠ cfg.cur) : (cfg.resume P).threads[j]? = cfg.threads[j]? := by
  unfold Config.resume; split
  · cases decide (_ = ThreadStatus.runnable) <;> simp [cond, setStatus_other _ _ _ h]
  · rfl

theorem resume_cur (cfg : Config) (P : Program) : (cfg.resume P).cur = cfg.cur := by
  unfold Config.resume; split
  · cases decide (_ = ThreadStatus.runnable) <;> simp [cond, setStatus_cur]
  · rfl

theorem resume_initing (cfg : Config) (P : Program) : (cfg.resume P).initing = cfg.initing := by
  unfold Config.resume; split
  · cases decide (_ = ThreadStatus.runnable) <;> simp [cond, setStatus_initing]
  · rfl

/-- The configuration a step of the running thread leads to has the other threads' records,
    the running thread and the classes being initialised as they were. -/
def Frames (cfg c' : Config) : Prop :=
  (∀ j, j ≠ cfg.cur → c'.threads[j]? = cfg.threads[j]?) ∧ c'.cur = cfg.cur ∧ c'.initing = cfg.initing

theorem Frames.trans {c1 c2 c3 : Config} (h12 : Frames c1 c2) (h23 : Frames c2 c3) : Frames c1 c3 := by
  refine ⟨fun j hj => ?_, h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩
  rw [h23.1 j (by rw [h12.2.1]; exact hj), h12.1 j hj]

theorem frames_modifyThread (cfg : Config) (f : ThreadRec → ThreadRec) : Frames cfg (cfg.modifyThread cfg.cur f) :=
  ⟨fun _ hj => modifyThread_other cfg f hj, modifyThread_cur cfg _ f, modifyThread_initing cfg _ f⟩

theorem frames_heap (cfg : Config) (h : Heap) : Frames cfg { cfg with heap := h } := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem frames_withHeapOf (cfg : Config) (o : Outcome) : Frames cfg (cfg.withHeapOf o) := by
  cases o <;> exact ⟨fun _ _ => rfl, rfl, rfl⟩

theorem frames_resume (cfg : Config) (P : Program) : Frames cfg (cfg.resume P) :=
  ⟨fun _ hj => resume_other cfg P hj, resume_cur cfg P, resume_initing cfg P⟩

theorem frames_setStatus (cfg : Config) (P : Program) (s : ThreadStatus) : Frames cfg (cfg.setStatus P cfg.cur s) :=
  ⟨fun _ hj => setStatus_other cfg P s hj, setStatus_cur cfg P _ s, setStatus_initing cfg P _ s⟩

/-- `after`: the running thread's record changes, and the heap; nothing else. -/
theorem after_frames {cfg c' : Config} {nx : Next} {site : Option Site} (h : cfg.after nx site = .ok c') : Frames cfg c' := by
  unfold Config.after at h
  split at h <;> (try simp at h)
  all_goals first
    | (cases h; exact (frames_modifyThread cfg _).trans (frames_withHeapOf _ _))
    | (cases h; exact (frames_modifyThread cfg _).trans (frames_heap _ _))

theorem run1_frames {sn : Req → Next} {cfg c' : Config} {r : Req} {site : Option Site}
    (h : Config.run1 sn cfg r site = .ok c') : Frames cfg c' := after_frames h

/-- **A step of an instruction** (the running thread's pending request is one): the other
    threads' records, the running thread and the classes being initialised stay as they were —
    at `monitorenter` too, which blocks the running thread or lets it go on. -/
theorem stepExec_frames {P : Program} {cfg c' : Config} {m : Method} {fr : Frame}
    (h : cfg.stepExec P (Config.run1 (stepNext P)) m fr = .ok c') : Frames cfg c' := by
  unfold Config.stepExec at h
  split at h
  · revert h
    cases cfg.heldByOther cfg.cur _ <;> intro h
    · exact (frames_resume cfg P).trans (run1_frames h)
    · cases h; exact frames_setStatus cfg P _
  · exact run1_frames h

/-- What the running thread does next is not one of the machine's own operations on threads
    (the native methods of `isThreadNative`, the start and end of a class's initialisation, the
    end of a thread): an instruction, an exception of the JVM, or an outcome handed to the
    continuation on top of its stack. -/
def Plain (self : ThreadRec) : Prop :=
  (∃ m fr h, self.pending = .req (.exec m fr h)) ∨ (∃ e msg h, self.pending = .req (.sys e msg h)) ∨
  (∃ o k site keeps rest, self.pending = .out o ∧ self.stack = .fn k site keeps :: rest)

/-- **A plain step of the running thread leaves the other threads alone**: their records, which
    thread runs, and the classes being initialised are as they were. -/
theorem step_frames {env : Env} {refl : Meta} {P : Program} {cfg c' : Config} {self : ThreadRec}
    (hself : cfg.threads[cfg.cur]? = some self) (hp : Plain self)
    (h : cfg.step env refl P (Config.run1 (stepNext P)) = .ok c') : Frames cfg c' := by
  unfold Config.step at h
  rw [hself] at h
  simp only at h
  rcases hp with ⟨m, fr, h0, he⟩ | ⟨e, msg, h0, he⟩ | ⟨o, k, site, keeps, rest, he, hs⟩
  · rw [he] at h; exact stepExec_frames h
  · rw [he] at h; exact run1_frames h
  · rw [he] at h
    simp only at h
    unfold Config.stepOut at h
    split at h
    · simp at h
    · simp at h
    · simp at h
    · rw [hs] at h
      exact (frames_modifyThread cfg _).trans (after_frames h)

/-- ... and so of a move: when the thread the environment picked takes a plain step, the
    configuration after the move has the other threads' records of the configuration it was
    picked in. -/
theorem moveBy_frames {env : Env} {refl : Meta} {P : Program} {i : Nat} {c c' : Config}
    (hm : MoveBy env refl P i c c') :
    ∃ c1, c.pick env P = some c1 ∧ c1.cur = i ∧
      ((∃ self, c1.threads[i]? = some self ∧ Plain self) → ∀ j, j ≠ i → c'.threads[j]? = c1.threads[j]?) := by
  obtain ⟨c1, hp, hi, hs⟩ := hm
  refine ⟨c1, hp, hi, fun ⟨self, hself, hpl⟩ j hj => ?_⟩
  subst hi
  exact (step_frames hself hpl hs).1 j hj

end JVM
