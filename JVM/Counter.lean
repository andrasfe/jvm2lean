/-
  JVM/Counter.lean — a counter guarded by a monitor, proved under a stated rely (issue #14).

  NOT trusted: definitions over `JVM/Threads.lean` and theorems about them, checked by the kernel.

  `inc` is `synchronized (this) { count++; }` (field 0 of the object, an `int`).  Thread `i`
  runs it on the object at `o`.  Between `monitorenter` and `monitorexit` (pc 2 to 8) the
  other threads may take any number of moves; what thread `i` relies on is that

  * their moves are plain (instructions, exceptions of the JVM, outcomes handed back: no
    operation of the machine on threads), and
  * while thread `i` holds the monitor of `o`, they leave `count` alone — what every thread
    that writes `count` only inside `synchronized (o)` does, the monitor being held by one
    thread at a time.

  Under that rely, whatever the environment schedules, thread `i`'s read, add and write of
  `count` happen as one: when it reaches pc 8, `count` is one more than when it entered the
  monitor (`inc_adds_one`).  The proof is rely and guarantee within a window (`rg_in`): the
  invariant `Inv` (thread `i` holds the monitor and its frame and `count` are as the code says)
  is kept by thread `i`'s own moves (its guarantee, by stepping the instructions) and by the
  others' (the rely, with the frame of a plain step, `moveBy_frames`, and the machine's
  bookkeeping of monitors when it switches threads, `keeps_pick`).
-/
import JVM.RelyGuarantee

namespace JVM

section
variable (env : Env) (refl : Meta) (P : Program)

/-- The machine gets from `c` to `c'` in moves, each from a configuration of `W`. -/
inductive ReachIn (W : Config → Prop) : Config → Config → Prop
  | refl (c : Config) : ReachIn W c c
  | step {c1 c2 c3 : Config} : W c1 → Move env refl P c1 c2 → ReachIn W c2 c3 → ReachIn W c1 c3

theorem ReachIn.reach {W : Config → Prop} {c c' : Config} (h : ReachIn env refl P W c c') :
    Reach env refl P c c' := by
  induction h with
  | refl c => exact .refl c
  | step _ hm _ ih => exact .step hm ih

/-- **Rely and guarantee within a window.**  If, from configurations of `W`, thread `i`'s
    moves are steps of `G` and the other threads' moves steps of `R`, and both keep `I`, then
    `I` holds all along a run of moves from configurations of `W`. -/
theorem rg_in (i : Nat) (W I : Config → Prop) (G R : Config → Config → Prop)
    (hg : ∀ c c', W c → MoveBy env refl P i c c' → G c c')
    (hr : ∀ j c c', j ≠ i → W c → MoveBy env refl P j c c' → R c c')
    (hgI : Stable I G) (hrI : Stable I R)
    {c c' : Config} (hreach : ReachIn env refl P W c c') (h0 : I c) : I c' := by
  revert h0
  induction hreach with
  | refl => exact id
  | step hw hm _ ih =>
    intro h0
    apply ih
    obtain ⟨j, hj⟩ := hm.moveBy
    by_cases hji : j = i
    · subst hji; exact hgI _ _ h0 (hg _ _ hw hj)
    · exact hrI _ _ h0 (hr j _ _ hji hw hj)

end

/-- The entries thread `i` has in the monitor of the object at `a`: in the heap while it
    runs, in its record otherwise. -/
def Config.entries (c : Config) (i a : Nat) : Nat :=
  if i = c.cur then c.heap.lockCount a
  else match c.threads[i]? with
       | some t => (t.locks.lookup a).getD 0
       | none => 0

/-- What thread `i` does next. -/
def Config.pendingOf (c : Config) (i : Nat) : Option Pending := (c.threads[i]?).map (·.pending)

theorem modifyThread_self (cfg : Config) (i : Nat) (f : ThreadRec → ThreadRec) :
    (cfg.modifyThread i f).threads[i]? = (cfg.threads[i]?).map f := by
  unfold Config.modifyThread
  split
  · rename_i t ht
    simp [Config.setThread, ht, Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.1 ht).1]
  · simp_all

theorem modifyThread_heap (cfg : Config) (i : Nat) (f : ThreadRec → ThreadRec) :
    (cfg.modifyThread i f).heap = cfg.heap := by
  unfold Config.modifyThread; split <;> rfl

theorem timeUp_threads (c : Config) (b : Bool) (k : Nat) : (c.timeUp b k).threads = c.threads := by
  unfold Config.timeUp; cases b <;> rfl

namespace Counter

/-- `void inc()`: `synchronized (this) { count++; }`, `count` being field 0, an `int`. -/
def inc : Method :=
  { name := "Counter.inc:()V", maxLocals := 1,
    code := #[.aload 0, .monitorenter, .aload 0, .aload 0, .getfield 0 .int, .iconst 1#32, .iadd,
              .putfield 0 .int, .aload 0, .monitorexit, .return_] }

/-- `count` of the object at `o`. -/
def count (h : Heap) (o : Nat) : Option I32 :=
  match h.get? o with
  | some (.obj _ fs) =>
    match (fs[0]? : Option Value) with
    | some (.int v) => some v
    | _ => none
  | _ => none

/-- Thread running `inc` on the object at `o`, at `pc` with the operand stack `st`. -/
def frameAt (o pc : Nat) (st : List Value) : Pending :=
  .req (.exec inc { pc := pc, locals := [.ref (.addr o)], stack := st } {})

/-- What the code says at each pc inside the monitor, `count` being `v` at `monitorenter`. -/
def shape (v : I32) (o : Nat) (h : Heap) : Nat → List Value → Prop
  | 2, st => st = [] ∧ count h o = some v
  | 3, st => st = [.ref (.addr o)] ∧ count h o = some v
  | 4, st => st = [.ref (.addr o), .ref (.addr o)] ∧ count h o = some v
  | 5, st => st = [.int v, .ref (.addr o)] ∧ count h o = some v
  | 6, st => st = [.int 1#32, .int v, .ref (.addr o)] ∧ count h o = some v
  | 7, st => st = [.int (v + 1#32), .ref (.addr o)] ∧ count h o = some v
  | 8, st => st = [] ∧ count h o = some (v + 1#32)
  | _, _ => True

/-- Thread `i` is inside the monitor in `inc` (pc 2 to 8). -/
def Inside (i o : Nat) (c : Config) : Prop :=
  ∃ pc st, c.pendingOf i = some (frameAt o pc st) ∧ 2 ≤ pc ∧ pc ≤ 8

/-- The invariant: inside the monitor, thread `i` holds it, and its frame and `count` are
    as the code says. -/
def Inv (i o : Nat) (v : I32) (c : Config) : Prop :=
  ∀ pc st, c.pendingOf i = some (frameAt o pc st) → 2 ≤ pc → pc ≤ 8 →
    0 < c.entries i o ∧ shape v o c.heap pc st

/-- What `Inv` looks at is the same in `c'` as in `c`. -/
def Keeps (i o : Nat) (c c' : Config) : Prop :=
  c'.pendingOf i = c.pendingOf i ∧ c'.entries i o = c.entries i o ∧ count c'.heap o = count c.heap o

theorem Keeps.trans {i o : Nat} {c1 c2 c3 : Config} (h12 : Keeps i o c1 c2) (h23 : Keeps i o c2 c3) :
    Keeps i o c1 c3 :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩

theorem shape_count {v : I32} {o : Nat} {h h' : Heap} {pc : Nat} {st : List Value}
    (hc : count h' o = count h o) (hs : shape v o h pc st) : shape v o h' pc st := by
  match pc, hs with
  | 2, hs => exact ⟨hs.1, hc ▸ hs.2⟩
  | 3, hs => exact ⟨hs.1, hc ▸ hs.2⟩
  | 4, hs => exact ⟨hs.1, hc ▸ hs.2⟩
  | 5, hs => exact ⟨hs.1, hc ▸ hs.2⟩
  | 6, hs => exact ⟨hs.1, hc ▸ hs.2⟩
  | 7, hs => exact ⟨hs.1, hc ▸ hs.2⟩
  | 8, hs => exact ⟨hs.1, hc ▸ hs.2⟩
  | n + 9, _ => trivial
  | 0, _ => trivial
  | 1, _ => trivial

theorem Inv.keeps {i o : Nat} {v : I32} {c c' : Config} (hk : Keeps i o c c') (h : Inv i o v c) : Inv i o v c' := by
  intro pc st hp h2 h8
  obtain ⟨hl, hs⟩ := h pc st (hk.1 ▸ hp) h2 h8
  exact ⟨hk.2.1 ▸ hl, shape_count hk.2.2 hs⟩

/-! ### The machine's bookkeeping when it picks a thread -/

theorem keeps_heap {i o : Nat} (c : Config) (h : Heap) (hobjs : h.objs = c.heap.objs) (hlocks : h.locks = c.heap.locks) :
    Keeps i o c { c with heap := h } := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [Config.entries, Heap.lockCount, hlocks]
  · simp [count, Heap.get?, hobjs]

theorem keeps_timeUp {i o : Nat} (c : Config) (b : Bool) (k : Nat) : Keeps i o c (c.timeUp b k) := by
  unfold Config.timeUp
  cases b
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [Bool.cond_true]
    apply keeps_heap <;> (unfold Heap.waitedTo; cases decide (c.deadlineOf k ≤ c.heap.waited) <;> rfl)

theorem keeps_switchTo {i o : Nat} (c : Config) (j : Nat) (hi : (c.threads[i]?).isSome) :
    Keeps i o c (c.switchTo j) := by
  unfold Config.switchTo
  by_cases hj : j = c.cur
  · simp only [hj, decide_true, Bool.cond_true]; exact ⟨rfl, rfl, rfl⟩
  · simp only [hj, decide_false, Bool.cond_false]
    split
    · exact ⟨rfl, rfl, rfl⟩
    · rename_i t ht
      refine ⟨?_, ?_, by simp [count, Heap.get?, modifyThread_heap]⟩
      · by_cases hic : i = c.cur
        · subst hic; simp only [Config.pendingOf, modifyThread_self, Option.map_map]; cases c.threads[c.cur]? <;> rfl
        · simp [Config.pendingOf, modifyThread_other _ _ hic]
      · by_cases hij : i = j
        · subst hij
          simp [Config.entries, hj, Heap.lockCount, ht]
        · by_cases hic : i = c.cur
          · subst hic
            obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.1 hi
            simp [Config.entries, hij, modifyThread_self, hti, Heap.lockCount]
          · simp [Config.entries, hij, hic, modifyThread_other _ _ hic]

/-- Picking a thread changes nothing `Inv` looks at (of a thread that exists). -/
theorem keeps_pick {env : Env} {P : Program} {i o : Nat} {c c1 : Config} (hp : c.pick env P = some c1)
    (hi : (c.threads[i]?).isSome) : Keeps i o c c1 := by
  have hsw : ∀ (c' : Config) (k : Nat), c'.threads = c.threads → Keeps i o c c' → Keeps i o c (c'.switchTo k) :=
    fun c' k ht hk => hk.trans (keeps_switchTo _ _ (by rw [ht]; exact hi))
  unfold Config.pick Heap.answerUnlogged at hp
  simp only [Bool.cond_eq_ite] at hp
  repeat' (split at hp)
  all_goals first
    | (simp at hp; done)
    | (cases hp; exact hsw _ _ rfl (keeps_heap _ _ rfl rfl))
    | (cases hp; exact hsw _ _ (timeUp_threads _ _ _) (keeps_timeUp _ _ _))
    | (cases hp; exact hsw _ _ (timeUp_threads _ _ _) ((keeps_heap _ _ rfl rfl).trans (keeps_timeUp _ _ _)))

/-! ### Thread `i`'s own moves (its guarantee) -/

theorem count_some {h : Heap} {o : Nat} {v : I32} (hc : count h o = some v) :
    ∃ C fs, h.get? o = some (.obj C fs) ∧ fs[0]? = some (.int v) := by
  unfold count at hc
  split at hc
  · rename_i C fs hg
    refine ⟨C, fs, hg, ?_⟩
    split at hc
    · rename_i w hw; cases hc; exact hw
    · simp at hc
  · simp at hc

theorem count_put {h : Heap} {o C : Nat} {fs : Array Value} {w x : I32} (hg : h.get? o = some (.obj C fs))
    (hf : fs[0]? = some (.int w)) : count (h.put o (.obj C (fs.setIfInBounds 0 (.int x)))) o = some x := by
  have ho : o < h.objs.size := (Array.getElem?_eq_some_iff.1 hg).1
  have h0 : 0 < fs.size := (Array.getElem?_eq_some_iff.1 hf).1
  simp [count, Heap.put, Heap.get?, Array.getElem?_setIfInBounds_self_of_lt ho, Array.getElem?_setIfInBounds_self_of_lt h0]

/-- The running thread's instruction led to the next one of `inc`: `Inv` holds after it if the
    code's shape does there. -/
theorem inv_after {o : Nat} {v : I32} {c1 c' : Config} {t : ThreadRec} (ht : c1.threads[c1.cur]? = some t)
    {pc' : Nat} {st' : List Value} {h' : Heap} {site : Option Site}
    (hstep : c1.after (.tail (.exec inc { pc := pc', locals := [.ref (.addr o)], stack := st' } h')) site = .ok c')
    (hgood : 2 ≤ pc' → pc' ≤ 8 → 0 < h'.lockCount o ∧ shape v o h' pc' st') : Inv c1.cur o v c' := by
  unfold Config.after at hstep
  cases hstep
  intro pc st hp h2 h8
  simp [Config.pendingOf, modifyThread_self, ht, Pending.ofReq, Req.setHeap, frameAt] at hp
  obtain ⟨rfl, rfl⟩ := hp
  simpa [Config.entries, modifyThread_cur, Req.heap] using hgood h2 h8

theorem step_inside {env : Env} {refl : Meta} {P : Program} {o : Nat} {v : I32} {c1 c' : Config} {t : ThreadRec}
    {pc : Nat} {st : List Value}
    (ht : c1.threads[c1.cur]? = some t) (hp : t.pending = frameAt o pc st)
    (h2 : 2 ≤ pc) (h8 : pc ≤ 8) (hl : 0 < c1.heap.lockCount o) (hs : shape v o c1.heap pc st)
    (hstep : c1.step env refl P (Config.run1 (stepNext P)) = .ok c') : Inv c1.cur o v c' := by
  unfold Config.step at hstep
  rw [ht] at hstep
  simp only [hp, frameAt] at hstep
  rcases (show pc = 2 ∨ pc = 3 ∨ pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨rfl, hc⟩ := hs
    simp [Config.stepExec, inc, Config.run1, stepNext, execNext, stepInstr, StepResult.toNext, Next.req,
      Req.setHeap, Frame.advance, getLocal] at hstep
    exact inv_after ht hstep fun _ _ => ⟨hl, rfl, hc⟩
  · obtain ⟨rfl, hc⟩ := hs
    simp [Config.stepExec, inc, Config.run1, stepNext, execNext, stepInstr, StepResult.toNext, Next.req,
      Req.setHeap, Frame.advance, getLocal] at hstep
    exact inv_after ht hstep fun _ _ => ⟨hl, rfl, hc⟩
  · obtain ⟨rfl, hc⟩ := hs
    obtain ⟨C, fs, hg, hf⟩ := count_some hc
    simp [Config.stepExec, inc, Config.run1, stepNext, execNext, stepInstr, StepResult.toNext, Next.req,
      Req.setHeap, Frame.advance, Heap.withField, Heap.withObj, hg, hf, RetTy.proj, RetTy.pushTo] at hstep
    exact inv_after ht hstep fun _ _ => ⟨hl, rfl, hc⟩
  · obtain ⟨rfl, hc⟩ := hs
    simp [Config.stepExec, inc, Config.run1, stepNext, execNext, stepInstr, StepResult.toNext, Next.req,
      Req.setHeap, Frame.advance] at hstep
    exact inv_after ht hstep fun _ _ => ⟨hl, rfl, hc⟩
  · obtain ⟨rfl, hc⟩ := hs
    simp [Config.stepExec, inc, Config.run1, stepNext, execNext, stepInstr, StepResult.toNext, Next.req,
      Req.setHeap, Frame.advance, ibin] at hstep
    exact inv_after ht hstep fun _ _ => ⟨hl, rfl, hc⟩
  · obtain ⟨rfl, hc⟩ := hs
    obtain ⟨C, fs, hg, hf⟩ := count_some hc
    simp [Config.stepExec, inc, Config.run1, stepNext, execNext, stepInstr, StepResult.toNext, Next.req,
      Req.setHeap, Frame.advance, Heap.withObj, hg, FTy.store] at hstep
    exact inv_after ht hstep fun _ _ => ⟨by simpa [Heap.put, Heap.lockCount] using hl, rfl, count_put hg hf⟩
  · obtain ⟨rfl, hc⟩ := hs
    simp [Config.stepExec, inc, Config.run1, stepNext, execNext, stepInstr, StepResult.toNext, Next.req,
      Req.setHeap, Frame.advance, getLocal] at hstep
    exact inv_after ht hstep fun _ h => absurd h (by omega)

theorem frameAt_inj {o pc pc' : Nat} {st st' : List Value} (h : frameAt o pc st = frameAt o pc' st') :
    pc = pc' ∧ st = st' := by
  simp [frameAt] at h; exact h

theorem thread_of_pending {c : Config} {i : Nat} {p : Pending} (h : c.pendingOf i = some p) :
    ∃ t, c.threads[i]? = some t ∧ t.pending = p := by
  unfold Config.pendingOf at h
  cases ht : c.threads[i]? with
  | none => simp [ht] at h
  | some t => simp [ht] at h; exact ⟨t, rfl, h⟩

/-- **Guarantee**: a move of thread `i` inside the monitor keeps `Inv`. -/
theorem guarantee {env : Env} {refl : Meta} {P : Program} {i o : Nat} {v : I32} {c c' : Config}
    (hm : MoveBy env refl P i c c') (hw : Inside i o c) (hI : Inv i o v c) : Inv i o v c' := by
  obtain ⟨c1, hp, hcur, hs⟩ := hm
  obtain ⟨pc, st, hpend, h2, h8⟩ := hw
  obtain ⟨t0, ht0, _⟩ := thread_of_pending hpend
  have hk := keeps_pick (i := i) (o := o) hp (by simp [ht0])
  have hI1 := hI.keeps hk
  have hpend1 : c1.pendingOf i = some (frameAt o pc st) := hk.1.trans hpend
  obtain ⟨t, ht, htp⟩ := thread_of_pending hpend1
  obtain ⟨hl, hsh⟩ := hI1 pc st hpend1 h2 h8
  subst hcur
  simp [Config.entries] at hl
  exact step_inside ht htp h2 h8 hl hsh hs

/-- **The rely** of thread `i`, while it is inside the monitor of `o`: the other threads' moves
    are plain, and while thread `i` holds the monitor they leave `count` alone. -/
def Rely (env : Env) (refl : Meta) (P : Program) (i o : Nat) : Prop :=
  ∀ j c c', j ≠ i → Inside i o c → MoveBy env refl P j c c' →
    (∀ c1, c.pick env P = some c1 → ∃ self, c1.threads[j]? = some self ∧ Plain self) ∧
    (0 < c.entries i o → count c'.heap o = count c.heap o)

/-- ... under which the other threads' moves keep `Inv`. -/
theorem rely_keeps {env : Env} {refl : Meta} {P : Program} {i o j : Nat} {v : I32} {c c' : Config}
    (hrely : Rely env refl P i o) (hji : j ≠ i) (hm : MoveBy env refl P j c c') (hw : Inside i o c)
    (hI : Inv i o v c) : Inv i o v c' := by
  obtain ⟨hplain, hcount⟩ := hrely j c c' hji hw hm
  obtain ⟨c1, hp, hcur, hs⟩ := hm
  obtain ⟨pc, st, hpend, h2, h8⟩ := hw
  obtain ⟨t0, ht0, _⟩ := thread_of_pending hpend
  have hk := keeps_pick (i := i) (o := o) hp (by simp [ht0])
  have hl : 0 < c.entries i o := (hI pc st hpend h2 h8).1
  obtain ⟨self, hself, hpl⟩ := hplain c1 hp
  subst hcur
  have hf := step_frames hself hpl hs
  have hti : c'.threads[i]? = c1.threads[i]? := hf.1 i (Ne.symm hji)
  have hk2 : Keeps i o c1 c' := by
    refine ⟨by simp [Config.pendingOf, hti], ?_, ?_⟩
    · simp [Config.entries, hf.2.1, Ne.symm hji, hti]
    · rw [hcount hl, hk.2.2]
  exact hI.keeps (hk.trans hk2)

/-- **`count++` under the monitor is atomic.**  Under the rely, along any moves the machine
    makes while thread `i` is inside the monitor, whatever the environment schedules, `Inv`
    holds. -/
theorem inc_inv {env : Env} {refl : Meta} {P : Program} {i o : Nat} {v : I32} {c c' : Config}
    (hrely : Rely env refl P i o) (hreach : ReachIn env refl P (Inside i o) c c') (h0 : Inv i o v c) :
    Inv i o v c' :=
  rg_in env refl P i (Inside i o) (Inv i o v) (fun c c' => Inside i o c ∧ (Inv i o v c → Inv i o v c'))
    (fun c c' => Inside i o c ∧ (Inv i o v c → Inv i o v c'))
    (fun _ _ hw hm => ⟨hw, guarantee hm hw⟩)
    (fun _ _ _ hji hw hm => ⟨hw, rely_keeps hrely hji hm hw⟩)
    (fun _ _ h g => g.2 h) (fun _ _ h g => g.2 h) hreach h0

/-- **The counter goes up by one.**  Thread `i` has just entered the monitor of `o` in `inc`
    (pc 2) when `count` is `v`.  Under the rely, in any configuration the machine reaches while
    thread `i` is inside the monitor in which it has written `count` back (pc 8), `count` is
    `v + 1` — the other threads' moves in between notwithstanding. -/
theorem inc_adds_one {env : Env} {refl : Meta} {P : Program} {i o : Nat} {v : I32} {c c' : Config}
    (hrely : Rely env refl P i o)
    (hstart : c.pendingOf i = some (frameAt o 2 [])) (hheld : 0 < c.entries i o) (hc : count c.heap o = some v)
    (hreach : ReachIn env refl P (Inside i o) c c') (hend : c'.pendingOf i = some (frameAt o 8 [])) :
    count c'.heap o = some (v + 1#32) := by
  have h0 : Inv i o v c := by
    intro pc st hp _ _
    obtain ⟨rfl, rfl⟩ := frameAt_inj (Option.some.inj (hstart.symm.trans hp))
    exact ⟨hheld, rfl, hc⟩
  exact ((inc_inv hrely hreach h0) 8 [] hend (by omega) (by omega)).2.2

end Counter

end JVM
