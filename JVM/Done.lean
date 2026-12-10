/-
  A class whose initialisation has completed stays initialised (GitHub #8).

  `Heap.done` lists the classes whose initialisation has completed (JVMS §5.5, "fully
  initialized"); `Heap.started` holds of them.  This file proves that no request of `run` takes
  a class off the list: the outcome of a request has, in its heap, every class the request's
  heap has (`run_done`).  So a heap reached from one in which `java.lang.Math` is initialised,
  by any calls whatever, has it initialised too — which is what the specifications that assume
  `MathReady` need of the heaps a caller can reach (Specs/Client.lean).

  The native methods are a parameter of the program (`Program.native`); `run_done` assumes of
  them only that they keep the list (`NativeKeepsDone`), which the model's do by construction
  (`nativeCall` is `nativeBody` with `NativeResult.keepDone`: `nativeCall_keepsDone`).
-/
import JVM.Steps
import JVM.Native
import JVM.Threads   -- (`Req.heap`)
import JVM.Lift      -- (`Runs.unique`)

namespace JVM

/-! ### The heap operations of the instructions keep the list -/

namespace Heap

@[simp] theorem done_alloc (h : Heap) (o : HeapObj) : (h.alloc o).done = h.done := rfl
@[simp] theorem done_put (h : Heap) (a : Nat) (o : HeapObj) : (h.put a o).done = h.done := rfl
@[simp] theorem done_setStatics (h : Heap) (c : Nat) (vs : Array Value) : (h.setStatics c vs).done = h.done := rfl
@[simp] theorem done_lock (h : Heap) (a : Nat) : (h.lock a).done = h.done := rfl
@[simp] theorem done_unlock (h : Heap) (a : Nat) : (h.unlock a).done = h.done := rfl
@[simp] theorem done_markDone (h : Heap) (c : Nat) : (h.markDone c).done = c :: h.done := rfl
@[simp] theorem done_singleton (h : Heap) (n : String) (o : HeapObj) : (h.singleton n o).2.done = h.done := by
  unfold singleton; split <;> rfl
@[simp] theorem done_newStringUnits (h : Heap) (u : List Nat) : (h.newStringUnits u).2.done = h.done := rfl
@[simp] theorem done_newString (h : Heap) (s : String) : (h.newString s).2.done = h.done := rfl
@[simp] theorem done_internUnits (h : Heap) (u : List Nat) : (h.internUnits u).2.done = h.done := by
  unfold internUnits; split <;> rfl
@[simp] theorem done_intern (h : Heap) (s : String) : (h.intern s).2.done = h.done := done_internUnits h _
@[simp] theorem done_loaderObj (h : Heap) (k : Nat) : (h.loaderObj k).2.done = h.done := by
  unfold loaderObj; cases decide (k = 0) <;> simp
@[simp] theorem done_moduleObj (h : Heap) (n : String) : (h.moduleObj n).2.done = h.done := by
  unfold moduleObj; simp

@[simp] theorem done_mirror (T : ClassTable) (h : Heap) (t : Ty) : (h.mirror T t).2.done = h.done := by
  induction t generalizing h with
  | arr e ih =>
    unfold mirror; split
    · rfl
    · simp [ih]
  | _ => unfold mirror; split <;> simp

theorem done_foldl {α β : Type} (l : List α) (f : β × Heap → α → β × Heap)
    (hf : ∀ acc x, (f acc x).2.done = acc.2.done) (acc : β × Heap) : (l.foldl f acc).2.done = acc.2.done := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, hf]

theorem done_allocMulti (t : Ty) (ns : List Nat) (h : Heap) : (allocMulti t ns h).2.done = h.done := by
  induction t, ns, h using allocMulti.induct with
  | case5 e n rest h _ _ _ ih =>
    unfold allocMulti
    split <;> (try subst_vars) <;> first
      | (simp only [done_alloc]; rw [done_foldl]; intro acc x; simp_all)
      | simp_all
  | _ => simp [allocMulti]

@[simp] theorem done_foldlH {α : Type} (l : List α) (f : Heap → α → Heap)
    (hf : ∀ h x, (f h x).done = h.done) (h : Heap) : (l.foldl f h).done = h.done := by
  induction l generalizing h with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [ih, hf]

@[simp] theorem done_prepare (h : Heap) (c : Nat) (C : Class) : (h.prepare c C).done = h.done := by
  unfold prepare
  rw [done_foldlH _ _ (fun h' p => by simp), done_foldlH _ _ (fun h' p => by simp)]
  rfl

end Heap

/-! ### One instruction -/

/-- The classes of `d` are initialised in the heap of outcome `o` (if it has one). -/
def Outcome.Keeps (d : List Nat) : Outcome → Prop
  | .returned _ h => d ⊆ h.done
  | .threw _ h => d ⊆ h.done
  | .exited _ h => d ⊆ h.done
  | _ => True

/-- Every heap the result of an instruction goes on with has the classes of `d` initialised
    (after an initialisation it asks for, provided the initialisation keeps them). -/
inductive StepResult.Keeps (d : List Nat) : StepResult → Prop
  | next {fr h} : d ⊆ h.done → Keeps d (.next fr h)
  | done {o} : o.Keeps d → Keeps d (.done o)
  | raise {a h} : d ⊆ h.done → Keeps d (.raise a h)
  | sys {e msg h} : d ⊆ h.done → Keeps d (.sys e msg h)
  | call {t args ret fr h} : d ⊆ h.done → Keeps d (.call t args ret fr h)
  | init {c h f} : d ⊆ h.done → (∀ h', d ⊆ h'.done → Keeps d (f h')) → Keeps d (.init c h f)

theorem badObj_keeps (d : List Nat) (o : Option HeapObj) : (badObj o).Keeps d := by
  unfold badObj; split <;> trivial

theorem switchStep_keeps (v : I32) (st : List Value) (fr : Frame) (h : Heap) (cs : List (I32 × Nat)) (dflt : Nat) :
    (switchStep v st fr h cs dflt).Keeps h.done := by
  induction cs with
  | nil => exact .next (List.Subset.refl _)
  | cons p rest ih =>
    simp only [switchStep, Bool.cond_eq_ite]
    split
    · exact .next (List.Subset.refl _)
    · exact ih

theorem negOr_keeps (d : List Nat) (onNeg : I32 → StepResult) (ok : Unit → StepResult)
    (hn : ∀ c, (onNeg c).Keeps d) (hok : (ok ()).Keeps d) (cs : List I32) : (negOr onNeg ok cs).Keeps d := by
  induction cs with
  | nil => exact hok
  | cons c cs ih => simp only [negOr, Bool.cond_eq_ite]; split; exact hn c; exact ih

/-- One step of the proof that an instruction keeps the list. -/
macro "keeps_step" : tactic => `(tactic| first
      | apply StepResult.Keeps.next
      | apply StepResult.Keeps.raise
      | apply StepResult.Keeps.sys
      | apply StepResult.Keeps.call
      | apply StepResult.Keeps.init
      | apply StepResult.Keeps.done
      | apply switchStep_keeps
      | apply negOr_keeps
      | apply badObj_keeps
      | split
      | intro)

/-- An instruction keeps every class initialised. -/
theorem stepInstr_keeps (P : Program) (i : Instr) (fr : Frame) (h : Heap) :
    (stepInstr P i fr h).Keeps h.done := by
  cases i
  all_goals simp only [stepInstr, arrLoad, arrStore, ibin, lbin, lshift, iun, lun, fbin, dbin, fun_, dun, stackOp,
      branch, callStep, Heap.withIArr, Heap.withLArr, Heap.withRArr, Heap.withArrLen, Heap.withObj,
      Heap.withField, Heap.withStatics, Heap.withStatic, Heap.withAssignable, Ref.withAddr, Bool.cond_eq_ite]
  all_goals repeat' keeps_step
  all_goals (try simp_all [Outcome.Keeps, Heap.done_allocMulti, List.subset_def])

theorem Outcome.Keeps.mono {d d' : List Nat} {o : Outcome} (hd : d ⊆ d') (ho : o.Keeps d') : o.Keeps d := by
  cases o <;> simp_all [Outcome.Keeps] <;> exact List.Subset.trans hd ho

/-! ### One request -/

/-- `k` carries out requests keeping the classes initialised. -/
def KeepsAll (k : Req → Option Outcome) : Prop := ∀ r o, k r = some o → o.Keeps r.heap.done

/-- Whatever carries out the sub-requests keeping the classes initialised, the outcome has the
    classes of `d` initialised. -/
def Next.Keeps (d : List Nat) (nx : Next) : Prop :=
  ∀ k, KeepsAll k → ∀ o, nx.interp k = some o → o.Keeps d

namespace Next

theorem keeps_done {d : List Nat} {o : Outcome} (h : o.Keeps d) : (Next.done o).Keeps d := by
  intro k _ o' ho; simp only [interp, Option.some.injEq] at ho; subst ho; exact h

theorem keeps_tail {d : List Nat} {r : Req} (h : d ⊆ r.heap.done) : (Next.tail r).Keeps d := by
  intro k hk o ho; exact (hk r o ho).mono h

theorem keeps_req {d : List Nat} {r : Req} (h : d ⊆ r.heap.done) : (Next.req r).Keeps d := keeps_tail h

theorem keeps_sub {d : List Nat} {r : Req} {f : Outcome → Next} {ks : List Value} (h : d ⊆ r.heap.done)
    (hf : ∀ o, o.Keeps d → (f o).Keeps d) : (Next.sub r f ks).Keeps d := by
  intro k hk o ho
  simp only [interp] at ho
  split at ho
  · cases ho
  · next o1 h1 => exact hf o1 ((hk r o1 h1).mono h) k hk o ho

theorem keeps_ok {d : List Nat} {r : Req} {g : Heap → Next} {ks : List Value} (h : d ⊆ r.heap.done)
    (hg : ∀ h', d ⊆ h'.done → (g h').Keeps d) : (Next.ok r g ks).Keeps d := by
  apply keeps_sub h; intro o ho; split
  · exact hg _ ho
  · exact keeps_done ho

theorem keeps_call {d : List Nat} {r : Req} {ret : RetTy} {g : ret.Carrier → Heap → Next} {gx : Nat → Heap → Next}
    {ks : List Value} (h : d ⊆ r.heap.done)
    (hg : ∀ x h', d ⊆ h'.done → (g x h').Keeps d) (hgx : ∀ a h', d ⊆ h'.done → (gx a h').Keeps d) :
    (Next.call r ret g gx ks).Keeps d := by
  apply keeps_sub h; intro o ho; split
  · split
    · exact hg _ _ ho
    · exact keeps_done trivial
  · exact hgx _ _ ho
  · exact keeps_done ho

theorem keeps_threw {d : List Nat} {r : Req} {gx : Nat → Heap → Next} {ks : List Value} (h : d ⊆ r.heap.done)
    (hgx : ∀ a h', d ⊆ h'.done → (gx a h').Keeps d) : (Next.threw r gx ks).Keeps d := by
  apply keeps_sub h; intro o ho; split
  · exact hgx _ _ ho
  · exact keeps_done ho

end Next

/-- The native methods of `P` keep the list (those of the model: `nativeCall_keepsDone`). -/
def NativeKeepsDone (P : Program) : Prop :=
  ∀ cs key args h, match P.native cs key args h with
    | .ret _ h2 | .sys _ _ h2 | .call _ _ h2 | .init _ h2 => h.done ⊆ h2.done
    | .fail o => o.Keeps h.done

theorem nativeCall_keepsDone (env : Env) (refl : Meta) (cs : ClassTable) (key : String) (args : List Value)
    (h : Heap) : match nativeCall env refl cs key args h with
      | .ret _ h2 | .sys _ _ h2 | .call _ _ h2 | .init _ h2 => h.done ⊆ h2.done
      | .fail o => o.Keeps h.done := by
  unfold nativeCall
  cases nativeBody env refl cs key args h with
  | fail o => cases o <;> simp [NativeResult.keepDone, Outcome.Keeps, List.Subset.refl]
  | _ => simp [NativeResult.keepDone, List.Subset.refl]

theorem catchNext_keeps (P : Program) (m : Method) (fr : Frame) (a : Nat) (h : Heap) {d : List Nat}
    (hd : d ⊆ h.done) : (catchNext P m fr a h).Keeps d := by
  unfold catchNext
  generalize covering m.handlers fr.pc = rows
  induction rows with
  | nil => exact Next.keeps_done hd
  | cons row rest ih =>
    obtain ⟨oc, t⟩ := row
    cases oc with
    | none => simp only [dispatch]; apply Next.keeps_req; exact hd
    | some c =>
      simp only [dispatch]
      cases P.catches h a c
      · exact ih
      · apply Next.keeps_req; exact hd

theorem toNext_keeps (P : Program) (m : Method) (fr : Frame) {d : List Nat} {r : StepResult}
    (hr : r.Keeps d) : (r.toNext P m fr).Keeps d := by
  induction hr with
  | next h => exact Next.keeps_tail h
  | done h => exact Next.keeps_done h
  | raise h => exact catchNext_keeps P m fr _ _ h
  | sys h => exact Next.keeps_threw h (fun a h' hh => catchNext_keeps P m fr a h' hh)
  | call h =>
    exact Next.keeps_call h (fun _ _ hh => Next.keeps_tail hh) (fun a h' hh => catchNext_keeps P m fr a h' hh)
  | init h _ ih =>
    exact Next.keeps_call h (fun _ h' hh => ih h' hh) (fun a h' hh => catchNext_keeps P m fr a h' hh)

theorem execNext_keeps (P : Program) (m : Method) (fr : Frame) (h : Heap) : (execNext P m fr h).Keeps h.done := by
  unfold execNext; split
  · exact Next.keeps_done trivial
  · exact toNext_keeps P m fr (stepInstr_keeps P _ fr h)

theorem enterNext_keeps {P : Program} (hP : NativeKeepsDone P) (g : Nat) (args : List Value) (h : Heap)
    {d : List Nat} (hd : d ⊆ h.done) : (enterNext P g args h).Keeps d := by
  unfold enterNext
  split
  · exact Next.keeps_done trivial
  · next gm hgm =>
    simp only [Bool.cond_eq_ite]; split
    · have hn := hP P.classes gm.name args h
      split <;> simp_all
      · exact Next.keeps_done (List.Subset.trans hd hn)
      · exact Next.keeps_sub (List.Subset.trans hd hn) (fun o ho => Next.keeps_done ho)
      · exact Next.keeps_sub (List.Subset.trans hd hn) (fun o ho => Next.keeps_done ho)
      · exact Next.keeps_tail (List.Subset.trans hd hn)
      · exact Next.keeps_done (Outcome.Keeps.mono hd hn)
    · exact Next.keeps_tail hd

theorem dispatchClass_keeps (h : Heap) (a : Nat) (o : Outcome) (d : List Nat)
    (hr : h.dispatchClass a = .error o) : o.Keeps d := by
  unfold Heap.dispatchClass at hr
  split at hr <;> simp at hr
  subst hr; exact badObj_keeps _ _

theorem resolve_fail_keeps (P : Program) (t : Target) (args : List Value) (h : Heap) (o : Outcome) (d : List Nat)
    (hr : resolve P t args h = .fail o) : o.Keeps d := by
  unfold resolve selectFor at hr
  repeat' split at hr
  all_goals (try simp only [Resolved.fail.injEq, reduceCtorEq] at hr)
  all_goals (try (subst hr; trivial))
  all_goals (try (subst hr; exact dispatchClass_keeps h _ _ d (by assumption)))
  all_goals (try (rw [← hr]; trivial))
  all_goals (try (simp only [Bool.cond_eq_ite] at hr; split at hr <;> simp at hr; subst hr; trivial))
  all_goals (rw [← hr]; trivial)

theorem invokeNext_keeps {P : Program} (hP : NativeKeepsDone P) (t : Target) (args : List Value) (h : Heap) :
    (invokeNext P t args h).Keeps h.done := by
  unfold invokeNext
  split
  · next o hr => exact Next.keeps_done (resolve_fail_keeps P t args h o _ hr)
  · exact Next.keeps_tail (List.Subset.refl _)
  · split
    · exact enterNext_keeps hP _ _ _ (List.Subset.refl _)
    · exact Next.keeps_ok (List.Subset.refl _) (fun h' hh => enterNext_keeps hP _ _ _ hh)

theorem initFailureNext_keeps (P : Program) (how : InitFail → Nat) (c : Nat) (args : List Value) (h : Heap)
    {d : List Nat} (hd : d ⊆ h.done) : (initFailureNext P how c args h).Keeps d := by
  unfold initFailureNext
  split
  · exact Next.keeps_done trivial
  · unfold thrownNext
    refine Next.keeps_sub (by simp [Req.heap, hd]) (fun o ho => ?_)
    split
    · exact Next.keeps_done trivial
    · exact Next.keeps_done ho

theorem initAllNext_keeps (cs : List Nat) (h : Heap) (k : Heap → Next) (kx : Nat → Heap → Next) {d : List Nat}
    (hd : d ⊆ h.done) (hk : ∀ h', d ⊆ h'.done → (k h').Keeps d) (hkx : ∀ a h', d ⊆ h'.done → (kx a h').Keeps d) :
    (initAllNext cs h k kx).Keeps d := by
  induction cs generalizing h with
  | nil => exact hk h hd
  | cons c cs ih =>
    unfold initAllNext
    refine Next.keeps_sub hd (fun o ho => ?_)
    split
    · exact ih _ ho
    · exact hkx _ _ ho
    · exact Next.keeps_done ho

theorem initNext_keeps (P : Program) (c : Nat) (h : Heap) : (initNext P c h).Keeps h.done := by
  unfold initNext
  split
  · exact Next.keeps_done trivial
  · simp only [Bool.cond_eq_ite]
    split
    · exact Next.keeps_done (List.Subset.refl _)
    · split
      · exact initFailureNext_keeps P _ c [] h (List.Subset.refl _)
      · refine initAllNext_keeps _ _ _ _ (by split <;> simp) (fun h2 hh => ?_)
          (fun a h2 hh => ?_)
        · split
          · exact Next.keeps_done (by split <;> simp_all [Outcome.Keeps, List.subset_def])
          · split
            · exact Next.keeps_done trivial
            · exact Next.keeps_call hh
                (fun _ h3 hh3 => Next.keeps_done (by simp_all [Outcome.Keeps, List.subset_def]))
                (fun a h3 hh3 => initFailureNext_keeps P _ c _ h3 hh3)
        · split
          · exact initFailureNext_keeps P _ c _ h2 hh
          · exact Next.keeps_done trivial

theorem sysNext_keeps (P : Program) (e : SysExn) (msg : SysMsg) (h : Heap) : (sysNext P e msg h).Keeps h.done := by
  unfold sysNext
  split
  · exact Next.keeps_done trivial
  · refine Next.keeps_ok (List.Subset.refl _) (fun h1 hh => ?_)
    split
    all_goals exact Next.keeps_ok (by simp [Req.heap, hh]) (fun h3 hh3 => Next.keeps_done hh3)

theorem stepNext_keeps {P : Program} (hP : NativeKeepsDone P) (r : Req) : (stepNext P r).Keeps r.heap.done := by
  cases r with
  | exec m fr h => exact execNext_keeps P m fr h
  | invoke t args h => exact invokeNext_keeps hP t args h
  | init c h => exact initNext_keeps P c h
  | sys e msg h => exact sysNext_keeps P e msg h

/-! ### Every request -/

/-- **No request takes a class off the list**: the outcome of a request, if it has a heap, has
    every class initialised that the request's heap has. -/
theorem run_keeps {P : Program} (hP : NativeKeepsDone P) : ∀ n, KeepsAll (run P n) := by
  intro n
  induction n with
  | zero => intro r o ho; simp [run] at ho
  | succ n ih => intro r o ho; rw [run_succ] at ho; exact stepNext_keeps hP r (run P n) ih o ho

/-- The model's native methods keep the list. -/
theorem prog_nativeKeepsDone (P : Program) (env : Env) (refl : Meta) (hn : P.native = nativeCall env refl) :
    NativeKeepsDone P := by
  intro cs key args h; rw [hn]; exact nativeCall_keepsDone env refl cs key args h

/-! ### A run that passes through a request

The start-up is millions of instructions: no evaluation follows it to its end.  But it is a
chain of requests, each of which either is the next one (`tail`) or waits for the outcome of a
sub-request.  `reqRun` follows the first `j` links of the chain, carrying out each sub-request
with `run P N`; whatever the whole run ends with, so does the run from where `reqRun` stops
(`reqRun_runs`).  With `run_keeps`, its heap has the classes initialised that that request's
heap has. -/

/-- Follow `j` links of the chain of requests from `r` (sub-requests carried out with fuel `N`). -/
def reqRun (P : Program) (N : Nat) : Nat → Req → Option Req
  | 0, r => some r
  | j + 1, r =>
    match stepNext P r with
    | .tail r' => reqRun P N j r'
    | .sub r1 f _ =>
      (match run P N r1 with
       | some o =>
         (match f o with
          | .tail r' => reqRun P N j r'
          | _ => none)
       | none => none)
    | .done _ => none

theorem reqRun_runs (P : Program) (N : Nat) : ∀ (j : Nat) (r r' : Req) (o : Outcome),
    reqRun P N j r = some r' → Runs P r o → Runs P r' o := by
  intro j
  induction j with
  | zero => intro r r' o hj hr; simp only [reqRun, Option.some.injEq] at hj; subst hj; exact hr
  | succ j ih =>
    intro r r' o hj hr
    obtain ⟨n, hn⟩ := hr
    cases n with
    | zero => rw [run_zero] at hn; cases hn
    | succ n =>
      rw [run_succ] at hn
      simp only [reqRun] at hj
      split at hj
      · next r1 he => rw [he] at hn; exact ih r1 r' o hj ⟨n, hn⟩
      · next r1 f ks he =>
        rw [he] at hn
        simp only [Next.interp] at hn
        split at hj
        · next o1 h1 =>
          split at hn
          · cases hn
          · next o2 h2 =>
            have e : o2 = o1 := Runs.unique ⟨n, h2⟩ ⟨N, h1⟩
            subst e
            split at hj
            · next r2 hf => rw [hf] at hn; exact ih r2 r' o hj ⟨n, hn⟩
            · cases hj
        · cases hj
      · cases hj

/-- A run that passes through request `r'` ends with every class initialised that the heap of
    `r'` has. -/
theorem runs_keeps_of_reqRun {P : Program} (hP : NativeKeepsDone P) {N j : Nat} {r r' : Req} {o : Outcome}
    (hj : reqRun P N j r = some r') (hr : Runs P r o) : o.Keeps r'.heap.done := by
  obtain ⟨n, hn⟩ := reqRun_runs P N j r r' o hj hr
  exact run_keeps hP n r' o hn

end JVM
