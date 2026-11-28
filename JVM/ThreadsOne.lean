/-
  JVM/ThreadsOne.lean — on one thread the machine with threads is `JVM.run`.

  NOT trusted (theorems).
-/
import JVM.Threads

namespace JVM

/-- An outcome that ends the run for the model: it cannot go on. -/
def Outcome.aborts : Outcome → Bool
  | .unsupported _ => true
  | .stuck => true
  | _ => false

/-- A step all of whose continuations hand an aborting outcome on unchanged. -/
inductive Next.Strict : Next → Prop
  | done (o : Outcome) : Strict (.done o)
  | sub (r : Req) (k : Outcome → Next) :
      (∀ o, o.aborts = true → k o = .done o) → (∀ o, Strict (k o)) → Strict (.sub r k)
  | tail (r : Req) : Strict (.tail r)

namespace Next

theorem strict_req (r : Req) : Strict (req r) := .tail r

theorem strict_frame (r : Req) : Strict (frame r) :=
  .sub r _ (fun _ _ => rfl) (fun o => .done o)

theorem strict_ok (r : Req) (k : Heap → Next) (hk : ∀ h, Strict (k h)) : Strict (ok r k) := by
  refine .sub r _ ?_ ?_
  · intro o ho; cases o <;> simp_all [Outcome.aborts]
  · intro o; cases o <;> first | exact hk _ | exact .done _

theorem strict_call (r : Req) (ret : RetTy) (k : ret.Carrier → Heap → Next) (kx : Nat → Heap → Next)
    (hk : ∀ x h, Strict (k x h)) (hkx : ∀ a h, Strict (kx a h)) : Strict (call r ret k kx) := by
  refine .sub r _ ?_ ?_
  · intro o ho; cases o <;> simp_all [Outcome.aborts]
  · intro o
    cases o with
    | returned rv h =>
      simp only
      cases ret.proj rv with
      | none => exact .done _
      | some x => exact hk x h
    | threw a h => exact hkx a h
    | unsupported w => exact .done _
    | stuck => exact .done _

theorem strict_threw (r : Req) (kx : Nat → Heap → Next) (hkx : ∀ a h, Strict (kx a h)) : Strict (threw r kx) := by
  refine .sub r _ ?_ ?_
  · intro o ho; cases o <;> simp_all [Outcome.aborts]
  · intro o; cases o <;> first | exact hkx _ _ | exact .done _

end Next

theorem strict_dispatch (P : Program) (h : Heap) (a : Nat) (d : Next) (f : Nat → Next)
    (hd : d.Strict) (hf : ∀ t, (f t).Strict) (rows : List (Option Nat × Nat)) : (dispatch P h a d f rows).Strict := by
  induction rows with
  | nil => exact hd
  | cons row rest ih =>
    obtain ⟨c, t⟩ := row
    cases c with
    | none => exact hf t
    | some c =>
      simp only [dispatch]
      cases P.catches h a c
      · exact ih
      · exact hf t

theorem strict_catchNext (P : Program) (m : Method) (fr : Frame) (a : Nat) (h : Heap) : (catchNext P m fr a h).Strict :=
  strict_dispatch P h a _ _ (.done _) (fun _ => Next.strict_req _) _

theorem strict_toNext (P : Program) (m : Method) (fr : Frame) (r : StepResult) : (r.toNext P m fr).Strict := by
  induction r with
  | next fr' h => exact Next.strict_req _
  | done o => exact .done o
  | raise a h => exact strict_catchNext P m fr a h
  | sys e msg h => exact Next.strict_threw _ _ (strict_catchNext P m fr)
  | call t args ret fr' h =>
    exact Next.strict_call _ _ _ _ (fun _ _ => Next.strict_req _) (strict_catchNext P m fr)
  | init c h f ih => exact Next.strict_ok _ _ ih

theorem strict_execNext (P : Program) (m : Method) (fr : Frame) (h : Heap) : (execNext P m fr h).Strict := by
  unfold execNext
  cases m.code[fr.pc]? with
  | none => exact .done _
  | some i => exact strict_toNext P m fr _

theorem strict_enterNext (P : Program) (g : Nat) (args : List Value) (h : Heap) : (enterNext P g args h).Strict := by
  unfold enterNext
  cases P.methods g with
  | none => exact .done _
  | some gm =>
    simp only
    cases gm.native
    · exact Next.strict_req _
    · simp only [Bool.cond_true]
      cases P.native P.classes gm.name args h <;>
        first | exact .done _ | exact Next.strict_req _ | exact Next.strict_frame _

theorem strict_invokeNext (P : Program) (t : Target) (args : List Value) (h : Heap) : (invokeNext P t args h).Strict := by
  unfold invokeNext
  cases resolve P t args h with
  | fail o => exact .done _
  | npe => exact Next.strict_req _
  | ok ci g =>
    cases ci with
    | none => exact strict_enterNext P g args h
    | some c => exact Next.strict_ok _ _ (strict_enterNext P g args)

theorem strict_initAllNext (cs : List Nat) (h : Heap) (k : Heap → Next) (hk : ∀ h, (k h).Strict) :
    (initAllNext cs h k).Strict := by
  induction cs generalizing h with
  | nil => exact hk h
  | cons c cs ih => exact Next.strict_ok _ _ (fun h' => ih h')

theorem strict_initNext (P : Program) (c : Nat) (h : Heap) : (initNext P c h).Strict := by
  unfold initNext
  cases P.classes c with
  | none => exact .done _
  | some C =>
    simp only
    cases h.started c
    · simp only [Bool.cond_false]
      apply strict_initAllNext
      intro h2
      cases C.clinit with
      | none => exact .done _
      | some g =>
        simp only
        cases P.methods g with
        | none => exact .done _
        | some gm =>
          refine .sub _ _ ?_ (fun o => .done _)
          intro o ho
          cases o <;> simp_all [Outcome.aborts, clinitOutcome]
    · exact .done _

theorem strict_sysNext (P : Program) (e : SysExn) (msg : SysMsg) (h : Heap) : (sysNext P e msg h).Strict := by
  unfold sysNext
  cases P.sys e with
  | none => exact .done _
  | some info =>
    apply Next.strict_ok
    intro h1
    cases msg <;> exact Next.strict_ok _ _ (fun _ => .done _)

/-- Every continuation of the semantics hands an aborting outcome on unchanged. -/
theorem strict_stepNext (P : Program) (r : Req) : (stepNext P r).Strict := by
  cases r with
  | exec m fr h => exact strict_execNext P m fr h
  | invoke t args h => exact strict_invokeNext P t args h
  | init c h => exact strict_initNext P c h
  | sys e msg h => exact strict_sysNext P e msg h

/-! ### One thread

A run of `JVM.run` in which no native method of the list `isThreadNative` is called (where
the machine would take over) is a run of the machine with one thread, with the same outcome. -/

/-- The machine does not take the request over: it is not a call of a native method of the
    list `isThreadNative` (of an initialised class). -/
def Req.quiet (P : Program) : Req → Bool
  | .invoke t args h =>
    (match resolve P t args h with
     | .ok ci g =>
       (match P.methods g with
        | some gm => !(gm.native && isThreadNative gm.name && (match ci with | some c => h.started c | none => true))
        | none => true)
     | _ => true)
  | _ => true

/-- The requests of a step whose sub-requests have the outcomes `f` are all `q`. -/
def Next.quietWith (f : Req → Option Outcome) (q : Req → Bool) : Next → Bool
  | .done _ => true
  | .sub r k => q r && (match f r with | some o => (k o).quietWith f q | none => true)
  | .tail r => q r

/-- Every request of `run P n r` is quiet. -/
def quietRun (P : Program) : Nat → Req → Bool
  | 0, _ => true
  | n+1, r => r.quiet P && (stepNext P r).quietWith (run P n) (quietRun P n)

/-- The class whose initialisation the request starts, if the machine keeps track of it. -/
def Req.opens (P : Program) : Req → Option Nat
  | .init c h =>
    bif h.started c then none
    else (match P.classes c with
          | some C => bif C.hasState then some c else none
          | none => none)
  | _ => none

theorem Req.setHeap_heap (r : Req) : r.setHeap r.heap = r := by cases r <;> rfl

/-- A runnable thread with this work. -/
def th (t0 : ThreadRec) (p : Pending) (ks : List Kont) : ThreadRec :=
  { t0 with pending := p, stack := ks, status := .runnable }

/-- The machine with one thread. -/
def solo (t : ThreadRec) (h : Heap) (ini : List (Nat × Nat)) : Config :=
  { threads := #[t], cur := 0, heap := h, initing := ini }

/-- The thread is about to carry out `r`. -/
def atReq (t0 : ThreadRec) (r : Req) (ks : List Kont) (ini : List (Nat × Nat)) : Config :=
  solo (th t0 (.req r) ks) r.heap ini

/-- The thread has the outcome `o` for the frame on top of its stack. -/
def atOut (t0 : ThreadRec) (o : Outcome) (h : Heap) (ks : List Kont) (ini : List (Nat × Nat)) : Config :=
  solo (th t0 (.out o) ks) h ini

section
variable (env : Env) (refl : Meta) (P : Program)

theorem modifyThread_solo (t : ThreadRec) (h : Heap) (ini : List (Nat × Nat)) (f : ThreadRec → ThreadRec) :
    (solo t h ini).modifyThread 0 f = solo (f t) h ini := by
  simp [Config.modifyThread, Config.setThread, solo]

theorem pick_solo (t0 : ThreadRec) (p : Pending) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat)) :
    (solo (th t0 p ks) h ini).pick env P = some (solo (th t0 p ks) h ini) := by
  simp [Config.pick, Config.readiness, solo, th, Config.switchTo, List.range_succ]

theorem heldByOther_solo (t : ThreadRec) (h : Heap) (ini : List (Nat × Nat)) (a : Nat) :
    (solo t h ini).heldByOther 0 a = false := by
  simp [Config.heldByOther, solo, List.range_succ]

theorem resume_solo (t0 : ThreadRec) (p : Pending) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat)) :
    (solo (th t0 p ks) h ini).resume P = solo (th t0 p ks) h ini := by
  simp [Config.resume, solo, th]

theorem after_done (t0 : ThreadRec) (p : Pending) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat)) (o : Outcome) :
    ∃ h', (solo (th t0 p ks) h ini).after (.done o) = .ok (atOut t0 o h' ks ini) ∧ o.setHeap h' = o := by
  cases o with
  | returned v h2 => exact ⟨h2, rfl, rfl⟩
  | threw a h2 => exact ⟨h2, rfl, rfl⟩
  | unsupported w => exact ⟨h, rfl, rfl⟩
  | stuck => exact ⟨h, rfl, rfl⟩

theorem after_sub (t0 : ThreadRec) (p : Pending) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat))
    (r : Req) (k : Outcome → Next) :
    (solo (th t0 p ks) h ini).after (.sub r k) = .ok (atReq t0 r (.fn k :: ks) ini) := rfl

theorem after_tail (t0 : ThreadRec) (p : Pending) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat)) (r : Req) :
    (solo (th t0 p ks) h ini).after (.tail r) = .ok (atReq t0 r ks ini) := rfl

theorem step_out_abort (t0 : ThreadRec) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat)) (o : Outcome)
    (ha : o.aborts = true) : (atOut t0 o h ks ini).step env refl P (stepNext P) = .error o := by
  cases o <;> simp [Outcome.aborts] at ha <;> rfl

theorem step_out_nil (t0 : ThreadRec) (h : Heap) (ini : List (Nat × Nat)) (o : Outcome)
    (hh : o.setHeap h = o) (ha : o.aborts = false) :
    (atOut t0 o h [] ini).step env refl P (stepNext P) = .error o := by
  cases o <;> simp [Outcome.aborts] at ha
  all_goals (simp [Outcome.setHeap] at hh; subst hh; rfl)

theorem step_out_fn (t0 : ThreadRec) (k : Outcome → Next) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat))
    (o : Outcome) (hh : o.setHeap h = o) (ha : o.aborts = false) :
    (atOut t0 o h (.fn k :: ks) ini).step env refl P (stepNext P) = (atOut t0 o h ks ini).after (k o) := by
  cases o <;> simp [Outcome.aborts] at ha
  all_goals (simp [Outcome.setHeap] at hh; subst hh; rfl)

theorem step_out_endInit (t0 : ThreadRec) (c : Nat) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat))
    (o : Outcome) (ha : o.aborts = false) :
    (atOut t0 o h (.endInit c :: ks) ini).step env refl P (stepNext P) = .ok (atOut t0 o h ks (ini.erase (c, 0))) := by
  cases o <;> simp [Outcome.aborts] at ha
  all_goals rfl

theorem step_exec (t0 : ThreadRec) (m : Method) (fr : Frame) (h : Heap) (ks : List Kont) (ini : List (Nat × Nat)) :
    (atReq t0 (.exec m fr h) ks ini).step env refl P (stepNext P) =
      (atReq t0 (.exec m fr h) ks ini).after (stepNext P (.exec m fr h)) := by
  show (atReq t0 (.exec m fr h) ks ini).stepExec P (stepNext P) m fr = _
  unfold Config.stepExec
  split
  · rw [show (atReq t0 (.exec m fr h) ks ini).cur = 0 from rfl]
    unfold atReq
    rw [heldByOther_solo, resume_solo]
    rfl
  · rfl

theorem step_sys (t0 : ThreadRec) (e : SysExn) (msg : SysMsg) (h : Heap) (ks : List Kont) (ini : List (Nat × Nat)) :
    (atReq t0 (.sys e msg h) ks ini).step env refl P (stepNext P) =
      (atReq t0 (.sys e msg h) ks ini).after (stepNext P (.sys e msg h)) := rfl

theorem step_invoke (t0 : ThreadRec) (t : Target) (args : List Value) (h : Heap) (ks : List Kont)
    (ini : List (Nat × Nat)) (hq : (Req.invoke t args h).quiet P = true) :
    (atReq t0 (.invoke t args h) ks ini).step env refl P (stepNext P) =
      (atReq t0 (.invoke t args h) ks ini).after (stepNext P (.invoke t args h)) := by
  show (atReq t0 (.invoke t args h) ks ini).stepInvoke env refl P (stepNext P) t args = _
  unfold Config.stepInvoke
  rw [show (atReq t0 (.invoke t args h) ks ini).heap = h from rfl]
  simp only [Req.quiet] at hq
  split
  · rename_i ci g hres
    simp only [hres] at hq
    split
    · rename_i gm hgm
      simp only [hgm, Bool.not_eq_true'] at hq
      cases ci with
      | none =>
        simp only [Bool.and_true] at hq
        simp only [Bool.and_true, hq, Bool.cond_false]
        rfl
      | some c =>
        simp only at hq
        simp only [hq, Bool.cond_false]
        rfl
    · rfl
  · rfl

theorem mem_of_lookup (l : List (Nat × Nat)) (a b : Nat) (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.some.injEq] at h
      subst heq; subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem step_init_plain (t0 : ThreadRec) (c : Nat) (h : Heap) (ks : List Kont) (ini : List (Nat × Nat))
    (hini : ∀ p ∈ ini, p.2 = 0) (ho : (Req.init c h).opens P = none) :
    (atReq t0 (.init c h) ks ini).step env refl P (stepNext P) =
      (atReq t0 (.init c h) ks ini).after (stepNext P (.init c h)) := by
  show (atReq t0 (.init c h) ks ini).stepInit P (stepNext P) c = _
  unfold Config.stepInit
  rw [show (atReq t0 (.init c h) ks ini).heap = h from rfl, show (atReq t0 (.init c h) ks ini).cur = 0 from rfl,
    show (atReq t0 (.init c h) ks ini).initing = ini from rfl]
  simp only [Req.opens] at ho
  cases hst : h.started c
  · simp only [hst, Bool.cond_false] at ho ⊢
    split
    · rename_i C hC
      simp only [hC] at ho
      cases hs : C.hasState
      · rfl
      · simp [hs] at ho
    · rfl
  · simp only [Bool.cond_true]
    split
    · rename_i j hj
      have hj0 : j = 0 := hini _ (mem_of_lookup ini c j hj)
      subst hj0
      unfold atReq
      rw [resume_solo]
      rfl
    · unfold atReq
      rw [resume_solo]
      rfl

theorem step_init_opens (t0 : ThreadRec) (c c' : Nat) (h : Heap) (ks : List Kont) (ini : List (Nat × Nat))
    (ho : (Req.init c h).opens P = some c') :
    (atReq t0 (.init c h) ks ini).step env refl P (stepNext P) =
      (solo (th t0 (.req (.init c h)) (.endInit c :: ks)) h ((c, 0) :: ini)).after (stepNext P (.init c h)) := by
  show (atReq t0 (.init c h) ks ini).stepInit P (stepNext P) c = _
  unfold Config.stepInit
  rw [show (atReq t0 (.init c h) ks ini).heap = h from rfl, show (atReq t0 (.init c h) ks ini).cur = 0 from rfl,
    show (atReq t0 (.init c h) ks ini).initing = ini from rfl]
  simp only [Req.opens] at ho
  cases hst : h.started c
  · simp only [hst, Bool.cond_false] at ho ⊢
    split
    · rename_i C hC
      simp only [hC] at ho
      cases hs : C.hasState
      · simp [hs] at ho
      · simp only [Bool.cond_true]
        unfold atReq
        rw [resume_solo, modifyThread_solo]
        rfl
    · rename_i hC
      simp [hC] at ho
  · simp [hst] at ho

/-! #### The machine gets from one state to another -/

/-- With enough steps, the machine started in `c1` gives what it gives started in `c2`. -/
def Leads (c1 c2 : Config) : Prop :=
  ∃ m, ∀ N, runThreads env refl P (m + (N + 1)) c1 = runThreads env refl P (N + 1) c2

theorem Leads.rfl' (c : Config) : Leads env refl P c c := ⟨0, fun N => by rw [Nat.zero_add]⟩

theorem Leads.trans {c1 c2 c3 : Config} (h12 : Leads env refl P c1 c2) (h23 : Leads env refl P c2 c3) :
    Leads env refl P c1 c3 := by
  obtain ⟨m1, h1⟩ := h12
  obtain ⟨m2, h2⟩ := h23
  refine ⟨m1 + m2, fun N => ?_⟩
  rw [show m1 + m2 + (N + 1) = m1 + ((m2 + N) + 1) by omega, h1, show m2 + N + 1 = m2 + (N + 1) by omega, h2]

theorem leads_step {c1 c2 : Config} (hp : c1.pick env P = some c1)
    (hs : c1.step env refl P (stepNext P) = .ok c2) : Leads env refl P c1 c2 := by
  refine ⟨1, fun N => ?_⟩
  rw [show 1 + (N + 1) = (N + 1) + 1 by omega]
  show runThreadsWith env refl P (stepNext P) (N + 1 + 1) c1 = _
  rw [runThreadsWith]
  simp only [hp, hs]
  rfl

theorem run_abort (t0 : ThreadRec) (o : Outcome) (h : Heap) (ks : List Kont) (ini : List (Nat × Nat))
    (ha : o.aborts = true) (N : Nat) : runThreads env refl P (N + 1) (atOut t0 o h ks ini) = some o := by
  show runThreadsWith env refl P (stepNext P) (N + 1) (atOut t0 o h ks ini) = _
  rw [runThreadsWith]
  simp only [atOut, pick_solo]
  rw [show solo (th t0 (.out o) ks) h ini = atOut t0 o h ks ini from rfl, step_out_abort env refl P t0 ks h ini o ha]

theorem run_final (t0 : ThreadRec) (o : Outcome) (h : Heap) (ini : List (Nat × Nat))
    (hh : o.setHeap h = o) (N : Nat) : runThreads env refl P (N + 1) (atOut t0 o h [] ini) = some o := by
  cases ha : o.aborts
  · show runThreadsWith env refl P (stepNext P) (N + 1) (atOut t0 o h [] ini) = _
    rw [runThreadsWith]
    simp only [atOut, pick_solo]
    rw [show solo (th t0 (.out o) []) h ini = atOut t0 o h [] ini from rfl, step_out_nil env refl P t0 h ini o hh ha]
  · exact run_abort env refl P t0 o h [] ini ha N

/-- An aborting outcome is the machine's outcome whatever the thread's stack is. -/
theorem leads_abort (t0 : ThreadRec) (o : Outcome) (h : Heap) (ks ks' : List Kont) (ini ini' : List (Nat × Nat))
    (ha : o.aborts = true) : Leads env refl P (atOut t0 o h ks ini) (atOut t0 o h ks' ini') :=
  ⟨0, fun N => by rw [Nat.zero_add, run_abort env refl P t0 o h ks ini ha, run_abort env refl P t0 o h ks' ini' ha]⟩

/-! #### The simulation -/

/-- The step `nx` of a request, given that the machine does what `run P n` does. -/
theorem sim_next (n : Nat)
    (ih : ∀ r o, run P n r = some o → quietRun P n r = true → ∀ t0 ks ini, (∀ p ∈ ini, p.2 = 0) →
      ∃ h', o.setHeap h' = o ∧ Leads env refl P (atReq t0 r ks ini) (atOut t0 o h' ks ini))
    (nx : Next) (hs : nx.Strict) :
    ∀ o, nx.interp (run P n) = some o → nx.quietWith (run P n) (quietRun P n) = true →
    ∀ (t0 : ThreadRec) (p : Pending) (ks : List Kont) (h : Heap) (ini : List (Nat × Nat)), (∀ p ∈ ini, p.2 = 0) →
      ∃ c h', (solo (th t0 p ks) h ini).after nx = .ok c ∧ o.setHeap h' = o ∧
        Leads env refl P c (atOut t0 o h' ks ini) := by
  induction hs with
  | done o1 =>
    intro o ho _ t0 p ks h ini _
    simp only [Next.interp, Option.some.injEq] at ho
    subst ho
    obtain ⟨h', h1, h2⟩ := after_done t0 p ks h ini o1
    exact ⟨_, h', h1, h2, Leads.rfl' env refl P _⟩
  | sub r k hab _ ihk =>
    intro o ho hq t0 p ks h ini hini
    simp only [Next.interp] at ho
    simp only [Next.quietWith, Bool.and_eq_true] at hq
    cases hr : run P n r with
    | none => simp [hr] at ho
    | some o1 =>
      simp only [hr] at ho hq
      obtain ⟨h1, hh1, l1⟩ := ih r o1 hr hq.1 t0 (.fn k :: ks) ini hini
      refine ⟨atReq t0 r (.fn k :: ks) ini, ?_⟩
      cases ha : o1.aborts
      · -- the frame takes the outcome
        obtain ⟨c2, h2, e2, hh2, l2⟩ := ihk o1 o ho hq.2 t0 (.out o1) ks h1 ini hini
        refine ⟨h2, after_sub t0 p ks h ini r k, hh2, ?_⟩
        refine (l1.trans env refl P ?_).trans env refl P l2
        refine leads_step env refl P (pick_solo env P t0 _ _ h1 ini) ?_
        show (atOut t0 o1 h1 (.fn k :: ks) ini).step env refl P (stepNext P) = _
        rw [step_out_fn env refl P t0 k ks h1 ini o1 hh1 ha]
        exact e2
      · -- the run is over
        rw [hab o1 ha] at ho
        simp only [Next.interp, Option.some.injEq] at ho
        subst ho
        exact ⟨h1, after_sub t0 p ks h ini r k, hh1, l1.trans env refl P (leads_abort env refl P t0 o1 h1 _ _ ini ini ha)⟩
  | tail r =>
    intro o ho hq t0 p ks h ini hini
    simp only [Next.interp] at ho
    simp only [Next.quietWith] at hq
    obtain ⟨h1, hh1, l1⟩ := ih r o ho hq t0 ks ini hini
    exact ⟨_, h1, after_tail t0 p ks h ini r, hh1, l1⟩

/-- The machine does what `run` does. -/
theorem sim_req : ∀ (n : Nat) (r : Req) (o : Outcome), run P n r = some o → quietRun P n r = true →
    ∀ (t0 : ThreadRec) (ks : List Kont) (ini : List (Nat × Nat)), (∀ p ∈ ini, p.2 = 0) →
      ∃ h', o.setHeap h' = o ∧ Leads env refl P (atReq t0 r ks ini) (atOut t0 o h' ks ini)
  | 0, r, o, hr, _ => by simp [run] at hr
  | n + 1, r, o, hr, hq => by
    intro t0 ks ini hini
    rw [run_succ] at hr
    simp only [quietRun, Bool.and_eq_true] at hq
    have next := sim_next env refl P n (sim_req n) (stepNext P r) (strict_stepNext P r) o hr hq.2
    -- the plain case: the machine takes the step of the request
    have plain : (atReq t0 r ks ini).step env refl P (stepNext P) = (atReq t0 r ks ini).after (stepNext P r) →
        ∃ h', o.setHeap h' = o ∧ Leads env refl P (atReq t0 r ks ini) (atOut t0 o h' ks ini) := by
      intro hstep
      obtain ⟨c, h', e, hh, l⟩ := next t0 (.req r) ks r.heap ini hini
      exact ⟨h', hh, (leads_step env refl P (pick_solo env P t0 _ ks r.heap ini) (hstep.trans e)).trans env refl P l⟩
    cases r with
    | exec m fr h => exact plain (step_exec env refl P t0 m fr h ks ini)
    | invoke t args h => exact plain (step_invoke env refl P t0 t args h ks ini hq.1)
    | sys e msg h => exact plain (step_sys env refl P t0 e msg h ks ini)
    | init c h =>
      cases hop : (Req.init c h).opens P with
      | none => exact plain (step_init_plain env refl P t0 c h ks ini hini hop)
      | some c' =>
        -- this thread initialises the class: the frame below marks the end of it
        have hini' : ∀ p ∈ (c, 0) :: ini, p.2 = 0 := by
          intro p hp
          cases hp with
          | head => rfl
          | tail _ hp => exact hini p hp
        obtain ⟨c2, h', e, hh, l⟩ := next t0 (.req (.init c h)) (.endInit c :: ks) h ((c, 0) :: ini) hini'
        refine ⟨h', hh, ?_⟩
        refine (leads_step env refl P (pick_solo env P t0 _ ks h ini)
          ((step_init_opens env refl P t0 c c' h ks ini hop).trans e)).trans env refl P (l.trans env refl P ?_)
        cases ha : o.aborts
        · refine leads_step env refl P (pick_solo env P t0 _ _ h' _) ?_
          show (atOut t0 o h' (.endInit c :: ks) ((c, 0) :: ini)).step env refl P (stepNext P) = _
          rw [step_out_endInit env refl P t0 c ks h' ((c, 0) :: ini) o ha, List.erase_cons_head]
        · exact leads_abort env refl P t0 o h' _ _ _ _ ha

/-- **On one thread the machine is `JVM.run`**: a run of `JVM.run` that calls no native method
    of the list `isThreadNative` is a run of the machine started with the same request, with
    the same outcome (whatever the environment answers: it is not asked about a schedule). -/
theorem runThreads_one (n : Nat) (r : Req) (o : Outcome) (hr : run P n r = some o)
    (hq : quietRun P n r = true) (cfg : Config) (hc : Config.start r = some cfg) :
    ∃ m, ∀ k, m ≤ k → runThreads env refl P k cfg = some o := by
  unfold Config.start at hc
  cases hl : r.heap.named.lookup "thread" with
  | none => simp [hl] at hc
  | some t =>
    simp only [hl, Option.some.injEq] at hc
    subst hc
    obtain ⟨h', hh, m, hm⟩ := sim_req env refl P n r o hr hq { obj := t, pending := .req r, stack := [] } [] []
      (fun _ hp => by cases hp)
    refine ⟨m + 1, fun k hk => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, k = m + (N + 1) := ⟨k - (m + 1), by omega⟩
    have := hm N
    rw [run_final env refl P _ o h' [] hh N] at this
    exact this

end

end JVM
