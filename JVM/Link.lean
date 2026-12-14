/-
  JVM/Link.lean — two programs linked by a transport (issue #17).

  NOT trusted: definitions and theorems about the model, checked by the kernel.

  Each run of the model is of one program; another machine is the environment.  A connection
  to it (`Heap.sockToEnv`, JVM/Native.lean) carries, towards the program, bytes the
  environment names as a whole when the connection is made ("peer bytes"); how much of them
  has arrived when the program looks, and how many one `read` takes, are the environment's
  choices too.  What the program writes is recorded by the traced machine (`runThreadsT`,
  JVM/Trace.lean: the native calls, with the bytes each write is to send).

  Two programs make a pair when what each one's connection carries is what a transport made
  of what the other one sent (`Linked`).  The transport is a relation between the bytes sent
  at one end and those that the other end's connection carries:
  * `delivers`: all of them, in order;
  * `mayCut`: a prefix of them — the connection may end early (it failed, or was closed),
    and the reader then finds the end of the stream.
  Delay needs no word of its own: the proofs below hold in every environment, so for every
  schedule of arrivals.  Not covered: a connection that is reset (the reader gets an error),
  and a transport that changes or reorders bytes (TCP does neither).

  `Party.Behaves send ret` says how a program behaves for every peer: in every environment,
  and whatever bytes its connection carries (`R`), its run sends `send R` and returns `ret R`.
  `link` is the composition: for linked inputs each party behaves as its own statement says
  of them; with `delivers`, a client that sends a fixed request `X` returns `ret (sendB X)`
  (`link_delivers`).

  The example (the done-when of #17): two programs of the machine with threads, a client and
  a server, each with a connection to another machine.  The client writes the byte 63, reads
  one byte and returns it (−1 at the end of the stream); the server reads one byte and, if one
  came, writes it plus one and returns 1 (0 if none came).  Proved for every environment and
  every input (`client_behaves`, `server_behaves`), through the model's own socket code: the
  read is `SocketDispatcher.read0` (`sockRead`, with the environment's arrivals and counts),
  the write `write0`.  For the pair: delivered both ways, the client returns 64
  (`pair_delivers`); on connections that may end early, 64 or −1 (`pair_mayCut`); and such a
  pair exists (`pair_exists`).

  The connections are made before the runs start: each start heap holds the connection as
  `Heap.sockToEnv` leaves it (state 4, an end of stream, the peer's bytes, the peer takes
  100 bytes).  Making them (`connect`, `accept`) is not part of the example.
-/
import JVM.Trace
import JVM.Entry   -- (`kernel_rfl`)

set_option maxRecDepth 100000

namespace JVM
namespace Link

/-! ### A run in pieces -/

/-- `n` steps of the machine with threads (as `runThreadsT` takes them), with the native
    calls made on the way; `none` if the machine stops before. -/
def stepsT (env : Env) (refl : Meta) (P : Program) : Nat → Config → Option (Config × List NativeCall)
  | 0, c => some (c, [])
  | n+1, c =>
    match c.pick env P with
    | none => none
    | some c1 =>
      match c1.step env refl P (Config.run1 (stepNext P)) with
      | .error _ => none
      | .ok c2 => (stepsT env refl P n c2).map fun r => (r.1, (c1.nativeCall? P).toList ++ r.2)

theorem runThreadsT_step {env : Env} {refl : Meta} {P : Program} {c c1 c2 : Config} (n : Nat)
    (hp : c.pick env P = some c1) (hs : c1.step env refl P (Config.run1 (stepNext P)) = .ok c2) :
    runThreadsT env refl P (n + 1) c =
      ((runThreadsT env refl P n c2).1, (c1.nativeCall? P).toList ++ (runThreadsT env refl P n c2).2) := by
  simp [runThreadsT, hp, hs]

theorem runThreadsT_steps {env : Env} {refl : Meta} {P : Program} (m n : Nat) {c c' : Config} {cs : List NativeCall}
    (h : stepsT env refl P m c = some (c', cs)) :
    runThreadsT env refl P (m + n) c = ((runThreadsT env refl P n c').1, cs ++ (runThreadsT env refl P n c').2) := by
  induction m generalizing c cs with
  | zero => simp [stepsT] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ m ih =>
    simp only [stepsT] at h
    split at h
    · simp at h
    · rename_i c1 hp
      split at h
      · simp at h
      · rename_i c2 hs
        obtain ⟨⟨c'', cs'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        rw [show m + 1 + n = (m + n) + 1 by omega, runThreadsT_step _ hp hs, ih h1]
        simp

/-! ### What a socket's record says -/

theorem sget_sset_same (h : Heap) (n : Nat) (w : String) (v : Nat) : (h.sset n w v).sget n w = some v := by
  simp [Heap.sget, Heap.sset, Heap.srec]

theorem lookup_filter_ne (l : List (String × Nat)) (w w' : String) (hne : w' ≠ w) :
    (l.filter fun e => !(e.1 == w)).lookup w' = l.lookup w' := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, v⟩ := e
    by_cases hk : k = w
    · subst hk
      have : (w' == k) = false := by simpa using hne
      simp [List.lookup, this, ih]
    · have : (k == w) = false := by simpa using hk
      simp only [List.filter, this, Bool.not_false, List.lookup]
      split <;> simp_all

theorem sget_sset_ne (h : Heap) (n : Nat) (w w' : String) (v : Nat) (hne : w' ≠ w) :
    (h.sset n w v).sget n w' = h.sget n w' := by
  have : (w' == w) = false := by simpa using hne
  simp [Heap.sget, Heap.sset, Heap.srec, List.lookup, this, lookup_filter_ne _ _ _ hne]

-- (asking a question, noting it and a socket's record leave the rest of the heap as it was;
-- proved by cases, not `rfl`, so that `simp` rewrites with them instead of unfolding)
@[simp] theorem sget_note (h : Heap) (q : Question) (n : Nat) (w : String) : (h.note q).sget n w = h.sget n w := rfl
@[simp] theorem sget_ask (h : Heap) (n : Nat) (w : String) : h.ask.sget n w = h.sget n w := rfl
@[simp] theorem fdState_note (h : Heap) (q : Question) (n : Nat) : (h.note q).fdState n = h.fdState n := rfl
@[simp] theorem fdState_ask (h : Heap) (n : Nat) : h.ask.fdState n = h.fdState n := rfl
@[simp] theorem fdState_sset (h : Heap) (n m : Nat) (w : String) (v : Nat) : (h.sset m w v).fdState n = h.fdState n := rfl
@[simp] theorem get?_note (h : Heap) (q : Question) (i : Nat) : (h.note q).get? i = h.get? i := by cases h; rfl
@[simp] theorem get?_ask (h : Heap) (i : Nat) : h.ask.get? i = h.get? i := by cases h; rfl
@[simp] theorem get?_sset (h : Heap) (m : Nat) (w : String) (v : Nat) (i : Nat) : (h.sset m w v).get? i = h.get? i := by
  cases h; rfl
@[simp] theorem byteLoc_note (h : Heap) (q : Question) (x : Nat) : byteLoc (h.note q) .null x = byteLoc h .null x := by
  simp only [byteLoc, get?_note]
@[simp] theorem byteLoc_ask (h : Heap) (x : Nat) : byteLoc h.ask .null x = byteLoc h .null x := by
  simp only [byteLoc, get?_ask]
@[simp] theorem byteLoc_sset (h : Heap) (m : Nat) (w : String) (v : Nat) (x : Nat) :
    byteLoc (h.sset m w v) .null x = byteLoc h .null x := by
  simp only [byteLoc, get?_sset]
@[simp] theorem asked_sset (h : Heap) (m : Nat) (w : String) (v : Nat) : (h.sset m w v).asked = h.asked := rfl
@[simp] theorem asked_note (h : Heap) (q : Question) : (h.note q).asked = h.asked := rfl
@[simp] theorem asked_ask (h : Heap) : h.ask.asked = h.asked + 1 := rfl

/-! ### Reading one byte from a connection to another machine -/

/-- Socket `n` is a connection to the environment (state 4) whose stream has an end, of which
    nothing has arrived yet, neither reset nor closed under the reader; its bytes are `d`,
    read from position 0 (the descriptor's records at `pc` and `dc`). -/
structure EnvConn (h : Heap) (n pc dc : Nat) (d : Array I32) : Prop where
  st : h.sstate n = some 4
  eof : h.sget n "eof" = some 1
  pre : h.sget n "preclosed" = none
  reset : h.sget n "reset" = none
  imm : h.sget n "immediate" = none
  arr : h.sget n "arrived" = none
  fd : h.fdState n = some (pc, dc, 0, d)

theorem EnvConn.arrived {h : Heap} {n pc dc : Nat} {d : Array I32} (c : EnvConn h n pc dc d) : h.arrived n = 0 := by
  unfold Heap.arrived
  rw [c.imm, c.arr, c.st, c.fd]
  simp

theorem EnvConn.sent {h : Heap} {n pc dc : Nat} {d : Array I32} (c : EnvConn h n pc dc d) :
    h.sockSent n = d.size + 1 := by
  unfold Heap.sockSent
  rw [c.st, c.fd, c.eof]
  rfl

theorem EnvConn.has {h : Heap} {n pc dc : Nat} {d : Array I32} (c : EnvConn h n pc dc d) : h.sockHas n = false := by
  unfold Heap.sockHas
  rw [c.pre, c.st, c.fd, c.arrived]
  simp

/-- After `V` of what is on its way has arrived (at least one, at most all). -/
theorem EnvConn.arrived_after {h : Heap} {n pc dc : Nat} {d : Array I32} (c : EnvConn h n pc dc d) (q : Question)
    (V : Nat) (hV : V ≤ d.size + 1) : ((h.note q).ask.sset n "arrived" V).arrived n = V := by
  unfold Heap.arrived Heap.sockSent Heap.sstate
  rw [sget_sset_ne _ _ _ _ _ (by simp), sget_sset_same, sget_sset_ne _ _ _ _ _ (by simp)]
  simp only [sget_ask, sget_note]
  rw [sget_sset_ne _ _ _ _ _ (by simp)]
  simp only [sget_ask, sget_note]
  rw [c.imm, show h.sget n "state" = some 4 from c.st, c.eof]
  simp [c.fd]
  omega

/-- The heap once a reader that waited has seen `n`'s bytes `d` arrive — as many as the
    environment says, one at least (the question "arrived"). -/
def H2' (env : Env) (h : Heap) (n : Nat) (d : Array I32) : Heap :=
  let r := h.answer env "arrived" [BitVec.ofNat 64 (d.size + 1), 1#64]
  r.2.sset n "arrived" (0 + (1 + r.1.toNat % (d.size + 1)))

/-- ... and has asked how many bytes its read takes ("bytes read"). -/
def H3' (env : Env) (h : Heap) (n : Nat) (d : Array I32) : Heap :=
  ((H2' env h n d).answer env "bytes read" [BitVec.ofNat 64 1]).2

/-- **A read of one byte** (`SocketDispatcher.read0` into one byte of memory at `addr`) on a
    connection to another machine whose bytes start with `v`, in every environment: it waits
    for what arrives, takes the first byte into memory, moves the position on, and returns 1. -/
theorem read_cons (env : Env) (refl : Meta) (h : Heap) (n pc dc a p addr : Nat) (d : Array I32) (v : I32)
    (vs : List I32) (c : EnvConn h n pc dc d) (hd : d.toList = v :: vs) (hloc : byteLoc h .null addr = some (a, p)) :
    sockRead env refl (h.sockAwait env n) n addr 1 =
      match (H3' env h n d).writeBytes a p [v.toNat % 256] with
      | some h4 => .ret (ioCount false 1) (h4.setPosition pc (0 + 1))
      | none => .fail .stuck := by
  unfold H3' H2'
  simp only [Heap.answer]
  unfold sockRead sockReadInto Heap.sockAwait Heap.sockArrive
  rw [c.has]
  simp only [Heap.inFlight, c.sent, c.arrived, Heap.answer, Nat.sub_zero, Bool.not_false, Bool.cond_true,
    Nat.add_one_ne_zero, decide_false, Bool.cond_false]
  generalize env.answer h.asked "arrived" [BitVec.ofNat 64 (d.size + 1), 1#64] = y
  generalize Question.num h.asked "arrived" [BitVec.ofNat 64 (d.size + 1), 1#64] = q
  have hV : 0 + (1 + y.toNat % (d.size + 1)) ≤ d.size + 1 := by
    have := Nat.mod_lt y.toNat (show 0 < d.size + 1 by omega); omega
  have hA := c.arrived_after q _ hV
  have hst : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).sstate n = some 4 := by
    unfold Heap.sstate; rw [sget_sset_ne _ _ _ _ _ (by simp)]; exact c.st
  have hrs : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).sget n "reset" = none := by
    rw [sget_sset_ne _ _ _ _ _ (by simp)]; exact c.reset
  have hfd : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).fdState n = some (pc, dc, 0, d) := by
    simp [c.fd]
  have hloc2 : byteLoc ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))) .null addr = some (a, p) := by
    simp [hloc]
  generalize (h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1))) = h2 at hA hst hrs hfd hloc2 ⊢
  generalize y.toNat % (d.size + 1) = m at hA ⊢
  simp only [hrs, hst, hA, Option.isSome_none, Bool.cond_false, hfd, hd, show 0 + (1 + m) = m + 1 by omega,
    List.take_succ_cons, List.drop_zero, List.map_cons, List.isEmpty_cons, List.map, List.sum_cons, List.sum_nil]
  simp only [choice]
  simp [Heap.scatter, hloc2, Nat.mod_one]
  cases (h2.note (Question.num h2.asked "bytes read" [1#64])).ask.writeBytes a p [BitVec.toNat v % 256] <;> rfl

/-- **... on a connection whose stream is empty**: in every environment, the reader waits for
    the end of the stream and the read returns −1 (`IOStatus.EOF`). -/
theorem read_nil (env : Env) (refl : Meta) (h : Heap) (n pc dc addr : Nat) (d : Array I32)
    (c : EnvConn h n pc dc d) (hd : d.toList = []) :
    sockRead env refl (h.sockAwait env n) n addr 1 = .ret (ioCount false (-1)) (H2' env h n d) := by
  unfold H2'
  simp only [Heap.answer]
  have hsz : d.size = 0 := by simpa using congrArg List.length hd
  unfold sockRead sockReadInto Heap.sockAwait Heap.sockArrive
  rw [c.has]
  simp only [Heap.inFlight, c.sent, c.arrived, Heap.answer, Nat.sub_zero, Bool.not_false, Bool.cond_true,
    Nat.add_one_ne_zero, decide_false, Bool.cond_false]
  generalize env.answer h.asked "arrived" [BitVec.ofNat 64 (d.size + 1), 1#64] = y
  generalize Question.num h.asked "arrived" [BitVec.ofNat 64 (d.size + 1), 1#64] = q
  have hV : 0 + (1 + y.toNat % (d.size + 1)) ≤ d.size + 1 := by
    have := Nat.mod_lt y.toNat (show 0 < d.size + 1 by omega); omega
  have hA := c.arrived_after q _ hV
  have hst : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).sstate n = some 4 := by
    unfold Heap.sstate; rw [sget_sset_ne _ _ _ _ _ (by simp)]; exact c.st
  have hrs : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).sget n "reset" = none := by
    rw [sget_sset_ne _ _ _ _ _ (by simp)]; exact c.reset
  have hpre : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).sget n "preclosed" = none := by
    rw [sget_sset_ne _ _ _ _ _ (by simp)]; exact c.pre
  have heof : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).sget n "eof" = some 1 := by
    rw [sget_sset_ne _ _ _ _ _ (by simp)]; exact c.eof
  have hfd : ((h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1)))).fdState n = some (pc, dc, 0, d) := by
    simp [c.fd]
  generalize (h.note q).ask.sset n "arrived" (0 + (1 + y.toNat % (d.size + 1))) = h2 at hA hst hrs hpre heof hfd ⊢
  have hpos : 0 < 1 + y.toNat % (d.size + 1) := by omega
  simp [hrs, hst, hA, hfd, hd, hpre, heof, hsz]
  simp [hsz] at hpos
  simp [hpos]

theorem writeBytes_one (H : Heap) (a x : Nat) (hg : H.get? a = some (.iarr .byte #[0#32])) :
    H.writeBytes a 0 [x] = some (H.put a (.iarr .byte #[storeNorm .byte (BitVec.ofNat 32 x)])) := by
  simp [Heap.writeBytes, hg, HeapObj.setByte?, List.zipIdx, ElemKind.bytes]

/-- The byte a `byte[]` holds after `b` is read into it (`(byteOf b).toNat % 256`) is `b`'s low byte. -/
theorem byte_mod (b : Nat) : (byteOf b).toNat % 256 = b % 256 := by
  have key : ∀ k, k < 256 → (byteOf k).toNat % 256 = k := by decide
  have hb : byteOf b = byteOf (b % 256) := by
    unfold byteOf; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [hb]; exact key _ (Nat.mod_lt _ (by omega))

theorem byte_value (b : Nat) :
    storeNorm .byte (BitVec.ofNat 32 ((byteOf b).toNat % 256)) &&& 255#32 = BitVec.ofNat 32 (b % 256) := by
  have key : ∀ k, k < 256 → storeNorm .byte (BitVec.ofNat 32 k) &&& 255#32 = BitVec.ofNat 32 k := by decide
  rw [byte_mod]; exact key _ (Nat.mod_lt _ (by omega))

/-! ### Two programs and a transport -/

/-- What a run's native calls sent: the bytes of its writes, in order (`callBytes`: a call that
    writes nothing has none). -/
def sentBy (calls : List NativeCall) : List Nat := calls.flatMap (·.bytes)

/-- What a run returned (`none` if it did not return). -/
def ret? : Option Outcome → Option (Option Value)
  | some (.returned v _) => some v
  | _ => none

/-- A transport between two machines: the bytes sent at one end, and the bytes the other
    end's connection carries. -/
abbrev Transport := List Nat → List Nat → Prop

/-- All of them, in order. -/
def delivers : Transport := fun sent recv => recv = sent

/-- A prefix of them: the connection may end before all have come. -/
def mayCut : Transport := fun sent recv => recv <+: sent

/-- A program with a connection to another machine: from `start R`, the connection carries
    `R` (what the other end sends); `fuel` steps of the machine with threads. -/
structure Party where
  P : Program
  start : List Nat → Config
  fuel : Nat

/-- `A.Behaves send ret`: in every environment, and whatever bytes `R` its connection carries,
    the run of `A` sends `send R` and returns `ret R`. -/
def Party.Behaves (A : Party) (send : List Nat → List Nat) (ret : List Nat → Option Value) : Prop :=
  ∀ (env : Env) (refl : Meta) (R : List Nat), ∃ o calls,
    runThreadsT env refl A.P A.fuel (A.start R) = (some o, calls) ∧ sentBy calls = send R ∧ ret? (some o) = some (ret R)

/-- Two parties linked by the transport `T`: the bytes `RA` that `A`'s connection carries are
    what `T` made of what `B` sent from its own (`RB`), and the other way round. -/
def Linked (T : Transport) (sendA sendB : List Nat → List Nat) (RA RB : List Nat) : Prop :=
  T (sendB RB) RA ∧ T (sendA RA) RB

/-- **Composition**: on linked inputs, each party behaves as its statement says of them. -/
theorem link {A B : Party} {sendA sendB : List Nat → List Nat} {retA retB : List Nat → Option Value}
    (hA : A.Behaves sendA retA) (hB : B.Behaves sendB retB) {T : Transport} {RA RB : List Nat}
    (_hL : Linked T sendA sendB RA RB) (envA envB : Env) (refl : Meta) :
    (∃ o calls, runThreadsT envA refl A.P A.fuel (A.start RA) = (some o, calls) ∧ sentBy calls = sendA RA ∧
       ret? (some o) = some (retA RA)) ∧
    (∃ o calls, runThreadsT envB refl B.P B.fuel (B.start RB) = (some o, calls) ∧ sentBy calls = sendB RB ∧
       ret? (some o) = some (retB RB)) :=
  ⟨hA envA refl RA, hB envB refl RB⟩

/-- **... with a transport that delivers**, a party `A` that sends a fixed request `X` gets the
    reply `B` sends to `X`, and returns `retA` of it. -/
theorem link_delivers {A B : Party} {sendA sendB : List Nat → List Nat} {retA retB : List Nat → Option Value}
    (hA : A.Behaves sendA retA) (_hB : B.Behaves sendB retB) {X : List Nat} (hX : ∀ R, sendA R = X)
    {RA RB : List Nat} (hL : Linked delivers sendA sendB RA RB) (env : Env) (refl : Meta) :
    RB = X ∧ RA = sendB X ∧ ∃ o calls, runThreadsT env refl A.P A.fuel (A.start RA) = (some o, calls) ∧
      ret? (some o) = some (retA (sendB X)) := by
  obtain ⟨h1, h2⟩ := hL
  simp only [delivers, hX] at h1 h2
  subst h2; subst h1
  obtain ⟨o, calls, hr, _, hv⟩ := hA env refl (sendB RB)
  exact ⟨rfl, rfl, o, calls, hr, hv⟩

/-! ### The example: a client and a server -/

/-- `java.io.FileDescriptor` (0, with its field `fd`), `sun.nio.ch.SocketDispatcher` (1), the
    program's own class (2). -/
def table : ClassTable := fun c =>
  if c = 0 then some { name := "java/io/FileDescriptor", supers := [], fields := #[.int 0#32], fieldNames := ["fd"] }
  else if c = 1 then some { name := "sun/nio/ch/SocketDispatcher", supers := [], fields := #[] }
  else if c = 2 then some { name := "Peer", supers := [], fields := #[] }
  else none

def write0 : Method := { name := socketWriteKey, maxLocals := 4, code := #[], native := true }
def read0 : Method := { name := socketReadKey, maxLocals := 4, code := #[], native := true }

/-- `static int client(FileDescriptor fd, byte[] out, byte[] in, long outAddr, long inAddr)`
    (the addresses are those of the arrays' memory): write `out[0]`, read one byte into
    `in[0]`, return it (0 to 255) — or −1 if the stream ended. -/
def client : Method :=
  { name := "Peer.client", maxLocals := 8,
    code := #[.aload 0, .lload 3, .iconst 1#32, .invokestatic 1 0 3 .int, .pop,
              .aload 0, .lload 5, .iconst 1#32, .invokestatic 1 1 3 .int,
              .iconst 1#32, .if_icmp .eq 13, .iconst (-1#32), .ireturn .int,
              .aload 2, .iconst 0#32, .baload, .iconst 255#32, .iand, .ireturn .int] }

/-- `static int server(FileDescriptor fd, byte[] in, byte[] out, long inAddr, long outAddr)`:
    read one byte into `in[0]`; if one came, write `in[0] + 1` and return 1, otherwise 0. -/
def server : Method :=
  { name := "Peer.server", maxLocals := 8,
    code := #[.aload 0, .lload 3, .iconst 1#32, .invokestatic 1 1 3 .int,
              .iconst 1#32, .if_icmp .eq 8, .iconst 0#32, .ireturn .int,
              .aload 2, .iconst 0#32, .aload 1, .iconst 0#32, .baload, .iconst 1#32, .iadd, .bastore,
              .aload 0, .lload 5, .iconst 1#32, .invokestatic 1 0 3 .int, .pop,
              .iconst 1#32, .ireturn .int] }

def progOf (m : Method) : Program :=
  { methods := fun g => if g = 0 then some write0 else if g = 1 then some read0 else if g = 2 then some m else none,
    classes := table, sys := fun _ => none, native := fun _ _ _ _ => .fail .stuck }

/-- The address of the memory of the `byte[]` at heap address `k` (`byteLoc`). -/
def addrOf (k : Nat) : Nat := memBase + k * 2 ^ 32

/-- The heap: the descriptor object (0) of descriptor 7, two `byte[1]` (1, 2; the first holds
    `first`), the thread's object (3), the descriptor's position (4) and the bytes its
    connection carries (5): `R`.  Socket 7 is connected to another machine (state 4), with
    an end of stream; the other end takes 100 bytes — as `Heap.sockToEnv` leaves it. -/
def heapOf (first : I32) (R : List Nat) : Heap :=
  ((({ objs := #[.obj 0 #[.int 7#32], .iarr .byte #[first], .iarr .byte #[0#32], .obj 2 #[],
                 .larr false #[0#64], .iarr .byte (R.map byteOf).toArray],
       named := [("descriptor 7 pipe", 0), ("descriptor 7", 4), ("descriptor 7 data", 5)],
       thread := some 3 } : Heap).sset 7 "state" 4).sset 7 "eof" 1).sset 7 "takes" 100

def args : List Value :=
  [.ref (.addr 0), .ref (.addr 1), .ref (.addr 2), .long (BitVec.ofNat 64 (addrOf 1)), .long (BitVec.ofNat 64 (addrOf 2))]

/-- One thread, about to call the program's method (2) with `args`. -/
def startOf (first : I32) (R : List Nat) : Config :=
  { threads := #[{ obj := 3, pending := .ofReq (.invoke (.static 2 2) args {}), stack := [] }], heap := heapOf first R }

/-- An environment and a reflection table that only name configurations below: the theorems
    that use them show that every environment and every table give the same. -/
def env0 : Env := { answer := fun _ _ _ => 0#64, hash := fun _ => 0#32, vmProps := [], platformProps := [] }
def refl0 : Meta :=
  { declared := fun _ _ => none, declaring := fun _ => none, simpleName := fun _ => none, enclosing := fun _ => none,
    fields := fun _ => [], execs := fun _ => [], classFlags := fun _ => 0, nestHost := fun _ => none,
    imageHas := fun _ _ => false, imageData := fun _ _ => none, otherClass := fun _ => none, classNamed := fun _ => none }

/-! #### The client -/

def progC : Program := progOf client

/-- The client's request is the byte 63 ("?"). -/
def startC (R : List Nat) : Config := startOf (byteOf 63) R

/-- The machine just before the read (14 steps in). -/
def cR (R : List Nat) : Config :=
  match stepsT env0 refl0 progC 14 (startC R) with
  | some (c, _) => c
  | none => startC R

def writeCall : NativeCall :=
  { key := socketWriteKey, args := [.ref (.addr 0), .long (BitVec.ofNat 64 (addrOf 1)), .int 1#32], resumed := false,
    bytes := [63] }

def readCall : NativeCall :=
  { key := socketReadKey, args := [.ref (.addr 0), .long (BitVec.ofNat 64 (addrOf 2)), .int 1#32], resumed := false,
    bytes := [] }

theorem before_read (env : Env) (refl : Meta) (R : List Nat) :
    stepsT env refl progC 14 (startC R) = some (cR R, [writeCall]) := by
  kernel_rfl

def cR1 (R : List Nat) : Config := ((cR R).pick env0 progC).getD (cR R)

theorem pick_read (env : Env) (R : List Nat) : (cR R).pick env progC = some (cR1 R) := by kernel_rfl

theorem call_read (R : List Nat) : (cR1 R).nativeCall? progC = some readCall := by kernel_rfl

/-- The configuration the read's result goes to (its thread runnable). -/
def cRun (R : List Nat) : Config := (cR1 R).setStatus progC 0 .runnable

theorem step_read (env : Env) (refl : Meta) (R : List Nat) :
    (cR1 R).step env refl progC (Config.run1 (stepNext progC)) =
      (cRun R).afterNative (sockRead env refl ((cRun R).heap.sockAwait env 7) 7 (addrOf 2) 1) := by
  kernel_rfl

theorem conn (R : List Nat) : EnvConn (cRun R).heap 7 4 5 (R.map byteOf).toArray where
  st := by kernel_rfl
  eof := by kernel_rfl
  pre := by kernel_rfl
  reset := by kernel_rfl
  imm := by kernel_rfl
  arr := by kernel_rfl
  fd := by kernel_rfl

theorem loc (R : List Nat) : byteLoc (cRun R).heap .null (addrOf 2) = some (2, 0) := by kernel_rfl

def H2 (env : Env) (R : List Nat) : Heap := H2' env (cRun R).heap 7 (R.map byteOf).toArray
def H3 (env : Env) (R : List Nat) : Heap := H3' env (cRun R).heap 7 (R.map byteOf).toArray

theorem H3_in (env : Env) (R : List Nat) : (H3 env R).get? 2 = some (.iarr .byte #[0#32]) := by kernel_rfl

/-- The machine after the read of a byte that `in[0]` holds as `w`. -/
def cAcons (env : Env) (R : List Nat) (w : I32) : Config :=
  match (cRun R).afterNative (.ret (ioCount false 1) (((H3 env R).put 2 (.iarr .byte #[w])).setPosition 4 (0 + 1))) with
  | .ok c => c
  | .error _ => cRun R

theorem after_cons (env : Env) (refl : Meta) (R : List Nat) (w : I32) :
    ret? (runThreadsT env refl progC 10 (cAcons env R w)).1 = some (some (.int (w &&& 255#32))) := by
  kernel_rfl

theorem after_cons_calls (env : Env) (refl : Meta) (R : List Nat) (w : I32) :
    (runThreadsT env refl progC 10 (cAcons env R w)).2 = [] := by
  kernel_rfl

/-- The machine after the read that found the end of the stream. -/
def cAnil (env : Env) : Config :=
  match (cRun []).afterNative (.ret (ioCount false (-1)) (H2 env [])) with
  | .ok c => c
  | .error _ => cRun []

theorem after_nil (env : Env) (refl : Meta) :
    ret? (runThreadsT env refl progC 10 (cAnil env)).1 = some (some (.int (-1#32))) := by
  kernel_rfl

theorem after_nil_calls (env : Env) (refl : Meta) : (runThreadsT env refl progC 10 (cAnil env)).2 = [] := by
  kernel_rfl

/-- What the client returns when its connection carries `R`: the first byte, or −1. -/
def replyC : List Nat → I32
  | [] => -1#32
  | b :: _ => BitVec.ofNat 32 (b % 256)

/-- **The client**, in every environment and whatever its connection carries: it writes the
    byte 63, reads, and returns the first byte that came, or −1 if none did. -/
theorem client_runs (env : Env) (refl : Meta) (R : List Nat) :
    ∃ o, runThreadsT env refl progC 25 (startC R) = (some o, [writeCall, readCall]) ∧
      ret? (some o) = some (some (.int (replyC R))) := by
  rw [show 25 = 14 + (10 + 1) from rfl, runThreadsT_steps _ _ (before_read env refl R)]
  cases R with
  | nil =>
    have hs : (cR1 []).step env refl progC (Config.run1 (stepNext progC)) = .ok (cAnil env) := by
      rw [step_read, read_nil env refl _ 7 4 5 (addrOf 2) _ (conn []) rfl]; kernel_rfl
    rw [runThreadsT_step _ (pick_read env []) hs, call_read, after_nil_calls]
    have h1 := after_nil env refl
    cases hr : (runThreadsT env refl progC 10 (cAnil env)).1 with
    | none => simp [hr, ret?] at h1
    | some o => rw [hr] at h1; exact ⟨o, rfl, h1⟩
  | cons b rest =>
    have hs : (cR1 (b :: rest)).step env refl progC (Config.run1 (stepNext progC)) =
        .ok (cAcons env (b :: rest) (storeNorm .byte (BitVec.ofNat 32 ((byteOf b).toNat % 256)))) := by
      rw [step_read, read_cons env refl _ 7 4 5 2 0 (addrOf 2) _ (byteOf b) (rest.map byteOf) (conn _) (by simp) (loc _)]
      rw [show H3' env (cRun (b :: rest)).heap 7 ((b :: rest).map byteOf).toArray = H3 env (b :: rest) from rfl,
        writeBytes_one _ _ _ (H3_in env _)]
      kernel_rfl
    rw [runThreadsT_step _ (pick_read env _) hs, call_read, after_cons_calls]
    have h1 := after_cons env refl (b :: rest) (storeNorm .byte (BitVec.ofNat 32 ((byteOf b).toNat % 256)))
    rw [byte_value] at h1
    cases hr : (runThreadsT env refl progC 10 (cAcons env (b :: rest) _)).1 with
    | none => simp [hr, ret?] at h1
    | some o => rw [hr] at h1; exact ⟨o, rfl, h1⟩

def clientParty : Party := { P := progC, start := startC, fuel := 25 }

theorem client_behaves : clientParty.Behaves (fun _ => [63]) (fun R => some (.int (replyC R))) := by
  intro env refl R
  obtain ⟨o, hr, hv⟩ := client_runs env refl R
  exact ⟨o, _, hr, rfl, hv⟩

/-! #### The server -/

def progS : Program := progOf server

def startS (Q : List Nat) : Config := startOf 0#32 Q

def cRS (Q : List Nat) : Config :=
  match stepsT env0 refl0 progS 7 (startS Q) with
  | some (c, _) => c
  | none => startS Q

theorem before_readS (env : Env) (refl : Meta) (Q : List Nat) :
    stepsT env refl progS 7 (startS Q) = some (cRS Q, []) := by
  kernel_rfl

def cR1S (Q : List Nat) : Config := ((cRS Q).pick env0 progS).getD (cRS Q)
theorem pick_readS (env : Env) (Q : List Nat) : (cRS Q).pick env progS = some (cR1S Q) := by kernel_rfl
def cRunS (Q : List Nat) : Config := (cR1S Q).setStatus progS 0 .runnable

theorem step_readS (env : Env) (refl : Meta) (Q : List Nat) :
    (cR1S Q).step env refl progS (Config.run1 (stepNext progS)) =
      (cRunS Q).afterNative (sockRead env refl ((cRunS Q).heap.sockAwait env 7) 7 (addrOf 1) 1) := by
  kernel_rfl

theorem connS (Q : List Nat) : EnvConn (cRunS Q).heap 7 4 5 (Q.map byteOf).toArray where
  st := by kernel_rfl
  eof := by kernel_rfl
  pre := by kernel_rfl
  reset := by kernel_rfl
  imm := by kernel_rfl
  arr := by kernel_rfl
  fd := by kernel_rfl

theorem locS (Q : List Nat) : byteLoc (cRunS Q).heap .null (addrOf 1) = some (1, 0) := by kernel_rfl

def readCallS : NativeCall :=
  { key := socketReadKey, args := [.ref (.addr 0), .long (BitVec.ofNat 64 (addrOf 1)), .int 1#32], resumed := false,
    bytes := [] }

def writeCallS (x : Nat) : NativeCall :=
  { key := socketWriteKey, args := [.ref (.addr 0), .long (BitVec.ofNat 64 (addrOf 2)), .int 1#32], resumed := false,
    bytes := [x] }

theorem call_readS (Q : List Nat) : (cR1S Q).nativeCall? progS = some readCallS := by kernel_rfl

def H2S (env : Env) (Q : List Nat) : Heap := H2' env (cRunS Q).heap 7 (Q.map byteOf).toArray
def H3S (env : Env) (Q : List Nat) : Heap := H3' env (cRunS Q).heap 7 (Q.map byteOf).toArray

theorem H3S_in (env : Env) (Q : List Nat) : (H3S env Q).get? 1 = some (.iarr .byte #[0#32]) := by kernel_rfl

def cAconsS (env : Env) (Q : List Nat) (w : I32) : Config :=
  match (cRunS Q).afterNative (.ret (ioCount false 1) (((H3S env Q).put 1 (.iarr .byte #[w])).setPosition 4 (0 + 1))) with
  | .ok c => c
  | .error _ => cRunS Q

/-- After the read of byte `k`, for each of the 256: the server writes `k + 1` (mod 256) and
    returns 1.  (One computation of the kernel for all of them: what the server writes is
    the byte it read, which the write's `byteAt?` looks at.) -/
theorem after_consS (env : Env) (refl : Meta) (Q : List Nat) :
    (List.range 256).all (fun k =>
      decide ((ret? (runThreadsT env refl progS 21 (cAconsS env Q (storeNorm .byte (BitVec.ofNat 32 k)))).1,
               (runThreadsT env refl progS 21 (cAconsS env Q (storeNorm .byte (BitVec.ofNat 32 k)))).2) =
              (some (some (.int 1#32)), [writeCallS ((k + 1) % 256)]))) = true := by
  kernel_rfl

def cAnilS (env : Env) : Config :=
  match (cRunS []).afterNative (.ret (ioCount false (-1)) (H2S env [])) with
  | .ok c => c
  | .error _ => cRunS []

theorem after_nilS (env : Env) (refl : Meta) :
    (ret? (runThreadsT env refl progS 21 (cAnilS env)).1, (runThreadsT env refl progS 21 (cAnilS env)).2) =
      (some (some (.int 0#32)), []) := by
  kernel_rfl

/-- What the server sends when its connection carries `Q`: the first byte plus one, if any. -/
def sendS : List Nat → List Nat
  | [] => []
  | b :: _ => [(b + 1) % 256]

/-- What it returns: whether a byte came. -/
def replyS : List Nat → I32
  | [] => 0#32
  | _ :: _ => 1#32

/-- **The server**, in every environment and whatever its connection carries: it reads; if a
    byte `b` came it writes `b + 1` (mod 256) and returns 1, otherwise it writes nothing and
    returns 0. -/
theorem server_runs (env : Env) (refl : Meta) (Q : List Nat) :
    ∃ o, runThreadsT env refl progS 29 (startS Q) = (some o, readCallS :: (sendS Q).map writeCallS) ∧
      ret? (some o) = some (some (.int (replyS Q))) := by
  rw [show 29 = 7 + (21 + 1) from rfl, runThreadsT_steps _ _ (before_readS env refl Q)]
  cases Q with
  | nil =>
    have hs : (cR1S []).step env refl progS (Config.run1 (stepNext progS)) = .ok (cAnilS env) := by
      rw [step_readS, read_nil env refl _ 7 4 5 (addrOf 1) _ (connS []) rfl]; kernel_rfl
    rw [runThreadsT_step _ (pick_readS env []) hs, call_readS]
    have h1 := after_nilS env refl
    simp only [Prod.mk.injEq] at h1
    obtain ⟨h1, h2⟩ := h1
    rw [h2]
    cases hr : (runThreadsT env refl progS 21 (cAnilS env)).1 with
    | none => simp [hr, ret?] at h1
    | some o => rw [hr] at h1; exact ⟨o, rfl, h1⟩
  | cons b rest =>
    have hs : (cR1S (b :: rest)).step env refl progS (Config.run1 (stepNext progS)) =
        .ok (cAconsS env (b :: rest) (storeNorm .byte (BitVec.ofNat 32 ((byteOf b).toNat % 256)))) := by
      rw [step_readS, read_cons env refl _ 7 4 5 1 0 (addrOf 1) _ (byteOf b) (rest.map byteOf) (connS _) (by simp) (locS _)]
      rw [show H3' env (cRunS (b :: rest)).heap 7 ((b :: rest).map byteOf).toArray = H3S env (b :: rest) from rfl,
        writeBytes_one _ _ _ (H3S_in env _)]
      kernel_rfl
    rw [runThreadsT_step _ (pick_readS env _) hs, call_readS]
    have hall := after_consS env refl (b :: rest)
    rw [List.all_eq_true] at hall
    have h := hall ((byteOf b).toNat % 256) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    simp only [decide_eq_true_eq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hsend : (sendS (b :: rest)).map writeCallS = [writeCallS (((byteOf b).toNat % 256 + 1) % 256)] := by
      rw [byte_mod, show (b % 256 + 1) % 256 = (b + 1) % 256 by omega]; rfl
    rw [h2, hsend]
    cases hr : (runThreadsT env refl progS 21 (cAconsS env (b :: rest) _)).1 with
    | none => simp [hr, ret?] at h1
    | some o => rw [hr] at h1; exact ⟨o, rfl, h1⟩

def serverParty : Party := { P := progS, start := startS, fuel := 29 }

theorem server_behaves : serverParty.Behaves sendS (fun Q => some (.int (replyS Q))) := by
  intro env refl Q
  obtain ⟨o, hr, hv⟩ := server_runs env refl Q
  refine ⟨o, _, hr, ?_, hv⟩
  cases Q <;> simp [sentBy, sendS, readCallS, writeCallS]

/-! #### The pair -/

/-- **Done-when of #17**: the client and the server, linked by a transport that delivers
    both ways — whatever the environments of the two machines — make the client return 64:
    the server got its request 63 and sent 64. -/
theorem pair_delivers {RC RS : List Nat} (hL : Linked delivers (fun _ => [63]) sendS RC RS) (envC : Env) (refl : Meta) :
    ∃ o calls, runThreadsT envC refl progC 25 (startC RC) = (some o, calls) ∧ ret? (some o) = some (some (.int 64#32)) := by
  obtain ⟨_, _, o, calls, hr, hv⟩ := link_delivers client_behaves server_behaves (fun _ => rfl) hL envC refl
  exact ⟨o, calls, hr, by simpa [sendS, replyC] using hv⟩

/-- On connections that may end early, both ways: the client returns 64, or −1 (it got
    nothing: the request or the reply did not get through). -/
theorem pair_mayCut {RC RS : List Nat} (hL : Linked mayCut (fun _ => [63]) sendS RC RS) (envC : Env) (refl : Meta) :
    ∃ o calls, runThreadsT envC refl progC 25 (startC RC) = (some o, calls) ∧
      (ret? (some o) = some (some (.int 64#32)) ∨ ret? (some o) = some (some (.int (-1#32)))) := by
  obtain ⟨h1, h2⟩ := hL
  obtain ⟨o, hr, hv⟩ := client_runs envC refl RC
  refine ⟨o, _, hr, ?_⟩
  rw [hv]
  -- RS is a prefix of [63]; RC a prefix of what the server sent
  have hS : RS = [] ∨ RS = [63] := by
    obtain ⟨t, ht⟩ := h2
    cases RS with
    | nil => exact .inl rfl
    | cons x xs => simp at ht; obtain ⟨rfl, rfl, -⟩ := ht; exact .inr rfl
  rcases hS with rfl | rfl
  · obtain ⟨t, ht⟩ := h1
    simp [sendS] at ht
    simp [ht, replyC]
  · obtain ⟨t, ht⟩ := h1
    cases RC with
    | nil => simp [replyC]
    | cons x xs => simp [sendS] at ht; obtain ⟨rfl, -⟩ := ht; simp [replyC]

/-- Such a pair exists: the client's connection carries 64, the server's 63. -/
theorem pair_exists : Linked delivers (fun _ => [63]) sendS [64] [63] := ⟨rfl, rfl⟩

end Link
end JVM
