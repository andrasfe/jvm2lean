/-
  JVM/TraceSend.lean — what a program sends on a stream socket, on the machine with threads
  (issue #4, stage 2: the done-when example).

  NOT trusted: an example program and a theorem about it, checked by the kernel.

  The program's thread calls `SocketDispatcher.write0(fd, address, 2)` on descriptor 7, a stream
  socket connected to another machine (state 4) that takes 100 bytes.  The memory at the address
  holds "hi".  In every environment, the run calls that one native method, which is to send the
  bytes 104 and 105 ("hi"). It asks the environment nothing, and the call returns 2 (all the
  bytes were taken).
-/
import JVM.Trace
import JVM.Entry   -- (`kernel_rfl`)

namespace JVM
namespace TraceSend

/-- `java.io.FileDescriptor` (0, with its field `fd`) and `sun.nio.ch.SocketDispatcher` (1). -/
def table : ClassTable := fun c =>
  if c = 0 then some { name := "java/io/FileDescriptor", supers := [], fields := #[.int 0#32], fieldNames := ["fd"] }
  else if c = 1 then some { name := "sun/nio/ch/SocketDispatcher", supers := [], fields := #[] }
  else none

/-- The native method `write0` (method 0). -/
def write0 : Method := { name := socketWriteKey, maxLocals := 4, code := #[], native := true }

def prog : Program :=
  { methods := fun g => if g = 0 then some write0 else none, classes := table, sys := fun _ => none,
    native := fun _ _ _ _ => .fail .stuck }

/-- The address of memory block 1 (`byteLoc`: object 1, a byte array). -/
def addr : Nat := memBase + 2 ^ 32

/-- The heap: the descriptor object (0) of descriptor 7, the bytes "hi" (1), the thread's
    `Thread` object (2); socket 7 is connected to another machine and takes 100 bytes. -/
def heap0 : Heap :=
  (({ objs := #[.obj 0 #[.int 7#32], .iarr .byte #[104#32, 105#32], .obj 1 #[]], thread := some 2 } : Heap).sset 7 "state" 4).sset 7 "takes" 100

/-- The arguments of the call. -/
def args : List Value := [.ref (.addr 0), .long (BitVec.ofNat 64 addr), .int 2#32]

/-- One thread, about to call `write0`. -/
def start : Config :=
  { threads := #[{ obj := 2, pending := .ofReq (.invoke (.static 1 0) args {}), stack := [] }], heap := heap0 }

/-- The call `write0` makes: "hi" to send. -/
def sent : NativeCall := { key := socketWriteKey, args := args, resumed := false, bytes := [104, 105] }

/-- What a run's outcome returned (none if it did not return). -/
def returned : Option Outcome → Option (Option Value)
  | some (.returned v _) => some v
  | _ => none

/-! **What the program sends**, in every environment: one native call, `write0`, which is to
send "hi"; no question to the environment; the call returns 2. -/

theorem sends_hi (env : Env) (refl : Meta) : (runThreadsT env refl prog 2 start).2 = [sent] := by kernel_rfl

theorem asks_nothing (env : Env) (refl : Meta) :
    ((runThreadsT env refl prog 2 start).1.bind Outcome.heap?).map start.heap.askedSince = some [] := by
  kernel_rfl

theorem returns_two (env : Env) (refl : Meta) :
    returned (runThreadsT env refl prog 2 start).1 = some (some (.int 2#32)) := by
  kernel_rfl

/-- **Done-when of #4, stage 2**: in every environment, the run of the machine with threads
    from `start` ends with an outcome that returns 2, having called exactly the native method
    `write0` with "hi" to send, and asked the environment nothing. -/
theorem sends (env : Env) (refl : Meta) :
    ∃ o, SendsT env refl prog start o [sent] [] ∧ returned (some o) = some (some (.int 2#32)) := by
  have h1 := sends_hi env refl
  have h2 := asks_nothing env refl
  have h3 := returns_two env refl
  cases hr : (runThreadsT env refl prog 2 start).1 with
  | none => simp [hr, returned] at h3
  | some o =>
    rw [hr] at h2 h3
    exact ⟨o, ⟨2, Prod.ext hr h1, by simpa using h2⟩, h3⟩

end TraceSend
end JVM
