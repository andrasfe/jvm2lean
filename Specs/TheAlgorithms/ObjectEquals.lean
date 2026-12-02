/-
  Specs for `java.lang.Object.equals(Object)` as an entry of the program: a statement about an
  instance method, named by its signature (`JVM.RunsEntry`), in which the class of the
  receiver selects the method that runs.  Evidence ids refer to
  `Specs/TheAlgorithms/registry.json`.
-/
import Specs.Lib
import Gen.Entries

open JVM Gen

namespace Specs.ObjectEquals

/-- Evidence `jdk.Object.equals.reflexive` ("It is reflexive: for any non-null reference value
    x, x.equals(x) should return true"), for a string: the entry is `Object.equals`; the
    receiver is an object of the class the program has under the name `java/lang/String`, so
    the method that runs is `String.equals` — the model's dispatch — and it returns `true`.

    **Verified in every environment**, for the heap whose only object is that string (its fields
    are not read: `String.equals` returns at once for the same object). -/
theorem string_reflexive (env : Env) (c : Nat) (hc : refl.classNamed "java/lang/String" = some c) :
    RunsEntry refl (Prog env) "java/lang/Object.equals:(Ljava/lang/Object;)Z" [.ref (.addr 0), .ref (.addr 0)]
      { objs := #[.obj c #[]] } (.returned (some (.int 1#32)) { objs := #[.obj c #[]] }) := by
  have h1 : refl.classNamed "java/lang/String" = some 1 := by kernel_rfl
  rw [h1] at hc
  cases hc
  exact runsEntry_of_run (Gen.Entries.«java/lang/Object.equals:(Ljava/lang/Object;)Z» env) 20 (by kernel_rfl)

/-- The same entry on two distinct objects of class `java.lang.Object` itself: `Object.equals`
    runs, and compares identities ("for any non-null reference values x and y, this method
    returns true if and only if x and y refer to the same object"): `false`. -/
theorem object_distinct (env : Env) :
    RunsEntry refl (Prog env) "java/lang/Object.equals:(Ljava/lang/Object;)Z" [.ref (.addr 0), .ref (.addr 1)]
      { objs := #[.obj 0 #[], .obj 0 #[]] } (.returned (some (.int 0#32)) { objs := #[.obj 0 #[], .obj 0 #[]] }) :=
  runsEntry_of_run (Gen.Entries.«java/lang/Object.equals:(Ljava/lang/Object;)Z» env) 20 (by kernel_rfl)

end Specs.ObjectEquals
