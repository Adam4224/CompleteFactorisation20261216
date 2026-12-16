module

public import LateRecursiveBandAssembly

@[expose] public section

/-! Astra 6.2. The literal bottom-up bad-descendant predicate on one accepted tape, with no new field draws. -/
noncomputable section
namespace LateRecursiveTree
open NativeLateMainSchedule LateInternalGeometry LateInternalPhysicalExchange LateRecursiveBandAssembly
open scoped Classical

def tree {k N n : ℕ} (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : ℕ→ℕ→Bad k N
  | 0, _ => fun _ _ _ _ _=>True
  | h+1,j => extend (levelBits k N (j+1)) large f (tree large f h (j+1))

theorem carry {k N n : ℕ} (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (h j : ℕ)
    (p : NativeLateMainIncoming.Incoming k N) (hp : p.val≤2^levelBits k N (j+2)) :
    tree large f (h+1) j p=tree large f h (j+1) p := by
  simp only [tree,extend,show p.val≤2^cut k N (levelBits k N (j+1)) from hp,if_true]
end LateRecursiveTree
set_option linter.hashCommand false in
#print axioms LateRecursiveTree.carry
