module

public import LateRecursiveTree

@[expose] public section

/-! Astra 6.2. The intrinsic numerical deletion is preserved at
every carried depth of the literal same-field recursive predicate. -/
noncomputable section
namespace LateMainSourceNumericalTree

open FifthIncomingPublic (marked)
open NativeLateMainIncoming (Incoming incomingData)
open NativeLateMainSchedule (levelBits)
open LateRecursiveTree (tree)
open LateRecursiveBandAssembly (extend intrinsic)
open LateInternalGeometry (cut)

theorem contains {k N n : ℕ} (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (depth j : ℕ) (p : Incoming k N)
    (Q r : ℕ) (s : ZMod p.val) (xs : List (Option ℤ)) (unit : IsUnit (Q:ZMod N))
    (root : marked Q r (f Q r) s xs) (num : NumericalPrimeBands.bad p.val) :
    tree large f depth j p Q r s xs := by
  induction depth generalizing j with
  | zero => trivial
  | succ d ih =>
    unfold tree extend
    split
    · exact ih (j+1)
    · exact ⟨unit,root,Or.inl (Or.inl num)⟩

end LateMainSourceNumericalTree
set_option linter.hashCommand false in
#print axioms LateMainSourceNumericalTree.contains
