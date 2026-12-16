module

public import CenteredFieldUniqueness
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-! Astra 6.2. Nonvacuity of the binary base condition in the original
field law in every positive degree. -/
noncomputable section
namespace BinaryPhysicalBase
open Polynomial FifthIncomingPublic
open scoped Polynomial

theorem binary (d : ℕ) (hd : d≠0) :
    ∃ F : Polynomial (ZMod 2), F.Monic ∧ Irreducible F ∧ F.natDegree=d := by
  let E := GaloisField 2 d
  let B := Field.powerBasisOfFiniteOfSeparable (ZMod 2) E
  have integral := Algebra.IsIntegral.isIntegral (R:=ZMod 2) B.gen
  refine ⟨minpoly (ZMod 2) B.gen,minpoly.monic integral,minpoly.irreducible integral,?_⟩
  exact B.natDegree_minpoly.trans (B.finrank.symm.trans (GaloisField.finrank 2 hd))

theorem available (N n m : ℕ) (hm : 4≤m) (odd : Odd N) :
    ∃ F : Polynomial (ZMod 2), F.Monic ∧ Irreducible F ∧ F.natDegree=n+2 ∧
      Nonempty (BaseFamily N n m F) := by
  obtain ⟨F,monic,irr,degree⟩ := binary (n+2) (by omega)
  exact ⟨F,monic,irr,degree,centeredFamily N n m hm odd F irr degree⟩
end BinaryPhysicalBase
#print axioms BinaryPhysicalBase.available
