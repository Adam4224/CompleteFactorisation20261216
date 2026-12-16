module

public import LPPFiniteRingUnits
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-! Astra 6.2. Exact finite cardinality of the additive quotient by
the sum of the two conductor subrings. -/
noncomputable section
namespace LPPConductorIntersectionCard
set_option maxHeartbeats 10500000
set_option maxRecDepth 14000

variable {T : Type*} [AddCommGroup T]
variable (B C : Submodule ℤ T)

def addition : (B×C)→ₗ[ℤ] T := B.subtype.coprod C.subtype

theorem range_addition : LinearMap.range (addition B C)=B⊔C := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact Submodule.mem_sup.mpr ⟨x,x.property,y,y.property,rfl⟩
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩

def kernelEquiv : LinearMap.ker (addition B C) ≃ (B⊓C : Submodule ℤ T) where
  toFun x := ⟨x.1.1, x.1.1.property, by
    have e : (x.1.1:T)+(x.1.2:T)=0 := LinearMap.mem_ker.mp x.2
    have h : (x.1.1:T)=-(x.1.2:T) := eq_neg_of_add_eq_zero_left e
    rw [h]
    exact C.neg_mem x.1.2.property⟩
  invFun x := ⟨(⟨x,x.2.1⟩,⟨-x,C.neg_mem x.2.2⟩),LinearMap.mem_ker.mpr (add_neg_cancel _ )⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      have e : (x.1.1:T)+(x.1.2:T)=0 := LinearMap.mem_ker.mp x.2
      exact (eq_neg_of_add_eq_zero_right e).symm
  right_inv _ := rfl

theorem exact : Nat.card T * Nat.card (B⊓C : Submodule ℤ T) =
    (Nat.card B*Nat.card C)*Nat.card (T ⧸ (B⊔C : Submodule ℤ T)) := by
  let f := addition B C
  let E := f.quotKerEquivRange
  have h₁ := (LinearMap.ker f).toAddSubgroup.card_mul_index
  change Nat.card (LinearMap.ker f)*Nat.card ((B×C) ⧸ LinearMap.ker f)=Nat.card (B×C) at h₁
  rw [Nat.card_congr (kernelEquiv B C),Nat.card_congr E.toAddEquiv.toEquiv,Nat.card_prod,
    range_addition] at h₁
  have h₂ := ((B⊔C : Submodule ℤ T).toAddSubgroup).card_mul_index
  change Nat.card (B⊔C : Submodule ℤ T)*Nat.card (T ⧸ (B⊔C : Submodule ℤ T))=Nat.card T at h₂
  rw [←h₁,←h₂]
  ring

end LPPConductorIntersectionCard

set_option linter.hashCommand false in
#print axioms LPPConductorIntersectionCard.exact
