module

public import LPPActualIdealClassGroups

@[expose] public section

/-! Astra 6.2. The relative product is multiplicative on quartic
lattices, including those that are not principal. -/
noncomputable section
namespace BitGenusNormConjugation
open LPPActualPicard LPPIntegralClass LPPPicardNormKernel LPPPolarizedInvolution
open scoped Pointwise
variable {p : ℕ} {a b : ℤ}
local notation "V" => RSpace p a b
local notation "j" => conjugateLattice (p:ℤ) a b
local notation "σ" => bar p a b

theorem twice (I : V) : j (j I)=I := by
  ext x
  change σ (σ x)∈I ↔ x∈I
  rw [conjugationInvolutive]

private theorem mul_le (I J : V) : j I*j J≤j (I*J) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy
  change σ (x*y)∈I*J
  rw [map_mul]
  exact Submodule.mul_mem_mul hx hy

theorem conj_mul (I J : V) : j (I*J)=j I*j J := by
  apply le_antisymm _ (mul_le I J)
  intro x hx
  have h := mul_le (j I) (j J)
  rw [twice,twice] at h
  have z := h ((memConjugate _ _ _ _ _).mp hx)
  change σ (σ x)∈j I*j J at z
  rwa [conjugationInvolutive] at z

theorem conj_one : j (1:V)=1 := by
  ext x
  change σ x∈(1:V) ↔ x∈(1:V)
  have integral (z : CM p a b) (hz : z∈(1:V)) : σ z∈(1:V) := by
    obtain ⟨s,rfl⟩ := Submodule.mem_one.mp hz
    exact Submodule.mem_one.mpr ⟨integralConj (p:ℤ) a b s,(conjugationInt _ _ _ s).symm⟩
  exact ⟨fun h => conjugationInvolutive (p:ℤ) a b x ▸ integral (σ x) h, integral x⟩

def product : V→*V where
  toFun I := I*j I
  map_one' := by change 1*j (1:V)=1; rw [conj_one,mul_one]
  map_mul' I J := by
    change (I*J)*j (I*J)=(I*j I)*(J*j J)
    rw [conj_mul]; ac_rfl

theorem product_dilation (u : (CM p a b)ˣ) (I : V) :
    product (dilation u I)=principal (scalarNorm u:CM p a b)*product I := by
  change dilation u I*j (dilation u I)=principal _*(I*j I)
  rw [dilation_conjugate]
  change (principal (u:CM p a b)*I)*(principal (σ u)*j I)=principal ((u:CM p a b)*σ u)*(I*j I)
  rw [←principal_mul]
  ac_rfl
end BitGenusNormConjugation
set_option linter.hashCommand false in
#print axioms BitGenusNormConjugation.product_dilation
