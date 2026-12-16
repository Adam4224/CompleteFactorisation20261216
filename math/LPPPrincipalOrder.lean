module

public import LPPPrincipalLattice
public import LPPPhysicalCMValuation

@[expose] public section

/-! Astra 6.2. The explicit identity ideal in the positive principal
lattice family, with the physical valuation selecting the CM type. -/
noncomputable section
namespace LPPPrincipalOrder
open Polynomial LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedInvolution LPPIntegralClass LPPPrincipalLattice LPPPositiveCMType
open LPPPhysicalCMValuation LPPQuarticRealSubfield LPPWeilRootPairing
open LPPWeilPrimePlace
open scoped Polynomial NumberField
set_option maxHeartbeats 5200000
set_option maxRecDepth 11000
variable {p : ℕ} {a b : ℤ}

def principalIdeal (p : ℕ) (a b : ℤ) : Submodule (Order p a b) (CM p a b) :=
  Submodule.span (Order p a b) ({1} : Set (CM p a b))

theorem mem_principalIdeal {x : CM p a b} :
    x∈principalIdeal p a b ↔ ∃ r : Order p a b,includeInt (p:ℤ) a b r=x := by
  unfold principalIdeal
  rw [Submodule.mem_span_singleton]
  simp only [Algebra.smul_def,mul_one]

theorem self_conj (p : ℕ) (a b : ℤ) :
    conjugateLattice (p:ℤ) a b (principalIdeal p a b)=principalIdeal p a b := by
  ext x
  rw [memConjugate,mem_principalIdeal,mem_principalIdeal]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨integralConj (p:ℤ) a b r,?_⟩
    rw [←conjugationInt,hr,conjugationInvolutive]
  · rintro ⟨r,rfl⟩
    exact ⟨integralConj (p:ℤ) a b r,(conjugationInt _ _ _ _).symm⟩

def identityLattice (p : ℕ) (a b : ℤ) : Lattice p a b where
  ideal := principalIdeal p a b
  beta := 1
  real := map_one _
  product := by
    change principalIdeal p a b * conjugateLattice (p:ℤ) a b (principalIdeal p a b) =
      principalIdeal p a b
    rw [self_conj]
    apply le_antisymm
    · intro x hx
      apply Submodule.mul_induction_on (C:=fun y=>y∈principalIdeal p a b) hx
      · intro x hx y hy
        obtain ⟨r,rfl⟩ := mem_principalIdeal.mp hx
        obtain ⟨s,rfl⟩ := mem_principalIdeal.mp hy
        exact mem_principalIdeal.mpr ⟨r*s,map_mul _ _ _⟩
      · exact fun x y hx hy => (principalIdeal p a b).add_mem hx hy
    · intro x hx
      have one : (1:CM p a b)∈principalIdeal p a b := mem_principalIdeal.mpr ⟨1,map_one _⟩
      simpa only [one_mul] using Submodule.mul_mem_mul one hx

theorem identity_beta_positive (f : CM p a b→ₐ[ℚ]ℂ) :
    0<(f ((identityLattice p a b).beta:CM p a b)).re := by
  change 0<(f 1).re
  rw [map_one,Complex.one_re]
  norm_num

theorem identity_oriented_positive (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (x : CM p a b) (x0 : x≠0) :
    0<LPPDeligneTraceForm.lambdaTrace (p:ℤ) a b (identityLattice p a b).beta x (iota p a b*x) :=
  oriented_positive large box r1 (identityLattice p a b) identity_beta_positive x x0

#print axioms identityLattice
#print axioms identity_oriented_positive



theorem eta_is_iota (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) :
    quarticEquiv large box r1 (eta large box r1)=iota p a b :=
  (quarticEquiv large box r1).apply_symm_apply _

#print axioms eta_is_iota
end LPPPrincipalOrder
