module

public import BitGenusNormExtension
public import LPPStarkGeometry

@[expose] public section

/-! Astra 6.2. Totally positive units of the actual trace field correspond
to the positive conjugation-fixed scalars in the quartic lattice model. -/
noncomputable section
namespace BitGenusNormFixedUnits
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPTraceDualLattice
open LPPActualIdealClassGroups BitGenusNormExtension
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "k" => TraceOrder a b
local notation "K" => CM p a b
local notation "F" => QuarticField p a b

theorem embedding_extends (f : k→ₐ[ℚ]ℂ) : ∃ g : K→ₐ[ℚ]ℂ, ∀ x, g (inclusion R x)=f x := by
  letI := LPPStarkGeometry.relativeAlgebra R
  letI : IsScalarTower ℚ k F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  letI : FiniteDimensional k F := FiniteDimensional.right ℚ k F
  letI : Algebra k ℂ := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ k ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let j : F→ₐ[k]ℂ := IsAlgClosed.lift
  let e := quarticEquiv R.large R.box R.regular
  refine ⟨(j.restrictScalars ℚ).comp e.symm.toAlgHom,?_⟩
  intro x
  change j (e.symm (e (traceEmbed R.large R.box R.regular x)))=f x
  rw [AlgEquiv.symm_apply_apply]
  exact j.commutes x

theorem fixed (x : k) : bar p a b (inclusion R x)=inclusion R x := by
  let e := quarticEquiv R.large R.box R.regular
  obtain ⟨f⟩ := complexExists p a b
  let g := f.comp e.symm.toAlgHom
  apply (e.symm.injective)
  apply f.injective
  change g (bar p a b (inclusion R x))=g (inclusion R x)
  rw [embedding_conjugate R g]
  exact Complex.conj_eq_iff_im.mpr (LPPStarkGeometry.allReal R (g.comp (inclusion R)) x)

theorem in_range (x : K) (hx : bar p a b x=x) : ∃ y : k,inclusion R y=x := by
  let e := quarticEquiv R.large R.box R.regular
  obtain ⟨f⟩ := complexExists p a b
  have real : e.symm x∈realSubfield f :=
    (memRealSubfield f _).mpr (real_image R hx (f.comp e.symm.toAlgHom))
  rw [←(exactRealSubfield R.large R.box R.regular f).1] at real
  obtain ⟨y,hy⟩ := real
  exact ⟨y,(congrArg e hy).trans (e.apply_symm_apply x)⟩

theorem positive_iff (u : kˣ) : Positive (inclusion R u) ↔ u∈totallyPositive a b := by
  constructor
  · intro hp f
    obtain ⟨g,hg⟩ := embedding_extends R f
    exact ⟨hg u ▸ hp g,LPPStarkGeometry.allReal R f u⟩
  · intro hu g
    exact (hu (g.comp (inclusion R))).1

theorem positive_descent (β : Kˣ) (hβ : bar p a b (β:K)=β) (hp : Positive (β:K)) :
    ∃ u : kˣ, u∈totallyPositive a b ∧ inclusion R (u:k)=β := by
  obtain ⟨y,hy⟩ := in_range R β hβ
  have hn : y≠0 := by
    intro h
    obtain ⟨f⟩ := complexExists p a b
    let g := f.comp (quarticEquiv R.large R.box R.regular).symm.toAlgHom
    exact image_nonzero g β (by rw [←hy,h,map_zero,map_zero])
  refine ⟨Units.mk0 y hn,(positive_iff R _).mp ?_,hy⟩
  change Positive (inclusion R y)
  rwa [hy]
end BitGenusNormFixedUnits
set_option linter.hashCommand false in
#print axioms BitGenusNormFixedUnits.positive_descent
