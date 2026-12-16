module

public import BitGenusCMAction

@[expose] public section

/-! The torsion subgroup of the analytic surface is the rational
quotient. Its Frobenius-periodic part is exactly the group previously
used for the Jacobian point comparison. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic LPPInvertibleLattice
open scoped nonZeroDivisors
namespace CM
variable (C : CMChoice R) (J : Pairs p a b)

def torsionMap : ambient J →ₗ[ℤ] (periods C J).Torus :=
  (J.1.ideal.restrictScalars ℤ).liftQ
    ((periods C J).proj.toIntLinearMap.comp ((vector C J).restrictScalars ℤ)) (by
      intro x hx
      exact (periods C J).proj_period ⟨x,hx⟩)

theorem torsion_apply (x : LPPIntegralClass.CM p a b) :
    torsionMap C J (residue J x) = (periods C J).proj (vector C J x) := rfl

theorem torsion_injective : Function.Injective (torsionMap C J) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (J.1.ideal.restrictScalars ℤ) y
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨z,hz⟩ := ((periods C J).proj_zero (vector C J x)).mp h
  have e : z.val = x := vector_injective C J hz
  exact e ▸ z.property

theorem torsion_image (z : (periods C J).Torus) :
    z ∈ (torsionMap C J).range ↔ ∃ n : ℤ, n ≠ 0 ∧ n • z = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (J.1.ideal.restrictScalars ℤ) y
    let i := inclusionZ p a b J.1.ideal
    let : IsLocalizedModule ℤ⁰ i := latticeLocalization R.large R.box R.regular J.1.ideal J.1.beta J.1.product
    obtain ⟨⟨m,n⟩,e⟩ := IsLocalizedModule.surj ℤ⁰ i x
    refine ⟨n.val,nonZeroDivisors.ne_zero n.property,?_⟩
    change n.val • x = m.val at e
    change n.val • (periods C J).proj (vector C J x) = 0
    rw [← map_zsmul,← map_zsmul,e]
    exact (periods C J).proj_period m
  · rintro ⟨n,hn,h⟩
    obtain ⟨w,rfl⟩ := (periods C J).proj_onto z
    rw [← map_zsmul,(periods C J).proj_zero] at h
    obtain ⟨m,e⟩ := h
    refine ⟨residue J ((n:ℚ)⁻¹ • m.val),?_⟩
    change vector C J m.val = n • w at e
    rw [torsion_apply,map_smul,e,← Int.cast_smul_eq_zsmul ℚ,inv_smul_smul₀ (Int.cast_ne_zero.mpr hn)]

def points : A J →+ (periods C J).Torus :=
  (torsionMap C J).toAddMonoidHom.comp (periodic (ambientF J)).subtype

theorem points_injective : Function.Injective (points C J) :=
  (torsion_injective C J).comp Subtype.val_injective

theorem intertwine (y : ambient J) : torsionMap C J (ambientF J y) = φ C J (torsionMap C J y) := by
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective (J.1.ideal.restrictScalars ℤ) y
  change torsionMap C J (residue J (rationalRoot p a b * x)) = φ C J (torsionMap C J (residue J x))
  rw [torsion_apply,torsion_apply,φ_proj,Φ,diagonal_vector]

theorem points_F (x : A J) : points C J (F J x) = φ C J (points C J x) :=
  intertwine C J x.val

theorem points_iterate (x : A J) (n : ℕ) :
    points C J ((F J)^[n] x) = (φ C J)^[n] (points C J x) :=
  (show Function.Semiconj (points C J) (F J) (φ C J) from points_F C J).iterate_right n x

theorem points_image [Fact p.Prime] (ord : ¬ (p:ℤ) ∣ b) (z : (periods C J).Torus) :
    (∃ x, points C J x = z) ↔ ∃ n : ℕ, 0 < n ∧ (φ C J)^[n] z = z := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨n,hn,e⟩ := x.property
    exact ⟨n,hn,by rw [← points_iterate,show (F J)^[n] x = x from Subtype.ext ((iterate_val J n x).trans e)]⟩
  · rintro ⟨n,hn,e⟩
    obtain ⟨w,rfl⟩ := (periods C J).proj_onto z
    rw [φ_iterate,← sub_eq_zero,← map_sub,(periods C J).proj_zero] at e
    obtain ⟨m,hm⟩ := e
    have d := unit R ord hn
    refine ⟨liftPoint J hn d m,?_⟩
    change (periods C J).proj (vector C J (divide d m.val)) = (periods C J).proj w
    apply congrArg
    apply (diagonal_unit C d).1
    rw [diagonal_vector,clear,denominator,diagonal_sub,diagonal_one]
    exact hm

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.torsion_image
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.points_image
