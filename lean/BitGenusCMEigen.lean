module

public import BitGenusCMTangent
public import BitGenusCMNondegenerate

@[expose] public section

/-! At the ordinary place, inverse Verschiebung eigenvalues are integral. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


open LPPWeilPairPlaces
theorem frame : (sectionData D J).Frame := ⟨prime_two D,fun _ => nondegenerate D J⟩

def eigen (C : CMChoice R) (i : Fin 2) :=
  σ C i (bar p a b (rationalRoot p a b))

theorem eigen_bound (i : Fin 2) :
    1 ≤ D.place.V.valuation (eigen D.choice i) := by
  let z := root D.choice i
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have e := D.positive (emb D.choice (partner hp z))
  rw [partner_apply,partner_apply,Complex.conj_im] at e
  have pos : 0 < (emb D.choice z (eta R.large R.box R.regular)).im := im_pos D.choice i
  have he : (quarticEquiv R.large R.box R.regular).symm (rationalRoot p a b) = pi p a b :=
    (quarticEquiv R.large R.box R.regular).symm_apply_eq.mpr (quarticEquivRoot R.large R.box R.regular).symm
  rw [eigen,embedding_conjugate R]
  change 1 ≤ D.place.V.valuation (conj (emb D.choice z ((quarticEquiv R.large R.box R.regular).symm _)))
  rw [he,← not_lt,e]
  linarith

omit [Fact p.Prime] in
theorem eigen_mul (C : CMChoice R) (i : Fin 2) :
    eigen C i * σ C i (rationalRoot p a b) = p := by
  rw [eigen,← map_mul,norm_root,map_natCast]

theorem inverse_expression (x : V) :
    let r := (eigen D.choice 0)⁻¹
    let s := (eigen D.choice 1)⁻¹
    Φ D.choice x = ((p:ℂ)*(r+s)) • x - ((p:ℂ)*(r*s)) • Ψ D.choice x := by
  have h (i : Fin 2) : eigen D.choice i ≠ 0 := by
    intro e
    have a := eigen_bound D i
    rw [e,map_zero] at a
    exact not_lt.mpr a zero_lt_one
  have h₀ := h 0
  have h₁ := h 1
  dsimp only
  rw [Φ,Ψ_eq]
  apply PiLp.ext
  intro i
  change σ D.choice i (rationalRoot p a b) * x i = _ * x i - _ * (eigen D.choice i * x i)
  fin_cases i
  · rw [← eigen_mul D.choice 0]
    field_simp
    ring!
  · rw [← eigen_mul D.choice 1]
    field_simp
    ring!

theorem contract {v : V} (hv : (sectionData D J).Tests v 1) :
    (sectionData D J).Tests (Φ D.choice v) (D.place.V.valuation p) := by
  have e (i : Fin 2) : D.place.V.valuation (eigen D.choice i)⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (eigen_bound D i)
  rw [inverse_expression D v]
  exact Tests.combo (frame D J) _ _
    (val_mul le_rfl (D.place.V.valuation.map_add_le (e 0) (e 1)))
    (val_mul le_rfl (val_mul (e 0) (e 1))) hv (hv.pull (frame D J) (verschSim J D.choice))

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.contract
