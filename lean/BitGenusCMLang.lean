module

public import BitGenusCMLowerBound

@[expose] public section

/-! The difference of each positive Frobenius iterate with the identity is onto on rational parameters. -/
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


theorem rational_vector (x : LPPIntegralClass.CM p a b) :
    vector D.choice J x ∈ (surface D J).rational := by
  rw [rational,AddSubgroup.mem_comap,AddCommGroup.mem_torsion,isOfFinAddOrder_iff_zsmul_eq_zero,
    ← torsion_image]
  exact ⟨residue J x,torsion_apply _ _ _⟩

theorem vector_onto (z : Q (surface D J)) :
    ∃ x, vector D.choice J x = z.val := by
  obtain ⟨n,hn,e⟩ := ((surface D J).rational_iff _).mp z.property
  rw [← map_nsmul,(surface D J).proj_zero] at e
  obtain ⟨m,v⟩ := e
  change vector D.choice J m.val = n • z.val at v
  exact ⟨(n:ℚ)⁻¹ • m.val,by
    rw [map_smul,v,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity : (n:ℚ) ≠ 0)]⟩

theorem iter_act (n : ℕ) (z : Q (surface D J)) :
    ((frobSim J D.choice).act^[n] z).val =
      diagonal D.choice (rationalRoot p a b ^ n) z.val := by
  induction n with
  | zero => rw [pow_zero,diagonal_one]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',diagonal_mul,← ih]
    rfl

theorem lang (ord : ¬ (p:ℤ) ∣ b) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun z : Q (surface D J) => (frobSim J D.choice).act^[n] z - z) := by
  intro z
  obtain ⟨x,hx⟩ := vector_onto D J z
  let y := divide (unit R ord hn) x
  let w : Q (surface D J) := ⟨_,rational_vector D J y⟩
  refine ⟨w,Subtype.ext ?_⟩
  change ((frobSim J D.choice).act^[n] w).val - w.val = z.val
  rw [iter_act,← hx]
  have g := diagonal_vector D.choice J (denominator p a b n) y
  rw [show denominator p a b n * y = x from clear _ _,denominator,diagonal_sub,diagonal_one] at g
  exact g

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.lang
