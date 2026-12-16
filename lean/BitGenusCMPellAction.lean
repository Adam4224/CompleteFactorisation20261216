module

public import BitGenusCMFrobeniusWords

@[expose] public section

/-! Congruence units give inverse Frobenius expressions with bounded fixed exponent. -/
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


theorem word_unit {G : Type} [AddCommGroup G] {g u : G →+ G} (w : Word g u)
    {d : ℤ} (sq : ∀ x, u (u x) = d • x)
    {c k e : ℤ} (cong : k ∣ c-1) (norm : c^2 - d*(k*e)^2 = 1) :
    ∃ f : G ≃+ G, Word g f.toAddMonoidHom ∧ Word g f.symm.toAddMonoidHom ∧
      (∀ x, k • x = 0 → f x = x) ∧ (∀ x, f x = x → (2*c-2) • x = 0) := by
  let A := fun r : ℤ => c • AddMonoidHom.id G + r • u
  have eq (r : ℤ) (t : c^2 - d*r^2 = 1) (x : G) : A (-r) (A r x) = x := by
    change c • (c • x + r • u x) + (-r) • u (c • x + r • u x) = x
    rw [map_add,map_zsmul,map_zsmul,sq,smul_add,smul_add,smul_smul,smul_smul,smul_smul,
      smul_smul,smul_smul]
    rw [show c*c = 1+d*r^2 by linarith,add_smul,one_smul]
    module
  let f : G ≃+ G := {
    toFun := A (k*e)
    invFun := A (-(k*e))
    left_inv := eq _ norm
    right_inv := fun x => by simpa using eq (-(k*e)) (by rwa [neg_sq]) x
    map_add' := map_add _ }

  have a (r) : Word g (A r) := (Word.id.smul c).add (w.smul r)
  refine ⟨f,a _,a _,fun x hx => ?_,fun x hx => ?_⟩
  · change c • x + (k*e) • u x = x
    obtain ⟨b,hb⟩ := cong
    rw [show c = k*b+1 by omega,add_smul,one_smul,mul_comm k b,mul_comm k e,
      mul_smul,mul_smul,← map_zsmul,hx,map_zero,smul_zero,smul_zero,zero_add,add_zero]
  · have r := f.symm_apply_apply x
    rw [hx] at r
    change c • x + (-(k*e)) • u x = x at r
    change c • x + (k*e) • u x = x at hx
    rw [neg_smul] at r
    have v := congrArg₂ (· + ·) hx r
    rw [add_add_add_comm,add_neg_cancel,add_zero,← add_smul] at v
    rw [show 2*c-2 = c+c-(1+1) by ring,sub_smul,v,add_smul,one_smul,sub_self]
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.word_unit
