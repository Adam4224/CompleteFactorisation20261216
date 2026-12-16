module

public import BitGenusCMAvoidance

@[expose] public section

/-! Every pair of hyperplanes meets the actual polarized projective group, and each hyperplane cuts out infinitely many points. -/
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


open Projective

theorem wide (ord : ¬(p:ℤ) ∣ b) : (frame D J).model.Wide := by
  let X := {x // (F J)^[1] x = x}
  let : Fintype X := @Fintype.ofFinite X (finite_fixed J R ord 1 (by decide))
  let Y := fun x : X => embed D J x.val
  have h : Function.Injective Y := (injective D J ord).comp Subtype.val_injective
  have v (x : X) : Fr D J (Y x) = Y x :=
    (Fr_iter D J x.val 1).trans (congrArg _ x.property)
  let l := lift D J
  have c : ((4*(p+3)+3)/3)^2 < 2 * Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    simpa only [pow_one] using count_lower J ord (n := 1) (by decide) D.choice
  have t : (4*(p+3)+3)/3 < Fintype.card X := by
    have := R.large
    have r : 3 ≤ (4*(p+3)+3)/3 := by omega
    nlinarith
  exact fun _ _ => (frame D J).meets l.power l.homogeneous
    (lang D J ord (n := 1) (by decide)) v h t

theorem section_infinite (ord : ¬(p:ℤ) ∣ b) {P : Vec J.1.ideal D.place.V → κ D.place.V}
    (h : Form 1 P) :
    Set.Infinite {x | P ((frame D J).model.vec x) = 0} := by
  let := residue_closed D.place.V
  exact Model.Wide.infinite (D := (frame D J).model) (wide D J ord) h

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.section_infinite
