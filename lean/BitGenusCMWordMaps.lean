module

public import BitGenusCMCurveAutomorphism

@[expose] public section

/-! Integral expressions in Frobenius are locally homogeneous on every translate of the periodic group. -/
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


open Projective Rect
variable {X : Type} {n : ℕ} {u : A J →+ A J}

theorem word_local (w : Word (powerAct J n) u) (x : X → A J)
    (Y : X → ProjectiveSurface D J)
    (h : Local (frame D J).model Y (fun i => embed D J (x i))) :
    Local (frame D J).model Y (fun i => embed D J (u (x i))) := by
  let T := frame D J
  induction w with
  | id => exact h
  | @add f g _ _ a b =>
    simp only [AddMonoidHom.add_apply,map_add]
    exact a.add b T.regular
  | neg _ a =>
    simp only [AddMonoidHom.neg_apply,map_neg]
    exact a.neg T.regular
  | @step f _ a =>
    let L := lift D J
    have e (i) : embed D J ((powerAct J n).comp f (x i)) =
        (L.power.iter n).hom (embed D J (f (x i))) := by
      rw [L.power.iter_hom]
      exact (Fr_iter D J (f (x i)) n).symm
    simp only [e]
    exact a.power _ (L.power.iter_form L.homogeneous n)

theorem local_translate (w : Word (powerAct J n) u) (x : X → A J) (y : ProjectiveSurface D J) :
    Local (frame D J).model (fun i => y + embed D J (x i)) (fun i => y + embed D J (u (x i))) := by
  let T := frame D J
  let Y := fun i => y + embed D J (x i)
  have h : Local T.model Y (fun i => embed D J (x i)) := by
    have t := (Rect.const Y (-y)).add (Rect.identity Y) T.regular
    simpa only [Y,neg_add_cancel_left] using t
  exact (Rect.const Y y).add (word_local D J w x Y h) T.regular
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.local_translate
