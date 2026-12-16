module

public import BitGenusCMNoPeriod

@[expose] public section

/-! Geometric irreducibility suffices for all nonzero intersections, with no stabilizer assumption. -/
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
def OneComponent := HomRing.Curve (frame D J).model (projectiveTheta D J)

theorem finite_of_moving (irr : OneComponent D J) (t : A J) (h : ¬Invariant D J t) :
    (slice D J t).Finite := by
  let T := frame D J
  unfold Invariant at h
  push Not at h
  obtain ⟨x,hx,nz⟩ := h
  let z := embed D J t
  let C := (fun y => y+z) '' projectiveTheta D J
  have c : HomRing.Curve T.model C := HomRing.Curve.shift irr T.regular z
  have r := c.2 T.linear (x+z) ⟨x,hx,rfl⟩ nz
  apply (r.image (fun y => y-z)).subset
  exact fun y hy => ⟨y+z,⟨⟨y,hy.1,rfl⟩,hy.2⟩,add_sub_cancel_right y z⟩

variable (ord : ¬ (p:ℤ) ∣ b)
include ord

theorem proper_of_one (irr : OneComponent D J) : ProperIntersections D J := by
  obtain ⟨v,two,h⟩ := moving_half D J ord
  have fin := finite_of_moving D J irr v h
  exact fun t ht => finite_of_moving D J irr t fun e => ht (no_period D J ord two fin e)

open BitGenusGeometricMark
theorem one_counts (irr : OneComponent D J) :
    ∃ B : BitGenusTheta.Rational J, B.divisor.S = divisor D J ord ∧
      Nonempty (Mark (B.curve R ord)) ∧
      (Nat.card (Points (B.curve R ord) 1) : ℤ) = (p:ℤ)+1-a ∧
      (Nat.card (Points (B.curve R ord) 2) : ℤ) = (p:ℤ)^2+1-(a^2-2*(b+2*(p:ℤ))) := by
  have h := proper_of_one D J ord irr
  refine ⟨rationalTheta D J ord h,?_,marked_counts D J ord h⟩
  ext x
  change x - -offset D J ord ∈ support D J ↔ x + offset D J ord ∈ support D J
  rw [sub_neg_eq_add]
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.one_counts
