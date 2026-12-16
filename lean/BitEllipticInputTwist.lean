module

public import BitEllipticInputResidue
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Batteries.Tactic.OpenPrivate
import all EllipticTraceHasseInvariant

@[expose] public section

/-! Astra 6.2. A quadratic twist changes the sign of the Hasse invariant,
so the source for ordinary residue existence can realize either sign. -/
noncomputable section
namespace BitEllipticInputTwist

open Finset GuardedEllipticArithmetic EllipticTraceExceptions EllipticOrdinaryTarget
open EllipticTraceHasseInvariant FastEllipticPublished FastEllipticShortOrbits BitEllipticInputResidue
open private sum_cubic from EllipticTraceHasseInvariant
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime]

theorem twist_smooth (a b d : ZMod p) (hd : d ≠ 0) (smooth : (model a b).Δ ≠ 0) :
    (model (d^2*a) (d^3*b)).Δ ≠ 0 := by
  have discr : (model (d^2*a) (d^3*b)).Δ = d^6*(model a b).Δ := by
    rw [shortDiscriminant,shortDiscriminant]
    ring
  rw [discr]
  exact mul_ne_zero (pow_ne_zero _ hd) smooth

theorem invariant_neg (large : 3 < p) (a b d : ZMod p)
    (nonsquare : quadraticChar (ZMod p) d = -1) :
    invariant (d^2*a) (d^3*b) = -invariant a b := by
  have hd : d ≠ 0 := by
    intro zero
    rw [zero,quadraticChar_zero] at nonsquare
    norm_num at nonsquare
  have ch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have odd := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have exponent : p/2=(p-1)/2 := by omega
  have powd : d^((p-1)/2) = -1 := by
    have e := quadraticChar_eq_pow_of_char_ne_two' ch d
    rw [ZMod.card,exponent,nonsquare] at e
    simpa only [Int.cast_neg,Int.cast_one] using e.symm
  have powd3 : (d^3)^((p-1)/2) = -1 := by
    rw [←pow_mul,mul_comm 3,pow_mul,powd]
    norm_num
  let e := Equiv.mulLeft₀ d hd
  have sub : (∑ x : ZMod p, ((d*x)^3+(d^2*a)*(d*x)+d^3*b)^((p-1)/2)) =
      ∑ x : ZMod p, (x^3+(d^2*a)*x+d^3*b)^((p-1)/2) := by
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have each (x : ZMod p) :
      ((d*x)^3+(d^2*a)*(d*x)+d^3*b)^((p-1)/2) = -(x^3+a*x+b)^((p-1)/2) := by
    rw [show (d*x)^3+(d^2*a)*(d*x)+d^3*b = d^3*(x^3+a*x+b) by ring,
      mul_pow,powd3,neg_one_mul]
  have summed : (∑ x : ZMod p, (x^3+(d^2*a)*x+d^3*b)^((p-1)/2)) =
      -(∑ x : ZMod p, (x^3+a*x+b)^((p-1)/2)) := by
    rw [←sub]
    simp_rw [each]
    rw [Finset.sum_neg_distrib]
  rw [sum_cubic,sum_cubic] at summed
  simpa only [neg_neg] using congrArg Neg.neg summed

/-- The residue source may choose either sign on a nonsingular model. -/
def EitherSignResidueExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 9 < p → ∀ m : ℕ, centred p m → ordinaryTrace p m →
    ∃ a b : ZMod p, (model a b).Δ ≠ 0 ∧
      (invariant a b = (trace p m:ZMod p) ∨ invariant a b = -(trace p m:ZMod p))

theorem fromEitherSign (source : EitherSignResidueExistence) : ResidueExistence := by
  intro p hp p9 m central ordinary
  obtain ⟨a,b,smooth,sign⟩ := source p p9 m central ordinary
  rcases sign with yes | no
  · exact ⟨a,b,smooth,yes⟩
  have ch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨d,hd⟩ := quadraticChar_exists_neg_one ch
  have nonzero : d ≠ 0 := by
    intro zero
    rw [zero,quadraticChar_zero] at hd
    norm_num at hd
  exact ⟨d^2*a,d^3*b,twist_smooth a b d nonzero smooth,
    (invariant_neg (by omega) a b d hd).trans (by rw [no,neg_neg])⟩

theorem eitherSign_iff : EitherSignResidueExistence ↔ ResidueExistence := by
  refine ⟨fromEitherSign,?_⟩
  intro source p hp p9 m central ordinary
  obtain ⟨a,b,smooth,yes⟩ := source p p9 m central ordinary
  exact ⟨a,b,smooth,Or.inl yes⟩

end BitEllipticInputTwist

set_option linter.hashCommand false in
#print axioms BitEllipticInputTwist.eitherSign_iff
