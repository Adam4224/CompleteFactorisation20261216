module

public import BitEllipticInputTrace
public import BitEllipticInputTwist

@[expose] public section

/-! Two interfaces to the ordinary trace problem. The strict Hasse-interval
statement is a public benchmark. The much smaller square-image condition
is enough for this application. -/
noncomputable section
namespace BitEllipticPrescribedCount
open GuardedEllipticArithmetic EllipticTraceExceptions EllipticOrdinaryTarget
open EllipticTraceHasseInvariant FastEllipticPublished FastEllipticShortOrbits
open BitEllipticInputResidue BitEllipticInputTwist EllipticSeparableOrdinaryMass
set_option autoImplicit false

/-- Statement of the Prove2Me prescribed point count problem. -/
def PrescribedCount : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ), |(m : ℝ) - ((p : ℝ) + 1)| < 2 * Real.sqrt (p : ℝ) →
    ∃ E : WeierstrassCurve (ZMod p), E.IsElliptic ∧ Nat.card E.toAffine.Point = m

theorem of_prescribed (h : PrescribedCount) : TraceExistence := by
  intro p hp p3 m mid _
  have bound : |(m : ℝ) - ((p : ℝ) + 1)| < 2 * Real.sqrt (p : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith only [mid.1,mid.2,Real.sqrt_nonneg (p : ℝ)]
  obtain ⟨E,hE,count⟩ := h p m bound
  exact BitEllipticInputTrace.model_of_weierstrass p m p3 E hE.isUnit.ne_zero count

/-- Only positive integers with square less than p need to be tested.
There is no choice of sign or point-counting predicate in this input. -/
def SquareImage : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 9 < p → ∀ t : ℕ, 0 < t → t^2 < p →
    ∃ a b : ZMod p, (model a b).Δ ≠ 0 ∧ invariant a b ^ 2 = (t : ZMod p)^2

theorem of_square_image (h : SquareImage) : TraceExistence := by
  apply fromResidue
  apply fromEitherSign
  intro p hp p9 m mid ordinary
  have cast : (trace p m : ℝ) = (p : ℝ) + 1 - m := by push_cast [trace]; rfl
  have bound : |(trace p m : ℝ)| < Real.sqrt (p : ℝ) := by
    rw [cast,abs_lt]
    exact ⟨by linarith only [mid.2],by linarith only [mid.1]⟩
  have small : (trace p m).natAbs^2 < p := by
    have lt := (Real.lt_sqrt (abs_nonneg _)).mp bound
    rw [sq_abs] at lt
    have v : (trace p m)^2 < (p : ℤ) := by exact_mod_cast lt
    rw [← Int.natAbs_sq] at v
    exact_mod_cast v
  have nz : trace p m ≠ 0 := fun eq => ordinary (eq.symm ▸ dvd_zero _)
  obtain ⟨a,b,smooth,eq⟩ := h p p9 _ (Int.natAbs_pos.mpr nz) small
  refine ⟨a,b,smooth,sq_eq_sq_iff_eq_or_eq_neg.mp (eq.trans ?_)⟩
  rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]

theorem square_image_iff : SquareImage ↔ TraceExistence := by
  refine ⟨of_square_image, ?_⟩
  intro h p hp p9 t ht small
  have lt : (t : ℝ) < Real.sqrt p := (Real.lt_sqrt (by positivity)).mpr (by exact_mod_cast small)
  have mid : centred p (p+1+t) := by
    constructor <;> push_cast <;> linarith [Real.sqrt_nonneg (p : ℝ)]
  obtain ⟨a,b,smooth,e⟩ := residue_iff.mpr h p p9 _ mid
    (ordinary_of_nonzero hp.out mid (by omega))
  have neg : trace p (p+1+t) = -(t : ℤ) := by unfold trace; omega
  refine ⟨a,b,smooth,?_⟩
  rw [e,neg,Int.cast_neg,Int.cast_natCast,neg_sq]

end BitEllipticPrescribedCount
set_option linter.hashCommand false in
#print axioms BitEllipticPrescribedCount.of_prescribed
set_option linter.hashCommand false in
#print axioms BitEllipticPrescribedCount.of_square_image
set_option linter.hashCommand false in
#print axioms BitEllipticPrescribedCount.square_image_iff
