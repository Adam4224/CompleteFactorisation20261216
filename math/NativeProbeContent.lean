module

public import NativeProbeParameters
public import Mathlib.RingTheory.Polynomial.Content

@[expose] public section

/-! Astra 6.2. The content test on the actual anchored polynomial. -/
noncomputable section
namespace NativeProbeContent

open NativeInitializedField Polynomial
open scoped BigOperators Classical

variable {N n : ℕ} (P : Proposal N n)

def measured : ℕ := P.f.content.natAbs

theorem content_dvd_input : measured P ∣ N := by
  have anch : FieldIncidences.evaluation P.form (P.r,P.Q) = (N:ℤ) :=
    (NativeSampledPolynomial.physicalAnchor _ _ _ _).trans P.anchor
  have div : P.f.content ∣ (N:ℤ) := by
    rw [← anch,FieldIncidences.evaluation,ProjectiveRoots.homogeneous]
    apply Finset.dvd_sum
    intro i _
    have coi : P.f.content ∣ P.form i := by
      rw [← NativeSampledPolynomial.coeff_at P.form i]
      exact Polynomial.content_dvd_coeff _
    exact (coi.mul_right _).mul_right _
  simpa only [measured, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr div

theorem content_dvd_leading : measured P ∣ P.A.natAbs := by
  apply Int.natAbs_dvd_natAbs.mpr
  rw [← P.leading, leadingCoeff]
  exact Polynomial.content_dvd_coeff _

theorem content_positive : 0 < measured P := by
  exact Int.natAbs_pos.mpr (fun h => P.leading_ne_zero (by
    have z := Polynomial.content_eq_zero_iff.mp h
    rw [← P.leading,z,leadingCoeff_zero]))

theorem content_or_factor (height : P.A.natAbs < N) :
    measured P = 1 ∨ 1 < measured P ∧ measured P < N ∧ measured P ∣ N := by
  by_cases he : measured P=1
  · exact Or.inl he
  · have hp := content_positive P
    exact Or.inr ⟨by omega,(Nat.le_of_dvd (Int.natAbs_pos.mpr P.leading_ne_zero)
      (content_dvd_leading P)).trans_lt height,content_dvd_input P⟩

theorem actual_primitive (h : measured P = 1) : P.f.primPart = P.f ∧ P.f.IsPrimitive := by
  have C_one : P.f.content = 1 := by
    have m : (P.f.content.natAbs : ℤ) = 1 := by exact_mod_cast h
    rw [Int.natCast_natAbs, Int.abs_eq_normalize, Polynomial.normalize_content] at m
    exact m
  have eq := P.f.eq_C_content_mul_primPart
  rw [C_one,C_1,one_mul] at eq
  exact ⟨eq.symm, Polynomial.isPrimitive_iff_content_eq_one.mpr C_one⟩

theorem tested_bad (h : measured P = 1) :
    NativeSylvester.bad n P.f.primPart (measured P : ℤ) = NativeProbeParameters.bad P := by
  rw [(actual_primitive P h).1,h]
  rfl

end NativeProbeContent
