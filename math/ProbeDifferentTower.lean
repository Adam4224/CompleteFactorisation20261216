module

public import ProbeAbsoluteDifferent
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Transitivity of the different and the absolute discriminant for rings of integers. -/

noncomputable section
namespace ProbeDifferentTower
open NumberField
open scoped NumberField nonZeroDivisors

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]
  [IsScalarTower (𝓞 K) (𝓞 L) L] [IsIntegralClosure (𝓞 L) (𝓞 K) L]
  [NoZeroSMulDivisors (𝓞 K) (𝓞 L)]
local notation "A" => (𝓞 K)
local notation "B" => (𝓞 L)

theorem different_trans : differentIdeal ℤ B =
    differentIdeal A B * (differentIdeal ℤ A).map (algebraMap A B) := by
  letI : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  exact differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ A B

theorem absNorm_extended (I : Ideal A) :
    Ideal.absNorm (I.map (algebraMap A B)) = Ideal.absNorm I ^ Module.finrank K L := by
  letI : Module.Finite A B := Module.Finite.of_restrictScalars_finite ℤ A B
  rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq A K B L]

theorem absolute_discr_tower : (NumberField.discr L).natAbs =
    Ideal.absNorm (differentIdeal A B) * (NumberField.discr K).natAbs ^ Module.finrank K L := by
  rw [← ProbeAbsoluteDifferent.absNorm_absolute_different L, different_trans (K := K) (L := L),
    _root_.map_mul, absNorm_extended (K := K) (L := L),
    ProbeAbsoluteDifferent.absNorm_absolute_different K]

end ProbeDifferentTower

#print axioms ProbeDifferentTower.different_trans
#print axioms ProbeDifferentTower.absNorm_extended
#print axioms ProbeDifferentTower.absolute_discr_tower
