module
public import GenusDifferent
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

/-! Astra 6.2. The absolute discriminant divisibility for the compositum
of two conjugate quadratic extensions of a common number field. -/
namespace GenusCompositumDiscriminant

open NumberField nonZeroDivisors
open scoped NumberField

theorem absolute_dvd {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (F₁ F₂ : IntermediateField K L)
    (disjoint : F₁.LinearDisjoint F₂) (generates : F₁ ⊔ F₂ = ⊤)
    (quad₁ : Module.finrank K F₁ = 2) (quad₂ : Module.finrank K F₂ = 2)
    (conjugate : F₁ ≃ₐ[ℚ] F₂) :
    (discr L).natAbs * (discr K).natAbs ^ 4 ∣ (discr F₁).natAbs ^ 4 := by
  letI : IsScalarTower (𝓞 K) (𝓞 F₁) L := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  let _ : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 F₂) (𝓞 K)⁰) F₂ :=
    IsIntegralClosure.isLocalization_of_isSeparable (𝓞 K) K F₂ (𝓞 F₂)
  have leftDegree : Module.finrank F₁ L = 2 :=
    (disjoint.finrank_left_eq_finrank generates).trans quad₂
  have rightDegree : Module.finrank F₂ L = 2 :=
    (disjoint.finrank_right_eq_finrank generates).trans quad₁
  have dDifferent := GenusDifferent.differentIdeal_dvd_map_differentIdeal_of_dedekind
    (𝓞 K) (𝓞 L) (𝓞 F₁) (𝓞 F₂) (F₁ := F₁) (F₂ := F₂)
    (baseRight := IsScalarTower.of_algebraMap_eq' (by ext x; rfl)) disjoint generates
  let a : ℕ := Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 F₂))
  let b : ℕ := Ideal.absNorm (differentIdeal (𝓞 F₁) (𝓞 L))
  have ab : b ∣ a ^ 2 := by
    have h := map_dvd Ideal.absNorm dDifferent
    rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F₂) F₂ (𝓞 L) L,
      rightDegree] at h
    exact h
  have hL : (discr L).natAbs = b * (discr F₁).natAbs ^ 2 := by
    simpa only [leftDegree, b] using
      (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F₁ (𝓞 F₁) L (𝓞 L))
  have hF : (discr F₁).natAbs = a * (discr K).natAbs ^ 2 := by
    rw [discr_eq_discr_of_algEquiv F₁ conjugate]
    simpa only [quad₂, a] using
      (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) F₂ (𝓞 F₂))
  obtain ⟨c, hc⟩ := ab
  refine ⟨c, ?_⟩
  calc
    (discr F₁).natAbs ^ 4 = (a * (discr K).natAbs ^ 2) ^ 2 * (discr F₁).natAbs ^ 2 := by
      rw [← hF]
      ring
    _ = ((discr L).natAbs * (discr K).natAbs ^ 4) * c := by
      rw [hL, mul_pow a, hc]
      ring

theorem closure_dvd {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (F₁ F₂ : IntermediateField K L)
    (disjoint : F₁.LinearDisjoint F₂) (generates : F₁ ⊔ F₂ = ⊤)
    (quad₁ : Module.finrank K F₁ = 2) (quad₂ : Module.finrank K F₂ = 2)
    (conjugate : F₁ ≃ₐ[ℚ] F₂) : (discr L).natAbs ∣ (discr F₁).natAbs ^ 4 :=
  (dvd_mul_right _ _).trans (absolute_dvd F₁ F₂ disjoint generates quad₁ quad₂ conjugate)

end GenusCompositumDiscriminant

#print axioms GenusCompositumDiscriminant.absolute_dvd
