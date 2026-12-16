module
public import GenusBiquadraticEulerQuartic
public import Mathlib.Data.ZMod.QuotientGroup
@[expose] public section

/-! Astra 6.2. Obtain the third quadratic field intrinsically from the
two conjugate quadratic layers of the octic splitting field over the trace field. -/
noncomputable section
namespace GenusBiquadraticThirdField
open IntermediateField
open scoped BigOperators

variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem third (F₁ F₂ : IntermediateField K L) (gen : F₁ ⊔ F₂ = ⊤)
    (four : Module.finrank K L = 4)
    (deg₁ : Module.finrank K F₁ = 2) (deg₂ : Module.finrank K F₂ = 2) :
    ∃ F₃ : IntermediateField K L, Module.finrank K F₃ = 2 ∧ F₁ ≠ F₂ ∧ F₁ ≠ F₃ ∧ F₂ ≠ F₃ := by
  classical
  let G := L ≃ₐ[K] L
  letI : Algebra.IsQuadraticExtension K F₁ := { toFree := inferInstance, finrank_eq_two' := deg₁ }
  letI : Algebra.IsQuadraticExtension K F₂ := { toFree := inferInstance, finrank_eq_two' := deg₂ }
  let H₁ := F₁.fixingSubgroup
  let H₂ := F₂.fixingSubgroup
  have inf : H₁ ⊓ H₂ = ⊥ := by
    change F₁.fixingSubgroup ⊓ F₂.fixingSubgroup = ⊥
    rw [← fixingSubgroup_sup,gen,fixingSubgroup_top]
  have degree_H (F : IntermediateField K L) (d : Module.finrank K F = 2) :
      Nat.card F.fixingSubgroup = 2 := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have eq := Module.finrank_mul_finrank K F L
    rw [d,four] at eq
    omega
  letI : Nontrivial H₁ := Finite.one_lt_card_iff_nontrivial.mp (by rw [degree_H F₁ deg₁]; decide)
  letI : Nontrivial H₂ := Finite.one_lt_card_iff_nontrivial.mp (by rw [degree_H F₂ deg₂]; decide)
  obtain ⟨u, nu⟩ := exists_ne (1 : H₁)
  obtain ⟨v, nv⟩ := exists_ne (1 : H₂)
  have un : (u : G) ≠ 1 := fun eq => nu (Subtype.ext eq)
  have vn : (v : G) ≠ 1 := fun eq => nv (Subtype.ext eq)
  have disjoint (g : G) (h₁ : g ∈ H₁) (h₂ : g ∈ H₂) : g = 1 := by
    have h : g ∈ H₁ ⊓ H₂ := ⟨h₁,h₂⟩
    rwa [inf, Subgroup.mem_bot] at h
  have sq (g : G) : g^2=1 := by
    apply disjoint
    · change g^2 ∈ F₁.fixingSubgroup
      rw [← F₁.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
      apply orderOf_dvd_iff_pow_eq_one.mp
      have h := orderOf_dvd_natCard (AlgEquiv.restrictNormalHom F₁ g)
      rwa [(IsGaloisGroup.card_eq_finrank (F₁ ≃ₐ[K] F₁) K F₁).trans deg₁] at h
    · change g^2 ∈ F₂.fixingSubgroup
      rw [← F₂.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
      apply orderOf_dvd_iff_pow_eq_one.mp
      have h := orderOf_dvd_natCard (AlgEquiv.restrictNormalHom F₂ g)
      rwa [(IsGaloisGroup.card_eq_finrank (F₂ ≃ₐ[K] F₂) K F₂).trans deg₂] at h
  let w : G := (u : G) * (v : G)
  have w₁ : w ∉ H₁ := by
    intro h
    exact vn (disjoint _ (by simpa [w] using H₁.mul_mem (H₁.inv_mem u.property) h) v.property)
  have w₂ : w ∉ H₂ := by
    intro h
    exact un (disjoint _ u.property (by simpa [w] using H₂.mul_mem h (H₂.inv_mem v.property)))
  have wn : w ≠ 1 := fun e => w₁ (e ▸ H₁.one_mem)
  let H₃ := Subgroup.zpowers w
  let F₃ := IntermediateField.fixedField H₃
  have h₃ : Nat.card H₃ = 2 := by
    rw [Nat.card_zpowers]
    have d := orderOf_dvd_iff_pow_eq_one.mpr (sq w)
    rcases (Nat.dvd_prime Nat.prime_two).mp d with h | h
    · exact (wn (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have fs : F₃.fixingSubgroup = H₃ := fixingSubgroup_fixedField _
  have deg₃ : Module.finrank K F₃ = 2 := by
    have h := Module.finrank_mul_finrank K F₃ L
    rw [← IsGalois.card_fixingSubgroup_eq_finrank F₃,fs,h₃,four] at h
    omega
  refine ⟨F₃,deg₃,?_,?_,?_⟩
  · intro e
    have eq : H₁ = H₂ := congrArg IntermediateField.fixingSubgroup e
    exact un (disjoint _ u.property (eq ▸ u.property))
  · intro e
    have eq : H₁ = H₃ := (congrArg IntermediateField.fixingSubgroup e).trans fs
    exact w₁ (eq.symm ▸ Subgroup.mem_zpowers w)
  · intro e
    have eq : H₂ = H₃ := (congrArg IntermediateField.fixingSubgroup e).trans fs
    exact w₂ (eq.symm ▸ Subgroup.mem_zpowers w)

theorem zeta_identity (F₁ F₂ : IntermediateField K L) (gen : F₁ ⊔ F₂ = ⊤)
    (four : Module.finrank K L = 4)
    (deg₁ : Module.finrank K F₁ = 2) (deg₂ : Module.finrank K F₂ = 2) :
    ∃ F₃ : IntermediateField K L, Module.finrank K F₃ = 2 ∧ ∀ s : ℂ, 1<s.re →
      NumberField.dedekindZeta L s * (NumberField.dedekindZeta K s)^2 =
        NumberField.dedekindZeta F₁ s * NumberField.dedekindZeta F₂ s * NumberField.dedekindZeta F₃ s := by
  obtain ⟨F₃,deg₃,neq₁₂,neq₁₃,neq₂₃⟩ := third K L F₁ F₂ gen four deg₁ deg₂
  let M : Fin 3 → IntermediateField K L := ![F₁,F₂,F₃]
  have md (j : Fin 3) : Module.finrank K (M j) = 2 := by
    fin_cases j
    · exact deg₁
    · exact deg₂
    · exact deg₃
  have mi : Function.Injective M := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [M,neq₁₂,neq₁₃,neq₂₃,Ne.symm neq₁₂,Ne.symm neq₁₃,Ne.symm neq₂₃]
  refine ⟨F₃,deg₃,fun s hs => ?_⟩
  simpa [M,Fin.prod_univ_succ,mul_assoc] using
    GenusBiquadraticEuler.dedekind_identity_quartic K L four M mi md s hs

end GenusBiquadraticThirdField

#print axioms GenusBiquadraticThirdField.zeta_identity
