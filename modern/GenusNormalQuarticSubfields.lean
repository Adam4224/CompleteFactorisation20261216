module
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Tactic
@[expose] public section

/-! Astra 6.2. A noncyclic Galois group of order four gives two distinct
quadratic intermediate fields by taking fixed fields of order-two subgroups. -/
namespace GenusNormalQuarticSubfields

private theorem order_two {G : Type*} [Group G] [Finite G] (card : Nat.card G = 4)
    (noncyclic : ¬ IsCyclic G) {g : G} (ne : g ≠ 1) : orderOf g = 2 := by
  have d := orderOf_dvd_natCard g
  rw [card] at d
  have p := orderOf_pos g
  have l := Nat.le_of_dvd (by decide : 0 < 4) d
  have not_one : orderOf g ≠ 1 := fun h => ne (orderOf_eq_one_iff.mp h)
  have not_four : orderOf g ≠ 4 := by
    intro h
    have top : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers g).trans (h.trans card.symm))
    exact noncyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,top⟩)
  interval_cases orderOf g <;> simp_all

theorem subgroups {G : Type*} [Group G] [Finite G] (card : Nat.card G = 4)
    (noncyclic : ¬ IsCyclic G) :
    ∃ A B : Subgroup G, Nat.card A = 2 ∧ Nat.card B = 2 ∧ A ≠ B := by
  classical
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [card]; decide)
  obtain ⟨g,g1⟩ := exists_ne (1:G)
  let A := Subgroup.zpowers g
  have a2 : Nat.card A = 2 := (Nat.card_zpowers g).trans (order_two card noncyclic g1)
  have proper : A ≠ ⊤ := by
    intro h
    rw [h,Subgroup.card_top,card] at a2
    omega
  have outside : ∃ h : G, h ∉ A := by
    by_contra! allMem
    exact proper ((Subgroup.eq_top_iff' A).mpr allMem)
  obtain ⟨h,no⟩ := outside
  have h1 : h ≠ 1 := fun e => no (e ▸ A.one_mem)
  let B := Subgroup.zpowers h
  have b2 : Nat.card B = 2 := (Nat.card_zpowers h).trans (order_two card noncyclic h1)
  exact ⟨A,B,a2,b2,fun e => no (e.symm ▸ Subgroup.mem_zpowers h)⟩

theorem exists_distinct_quadratic (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (four : Module.finrank ℚ K = 4) (noncyclic : ¬ IsCyclic (K ≃ₐ[ℚ] K)) :
    ∃ A B : IntermediateField ℚ K, Module.finrank ℚ A = 2 ∧
      Module.finrank ℚ B = 2 ∧ A ≠ B := by
  let G := K ≃ₐ[ℚ] K
  have card : Nat.card G = 4 := (IsGaloisGroup.card_eq_finrank G ℚ K).trans four
  obtain ⟨H₁,H₂,h₁,h₂,ne⟩ := subgroups card noncyclic
  let A := IntermediateField.fixedField H₁
  let B := IntermediateField.fixedField H₂
  have a2 : Module.finrank ℚ A = 2 := by
    have h := Module.finrank_mul_finrank ℚ A K
    rw [IntermediateField.finrank_fixedField_eq_card, h₁, four] at h
    omega
  have b2 : Module.finrank ℚ B = 2 := by
    have h := Module.finrank_mul_finrank ℚ B K
    rw [IntermediateField.finrank_fixedField_eq_card, h₂, four] at h
    omega
  refine ⟨A,B,a2,b2,?_⟩
  intro e
  apply ne
  simpa only [A,B,IntermediateField.fixingSubgroup_fixedField] using
    congrArg IntermediateField.fixingSubgroup e

end GenusNormalQuarticSubfields

#print axioms GenusNormalQuarticSubfields.exists_distinct_quadratic
