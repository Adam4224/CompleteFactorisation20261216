module
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic
@[expose] public section

/-! Astra 6.2. In an order-four cyclic quotient, inversion-fixed
characters kill the preimage of the order-two subgroup. -/
namespace GenusCyclicQuadraticSubfield

theorem kills_square_subgroup {G H M : Type*} [Group G] [Group H] [Group M]
    (r : G →* H) (surj : Function.Surjective r) (u : H) (φ : G →* M)
    (ker : r.ker ≤ φ.ker) (square : ∀ g, φ g ^ 2 = 1) :
    (Subgroup.zpowers (u^2)).comap r ≤ φ.ker := by
  intro g hg
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hg
  obtain ⟨v,hv⟩ := surj u
  let t := (v^2)^k
  have rt : r t = r g := by rw [show t=(v^2)^k from rfl,map_zpow,map_pow,hv,hk]
  have inKer : g*t⁻¹∈r.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,rt,mul_inv_cancel]
  have killing : φ (g*t⁻¹)=1 := ker inKer
  have tt : φ t=1 := by simp only [t,map_zpow,map_pow,square,one_zpow]
  simpa only [MonoidHom.mem_ker,map_mul,map_inv,tt,inv_one,mul_one] using killing

theorem generated_order_four (G : Type*) [Group G] [Finite G] [IsCyclic G]
    (card : Nat.card G = 4) : ∃ u : G, orderOf u = 4 := by
  obtain ⟨u,hu⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  refine ⟨u,?_⟩
  rw [← Nat.card_zpowers,hu,Subgroup.card_top,card]

open IntermediateField

theorem fixedField_square_degree (K : Type*) [Field K] [NumberField K]
    (four : Module.finrank ℚ K = 4) {u : K ≃ₐ[ℚ] K} (hu : orderOf u = 4) :
    Module.finrank ℚ (fixedField (Subgroup.zpowers (u^2))) = 2 := by
  let T := fixedField (Subgroup.zpowers (u^2))
  have up : Module.finrank T K = 2 := by
    change Module.finrank (fixedField (Subgroup.zpowers (u^2))) K = 2
    rw [finrank_fixedField_eq_card,Nat.card_zpowers,orderOf_pow,hu]
    decide
  have d := Module.finrank_mul_finrank ℚ T K
  rw [up,four] at d
  change Module.finrank ℚ T = 2
  omega

end GenusCyclicQuadraticSubfield

#print axioms GenusCyclicQuadraticSubfield.kills_square_subgroup
#print axioms GenusCyclicQuadraticSubfield.fixedField_square_degree
