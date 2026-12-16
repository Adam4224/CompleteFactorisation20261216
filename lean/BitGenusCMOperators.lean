module

public import BitGenusCMTensor

@[expose] public section

/-! Independence of operators distinguished by commutation scalars. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods


namespace Tensor
variable {k W I : Type} [Field k] [AddCommGroup W] [Module k W]

theorem distinguish [FiniteDimensional k W] (U : I → Module.End k W)
    (inj : ∀ i, Function.Injective (U i)) (nz : ∀ i, U i ≠ 0)
    (b : I → I → k) (sep : ∀ i j, i ≠ j → ∃ t, b t i ≠ b t j)
    (comm : ∀ t i, U t * U i = b t i • (U i * U t)) [Fintype I] :
    LinearIndependent k U := by
  rw [Fintype.linearIndependent_iff]
  have reduceSum (s : Finset I) (g : I → k) (e : ∑ i ∈ s, g i • U i = 0) (a : k) (t : I) :
      ∑ i ∈ s, (g i - a * b t i * g i) • U i = 0 := by
    have h := congrArg (fun f : Module.End k W => U t * f) e
    simp only [Finset.mul_sum,mul_smul_comm,mul_zero] at h
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ s) => congrArg (g i • ·) (comm t i))] at h
    simp only [smul_smul] at h
    have r : (∑ i ∈ s, (b t i * g i) • U i) * U t = 0 := by
      simp only [Finset.sum_mul,smul_mul_assoc,mul_comm (b t _) (g _)]
      exact h
    have surj : Function.Surjective (U t) := by
      exact LinearMap.surjective_of_injective (inj t)
    have hz : ∑ i ∈ s, (b t i * g i) • U i = 0 := by
      ext w
      obtain ⟨x,rfl⟩ := surj w
      exact DFunLike.congr_fun r x
    simp only [sub_smul,mul_assoc,← smul_smul a,Finset.sum_sub_distrib,
      ← Finset.smul_sum,e,hz,smul_zero,sub_zero]
  have aux (s : Finset I) (g : I → k) (e : ∑ i ∈ s, g i • U i = 0) :
      ∀ i ∈ s, g i = 0 := by
    induction s using Finset.induction_on generalizing g with
    | empty => simp
    | @insert i s hi ih =>
      have h (j : I) (hj : j ∈ s) : g j = 0 := by
        obtain ⟨t,ht⟩ := sep i j (by rintro rfl; contradiction)
        have n : b t i ≠ 0 := by
          intro h
          have w := comm t i
          rw [h,zero_smul] at w
          exact nz i (by ext x; apply inj t; exact (DFunLike.congr_fun w x).trans (map_zero _).symm)
        have r := reduceSum _ _ e (b t i)⁻¹ t
        rw [Finset.sum_insert hi,inv_mul_cancel₀ n,one_mul,sub_self,zero_smul,zero_add] at r
        have u := ih _ r j hj
        by_contra ne
        apply ht
        have b1 := mul_right_cancel₀ ne ((one_mul _).trans (sub_eq_zero.mp u))
        exact ((inv_mul_eq_one₀ n).mp b1.symm)
      rw [Finset.sum_insert hi,Finset.sum_eq_zero (fun j hj => by rw [h j hj,zero_smul]),add_zero] at e
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (smul_eq_zero.mp e).resolve_right (nz _)
      · exact h j hj
  exact fun g e i => aux _ g e i (Finset.mem_univ _)

end Tensor
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Tensor.distinguish
