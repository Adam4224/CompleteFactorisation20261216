module

public import BitGenusThetaAffineSecants

@[expose] public section

/-! The extra affine factor is constant. A finite zero would force a
secant missing the centre to pass through it. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]

namespace ProjectionData
variable {q : X → Option k} {j : k →+* K} (P : ProjectionData q j)

variable [Infinite k]

theorem three_away (a : k) {f : X → K} (m : f ∈ P.V)
    (h : ∀ x t, q x = some t → t ≠ a → f x = 0) : f = 0 := by
  obtain ⟨u,_,hu⟩ := Set.infinite_univ.exists_notMem_finite (Set.finite_singleton a)
  obtain ⟨v,_,hv⟩ := Set.infinite_univ.exists_notMem_finite
    (show ({a,u} : Set k).Finite by simp)
  obtain ⟨w,_,hw⟩ := Set.infinite_univ.exists_notMem_finite
    (show ({a,u,v} : Set k).Finite by simp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hu hv hw
  obtain ⟨x,hx⟩ := P.onto (some u)
  obtain ⟨y,hy⟩ := P.onto (some v)
  obtain ⟨z,hz⟩ := P.onto (some w)
  refine P.toNet.three ![x,y,z] ?_ m ?_
  · intro i l
    fin_cases i <;> fin_cases l <;>
      simp [hx,hy,hz,hv.2,hw.2.1,hw.2.2,Ne.symm hv.2,Ne.symm hw.2.1,Ne.symm hw.2.2]
  · intro i
    fin_cases i
    · exact h _ _ hx hu
    · exact h _ _ hy hv.1
    · exact h _ _ hz hw.1

omit [Infinite k] in
theorem lin_ne (a : k) {x : X} {t : k} (hx : q x = some t) (ne : t ≠ a) :
    P.lin a x ≠ 0 := by
  rw [P.lin_finite _ hx]
  exact mul_ne_zero ((map_ne_zero_iff j j.injective).mpr (sub_ne_zero.mpr ne)) (P.den_ne hx)

theorem cancel_lin (a b : k) {h : X → K} (m : h ∈ P.V) {c : K}
    (e : P.lin a * P.lin b = c • (h * P.lin a)) :
    P.lin b = c • h := by
  apply sub_eq_zero.mp
  apply P.three_away a (P.V.sub_mem (P.lin_mem _) (P.V.smul_mem _ m))
  intro x t hx ne
  have r := congrFun e x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul] at r
  rw [Pi.sub_apply,sub_eq_zero,Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (P.lin_ne _ hx ne)
  rw [r]
  ring

theorem full_conic : ∃ g ∈ P.V, P.m * P.m = g * P.d ∧ ∀ o, q o = none → g o ≠ 0 := by
  obtain ⟨h,hm,hz,c,u,w,hc,e⟩ := P.affine_relation 0 1 zero_ne_one
  have wz : w = 0 := by
    by_contra nw
    let t := u - w⁻¹
    have linear : P.factor u w = j w • P.lin t := by
      funext x
      simp only [factor,lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,t,map_sub,map_inv₀]
      have jw := (map_ne_zero_iff j j.injective).mpr nw
      field_simp
      ring
    rw [linear,mul_smul_comm,smul_smul] at e
    obtain ⟨x,hx⟩ := P.onto (some t)
    have z : P.lin t x = 0 := by rw [P.lin_finite _ hx,sub_self,map_zero,zero_mul]
    have r := congrFun e x
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,z,mul_zero,mul_eq_zero] at r
    have cases : t = 0 ∨ t = 1 :=
      r.imp (fun h => Classical.byContradiction (fun n => P.lin_ne 0 hx n h))
        (fun h => Classical.byContradiction (fun n => P.lin_ne 1 hx n h))
    obtain ⟨o,ho⟩ := P.onto none
    have nz : (c * j w) * h o ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc ((map_ne_zero_iff j j.injective).mpr nw))
        (by simp [ne_eq,hz,ho])
    apply nz
    rcases cases with h0|h1
    · rw [h0] at e
      exact (congrFun (P.cancel_lin _ _ hm e) o).symm.trans (P.lin_inf _ ho)
    · rw [h1,mul_comm (P.lin 0)] at e
      exact (congrFun (P.cancel_lin _ _ hm e) o).symm.trans (P.lin_inf _ ho)
  subst w
  refine ⟨c • h + P.m,P.V.add_mem (P.V.smul_mem _ hm) P.num,?_,?_⟩
  case refine_2 =>
    intro o ho
    have z := P.lin_inf 0 ho
    simp [lin] at z
    simp [z,hc,hz,ho]
  simp only [factor,lin,map_zero,map_one,zero_smul,one_smul,sub_zero,add_zero] at e
  rw [add_mul,smul_mul_assoc,← e,mul_sub,sub_add_cancel]

theorem conic : ∃ g ∈ P.V, P.m * P.m = g * P.d := by
  obtain ⟨g,m,e,_⟩ := P.full_conic
  exact ⟨g,m,e⟩

end ProjectionData
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.ProjectionData.conic
