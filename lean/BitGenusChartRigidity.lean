module

public import BitGenusChartNorm

@[expose] public section

/-! Rigidity of the punctured quintic. A coordinate ring isomorphism
carries the abscissa to an affine polynomial and hence induces an affine
bijection of the five finite branch values. -/
noncomputable section
namespace BitGenusChartNorm
open BitGenusChartAlgebra Polynomial
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] {f g : K[X]}

theorem split_constant (f a : K[X]) :
    x f ∣ lift f a - algebraMap K (CoordinateRing f) (a.coeff 0) := by
  have h : X ∣ a - C (a.coeff 0) := X_dvd_iff.mpr (by simp)
  simpa only [map_sub,lift,aeval_C,aeval_X] using map_dvd (lift f) h

theorem quadratic (f : K[X]) (z : CoordinateRing f) :
    ∃ h : K[X], h.natDegree = 2 ∧ x f ∣ aeval z h := by
  obtain ⟨a,b,rfl⟩ := represent f z
  refine ⟨(X - C (a.coeff 0))^2 - C ((b^2*f).coeff 0),?_,?_⟩
  · rw [natDegree_sub_C,natDegree_pow,natDegree_sub_C,natDegree_X]
  · rw [map_sub,map_pow,map_sub,aeval_X,aeval_C,aeval_C]
    obtain ⟨u,hu⟩ := split_constant f a
    obtain ⟨v,hv⟩ := split_constant f (b^2*f)
    rw [map_mul,map_pow,← relation] at hv
    refine ⟨u * (x f * u + 2 * lift f b * y f) + v,?_⟩
    rw [add_sub_right_comm,hu]
    linear_combination hv

variable [IsAlgClosed K]

theorem image_x (e : CoordinateRing f ≃ₐ[K] CoordinateRing g) (dg : g.natDegree = 5) :
    ∃ a : K[X], e (x f) = lift g a := by
  obtain ⟨a,b,h⟩ := represent g (e (x f))
  obtain ⟨q,dq,dv⟩ := quadratic f (e.symm (x g))
  have hn : q ≠ 0 := by intro he; simp [he] at dq
  have d := map_dvd e dv
  rw [h,← aeval_algHom_apply e,e.apply_symm_apply] at d
  have bound := natDegree_le_of_dvd (norm_dvd g d) (pow_ne_zero _ hn)
  rw [natDegree_pow,dq] at bound
  rw [low_norm g dg bound,map_zero,zero_mul,add_zero] at h
  exact ⟨a,h⟩

theorem compose_x (e : CoordinateRing f ≃ₐ[K] CoordinateRing g) {a b : K[X]}
    (ha : e (x f) = lift g a) (hb : e.symm (x g) = lift f b) : b.comp a = X := by
  have h := congrArg e hb
  rw [e.apply_symm_apply,lift,← aeval_algHom_apply e,ha,← aeval_comp] at h
  apply lift_inj g
  rw [lift,aeval_X]
  exact h.symm

theorem branch_back (e : CoordinateRing f ≃ₐ[K] CoordinateRing g) {a : K[X]}
    (ha : e (x f) = lift g a) (two : (2:K) ≠ 0) (s : K) (root : f.eval (a.eval s) = 0) :
    g.eval s = 0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval s) (by decide : 0 < 2)
  let E := (atPoint g s t ht).comp e.toAlgHom
  let D := (atPoint g s (-t) (by simpa using ht)).comp e.toAlgHom
  have he : E (x f) = a.eval s := by
    change atPoint g s t ht (e (x f)) = _
    rw [ha,eval_lift,at_x]
  have hd : D (x f) = a.eval s := by
    change atPoint g s (-t) (by simpa using ht) (e (x f)) = _
    rw [ha,eval_lift,at_x]
  have ze : E (y f) = 0 := eq_zero_of_pow_eq_zero
    ((point_relation f E).trans (by rw [he,root]))
  have zd : D (y f) = 0 := eq_zero_of_pow_eq_zero
    ((point_relation f D).trans (by rw [hd,root]))
  have same (z : CoordinateRing f) : E z = D z := by
    obtain ⟨u,v,rfl⟩ := represent f z
    rw [map_add,map_mul,ze,mul_zero,add_zero,eval_lift,he,
      map_add,map_mul,zd,mul_zero,add_zero,eval_lift,hd]
  have h := same (e.symm (y g))
  change atPoint g s t ht (e (e.symm (y g))) =
    atPoint g s (-t) (by simpa using ht) (e (e.symm (y g))) at h
  rw [e.apply_symm_apply,at_y,at_y] at h
  have zero := (mul_eq_zero.mp ((two_mul t).trans (eq_neg_iff_add_eq_zero.mp h))).resolve_left two
  rw [← ht,zero]
  norm_num

theorem affine_branches (e : CoordinateRing f ≃ₐ[K] CoordinateRing g)
    (df : f.natDegree = 5) (dg : g.natDegree = 5) (two : (2:K) ≠ 0) :
    ∃ u v : K, u ≠ 0 ∧ ∀ s, g.eval s = 0 ↔ f.eval (u*s+v) = 0 := by
  obtain ⟨a,ha⟩ := image_x e dg
  obtain ⟨b,hb⟩ := image_x e.symm df
  have comp := compose_x e ha hb
  have deg := congrArg Polynomial.natDegree comp
  rw [natDegree_comp,natDegree_X] at deg
  have ad : a.natDegree = 1 :=
    Nat.eq_one_of_dvd_one ⟨b.natDegree,by rw [mul_comm]; exact deg.symm⟩
  obtain ⟨u,hu,v,hv⟩ := natDegree_eq_one.mp ad
  refine ⟨u,v,hu,fun s => ?_⟩
  rw [show u*s+v = a.eval s by rw [← hv,eval_add,eval_mul,eval_C,eval_C,eval_X]]
  refine ⟨fun h => branch_back e.symm hb two _ ?_,branch_back e ha two s⟩
  rw [show b.eval (a.eval s) = s by rw [← eval_comp,comp,eval_X],h]

end BitGenusChartNorm
set_option linter.hashCommand false in
#print axioms BitGenusChartNorm.affine_branches
