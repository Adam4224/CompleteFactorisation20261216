module

public import BitGenusThetaConic

@[expose] public section

/-! Affine interpolation of secants of the projected orbit curve.
The coefficient field can be larger than the field of the line. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]

structure ProjectionData (q : X → Option k) (j : k →+* K) extends Net q K where
  onto : Function.Surjective q
  m : X → K
  d : X → K
  num : m ∈ V
  den : d ∈ V
  pole : ∀ x, d x = 0 ↔ q x = none
  base : ∀ x, q x = none → m x = 0
  ratio : ∀ x t, q x = some t → m x = j t * d x
  cross : ∀ a b : k, a ≠ b → ∃ h ∈ V, (∀ x, h x = 0 ↔ q x = some a ∨ q x = some b) ∧
    ∀ x y, ∃ z, j z = d y / h y / (d x / h x)

namespace ProjectionData
variable {q : X → Option k} {j : k →+* K} (P : ProjectionData q j)

def lin (t : k) := P.m - j t • P.d

theorem lin_mem (t : k) : P.lin t ∈ P.V := P.V.sub_mem P.num (P.V.smul_mem _ P.den)

theorem lin_finite (t : k) {x : X} {u : k} (hx : q x = some u) :
    P.lin t x = j (u-t) * P.d x := by
  rw [lin,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,P.ratio _ _ hx,map_sub,sub_mul]

theorem lin_inf (t : k) {x : X} (hx : q x = none) : P.lin t x = 0 := by
  rw [lin,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,P.base _ hx,(P.pole _).mpr hx,mul_zero,sub_zero]

theorem den_ne {x : X} {u : k} (hx : q x = some u) : P.d x ≠ 0 :=
  fun h => by have := (P.pole _).mp h; rw [hx] at this; contradiction

theorem interpolate {a b u v : k} (ab : a ≠ b)
    (ua : u ≠ a) (ub : u ≠ b) (va : v ≠ a) (vb : v ≠ b) (vu : v ≠ u)
    {f g : X → K} (hf : f ∈ P.E) (hg : g ∈ P.E)
    (atInf : ∀ x, q x = none → f x = g x)
    (atA : ∀ x, q x = some a → f x = g x)
    (atB : ∀ x, q x = some b → f x = g x)
    {x y : X} (hx : q x = some u) (hy : q y = some v)
    (ex : f x = g x) (ey : f y = g y) : f = g := by
  obtain ⟨o,ho⟩ := P.onto none
  obtain ⟨s,hs⟩ := P.onto (some a)
  obtain ⟨t,ht⟩ := P.onto (some b)
  let z : Fin 5 → X := ![o,s,t,x,y]
  apply sub_eq_zero.mp
  refine P.toNet.five z ?_ (P.E.sub_mem hf hg) ?_
  · intro i l
    fin_cases i <;> fin_cases l <;> simp [Function.comp,z,ho,hs,ht,hx,hy,ab,ua,ub,va,vb,vu,
      Ne.symm ab,Ne.symm ua,Ne.symm ub,Ne.symm va,Ne.symm vb,Ne.symm vu]
  · intro i
    rw [Pi.sub_apply,sub_eq_zero]
    fin_cases i
    · exact atInf o ho
    · exact atA s hs
    · exact atB t ht
    · exact ex
    · exact ey

def factor (u w : k) := P.d + j w • P.lin u

theorem factor_finite (u w : k) {x : X} {t : k} (hx : q x = some t) :
    P.factor u w x = j (1+w*(t-u)) * P.d x := by
  rw [factor,Pi.add_apply,Pi.smul_apply,smul_eq_mul,P.lin_finite _ hx,map_add,map_one,map_mul]
  ring

variable [Infinite k]
theorem affine_relation (a b : k) (ab : a ≠ b) :
    ∃ h ∈ P.V, (∀ x, h x = 0 ↔ q x = some a ∨ q x = some b) ∧
      ∃ (c : K) (u w : k), c ≠ 0 ∧ P.lin a * P.lin b = c • (h * P.factor u w) := by
  obtain ⟨h,hm,hz,hc⟩ := P.cross a b ab
  obtain ⟨u,_,hu⟩ := Set.infinite_univ.exists_notMem_finite
    (show ({a,b} : Set k).Finite by simp)
  obtain ⟨v,_,hv⟩ := Set.infinite_univ.exists_notMem_finite
    (show ({a,b,u} : Set k).Finite by simp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hu hv
  obtain ⟨x,hx⟩ := P.onto (some u)
  obtain ⟨y,hy⟩ := P.onto (some v)
  obtain ⟨z,hj⟩ := hc x y
  let U := (u-a)*(u-b)
  let V := (v-a)*(v-b)
  let c := j U * (P.d x / h x)
  let w := (V*z/U-1)/(v-u)
  have ux : U ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hu.1) (sub_ne_zero.mpr hu.2)
  have nx : h x ≠ 0 := by simp [ne_eq,hz,hx,hu.1,hu.2]
  have ny : h y ≠ 0 := by simp [ne_eq,hz,hy,hv.1,hv.2.1]
  have dx := P.den_ne hx
  have dn := div_ne_zero dx nx
  have ju : j U ≠ 0 := (map_ne_zero_iff j j.injective).mpr ux
  refine ⟨h,hm,hz,c,u,w,mul_ne_zero ju dn,?_⟩
  refine P.interpolate ab hu.1 hu.2 hv.1 hv.2.1 hv.2.2
    (P.mul _ (P.lin_mem a) _ (P.lin_mem b)) (P.E.smul_mem c
      (P.mul _ hm _ (P.V.add_mem P.den (P.V.smul_mem _ (P.lin_mem u))))) ?_ ?_ ?_ hx hy ?_ ?_
  · intro o ho
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,factor,Pi.add_apply,P.lin_inf _ ho,
      (P.pole _).mpr ho,mul_zero,zero_add]
  · intro s hs
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,P.lin_finite _ hs,sub_self,map_zero,
      (hz _).mpr (.inl hs),zero_mul,mul_zero]
  · intro s hs
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,P.lin_finite _ hs,sub_self,map_zero,
      (hz _).mpr (.inr hs),zero_mul,mul_zero]
  · rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,P.factor_finite _ _ hx,
      P.lin_finite _ hx,P.lin_finite _ hx,sub_self,mul_zero,add_zero,map_one,one_mul]
    unfold c U
    rw [map_mul]
    field_simp
  · have wv : 1+w*(v-u) = V*z/U := by
      rw [show w * (v-u) = V*z/U-1 from div_mul_cancel₀ _ (sub_ne_zero.mpr hv.2.2)]
      ring
    rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,P.factor_finite _ _ hy,
      P.lin_finite _ hy,P.lin_finite _ hy,wv,map_div₀,map_mul,hj]
    unfold c V
    rw [map_mul j (v-a)]
    field_simp

end ProjectionData
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.ProjectionData.affine_relation
