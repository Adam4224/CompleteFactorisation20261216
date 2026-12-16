module

public import BitGenusThetaQuadratic
public import BitGenusThetaCoordinates

@[expose] public section

/-! Move any finite point of the projection to infinity. All three
coordinates transform together, including over the old infinity. -/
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

open BitGenusThetaSections

structure Frame (b : k) where
  l : X → K
  mem : l ∈ P.V
  top : ∀ x, q x = some b → l x = 0
  scale : ∀ x t, q x = param (some b) t →
    l x ≠ 0 ∧ P.lin b x = j t * l x ∧ P.d x = j t ^ 2 * l x

theorem frame [Infinite k] (b : k) : Nonempty (P.Frame b) := by
  obtain ⟨g,gm,ge,gn⟩ := P.full_conic
  let l := g - (2*j b) • P.m + (j b ^ 2) • P.d
  have finite (x : X) (t : k) (h : q x = some t) : l x = (j t - j b)^2 * P.d x := by
    have e := congrFun ge x
    simp only [Pi.mul_apply,P.ratio _ _ h] at e
    have v : g x = j t ^ 2 * P.d x := by
      apply mul_right_cancel₀ (P.den_ne h)
      rw [← e]
      ring
    simp only [l,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,P.ratio _ _ h,v]
    ring
  refine ⟨l,P.V.add_mem (P.V.sub_mem gm (P.V.smul_mem _ P.num)) (P.V.smul_mem _ P.den),?_,?_⟩
  · intro x hx
    rw [finite _ _ hx,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
  intro x t hx
  by_cases z : t = 0
  · subst t
    simp only [param,ite_true] at hx
    simp [l,P.lin_inf _ hx,P.base _ hx,(P.pole _).mpr hx,gn x hx]
  rw [param,ite_eq_right z] at hx
  rw [finite _ _ hx,P.lin_finite _ hx,add_sub_cancel_left,map_add,add_sub_cancel_left,map_inv₀]
  have nz := (map_ne_zero_iff j j.injective).mpr z
  refine ⟨mul_ne_zero (pow_ne_zero _ (inv_ne_zero nz)) (P.den_ne hx),?_,?_⟩ <;> field_simp

theorem proportional [Infinite k] {u v : Option k} (ne : u ≠ v)
    {f g : X → K} (fm : f ∈ P.V) (gm : g ∈ P.V)
    (fh : ∀ x, f x = 0 ↔ q x = u ∨ q x = v)
    (gh : ∀ x, g x = 0 ↔ q x = u ∨ q x = v) :
    ∃ c : K, c ≠ 0 ∧ ∀ x, f x = c * g x := by
  obtain ⟨w,_,h⟩ := Set.infinite_univ.exists_notMem_finite (show ({u,v} : Set (Option k)).Finite by simp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  obtain ⟨x,hx⟩ := P.onto u
  obtain ⟨y,hy⟩ := P.onto v
  obtain ⟨z,hz⟩ := P.onto w
  have fn : f z ≠ 0 := by simp [ne_eq,fh,hz,h.1,h.2]
  have gn : g z ≠ 0 := by simp [ne_eq,gh,hz,h.1,h.2]
  let c := f z / g z
  refine ⟨c,div_ne_zero fn gn,?_⟩
  have a : f - c • g = 0 := by
    refine P.toNet.three ![x,y,z] ?_ (P.V.sub_mem fm (P.V.smul_mem _ gm)) ?_
    · intro i l
      fin_cases i <;> fin_cases l <;>
        simp [hx,hy,hz,h.1,h.2,ne,Ne.symm h.1,Ne.symm h.2,ne.symm]
    intro i
    have fx := (fh x).mpr (.inl hx)
    have fy := (fh y).mpr (.inr hy)
    have gx := (gh x).mpr (.inl hx)
    have gy := (gh y).mpr (.inr hy)
    fin_cases i <;> simp [fx,fy,gx,gy,c,div_mul_cancel₀ _ gn]
  exact fun x => congrFun (sub_eq_zero.mp a) x

end ProjectionData
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.ProjectionData.frame
