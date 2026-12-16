module

public import BitGenusCMProjectiveGroup

@[expose] public section

/-! Homogeneous polynomial endomorphisms of the parameter group extend to the projective closure. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Model
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}


structure Power (D : Model W) (s : G →+ G) (q : ℕ) where
  F : (I → K) → I → K
  poly : Map F
  scale : ∀ (a : K) X, F (a • X) = a^q • F X
  law : ∀ x, F (W x) = W (s x)
  ne : ∀ X : Point W, F X.val ≠ 0

namespace Power
variable (P : D.Power s q)

theorem cone (x : Point W) : Cone W (P.F x.val) :=
  x.cone.map P.poly fun a y => by rw [P.scale,P.law]; exact (Cone.coord W _).smul _

def apply (x : Point W) : Point W := point (P.cone x) (P.ne x)

theorem repr (x : Point W) : ∃ a : K, a ≠ 0 ∧ (P.apply x).val = a • P.F x.val :=
  norm_spec _

theorem compat (x : G) : P.apply (D.param x) = D.param (s x) := by
  obtain ⟨a,ha,e⟩ := norm_spec (W x)
  apply Point.ext
  change norm (P.F (norm (W x))) = norm (W (s x))
  rw [e,P.scale,P.law,norm_smul (pow_ne_zero q ha)]

theorem add_cross (x y : Point W) (i j : I) :
    Cross (P.F (D.col i x.val y.val)) (D.col j (P.F x.val) (P.F y.val)) := by
  refine x.cone.cross (P.poly.comp (D.poly Map.id (Map.const _) i))
    (D.poly P.poly (Map.const _) j) (fun a u => ?_)
  refine y.cone.cross (P.poly.comp (D.poly (Map.const _) Map.id i))
    (D.poly (Map.const _) P.poly j) (fun b v => ?_)
  obtain ⟨c,e⟩ := D.law i a b u v
  rw [e,P.scale,P.scale,P.scale,P.law,P.law,P.law,map_add]
  obtain ⟨d,h⟩ := D.law j (a^q) (b^q) (s u) (s v)
  rw [h]
  exact Cross.scalar _ _ _
end Power

namespace Power
variable (P : D.Power s q)

def hom : D.Carrier →+ D.Carrier where
  toFun := P.apply
  map_zero' := by have e := P.compat 0; rw [map_zero,map_zero] at e; exact e
  map_add' x y := by
    change P.apply (D.sum x y) = D.sum (P.apply x) (P.apply y)
    obtain ⟨i,a,_,ha⟩ := D.sum_repr x y
    obtain ⟨j,b,_,hb⟩ := D.sum_repr (P.apply x) (P.apply y)
    obtain ⟨u,_,hu⟩ := P.repr x
    obtain ⟨v,_,hv⟩ := P.repr y
    obtain ⟨w,_,hw⟩ := P.repr (D.sum x y)
    apply Point.eq
    rw [hw,hb,hu,hv,ha,D.scale,P.scale]
    intro k l
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination (w*a^q*b*(u^2*v^2)) * P.add_cross x y i j k l

def repeatMap (s : G →+ G) (n : ℕ) : G →+ G where
  toFun := s^[n]
  map_zero' := Function.iterate_fixed (map_zero s) n
  map_add' x y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

def iter (n : ℕ) : D.Power (repeatMap s n) (q^n) where
  F := P.F^[n]
  poly := by
    induction n with
    | zero => exact Map.id
    | succ n ih => rw [Function.iterate_succ']; exact P.poly.comp ih
  scale a X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,P.scale,Function.iterate_succ_apply',pow_succ,pow_mul]
  law x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,P.law]; exact congrArg W (Function.iterate_succ_apply' s n x).symm
  ne x := by
    let y : D.Carrier := x
    suffices ∃ a : K, a ≠ 0 ∧ P.F^[n] x.val = a • (P.hom^[n] y : Point W).val by
      obtain ⟨a,e,h⟩ := this
      rw [h]
      exact smul_ne_zero e (Point.nonzero _)
    induction n with
    | zero => exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a,e,h⟩ := ih
      obtain ⟨b,g,r⟩ := P.repr (P.hom^[n] y)
      refine ⟨a^q*b⁻¹,mul_ne_zero (pow_ne_zero _ e) (inv_ne_zero g),?_⟩
      rw [Function.iterate_succ_apply',h,P.scale,Function.iterate_succ_apply']
      change _ = _ • (P.apply (P.hom^[n] y)).val
      rw [r,smul_smul,mul_assoc,inv_mul_cancel₀ g,mul_one]
end Power
end Model


end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.Power.iter
