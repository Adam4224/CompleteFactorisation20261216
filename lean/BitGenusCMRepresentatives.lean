module

public import BitGenusCMHomogeneous

@[expose] public section

/-! Homogeneous evaluations on projective group elements and on their differences under an endomorphism. -/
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


def vec (D : Model W) (x : D.Carrier) := (x : Point W).val

theorem vne (x : D.Carrier) : D.vec x ≠ 0 := Point.nonzero _
theorem vcone (x : D.Carrier) : Cone W (D.vec x) := Point.cone _
theorem param_vec (D : Model W) (x : G) : ∃ a : K, a ≠ 0 ∧ D.vec (D.param x) = a • W x :=
  norm_spec _

theorem col_vec (x y : D.Carrier) (j : I) :
    ∃ a : K, D.col j (D.vec x) (D.vec y) = a • D.vec (x+y) := by
  obtain ⟨i,b,_,e⟩ := D.sum_repr y x
  apply Cross.multiple _ (D.vne (x+y))
  rw [add_comm]
  change D.vec (y+x) = b • D.col i (D.vec y) (D.vec x) at e
  rw [e]
  intro k l
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination b * D.comm (D.vcone y) (D.vcone x) i j k l

theorem sum_vec (x y : D.Carrier) :
    ∃ j a, a ≠ (0:K) ∧ D.vec (x+y) = a • D.col j (D.vec x) (D.vec y) := D.sum_repr x y

theorem Power.vec (P : D.Power s q) (x : D.Carrier) :
    ∃ j a, a ≠ (0:K) ∧ D.vec (P.hom x - x) = a • D.col j (P.F (D.vec x)) (D.rev (D.vec x)) := by
  obtain ⟨j,b,hb,e⟩ := D.sum_vec (P.hom x) (-x)
  obtain ⟨c,hc,u⟩ := P.repr x
  obtain ⟨d,hd,v⟩ := norm_spec (D.rev (D.vec x))
  change D.vec (P.hom x) = _ at u
  change D.vec (-x) = _ at v
  rw [sub_eq_add_neg,e,u,v,D.scale,smul_smul]
  exact ⟨j,_,mul_ne_zero hb (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd)),rfl⟩

theorem Power.on_param (P : D.Power s q) (x : G) :
    P.hom (D.param x) = D.param (s x) := P.compat x

theorem Form_on_cone {d : ℕ} {f : (I → K) → K} (h : Form d f)
    (z : ∀ x, f (W x) = 0) (x : D.Carrier) : f (D.vec x) = 0 :=
  D.vcone x _ _ h.poly (Poly.const 0) fun a y => by rw [h.scale,z,mul_zero]
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.Power.vec
