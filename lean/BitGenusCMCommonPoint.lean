module

public import BitGenusCMThetaHyperplane

@[expose] public section

/-! A linear form for the squared addition kernel gives a point common to two translates. -/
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

variable {F H L : (I → K) → K} {d : ℕ} {Z : Type} [Fintype Z]


theorem param_shift (_r : D.Regular) (t : G) (x : D.Carrier) :
    ∃ i c, c ≠ (0:K) ∧ D.vec (x+D.param t) = c • D.col i (D.vec x) (W t) := by
  obtain ⟨i,c,n,e⟩ := D.sum_vec x (D.param t)
  obtain ⟨a,g,w⟩ := D.param_vec t
  rw [e,w,← one_smul K (D.vec x),D.scale,one_smul,smul_smul]
  exact ⟨_,_,mul_ne_zero n (mul_ne_zero (pow_ne_zero _ one_ne_zero) (pow_ne_zero _ g)),rfl⟩

theorem pair_vanish (r : D.Regular) (p : Form 1 F)
    {t : G} (u : Form 1 H) (eq : ∀ x, H (W x)^2 = F (W (x+t)) * F (W (x-t)))
    (y : D.Carrier) (w : H (D.vec y) = 0) :
    F (D.vec (y+D.param t)) = 0 ∨ F (D.vec (y+D.param (-t))) = 0 := by
  obtain ⟨i,a,_,e⟩ := param_shift r t y
  obtain ⟨j,b,_,g⟩ := param_shift r (-t) y
  let A := fun X => D.col i X (W t)
  let B := fun X => D.col j X (W (-t))
  have h := fun v k => r.column (A := id) (B := fun _ => W v) (fun i => Form.coord i)
    (fun _ => Form.const _) k
  have s := (p.comp (P := A) (fun k => h t k i)).mul (p.comp (P := B) (fun k => h (-t) k j))
  obtain ⟨Q,q,z⟩ := r.pair t j i
  dsimp only at z
  have prod : F (A (D.vec y)) * F (B (D.vec y)) = H (D.vec y)^2 * Q (D.vec y) := by
    refine transfer s ((u.pow 2).mul q) ?_ (D.vcone y)
    intro x
    have α : A (W x) = W (x-t) i • W (x+t) :=
      funext fun k => (r.formula x t k i).trans (mul_comm _ _)
    have β : B (W x) = W (x+t) j • W (x-t) := by
      funext k
      simp only [B,r.formula,sub_neg_eq_add,← sub_eq_add_neg,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [α,β,p.scale,eq,← z];ring
  rw [w,zero_pow (by decide : 2 ≠ 0),zero_mul] at prod
  rcases mul_eq_zero.mp prod with m|m
  · left;rw [e,p.scale];exact mul_eq_zero_of_right _ m
  · right;rw [g,p.scale];exact mul_eq_zero_of_right _ m

theorem meet_translate (r : D.Regular) (wide : D.Wide) (p : Form 1 F)
    {t : G} (u : Form 1 H) (eq : ∀ x, H (W x)^2 = F (W (x+t)) * F (W (x-t))) :
    ∃ y, F (D.vec y) = 0 ∧ F (D.vec (y+D.param t)) = 0 := by
  obtain ⟨y,l,w⟩ := wide p u
  rcases pair_vanish r p u eq y w with m|m
  · exact ⟨y,l,m⟩
  · exact ⟨y+D.param (-t),m,by rw [map_neg,add_assoc,neg_add_cancel,add_zero];exact l⟩
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.meet_translate
