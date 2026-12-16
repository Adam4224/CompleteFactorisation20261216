module

public import BitGenusCMExtension

@[expose] public section

/-! Homogeneous interpolation at any finite family of distinct projective group elements. -/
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

variable {d e n : ℕ} {J : Type} [Fintype J] {P : D.Power s q}


theorem separate (x y : D.Carrier) :
    ∃ f, Form 1 f ∧ f (D.vec x) = 1 ∧ (x ≠ y → f (D.vec y) = 0) := by
  by_cases a : x = y
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.vne x)
    exact ⟨_,(Form.coord i).scalar (D.vec x i)⁻¹,inv_mul_cancel₀ hi,fun n => (n a).elim⟩
  have h : ¬ Cross (D.vec x) (D.vec y) := fun u => a (Point.eq u)
  unfold Cross at h
  push Not at h
  obtain ⟨i,j,ne⟩ := h
  let F := fun Z : I → K => D.vec y j * Z i + (-D.vec y i) * Z j
  have v : Form 1 F := ((Form.coord i).scalar _).add ((Form.coord j).scalar _)
  have e : F (D.vec x) ≠ 0 := by
    unfold F
    rw [neg_mul,← sub_eq_add_neg,mul_comm,mul_comm (D.vec y i)]
    exact sub_ne_zero.mpr ne
  refine ⟨_,v.scalar (F (D.vec x))⁻¹,inv_mul_cancel₀ e,fun _ => ?_⟩
  unfold F
  ring

theorem separators {Y : J → D.Carrier} (inj : Function.Injective Y) :
    ∃ H : J → (I → K) → K, (∀ i, Form (Fintype.card J) (H i)) ∧
      (∀ i, H i (D.vec (Y i)) = 1) ∧ ∀ i j, i ≠ j → H i (D.vec (Y j)) = 0 := by
  choose F h u v using fun i j => separate (Y i) (Y j)
  refine ⟨fun i X => ∏ j, F i j X,fun i => by simpa using Form.product Finset.univ (h i),fun i => ?_,fun i j e => ?_⟩
  · exact Finset.prod_eq_one fun j _ => u i j
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (v i j (inj.ne e))

theorem determinant {A : (I → K) → Matrix J J K}
    (h : ∀ i j, Form d (fun X => A X i j)) :
    Form (Fintype.card J*d) (fun X => (A X).det) := by
  simp_rw [Matrix.det_apply]
  refine Form.sum _ fun σ => ?_
  have t := (Form.product Finset.univ (fun i => h (σ i) i)).scalar
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K)
  simpa [Units.smul_def,zsmul_eq_mul] using t
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.determinant
