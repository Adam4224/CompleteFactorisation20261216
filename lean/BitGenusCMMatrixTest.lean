module

public import BitGenusCMSeparators

@[expose] public section

/-! Translated interpolation matrices have determinant nonvanishing at the origin. -/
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


theorem translate (r : D.Regular) (y : D.Carrier) :
    ∃ B : (I → K) → I → K, (∀ i, Form 2 (fun X => B X i)) ∧ B (D.vec 0) = D.vec y ∧
      ∀ x, ∃ a : K, B (D.vec x) = a • D.vec (x+y) := by
  obtain ⟨j,a,_,e⟩ := D.sum_vec 0 y
  rw [zero_add] at e
  refine ⟨fun X => a • D.col j X (D.vec y),fun i => ?_,e.symm,fun x => ?_⟩
  · exact (r.column (A := id) (B := fun _ => D.vec y) (fun i => Form.coord i)
      (fun i => Form.const _) i j).scalar a
  · obtain ⟨b,v⟩ := D.col_vec x y j
    exact ⟨a*b,by simp only [v,smul_smul]⟩

theorem matrix_test (r : D.Regular) {Y : J → D.Carrier}
    {H : J → (I → K) → K} (u : ∀ i, Form e (H i))
    (one : ∀ i, H i (D.vec (Y i)) = 1)
    (zero : ∀ i j, i ≠ j → H i (D.vec (Y j)) = 0) :
    ∃ δ, Form (Fintype.card J * (2*e)) δ ∧ δ (W 0) ≠ 0 ∧
      ∀ x : G, ∀ v : J → K, (∀ j, ∑ i, H i (D.vec (D.param x+Y j)) * v i = 0) →
        ∀ i, δ (W x) * v i = 0 := by
  choose B h g l using fun j => translate r (Y j)
  let A := fun X => Matrix.of fun j i => H i (B j X)
  let m := Fintype.card J * (2*e)
  have p : Form m (fun X => (A X).det) :=
    determinant (A := A) fun j i => (u i).comp (h j)
  have a : A (D.vec 0) = 1 := by
    ext i j
    simp only [A,Matrix.of_apply,g,Matrix.one_apply]
    split
    · subst j; exact one i
    · exact zero _ _ (Ne.symm (by assumption))
  refine ⟨_,p,?_,fun x v hv i => ?_⟩
  · obtain ⟨c,_,t⟩ := D.param_vec 0
    rw [map_zero] at t
    have b := p.scale c (W 0)
    simp only [← t,a,Matrix.det_one] at b
    exact fun z => one_ne_zero (b.trans (by rw [z,mul_zero]))
  · by_cases z : (A (W x)).det = 0
    · exact mul_eq_zero_of_left z _
    obtain ⟨c,hc,t⟩ := D.param_vec x
    have nonzero : (A (D.vec (D.param x))).det ≠ 0 := by
      rw [t]; exact ne_of_eq_of_ne (p.scale c (W x)) (mul_ne_zero (pow_ne_zero _ hc) z)
    have eq : (A (D.vec (D.param x))).mulVec v = 0 := by
      funext j
      obtain ⟨b,f⟩ := l j (D.param x)
      simp only [Matrix.mulVec,dotProduct,A,Matrix.of_apply,f,Pi.zero_apply]
      simp_rw [fun i => (u i).scale b,mul_assoc,← Finset.mul_sum,hv,mul_zero]
    rw [Matrix.eq_zero_of_mulVec_eq_zero nonzero eq,Pi.zero_apply,mul_zero]
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.matrix_test
