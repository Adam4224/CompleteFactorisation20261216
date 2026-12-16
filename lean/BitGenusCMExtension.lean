module

public import BitGenusCMRepresentatives

@[expose] public section

/-! Cancelling the auxiliary factor and extending linear relations over the difference map. -/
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


structure Pull (W : G → I → K) (s : G →+ G) (d n : ℕ) (b : G → K) : Prop where
  unit : b 0 ≠ 0
  form : ∀ f, Form d f → Rep W n (fun x => f (W (s x-x)) * b x)

theorem Pull.cancel {b : G → K} (h : Pull W s d n b) (D : Model W)
    (r : Domain W) {f : G → K} (g : Rep W e f) (t : ∀ x, f x * b x = 0) : ∀ x, f x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.ne 0)
  have z := h.form _ (show Form d (fun X => X i ^ d) by
    simpa only [one_mul] using (Form.coord (K := K) i).pow d)
  apply Rep.cancel r z g (x := 0)
  · simp only [map_zero,sub_self]
    exact mul_ne_zero (pow_ne_zero _ hi) h.unit
  · intro x
    rw [mul_assoc,mul_comm (b x),t,mul_zero]

theorem extend_difference (r : D.Regular) (hP : ∀ i, Form q (fun X => P.F X i))
    {b : G → K} (h : Pull W s d n b) {F H : J → (I → K) → K}
    (u : ∀ i, Form e (H i)) (v : ∀ i, Form d (F i))
    (t : ∀ x, (∑ i, H i (W x) * F i (W (s x-x))) * b x = 0)
    (y : D.Carrier) :
    ∑ i, H i (D.vec y) * F i (D.vec (P.hom y-y)) = 0 := by
  obtain ⟨j,a,_,e⟩ := P.vec y
  let A := fun X => D.col j (P.F X) (D.rev X)
  have ha := r.column (A := P.F) (B := D.rev) hP r.rev
  let Z := fun X => ∑ i, H i X * F i (A X)
  have p : Form _ Z := Form.sum _ fun i =>
    (u i).mul ((v i).comp (P := A) (fun k => ha k j))
  have z : ∀ x, Z (W x) = 0 := by
    apply h.cancel D r.dom (show Rep W _ (fun x => Z (W x)) from ⟨Z,p,fun _ => rfl⟩)
    intro x
    obtain ⟨c,hc⟩ := D.law j 1 1 (s x) (-x)
    have g : A (W x) = c • W (s x-x) := by
      have l := D.flip 1 x
      simp only [one_smul] at l hc
      unfold A
      rw [P.law,l,hc,sub_eq_add_neg]
    unfold Z
    rw [g]
    simp_rw [fun i => (v i).scale c,mul_left_comm (H _ _ ) (c^d),← Finset.mul_sum]
    rw [mul_assoc,t,mul_zero]
  have k := Form_on_cone p z y
  rw [e]
  simp_rw [fun i => (v i).scale a,mul_left_comm (H _ _) (a^d),← Finset.mul_sum]
  exact mul_eq_zero_of_right _ k
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.extend_difference
