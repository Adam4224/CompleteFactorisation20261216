module

public import BitGenusCMMatrixTest

@[expose] public section

/-! Linear relations vanish coefficientwise when evaluated on all translates by distinct fixed points. -/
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

variable {Y : J → D.Carrier} {b : G → K}


theorem deck_test (r : D.Regular) (hP : ∀ i, Form q (fun X => P.F X i))
    (h : Pull W s d n b) (surj : Function.Surjective fun x => s x - x)
    (fix : ∀ j, P.hom (Y j) = Y j)
    {H : J → (I → K) → K} (u : ∀ i, Form e (H i))
    (one : ∀ i, H i (D.vec (Y i)) = 1)
    (zero : ∀ i j, i ≠ j → H i (D.vec (Y j)) = 0)
    {F : J → (I → K) → K} (v : ∀ i, Form d (F i))
    (t : ∀ x, (∑ i, H i (W x) * F i (W (s x-x))) * b x = 0) :
    ∀ i x, F i (W x) = 0 := by
  obtain ⟨δ,a,hδ,test⟩ := matrix_test r u one zero
  have z (x : G) : ∀ i, δ (W x) * F i (W (s x-x)) = 0 := by
    apply test x (fun i => F i (W (s x-x)))
    intro j
    have g := extend_difference r hP h u v t (D.param x + Y j)
    obtain ⟨c,hc,w⟩ := D.param_vec (s x-x)
    rw [map_add,fix,add_sub_add_right_eq_sub,P.on_param,← map_sub,w] at g
    simp_rw [fun i => (v i).scale c,mul_left_comm (H _ _) (c^d),← Finset.mul_sum] at g
    exact (mul_eq_zero.mp g).resolve_left (pow_ne_zero _ hc)
  intro i x
  obtain ⟨y,rfl⟩ := surj x
  have k : ∀ y, F i (W (s y-y)) * b y = 0 := by
    refine Rep.cancel r.dom (show Rep W _ (fun x => δ (W x)) from ⟨δ,a,fun _ => rfl⟩)
      (h.form _ (v i)) hδ (fun w => ?_)
    rw [← mul_assoc,z,zero_mul]
  have f (j) : Form _ (fun X => F i (D.col j (P.F X) (D.rev X))) :=
    (v i).comp (P := fun X => D.col j (P.F X) (D.rev X))
      (fun k => r.column (A := P.F) (B := D.rev) hP r.rev k j)
  have l (j) (x) : D.col j (P.F (W x)) (D.rev (W x)) =
      W (s x - -x) j • W (s x-x) := by
    have p := D.flip 1 x
    simp only [one_smul] at p
    rw [P.law,p]
    funext z
    rw [r.formula,Pi.smul_apply,smul_eq_mul,mul_comm,sub_eq_add_neg (s x) x]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (D.ne (s y - -y))
  have g := h.cancel D r.dom
    (show Rep W _ (fun x => F i (D.col j (P.F (W x)) (D.rev (W x)))) from
      ⟨_,f j,fun x => rfl⟩) (fun x => by rw [l,(v i).scale,mul_assoc,k,mul_zero]) y
  rw [l,(v i).scale] at g
  exact (mul_eq_zero.mp g).resolve_left (pow_ne_zero _ hj)
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.deck_test
