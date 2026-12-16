module

public import BitGenusCMTranslationChart

@[expose] public section

/-! Choosing shifts simultaneously away from a theta hyperplane and its doubling pullback. -/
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


omit [AddCommGroup G] in
theorem Domain.inter {d e : ℕ} {P Q : (I → K) → K} (r : Domain W)
    (p : Form d P) (q : Form e Q) {x y} (a : P (W x) ≠ 0) (b : Q (W y) ≠ 0) :
    ∃ z, P (W z) * Q (W z) ≠ 0 := by
  by_contra! h
  exact (r p q h).elim (fun u => a (u _)) (fun u => b (u _))

theorem generic (r : D.Regular) (h : Form 1 F) {y} (hy : F (W y) ≠ 0) (x : Z → G)
    (twice : ∀ z : G, ∃ a, -(a+a) = z) :
    ∃ a, ∀ i, F (W (x i+a)) ≠ 0 ∧ F (W (x i-(a+a))) ≠ 0 := by
  have open1 (z : G) : ∃ P, Form 2 P ∧ (∃ w, P (W w) ≠ 0) ∧
      ∀ a, P (W a) ≠ 0 → F (W (z+a)) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.ne (y-z-z))
    obtain ⟨P,p,e⟩ := Rep.paired (A := fun a => W (a+z)) (B := fun a => W (a-z))
      (r.pair z) h (Form.coord i)
    dsimp only at e
    refine ⟨_,p,⟨y-z,?_⟩,fun a u => ?_⟩
    · rw [← e,sub_add_cancel]; exact mul_ne_zero hy hi
    · rw [add_comm]
      exact left_ne_zero_of_mul (show F (W (a+z))*W (a-z) i ≠ 0 by rw [e]; exact u)
  have dbl (i) : Rep W 4 (fun x => W (-(x+x)) i) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (D.ne 0)
    have e (k) : Rep W 4 (fun x => W (x+x) k) := by
      refine ⟨_,(r.column (A := id) (B := id) (fun _ => Form.coord _) (fun _ => Form.coord _)
        k j).scalar (W 0 j)⁻¹,fun x => ?_⟩
      simp only [id_eq,r.formula,sub_self]
      rw [mul_comm (W (x+x) k),inv_mul_cancel_left₀ hj]
    have t := Rep.compose (A := fun x => W (x+x)) (r.rev i) e
    have w (z) : D.rev (W z) = W (-z) := by simpa using D.flip 1 z
    simpa only [w,Nat.mul_one] using t
  have m (s : Finset Z) : ∃ n P, Form n P ∧ (∃ w, P (W w) ≠ 0) ∧
      ∀ a, P (W a) ≠ 0 → ∀ i ∈ s, F (W (x i+a)) ≠ 0 ∧ F (W (x i-(a+a))) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,_,.const 1,⟨0,one_ne_zero⟩,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨n,P,p,⟨w,hw⟩,g⟩ := ih
      obtain ⟨Q,q,⟨z,hz⟩,t⟩ := open1 (x i)
      obtain ⟨l,hl⟩ := twice z
      obtain ⟨R,r',e⟩ := Rep.compose (A := fun a => W (-(a+a))) q dbl
      dsimp only at e
      have v : R (W l) ≠ 0 := by rw [← e,hl];exact hz
      obtain ⟨u,hu⟩ := Domain.inter r.dom q r' hz v
      refine ⟨_,_,p.mul (q.mul r'),Domain.inter r.dom p (q.mul r') hw hu,fun a ha j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hs
      · obtain ⟨i,j⟩ := mul_ne_zero_iff.mp (right_ne_zero_of_mul ha)
        exact ⟨t _ i,by rw [sub_eq_add_neg];exact t (-(a+a)) (by rw [e];exact j)⟩
      · exact g a (left_ne_zero_of_mul ha) j hs
  obtain ⟨_,_,_,⟨a,t⟩,u⟩ := m Finset.univ
  exact ⟨a,fun i => u a t i (Finset.mem_univ _)⟩
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.generic
