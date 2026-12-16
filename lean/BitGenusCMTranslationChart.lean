module

public import BitGenusCMIntersectionBound

@[expose] public section

/-! A quadratic column representing a translate, with arbitrary linear form in the complementary coordinate. -/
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


theorem param_ne {x : G} (h : Form d F) :
    F (D.vec (D.param x)) ≠ 0 ↔ F (W x) ≠ 0 := by
  obtain ⟨a,ha,t⟩ := D.param_vec x
  rw [t,h.scale,mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero _ ha)

theorem avoid_many [Infinite K] (D : Model W) (x : Z → G) :
    ∃ H, Form 1 H ∧ ∀ i, H (W (x i)) ≠ 0 := by
  obtain ⟨H,h,v⟩ := avoid (D := D) (Finset.univ.image fun i => D.param (x i))
  exact ⟨_,h,fun i => (param_ne (D := D) h).mp
    (v _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

theorem column (r : D.Regular) (t : G) (h : Form 1 H) :
    ∃ A : (I → K) → I → K, (∀ i, Form 2 (fun X => A X i)) ∧
      (∀ x, A (W x) = H (W (x-t)) • W (x+t)) ∧
      ∀ x, ∃ c : K, A (D.vec x) = c • D.vec (x+D.param t) := by
  choose A hA e using fun i =>
    Rep.paired (A := fun x => W (x+t)) (B := fun x => W (x-t)) (r.pair t) (Form.coord i) h
  let B := fun X i => A i X
  have g (x) : B (W x) = H (W (x-t)) • W (x+t) := by
    funext i
    exact (e i x).symm.trans (mul_comm _ _)
  refine ⟨B,hA,g,fun x => ?_⟩
  obtain ⟨j,b,_,v⟩ := D.sum_vec x (D.param t)
  obtain ⟨u,_,p⟩ := D.param_vec t
  have cross : Cross (D.col j (D.vec x) (D.vec (D.param t))) (B (D.vec x)) := by
    refine (D.vcone x).cross (D.poly Map.id (Map.const _) j)
      (show Map B from fun i => (hA i).poly) fun a y => ?_
    obtain ⟨c,w⟩ := D.law j a u y t
    have m : B (a • W y) = a^2 • B (W y) := funext fun i => (hA i).scale a _
    rw [p,w,m,g,smul_smul]
    exact Cross.scalar _ _ _
  apply Cross.multiple _ (D.vne (x+D.param t))
  rw [v]
  intro i k
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,cross i k]
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.column
