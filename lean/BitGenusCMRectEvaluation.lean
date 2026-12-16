module

public import BitGenusCMRectangle

@[expose] public section

/-! Testing two shifted coordinates by evaluation in a linear quotient. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}


def joint (n m : ℕ) (a b : K) :=
  ((B r s n (m+1)).map (mul (r - fun _ => a))) ⊔
  ((B r s (n+1) m).map (mul (s - fun _ => b)))

theorem evaluation (a b : K) {i j} (u : i ≤ n+1) (v : j ≤ m+1) :
    (joint r s n m a b).mkQ (r^i*s^j) = (a^i*b^j) • (joint r s n m a b).mkQ 1 := by
  let J := joint r s n m a b
  induction i with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      have g : J.mkQ (r^0*s^(j+1)) = J.mkQ (b • (r^0*s^j)) := by
        apply (Submodule.Quotient.eq J).mpr
        apply (le_sup_right : _ ≤ J)
        refine ⟨_,mon r s (by omega : 0 ≤ n+1) (by omega : j ≤ m),?_⟩
        change (s - fun _ => b)*(r^0*s^j) = _
        rw [sub_mul,mul_left_comm s,← pow_succ'];rfl
      unfold J at g
      rw [g,map_smul,ih (by omega),smul_smul,← mul_assoc]
      simp [pow_succ']
  | succ i ih =>
    have g : J.mkQ (r^(i+1)*s^j) = J.mkQ (a • (r^i*s^j)) := by
      apply (Submodule.Quotient.eq J).mpr
      apply (le_sup_left : _ ≤ J)
      refine ⟨_,mon r s (by omega : i ≤ n) v,?_⟩
      change (r - fun _ => a)*(r^i*s^j) = _
      rw [sub_mul,← mul_assoc,← pow_succ'];rfl
    unfold J at g
    rw [g,map_smul,ih (by omega),smul_smul,← mul_assoc,← pow_succ']

theorem vand {n} (x : Fin n → K) (inj : Function.Injective x)
    (c : Fin n → K) (v : ∀ i, ∑ j, c j * x i ^ j.val = 0) : ∀ i, c i = 0 := by
  have e : (Matrix.vandermonde x).mulVec c = 0 := by
    ext i
    simpa [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,mul_comm] using v i
  rw [Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr inj) e]
  exact fun _ => rfl
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.evaluation
