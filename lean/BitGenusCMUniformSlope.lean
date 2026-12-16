module

public import BitGenusCMSubmodular

@[expose] public section

/-! Linear growth in both directions gives a uniform diagonal slope independent of the map degree. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}


theorem uniform [Infinite K] {c d : ℕ}
    (lr : ∀ n m, h r s n m ≤ c*(n+d*m+1))
    (rl : ∀ n m, h r s n m ≤ c*(m+d*n+1)) :
    ∃ b : ℕ, ∀ n, b ≤ n → h r s n n ≤ 2*c*n+b := by
  let N := c+c*d+1
  have sm (i j : ℕ) (a : N ≤ i) (b : N ≤ j) :
      h r s (i+1) (j+1) + h r s i j ≤ h r s i (j+1) + h r s (i+1) j := by
    apply submodular
    apply lt_of_le_of_lt (lr _ _)
    unfold N at a b
    nlinarith [Nat.mul_le_mul_right (j+1) a,Nat.mul_le_mul_right (i+2) b]
  have col (i : ℕ) (a : N ≤ i) (j : ℕ) (b : N ≤ j) :
      h r s (i+1) j + h r s i N ≤ h r s i j + h r s (i+1) N := by
    induction j, b using Nat.le_induction with
    | base => omega
    | succ j b ih => have := sm i j a b; omega
  have both (j : ℕ) (b : N ≤ j) (i : ℕ) (a : N ≤ i) :
      h r s i j ≤ h r s N j + h r s i N := by
    induction i, a using Nat.le_induction with
    | base => omega
    | succ i a ih => have := col i a j b;omega
  refine ⟨N + 2*c*(d*N+1),fun n hn => ?_⟩
  apply (both n (by omega) n (by omega)).trans
  exact (Nat.add_le_add (rl _ _) (lr _ _)).trans (by nlinarith)
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.uniform
