module

public import BitGenusCMRectEvaluation

@[expose] public section

/-! A missing bidegree monomial provides a pair of linear factors generating the rectangle. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rect
variable {X K : Type} [Field K] (r s : X → K) {n m i j : ℕ}


theorem split [Infinite K] (low : h r s (n+1) (m+1) < (n+2)*(m+2)) :
    ∃ a b, B r s (n+1) (m+1) ≤ joint r s n m a b := by
  by_contra! miss
  have nz (a b : K) : (joint r s n m a b).mkQ 1 ≠ 0 := by
    intro e
    apply miss a b
    apply le
    intro i hi j hj
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (joint r s n m a b).mkQ _ = _
    rw [evaluation r s a b hi hj,e,smul_zero]
  let Y := Fin (n+2) × Fin (m+2)
  let T (y : Y) : B r s (n+1) (m+1) :=
    ⟨_,mon r s (Nat.le_of_lt_succ y.1.isLt) (Nat.le_of_lt_succ y.2.isLt)⟩
  have l : LinearIndependent K T := by
    rw [Fintype.linearIndependent_iff]
    intro c e y
    have f (a b : K) : ∑ i : Fin (n+2), (∑ j : Fin (m+2), c (i,j)*b^j.val)*a^i.val = 0 := by
      have t := congrArg ((joint r s n m a b).mkQ.comp (B r s (n+1) (m+1)).subtype) e
      simp only [map_sum,map_zero,map_smul,LinearMap.comp_apply,Submodule.subtype_apply,T] at t
      simp_rw [fun (i : Y) => evaluation (n := n) (m := m) r s a b
        (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ i.2.isLt),smul_smul] at t
      rw [← Finset.sum_smul,smul_eq_zero] at t
      simpa only [Y,Fintype.sum_prod_type,Finset.sum_mul,mul_assoc,mul_comm (b^_)] using t.resolve_right (nz a b)
    let z (k) := (Fin.valEmbedding (n := k)).trans (Infinite.natEmbedding K)
    exact vand (z (m+2)) (z _).injective (fun j => c (y.1,j))
      (fun j => vand (z (n+2)) (z _).injective _ (fun i => f (z _ i) (z _ j)) y.1) y.2
  have t := l.fintype_card_le_finrank
  simp only [Y,Fintype.card_prod,Fintype.card_fin] at t
  exact low.not_ge t
end Rect
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Rect.split
