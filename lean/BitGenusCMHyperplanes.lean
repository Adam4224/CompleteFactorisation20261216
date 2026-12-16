module

public import BitGenusCMIrrelevant

@[expose] public section

/-! Taking homogeneous components in the ideal of two disjoint hyperplanes. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}

open Polynomial
namespace HomRing

variable [AddCommGroup G] {D : Model W} {F H : (I → K) → K}


theorem split [IsAlgClosed K] (finiteW : FiniteCoords W) (u : Form 1 F) (v : Form 1 H)
    (miss : ∀ x : D.Carrier, F (D.vec x) = 0 → H (D.vec x) ≠ 0) :
    ∃ n, ∀ m, n ≤ m → ∀ f, Rep W (m+1) f →
      ∃ a b, Rep W m a ∧ Rep W m b ∧ ∀ x, f x = a x * F (W x) + b x * H (W x) := by
  obtain ⟨n,r⟩ := high finiteW u v miss
  refine ⟨n,fun m e f hf => ?_⟩
  obtain ⟨P,p,t⟩ := hf
  obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp (r _ (by omega : n ≤ m+1) _ p)
  refine ⟨_,_,coeff_rep a m,coeff_rep b m,fun x => ?_⟩
  have g : a.val x * (C (F (W x)) * X^1) + b.val x * (C (H (W x)) * X^1) =
      C (P (W x)) * X^(m+1) := congrFun (congrArg Subtype.val h) x
  have k := congrArg (fun q : K[X] => q.coeff (m+1)) g
  simp only [pow_one,← mul_assoc,coeff_add,coeff_mul_X,coeff_mul_C,coeff_C_mul,
    coeff_X_pow_self,mul_one] at k
  exact (t x).trans k.symm
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.split
