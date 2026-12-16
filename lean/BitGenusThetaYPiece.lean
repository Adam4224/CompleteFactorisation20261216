module

public import BitGenusThetaYPatch

@[expose] public section

/-! Remove the two surplus copies of the ordinary fibre from the
product of the four secants. -/
noncomputable section
namespace BitGenusThetaSections
open BitGenusGeometricMark Polynomial Module
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500
variable {U k K : Type} [Field k] [Field K]

theorem piece_square {j : k →+* K} {a : Fin 5 → k} {b x : k}
    {d c s t u v L y : K} (nd : d ≠ 0) (nl : L ≠ 0) (ne : x ≠ b)
    (h : y^2 = c * (s * L * j (x - a 0) *
      (t * L * j ((x - a 1)*(x - a 2))) * (u * L * j ((x - a 3)*(x-b))) *
      (v * L * j ((x - a 4)*(x-b))))) :
    (y / (d * L * j (x-b)) ^ 2 * j (x-b)) ^ 2 =
      c * s * t * u * v / d^4 * j ((branchPoly a).eval x) := by
  have nx := (map_ne_zero_iff j j.injective).mpr (sub_ne_zero.mpr ne)
  rw [mul_pow,div_pow,h]
  simp only [branchPoly,eval_mul,eval_sub,eval_X,eval_C,map_mul]
  field_simp

theorem piece_of_quotient {p : ℕ} {x : U → k} {i F : U → U} {j : k →+* K}
    {b : k} {f : k[X]} {q : U → K} (hi : ∀ u, x (i u) = x u)
    (hf : ∀ u, x (F u) - b = (x u - b) ^ p)
    (odd : ∀ u, q (i u) = -q u)
    (power : ∃ c : K, ∀ u, c * q (F u) = q u ^ p)
    (sq : ∃ c : K, c ≠ 0 ∧ ∀ u, x u ≠ b →
      (q u * j (x u - b))^2 = c * j (f.eval (x u))) :
    Nonempty (Piece p x i F j f b) := by
  obtain ⟨c,e⟩ := power
  refine ⟨fun u => q u * j (x u - b),?_,⟨c,?_⟩,sq⟩
  · intro u
    rw [odd,hi,neg_mul]
  intro u
  rw [← mul_assoc,e,hf,map_pow,mul_pow]

end BitGenusThetaSections
set_option linter.hashCommand false in
#print axioms BitGenusThetaSections.piece_square
