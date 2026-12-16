module

public import BitCMWronskian

@[expose] public section

/-! The change of coordinates x = u℘ preserves the degree bounds and
puts the Wronskian identity in short Weierstrass form. -/
noncomputable section
namespace BitCMScaling
open Filter PeriodPair Polynomial
open scoped Topology
set_option maxHeartbeats 1000000

theorem scale (L : PeriodPair) (α u : ℂ) (ha : α ≠ 0) (hu : u ≠ 0) {p : ℕ}
    (P Q : Polynomial ℂ) (hne : Q ≠ 0) (dp : P.natDegree ≤ p) (dq : Q.natDegree < p)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ℘[L] (α*z) * Q.eval (℘[L] z) = P.eval (℘[L] z))
    (hall : ∀ z : ℂ, z ∉ L.lattice → α*z ∉ L.lattice →
      ℘[L] (α*z) * Q.eval (℘[L] z) = P.eval (℘[L] z)) :
    let a := (-L.g₂/4)*u^2
    let b := (-L.g₃/4)*u^3
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ P.natDegree ≤ p ∧ Q.natDegree < p ∧
      (∀ z : ℂ, z ∉ L.lattice → α*z ∉ L.lattice →
        u*℘[L] (α*z) * Q.eval (u*℘[L] z) = P.eval (u*℘[L] z)) ∧
      (derivative P * Q - P * derivative Q)^2 * (X^3 + C a * X + C b) =
        C (α^2) * Q * (P^3 + C a * P * Q^2 + C b * Q^3) := by
  let S : Polynomial ℂ := C u⁻¹ * X
  have deg : S.natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero hu)
  have ev (F : Polynomial ℂ) (x : ℂ) : (F.comp S).eval (u*x) = F.eval x := by
    rw [eval_comp, show S = C u⁻¹ * X from rfl, eval_mul, eval_C, eval_X,
      inv_mul_cancel_left₀ hu]
  refine ⟨C u * P.comp S, Q.comp S, ?_, ?_, ?_, ?_, ?_⟩
  · intro eq
    apply hne
    exact Polynomial.funext fun x => by rw [← ev Q x, eq, eval_zero, eval_zero]
  · rw [natDegree_C_mul hu, natDegree_comp, deg, mul_one]
    exact dp
  · rw [natDegree_comp, deg, mul_one]
    exact dq
  · intro z hz hz'
    rw [eval_mul, eval_C, ev, ev, mul_assoc, hall z hz hz']
  · apply Polynomial.funext
    intro x
    obtain ⟨y, rfl⟩ : ∃ y, x = u*y := ⟨u⁻¹*x, (mul_inv_cancel_left₀ hu x).symm⟩
    have wr := congrArg (Polynomial.eval y) (BitCMWronskian.identity L α ha P Q hne h)
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat] at wr
    have ds : derivative S = C u⁻¹ := derivative_C_mul_X _
    simp only [derivative_C_mul, derivative_comp, ds, eval_mul, eval_sub, eval_add,
      eval_pow, eval_X, eval_C, ev, mul_inv_cancel_left₀ hu]
    rw [show u * P.eval y * (u⁻¹ * (derivative Q).eval y) =
      P.eval y * (derivative Q).eval y by field_simp]
    linear_combination (u^3/4) * wr

end BitCMScaling

set_option linter.hashCommand false in
#print axioms BitCMScaling.scale
