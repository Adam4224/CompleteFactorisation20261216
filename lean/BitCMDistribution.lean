module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

/-! The distribution identity follows by grouping the lattice sum into cosets.
The cancellation uses only the nonzero scaling factor, so it also holds at poles. -/
noncomputable section
namespace BitCMDistribution
open scoped PeriodPair

private theorem scale (α : ℂ) (ha : α ≠ 0) (w : ℂ) :
    α^2 * (1 / (α*w)^2) = 1 / w^2 := by
  rw [mul_pow,one_div,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 ha),one_mul,one_div]

theorem dist {p : ℕ} [NeZero p] (L : PeriodPair) (α : ℂ) (ha : α ≠ 0)
    (u : Fin p → ℂ)
    (e : (Fin p × L.lattice) ≃ L.lattice)
    (he : ∀ i l, (e (i,l) : ℂ) = α * (l.val - u i)) (z : ℂ) :
    α^2 * ℘[L] (α*z) = ∑ i, (℘[L] (z+u i) - ℘[L] (u i)) := by
  have full := (e.hasSum_iff.mpr (L.hasSum_weierstrassP (α*z))).mul_left (α^2)
  refine (full.prod_fiberwise (g := fun i => ℘[L] (z+u i) - ℘[L] (u i)) ?_).unique
    (hasSum_fintype _)
  intro i
  refine ((L.hasSum_weierstrassP (z+u i)).sub (L.hasSum_weierstrassP (u i))).congr_fun ?_
  intro l
  dsimp only [Function.comp_apply]
  rw [he,← mul_sub α,mul_sub (α^2),scale α ha,scale α ha,
    show z - (l.val - u i) = z + u i - l.val by abel,
    ← neg_sub (u i) l.val,neg_sq,sub_sub_sub_cancel_right]

end BitCMDistribution
#print axioms BitCMDistribution.dist
