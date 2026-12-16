module

public import BitGenusAnalyticChebyshev

@[expose] public section

/-! Astra 6.2. Checked elementary bounds for the fractional
von Mangoldt sum from the factorial identity. -/

noncomputable section
namespace BitGenusAnalyticFractional

open Finset BitGenusAnalyticChebyshev
open scoped BigOperators ArithmeticFunction Classical

def fractional (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, Λ d / (d:ℝ)

theorem factorial_comparison (n : ℕ) :
    Real.log (n.factorial:ℝ) ≤ (n:ℝ)*fractional n ∧
      (n:ℝ)*fractional n ≤ Real.log (n.factorial:ℝ)+psi n := by
  rw [factorial_floor]
  simp only [fractional, floorSum, psi, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    have d0 : (0:ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
    have lo : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
      apply (le_div_iff₀ d0).mpr
      exact_mod_cast Nat.div_mul_le_self n d
    have h := mul_le_mul_of_nonneg_right lo (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    convert h using 1
    ring
  · apply Finset.sum_le_sum
    intro d hd
    have dp := (Finset.mem_Ioc.mp hd).1
    have d0 : (0:ℝ) < d := by exact_mod_cast dp
    have hi : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ d0).mpr
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ n dp).le
    have h := mul_le_mul_of_nonneg_right hi (ArithmeticFunction.vonMangoldt_nonneg (n:=d))
    convert h using 1 <;> ring

private theorem log_step {t : ℝ} (pos : 0 < t) :
    1/(t+1) ≤ Real.log (t+1)-Real.log t ∧ Real.log (t+1)-Real.log t ≤ 1/t := by
  have next : 0 < t+1 := by linarith
  have lower := Real.log_le_sub_one_of_pos (div_pos pos next)
  have upper := Real.log_le_sub_one_of_pos (div_pos next pos)
  rw [Real.log_div pos.ne' next.ne'] at lower
  rw [Real.log_div next.ne' pos.ne'] at upper
  have key1 : t/(t+1)-1 = -(1/(t+1)) := by field_simp [next.ne'] <;> ring
  have key2 : (t+1)/t-1 = 1/t := by field_simp [pos.ne'] <;> ring
  rw [key1] at lower
  rw [key2] at upper
  exact ⟨by linarith only [lower], upper⟩

theorem factorial_bounds (n : ℕ) (pos : 0 < n) :
    (n:ℝ)*Real.log n-n+1 ≤ Real.log (n.factorial:ℝ) ∧
      Real.log (n.factorial:ℝ) ≤ (n:ℝ)*Real.log n-n+1+Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases zero : n = 0
    · subst n
      norm_num
    have np : 0 < n := Nat.pos_of_ne_zero zero
    obtain ⟨lo,hi⟩ := ih np
    have rpos : (0:ℝ) < n := by exact_mod_cast np
    have next : (0:ℝ) < (n:ℝ)+1 := by linarith
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul next.ne' (by positivity)]
    have upper := mul_le_mul_of_nonneg_left (log_step rpos).2 rpos.le
    have lower := mul_le_mul_of_nonneg_left (log_step rpos).1 next.le
    rw [mul_one_div_cancel rpos.ne'] at upper
    rw [mul_one_div_cancel next.ne'] at lower
    constructor <;> nlinarith only [lo,hi,upper,lower]

theorem fractional_bounds (n : ℕ) (hp : 0 < n) :
    Real.log n-1 ≤ fractional n ∧
      fractional n ≤ Real.log n-1+(1+Real.log n+psi n)/(n:ℝ) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hp
  obtain ⟨lo, hi⟩ := factorial_bounds n hp
  obtain ⟨compLo, compHi⟩ := factorial_comparison n
  constructor
  · apply le_of_mul_le_mul_left _ n0
    nlinarith only [lo,compLo]
  · apply le_of_mul_le_mul_left _ n0
    rw [mul_add, mul_div_cancel₀ _ n0.ne']
    nlinarith only [hi,compHi]

end BitGenusAnalyticFractional

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticFractional.fractional_bounds
