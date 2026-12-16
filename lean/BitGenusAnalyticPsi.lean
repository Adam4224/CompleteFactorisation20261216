module

public import BitGenusAnalyticFractional
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Astra 6.2. A dyadic central-binomial argument gives an explicit
elementary Chebyshev upper bound and the fractional Mangoldt range. -/

noncomputable section
namespace BitGenusAnalyticPsi

open Finset BitGenusAnalyticChebyshev BitGenusAnalyticFractional
open scoped ArithmeticFunction BigOperators Classical

theorem psi_mono : Monotone psi := by
  intro n m order
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd => Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1,(Finset.mem_Ioc.mp hd).2.trans order⟩)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem log_binomial_upper (n : ℕ) :
    Real.log (n.centralBinom:ℝ) ≤ 2*(n:ℝ)*Real.log 2 := by
  have bound : n.centralBinom ≤ 2^(2*n) := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have real : (n.centralBinom:ℝ) ≤ (2:ℝ)^(2*n) := by exact_mod_cast bound
  have z := Real.log_le_log (show 0 < (n.centralBinom:ℝ) by exact_mod_cast n.centralBinom_pos) real
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at z
  exact z

theorem upper (n : ℕ) :
    psi n ≤ 2*(n:ℝ)*Real.log 2 + 6*Real.log n := by
  induction n using Nat.strongRecOn with | ind n ih => ?_
  by_cases small : n ≤ 1
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · simp [psi]
    · simp [psi, Nat.Ioc_succ_singleton, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  let k := (n+1)/2
  have kp : 0 < k := by dsimp [k]; omega
  have kl : k < n := by dsimp [k]; omega
  have kn : n ≤ 2*k := by dsimp [k]; omega
  have nk : 2*k ≤ n+1 := by dsimp [k]; omega
  have ratio : 3*k ≤ 2*n := by dsimp [k]; omega
  have k0 : 0 < (k:ℝ) := by exact_mod_cast kp
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have realRatio : (k:ℝ)/n ≤ 2/3 := by
    apply (div_le_iff₀ n0).mpr
    have r : (3:ℝ)*(k:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast ratio
    linarith only [r]
  have step := Real.log_le_sub_one_of_pos (div_pos k0 n0)
  rw [Real.log_div k0.ne' n0.ne'] at step
  have logBound : (1/3:ℝ) ≤ Real.log n-Real.log k := by linarith only [step,realRatio]
  have increment := (binomial_bounds k).1.trans (log_binomial_upper k)
  have ih' := ih k kl
  have high := psi_mono kn
  have twoPos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have twoBound : Real.log 2 ≤ 1 :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have realNK : (2:ℝ)*k ≤ (n:ℝ)+1 := by exact_mod_cast nk
  have scale := mul_le_mul_of_nonneg_right realNK twoPos
  nlinarith only [ih', high, increment, logBound, twoBound, scale]

theorem fractional_large (n : ℕ) (big : 100000 ≤ n) :
    Real.log n-1 ≤ fractional n ∧ fractional n ≤ Real.log n+1/2 := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have large : (100000:ℝ) ≤ n := by exact_mod_cast big
  obtain ⟨lo,hi⟩ := fractional_bounds n (by omega)
  refine ⟨lo, hi.trans ?_⟩
  have root := Real.sqrt_nonneg (n:ℝ)
  have rootSq := Real.sq_sqrt n0.le
  have root300 : (300:ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by nlinarith only [large])
  have logN : Real.log (n:ℝ) ≤ 2*Real.sqrt (n:ℝ) := by
    have b := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr n0)
    rw [Real.log_sqrt n0.le] at b
    linarith only [b]
  have logTwo : Real.log 2 ≤ (7/10:ℝ) :=
    Real.log_two_lt_d9.le.trans (by norm_num)
  have shape : 1+Real.log n+psi n ≤ (3/2:ℝ)*(n:ℝ) := by
    have ψ := upper n
    have k := mul_le_mul_of_nonneg_right logTwo n0.le
    have range := mul_le_mul_of_nonneg_right root300 root
    nlinarith only [ψ, k, logN, rootSq, range, root300]
  have small := (div_le_iff₀ n0).mpr shape
  linarith only [small]

end BitGenusAnalyticPsi

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticPsi.fractional_large
