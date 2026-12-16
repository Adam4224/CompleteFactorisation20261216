module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Astra 6.2. Elementary factorial weights for the Chebyshev function.
The two bounds for a central binomial coefficient use exactly the same
prime-power weights and include the integer interval endpoints. -/

noncomputable section
namespace BitGenusAnalyticChebyshev

open Finset
open scoped BigOperators ArithmeticFunction Classical

def psi (m : ℕ) : ℝ := ∑ d ∈ Ioc 0 m, Λ d

def floorSum (n m : ℕ) : ℝ := ∑ d ∈ Ioc 0 m, ((n/d:ℕ):ℝ) * Λ d

private theorem logFactorialAsSum (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ Ioc 0 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Finset.sum_Ioc_succ_top (Nat.zero_le n), ← ih, add_comm]

theorem factorial_floor (n : ℕ) : Real.log (n.factorial : ℝ) = floorSum n n := by
  rw [logFactorialAsSum]
  have each (k : ℕ) (hk : k ∈ Ioc 0 n) :
      Real.log (k:ℝ) = ∑ d ∈ Ioc 0 n, if d ∣ k then Λ d else 0 := by
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
    constructor
    · rintro ⟨dvd, _⟩
      have pos := Nat.pos_of_dvd_of_pos dvd hk.1
      have bound := Nat.le_of_dvd hk.1 dvd
      exact ⟨⟨pos, bound.trans hk.2⟩, dvd⟩
    · exact fun h => ⟨h.2, hk.1.ne'⟩
  rw [Finset.sum_congr rfl each, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

private theorem floorSum_pad {n m : ℕ} (bound : n ≤ m) : floorSum n n = floorSum n m := by
  apply Finset.sum_subset
  · intro d hd
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, (Finset.mem_Ioc.mp hd).2.trans bound⟩
  · intro d hd outside
    have lt : n < d := by
      by_contra! le
      exact outside (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, le⟩)
    rw [Nat.div_eq_of_lt lt, Nat.cast_zero, zero_mul]

def weight (n d : ℕ) : ℝ := ((2*n/d:ℕ):ℝ) - 2*((n/d:ℕ):ℝ)

private theorem weight_bounds {n d : ℕ} (pos : 0 < d) : 0 ≤ weight n d ∧ weight n d ≤ 1 := by
  unfold weight
  rw [two_mul n, Nat.add_div pos]
  split_ifs <;> push_cast <;> constructor <;> linarith

private theorem weight_one {n d : ℕ} (lo : n < d) (hi : d ≤ 2*n) : weight n d = 1 := by
  have pos : 0 < d := by omega
  have q0 := Nat.div_eq_of_lt lo
  have qle : 2*n/d < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have qge : 1 ≤ 2*n/d := (Nat.le_div_iff_mul_le pos).mpr (by simpa only [one_mul] using hi)
  have q1 : 2*n/d = 1 := by omega
  simp [weight, q0, q1]

private theorem binomial_factorial (n : ℕ) :
    Real.log (n.centralBinom : ℝ) =
      Real.log ((2*n).factorial : ℝ) - 2*Real.log (n.factorial : ℝ) := by
  have h : n.centralBinom*n.factorial*n.factorial = (2*n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n=n by omega] at h
    exact h
  have cast := congrArg (fun a : ℕ => (a : ℝ)) h
  push_cast at cast
  have c : (n.centralBinom:ℝ) ≠ 0 := by exact_mod_cast n.centralBinom_ne_zero
  have f : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← cast, Real.log_mul (mul_ne_zero c f) f, Real.log_mul c f]
  ring

theorem binomial_weight (n : ℕ) :
    Real.log (n.centralBinom : ℝ) = ∑ d ∈ Ioc 0 (2*n), weight n d * Λ d := by
  rw [binomial_factorial, factorial_floor, factorial_floor, floorSum_pad (show n ≤ 2*n by omega)]
  simp only [floorSum, weight, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

theorem binomial_bounds (n : ℕ) :
    psi (2*n) - psi n ≤ Real.log (n.centralBinom : ℝ) ∧
      Real.log (n.centralBinom : ℝ) ≤ psi (2*n) := by
  rw [binomial_weight]
  constructor
  · have initial : (Ioc 0 (2*n)).filter (fun d => d ≤ n) = Ioc 0 n := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      omega
    have split := Finset.sum_filter_add_sum_filter_not (Ioc 0 (2*n)) (fun d => d ≤ n) (fun d => Λ d)
    rw [initial] at split
    have band : psi (2*n) - psi n = ∑ d ∈ (Ioc 0 (2*n)).filter (fun d => ¬ d ≤ n), Λ d := by
      unfold psi
      linarith only [split]
    rw [band, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro d hd
    have range := Finset.mem_Ioc.mp hd
    by_cases low : d ≤ n
    · simp only [low, not_true_eq_false, if_false]
      exact mul_nonneg (weight_bounds range.1).1 ArithmeticFunction.vonMangoldt_nonneg
    · simp only [low, not_false_eq_true, if_true, weight_one (Nat.lt_of_not_ge low) range.2, one_mul,
        le_refl]
  · apply Finset.sum_le_sum
    intro d hd
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (weight_bounds (Finset.mem_Ioc.mp hd).1).2 ArithmeticFunction.vonMangoldt_nonneg

end BitGenusAnalyticChebyshev

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticChebyshev.factorial_floor
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticChebyshev.binomial_bounds
