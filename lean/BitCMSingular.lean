module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Tactic

@[expose] public section

/-! The squared Hasse coefficient of a singular short cubic with
a nonzero double root forces the small positive trace to be one. -/
noncomputable section
namespace BitCMSingular
open Polynomial
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem translate (F : Polynomial k) (r : k) (deg : F.natDegree < 2*p-1) :
    (F.comp (X+C r)).coeff (p-1) = F.coeff (p-1) := by
  have hp := (Fact.out : p.Prime).pos
  have low (i : ℕ) (hi : i < p-1) : ((X+C r)^i).coeff (p-1) = 0 := by
    rw [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, mul_zero]
  rw [F.as_sum_range_C_mul_X_pow, sum_comp, finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have bound := Finset.mem_range.mp hi
  rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_C_mul_X_pow]
  by_cases eq : p-1 = i
  · subst i
    simp [coeff_X_add_C_pow]
  rw [ite_eq_right eq]
  by_cases lt : i < p-1
  · rw [low i lt, mul_zero]
  have split : i = p+(i-p) := by omega
  have high : ((X+C r)^i).coeff (p-1) = 0 := by
    rw [split, pow_add, add_pow_char, add_mul, coeff_add, coeff_X_pow_mul',
      ite_eq_right (by omega : ¬ p ≤ p-1), ← C_pow, coeff_C_mul,
      low (i-p) (by omega), mul_zero, add_zero]
  rw [high, mul_zero]

private theorem singular_coeff (p9 : 9 < p) (r : k) :
    (((X^3+C (-3*r^2)*X+C (2*r^3))^((p-1)/2) : Polynomial k).coeff (p-1))^2 =
      (3*r)^(p-1) := by
  let F : Polynomial k := X^3+C (-3*r^2)*X+C (2*r^3)
  have d : F.natDegree ≤ 3 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; decide))
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; decide)))
  have dp : (F^((p-1)/2)).natDegree < 2*p-1 := by
    apply lt_of_le_of_lt natDegree_pow_le
    have b := Nat.mul_le_mul_left ((p-1)/2) d
    omega
  have factor : F.comp (X+C r) = X^2 * (X+C (3*r)) := by
    simp only [F, add_comp, pow_comp, X_comp, mul_comp, C_comp]
    simp only [map_mul, map_pow,
      map_neg, map_ofNat]
    ring
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have half : 2*((p-1)/2) = p-1 := by omega
  change ((F^((p-1)/2)).coeff (p-1))^2 = _
  rw [← translate _ r dp, pow_comp, factor, mul_pow, ← pow_mul, half,
    coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero,
    eval_pow, eval_add, eval_X, eval_C, zero_add, ← pow_mul, Nat.mul_comm, half]

theorem trace_one (p9 : 9 < p) (a b c r : k) (t : ℕ) (pos : 0 < t) (small : t^2 < p)
    (cn : c ≠ 0) (ac : a = c^2*a^p) (bc : b = c^3*b^p) (rn : r ≠ 0)
    (aa : a = -3*r^2) (bb : b = 2*r^3)
    (hs : (t:k)^2 = c * (((X^3+C a*X+C b)^((p-1)/2) : Polynomial k).coeff (p-1))^2) :
    t = 1 := by
  have cast (n : ℕ) (lo : 0 < n) (hi : n < p) : (n : k) ≠ 0 := by
    intro e
    exact lo.ne' (CharP.natCast_injOn_Iio k p hi (by change 0 < p; omega)
      (by simpa using e))
  have two : (2:k) ≠ 0 := by exact_mod_cast cast 2 (by decide) (by omega)
  have three : (3:k) ≠ 0 := by exact_mod_cast cast 3 (by decide) (by omega)
  have f2 : (2:k)^p = 2 := by rw [← frobenius_def, map_ofNat]
  have f3 : (3:k)^p = 3 := by rw [← frobenius_def, map_ofNat]
  have fn : (-3:k)^p = -3 := by rw [← frobenius_def, map_neg, map_ofNat]
  subst a b
  rw [mul_pow, fn, pow_right_comm r 2 p] at ac
  rw [mul_pow, f2, pow_right_comm r 3 p] at bc
  have eq2 : r^2 = (c*r^p)^2 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr three)
    rw [ac, mul_pow]
    ring
  have eq3 : r^3 = (c*r^p)^3 := by
    apply mul_left_cancel₀ two
    rw [bc, mul_pow]
    ring
  have fixed : c*r^p = r := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero cn (pow_ne_zero p rn)))
    rw [← pow_succ, ← eq3, ← eq2, ← pow_succ]
  rw [singular_coeff p9] at hs
  have one : (t:k)^2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero three rn)
    rw [hs, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega), mul_pow, f3,
      one_mul, mul_left_comm c, fixed]
  have eq : t^2 = 1 := CharP.natCast_injOn_Iio k p small (by change 1 < p; omega)
    (by simpa only [Nat.cast_pow, Nat.cast_one] using one)
  nlinarith

end BitCMSingular

set_option linter.hashCommand false in
#print axioms BitCMSingular.trace_one
