module

public import SmoothEulerSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.PSeries

@[expose] public section

/-! Astra 6.2. The logarithm of the actual partial Euler product differs
on its upper side from its linear prime sum by an absolute convergent
quadratic remainder, uniform in the character, height and threshold. -/
noncomputable section
namespace EulerLogBound
open Finset Complex CharacterPhases SmoothEulerSeries
open scoped BigOperators Classical

def cap (σ : ℝ) := (2:ℝ)^(-σ)
def remainder (σ : ℝ) := (∑'n : ℕ,(n:ℝ)^(-(2*σ)))/(1-cap σ)

theorem oneFactor {z : ℂ} {r : ℝ} (bound : ‖z‖≤r) (ro : r<1) :
    Real.log ‖(1-z)⁻¹‖≤z.re+‖z‖^2/(1-r) := by
  have small := bound.trans_lt ro
  have rem := Complex.norm_log_one_sub_inv_sub_self_le small
  have real := Complex.re_le_norm (Complex.log (1-z)⁻¹-z)
  rw [Complex.sub_re,Complex.log_re] at real
  have cost : ‖z‖^2*(1-‖z‖)⁻¹≤‖z‖^2/(1-r) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr ro) (sub_le_sub_left bound 1)) (sq_nonneg _)
  have nz := norm_nonneg (Complex.log (1-z)⁻¹-z)
  change _≤‖Complex.log (1-z)⁻¹-z‖ at real
  linarith only [real,rem,cost,nz]

theorem localBound {m : ℕ} (χ : Character m) {s : ℂ} (sp : 0<s.re) {p : ℕ} (pp : p.Prime) :
    ‖coefficient χ s p‖≤(p:ℝ)^(-s.re) ∧ (p:ℝ)^(-s.re)≤cap s.re ∧ cap s.re<1 := by
  refine ⟨?_,Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast pp.two_le) (neg_nonpos.mpr sp.le),?_⟩
  · rw [normCoefficient χ s pp.pos]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (χ.norm_le_one _)
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr sp)

theorem uniform {m : ℕ} (χ : Character m) (y : ℕ) {s : ℂ} (half : 1/2<s.re) :
    Real.log ‖product χ y s‖≤(∑p∈(y+1).primesBelow,coefficient χ s p).re+remainder s.re := by
  let P := (y+1).primesBelow
  have sp : 0<s.re := by linarith only [half]
  have rt : cap s.re<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr sp)
  have loc (p : ℕ) (hp : p∈P) := localBound χ sp (Nat.prime_of_mem_primesBelow hp)
  have ne (p : ℕ) (hp : p∈P) : ‖(1-coefficient χ s p)⁻¹‖≠0 := by
    refine norm_ne_zero_iff.mpr (inv_ne_zero ?_)
    intro e
    have low := (loc p hp).1.trans ((loc p hp).2.1)
    rw [←sub_eq_zero.mp e,norm_one] at low
    exact not_le_of_gt rt low
  rw [product,norm_prod,Real.log_prod ne,Complex.re_sum]
  apply (sum_le_sum (s := P) (fun p hp => oneFactor ((loc p hp).1.trans (loc p hp).2.1) rt)).trans
  rw [sum_add_distrib]
  apply add_le_add_right
  rw [←sum_div,remainder]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr rt).le
  have localSq (p : ℕ) (hp : p∈P) : ‖coefficient χ s p‖^2≤(p:ℝ)^(-(2*s.re)) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (loc p hp).1 2).trans_eq
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1;push_cast;ring
  apply (sum_le_sum localSq).trans
  have summable : Summable (fun n : ℕ => (n:ℝ)^(-(2*s.re))) :=
    Real.summable_nat_rpow.mpr (by linarith only [half])
  exact summable.sum_le_tsum P (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

end EulerLogBound
#print axioms EulerLogBound.uniform
