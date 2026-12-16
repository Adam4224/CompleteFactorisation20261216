module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Explicit bound on the rational zeta pole factor, from the
integral test with the first two positive terms retained. -/
namespace BitGenusRationalPole

theorem bound {s Z : ℝ} (left : 1 < s) (right : s ≤ 3)
    (tail : Z ≤ 1 + (2:ℝ)^(-s) + (2:ℝ)^(1-s)/(s-1)) :
    (s-1)*Z ≤ 1+(5/6)*(s-1) := by
  let t := s-1
  have pos : 0 < t := sub_pos.mpr left
  have ht : t ≤ 2 := by dsimp [t]; linarith
  have p : 0 < (2:ℝ)^t := Real.rpow_pos_of_pos (by norm_num) _
  have log2 : (2/3:ℝ) ≤ Real.log 2 :=
    (by norm_num : (2/3:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have power : 1+2*t/3+(2*t/3)^2/2 ≤ (2:ℝ)^t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    exact (Real.quadratic_le_exp_of_nonneg (by positivity)).trans
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right log2 pos.le]))
  have remainder : 1+t/2 ≤ (1-t/6)*(2:ℝ)^t := by
    have d := mul_nonneg (sq_nonneg t) (show 0≤3-t by linarith)
    have expand : 1+t/2 ≤ (1-t/6)*(1+2*t/3+(2*t/3)^2/2) := by
      calc
        _ ≤ 1+t/2+t^2*(3-t)/27 := le_add_of_nonneg_right (div_nonneg d (by norm_num))
        _ = _ := by ring
    exact expand.trans (mul_le_mul_of_nonneg_left power (by linarith))
  have a : (2:ℝ)^(-s) = ((2:ℝ)^t)⁻¹/2 := by
    rw [show -s = -t + (-1) by dsimp [t]; ring, Real.rpow_add (by norm_num : (0:ℝ)<2),
        Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    norm_num
    ring
  have b : (2:ℝ)^(1-s) = ((2:ℝ)^t)⁻¹ := by
    rw [show 1-s = -t by dsimp [t]; ring, Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  rw [a,b] at tail
  change Z ≤ 1+_+_/t at tail
  change t*Z ≤ 1+(5/6)*t
  calc
    _ ≤ t*(1+((2:ℝ)^t)⁻¹/2+((2:ℝ)^t)⁻¹/t) := mul_le_mul_of_nonneg_left tail pos.le
    _ = t+(1+t/2)/(2:ℝ)^t := by field_simp [p.ne',pos.ne']; ring
    _ ≤ t+(1-t/6) := add_le_add_right ((div_le_iff₀ p).mpr remainder) t
    _ = _ := by ring

end BitGenusRationalPole
set_option linter.hashCommand false in
#print axioms BitGenusRationalPole.bound
