module

public import LPPStarkGeometry
public import LPPPrimeProductSmall
public import Mathlib.Analysis.Real.Pi.Bounds
public import Batteries.Tactic.OpenPrivate
import all LPPPrimeProductSmall

@[expose] public section

/-! Astra 6.2. The exact quartic constant in LPP II Proposition 4.2
implies the decimal coefficient used with the physical field invariants. -/
noncomputable section
namespace BitGenusAnalyticStarkConstants
open LPPActualClassNumber LPPWeilBox LPPActualPicard LPPWeilFieldModel
open LPPQuarticRealSubfield LPPStarkGeometry
open private exp_upper expUpper from LPPPrimeProductSmall
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

theorem rounded :
    4*Real.pi*Real.exp (21/40)*(Real.pi*Real.exp 1/2)*5 ≤ (21.243*4.270*5:ℝ) := by
  have ee : Real.exp (21/40) ≤ (1.69046:ℝ) := by
    have e := exp_upper (21/40) (by norm_num) (by norm_num)
    have q : expUpper (21/40) ≤ (169046/100000:ℚ) := by
      norm_num [expUpper,Finset.sum_range_succ,Nat.factorial]
    have e' : Real.exp (21/40) ≤ (expUpper (21/40):ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using e
    have q' : (expUpper (21/40):ℝ) ≤ ((169046/100000:ℚ):ℝ) := by exact_mod_cast q
    exact e'.trans (q'.trans (by norm_num))
  have p := Real.pi_lt_d6.le
  have one := Real.exp_one_lt_d9.le
  have a : 4*Real.pi*Real.exp (21/40)≤21.243 := (mul_le_mul
    (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ)≤4)) ee (Real.exp_pos _).le
    (by norm_num)).trans (by norm_num)
  have b : Real.pi*Real.exp 1/2≤4.270 := (div_le_div_of_nonneg_right
    (mul_le_mul p one (Real.exp_pos _).le (by norm_num)) (by norm_num : (0:ℝ)≤2)).trans
    (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by norm_num)) (by norm_num)

theorem round_bound {x d r : ℝ} (hx : 0≤x) (hd : 0<d)
    (h : x/((4*Real.pi*Real.exp (21/40)*(Real.pi*Real.exp 1/2)*5)*d)≤r) :
    x/((21.243*4.270*5)*d)≤r := by
  exact (div_le_div_of_nonneg_left hx (by positivity)
    (mul_le_mul_of_nonneg_right rounded hd.le)).trans h
end BitGenusAnalyticStarkConstants
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkConstants.round_bound
