module

public import LPPRawDiscriminantMax
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Astra 6.2. Exact numerical estimates used in LPP II Proposition
7.7. All logarithmic cutoffs are derived from rational bounds and
checked by the kernel. -/
noncomputable section
namespace LPPLogConstants
open Real
set_option maxHeartbeats 4000000

private theorem expOne : exp 1<(68/25:ℝ) := exp_one_lt_d9.trans (by norm_num)

private theorem logThree : (109/100:ℝ)<log 3 := by
  apply (lt_log_iff_exp_lt (by norm_num)).mpr
  rw [show (109/100:ℝ)=1+9/100 by norm_num,exp_add]
  calc
    _ ≤ (68/25:ℝ)*(1/(1-9/100)) := mul_le_mul expOne.le
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (exp_pos _).le (by norm_num)
    _ < _ := by norm_num

private theorem logEightNine : (109/50:ℝ)<log (89/10) := by
  apply (lt_log_iff_exp_lt (by norm_num)).mpr
  have q : exp (9/200)≤(1:ℝ)/(1-9/200) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have e : exp (109/50)=(exp 1)^2*(exp (9/200))^4 := by
    rw [show (109/50:ℝ)=(2:ℕ)*1+(4:ℕ)*(9/200) by norm_num,exp_add,exp_nat_mul,exp_nat_mul]
  rw [e]
  calc
    _ ≤ (68/25:ℝ)^2*(1/(1-9/200))^4 :=
      mul_le_mul (pow_le_pow_left₀ (exp_pos _).le expOne.le 2)
        (pow_le_pow_left₀ (exp_pos _).le q 4) (by positivity) (by positivity)
    _ < _ := by norm_num

private theorem logTwelveSeven : log (12/7)<(27/50:ℝ) := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  have h := sum_le_exp_of_nonneg (show (0:ℝ)≤27/50 by norm_num) 5
  apply lt_of_lt_of_le _ h
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem logCutoff {q : ℝ} (big : (8100:ℝ)≤q) : (89/10:ℝ)<log q := by
  apply (lt_log_iff_exp_lt (by linarith)).mpr
  have ee : exp (89/10)*exp (1/10)=exp (9:ℝ) := by
    rw [←exp_add]
    congr 1
    norm_num
  have ep : exp (9:ℝ)=(exp 1)^9 := by
    rw [show (9:ℝ)=(9:ℕ)*1 by norm_num,exp_nat_mul]
  have small : (11/10:ℝ)≤exp (1/10) := by
    have h := add_one_le_exp (1/10:ℝ)
    linarith only [h]
  have mh := mul_le_mul_of_nonneg_left small (exp_pos (89/10)).le
  rw [ee,ep] at mh
  have main := mh.trans (pow_le_pow_left₀ (exp_pos _).le expOne.le 9)
  have less : (68/25:ℝ)^9<(8100:ℝ)*(11/10) := by norm_num
  exact (lt_of_mul_lt_mul_right (main.trans_lt less) (by norm_num)).trans_le big

def conductorCeiling (q : ℝ) : ℝ := 32*(q/3)*Real.sqrt (q/3)

theorem conductorCeiling_big {q : ℝ} (big : (8100:ℝ)≤q) :
    (6000:ℝ)≤conductorCeiling q := by
  have r : 2700≤q/3 := by linarith only [big]
  have h : 50≤Real.sqrt (q/3) := by
    have hh := Real.sqrt_le_sqrt (show (2500:ℝ)≤q/3 by linarith only [r])
    have eq : Real.sqrt (2500:ℝ)=50 := by
      rw [show (2500:ℝ)=(50:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    exact eq ▸ hh
  unfold conductorCeiling
  have b : (32:ℝ)*2700*50≤32*(q/3)*Real.sqrt (q/3) :=
    mul_le_mul (by linarith only [r]) h (by norm_num) (by positivity)
  exact (by norm_num : (6000:ℝ)≤32*2700*50).trans b

theorem normalized_denominator {q : ℝ} (big : (8100:ℝ)≤q) :
    40000*(log (log (max (conductorCeiling q) 6000)))^2 * log (16*q) * log (4*q)≤
      95000*(log q)^2*(log (log q))^2 := by
  let x := log q
  let z := conductorCeiling q
  have q0 : 0<q := by linarith only [big]
  have xb : (89/10:ℝ)<x := logCutoff big
  have x0 : 0<x := by linarith only [xb]
  have xlog : (109/50:ℝ)<log x :=
    logEightNine.trans (log_lt_log (by norm_num) xb)
  have eZ : (6000:ℝ)≤z := conductorCeiling_big big
  have z0 : 0<z := by linarith only [eZ]
  have zlog : 1<log z := by
    apply (lt_log_iff_exp_lt z0).mpr
    exact expOne.trans_le (by linarith only [eZ])
  have l2 : log (2:ℝ)<(7/10:ℝ) := log_two_lt_d9.trans (by norm_num)
  have l3 : (109/100:ℝ)<log 3 := logThree
  have zFormula : log z=5*log 2+(3/2:ℝ)*(x-log 3) := by
    dsimp only [z]
    rw [conductorCeiling,log_mul (mul_ne_zero (by norm_num) (div_ne_zero q0.ne' (by norm_num)))
      (Real.sqrt_pos.mpr (by positivity)).ne',log_mul (by norm_num) (div_ne_zero q0.ne' (by norm_num)),
      log_sqrt (by positivity),log_div q0.ne' (by norm_num)]
    rw [show (32:ℝ)=(2:ℝ)^5 by norm_num,log_pow]
    norm_num [x]
    ring
  have zUpper : log z≤(12/7:ℝ)*x := by rw [zFormula]; linarith only [l2,l3,xb]
  have zz : log (log z)≤(136/109:ℝ)*log x := by
    have main := log_le_log (by linarith only [zlog]) zUpper
    rw [log_mul (by norm_num) x0.ne'] at main
    linarith only [main,logTwelveSeven,xlog]
  have zz0 : 0≤log (log z) := log_nonneg zlog.le
  have zz2 : (log (log z))^2≤((136/109:ℝ)*log x)^2 :=
    pow_le_pow_left₀ zz0 zz 2
  have l4 : log (4*q)≤(103/89:ℝ)*x := by
    rw [log_mul (by norm_num) q0.ne',show (4:ℝ)=(2:ℝ)^2 by norm_num,log_pow]
    norm_num
    change 2*log 2+x≤_
    linarith only [l2,xb]
  have l16 : log (16*q)≤(117/89:ℝ)*x := by
    rw [log_mul (by norm_num) q0.ne',show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow]
    norm_num
    change 4*log 2+x≤_
    linarith only [l2,xb]
  have h4 : 0≤log (4*q) := log_nonneg (by linarith only [big])
  have h16 : 0≤log (16*q) := log_nonneg (by linarith only [big])
  rw [show max (conductorCeiling q) 6000=z from max_eq_left eZ]
  have joined : 40000*(log (log z))^2 * log (16*q) * log (4*q)≤
      40000*((136/109:ℝ)*log x)^2*((117/89:ℝ)*x)*((103/89:ℝ)*x) :=
    mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left zz2 (by norm_num))
      l16 h16 (by positivity)) l4 h4 (by positivity)
  refine joined.trans ?_
  change _ ≤ 95000*x^2*(log x)^2
  have coeff : (40000:ℝ)*(136/109)^2*(117/89)*(103/89)≤95000 := by norm_num
  have mul := mul_le_mul_of_nonneg_right coeff (show 0≤x^2*(log x)^2 by positivity)
  convert mul using 1 <;> ring

end LPPLogConstants

set_option linter.hashCommand false in
#print axioms LPPLogConstants.normalized_denominator
