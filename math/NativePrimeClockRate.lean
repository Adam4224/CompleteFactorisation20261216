module

public import PhysicalRationalPrimeClock
public import InputDegreeScale
public import NativeLiteralPrimeTest

@[expose] public section

/-! Astra 6.2. The fixed deterministic primality price contributes zero
to the exponent normalized by the manuscript's scale H. -/
noncomputable section
namespace NativePrimeClockRate

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open scoped Topology
set_option maxHeartbeats 1000000

theorem log_size_over_time :
    Tendsto (fun N : ℕ => log (N.size:ℝ)/H N) atTop (𝓝 0) := by
  have h := InputDegreeScale.secondLog.mul scaleTop.inv_tendsto_atTop
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with N
  change log (N.size:ℝ)/lam N*(rootScale N)⁻¹=log (N.size:ℝ)/(rootScale N*lam N)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem plus_bit :
    Tendsto (fun N : ℕ=>log ((N.size:ℝ)+1)/H N) atTop (𝓝 0) := by
  have const : Tendsto (fun N : ℕ=>log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have upper := const.add log_size_over_time
  rw [zero_add] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    have nz : (0:ℝ)≤N.size := by positivity
    exact div_nonneg (log_nonneg (by linarith only [nz])) hp.le
  · filter_upwards [timeTop.eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N hp b
    have one : (1:ℝ)≤N.size := by exact_mod_cast b
    have cap : log ((N.size:ℝ)+1)≤log (2*(N.size:ℝ)) :=
      log_le_log (by positivity) (by linarith only [one])
    have sum := div_le_div_of_nonneg_right cap hp.le
    rw [Real.log_mul (by norm_num) (ne_of_gt (zero_lt_one.trans_le one)),add_div] at sum
    exact sum

theorem polynomial (c : ℝ) (cp : 0<c) (e : ℕ) :
    Tendsto (fun N : ℕ => log (c*((N.size:ℝ)+1)^e)/H N) atTop (𝓝 0) := by
  have const : Tendsto (fun N : ℕ => log c/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log c)
  have join := const.add (plus_bit.const_mul (e:ℝ))
  rw [mul_zero,add_zero] at join
  apply join.congr
  intro N
  rw [Real.log_mul cp.ne' (pow_ne_zero _ (by positivity)),Real.log_pow,add_div,mul_div_assoc]

def envelope (C : ℕ) : ℕ := 128*(C+1)*(8+C.size)^2

theorem rational_cost (C : ℕ) :
    Tendsto (fun N : ℕ=>log ((envelope C:ℝ)*((N.size:ℝ)+1)^12)/H N) atTop (𝓝 0) :=
  polynomial _ (by unfold envelope;positivity) 12

theorem per_prime (C : ℕ) :
    Tendsto (fun n : ℕ=>log ((envelope C:ℝ)*((n.size:ℝ)+1)^8)/H n) atTop (𝓝 0) :=
  polynomial _ (by unfold envelope;positivity) 8

end NativePrimeClockRate
