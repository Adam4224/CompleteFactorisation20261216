module

public import PrintedSmallFactorPreliminary
public import Mathlib.Data.Nat.Size
public import LateMainSourceGateCost
public import MainPrivateEntropyCost
import all LateMainSourceGateCost
import all MainPrivateEntropyCost

@[expose] public section

/-! Sharp logarithmic costs for the exact preliminary cutoff and confidence
of the printed caller. These count candidate stages and random bits. -/
noncomputable section
namespace PrintedSmallFactorCost

open PrintedSmallFactorPreliminary Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop)
open MainPrivateEntropyLimit (topRate topCutoff)
open GuardedCantorRecognition (cutoffBits cutoffBitsExact)
open private logWork from LateMainSourceGateCost
open private normalizedSize from MainPrivateEntropyCost
open scoped Topology

set_option maxHeartbeats 2400000

private theorem bitScale :
    Tendsto (fun N => ((cutoff N).size:ℝ)/workScale N) atTop (𝓝 topRate) := by
  have small : Tendsto (fun N => (workScale N)⁻¹) atTop (𝓝 0) :=
    workTop.inv_tendsto_atTop.congr (fun N => by rw [Pi.inv_apply])
  have h := topCutoff.add small
  rw [add_zero] at h
  apply h.congr
  intro N
  rw [cutoff,Nat.size_pow,Nat.cast_add,Nat.cast_one,add_div,one_div]

private theorem logWorkScale :
    Tendsto (fun N => log (workScale N)/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have small := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lamTop
  have h := (tendsto_const_nhds (x := (2/3:ℝ))).add (small.const_mul (1/3:ℝ))
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [geometry,eventually_gt_atTop (1:ℕ)] with N g n
  have lp : 0<lam N := zero_lt_one.trans_le g.2.1
  rw [logWork (zero_lt_one.trans_le g.1) lp n,add_div,mul_div_assoc,mul_div_assoc,div_self lp.ne',mul_one]
  rfl

private theorem logBitScale :
    Tendsto (fun N => log ((cutoff N).size:ℝ)/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have rate : 0<topRate := by unfold topRate; positivity
  have logRatio : Tendsto (fun N => log (((cutoff N).size:ℝ)/workScale N)) atTop (𝓝 (log topRate)) :=
    (continuousAt_log rate.ne').tendsto.comp bitScale
  have tiny := logRatio.mul lamTop.inv_tendsto_atTop
  rw [mul_zero] at tiny
  have h := tiny.add logWorkScale
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [workTop.eventually_gt_atTop 0] with N wp
  have sp : 0<((cutoff N).size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr (by unfold cutoff; positivity))
  rw [log_div sp.ne' wp.ne']
  change (log ((cutoff N).size:ℝ)-log (workScale N))*(lam N)⁻¹+log (workScale N)/lam N=_
  ring

private theorem secondBitScale :
    Tendsto (fun N => ((cutoff N).size.size:ℝ)*log 2/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have h := (InputDegreeScale.firstBits.comp (InputDegreeScale.sizeTop.comp cutoffTop)).mul logBitScale
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [(InputDegreeScale.sizeTop.comp cutoffTop).eventually_gt_atTop 1,
    lamTop.eventually_gt_atTop 0] with N large lpos
  have lp : log ((cutoff N).size:ℝ)≠0 := (log_pos (Nat.one_lt_cast.mpr large)).ne'
  change (_ / log ((cutoff N).size:ℝ))*(log ((cutoff N).size:ℝ)/lam N)=_
  field_simp [lp,lpos.ne']
  rfl

private def rootBudget (N : ℕ) : ℝ :=
  sqrt (((cutoff N).size:ℝ)*((cutoff N).size.size:ℝ))*log 2

private theorem rootBudgetLimit :
    Tendsto (fun N => rootBudget N/H N) atTop (𝓝 (sqrt (500/1077:ℝ))) := by
  have first := bitScale.mul_const (log 2)
  have coeff : topRate*log 2=(250/359:ℝ) := by
    unfold topRate
    field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne'] <;> ring
  rw [coeff] at first
  have h := (first.mul secondBitScale).sqrt
  rw [show (250/359:ℝ)*(2/3)=500/1077 by norm_num] at h
  apply h.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
  have id : workScale N*lam N=(H N)^2 := by
    change (rootScale N*(rootScale N*lam N))*lam N=(rootScale N*lam N)^2
    ring
  have l2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  change sqrt (((((cutoff N).size:ℝ)/workScale N)*log 2)*
    (((cutoff N).size.size:ℝ)*log 2/lam N))=rootBudget N/H N
  rw [div_mul_eq_mul_div,div_mul_div_comm,id,sqrt_div (by positivity),sqrt_sq hp.le]
  unfold rootBudget
  congr 1
  rw [show ((cutoff N).size:ℝ)*log 2*(((cutoff N).size.size:ℝ)*log 2)=
    (((cutoff N).size:ℝ)*((cutoff N).size.size:ℝ))*(log 2)^2 by ring,
    sqrt_mul (by positivity),sqrt_sq l2]

theorem cutoffLimit :
    Tendsto (fun N => (cutoffBits (cutoff N):ℝ)*log 2/H N) atTop (𝓝 (sqrt (500/1077:ℝ))) := by
  have rounding : Tendsto (fun N => log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have upper := rootBudgetLimit.add rounding
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' rootBudgetLimit upper
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    have l2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
    unfold rootBudget
    rw [cutoffBitsExact,Nat.cast_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.le_ceil _) l2) hp.le
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    have l2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
    unfold rootBudget
    rw [cutoffBitsExact,Nat.cast_mul,←add_div,←add_one_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (sqrt_nonneg _)).le l2) hp.le

private theorem scaledCeiling (j : ℕ) :
    Tendsto (fun N => (SmallPart.ceilDiv (j*cutoffBits (cutoff N)) 1000:ℝ)*log 2/H N)
      atTop (𝓝 ((j:ℝ)/1000*sqrt (500/1077:ℝ))) := by
  have rounding : Tendsto (fun N => log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have lower := cutoffLimit.const_mul ((j:ℝ)/1000)
  have upper := lower.add rounding
  rw [add_zero] at upper
  have bounds (k : ℕ) :
      (j:ℝ)*k/1000≤(SmallPart.ceilDiv (j*k) 1000:ℝ) ∧
      (SmallPart.ceilDiv (j*k) 1000:ℝ)≤(j:ℝ)*k/1000+1 := by
    have natBounds (a : ℕ) : a≤1000*SmallPart.ceilDiv a 1000 ∧ 1000*SmallPart.ceilDiv a 1000≤a+1000 := by
      unfold SmallPart.ceilDiv
      omega
    have hn := natBounds (j*k)
    have lo : (j:ℝ)*k≤(1000:ℝ)*(SmallPart.ceilDiv (j*k) 1000:ℝ) := by exact_mod_cast hn.1
    have hi : (1000:ℝ)*(SmallPart.ceilDiv (j*k) 1000:ℝ)≤(j:ℝ)*k+1000 := by exact_mod_cast hn.2
    constructor <;> linarith only [lo,hi]
  have l2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    calc
      _ = ((j:ℝ)*cutoffBits (cutoff N)/1000*log 2)/H N := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bounds _).1 l2) hp.le
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (bounds (cutoffBits (cutoff N))).2 l2) hp.le
    exact h.trans_eq (by ring)

private theorem logConst (c : ℝ) :
    Tendsto (fun N => log c/H N) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log c)

theorem stageLimit :
    Tendsto (fun N => log (stageUnits N:ℝ)/H N) atTop (𝓝 ((2001/1000:ℝ)*sqrt (500/1077:ℝ))) := by
  have h := (scaledCeiling 2001).add ((logConst 2).add (normalizedSize.const_mul 2))
  simp only [Nat.cast_ofNat,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N np
  have b : (N.size:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.size_pos.mpr np).ne'
  rw [stage_units]
  push_cast
  rw [log_mul (mul_ne_zero (by norm_num) b) (mul_ne_zero (by positivity) b),
    log_mul (by norm_num) b,log_mul (by positivity) b, log_pow]
  ring

theorem wordLimit :
    Tendsto (fun N => log (wordBits N:ℝ)/H N) atTop (𝓝 ((1001/1000:ℝ)*sqrt (500/1077:ℝ))) := by
  have h := (scaledCeiling 1001).add ((logConst 16).add (normalizedSize.const_mul 3))
  simp only [Nat.cast_ofNat,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N np
  have b : (N.size:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.size_pos.mpr np).ne'
  rw [word_length,trial_count]
  push_cast
  rw [log_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ b)) (mul_ne_zero (by positivity) b),
    log_mul (by norm_num) (pow_ne_zero _ b),log_mul (by positivity) b,log_pow,log_pow]
  ring

end PrintedSmallFactorCost
set_option linter.hashCommand false in
#print axioms PrintedSmallFactorCost.stageLimit
set_option linter.hashCommand false in
#print axioms PrintedSmallFactorCost.wordLimit
