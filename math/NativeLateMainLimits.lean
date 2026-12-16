module

public import NativeLateMainGeometry
public import Mathlib.Data.Nat.Size
public import MainPrivateEntropyLimit

@[expose] public section

/-! Astra 6.2. The exact rounded late main schedule has the same high-box
limiting ratios. The strictly positive reserve belongs to the chosen
index before the input tends to infinity. -/
noncomputable section
namespace NativeLateMainLimits

open Filter Real IntegerInputScales FifthWindowCase
open NativeLateMainSchedule NativeLateMainGeometry
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop)
open MainRoutedSchedule (route)
open FifthHighBoxes (E)
open scoped Topology
set_option maxRecDepth 13000
set_option maxHeartbeats 7100000

theorem top : Tendsto (fun N : ℕ=>E (topBits N)/workScale N) atTop (𝓝 (250/359:ℝ)) := by
  have t := MainPrivateEntropyLimit.topCutoff.mul_const (log 2)
  have p := log_pos (by norm_num : (1:ℝ)<2)
  convert t using 1
  · ext N
    unfold E
    ring
  · congr 1
    unfold MainPrivateEntropyLimit.topRate
    field_simp [p.ne']
    ring

private theorem timeToWork :
    Tendsto (fun N : ℕ=>H N/workScale N) atTop (𝓝 (0:ℝ)) := by
  apply scaleTop.inv_tendsto_atTop.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0] with N h a
  change (rootScale N)⁻¹=H N/(rootScale N*H N)
  field_simp [h.ne',a.ne']

theorem timeBitsToWork : Tendsto (fun N : ℕ=>E (timeBits N)/workScale N) atTop (𝓝 (0:ℝ)) := by
  have h := ((ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.mul timeToWork)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
  simp only [E,timeBits,mainDegree,Nat.cast_mul]
  calc
    _ = ((ActualFieldDegree.degree (83/100) N:ℝ)*(N.size.size:ℝ)*log 2)*(H N/H N)/workScale N := by ring
    _ = _ := by rw [div_self hp.ne',mul_one]

theorem baseToWork {k : ℕ} (late : 15≤k) :
    Tendsto (fun N : ℕ=>E (NativeLateMainSchedule.baseBits k N)/workScale N) atTop (𝓝 (0:ℝ)) := by
  have al : 0<A k := (by norm_num : (0:ℝ)<96149971/100000000).trans_le (tightBase late).1
  have h := (AuxiliaryPrintedScales.alphabetScale (83/100) (A k) (by norm_num) al).mul timeToWork
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
  simp only [AuxiliaryPrintedScales.alphabet,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  change ((NativeLateMainSchedule.baseBits k N:ℝ)*log 2/H N)*(H N/workScale N)=_
  unfold E
  calc
    _ = ((NativeLateMainSchedule.baseBits k N:ℝ)*log 2)*(H N/H N)/workScale N := by ring
    _ = _ := by rw [div_self hp.ne',mul_one]

theorem nextBound {k N e : ℕ} (late : 15≤k) (tp : 1≤timeBits N) :
    MainRoutedSchedule.slope*(e:ℝ)≤step k N e (61/50) ∧
    (step k N e (61/50):ℝ)≤MainRoutedSchedule.slope*e+5*timeBits N := by
  have I := interiorRange late
  have t0 : (0:ℝ)≤timeBits N := Nat.cast_nonneg _
  have b0 : (0:ℝ)≤NativeLateMainSchedule.baseBits k N := Nat.cast_nonneg _
  have e0 : (0:ℝ)≤e := Nat.cast_nonneg _
  have i0 := mul_nonneg I.1 t0
  have iU := mul_le_mul_of_nonneg_right I.2 t0
  have bt := (baseRange late tp).2
  have tp : (1:ℝ)≤timeBits N := by exact_mod_cast tp
  let z := proposal k N e (61/50)
  have lo : MainRoutedSchedule.slope*(e:ℝ)≤z := by
    dsimp only [z,proposal,MainRoutedSchedule.slope];linarith only [i0,b0]
  have hi : z≤MainRoutedSchedule.slope*(e:ℝ)+4*timeBits N := by
    dsimp only [z,proposal,MainRoutedSchedule.slope];linarith only [iU,bt,t0]
  have sp : 0≤MainRoutedSchedule.slope*(e:ℝ) := mul_nonneg (by norm_num [MainRoutedSchedule.slope]) e0
  have z0 : 0≤z := sp.trans lo
  change _≤((max (NativeLateMainSchedule.baseBits k N) ⌈z⌉₊:ℕ):ℝ) ∧
    ((max (NativeLateMainSchedule.baseBits k N) ⌈z⌉₊:ℕ):ℝ)≤_
  constructor
  · exact lo.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  · rw [Nat.cast_max,max_le_iff]
    exact ⟨by linarith only [bt,sp,t0],by linarith only [hi,(Nat.ceil_lt_add_one z0).le,tp]⟩

theorem highLimit {k : ℕ} (late : 15≤k) (i : ℕ) :
    Tendsto (fun N : ℕ=>E (highBits k N i)/workScale N) atTop
      (𝓝 (MainRoutedSchedule.slope^i*(250/359:ℝ))) := by
  induction i with
  | zero => simpa only [highBits,pow_zero,one_mul] using top
  | succ i ih =>
    have left := ih.const_mul MainRoutedSchedule.slope
    have right := left.add (timeBitsToWork.const_mul 5)
    rw [mul_zero,add_zero] at right
    rw [pow_succ',mul_assoc]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
    · filter_upwards [workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N wp np
      have tp : 1≤timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
        (Nat.size_pos.mpr (Nat.size_pos.mpr np))
      have b := nextBound (e:=highBits k N i) late tp
      have f := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b.1 (log_nonneg (by norm_num : (1:ℝ)≤2))) wp.le
      simpa only [highBits,E,mul_assoc,mul_div_assoc] using f
    · filter_upwards [workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N wp np
      have tp : 1≤timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
        (Nat.size_pos.mpr (Nat.size_pos.mpr np))
      have b := nextBound (e:=highBits k N i) late tp
      have f := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b.2 (log_nonneg (by norm_num : (1:ℝ)≤2))) wp.le
      simpa only [highBits,E,add_mul,add_div,mul_assoc,mul_div_assoc] using f

theorem actualLevel {k : ℕ} (late : 15≤k) {i : ℕ} (bound : i≤5) :
    Tendsto (fun N : ℕ=>E (levelBits k N i)/workScale N) atTop
      (𝓝 (MainRoutedSchedule.slope^i*(250/359:ℝ))) := by
  apply (highLimit late i).congr'
  filter_upwards [agreeHigh late] with N eq
  rw [eq i bound]

theorem levelRatio {k : ℕ} (late : 15≤k) {i : ℕ} (bound : i≤5) :
    Tendsto (fun N : ℕ=>(levelBits k N i:ℝ)/topBits N) atTop
      (𝓝 (MainRoutedSchedule.slope^i)) := by
  have h := (actualLevel late bound).div top (by norm_num : (250/359:ℝ)≠0)
  rw [show MainRoutedSchedule.slope^i*(250/359:ℝ)/(250/359)=MainRoutedSchedule.slope^i by ring] at h
  apply h.congr'
  filter_upwards [workTop.eventually_gt_atTop 0,MainRoutedSchedule.smallTime] with N wp ⟨b,_,_,_⟩
  have tp : 0<(topBits N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<100000000).trans_le b)
  simp only [Pi.div_apply,E]
  field_simp [wp.ne',tp.ne',(log_pos (by norm_num : (1:ℝ)<2)).ne'] <;> ring

theorem widthLimit {k : ℕ} (late : 15≤k) (i : Fin 5) :
    Tendsto (fun N : ℕ=>log (sourceWidth k N i:ℝ)/workScale N) atTop
      (𝓝 ((5001/10000:ℝ)*(MainRoutedSchedule.slope^route i*(250/359:ℝ)))) := by
  have i5 : route i≤5 := by fin_cases i <;> decide
  have a := ((actualLevel late i5).const_mul (5001/10000:ℝ)).add ((baseToWork late).const_mul (5099/10000:ℝ))
  rw [mul_zero,add_zero] at a
  have b : Tendsto (fun N=>log 2/workScale N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using workTop.inv_tendsto_atTop.const_mul (log 2)
  have c := a.add b
  rw [add_zero] at c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a c
  · filter_upwards [workTop.eventually_gt_atTop 0] with N wp
    have w := (widthRound (levelBits k N (route i)) (NativeLateMainSchedule.baseBits k N)).1
    have y := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w (log_nonneg (by norm_num : (1:ℝ)≤2))) wp.le
    simpa only [sourceWidth,width,widthBits,Nat.cast_pow,Nat.cast_ofNat,log_pow,E,add_mul,add_div,mul_assoc,mul_div_assoc] using y
  · filter_upwards [workTop.eventually_gt_atTop 0] with N wp
    have w := (widthRound (levelBits k N (route i)) (NativeLateMainSchedule.baseBits k N)).2
    have y := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right w (log_nonneg (by norm_num : (1:ℝ)≤2))) wp.le
    simpa only [sourceWidth,width,widthBits,Nat.cast_pow,Nat.cast_ofNat,log_pow,E,add_mul,add_div,mul_assoc,mul_div_assoc,one_mul] using y

end NativeLateMainLimits
