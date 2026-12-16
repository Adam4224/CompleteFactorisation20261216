module

public import NativeLateMainLimits
public import PhysicalLateMainCalibration
public import MainInternalSharpQuota

@[expose] public section

/-! Astra 6.2. The exact limiting-index reserve pays the size of the true
rounded late Gaussian endpoint. Its limit is taken at fixed index. -/
noncomputable section
namespace LateInternalSizeReserve

open Filter Real IntegerInputScales FifthWindowCase
open NativeLateMainSchedule
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (rootScale scaleTop workScale workTop timeTop mainRanges)
open FifthHighBoxes (E)
open scoped Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

theorem logSizeSmall :
    Tendsto (fun N : ℕ=>log (N.size:ℝ)/workScale N) atTop (𝓝 0) := by
  have L : Tendsto (fun N : ℕ=>lam N/workScale N) atTop (𝓝 0) := by
    have u := scaleTop.inv_tendsto_atTop.pow 2
    rw [zero_pow (by decide : 2≠0)] at u
    apply u.congr'
    filter_upwards [geometry,scaleTop.eventually_gt_atTop 0] with N geom ap
    have lp := zero_lt_one.trans_le geom.2.1
    change ((rootScale N)⁻¹)^2=lam N/(rootScale N*(rootScale N*lam N))
    field_simp [lp.ne',ap.ne']
  have c : Tendsto (fun N : ℕ=>log 3/workScale N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using workTop.inv_tendsto_atTop.const_mul (log 3)
  have top := c.add L
  rw [add_zero] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · filter_upwards [workTop.eventually_ge_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N w size
    exact div_nonneg (log_nonneg (Nat.one_le_cast.mpr size)) w
  · filter_upwards [workTop.eventually_gt_atTop 0,InputDegreeScale.logTop.eventually_ge_atTop 1,
      eventually_gt_atTop (0:ℕ)] with N Wp big Np
    have s := IntegerInputScales.logSize Np
    have sn : (N.size:ℝ)≤3*log (N:ℝ) := by linarith only [s,big]
    have v := log_le_log (Nat.cast_pos.mpr (Nat.size_pos.mpr Np)) sn
    rw [log_mul (by norm_num) (zero_lt_one.trans_le big).ne'] at v
    change log (N.size:ℝ)≤log 3+lam N at v
    rw [←add_div]
    exact div_le_div_of_nonneg_right v Wp.le

theorem degreeSmall :
    Tendsto (fun N : ℕ=>(mainDegree N:ℝ)/workScale N) atTop (𝓝 0) := by
  have a := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.mul timeTop.inv_tendsto_atTop
  rw [mul_zero] at a
  apply a.congr'
  filter_upwards with N
  change (mainDegree N:ℝ)/rootScale N*(H N)⁻¹=(mainDegree N:ℝ)/(rootScale N*H N)
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_assoc]

theorem logDegreeSmall :
    Tendsto (fun N : ℕ=>log (mainDegree N:ℝ)/workScale N) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds degreeSmall
  · filter_upwards [workTop.eventually_ge_atTop 0] with N w
    have d1 : (1:ℝ)≤mainDegree N := Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1)
    exact div_nonneg (log_nonneg d1) w
  · filter_upwards [workTop.eventually_ge_atTop 0] with N w
    have d0 : (0:ℝ)<mainDegree N := Nat.cast_pos.mpr ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
    exact div_le_div_of_nonneg_right ((log_le_sub_one_of_pos d0).trans (sub_le_self _ zero_le_one)) w

theorem overheadSmall : Tendsto (fun N : ℕ=>
    (log 8+21*log (N.size:ℝ)+log (mainDegree N:ℝ)+(mainDegree N:ℝ)*log 2)/workScale N) atTop (𝓝 0) := by
  have c : Tendsto (fun N : ℕ=>log 8/workScale N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using workTop.inv_tendsto_atTop.const_mul (log 8)
  have u := ((c.add (logSizeSmall.const_mul 21)).add logDegreeSmall).add (degreeSmall.mul_const (log 2))
  rw [mul_zero,zero_mul,add_zero,add_zero,add_zero] at u
  apply u.congr'
  filter_upwards with N
  ring

theorem budgetLimit {k : ℕ} (late : 15≤k) :
    Tendsto (fun N : ℕ=>
      ((mainDegree N:ℝ)*NativeLateMainSchedule.interior k*E (timeBits N)-
       (log 8+21*log (N.size:ℝ)+log (mainDegree N:ℝ)+(mainDegree N:ℝ)*log 2+
        2*log (width k N (topBits N):ℝ)+log (M N:ℝ)))/workScale N)
      atTop (𝓝 ((83/100:ℝ)^2*reserve k)) := by
  have scale := ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)
  have inter : Tendsto (fun N : ℕ=>(mainDegree N:ℝ)*NativeLateMainSchedule.interior k*E (timeBits N)/workScale N)
      atTop (𝓝 ((83/100:ℝ)^2*NativeLateMainSchedule.interior k)) := by
    have h := (scale.1.mul scale.2).mul_const (NativeLateMainSchedule.interior k)
    rw [←pow_two] at h
    apply h.congr'
    filter_upwards [timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0] with N hp ap
    change (mainDegree N:ℝ)/rootScale N*
      (((mainDegree N:ℝ)*(N.size.size:ℝ)*log 2)/H N)*NativeLateMainSchedule.interior k=_
    unfold E timeBits
    push_cast
    change _=(mainDegree N:ℝ)*NativeLateMainSchedule.interior k*
      ((mainDegree N:ℝ)*N.size.size*log 2)/(rootScale N*H N)
    field_simp [hp.ne',ap.ne']
  have wd : Tendsto (fun N : ℕ=>log (width k N (topBits N):ℝ)/workScale N) atTop
      (𝓝 ((5001/10000:ℝ)*(250/359))) := by
    have h := NativeLateMainLimits.widthLimit late (4:Fin 5)
    change Tendsto _ _ (𝓝 ((5001/10000:ℝ)*(MainRoutedSchedule.slope^0*(250/359:ℝ)))) at h
    simpa only [pow_zero,one_mul] using! h
  have m := AuxiliaryPrintedScales.heightScale (83/100) (by norm_num)
  change Tendsto (fun N : ℕ=>log (M N:ℝ)/workScale N) atTop (𝓝 (1/(83/100:ℝ))) at m
  have z := inter.sub ((overheadSmall.add (wd.const_mul 2)).add m)
  have id : ((83/100:ℝ)^2*NativeLateMainSchedule.interior k)-
        (0+2*((5001/10000:ℝ)*(250/359))+1/(83/100:ℝ))=(83/100:ℝ)^2*reserve k := by
    unfold NativeLateMainSchedule.interior
    ring
  rw [id] at z
  simpa only [sub_div,add_div,mul_div_assoc] using z

theorem paid {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,log 8+21*log (N.size:ℝ)+log (mainDegree N:ℝ)+(mainDegree N:ℝ)*log 2+
        2*log (width k N (topBits N):ℝ)+log (M N:ℝ)≤
      (mainDegree N:ℝ)*NativeLateMainSchedule.interior k*E (timeBits N) := by
  have p : 0<(83/100:ℝ)^2*reserve k := mul_pos (by norm_num) (by unfold reserve LateAuxiliarySchedule.reserve LateAuxiliarySchedule.epsilon; positivity)
  filter_upwards [(budgetLimit late).eventually (lt_mem_nhds p),workTop.eventually_gt_atTop 0] with N h w
  exact sub_nonneg.mp ((div_pos_iff_of_pos_right w).mp h).le

end LateInternalSizeReserve
#print axioms LateInternalSizeReserve.paid
