module

public import MainInternalPhysicalEndpoint
public import FifthSharpDensity

@[expose] public section

/-! Astra 6.2. Integer degree, height, widths, cutoffs and noise in the
auxiliary schedule. Coefficients are fixed before taking the input limit. -/
noncomputable section
namespace AuxiliaryPrintedScales
open Filter Real IntegerInputScales ActualFieldDegree
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop rootIdentity floorExpLog)
open scoped Topology
set_option maxRecDepth 5500
set_option maxHeartbeats 800000

def time (δ : ℝ) (N : ℕ) := degree δ N*N.size.size
def bits (δ E : ℝ) (N : ℕ) := ⌈E*(time δ N:ℝ)/δ⌉₊
def alphabet (δ E : ℝ) (N : ℕ) := 2^bits δ E N
def height (δ : ℝ) (N : ℕ) : ℕ := ⌊(N:ℝ)^(1/(degree δ N:ℝ))⌋₊
def noise (N : ℕ) : ℕ := 2^⌈sqrt (N.size:ℝ)⌉₊

theorem alphabetScale (δ E : ℝ) (dp : 0<δ) (ep : 0<E) :
    Tendsto (fun N => log (alphabet δ E N:ℝ)/H N) atTop (𝓝 E) := by
  let S := fun N => (E*(time δ N:ℝ)/δ)*log 2/H N
  have st : Tendsto S atTop (𝓝 E) := by
    have l := ((scale dp).2.const_mul (E/δ))
    rw [div_mul_cancel₀ _ dp.ne'] at l
    exact l.congr (fun N => by simp only [S,time,Nat.cast_mul];ring)
  have err : Tendsto (fun N => log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have out := st.add err
  rw [add_zero] at out
  have costs : ∀ᶠ N : ℕ in atTop,S N≤log (alphabet δ E N:ℝ)/H N ∧
      log (alphabet δ E N:ℝ)/H N≤S N+log 2/H N := by
    filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    have l := Nat.le_ceil (E*(time δ N:ℝ)/δ)
    have u := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg ep.le (Nat.cast_nonneg (time δ N))) dp.le)).le
    have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
    have lo := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l l2) hp.le
    have hi := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right u l2) hp.le
    simp only [alphabet,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    refine ⟨lo,hi.trans_eq ?_⟩
    dsimp only [S];ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' st out (costs.mono fun _ h => h.1)
    (costs.mono fun _ h => h.2)

theorem heightScale (δ : ℝ) (dp : 0<δ) :
    Tendsto (fun N => log (height δ N:ℝ)/workScale N) atTop (𝓝 (1/δ)) := by
  let s := fun N : ℕ => log (N:ℝ)/(degree δ N:ℝ)
  have expScale : Tendsto (fun N => s N/workScale N) atTop (𝓝 (1/δ)) := by
    have d := (scale dp).1.inv₀ dp.ne'
    rw [←one_div] at d
    apply d.congr'
    filter_upwards [geometry,workTop.eventually_gt_atTop 0] with N g w0
    have x0 := rpow_pos_of_pos (zero_lt_one.trans_le g.1) (1/3:ℝ)
    have dd : 0<(degree δ N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<3).trans_le (rounding _).2.1)
    dsimp only [s]
    rw [←rootIdentity g.1 g.2.1]
    change (((degree δ N:ℝ)/rootScale N)⁻¹)=_
    field_simp [dd.ne',w0.ne',(show rootScale N≠0 from x0.ne')] <;> ring
  have z : 0<1/δ := one_div_pos.mpr dp
  have large := expScale.eventually (lt_mem_nhds (half_lt_self z))
  have slarge : Tendsto s atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    filter_upwards [large,workTop.eventually_ge_atTop (c/((1/δ)/2)),workTop.eventually_gt_atTop 0] with N h lim wp
    have l := (div_le_iff₀ (half_pos z)).mp lim
    exact l.trans ((mul_comm _ _).le.trans ((lt_div_iff₀ wp).mp h).le)
  have err : Tendsto (fun N => log 2/workScale N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using workTop.inv_tendsto_atTop.const_mul (log 2)
  have low := expScale.sub err
  rw [sub_zero] at low
  have bounds : ∀ᶠ N : ℕ in atTop,s N/workScale N-log 2/workScale N ≤log (height δ N:ℝ)/workScale N ∧
      log (height δ N:ℝ)/workScale N≤s N/workScale N := by
    filter_upwards [slarge.eventually_ge_atTop (log 2),workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N big wp np
    have o := floorExpLog big
    have e : exp (s N)=(N:ℝ)^(1/(degree δ N:ℝ)) := by
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr np)]
      dsimp only [s];congr 1;ring
    rw [e] at o
    change 0<height δ N ∧ s N-log 2≤log (height δ N:ℝ) ∧ log (height δ N:ℝ)≤s N at o
    rw [←sub_div]
    exact ⟨div_le_div_of_nonneg_right o.2.1 wp.le,div_le_div_of_nonneg_right o.2.2 wp.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low expScale (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2)


theorem sqrtBitCost : Tendsto (fun N : ℕ => sqrt (N.size:ℝ)/workScale N) atTop (𝓝 0) := by
  have small : Tendsto (fun N : ℕ => 3/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul 3
  have sq : Tendsto (fun N : ℕ => (N.size:ℝ)/(workScale N)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    · filter_upwards [] with N
      exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · filter_upwards [geometry,workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0,
        scaleTop.eventually_ge_atTop 1,workTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
        with N g wp hp xp w1 np
      have size := logSize np
      rw [←rootIdentity g.1 g.2.1] at size
      have xw : 1≤rootScale N*workScale N := one_le_mul_of_one_le_of_one_le xp w1
      have s : (N.size:ℝ)≤3*(rootScale N*workScale N) := by linarith only [size,xw]
      apply (div_le_div_iff₀ (sq_pos_of_pos wp) hp).mpr
      have t := mul_le_mul_of_nonneg_right s hp.le
      exact t.trans_eq (by dsimp only [workScale];ring)
  have rootLimit := sq.sqrt
  rw [sqrt_zero] at rootLimit
  apply rootLimit.congr'
  filter_upwards [workTop.eventually_gt_atTop 0] with N wp
  rw [sqrt_div (Nat.cast_nonneg (N.size)),sqrt_sq wp.le]

theorem logBitCost : Tendsto (fun N : ℕ => log (N.size:ℝ)/workScale N) atTop (𝓝 0) := by
  have lim := sqrtBitCost.const_mul 2
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N wp np
    exact div_nonneg (log_nonneg (Nat.one_le_cast.mpr (Nat.size_pos.mpr np))) wp.le
  · filter_upwards [workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N wp np
    have p : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
    have v := log_le_sub_one_of_pos (sqrt_pos.mpr p)
    rw [log_sqrt p.le] at v
    have z := div_le_div_of_nonneg_right (show log (N.size:ℝ)≤2*sqrt (N.size:ℝ) by linarith only [v]) wp.le
    exact z.trans_eq (by ring)

theorem noiseCost : Tendsto (fun N => log (noise N:ℝ)/workScale N) atTop (𝓝 0) := by
  have err : Tendsto (fun N => 1/workScale N) atTop (𝓝 0) := by
    exact workTop.inv_tendsto_atTop.congr (fun N => by rw [Pi.inv_apply, one_div])
  have lim := sqrtBitCost.add err
  rw [add_zero] at lim
  have two := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [workTop.eventually_gt_atTop 0] with N wp
    simp only [noise,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) two) wp.le
  · filter_upwards [workTop.eventually_gt_atTop 0] with N wp
    simp only [noise,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ wp.le
    have z := mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg ⌈sqrt (N.size:ℝ)⌉₊)
    rw [mul_one] at z
    exact z.trans (Nat.ceil_lt_add_one (sqrt_nonneg _)).le

end AuxiliaryPrintedScales
#print axioms AuxiliaryPrintedScales.alphabetScale
#print axioms AuxiliaryPrintedScales.heightScale
#print axioms AuxiliaryPrintedScales.noiseCost
