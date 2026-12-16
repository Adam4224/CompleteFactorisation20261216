module

public import ComparableBoxIndices

@[expose] public section

/-! Astra 6.2. The first and second integer bit lengths and their
actual ratio at the input of the least odd field-degree rule. -/
noncomputable section
namespace InputDegreeScale
open Real Filter IntegerInputScales
open scoped Topology

theorem logTop : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem sizeTop : Tendsto Nat.size atTop atTop := tendsto_atTop.mpr (fun n =>
  (eventually_ge_atTop (2^n)).mono (fun _ h => (Nat.lt_size.mpr h).le))

theorem disparity (N : ℕ) (np : 0<N) :
    log (N:ℝ)≤(N.size:ℝ)*log 2 ∧ (N.size:ℝ)*log 2≤log (N:ℝ)+log 2 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr np).ne'
  have l : (2:ℝ)^k≤(N:ℝ) := by exact_mod_cast (Nat.lt_size.mp (by omega : k<N.size))
  have h : (N:ℝ)<(2:ℝ)^N.size := by exact_mod_cast Nat.lt_size_self N
  have lo := log_le_log (by positivity) l
  have hi := log_le_log (Nat.cast_pos.mpr np) h.le
  rw [log_pow] at lo hi
  refine ⟨hi,?_⟩
  rw [hk,Nat.cast_succ];linarith only [lo]

theorem ratioOfError {f g : ℕ→ℝ} (gt : Tendsto g atTop atTop) (C : ℝ)
    (bounds : ∀ᶠ N in atTop,g N≤f N ∧ f N≤g N+C) :
    Tendsto (fun N => f N/g N) atTop (𝓝 1) := by
  have h : Tendsto (fun N => C*(g N)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Pi.inv_apply] using gt.inv_tendsto_atTop.const_mul C
  have ub : Tendsto (fun N => 1+C*(g N)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub
  · filter_upwards [gt.eventually_gt_atTop 0,bounds] with N gp h
    exact (one_le_div gp).mpr h.1
  · filter_upwards [gt.eventually_gt_atTop 0,bounds] with N gp h
    have e : (g N+C)/g N=1+C*(g N)⁻¹ := by field_simp
    exact (div_le_div_of_nonneg_right h.2 gp.le).trans_eq e

theorem firstBits : Tendsto (fun N : ℕ => (N.size:ℝ)*log 2/log (N:ℝ)) atTop (𝓝 1) :=
  ratioOfError logTop (log 2) ((eventually_gt_atTop (0:ℕ)).mono disparity)

theorem secondLog : Tendsto (fun N : ℕ => log (N.size:ℝ)/lam N) atTop (𝓝 1) := by
  apply ratioOfError lamTop (log 3)
  filter_upwards [eventually_gt_atTop (1:ℕ),logTop.eventually_ge_atTop 1] with N n1 ln
  have np := (Nat.zero_lt_one.trans n1)
  have nsz : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have l := (disparity N np).1
  have bit := logSize np
  have atLeast : log (N:ℝ)≤(N.size:ℝ) := by
    have bound := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) nsz.le
    linarith only [l,bound]
  have atMost : (N.size:ℝ)≤3*log (N:ℝ) := by linarith only [bit,ln]
  have high := log_le_log nsz atMost
  rw [log_mul (by norm_num) (zero_lt_one.trans_le ln).ne'] at high
  exact ⟨log_le_log (zero_lt_one.trans_le ln) atLeast,by change log (N.size:ℝ)≤log (log (N:ℝ))+log 3;linarith only [high]⟩

theorem secondBits : Tendsto (fun N : ℕ => (N.size.size:ℝ)*log 2/lam N) atTop (𝓝 1) := by
  have h := (firstBits.comp sizeTop).mul secondLog
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [sizeTop.eventually_gt_atTop 1] with N bn
  have p := (Real.log_pos (Nat.one_lt_cast.mpr bn)).ne'
  change ((N.size.size:ℝ)*log 2/log (N.size:ℝ))*(log (N.size:ℝ)/lam N)=_
  field_simp [p]

def bitQuot (N : ℕ) := (N.size:ℝ)/(N.size.size:ℝ)

theorem bitDegree : Tendsto (fun N => (bitQuot N/D N)^(1/3:ℝ)) atTop (𝓝 1) := by
  have hc : Tendsto (fun N => bitQuot N/D N) atTop (𝓝 1) := by
    have h := firstBits.div secondBits (by norm_num : (1:ℝ)≠0)
    rw [div_self (by norm_num : (1:ℝ)≠0)] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ),lamTop.eventually_gt_atTop 0] with N hn lp
    have n := Nat.zero_lt_one.trans hn
    have b := Nat.size_pos.mpr (Nat.size_pos.mpr n)
    have bn : ((N.size.size:ℕ):ℝ)≠0 := (Nat.cast_pos.mpr b).ne'
    have lz : log (N:ℝ)≠0 := (log_pos (Nat.one_lt_cast.mpr hn)).ne'
    change (_/_)/(_ / lam N) = bitQuot N/D N
    dsimp only [bitQuot,D]
    field_simp [bn,lz,(log_pos (by norm_num : (1:ℝ)<2)).ne',lp.ne'] <;> ring
  simpa only [one_rpow] using hc.rpow_const (p:=(1/3:ℝ)) (Or.inl (by norm_num : (1:ℝ)≠0))

end InputDegreeScale
#print axioms InputDegreeScale.bitDegree
#print axioms InputDegreeScale.secondBits
