module

public import MainRoutedSchedule

@[expose] public section

/-! Astra 6.2. Entropy of the five actual private-window quotas. -/
noncomputable section
namespace MainPrivateEntropyLimit
open Filter Real Finset IntegerInputScales FifthWindowCase MainRoutedSchedule
open FifthOwnRationalPopulation (rootScale workScale normTargetBits scaleTop workTop rootIdentity)
open scoped Topology BigOperators

set_option maxHeartbeats 1800000

private theorem boundedRounding {f g w : ℕ → ℝ} {a C : ℝ}
    (wt : Tendsto w atTop atTop) (gt : Tendsto (fun N => g N / w N) atTop (𝓝 a))
    (err : ∀ᶠ N in atTop, g N - C ≤ f N ∧ f N ≤ g N + C) :
    Tendsto (fun N => f N / w N) atTop (𝓝 a) := by
  have ct : Tendsto (fun N => C / w N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using wt.inv_tendsto_atTop.const_mul C
  have lower := gt.sub ct
  have upper := gt.add ct
  rw [sub_zero] at lower
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [wt.eventually_ge_atTop 0,err] with N w0 h
    simpa only [sub_div] using div_le_div_of_nonneg_right h.1 w0
  · filter_upwards [wt.eventually_ge_atTop 0,err] with N w0 h
    simpa only [add_div] using div_le_div_of_nonneg_right h.2 w0

private theorem divBounds (u v : ℕ) (v0 : 0 < v) :
    (u:ℝ)/(v:ℝ)-1 ≤ ((u/v:ℕ):ℝ) ∧ ((u/v:ℕ):ℝ) ≤ (u:ℝ)/(v:ℝ) := by
  have h : (u:ℝ) < (v:ℝ)*(((u/v:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ u v0
  have ht : (u:ℝ)/(v:ℝ) < ((u/v:ℕ):ℝ)+1 :=
    (div_lt_iff₀ (Nat.cast_pos.mpr v0)).mpr (by simpa only [mul_comm] using h)
  exact ⟨by linarith only [ht],Nat.cast_div_le⟩

theorem topDegree : Tendsto (fun N : ℕ => (kTop N:ℝ)/rootScale N) atTop (𝓝 (359/500)) := by
  have src := ((ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1).const_mul (359/415:ℝ)
  change Tendsto (fun N : ℕ => (359/415:ℝ)*((mainDegree N:ℝ)/ rootScale N)) atTop
    (𝓝 ((359/415:ℝ)*(83/100))) at src
  have g : Tendsto (fun N : ℕ => ((359/415:ℝ)*(mainDegree N:ℝ))/rootScale N) atTop (𝓝 (359/500)) := by
    simpa only [mul_div_assoc,show (359/415:ℝ)*(83/100)=359/500 by norm_num] using src
  apply boundedRounding (C:=1) scaleTop g
  filter_upwards with N
  have low : 359*mainDegree N≤415*kTop N := by unfold kTop; omega
  have high : 415*kTop N≤359*mainDegree N+415 := by unfold kTop; omega
  have l : (359:ℝ)*mainDegree N≤415*kTop N := by exact_mod_cast low
  have h : (415:ℝ)*kTop N≤359*mainDegree N+415 := by exact_mod_cast high
  exact ⟨by linarith only [l],by linarith only [h]⟩

def topRate : ℝ := ((2*log 2)⁻¹)*(359/500:ℝ)⁻¹

private theorem positiveTopRate : 0 < topRate := by unfold topRate; positivity

theorem topCutoff : Tendsto (fun N : ℕ => (topBits N:ℝ)/workScale N) atTop (𝓝 topRate) := by
  let g (N : ℕ) := (N.size:ℝ)/(2*(kTop N:ℝ))
  have source := (InputDegreeScale.firstBits.mul (topDegree.inv₀ (by norm_num))).const_mul ((2*log 2)⁻¹)
  rw [one_mul] at source
  have base : Tendsto (fun N : ℕ => g N/workScale N) atTop (𝓝 topRate) := by
    apply source.congr'
    filter_upwards [geometry,workTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0] with N geo wp ap
    have kp : 0<(kTop N:ℝ) := Nat.cast_pos.mpr (topRounding N).1
    change ((2*log 2)⁻¹)*((N.size:ℝ)*log 2/log (N:ℝ)*((kTop N:ℝ)/rootScale N)⁻¹) = _
    dsimp only [g]
    rw [←rootIdentity geo.1 geo.2.1]
    field_simp [wp.ne',ap.ne',kp.ne',(log_pos (by norm_num : (1:ℝ)<2)).ne']
  apply boundedRounding (C:=5) workTop base
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 5] with N sz
  let q := 2*kTop N
  let t := N.size-5
  have kp := (topRounding N).1
  have qp : 0<q := Nat.mul_pos (by decide) kp
  have q2 : (2:ℝ)≤q := Nat.cast_le.mpr (by dsimp only [q]; omega)
  have qpr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have tcast : (t:ℝ)=(N.size:ℝ)-5 := Nat.cast_sub sz
  have ⟨left,right⟩ := divBounds t q qp
  have eq : (t:ℝ)/(q:ℝ)=g N-5/(q:ℝ) := by
    dsimp only [g,q]
    push_cast
    rw [tcast,sub_div]
  rw [eq] at left right
  have ceil : (t/q:ℕ)≤topBits N+1 := by
    change t/q≤t/q-1+1
    omega
  have floor : topBits N≤t/q := Nat.sub_le _ _
  have topL : (((t/q:ℕ):ℝ))≤(topBits N:ℝ)+1 := by exact_mod_cast ceil
  have topU : (topBits N:ℝ)≤((t/q:ℕ):ℝ) := by exact_mod_cast floor
  have pay : (5:ℝ)/(q:ℝ)≤5/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) q2
  have p0 : 0≤(5:ℝ)/(q:ℝ) := div_nonneg (by norm_num) qpr.le
  exact ⟨by linarith only [left,topL,pay],by linarith only [right,topU,p0]⟩

def normRate : ℝ := (2*log 2)⁻¹

theorem normCutoff : Tendsto (fun N : ℕ => (normTargetBits N:ℝ)/log (N:ℝ)) atTop (𝓝 normRate) := by
  have base : Tendsto (fun N : ℕ => ((N.size:ℝ)/2)/log (N:ℝ)) atTop (𝓝 normRate) := by
    have h := InputDegreeScale.firstBits.const_mul normRate
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [InputDegreeScale.logTop.eventually_gt_atTop 0] with N lp
    dsimp only [normRate]
    field_simp [lp.ne',(log_pos (by norm_num : (1:ℝ)<2)).ne']
  apply boundedRounding (C:=3) InputDegreeScale.logTop base
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 6] with N big
  have le1 : N.size≤2*normTargetBits N+6 := by unfold normTargetBits; omega
  have le2 : 2*normTargetBits N≤N.size := by unfold normTargetBits; omega
  have h1 : (N.size:ℝ)≤2*(normTargetBits N:ℝ)+6 := by exact_mod_cast le1
  have h2 : 2*(normTargetBits N:ℝ)≤N.size := by exact_mod_cast le2
  exact ⟨by linarith only [h1],by linarith only [h2]⟩

theorem tagCutoff (j : Fin 5) :
    Tendsto (fun N : ℕ => (tagBits N j:ℝ)/workScale N) atTop (𝓝 (xfrac j*topRate)) := by
  have base : Tendsto (fun N : ℕ => (xfrac j*(topBits N:ℝ))/workScale N) atTop (𝓝 (xfrac j*topRate)) := by
    simpa only [mul_div_assoc] using topCutoff.const_mul (xfrac j)
  apply boundedRounding (C:=1) workTop base
  filter_upwards with N
  have h := tagApprox (N:=N) j
  exact ⟨h.1,h.2.trans (le_add_of_nonneg_right zero_le_one)⟩

private def rawCount (N : ℕ) (j : Fin 5) : ℝ :=
  (1+1/(N.size.size:ℝ))*mass j*(normTargetBits N:ℝ)/tagBits N j

theorem countScale (j : Fin 5) :
    Tendsto (fun N : ℕ => (MainRoutedSchedule.count N j:ℝ)/rootScale N) atTop (𝓝 (3231/6875)) := by
  have size : Tendsto (fun N : ℕ => (N.size.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop)
  have fac : Tendsto (fun N : ℕ => 1+1/(N.size.size:ℝ)) atTop (𝓝 1) := by
    simpa only [one_div,Pi.inv_apply,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add size.inv_tendsto_atTop
  have xp : 0 < xfrac j := (by norm_num : (0:ℝ)<1/36).trans_le (xfracRange j).1
  have nonzero : xfrac j*topRate ≠ 0 := (mul_pos xp positiveTopRate).ne'
  have lim := ((fac.mul normCutoff).div (tagCutoff j) nonzero).const_mul (mass j)
  rw [one_mul] at lim
  have scaleEq : mass j*(normRate/(xfrac j*topRate))=3231/6875 := by
    have l2 : log 2≠0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
    fin_cases j <;> norm_num [mass,xfrac,normRate,topRate,div_eq_mul_inv,l2] <;>
      field_simp [l2] <;> ring
  rw [scaleEq] at lim
  have base : Tendsto (fun N : ℕ => rawCount N j/rootScale N) atTop (𝓝 (3231/6875)) := by
    apply lim.congr'
    filter_upwards [geometry,scaleTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0,
      MainRoutedSchedule.smallTime] with N geo ap wp time
    have b : (100000000:ℝ)≤topBits N := by exact_mod_cast time.1
    have h := mul_le_mul_of_nonneg_right (xfracRange j).1 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
    have tp : 0<(tagBits N j:ℝ) := by linarith only [h,b,(tagApprox (N:=N) j).1]
    change mass j * (((1+1/(N.size.size:ℝ))*((normTargetBits N:ℝ)/log (N:ℝ)))/
      ((tagBits N j:ℝ)/workScale N)) = _
    rw [←rootIdentity geo.1 geo.2.1]
    unfold rawCount
    field_simp [ap.ne',wp.ne',tp.ne']
  apply boundedRounding (C:=1) scaleTop base
  filter_upwards with N
  have rawNonneg : 0≤rawCount N j := by unfold rawCount mass; positivity
  have lo := Nat.le_ceil (rawCount N j)
  have hi := (Nat.ceil_lt_add_one rawNonneg).le
  change rawCount N j - 1 ≤ (⌈rawCount N j⌉₊:ℝ) ∧ (⌈rawCount N j⌉₊:ℝ) ≤ rawCount N j + 1
  exact ⟨by linarith only [lo],hi⟩

private theorem logRootScale : Tendsto (fun N : ℕ => log (rootScale N)/lam N) atTop (𝓝 (1/3)) := by
  have err := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lamTop
  have id := (tendsto_const_nhds (x:=(1:ℝ))).sub err
  rw [sub_zero] at id
  have quot : Tendsto (fun N : ℕ => log (D N)/lam N) atTop (𝓝 1) := by
    apply id.congr'
    filter_upwards [geometry,InputDegreeScale.logTop.eventually_gt_atTop 0] with N geo lp
    have lamn : lam N≠0 := (zero_lt_one.trans_le geo.2.1).ne'
    change 1-log (lam N)/lam N = log (D N)/lam N
    rw [D,log_div lp.ne' lamn,sub_div]
    change _ = lam N/lam N-log (lam N)/lam N
    rw [div_self lamn]
  have out := quot.const_mul (1/3:ℝ)
  rw [mul_one] at out
  apply out.congr'
  filter_upwards [geometry] with N geo
  dsimp only [rootScale]
  rw [log_rpow (zero_lt_one.trans_le geo.1),mul_div_assoc]

theorem countLogScale (j : Fin 5) :
    Tendsto (fun N : ℕ => log (MainRoutedSchedule.count N j:ℝ)/lam N) atTop (𝓝 (1/3)) := by
  have cp : (0:ℝ)<3231/6875 := by norm_num
  have logarithm := (countScale j).log cp.ne'
  have debt := logarithm.mul lamTop.inv_tendsto_atTop
  rw [mul_zero] at debt
  have h := debt.add logRootScale
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [(countScale j).eventually (lt_mem_nhds cp),scaleTop.eventually_gt_atTop 0] with N pos ap
  have k0 : 0<(MainRoutedSchedule.count N j:ℝ) := (div_pos_iff.mp pos).resolve_right
    (fun e => not_lt_of_ge ap.le e.2) |>.1
  change log ((MainRoutedSchedule.count N j:ℝ)/rootScale N)*(lam N)⁻¹+log (rootScale N)/lam N = _
  rw [log_div k0.ne' ap.ne',←div_eq_mul_inv,←add_div,sub_add_cancel]

theorem windowEntropy (j : Fin 5) :
    Tendsto (fun N : ℕ => (MainRoutedSchedule.count N j:ℝ)*log (MainRoutedSchedule.count N j:ℝ)/H N)
      atTop (𝓝 (1077/6875)) := by
  have h := (countScale j).mul (countLogScale j)
  rw [show (3231/6875:ℝ)*(1/3)=1077/6875 by norm_num] at h
  apply h.congr
  intro N
  change (MainRoutedSchedule.count N j:ℝ)/rootScale N*(log (MainRoutedSchedule.count N j:ℝ)/lam N)=_
  rw [div_mul_div_comm]
  rfl

theorem totalEntropy :
    Tendsto (fun N : ℕ => (∑ j : Fin 5,
      (MainRoutedSchedule.count N j:ℝ)*log (MainRoutedSchedule.count N j:ℝ))/H N)
      atTop (𝓝 (1077/1375)) := by
  have h := tendsto_finsetSum (univ : Finset (Fin 5)) (fun j _ => windowEntropy j)
  norm_num [sum_const, nsmul_eq_mul] at h
  exact h.congr (fun N => (sum_div _ _ _).symm)

end MainPrivateEntropyLimit
#print axioms MainPrivateEntropyLimit.countScale
#print axioms MainPrivateEntropyLimit.windowEntropy
#print axioms MainPrivateEntropyLimit.totalEntropy
