module

public import SamplingPrimeThetaMoment

@[expose] public section

/-! Astra 6.2. A uniform scalar tilt of the actual rational environment
preserves any bounded sampling-prime moment. In the marked law this
tilt is the total root mass over the admissible slopes. -/
noncomputable section
namespace SamplingPrimeTilt
open Filter Finset FifthIncoming SamplingPrimeThetaMoment
open scoped Topology BigOperators Classical

def weighted (M j : ℕ) (f : ℕ→ℕ→ℝ) : ℝ :=
  originalMean M (fun Q r=>f Q r*(value M Q)^j)/originalMean M f

theorem constant (M : ℕ) (pos : 0<envSize M) (c : ℝ) :
    originalMean M (fun _ _=>c)=c := by
  have e : (∑ _Q∈fieldPrimes M,∑ _r∈offsets M,c)=envSize M*c := by
    simp only [sum_const,nsmul_eq_mul,envSize]
    ring
  unfold originalMean
  rw [e]
  field_simp [pos.ne']

set_option maxHeartbeats 750000 in
theorem positiveSupports (rh : RiemannHypothesis) : ∀ᶠ M : ℕ in atTop,0<envSize M := by
  have h : Tendsto (fun M : ℕ=>(M:ℝ)^(-1/4:ℝ)) atTop (𝓝 0) :=
    by
      convert (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)) using 1; norm_num [Function.comp_def]
  filter_upwards [FifthOwnRationalPopulation.primePriceSmall,eventually_ge_atTop (32:ℕ),
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/32))] with M pm M32 hG
  have M0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have e : (M:ℝ)^(3/4:ℝ)≤(M:ℝ)/32 := by
    change (M:ℝ)^(-1/4:ℝ)<1/32 at hG
    rw [show (-1/4:ℝ)=3/4-1 by norm_num,Real.rpow_sub M0,Real.rpow_one] at hG
    exact (div_le_iff₀ M0).mp hG.le |>.trans_eq (by ring)
  have er := pm.trans e
  have f := FifthOwnRationalPopulation.fieldCount rh M32 er
  have lp := Real.log_pos (show (1:ℝ)<M by exact_mod_cast (show 1<M by omega))
  have p : (0:ℝ)<(fieldPrimes M).card := (div_pos M0 (mul_pos (by norm_num) lp)).trans_le f
  have hR : 0<(offsets M).card := by unfold offsets; rw [Nat.card_Ioc]; omega
  unfold envSize
  exact mul_pos p (Nat.cast_pos.mpr hR)

theorem preservesAt (rh : RiemannHypothesis) (height : ℕ→ℕ) (heightTop : Tendsto height atTop atTop) (j : ℕ) (L w0 : ℝ) (wpos : 0<w0)
    (w : ℕ→ℕ→ℕ→ℝ) (e : ℕ→ℝ)
    (et : Tendsto e atTop (𝓝 0))
    (law : ∀ᶠ M : ℕ in atTop, ∀Q∈fieldPrimes (height M),∀r∈offsets (height M), |w M Q r-w0|≤e M)
    (base : Tendsto (fun M=>originalMean (height M) (fun Q _=>(value (height M) Q)^j)) atTop (𝓝 L)) :
    Tendsto (fun M=>weighted (height M) j (w M)) atTop (𝓝 L) := by
  let U := fun M=>originalMean (height M) (fun Q _=>(value (height M) Q)^j)
  have bot : Tendsto (fun M=>(w0-e M)*U M) atTop (𝓝 (w0*L)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=w0)).sub et).mul base
  have top : Tendsto (fun M=>(w0+e M)*U M) atTop (𝓝 (w0*L)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x:=w0)).add et).mul base
  have prod : Tendsto (fun M=>originalMean (height M) (fun Q r=>w M Q r*(value (height M) Q)^j)) atTop (𝓝 (w0*L)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' bot top ?_ ?_
    · filter_upwards [law] with M hh
      rw [←originalScale]
      apply originalMono
      intro Q hQ r hr
      have b : w0-e M≤w M Q r := by linarith only [(abs_le.mp (hh Q hQ r hr)).1]
      have hp : 0≤value (height M) Q := by
        unfold value
        have hQ := (fieldPrimeData hQ).1.two_le
        have : (2:ℝ)≤Q := by exact_mod_cast hQ
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      exact mul_le_mul_of_nonneg_right b (pow_nonneg hp _)
    · filter_upwards [law] with M hh
      rw [←originalScale]
      apply originalMono
      intro Q hQ r hr
      have b : w M Q r≤w0+e M := by linarith only [(abs_le.mp (hh Q hQ r hr)).2]
      have hp : 0≤value (height M) Q := by
        unfold value
        have hQ := (fieldPrimeData hQ).1.two_le
        have : (2:ℝ)≤Q := by exact_mod_cast hQ
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      exact mul_le_mul_of_nonneg_right b (pow_nonneg hp _)
  have den : Tendsto (fun M=>originalMean (height M) (w M)) atTop (𝓝 w0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x:=w0)).sub et)
      (by simpa only [add_zero] using (tendsto_const_nhds (x:=w0)).add et) ?_ ?_
    · filter_upwards [law,heightTop.eventually (positiveSupports rh)] with M hh hm
      rw [←constant (height M) hm (w0-e M)]
      exact originalMono _ _ _ (fun Q hQ r hr=>by linarith only [(abs_le.mp (hh Q hQ r hr)).1])
    · filter_upwards [law,heightTop.eventually (positiveSupports rh)] with M hh hm
      rw [←constant (height M) hm (w0+e M)]
      exact originalMono _ _ _ (fun Q hQ r hr=>by linarith only [(abs_le.mp (hh Q hQ r hr)).2])
  have s := prod.div den wpos.ne'
  rw [mul_comm w0 L,mul_div_cancel_right₀ _ wpos.ne'] at s
  exact s


theorem preserves (rh : RiemannHypothesis) (j : ℕ) (L w0 : ℝ) (wpos : 0<w0)
    (w : ℕ→ℕ→ℕ→ℝ) (e : ℕ→ℝ)
    (et : Tendsto e atTop (𝓝 0))
    (law : ∀ᶠ M : ℕ in atTop, ∀Q∈fieldPrimes M,∀r∈offsets M, |w M Q r-w0|≤e M)
    (base : Tendsto (fun M=>originalMean M (fun Q _=>(value M Q)^j)) atTop (𝓝 L)) :
    Tendsto (fun M=>weighted M j (w M)) atTop (𝓝 L) :=
  preservesAt rh id tendsto_id j L w0 wpos w e et law base

end SamplingPrimeTilt
#print axioms SamplingPrimeTilt.preservesAt
