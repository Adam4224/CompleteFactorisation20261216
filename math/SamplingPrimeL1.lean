module

public import SamplingPrimeGuardAverage

@[expose] public section

/-! Astra 6.2. Transfer of bounded rational moments under an averaged
likelihood error. This permits an exceptional subset of denominator
primes where an accepted-field tilt vanishes. -/
noncomputable section
namespace SamplingPrimeL1
open Filter Finset Real FifthIncoming FifthOwnRationalPopulation
open SamplingPrimeThetaMoment SamplingPrimeTilt
open scoped Classical BigOperators Topology

theorem absMean (M : ℕ) (f : ℕ→ℕ→ℝ) :
    |originalMean M f|≤originalMean M (fun Q r=>|f Q r|) := by
  rw [abs_le]
  constructor
  · rw [←neg_one_mul (originalMean M (fun Q r=>|f Q r|)),←originalScale]
    exact originalMono _ _ _ (by intro Q _ r _;rw [neg_one_mul];exact neg_abs_le _)
  · exact originalMono _ _ _ (by intro Q _ r _;exact le_abs_self _)

theorem meanSub (M : ℕ) (u v : ℕ→ℕ→ℝ) :
    originalMean M (fun Q r=>u Q r-v Q r)=originalMean M u-originalMean M v := by
  simp only [originalMean,sum_sub_distrib,sub_div]

theorem meanAdd (M : ℕ) (u v : ℕ→ℕ→ℝ) :
    originalMean M (fun Q r=>u Q r+v Q r)=originalMean M u+originalMean M v := by
  simp only [originalMean,sum_add_distrib,add_div]

theorem error (M j : ℕ) (big : 8≤M) (j2 : j≤2) (w : ℕ→ℕ→ℝ) :
    |originalMean M (fun Q r=>w Q r*(value M Q)^j)-originalMean M (fun Q _=>(value M Q)^j)|≤
      4*originalMean M (fun Q r=>|w Q r-1|) := by
  rw [←meanSub,←originalScale]
  apply (absMean _ _).trans
  apply originalMono
  intro Q hQ r _
  rw [←sub_one_mul,abs_mul]
  obtain ⟨h0,h4⟩ := (SamplingPrimeMoments.weightBounds M Q j j2 big hQ).2.2
  rw [abs_of_nonneg h0,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

theorem massError (M : ℕ) (pos : 0<envSize M) (w : ℕ→ℕ→ℝ) :
    |originalMean M w-1|≤originalMean M (fun Q r=>|w Q r-1|) := by
  conv_lhs => rw [←constant M pos 1,←meanSub]
  exact absMean _ _

theorem fromL1 (rh : RiemannHypothesis) (height : ℕ→ℕ) (ht : Tendsto height atTop atTop)
    (j : ℕ) (j2 : j≤2) (L : ℝ) (w : ℕ→ℕ→ℕ→ℝ)
    (mass : Tendsto (fun i=>originalMean (height i) (fun Q r=>|w i Q r-1|)) atTop (𝓝 0))
    (base : Tendsto (fun i=>originalMean (height i) (fun Q _=>(value (height i) Q)^j)) atTop (𝓝 L)) :
    Tendsto (fun i=>weighted (height i) j (w i)) atTop (𝓝 L) := by
  let a := fun i=>originalMean (height i) (w i)
  let b := fun i=>originalMean (height i) (fun Q _=>(value (height i) Q)^j)
  let u := fun i=>originalMean (height i) (fun Q r=>w i Q r*(value (height i) Q)^j)
  have a0 : Tendsto (fun i=>a i-1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ mass
    filter_upwards [ht.eventually (positiveSupports rh)] with i h
    simpa only [Real.norm_eq_abs,a] using massError (height i) h (w i)
  have den : Tendsto a atTop (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using a0.add_const 1
  have s : Tendsto (fun i=>4*originalMean (height i) (fun Q r=>|w i Q r-1|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using mass.const_mul 4
  have d : Tendsto (fun i=>u i-b i) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ s
    filter_upwards [ht.eventually (eventually_ge_atTop (8:ℕ))] with i hi
    simpa only [Real.norm_eq_abs,u,b] using error (height i) j hi j2 (w i)
  have num : Tendsto u atTop (𝓝 L) := by
    simpa only [b,sub_add_cancel,zero_add] using! d.add base
  exact (by simpa only [div_one] using! num.div den (by norm_num : (1:ℝ)≠0))

theorem weightedScale (M j : ℕ) (c : ℝ) (nz : c≠0) (w : ℕ→ℕ→ℝ) :
    weighted M j (fun Q r=>c*w Q r)=weighted M j w := by
  dsimp only [weighted]
  simp_rw [mul_assoc,originalScale]
  exact mul_div_mul_left _ _ nz

end SamplingPrimeL1
#print axioms SamplingPrimeL1.fromL1
