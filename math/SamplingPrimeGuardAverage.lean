module

public import SamplingPrimeAcceptedMoment
public import PhysicalUnmarkedMainGuard

@[expose] public section

/-! Astra 6.2. Total acceptance loss is sufficient even when the
nonunit-Q fibres themselves have zero acceptance. -/
noncomputable section
namespace SamplingPrimeGuardAverage
open Filter Finset Real FifthIncoming FifthOwnRationalPopulation
open SamplingPrimeThetaMoment SamplingPrimeTilt
open scoped BigOperators Classical Topology

theorem loss (M j : ℕ) (big : 8≤M) (j2 : j≤2) (size : 0<envSize M) (w : ℕ→ℕ→ℝ)
    (w0 : ∀Q∈fieldPrimes M,∀r∈offsets M,w Q r≤1) :
    let b := originalMean M (fun Q _=>(value M Q)^j)
    let a := originalMean M w
    let u := originalMean M (fun Q r=>w Q r*(value M Q)^j)
    0≤b-u ∧ b-u≤4*(1-a) := by
  intro b a u
  have bEq : b-u=originalMean M (fun Q r=>(1-w Q r)*(value M Q)^j) := by
    simp only [b,u,originalMean,sub_mul,one_mul,sum_sub_distrib,sub_div]
  have aEq : 1-a=originalMean M (fun Q r=>1-w Q r) := by
    simp only [a,originalMean,sum_sub_distrib,sub_div]
    have h := SamplingPrimeTilt.constant M size 1
    unfold originalMean at h
    linarith
  rw [bEq,aEq,←originalScale]
  refine ⟨?_,originalMono _ _ _ ?_⟩
  · apply le_trans (show 0≤originalMean M (fun _ _=>0) by rw [SamplingPrimeTilt.constant M size])
    apply originalMono
    intro Q hQ r hr
    exact mul_nonneg (sub_nonneg.mpr (w0 Q hQ r hr)) (SamplingPrimeMoments.weightBounds M Q j j2 big hQ).2.2.1
  · intro Q hQ r hr
    rw [mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (SamplingPrimeMoments.weightBounds M Q j j2 big hQ).2.2.2
      (sub_nonneg.mpr (w0 Q hQ r hr))

theorem fromAverage (rh : RiemannHypothesis) (height : ℕ→ℕ) (ht : Tendsto height atTop atTop)
    (j : ℕ) (j2 : j≤2) (L : ℝ) (w : ℕ→ℕ→ℕ→ℝ)
    (upper : ∀ᶠ N : ℕ in atTop,∀Q∈fieldPrimes (height N),∀r∈offsets (height N),w N Q r≤1)
    (mass : Tendsto (fun N=>originalMean (height N) (w N)) atTop (𝓝 1))
    (base : Tendsto (fun N=>originalMean (height N) (fun Q _=>(value (height N) Q)^j)) atTop (𝓝 L)) :
    Tendsto (fun N=>weighted (height N) j (w N)) atTop (𝓝 L) := by
  let a := fun N=>originalMean (height N) (w N)
  let b := fun N=>originalMean (height N) (fun Q _=>(value (height N) Q)^j)
  let u := fun N=>originalMean (height N) (fun Q r=>w N Q r*(value (height N) Q)^j)
  have sb : Tendsto (fun N=>4*(1-a N)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (((tendsto_const_nhds (x:=1)).sub mass).const_mul 4)
  have d : Tendsto (fun N=>b N-u N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ sb
    filter_upwards [upper,ht.eventually (eventually_ge_atTop (8:ℕ)),ht.eventually (positiveSupports rh)] with N h big z
    have v := loss (height N) j big j2 z (w N) h
    simpa only [Real.norm_eq_abs,abs_of_nonneg v.1,b,u,a] using v.2
  have tu : Tendsto u atTop (𝓝 L) := by
    have sub := base.sub d
    rw [sub_zero] at sub
    exact sub.congr' (Eventually.of_forall fun i => show b i - (b i - u i) = u i from sub_sub_cancel _ _)
  exact (by simpa only [div_one] using! tu.div mass (by norm_num : (1:ℝ)≠0))


open FifthWindowCase FifthIncomingPublic OriginalFiniteCoefficientLaw PhysicalAcceptedMoments IntegerInputScales

def MainWeight (N : ℕ) (w : ℕ→ℕ→ℝ) : Prop :=
  ∃ (pos : 0<N) (_odd : Odd N) (_rough : MainPrivateGenusLimit.Rough N)
      (n : ℕ) (_dn : n+2=mainDegree N) (F : Polynomial (ZMod 2))
      (base : BaseFamily N n (fieldHeight N) F)
      (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size),
    letI : NeZero N := ⟨pos.ne'⟩
    let P:=vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),
      w Q r=P.prob (accept (N:=N) Q r (base.form Q r))

set_option maxHeartbeats 1000000 in
theorem actualWeightBounds (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ w : ℕ→ℕ→ℝ,MainWeight N w →
      (∀ Q∈fieldPrimes (fieldHeight N),∀r∈offsets (fieldHeight N),w Q r≤1) ∧
      1-originalMean (fieldHeight N) w≤3*exp (-H N) := by
  filter_upwards [PhysicalUnmarkedMainGuard.original rh 1 (by norm_num)] with N guard
  intro w tag
  obtain ⟨p,o,rough,n,h,F,base,sp,jp,e⟩ := tag
  letI : NeZero N := ⟨p.ne'⟩
  refine ⟨?_,?_⟩
  · intro Q hQ r hr
    rw [e Q hQ r hr]
    let P:=vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let A:=accept (N:=N) Q r (base.form Q r)
    have cmp:=AcceptedCountTransfer.complement P A
    have nn : 0≤P.prob (fun x=>¬A x) := P.mean_nonneg (fun _ _=>by split <;> norm_num)
    linarith only [nn,cmp]
  · have g := guard o rough h base sp jp
    rw [one_mul] at g
    have same := le_antisymm (originalMono _ _ _ fun Q hQ r hr=>(e Q hQ r hr).le)
      (originalMono _ _ _ fun Q hQ r hr=>(e Q hQ r hr).ge)
    rw [same]
    exact g

theorem unmarkedAlong (rh : RiemannHypothesis) (input : ℕ→ℕ) (inputTop : Tendsto input atTop atTop)
    (w : ℕ→ℕ→ℕ→ℝ) (actual : ∀ᶠ i : ℕ in atTop,MainWeight (input i) (w i)) :
    Tendsto (fun i=>weighted (fieldHeight (input i)) 1 (w i)) atTop (𝓝 (4*log (4/3))) ∧
    Tendsto (fun i=>weighted (fieldHeight (input i)) 2 (w i)) atTop (𝓝 (4/3)) := by
  let height := fun i => fieldHeight (input i)
  have top : Tendsto height atTop atTop := fieldAndWidthTop.1.comp inputTop
  have a := inputTop.eventually (actualWeightBounds rh)
  have up : ∀ᶠ i : ℕ in atTop,∀Q∈fieldPrimes (height i),∀r∈offsets (height i),w i Q r≤1 := by
    filter_upwards [actual,a] with i tag guard
    exact (guard (w i) tag).1
  have lossN : ∀ᶠ i : ℕ in atTop,1-originalMean (height i) (w i)≤3*exp (-H (input i)) := by
    filter_upwards [actual,a] with i tag guard
    exact (guard (w i) tag).2
  have zero : Tendsto (fun i=>3*exp (-H (input i))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using! (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (timeTop.comp inputTop))).const_mul 3
  have m : Tendsto (fun i=>originalMean (height i) (w i)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((by simpa only [sub_zero] using (tendsto_const_nhds (x:=1)).sub zero) :
        Tendsto (fun i=>1-3*exp (-H (input i))) atTop (𝓝 1)) tendsto_const_nhds
    · filter_upwards [lossN] with i h
      linarith
    · filter_upwards [up,top.eventually (positiveSupports rh)] with i h hpos
      rw [←SamplingPrimeTilt.constant _ hpos 1]
      exact originalMono _ _ _ h
  have moments:=SamplingPrimeMoments.actual rh
  exact ⟨fromAverage rh height top 1 (by decide) _ w up m
      (by simpa only [pow_one,Function.comp_def] using! moments.1.comp top),
    fromAverage rh height top 2 (by decide) _ w up m (moments.2.comp top)⟩

end SamplingPrimeGuardAverage
#print axioms SamplingPrimeGuardAverage.unmarkedAlong
