module

public import LateAuxiliaryPrimeMoments

@[expose] public section

/-! Astra 6.2. Uniform numerical tolerance for the native accepted
denominator moments, simultaneously on every generated row. -/
noncomputable section
namespace LateAuxiliaryPrimeUniform

open Filter Finset Real FiniteExpectation OriginalFieldLaw
open FifthIncoming FifthIncomingPublic IntegerInputScales
open LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryPrimeMoments
open AuxiliaryPrintedScales SamplingPrimeThetaMoment SamplingPrimeTilt
open NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw PhysicalAuxiliaryCountLaw
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000

theorem supports (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) :
    ∀ᶠ N : ℕ in atTop,0<envSize (fieldHeight j N) :=
  (AuxiliaryFieldGeometry.heightTop (du j) (scalePos late (first j)).2.1).eventually
    (SamplingPrimeTilt.positiveSupports rh)

theorem momentError (M k : ℕ) (big : 8≤M) (k2 : k≤2) (env : 0<envSize M)
    (w : ℕ→ℕ→ℝ) (e : ℝ)
    (err : originalMean M (fun Q r=>|w Q r-1|)≤e) (small : e≤1/2) :
    |weighted M k w-originalMean M (fun Q _=>(value M Q)^k)|≤16*e := by
  let a := originalMean M w
  let b := originalMean M (fun Q _=>(value M Q)^k)
  let u := originalMean M (fun Q r=>w Q r*(value M Q)^k)
  have dam : |a-1|≤e := (SamplingPrimeL1.massError M env w).trans err
  have du : |u-b|≤4*e := (SamplingPrimeL1.error M k big k2 w).trans
    (mul_le_mul_of_nonneg_left err (by norm_num))
  have e0 : 0≤e := (abs_nonneg _).trans dam
  have half : (1:ℝ)/2≤a := by linarith only [(abs_le.mp dam).1,small]
  have ap : 0<a := by linarith only [half]
  have bp : 0≤b := by
    rw [←constant M env 0]
    exact originalMono _ _ _ fun Q hQ _ _=>(SamplingPrimeMoments.weightBounds M Q k k2 big hQ).2.2.1
  have b4 : b≤4 := by
    rw [←constant M env 4]
    exact originalMono _ _ _ fun Q hQ _ _=>(SamplingPrimeMoments.weightBounds M Q k k2 big hQ).2.2.2
  have n : |u-b*a|≤8*e := by
    have bb : |b*(1-a)|≤4*e := by
      rw [abs_mul,abs_of_nonneg bp,abs_sub_comm]
      exact mul_le_mul b4 dam (abs_nonneg _) (by norm_num)
    rw [show u-b*a=(u-b)+b*(1-a) by ring]
    exact (abs_add_le _ _).trans (by linarith only [du,bb])
  change |u/a-b|≤16*e
  calc
    |u/a-b| = |(u-b*a)/a| := by rw [sub_div,mul_div_cancel_right₀ _ ap.ne']
    _=|u-b*a|/a := by rw [abs_div,abs_of_pos ap]
    _≤16*e := (div_le_iff₀ ap).mpr (n.trans (by nlinarith only [half,e0]))

theorem nativeDebit (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ (S : Setup j N) (k : ℕ),k≤2 →
      |S.moment k-originalMean (fieldHeight j N) (fun Q _=>(value (fieldHeight j N) Q)^k)|≤
        112*exp (-(K*H N)) := by
  have Hbig := (AuxiliaryFieldGeometry.heightTop (du j) (scalePos late (first j)).2.1).eventually_ge_atTop 8
  have Htime : ∀ᶠ N : ℕ in atTop,7*exp (-(K*H N))≤(1:ℝ)/2 := by
    filter_upwards [timeTop.eventually_ge_atTop (14/K)] with N h
    have m := (div_le_iff₀ kp).mp h
    rw [exp_neg,←div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤7) (by norm_num : (0:ℝ)<14)
      (by linarith only [add_one_le_exp (K*H N),m])).trans_eq (by norm_num)
  filter_upwards [Hbig,Htime,averagedError rh late K kp,positive rh late] with N big small err pos
  intro S k k2
  change |S.data.moment k-_|≤_
  rw [S.data.momentEq _ (pos S)]
  exact (momentError _ _ big k2 S.env _ _ (err S) small).trans_eq (by ring)

theorem allRows (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup j N,
      |S.moment 1-4*log (4/3)|<ε ∧ |S.moment 2-(4/3:ℝ)|<ε := by
  have ht := AuxiliaryFieldGeometry.heightTop (du j) (scalePos late (first j)).2.1
  have m := SamplingPrimeMoments.actual rh
  have first := Metric.tendsto_nhds.mp (m.1.comp ht) (ε/2) (half_pos ep)
  have second := Metric.tendsto_nhds.mp (m.2.comp ht) (ε/2) (half_pos ep)
  have z : Tendsto (fun N=>112*exp (-H N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using! (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)).const_mul 112
  have debt := Metric.tendsto_nhds.mp z (ε/2) (half_pos ep)
  filter_upwards [first,second,debt,nativeDebit rh late 1 (by norm_num)] with N f s δ h
  rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)] at δ
  rw [Real.dist_eq] at f s
  intro S
  have bound (k : ℕ) (k2 : k≤2) (L : ℝ)
      (b : |originalMean (fieldHeight j N) (fun Q _=>(value (fieldHeight j N) Q)^k)-L|<ε/2) :
      |S.moment k-L|<ε := by
    let v := originalMean (fieldHeight j N) (fun Q _=>(value (fieldHeight j N) Q)^k)
    have h' := h S k k2
    rw [one_mul] at h'
    rw [show S.moment k-L=(S.moment k-v)+(v-L) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith only [h',b,δ])
  exact ⟨bound 1 (by decide) _ (by simpa only [pow_one] using! f),bound 2 (by decide) _ s⟩

def sequentialMoment {j N : ℕ} (S : Setup j N) (k : ℕ) : ℝ :=
  let A:=S.data
  (conditioned (OriginalFieldLaw.marked (uniformAddresses (q:=S.q) A.env)
    (fun _=>coeff S.n N A.jp) (restriction (M:=fieldHeight j N) S.base.form))
    A.acceptedOnly).mean (fun z=>(value (fieldHeight j N) z.1.1)^k)

theorem sequentialEq {j N : ℕ} (S : Setup j N) (k : ℕ)
    (p : 0<S.data.proposal.prob S.data.accepts) : sequentialMoment S k=S.moment k :=
  LateAuxiliaryRationalTape.sequential S.data p _

theorem allSequentialRows (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup j N,
      |sequentialMoment S 1-4*log (4/3)|<ε ∧ |sequentialMoment S 2-(4/3:ℝ)|<ε := by
  filter_upwards [allRows rh late ε ep,positive rh late] with N tol alive
  intro S
  simpa only [sequentialEq S _ (alive S)] using tol S

end LateAuxiliaryPrimeUniform
#print axioms LateAuxiliaryPrimeUniform.nativeDebit
#print axioms LateAuxiliaryPrimeUniform.allSequentialRows
