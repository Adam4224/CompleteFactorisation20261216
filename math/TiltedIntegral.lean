module

public import GaussianIntegralTail
public import TiltedCentre
public import TiltedFrequencies

@[expose] public section

/-! Astra 6.2. Integration of all four frequency ranges on the original
smooth-integer law, including both Gaussian tails. -/
noncomputable section
namespace TiltedIntegral
open Real MeasureTheory Set Filter TiltedFourier TiltedEuler TiltedCentre RoundedPrimePhases
open scoped Classical BigOperators ENNReal

theorem bounded (y : ℕ) {β : ℝ} (bp : 0<β) (v : ℝ) : ‖characteristic y β v‖≤1 := by
  apply (TiltedDamping.decay y bp v).trans (Real.exp_le_one_iff.mpr _)
  apply neg_nonpos.mpr
  exact Finset.sum_nonneg (fun p _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _)))

theorem measurableCF (y : ℕ) (β : ℝ) : Measurable (characteristic y β) := by
  unfold characteristic factor wave
  apply Finset.measurable_prod;intro i _;fun_prop

theorem realInverse (y : ℕ) {β h : ℝ} (bp : 0<β) (hp : 0<h) (t z : ℝ) :
    (∫v : ℝ,integrand y β t z h v)=2*Real.pi*density y β (h^2/2) (t-z) := by
  let d := h^2/2
  have dp : 0<d := by dsimp only [d];positivity
  let f := fun v : ℝ => (wave (-v*(t-z))*characteristic y β v)*(damping d v:ℂ)
  have di : Integrable (damping d) volume := integrable_exp_neg_mul_sq dp
  have meas : Measurable f := by
    dsimp only [f,wave,damping];have mc := measurableCF y β;fun_prop
  have dom (v : ℝ) : ‖f v‖≤damping d v := by
    dsimp only [f];rw [norm_mul,norm_mul,waveNorm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0<damping d v from Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (bounded y bp v)
  have fi : Integrable f volume := di.mono' meas.aestronglyMeasurable (Filter.Eventually.of_forall dom)
  have form (v : ℝ) : RCLike.re (f v)=integrand y β t z h v := by
    dsimp only [f,integrand,RCLike.re_eq_complex_re]
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [show -v*(t-z)=v*(z-t) by ring]
    unfold damping;dsimp only [d];congr 2;ring
  have inv := TiltedFourier.inverse y bp dp (t-z)
  change (∫v : ℝ,f v)=_ at inv
  simpa only [form,inv,RCLike.re_eq_complex_re,Complex.ofReal_re] using integral_re fi

theorem normPoint (y : ℕ) (β t z h v : ℝ) :
    |integrand y β t z h v|≤ ‖characteristic y β v‖*damping (h^2/2) v := by
  have e : Real.exp (-(h*v)^2/2)=damping (h^2/2) v := by unfold damping;congr 1;ring
  rw [integrand,abs_mul,e,abs_of_pos (show 0<damping (h^2/2) v from Real.exp_pos _)]
  have proj := Complex.abs_re_le_norm (wave (v*(z-t))*characteristic y β v)
  rw [norm_mul,waveNorm,one_mul] at proj
  exact mul_le_mul_of_nonneg_right proj (Real.exp_pos _).le

def outside (R : ℝ) := {v : ℝ | R< |v|}
def inside (R : ℝ) := Set.Icc (-R) R

theorem outsideMeas (R : ℝ) : MeasurableSet (outside R) := measurableSet_lt measurable_const continuous_abs.measurable

theorem masked {d R : ℝ} (dp : 0<d) (rp : 0≤R) :
    (∫v : ℝ,(outside R).indicator (damping d) v)≤Real.exp (-d*R^2/2)*Real.sqrt (Real.pi/(d/2)) := by
  rw [integral_indicator (outsideMeas R)]
  exact GaussianIntegralTail.restricted dp rp (outsideMeas R) (fun _ hf => le_of_lt hf)

theorem slab {T : ℝ} (tp : 0≤T) (M : ℝ) :
    (∫v : ℝ,(inside T).indicator (fun _ => M) v)=2*T*M := by
  rw [inside,integral_indicator measurableSet_Icc,setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith only [tp] : -T ≤ T), smul_eq_mul]
  ring

theorem splitIntegral {f g : ℝ→ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫x : ℝ,(f+g) x)=(∫x : ℝ,f x)+(∫x : ℝ,g x) := integral_add hf hg

theorem assembled (y : ℕ) {β h : ℝ} (bp : 0<β) (hp : 0<h) (t z : ℝ)
    {A c W V T E M : ℝ} (ap : 0<A) (cp : 0<c) (wp : 0≤W) (wv : W≤V) (vt : V≤T)
    (ez : 0≤E) (mz : 0≤M)
    (centre : ∀v : ℝ,|v|≤W → |integrand y β t z h v-damping A v|≤E*damping A v)
    (inner : ∀v : ℝ,W< |v| → |v|≤V → ‖characteristic y β v‖≤damping c v)
    (outer : ∀v : ℝ,V< |v| → |v|≤T → ‖characteristic y β v‖≤M) :
    |2*Real.pi*density y β (h^2/2) (t-z)-Real.sqrt (Real.pi/A)|≤
      E*Real.sqrt (Real.pi/A)+Real.exp (-c*W^2/2)*Real.sqrt (Real.pi/(c/2))+
      2*T*M+Real.exp (-(h^2/2)*T^2/2)*Real.sqrt (Real.pi/((h^2/2)/2))+
      Real.exp (-A*W^2/2)*Real.sqrt (Real.pi/(A/2)) := by
  let d := h^2/2
  let F := integrand y β t z h
  let g := damping A
  let lo := (outside W).indicator (damping c)
  let mid := (inside T).indicator (fun _ => M)
  let hi := (outside T).indicator (damping d)
  let tail := (outside W).indicator g
  have dp : 0<d := by dsimp only [d];positivity
  have tp : 0≤T := wp.trans (wv.trans vt)
  have ig : Integrable g volume := integrable_exp_neg_mul_sq ap
  have ic : Integrable (damping c) volume := integrable_exp_neg_mul_sq cp
  have id' : Integrable (damping d) volume := integrable_exp_neg_mul_sq dp
  have ilo : Integrable lo volume := ic.indicator (outsideMeas W)
  have ihi : Integrable hi volume := id'.indicator (outsideMeas T)
  have itl : Integrable tail volume := ig.indicator (outsideMeas W)
  have imi : Integrable mid volume := integrable_indicator_iff measurableSet_Icc |>.mpr
    (integrableOn_const (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top))
  have fmeas : Measurable F := by
    change Measurable (fun v : ℝ => (wave (v*(z-t))*characteristic y β v).re*Real.exp (-(h*v)^2/2))
    have := measurableCF y β;unfold wave;fun_prop
  have cap (v : ℝ) : |F v|≤damping d v := (normPoint y β t z h v).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le (bounded y bp v))
  have iF : Integrable F volume := id'.mono' fmeas.aestronglyMeasurable (Filter.Eventually.of_forall cap)
  have h1 (v : ℝ) : damping d v≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dp.le) (sq_nonneg _))
  have short (v : ℝ) : |F v|≤ ‖characteristic y β v‖ :=
    (normPoint y β t z h v).trans (mul_le_of_le_one_right (norm_nonneg _) (h1 v))
  have all (v : ℝ) : |F v-g v|≤E*g v+lo v+mid v+hi v+tail v := by
    have nz (v : ℝ) : 0≤g v := (Real.exp_pos _).le
    have zlo : 0≤lo v := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    have zmid : 0≤mid v := indicator_nonneg (fun _ _ => mz) _
    have zhi : 0≤hi v := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    have ztail : 0≤tail v := indicator_nonneg (fun x _ => nz x) _
    have eg := mul_nonneg ez (nz v)
    by_cases small : |v|≤W
    · linarith only [centre v small,zlo,zmid,zhi,ztail]
    have ow : v∈outside W := lt_of_not_ge small
    have diff := abs_sub (F v) (g v)
    rw [abs_of_nonneg (nz v)] at diff
    have tg : tail v=g v := indicator_of_mem ow _
    by_cases lower : |v|≤V
    · have lg : lo v=damping c v := indicator_of_mem ow _
      linarith only [diff,short v,inner v ow lower,lg,tg,eg,zmid,zhi]
    by_cases upper : |v|≤T
    · have mg : mid v=M := Set.indicator_of_mem (s:=inside T) (abs_le.mp upper) _
      linarith only [diff,short v,outer v (lt_of_not_ge lower) upper,mg,tg,eg,zlo,zhi]
    have hg : hi v=damping d v := Set.indicator_of_mem (s:=outside T) (lt_of_not_ge upper) _
    linarith only [diff,cap v,hg,tg,eg,zlo,zmid]
  have i0 := ig.const_mul E
  have major := (((i0.add ilo).add imi).add ihi).add itl
  have bd := (norm_integral_le_integral_norm (fun v => F v-g v)).trans
    (integral_mono (iF.sub ig).norm major all)
  rw [integral_sub iF ig,Real.norm_eq_abs] at bd
  rw [splitIntegral (((i0.add ilo).add imi).add ihi) itl,splitIntegral ((i0.add ilo).add imi) ihi,
    splitIntegral (i0.add ilo) imi,splitIntegral i0 ilo,integral_const_mul] at bd
  change |(∫v : ℝ,integrand y β t z h v)-(∫v : ℝ,damping A v)|≤_ at bd
  rw [realInverse y bp hp t z,GaussianIntegralTail.total] at bd
  apply bd.trans
  dsimp only [g,lo,mid,hi,tail,d]
  rw [slab tp]
  exact add_le_add (add_le_add (add_le_add_left (add_le_add_right (masked cp wp) _) _) (masked dp tp)) (masked ap wp)

end TiltedIntegral
#print axioms TiltedIntegral.realInverse
#print axioms TiltedIntegral.assembled
