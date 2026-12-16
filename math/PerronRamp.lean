module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Fourier inversion of the continuous exponential ramp
at all real arguments, including the integer cutoff endpoints. -/
noncomputable section
namespace PerronRamp
open Complex MeasureTheory Filter Set
open scoped Topology FourierTransform

def decay (c : ℂ) (x : ℝ) := Complex.exp (-c*(x:ℂ))
def edge (c : ℂ) (x : ℝ) := (x:ℂ)*decay c x
def primitive (c : ℂ) (x : ℝ) := -edge c x/c-decay c x/c^2
def slope (σ t : ℝ) : ℂ := (σ:ℂ)+((2*Real.pi*t:ℝ):ℂ)*I
def frequency (σ t : ℝ) := ((slope σ t)^2)⁻¹
def ramp (σ x : ℝ) : ℂ := ((max x 0:ℝ):ℂ)*decay (σ:ℂ) x

theorem normDecay (c : ℂ) (x : ℝ) : ‖decay c x‖=Real.exp (-c.re*x) := by
  simp [decay,Complex.norm_exp,Complex.mul_re]

theorem edgeIntegrable {c : ℂ} (cp : 0<c.re) : IntegrableOn (edge c) (Ioi 0) := by
  have H : IntegrableOn (fun x : ℝ => x*Real.exp (-c.re*x)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := 1) (by norm_num) (by norm_num) cp
  have hc : Continuous (edge c) := by unfold edge decay;fun_prop
  apply H.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have pos : 0≤x := (mem_Ioi.mp hx).le
  simp only [edge,norm_mul,normDecay,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg pos,le_refl]

theorem slopeRe (σ t : ℝ) : (slope σ t).re=σ := by simp [slope,Complex.mul_re]
theorem nonzero {c : ℂ} (cp : 0<c.re) : c≠0 := by rintro rfl;simp at cp

theorem primitiveDeriv {c : ℂ} (cp : 0<c.re) (x : ℝ) :
    HasDerivAt (primitive c) (edge c x) x := by
  have hd : HasDerivAt (decay c) (decay c x*(-c)) x := by
    change HasDerivAt (fun u : ℝ => Complex.exp (-c*(u:ℂ))) _ x
    simpa [decay] using (((hasDerivAt_id x).ofReal_comp.const_mul (-c)).cexp)
  have he := (hasDerivAt_id x).ofReal_comp.mul hd
  apply (((he.neg.div_const c).sub (hd.div_const (c^2))).congr_deriv ?_)
  dsimp [edge];field_simp [nonzero cp];ring

theorem limits {c : ℂ} (cp : 0<c.re) :
    Tendsto (decay c) atTop (𝓝 0) ∧ Tendsto (edge c) atTop (𝓝 0) := by
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [normDecay]
    simpa only [Real.rpow_zero,one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c.re cp
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c.re cp).congr'
    filter_upwards [Ici_mem_atTop (0:ℝ)] with x hx
    simp only [Real.rpow_one,edge,norm_mul,normDecay,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (mem_Ici.mp hx)]

theorem transformHalf {c : ℂ} (cp : 0<c.re) : (∫ x in Ioi 0,edge c x)=(c^2)⁻¹ := by
  obtain ⟨hd,he⟩ := limits cp
  have lim : Tendsto (primitive c) atTop (𝓝 0) := by
    change Tendsto (fun x => -edge c x / c - decay c x / c^2) atTop (𝓝 0)
    simpa only [neg_zero,zero_div,sub_zero] using (he.neg.div_const c).sub (hd.div_const (c^2))
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => primitiveDeriv cp x) (edgeIntegrable cp) lim
  simpa [primitive,edge,decay,one_div] using H

theorem rampIndicator (σ : ℝ) : ramp σ=(Ioi (0:ℝ)).indicator (edge (σ:ℂ)) := by
  funext x
  by_cases h : 0<x
  · simp [ramp,edge,indicator_of_mem (mem_Ioi.mpr h),max_eq_left h.le]
  · simp [ramp,edge,indicator_of_notMem (show x∉Ioi 0 from h),max_eq_right (le_of_not_gt h)]

theorem transform (σ : ℝ) (sp : 0<σ) (t : ℝ) : 𝓕 (ramp σ) t=frequency σ t := by
  rw [Real.fourier_eq']
  have eq : (fun x : ℝ => Complex.exp ((↑(-2*Real.pi*inner ℝ x t):ℂ)*I) • ramp σ x)=
      (Ioi (0:ℝ)).indicator (edge (slope σ t)) := by
    funext x
    by_cases h : 0<x
    · rw [indicator_of_mem (mem_Ioi.mpr h)]
      simp only [ramp,max_eq_left h.le,edge,decay,smul_eq_mul]
      rw [mul_left_comm,←Complex.exp_add];congr 2
      change _+_= -((σ:ℂ)+_)*_
      rw [Real.inner_apply]
      push_cast;ring
    · rw [indicator_of_notMem (show x∉Ioi 0 from h)]
      simp [ramp,max_eq_right (le_of_not_gt h)]
  rw [eq,integral_indicator measurableSet_Ioi]
  exact transformHalf (by simpa [slopeRe] using sp)

theorem normFreq (σ t : ℝ) : ‖frequency σ t‖=(σ^2+(2*Real.pi*t)^2)⁻¹ := by
  rw [frequency,norm_inv,norm_pow,Complex.sq_norm,Complex.normSq_apply]
  simp [slope,Complex.mul_re,Complex.mul_im,pow_two]

theorem freqIntegrable {σ : ℝ} (sp : 0<σ) (so : σ≤2) : Integrable (frequency σ) := by
  have sc : Continuous (slope σ) := by unfold slope;fun_prop
  have hc : Continuous (frequency σ) := (sc.pow 2).inv₀ (fun t => pow_ne_zero _ (nonzero (by rwa [slopeRe])))
  apply (integrable_inv_one_add_sq.const_mul ((σ^2)⁻¹)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  rw [normFreq,←mul_inv]
  apply inv_anti₀ (by positivity)
  have p : 2≤2*Real.pi := by linarith [Real.two_le_pi]
  have sqp := mul_self_le_mul_self (le_of_lt sp) (so.trans p)
  nlinarith only [mul_le_mul_of_nonneg_right sqp (sq_nonneg t)]

theorem inverse {σ : ℝ} (sp : 0<σ) (so : σ≤2) (z : ℝ) :
    (∫ t : ℝ,Complex.exp ((↑(2*Real.pi*inner ℝ t z):ℂ)*I) * frequency σ t)=ramp σ z := by
  have h := (edgeIntegrable (c := (σ:ℂ)) sp).integrable_indicator measurableSet_Ioi
  rw [←rampIndicator] at h
  have ff : 𝓕 (ramp σ)=frequency σ := funext (transform σ sp)
  have cont : Continuous (ramp σ) := by unfold ramp decay;fun_prop
  have eq := h.fourierInv_fourier_eq (ff ▸ freqIntegrable sp so) (cont.continuousAt (x := z))
  rw [ff,Real.fourierInv_eq'] at eq
  simpa only [smul_eq_mul] using eq

end PerronRamp
#print axioms PerronRamp.transformHalf
#print axioms PerronRamp.inverse
