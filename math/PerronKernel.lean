module

public import SmoothPerron
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

/-! Astra 6.2. Uniform estimates for the difference of the two endpoint
kernels. All heights are controlled on the actual line of integration. -/
noncomputable section
namespace PerronKernel
open MeasureTheory Complex Filter Set SmoothPerron
open scoped Topology

def weight (t : ℝ) := 1+|t|
def density (η t : ℝ) := (weight t)^(-1-η)

theorem weightPos (t : ℝ) : 0<weight t := by unfold weight;positivity

theorem poleDistance {σ : ℝ} (half : 1/2≤σ) (t : ℝ) :
    weight t≤4*‖PerronRamp.slope σ t‖ := by
  let c := PerronRamp.slope σ t
  have re := Complex.abs_re_le_norm c
  have im := Complex.abs_im_le_norm c
  have c₁ : c.re=σ := PerronRamp.slopeRe _ _
  have c₂ : c.im=2*Real.pi*t := by simp [c,PerronRamp.slope,Complex.mul_im]
  rw [c₁,_root_.abs_of_nonneg (by linarith : 0≤σ)] at re
  rw [c₂,abs_mul,_root_.abs_of_nonneg (by positivity : 0≤2*Real.pi)] at im
  have scale := le_mul_of_one_le_left (_root_.abs_nonneg t) (by linarith [Real.two_le_pi] : 1≤2*Real.pi)
  change 1+|t|≤4*‖c‖
  linarith only [half,re,im,scale]

def expLine (c : ℂ) (x : ℝ) := Complex.exp (c*(x:ℂ))
theorem expNorm (c : ℂ) (x : ℝ) : ‖expLine c x‖=Real.exp (c.re*x) := by
  simp [expLine,Complex.norm_exp,Complex.mul_re]

theorem expDiff (c : ℂ) (cs : 0≤c.re) {a b : ℝ} (ab : b≤a) :
    ‖expLine c a-expLine c b‖≤(‖c‖*Real.exp (c.re*a))*(a-b) := by
  have deriv (x : ℝ) : HasDerivAt (expLine c) (expLine c x*c) x := by
    change HasDerivAt (fun u : ℝ => Complex.exp (c*(u:ℂ))) _ x
    simpa [expLine] using (((hasDerivAt_id x).ofReal_comp.const_mul c).cexp)
  apply norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (deriv x).hasDerivWithinAt) _ a ⟨ab,le_rfl⟩
  intro x hx
  rw [norm_mul,expNorm,mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le cs)) (norm_nonneg _)

theorem twoEstimates {σ a b : ℝ} (half : 1/2≤σ) (ab : b≤a) (t : ℝ) :
    ‖kernel σ a t-kernel σ b t‖≤4*Real.exp (σ*a)*(a-b)/weight t ∧
    ‖kernel σ a t-kernel σ b t‖≤32*Real.exp (σ*a)/(weight t)^2 := by
  let c := PerronRamp.slope σ t
  have pos : 0<σ := by linarith only [half]
  have cr : c.re=σ := PerronRamp.slopeRe _ _
  have cp : 0<‖c‖ := norm_pos_iff.mpr (PerronRamp.nonzero (by rwa [cr]))
  have wt := weightPos t
  have dist : weight t≤4*‖c‖ := poleDistance half t
  have f : ‖PerronRamp.frequency σ t‖=(‖c‖^2)⁻¹ := by rw [PerronRamp.frequency,norm_inv,norm_pow]
  have eq : ‖kernel σ a t-kernel σ b t‖=‖expLine c a-expLine c b‖/(‖c‖^2) := by
    rw [kernel,kernel,←sub_mul,norm_mul,f,div_eq_mul_inv];rfl
  rw [eq]
  have eb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ab pos.le)
  have cap := norm_sub_le (expLine c a) (expLine c b)
  rw [expNorm,expNorm,cr] at cap
  have small := expDiff c (cr ▸ pos.le) ab
  rw [cr] at small
  constructor
  · apply (div_le_div_of_nonneg_right small (sq_nonneg _)).trans
    rw [show ‖c‖*Real.exp (σ*a)*(a-b)/‖c‖^2=(Real.exp (σ*a)*(a-b))/‖c‖ by generalize ‖c‖=v at cp ⊢;field_simp [cp.ne'] <;> ring]
    rw [div_le_div_iff₀ cp wt]
    nlinarith only [mul_le_mul_of_nonneg_left dist (mul_nonneg (Real.exp_pos (σ*a)).le (sub_nonneg.mpr ab))]
  · have up : ‖expLine c a-expLine c b‖≤2*Real.exp (σ*a) := by linarith only [cap,eb]
    apply (div_le_div_of_nonneg_right up (sq_nonneg _)).trans
    rw [div_le_div_iff₀ (sq_pos_of_pos cp) (sq_pos_of_pos wt)]
    have sd := pow_le_pow_left₀ wt.le dist 2
    nlinarith only [mul_le_mul_of_nonneg_left sd (Real.exp_pos (σ*a)).le]

theorem interpolate {N C v κ : ℝ} (low : N≤C) (high : N≤C*v) (cz : 0≤C)
    (vp : 0<v) (kz : 0≤κ) (ko : κ≤1) : N≤C*v^κ := by
  rcases le_total v 1 with h|h
  · apply high.trans (mul_le_mul_of_nonneg_left _ cz)
    simpa using (Real.rpow_le_rpow_of_exponent_ge vp h ko)
  · exact low.trans (le_mul_of_one_le_right cz (Real.one_le_rpow h kz))

theorem envelope {σ a b η : ℝ} (half : 1/2≤σ) (ab : b<a) (ep : 0<η) (eo : 2*η≤1) (t : ℝ) :
    ‖kernel σ a t-kernel σ b t‖≤
      (4*8^(2*η))*(Real.exp (σ*a)*(a-b)*(a-b)^(-(2*η)))*(weight t)^(-1-2*η) := by
  let h := a-b
  let w := weight t
  have hp : 0<h := sub_pos.mpr ab
  have wp : 0<w := weightPos t
  obtain ⟨lo,hi⟩ := twoEstimates half ab.le t
  change _ ≤ 4*Real.exp (σ*a)*h/w at lo
  change _ ≤ 32*Real.exp (σ*a)/w^2 at hi
  have id : 32*Real.exp (σ*a)/w^2=(4*Real.exp (σ*a)*h/w)*(8/(h*w)) := by field_simp [wp.ne',hp.ne'] <;> ring
  rw [id] at hi
  apply (interpolate lo hi (by positivity) (by positivity) (by positivity) eo).trans_eq
  change _=(4*8^(2*η))*(Real.exp (σ*a)*h*h^(-(2*η)))*w^(-1-2*η)
  rw [Real.div_rpow (by norm_num) (mul_nonneg hp.le wp.le),Real.mul_rpow hp.le wp.le,
    Real.rpow_neg hp.le,sub_eq_add_neg (-1:ℝ),Real.rpow_add wp,Real.rpow_neg_one,Real.rpow_neg wp.le]
  ring

theorem densityIntegral {η : ℝ} (ep : 0<η) : (∫ t,density η t)=2/η := by
  let f := fun x : ℝ => (1+x)^(-η)/(-η)
  let d := fun x : ℝ => (1+x)^(-1-η)
  have deriv (x : ℝ) (hx : x∈Ici 0) : HasDerivAt f (d x) x := by
    have p : 0<1+x := by linarith only [mem_Ici.mp hx]
    have h := (((hasDerivAt_id x).const_add 1).rpow_const (p := -η) (Or.inl p.ne')).div_const (-η)
    change HasDerivAt (fun z : ℝ => (1+z)^(-η)/(-η)) _ x at h
    apply h.congr_deriv
    dsimp [d];rw [show -η-1= -1-η by ring]
    field_simp [ep.ne']
  have lim : Tendsto f atTop (𝓝 0) := by
    have shifted : Tendsto (fun x : ℝ => 1+x) atTop atTop := tendsto_atTop_add_const_left atTop 1 tendsto_id
    simpa only [f,zero_div,Function.comp_def] using ((tendsto_rpow_neg_atTop ep).comp shifted).div_const (-η)
  have half := integral_Ioi_of_hasDerivAt_of_nonneg' deriv (fun x hx => Real.rpow_nonneg (by linarith only [mem_Ioi.mp hx]) _) lim
  change (∫ t,d |t|)=_
  rw [integral_comp_abs,half]
  simp [f,div_eq_mul_inv,inv_neg]

theorem densityIntegrable {η : ℝ} (ep : 0<η) : Integrable (density η) := by
  by_contra h
  have zero := integral_undef h
  rw [densityIntegral ep] at zero
  exact (ne_of_gt (div_pos (by norm_num) ep)) zero

end PerronKernel
#print axioms PerronKernel.envelope
#print axioms PerronKernel.densityIntegral
