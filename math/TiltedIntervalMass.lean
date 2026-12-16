module

public import TiltedPhysicalDensity
public import TiltedSandwich
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-! Astra 6.2. A uniform local probability for the actual unsmoothed
smooth integers on a half-open logarithmic interval. -/
noncomputable section
namespace TiltedIntervalMass
open Real Set MeasureTheory Filter TiltedEuler TiltedFourier TiltedSandwich
open TiltedPhysicalDensity GaussianIntegralTail TiltedLimits TiltedPrimeBand
open scoped Classical ENNReal Topology

theorem densityContinuous (y : ℕ) {β d : ℝ} (bp : 0<β) (dp : 0<d) : Continuous (density y β d) := by
  let K := Real.sqrt (Real.pi/d)
  let f := fun (m : Smooth y) (x : ℝ) => prob y β m*kernel d (Real.log m.val-x)
  have co (m : Smooth y) : Continuous (f m) := by dsimp only [f,kernel];simp only [div_eq_mul_inv];fun_prop
  have sum := ((normalized y bp).mul_right K).summable
  have bound (m : Smooth y) (x : ℝ) : ‖f m x‖≤prob y β m*K := by
    dsimp only [f];rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (nonnegative y bp m) (kernelPositive _ _))]
    apply mul_le_mul_of_nonneg_left _ (nonnegative y bp m)
    apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (continuous_tsum co sum bound).div_const _

theorem integralError (y : ℕ) {β d C E l r : ℝ} (bp : 0<β) (dp : 0<d) (lr : l≤r)
    (bound : ∀x∈Ioc l r,|density y β d x-C|≤C*E) :
    |smoothed y β d l r-(r-l)*C|≤(r-l)*(C*E) := by
  let μ := volume.restrict (Ioc l r)
  have di : Integrable (density y β d) μ := (densityContinuous y bp dp).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ci (a : ℝ) : Integrable (fun _ : ℝ => a) μ := by
    change IntegrableOn (fun _ : ℝ => a) (Ioc l r)
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have upper := setIntegral_mono_on (di.sub (ci C)).norm (ci (C*E)) measurableSet_Ioc bound
  have dist := (norm_integral_le_integral_norm (μ:=μ) (fun x => density y β d x-C)).trans upper
  rw [integral_sub di (ci C)] at dist
  change |smoothed y β d l r-(∫_ in Ioc l r,C)|≤(∫_ in Ioc l r,C*E) at dist
  simpa only [setIntegral_const,Real.volume_real_Ioc_of_le lr,smul_eq_mul] using dist

theorem short (y : ℕ) {β d C E l w δ : ℝ} (bp : 0<β) (dp : 0<d) (cp : 0≤C)
    (ez : 0≤E) (dz : 0≤δ) (enough : 2*δ≤w)
    (bound : ∀x∈Ioc (l-δ) (l+w+δ),|density y β d x-C|≤C*E) :
    |mass y β l (l+w)-w*C|≤C*(w*E+2*δ*(1+E))+risk d δ := by
  have upper := integralError y bp dp (by linarith only [dz,enough] : l-δ≤l+w+δ) bound
  have lower := integralError y bp dp (by linarith only [enough] : l+δ≤l+w-δ)
    (fun x hx => bound x ⟨by linarith only [dz,hx.1],by linarith only [dz,hx.2]⟩)
  obtain ⟨sl,su⟩ := sandwich y bp dp dz l (l+w)
  have δp := mul_nonneg (mul_nonneg cp ez) dz
  apply abs_le.mpr
  constructor
  · nlinarith only [(abs_le.mp lower).1,sl,δp]
  · nlinarith only [(abs_le.mp upper).2,su]

theorem widths {u r : ℝ} (u2 : 2≤u) (log4 : 4*Real.log u≤eta u)
    (r0 : Real.exp (-(eta u))≤r) (r1 : r≤1/u) :
    let w := Real.log (1+r)
    0<w ∧ w≤r ∧ r/2≤w ∧ Real.exp (-2*eta u)≤w/u^3 := by
  intro w
  have up : 0<u := by linarith only [u2]
  have rp := (Real.exp_pos _).trans_le r0
  have ro : r≤1 := r1.trans ((div_le_iff₀ up).mpr (by linarith only [u2]))
  have pr : 0<1+r := by linarith only [rp]
  have wp : 0<w := Real.log_pos (by linarith only [rp])
  have high : w≤r := by have h := Real.log_le_sub_one_of_pos pr;dsimp only [w];linarith only [h]
  have low := Real.log_le_sub_one_of_pos (inv_pos.mpr pr)
  rw [Real.log_inv,inv_eq_one_div] at low
  have lr : r/(1+r)≤w := by
    have h : r/(1+r)=1-1/(1+r) := by field_simp [pr.ne'] <;> ring
    rw [h];dsimp only [w];linarith only [low]
  have half : r/2≤w := (div_le_div_of_nonneg_left rp.le pr (by linarith only [ro])).trans lr
  have four := Real.exp_le_exp.mpr log4
  rw [show (4:ℝ)*Real.log u=(4:ℕ)*Real.log u by norm_num,Real.exp_nat_mul,Real.exp_log up] at four
  have n := mul_le_mul_of_nonneg_right u2 (pow_nonneg up.le 3)
  have cap : 2*u^3≤Real.exp (eta u) := (n.trans_eq (by ring)).trans four
  have e := mul_le_mul_of_nonneg_left cap (Real.exp_pos (-2*eta u)).le
  rw [←Real.exp_add,show -2*eta u+eta u= -(eta u) by ring] at e
  refine ⟨wp,high,half,(le_div_iff₀ (pow_pos up _)).mpr ?_⟩
  nlinarith only [e,r0,half]

theorem riskBound {u s w : ℝ} (ul : 2048≤u) (sp : 0<s) (sv : s≤u^5)
    (wp : 0<w) (wmin : Real.exp (-(eta u))≤2*w) :
    risk ((w/u^3)^2/2) (w/u)≤scale s*w/u := by
  have up : 0<u := by linarith only [ul]
  have u1 : 1≤u := by linarith only [ul]
  have et : eta u≤u := by dsimp only [eta];simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le u1 (by norm_num : (3/5:ℝ)≤1)
  have dd : -(w/u)^2/(8*((w/u^3)^2/2))= -(u^4/4) := by field_simp [up.ne',wp.ne'] <;> ring
  have k := Real.sqrt_le_left (by norm_num : (0:ℝ)≤3) |>.mpr (by linarith only [Real.pi_le_four] : 2*Real.pi≤(3:ℝ)^2)
  have kp := Real.sqrt_pos.mpr (show 0<2*Real.pi by positivity)
  have k2 := Real.sqrt_le_left (by norm_num : (0:ℝ)≤2) |>.mpr (by norm_num : (2:ℝ)≤2^2)
  have poly := mul_le_mul_of_nonneg_left sv up.le
  have u6 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos up) (by norm_num : (0:ℝ)≤6))
  rw [show (6:ℝ)*Real.log u=(6:ℕ)*Real.log u by norm_num,Real.exp_nat_mul,Real.exp_log up] at u6
  have e12 : 12≤Real.exp u := by linarith only [ul,Real.add_one_le_exp u]
  have ep := mul_le_mul e12 u6 (pow_nonneg up.le 6) (Real.exp_pos _).le
  rw [←Real.exp_add] at ep
  have u3 : (32:ℝ)≤u^3 := (by norm_num : (32:ℝ)≤(2048:ℝ)^3).trans (pow_le_pow_left₀ (by norm_num) ul 3)
  have u4 := mul_le_mul_of_nonneg_right u3 up.le
  have fall := Real.exp_le_exp.mpr (by nlinarith only [u4,et] : u+6*(u-1)+ -(u^4/4)≤ -(eta u))
  rw [Real.exp_add] at fall
  have consume := mul_le_mul_of_nonneg_right ep (Real.exp_pos (-(u^4/4))).le
  have small := consume.trans (fall.trans wmin)
  have csm := mul_le_mul k poly (mul_nonneg up.le sp.le) (by norm_num : (0:ℝ)≤3)
  have constants := mul_le_mul k2 csm (mul_nonneg kp.le (mul_nonneg up.le sp.le)) (by norm_num : (0:ℝ)≤2)
  have aa := mul_le_mul_of_nonneg_right constants (Real.exp_pos (-(u^4/4))).le
  rw [risk,dd,scale,one_div_mul_eq_div,le_div_iff₀ up,le_div_iff₀ (mul_pos kp sp)]
  nlinarith only [aa,small]

end TiltedIntervalMass
#print axioms TiltedIntervalMass.short
#print axioms TiltedIntervalMass.riskBound
