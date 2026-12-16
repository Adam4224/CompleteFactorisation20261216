module

public import TiltedFourier
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! Astra 6.2. Explicit bounds for the mass outside any displaced Gaussian
interval, with the exact constants in the smoothing sandwich. -/
noncomputable section
namespace GaussianIntegralTail
open MeasureTheory Set TiltedFourier
open scoped Classical ENNReal

theorem total (d : ℝ) : (∫v : ℝ,damping d v)=Real.sqrt (Real.pi/d) := integral_gaussian d

theorem envelope {d R x : ℝ} (dp : 0≤d) (rp : 0≤R) (far : R≤|x|) :
    damping d x≤Real.exp (-d*R^2/2)*damping (d/2) x := by
  rw [damping,damping,←Real.exp_add,Real.exp_le_exp]
  have square := pow_le_pow_left₀ rp far 2
  rw [sq_abs] at square
  nlinarith only [mul_le_mul_of_nonneg_left square dp]

theorem restricted {d R : ℝ} (dp : 0<d) (rp : 0≤R) {s : Set ℝ} (hs : MeasurableSet s)
    (far : ∀v∈s,R≤|v|) :
    (∫v in s,damping d v)≤Real.exp (-d*R^2/2)*Real.sqrt (Real.pi/(d/2)) := by
  have di : Integrable (damping d) volume := integrable_exp_neg_mul_sq dp
  have half : Integrable (damping (d/2)) volume := integrable_exp_neg_mul_sq (by positivity)
  let C := Real.exp (-d*R^2/2)
  have hi := half.const_mul C
  apply (setIntegral_mono_on di.integrableOn hi.integrableOn hs (fun x hx => envelope dp.le rp (far x hx))).trans
  have e := setIntegral_le_integral (s:=s) hi (Filter.Eventually.of_forall (fun v => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  simpa only [integral_const_mul,total] using e

theorem kernelForm (d x : ℝ) :
    kernel d x=Real.sqrt (Real.pi/d)*damping (1/(4*d)) x := by
  unfold kernel damping;congr 2;ring

theorem kernelIntegrable {d : ℝ} (dp : 0<d) (a : ℝ) : Integrable (fun x => kernel d (a-x)) volume := by
  have h : Integrable (damping (1/(4*d))) volume := integrable_exp_neg_mul_sq (by positivity)
  simpa only [kernelForm] using (h.const_mul (Real.sqrt (Real.pi/d))).comp_sub_left a

theorem kernelPositive (d x : ℝ) : 0≤kernel d x := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem kernelTotal {d : ℝ} (dp : 0<d) (a : ℝ) : (∫x : ℝ,kernel d (a-x))=2*Real.pi := by
  rw [integral_sub_left_eq_self];simp_rw [kernelForm]
  rw [integral_const_mul,total,←Real.sqrt_mul (div_nonneg Real.pi_pos.le dp.le)]
  have e : Real.pi/d*(Real.pi/(1/(4*d)))=(2*Real.pi)^2 := by field_simp [dp.ne'] <;> ring
  rw [e,Real.sqrt_sq (by positivity)]

theorem kernelTail {d R : ℝ} (dp : 0<d) (rp : 0≤R) (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (far : ∀x∈s,R≤|a-x|) :
    (∫x in s,kernel d (a-x))≤(2*Real.pi)*(Real.sqrt 2*Real.exp (-R^2/(8*d))) := by
  let b := 1/(4*d)
  let K := Real.sqrt (Real.pi/d)
  let C := Real.exp (-b*R^2/2)
  have bp : 0<b := by dsimp only [b];positivity
  have kz : 0≤K := Real.sqrt_nonneg _
  have hi : Integrable (damping (b/2)) volume := integrable_exp_neg_mul_sq (by positivity)
  have major := (hi.comp_sub_left a).const_mul (K*C)
  have localBound (x) (hx : x∈s) : kernel d (a-x)≤K*C*damping (b/2) (a-x) := by
    rw [kernelForm,mul_assoc];exact mul_le_mul_of_nonneg_left (envelope bp.le rp (far x hx)) kz
  apply (setIntegral_mono_on (kernelIntegrable dp a).integrableOn major.integrableOn hs localBound).trans
  have bound := setIntegral_le_integral (s:=s) major (Filter.Eventually.of_forall
    (fun x => mul_nonneg (mul_nonneg kz (Real.exp_pos _).le) (Real.exp_pos _).le))
  apply bound.trans_eq
  rw [integral_const_mul,integral_sub_left_eq_self,total]
  have prod : K*Real.sqrt (Real.pi/(b/2))=(2*Real.pi)*Real.sqrt 2 := by
    rw [←Real.sqrt_sq (show 0≤2*Real.pi by positivity),←Real.sqrt_mul (sq_nonneg _)]
    dsimp only [K,b];rw [←Real.sqrt_mul (div_nonneg Real.pi_pos.le dp.le)]
    congr 1;field_simp [dp.ne'] <;> ring
  have expEq : -b*R^2/2= -R^2/(8*d) := by dsimp only [b];ring
  dsimp only [C];rw [expEq];nlinarith only [congrArg (fun t : ℝ => t*Real.exp (-R^2/(8*d))) prod]

end GaussianIntegralTail
#print axioms GaussianIntegralTail.restricted
#print axioms GaussianIntegralTail.kernelTotal
#print axioms GaussianIntegralTail.kernelTail
