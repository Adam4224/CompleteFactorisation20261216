module

public import TiltedEuler
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Astra 6.2. Exact Gaussian smoothing identity for the original atoms
on the positive smooth integers. The inversion and sum interchange are explicit. -/
noncomputable section
namespace TiltedFourier
open Complex Real MeasureTheory Finset TiltedEuler RoundedPrimePhases
open scoped BigOperators Classical

def damping (d v : ℝ) := Real.exp (-d*v^2)
def kernel (d x : ℝ) := Real.sqrt (Real.pi/d)*Real.exp (-x^2/(4*d))
def density (y : ℕ) (β d x : ℝ) := (∑'m : Smooth y,prob y β m*kernel d (Real.log m.val-x))/(2*Real.pi)

theorem single {d : ℝ} (dp : 0<d) (x : ℝ) :
    (∫v : ℝ,wave (v*x)*(damping d v:ℂ))=(kernel d x:ℂ) := by
  have positive : 0<(d:ℂ).re := dp
  have src := fourierIntegral_gaussian positive (x:ℂ)
  calc
    _ = ∫v : ℝ,Complex.exp (I*(x:ℂ)*v)*Complex.exp (-(d:ℂ)*(v:ℂ)^2) := by
      apply integral_congr_ae
      filter_upwards with v
      simp only [wave,damping,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg]
      congr 2;ring
    _ = _ := by
      rw [src,kernel,Complex.ofReal_mul,Complex.ofReal_exp,Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (div_nonneg Real.pi_pos.le dp.le)]
      push_cast
      congr 2

theorem nonnegative (y : ℕ) {β : ℝ} (bp : 0<β) (m : Smooth y) : 0≤prob y β m :=
  div_nonneg (Real.exp_pos _).le (partitionPos y bp).le

theorem continuousWave : Continuous wave := by unfold wave;fun_prop

theorem inverse (y : ℕ) {β d : ℝ} (bp : 0<β) (dp : 0<d) (x : ℝ) :
    (∫v : ℝ,(wave (-v*x)*characteristic y β v)*(damping d v:ℂ))=
      ( (2*Real.pi*density y β d x:ℝ):ℂ) := by
  let obs := fun (m : Smooth y) (v : ℝ) => (prob y β m:ℂ)*(wave (v*(Real.log m.val-x))*(damping d v:ℂ))
  let major := fun (m : Smooth y) (v : ℝ) => prob y β m*damping d v
  have hu := normalized y bp
  have ob (m : Smooth y) : Continuous (obs m) := by
    dsimp only [obs,damping,wave];fun_prop
  have mass (v : ℝ) : HasSum (fun m : Smooth y => major m v) (damping d v) := by simpa only [one_mul] using hu.mul_right (damping d v)
  have val (v : ℝ) : HasSum (fun m : Smooth y => obs m v) ((wave (-v*x)*characteristic y β v)*(damping d v:ℂ)) := by
    have h := ((original y bp v).mul_left (wave (-v*x))).mul_right (damping d v:ℂ)
    convert h using 1
    funext m
    have expand : v*(Real.log m.val-x)= -v*x+v*Real.log m.val := by ring
    dsimp only [obs];rw [expand,waveAdd];ring
  have integ : Integrable (damping d) volume := integrable_exp_neg_mul_sq dp
  have total := hasSum_integral_of_dominated_convergence (μ:=volume) major
    (fun m => (ob m).aestronglyMeasurable)
    (fun m => Filter.Eventually.of_forall (fun v => by
      dsimp only [obs,major]
      simp only [norm_mul,waveNorm,one_mul,Complex.norm_real,Real.norm_eq_abs,
        _root_.abs_of_nonneg (nonnegative y bp m),_root_.abs_of_pos (show 0<damping d v from Real.exp_pos _),le_refl]))
    (Filter.Eventually.of_forall (fun v => (mass v).summable))
    (by simpa only [(mass _).tsum_eq] using integ)
    (Filter.Eventually.of_forall val)
  have values (m : Smooth y) : (∫v : ℝ,obs m v)=(prob y β m*kernel d (Real.log m.val-x):ℝ) := by
    dsimp only [obs]
    rw [integral_const_mul,single dp,Complex.ofReal_mul]
  rw [← total.tsum_eq]
  simp only [values]
  rw [←Complex.ofReal_tsum,density]
  congr 1
  field_simp [Real.pi_ne_zero]

end TiltedFourier
#print axioms TiltedFourier.single
#print axioms TiltedFourier.inverse
