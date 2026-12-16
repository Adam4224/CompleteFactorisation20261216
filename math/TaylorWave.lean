module

public import TiltedEuler
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! Astra 6.2. Fourth-order error for a real Fourier phase, uniform in the
unbounded geometric exponent, and the quadratic cosine deficit. -/
noncomputable section
namespace TaylorWave
open Complex Real MeasureTheory Set RoundedPrimePhases
open scoped Interval

def third (x : ℝ) : ℂ :=
  let z := (x:ℂ)*I
  1+z+z^2/2+z^3/6

theorem fourth (x : ℝ) : ‖wave x-third x‖≤|x|^4/24 := by
  let k := (x:ℂ)*I
  let z := fun t : ℝ => (1-(t:ℂ))*k
  let F := fun t : ℝ => Complex.exp ((t:ℂ)*k)*(1+z t+(z t*z t)/2+(z t*z t*z t)/6)
  let D := fun t : ℝ => Complex.exp ((t:ℂ)*k)*k^4*(1-(t:ℂ))^3/6
  have kd (t : ℝ) : HasDerivAt (fun t : ℝ => (t:ℂ)*k) k t := by
    simpa only [one_mul,Complex.ofReal_one,id_eq] using! ((hasDerivAt_id t).ofReal_comp.mul_const k)
  have zd (t : ℝ) : HasDerivAt z (-k) t := by
    simpa only [one_mul,neg_mul,Complex.ofReal_one,id_eq] using! (((hasDerivAt_id t).ofReal_comp.const_sub (1:ℂ)).mul_const k)
  have deriv (t : ℝ) : HasDerivAt F (D t) t := by
    have h := ((kd t).cexp).mul ((((zd t).const_add 1).add (((zd t).mul (zd t)).div_const 2)).add ((((zd t).mul (zd t)).mul (zd t)).div_const 6))
    convert h using 1
    simp only [D, z, Pi.add_apply, Pi.mul_apply]
    ring
  have cd : Continuous D := by
    have ct : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
    exact (((Complex.continuous_exp.comp (ct.mul continuous_const)).mul continuous_const).mul
      ((continuous_const.sub ct).pow 3)).div_const 6
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => deriv t) (cd.intervalIntegrable _ _)
  have n := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=D) (zero_le_one : (0:ℝ)≤1)
  have ends : F 1-F 0=wave x-third x := by simp [F,z,k,wave,third] <;> ring
  rw [e,ends] at n
  have point (t : ℝ) (ht : t∈uIcc 0 1) : ‖D t‖=|x|^4*(1-t)^3/6 := by
    rw [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] at ht
    have w : Complex.exp ((t:ℂ)*k)=wave (t*x) := by dsimp only [k,wave];push_cast;ring_nf
    dsimp only [D]
    rw [w,norm_div,norm_mul,norm_mul,waveNorm,one_mul,norm_pow,norm_pow,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,_root_.abs_of_nonneg (sub_nonneg.mpr ht.2)]
    simp [k,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [intervalIntegral.integral_congr point] at n
  have calcI : (∫t in (0:ℝ)..1,|x|^4*(1-t)^3/6)=|x|^4/24 := by
    let P := fun t : ℝ => -( |x|^4*(1-t)^4/24)
    have hd (t : ℝ) : HasDerivAt P (|x|^4*(1-t)^3/6) t := by
      have h := (((((hasDerivAt_id t).const_sub (1:ℝ)).pow 4).const_mul (|x|^4)).div_const 24).neg
      convert h using 1
      · funext q
        simp only [P, Pi.neg_apply, Pi.pow_apply, id_eq] <;> ring
      · norm_num [id_eq] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop (disch:=norm_num) : Continuous (fun t : ℝ => |x|^4*(1-t)^3/6)).intervalIntegrable _ _)]
    simp [P]
  rwa [calcI] at n

theorem cosine {t : ℝ} (h : |t|≤Real.pi) : 2*t^2/Real.pi^2≤1-Real.cos t := by
  let x := |t|/2
  have xp : 0≤x := div_nonneg (_root_.abs_nonneg t) (by norm_num)
  have top : x≤Real.pi/2 := by dsimp [x];linarith
  have j := Real.mul_le_sin xp top
  have p := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le) xp) j 2
  have id := Real.cos_two_mul x
  have sc := Real.sin_sq_add_cos_sq x
  have twice : 2*x=|t| := by dsimp [x];ring
  rw [twice,Real.cos_abs] at id
  have scale : (2/Real.pi*x)^2=t^2/Real.pi^2 := by dsimp [x];rw [mul_pow,div_pow,div_pow,_root_.sq_abs];ring
  rw [scale] at p
  linarith only [p,id,sc,show 2*t^2/Real.pi^2=2*(t^2/Real.pi^2) by ring]

end TaylorWave
#print axioms TaylorWave.fourth
#print axioms TaylorWave.cosine
