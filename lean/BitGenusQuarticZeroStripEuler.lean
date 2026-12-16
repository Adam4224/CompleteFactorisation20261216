module

public import BitGenusQuarticZeroStripBoundary
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-! Astra 6.2. The 3--4--1 inequality for the geometric Euler factors
and its passage to their convergent product. -/
noncomputable section
namespace BitGenusQuarticZeroStripEuler

open Filter BitGenusQuarticZeroStripBoundary
open scoped BigOperators Topology

def argument (r θ : ℝ) : ℂ := (r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)

def factor (r θ : ℝ) : ℂ := (1-argument r θ)⁻¹

private theorem argument_norm {r : ℝ} (hr : 0≤r) (θ : ℝ) : ‖argument r θ‖=r := by
  rw [argument,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I,mul_one]

private theorem factor_pos {r : ℝ} (hr : 0≤r) (r1 : r<1) (θ : ℝ) : 0<‖factor r θ‖ := by
  apply norm_pos_iff.mpr
  apply inv_ne_zero
  intro e
  have h : argument r θ=1 := (sub_eq_zero.mp e).symm
  have q := congrArg norm h
  rw [argument_norm hr,norm_one] at q
  exact r1.ne q

private theorem term_re (r θ : ℝ) (n : ℕ) :
    ((argument r θ)^n/(n:ℂ)).re = (r^n/(n:ℝ))*Real.cos ((n:ℝ)*θ) := by
  have power : (argument r θ)^n =
      ((r^n:ℝ):ℂ)*Complex.exp ((((n:ℝ)*θ:ℝ):ℂ)*Complex.I) := by
    rw [argument,mul_pow,←Complex.ofReal_pow,←Complex.exp_nat_mul]
    simp only [Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  rw [power,div_eq_mul_inv,mul_right_comm,←Complex.ofReal_natCast,←Complex.ofReal_inv,
    ←Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,div_eq_mul_inv]

private theorem hasSum_log_factor {r : ℝ} (hr : 0≤r) (r1 : r<1) (θ : ℝ) :
    HasSum (fun n : ℕ => (r^n/(n:ℝ))*Real.cos ((n:ℝ)*θ)) (Real.log ‖factor r θ‖) := by
  have h := Complex.hasSum_taylorSeries_neg_log (show ‖argument r θ‖<1 by rwa [argument_norm hr])
  have hm := h.mapL Complex.reCLM
  change HasSum (fun n : ℕ => ((argument r θ)^n/(n:ℂ)).re)
    (-Complex.log (1-argument r θ)).re at hm
  simp only [term_re,Complex.neg_re,Complex.log_re] at hm
  simpa only [factor,norm_inv,Real.log_inv] using hm

theorem local_three_four_one {r : ℝ} (hr : 0≤r) (r1 : r<1) (θ : ℝ) :
    1≤‖factor r 0‖^3*‖factor r θ‖^4*‖factor r (2*θ)‖ := by
  have h := ((hasSum_log_factor hr r1 0).mul_left (3:ℝ)).add
    ((hasSum_log_factor hr r1 θ).mul_left (4:ℝ)) |>.add (hasSum_log_factor hr r1 (2*θ))
  have hn : 0≤3*Real.log ‖factor r 0‖+4*Real.log ‖factor r θ‖+
      Real.log ‖factor r (2*θ)‖ := by
    rw [←h.tsum_eq]
    apply tsum_nonneg
    intro n
    have n0 : 0≤r^n/(n:ℝ) := div_nonneg (pow_nonneg hr _) (Nat.cast_nonneg _)
    have c : 0≤3+4*Real.cos ((n:ℝ)*θ)+Real.cos ((n:ℝ)*(2*θ)) := by
      rw [show (n:ℝ)*(2*θ)=2*((n:ℝ)*θ) by ring,Real.cos_two_mul]
      nlinarith only [sq_nonneg (1+Real.cos ((n:ℝ)*θ))]
    simpa only [mul_zero,Real.cos_zero,mul_one] using
      (show 0≤3*(r^n/(n:ℝ))+4*((r^n/(n:ℝ))*Real.cos ((n:ℝ)*θ))+
          (r^n/(n:ℝ))*Real.cos ((n:ℝ)*(2*θ)) from by
        nlinarith only [mul_nonneg n0 c])
  have p₀ := factor_pos hr r1 0
  have p₁ := factor_pos hr r1 θ
  have p₂ := factor_pos hr r1 (2*θ)
  apply (Real.log_le_log_iff zero_lt_one (mul_pos (mul_pos (pow_pos p₀ _) (pow_pos p₁ _)) p₂)).mp
  rw [Real.log_one,Real.log_mul (mul_ne_zero (pow_ne_zero _ p₀.ne') (pow_ne_zero _ p₁.ne')) p₂.ne',
    Real.log_mul (pow_ne_zero _ p₀.ne') (pow_ne_zero _ p₁.ne'),Real.log_pow,Real.log_pow]
  exact hn

theorem threeFourOne_of_euler {ι : Type*} (N : ι→ℝ) (norm_gt_one : ∀ i,1<N i)
    (Z : ℂ→ℂ)
    (euler : ∀ s t : ℝ, 1<s → HasProd
      (fun i => factor ((N i)^(-s)) (-t*Real.log (N i))) (Z (vertical s t)))
    (s t : ℝ) (hs : 1<s) :
    1≤‖Z (s:ℂ)‖^3*‖Z (vertical s t)‖^4*‖Z (vertical s (2*t))‖ := by
  classical
  have h0 := euler s 0 hs
  have h1 := euler s t hs
  have h2 := euler s (2*t) hs
  change Tendsto (fun a : Finset ι => ∏ i∈a, factor ((N i)^(-s)) (-0*Real.log (N i)))
    atTop (𝓝 (Z (vertical s 0))) at h0
  change Tendsto (fun a : Finset ι => ∏ i∈a, factor ((N i)^(-s)) (-t*Real.log (N i)))
    atTop (𝓝 (Z (vertical s t))) at h1
  change Tendsto (fun a : Finset ι => ∏ i∈a, factor ((N i)^(-s)) (-(2*t)*Real.log (N i)))
    atTop (𝓝 (Z (vertical s (2*t)))) at h2
  have e : vertical s 0=(s:ℂ) := by simp [vertical]
  rw [e] at h0
  apply ge_of_tendsto (((h0.norm.pow 3).mul (h1.norm.pow 4)).mul h2.norm)
  apply Filter.Eventually.of_forall
  intro a
  simp only [Pi.mul_apply,Pi.pow_apply,norm_prod,neg_zero,zero_mul]
  rw [←Finset.prod_pow,←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  rw [show (1:ℝ)=∏ _i∈a, (1:ℝ) by simp]
  apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
  intro i _
  have p := zero_lt_one.trans (norm_gt_one i)
  have r0 := Real.rpow_nonneg p.le (-s)
  have r1 := Real.rpow_lt_one_of_one_lt_of_neg (norm_gt_one i) (neg_lt_zero.mpr (zero_lt_one.trans hs))
  rw [show -(2*t)*Real.log (N i)=2*(-t*Real.log (N i)) by ring]
  exact local_three_four_one r0 r1 _

theorem right_of_threeFourOne (Z : ℂ→ℂ)
    (h : ∀ s t : ℝ, 1<s →
      1≤‖Z (s:ℂ)‖^3*‖Z (vertical s t)‖^4*‖Z (vertical s (2*t))‖)
    {z : ℂ} (hz : 1<z.re) : Z z≠0 := by
  intro e
  have form : vertical z.re z.im=z := by
    apply Complex.ext
    all_goals simp [vertical,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have b := h z.re z.im hz
  simp [form,e] at b
  norm_num at b

end BitGenusQuarticZeroStripEuler

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripEuler.threeFourOne_of_euler
