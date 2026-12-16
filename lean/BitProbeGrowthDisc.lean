module

public import BitProbeGrowth
public import PerronRamp
public import PerronKernel
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Uniform logarithmic growth on discs around the Perron line. -/
noncomputable section
namespace BitProbeGrowth
open NumberField Metric PerronKernel
open PerronRamp (slope slopeRe)
open P2MW.S_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq.R4Z2a
  (absDiscr absDiscr_pos)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem discr_ge (K : Type) [Field K] [NumberField K] : 1 ≤ absDiscr K := by
  have pos := absDiscr_pos K
  unfold absDiscr at *
  have : 0 < |discr K| := by exact_mod_cast pos
  exact_mod_cast (show 1 ≤ |discr K| from this)

private theorem imag (v : ℝ) : |(slope 2 v).im| ≤ 8*|v| := by
  unfold PerronRamp.slope
  simp only [ Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im,
    Complex.ofReal_re, Complex.I_re, zero_mul, mul_one, add_zero, zero_add,
    abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem nearby {v : ℝ} {s : ℂ} (hs : s ∈ ball (slope 2 v) (131/128)) :
    31/32 < s.re ∧ ‖s - 1‖ ≤ 8 * weight v ∧ ‖s - 2‖ ≤ 8 * weight v ∧
    1 + |s.im| ≤ 8 * weight v := by
  have d : ‖s - slope 2 v‖ < 131/128 := by rwa [mem_ball, dist_eq_norm] at hs
  have a := Complex.abs_re_le_norm (s - slope 2 v)
  rw [Complex.sub_re, slopeRe, abs_le] at a
  have b := Complex.abs_im_le_norm (s - slope 2 v)
  rw [Complex.sub_im, abs_le] at b
  obtain ⟨l,r⟩ := abs_le.mp (imag v)
  have c : |s.im| ≤ 2+8*|v| := abs_le.mpr ⟨by linarith,by linarith⟩
  have e := Complex.norm_le_abs_re_add_abs_im (s-1)
  have f := Complex.norm_le_abs_re_add_abs_im (s-2)
  norm_num [Complex.sub_re, Complex.sub_im] at e f
  have e' : |s.re - 1| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have f' : |s.re - 2| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold weight
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {K : Type} [Field K] [NumberField K] {R f : ℂ → ℂ}

private theorem upper (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hfζ : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (hR : Differentiable ℂ R)
    (hRζ : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * dedekindZeta K s)
    {v : ℝ} {s : ℂ} (hs : s ∈ ball (slope 2 v) (131/128)) :
    ‖R s‖ ≤ 6 ^ Module.finrank ℚ K * (2 * absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A)) *
      (8 * weight v) ^ Module.finrank ℚ K * (8 * weight v) := by
  obtain ⟨r,u,t,b⟩ := nearby hs
  have hd := discr_ge K
  have wp := weightPos v
  have Dp := absDiscr_pos K
  have w1 : 1 ≤ 8 * weight v := by unfold weight; linarith [abs_nonneg v]
  by_cases le : s.re ≤ 3/2
  · have ne := AntRHScratch.sub_two_ne_zero_of_re_le s le
    calc
      ‖R s‖ = ‖R s / (s - 2)‖ * ‖s - 2‖ := by rw [← norm_mul, div_mul_cancel₀ _ ne]
      _ ≤ 6 ^ Module.finrank ℚ K *
          (absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A) +
            Real.exp ((Module.finrank ℚ K : ℝ) * A)) *
          (1 + |s.im|) ^ Module.finrank ℚ K * ‖s - 2‖ :=
        mul_le_mul_of_nonneg_right (stripBound hf hfζ hR hRζ s (by linarith) le) (norm_nonneg _)
      _ ≤ _ := by
        have q : absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A) +
            Real.exp ((Module.finrank ℚ K : ℝ) * A) ≤
            2 * absDiscr K * Real.exp ((Module.finrank ℚ K : ℝ) * A) := by
          nlinarith only [mul_le_mul_of_nonneg_right hd (Real.exp_pos ((Module.finrank ℚ K : ℝ) * A)).le]
        gcongr
  · rw [hRζ s (by linarith), norm_mul, mul_comm]
    refine mul_le_mul ((right K s (by linarith)).2.trans ?_) u (norm_nonneg _) (by positivity)
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w1))
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6)))
    exact le_mul_of_one_le_left (by positivity) (by linarith)

def B : ℝ := 400 + 2*A

theorem Bpos : 0 < B := by unfold B; linarith [A_nonneg]

private theorem log_arithmetic {d : ℕ} {D w : ℝ} (hD : 1 ≤ D) (hw : 1 ≤ w) :
    Real.log (6^d * (2*D*Real.exp ((d:ℝ)*A)) * (8*w)^d * (8*w)) - (-(d:ℝ)*A) <
      B * (1 + (d:ℝ) + Real.log D) * w ^ (1/256 : ℝ) := by
  have dp : 0 < D := by linarith
  have wp : 0 < w := by linarith
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have lp := Real.log_nonneg hD
  have ww := Real.one_le_rpow hw (by norm_num : (0:ℝ) ≤ 1/256)
  have ll := Real.log_le_rpow_div wp.le (by norm_num : (0:ℝ) < 1/256)
  have u : Real.log 6 ≤ 6 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have v : Real.log 8 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have l : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have dn : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have wz : 0 ≤ w ^ (1/256:ℝ) := by linarith
  have ap := A_nonneg
  unfold B
  nlinarith only [u,v,l,ll,ww,dn,lp, mul_le_mul_of_nonneg_left u dn,
    mul_le_mul_of_nonneg_left v dn, mul_le_mul_of_nonneg_left ll dn,
    mul_le_mul_of_nonneg_left ww dn, mul_le_mul_of_nonneg_left ww lp,
    mul_le_mul_of_nonneg_left ww (mul_nonneg dn ap),
    mul_nonneg ap wz, mul_nonneg (mul_nonneg ap lp) wz]

theorem size (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hfζ : ∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s)
    (hR : Differentiable ℂ R)
    (hRζ : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * dedekindZeta K s)
    {v : ℝ} {s : ℂ} (hs : s ∈ ball (slope 2 v) (131/128)) (hn : R s ≠ 0) :
    Real.log ‖R s‖ - Real.log ‖R (slope 2 v)‖ <
      B * (1 + (Module.finrank ℚ K:ℝ) + Real.log (absDiscr K)) * (weight v) ^ (1/256 : ℝ) := by
  have lo : Real.exp (-(Module.finrank ℚ K : ℝ)*A) ≤ ‖R (slope 2 v)‖ := by
    rw [hRζ _ (by rw [slopeRe]; norm_num), norm_mul]
    apply le_trans (right K (slope 2 v) (by rw [slopeRe]; norm_num)).1
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact le_trans (by rw [Complex.sub_re,slopeRe,Complex.one_re]; norm_num)
      (Complex.re_le_norm _)
  have l := Real.log_le_log (Real.exp_pos _) lo
  rw [Real.log_exp] at l
  exact lt_of_le_of_lt (sub_le_sub (Real.log_le_log (norm_pos_iff.mpr hn)
    (upper hf hfζ hR hRζ hs)) l)
    (log_arithmetic (discr_ge K) (by unfold weight; linarith [abs_nonneg v]))
end BitProbeGrowth
