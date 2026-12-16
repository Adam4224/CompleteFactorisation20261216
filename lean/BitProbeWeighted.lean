module

public import BitProbeZeroFree
public import BitProbeGrowthDisc
public import BitProbeDisc
public import BitProbeEulerSum
public import BitProbeLogDeriv
public import BitProbeShift
public import BitProbePowerSaving

@[expose] public section

/-!
# Uniform weighted prime-ideal estimate from the zero-free region

Both endpoints and both fields use the same contour. The main term is
the simple pole contribution. No exceptional-zero choice is required.
-/

noncomputable section
namespace BitProbeWeighted
open NumberField BitProbeGrowth BitProbeArithmeticInput BitProbeZeroFree
open P2MW.S_NumberField_exists_norm_sub_one_mul_dedekindZeta_continuation_le_mul_exp_mul_im_sq.R4Z2a
  (absDiscr)
open PerronRamp (slope slopeRe)
open PerronKernel (weight weightPos)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

private theorem distance {x : ℝ} (hx : x ∈ Set.Icc (63/64 : ℝ) 2) (v : ℝ) :
    dist (slope x v) (slope 2 v) ≤ 65/64 := by
  rw [dist_eq_norm]
  unfold PerronRamp.slope
  rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem growth (region : ZeroFree) (K : Type) [Field K] [NumberField K] :
    BitProbeShift.Source (fun s => -deriv (RiemannJensen.dedekindEulerLog K) s) (63/64) (1/256)
      (200000 * B * (1 + (Module.finrank ℚ K : ℝ) + Real.log (absDiscr K))) := by
  obtain ⟨f,hf,hfζ,hn⟩ := region K
  obtain ⟨R,hR,one,hRζ,-⟩ :=
    NumberField.exists_differentiable_eq_sub_one_mul_dedekindZeta_and_apply_neg_two_mul_add_one_eq_zero K
  have nz (s : ℂ) (hs : 31/32 < s.re) : R s ≠ 0 := by
    by_cases h : s = 1
    · rwa [h]
    rw [← AntRHScratch.sub_one_mul_eq_of_continuation hf hfζ hR hRζ s h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (hn s hs h)
  refine ⟨fun s => -(deriv R s / R s), ?_, BitProbeLogDeriv.agree K hRζ, ?_⟩
  · intro s hs
    exact ((hR.deriv s).div (hR s) (nz s (by linarith [hs.1]))).neg
  intro x hx v
  have nb : ∀ s ∈ Metric.ball (slope 2 v) (131/128), R s ≠ 0 :=
    fun s hs => nz s (nearby hs).1
  have hD := Real.log_nonneg (discr_ge K)
  have hb := Bpos
  have hw := weightPos v
  have mp : 0 < B * (1 + (Module.finrank ℚ K : ℝ) + Real.log (absDiscr K)) *
      weight v ^ (1/256:ℝ) := by positivity
  rw [norm_neg]
  exact (BitProbeDisc.bound hR mp (distance hx v) nb
    (fun s hs => BitProbeGrowth.size hf hfζ hR hRζ hs (nb s hs))).trans_eq (by ring)

theorem estimate (region : ZeroFree) : BitProbePowerSaving.Estimate := by
  let C : ℝ := (4*8^(2*(1/256:ℝ)))*(2/(1/256))
  have hb := Bpos
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C * (200000 * B),by positivity,?_⟩
  intro K _ _ y hy
  have hD := Real.log_nonneg (discr_ge K)
  have h := BitProbeShift.weak (BitProbeEulerSum.series K)
    (by norm_num : (1:ℝ)/2 ≤ 63/64) (by norm_num : (0:ℝ) < 1/256)
    (by norm_num) (by positivity) (growth region K) hy
  have eq : absDiscr K = ((discr K).natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    rfl
  rw [eq, show (63/64 + 2*(1/256) : ℝ) = 127/128 by norm_num] at h
  exact h.trans_eq (by unfold C logDiscr; ring)

theorem sources (region : ZeroFree) : ∃ c : ℝ, 0 < c ∧ ProbeTowerAbsolutePool.Sources c :=
  BitProbePowerSaving.sources (estimate region)
end BitProbeWeighted

set_option linter.hashCommand false in
#print axioms BitProbeWeighted.estimate
set_option linter.hashCommand false in
#print axioms BitProbeWeighted.sources
