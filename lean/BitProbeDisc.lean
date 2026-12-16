module

public import DiscLogBound
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-! A logarithmic derivative bound on the zero-free disc centered at a probe point. -/
noncomputable section
namespace BitProbeDisc
open Metric

set_option maxHeartbeats 1000000 in
theorem bound {R : ℂ → ℂ} (hR : Differentiable ℂ R) {a z : ℂ} {M : ℝ}
    (mp : 0 < M) (dz : dist z a ≤ 65/64)
    (nz : ∀ s ∈ Metric.ball a (131/128), R s ≠ 0)
    (size : ∀ s ∈ Metric.ball a (131/128), Real.log ‖R s‖ - Real.log ‖R a‖ < M) :
    ‖deriv R z / R z‖ ≤ 200000 * M := by
  have reg : DifferentiableOn ℂ (fun s => deriv R s / R s) (ball a (131/128)) :=
    hR.deriv.differentiableOn.div hR.differentiableOn nz
  obtain ⟨g, ga, dg⟩ := reg.isExactOn_ball.with_val_at a 0
  have hol : DifferentiableOn ℂ g (ball a (131/128)) :=
    fun s hs => (dg s hs).differentiableAt.differentiableWithinAt
  let k := fun s => R s * Complex.exp (-g s)
  have dk (s) (hs : s ∈ ball a (131/128)) : HasDerivAt k 0 s := by
    convert (hR s).hasDerivAt.mul (dg s hs).neg.cexp using 1
    field_simp [nz s hs]; ring
  have growth (s) (hs : s ∈ ball a (131/128)) : (g s).re < M := by
    have eq : k s = k a := by
      apply (convex_ball a (131/128)).is_const_of_fderivWithin_eq_zero
        (fun y hy => (dk y hy).differentiableAt.differentiableWithinAt) _ hs
        (mem_ball_self (by norm_num))
      intro y hy
      exact ((dk y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_ball.uniqueDiffWithinAt hy)).trans (by ext; simp)
    have val := congrArg (fun w : ℂ => Real.log ‖w‖) eq
    simp only [k, ga, neg_zero, Complex.exp_zero, mul_one, norm_mul, Complex.norm_exp,
      Complex.neg_re] at val
    rw [Real.log_mul (norm_ne_zero_iff.mpr (nz s hs)) (Real.exp_pos _).ne',
      Real.log_exp] at val
    linarith only [val, size s hs]
  have hz : z ∈ ball a (131/128) := mem_ball.mpr (by linarith only [dz])
  rw [← (dg z hz).deriv]
  apply (DiscLogBound.derivative (z := z) (r := 261/256) (e := 1/256)
    mp (by norm_num) (by norm_num) (by linarith only [dz]) hol ga growth).trans
  ring_nf
  linarith only [mp]

end BitProbeDisc

set_option linter.hashCommand false in
#print axioms BitProbeDisc.bound
