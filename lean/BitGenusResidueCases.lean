module

public import BitGenusResidueComparison

@[expose] public section

/-! Astra 6.2. Stark's two integrated factors with the residue given by
the right limit of the pole-cleared function at one. -/

noncomputable section
namespace BitGenusResidueCases

open Set Filter
open scoped Topology

theorem no_exception {F : ℝ → ℝ} {r H V : ℝ} (hr : 1 < r)
    (limit : Tendsto F (𝓝[>] 1) (𝓝 V))
    (fp : ∀ s ∈ Ioc 1 r, 0 < F s)
    (fd : ∀ s ∈ Ioc 1 r, DifferentiableAt ℝ F s)
    (upper : ∀ s ∈ Ioc 1 r, deriv F s / F s ≤ 2 * H) :
    Real.exp (-2 * (r - 1) * H) * F r ≤ V := by
  have h := BitGenusResidueComparison.integrated (C := fun _ => 1) (k := 2 * H) hr limit
    continuousAt_const (fp) (fun _ _ => zero_lt_one) fd
    (fun s _ => differentiableAt_const (c := 1) (x := s)) (by simpa using upper)
  simp only [div_one, mul_one] at h
  rw [show -2 * (r - 1) * H = -(2 * H * (r - 1)) by ring, Real.exp_neg,
    mul_comm, ← div_eq_mul_inv]
  exact h

theorem one_exception {F : ℝ → ℝ} {r H β V : ℝ} (hr : 1 < r) (hb : β < 1)
    (limit : Tendsto F (𝓝[>] 1) (𝓝 V))
    (fp : ∀ s ∈ Ioc 1 r, 0 < F s)
    (fd : ∀ s ∈ Ioc 1 r, DifferentiableAt ℝ F s)
    (upper : ∀ s ∈ Ioc 1 r, deriv F s / F s ≤ 2 * H + 1 / (s - β) - 2 / (r - β)) :
    Real.exp (-2 * (r - 1) * H) * F r * ((1 - β) / (r - β) * Real.exp (2 * (r - 1) / (r - β))) ≤ V := by
  have cd (s : ℝ) : HasDerivAt (fun x : ℝ => x - β) 1 s := (hasDerivAt_id s).sub_const β
  have cp (s : ℝ) (hs : s ∈ Ioc 1 r) : 0 < s - β := sub_pos.mpr (hb.trans hs.1)
  have corrected : ∀ s ∈ Ioc 1 r,
      deriv F s / F s - deriv (fun x => x - β) s / (s - β) ≤ 2 * H - 2 / (r - β) := by
    intro s hs
    rw [(cd s).deriv]
    linarith only [upper s hs]
  have h := BitGenusResidueComparison.integrated (C := fun x => x - β) hr limit
    (cd 1).continuousAt fp cp fd (fun s _ => (cd s).differentiableAt) corrected
  have pos : 0 < r - β := sub_pos.mpr (hb.trans hr)
  calc
    _ = (F r / (r - β) * (1 - β)) / Real.exp ((2 * H - 2 / (r - β)) * (r - 1)) := by
      rw [show -2 * (r - 1) * H = -(2 * H * (r - 1)) by ring,
        show (2 * H - 2 / (r - β)) * (r - 1) = 2 * H * (r - 1) - 2 * (r - 1) / (r - β) by ring,
        Real.exp_neg, Real.exp_sub]
      field_simp [pos.ne', (Real.exp_pos (2 * H * (r - 1))).ne',
        (Real.exp_pos (2 * (r - 1) / (r - β))).ne']
      all_goals ring
    _ ≤ V := h

end BitGenusResidueCases

set_option linter.hashCommand false in
#print axioms BitGenusResidueCases.no_exception
set_option linter.hashCommand false in
#print axioms BitGenusResidueCases.one_exception
