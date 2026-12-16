module

public import BitGenusAnalyticStarkEndpoint

@[expose] public section

/-! Astra 6.2. Integrate the relative logarithmic derivative using only
the class-number residue limit at one. -/
noncomputable section
namespace BitGenusResidueComparison
open Set Filter
open scoped Topology

theorem integrated {F C : ℝ → ℝ} {r k V : ℝ} (hr : 1 < r)
    (limit : Tendsto F (𝓝[>] 1) (𝓝 V)) (cont : ContinuousAt C 1)
    (fp : ∀ s ∈ Ioc 1 r, 0 < F s) (cp : ∀ s ∈ Ioc 1 r, 0 < C s)
    (fd : ∀ s ∈ Ioc 1 r, DifferentiableAt ℝ F s)
    (cd : ∀ s ∈ Ioc 1 r, DifferentiableAt ℝ C s)
    (upper : ∀ s ∈ Ioc 1 r, deriv F s/F s - deriv C s/C s ≤ k) :
    (F r/C r*C 1)/Real.exp (k*(r-1)) ≤ V := by
  have cmp (x : ℝ) (hx : x ∈ Ioc 1 r) :
      (F r/C r*C x)/Real.exp (k*(r-x)) ≤ F x := by
    let G (s : ℝ) := Real.log (F s)-Real.log (C s)
    have incl (s : ℝ) (hs : s ∈ Icc x r) : s ∈ Ioc 1 r := ⟨hx.1.trans_le hs.1,hs.2⟩
    have gd (s : ℝ) (hs : s ∈ Icc x r) :
        HasDerivAt G (deriv F s/F s-deriv C s/C s) s :=
      ((fd s (incl s hs)).hasDerivAt.log (fp s (incl s hs)).ne').sub
        ((cd s (incl s hs)).hasDerivAt.log (cp s (incl s hs)).ne')
    have b := (convex_Icc x r).image_sub_le_mul_sub_of_deriv_le (f := G)
      (fun s hs => (gd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (gd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (gd s (interior_subset hs)).deriv.symm ▸ upper s (incl s (interior_subset hs)))
      x ⟨le_rfl,hx.2⟩ r ⟨hx.2,le_rfl⟩ hx.2
    dsimp [G] at b
    have e := Real.exp_le_exp.mpr (show Real.log (F r)-Real.log (C r)+Real.log (C x)-
      k*(r-x) ≤ Real.log (F x) by linarith only [b])
    rw [Real.exp_sub,Real.exp_add,Real.exp_sub,Real.exp_log (fp r ⟨hr,le_rfl⟩),
      Real.exp_log (cp r ⟨hr,le_rfl⟩),Real.exp_log (cp x hx),Real.exp_log (fp x hx)] at e
    exact e
  have left : Tendsto (fun x => (F r/C r*C x)/Real.exp (k*(r-x))) (𝓝[>] 1)
      (𝓝 ((F r/C r*C 1)/Real.exp (k*(r-1)))) := by
    apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (continuousAt_const.mul cont).div
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))) (Real.exp_pos _).ne'
  apply le_of_tendsto_of_tendsto left limit
  filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx hy
  exact cmp x ⟨hx,le_of_lt hy⟩

end BitGenusResidueComparison
set_option linter.hashCommand false in
#print axioms BitGenusResidueComparison.integrated
