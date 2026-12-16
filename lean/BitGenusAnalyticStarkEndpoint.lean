module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Integrate the logarithmic derivative inequality used
in LPP II Proposition 4.2 by the real mean-value theorem. -/

noncomputable section
namespace BitGenusAnalyticStarkEndpoint

open Set

/-- Integrating the logarithmic derivative of a positive quotient.
For LPP, the correcting function is either 1 or the distance to the
exceptional real zero. -/
theorem integrated {F C : ℝ → ℝ} {r rate : ℝ} (hr : 1 ≤ r)
    (Fp : ∀ s ∈ Icc 1 r, 0 < F s) (Cp : ∀ s ∈ Icc 1 r, 0 < C s)
    (Fd : ∀ s ∈ Icc 1 r, DifferentiableAt ℝ F s)
    (Cd : ∀ s ∈ Icc 1 r, DifferentiableAt ℝ C s)
    (upper : ∀ s ∈ Icc 1 r, deriv F s/F s - deriv C s/C s ≤ rate) :
    (F r/C r*C 1)/Real.exp (rate*(r-1)) ≤ F 1 := by
  let G (s : ℝ) := Real.log (F s) - Real.log (C s)
  have gd (s : ℝ) (hs : s ∈ Icc 1 r) :
      HasDerivAt G (deriv F s/F s - deriv C s/C s) s :=
    ((Fd s hs).hasDerivAt.log (Fp s hs).ne').sub ((Cd s hs).hasDerivAt.log (Cp s hs).ne')
  have hleft : (1:ℝ) ∈ Icc 1 r := ⟨le_rfl,hr⟩
  have hright : r ∈ Icc 1 r := ⟨hr,le_rfl⟩
  have inc := (convex_Icc 1 r).image_sub_le_mul_sub_of_deriv_le (f:=G)
    (fun s hs => (gd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (gd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => (gd s (interior_subset hs)).deriv.symm ▸ upper s (interior_subset hs))
    1 hleft r hright hr
  change (Real.log (F r)-Real.log (C r))-(Real.log (F 1)-Real.log (C 1)) ≤ rate*(r-1) at inc
  have e := Real.exp_le_exp.mpr
    (show Real.log (F r)-Real.log (C r)+Real.log (C 1)-rate*(r-1) ≤ Real.log (F 1) by
      linarith only [inc])
  rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log (Fp r hright),
    Real.exp_log (Cp r hright), Real.exp_log (Cp 1 hleft), Real.exp_log (Fp 1 hleft)] at e
  exact e

theorem no_exception {F : ℝ → ℝ} {r H : ℝ} (hr : 1 ≤ r)
    (Fp : ∀ s ∈ Icc 1 r, 0 < F s)
    (Fd : ∀ s ∈ Icc 1 r, DifferentiableAt ℝ F s)
    (upper : ∀ s ∈ Icc 1 r, deriv F s/F s ≤ 2*H) :
    Real.exp (-2*(r-1)*H) * F r ≤ F 1 := by
  have h := integrated (C:=fun _ => 1) (rate:=2*H) hr Fp
    (fun _ _ => zero_lt_one) Fd
    (fun s _ => differentiableAt_const (c:=1) (x:=s))
    (by simpa using upper)
  simp only [div_one, mul_one] at h
  rw [show -2*(r-1)*H = -(2*H*(r-1)) by ring, Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  exact h

theorem one_exception {F : ℝ → ℝ} {r H β : ℝ} (hr : 1 ≤ r) (hb : β < 1)
    (Fp : ∀ s ∈ Icc 1 r, 0 < F s)
    (Fd : ∀ s ∈ Icc 1 r, DifferentiableAt ℝ F s)
    (upper : ∀ s ∈ Icc 1 r, deriv F s/F s ≤ 2*H + 1/(s-β) - 2/(r-β)) :
    Real.exp (-2*(r-1)*H)*F r * ((1-β)/(r-β)*Real.exp (2*(r-1)/(r-β))) ≤ F 1 := by
  have cd (s : ℝ) : HasDerivAt (fun x : ℝ => x-β) 1 s := (hasDerivAt_id s).sub_const β
  have cp (s : ℝ) (hs : s ∈ Icc 1 r) : 0 < s-β := sub_pos.mpr (hb.trans_le hs.1)
  have upper' : ∀ s ∈ Icc 1 r, deriv F s/F s - deriv (fun x => x-β) s/(s-β) ≤
      2*H-2/(r-β) := by
    intro s hs
    rw [(cd s).deriv]
    linarith only [upper s hs]
  have h := integrated (C:=fun x => x-β) hr Fp cp Fd (fun s _ => (cd s).differentiableAt) upper'
  have pos : 0 < r-β := sub_pos.mpr (hb.trans_le hr)
  calc
    _ = (F r/(r-β)*(1-β))/Real.exp ((2*H-2/(r-β))*(r-1)) := by
      rw [show -2*(r-1)*H = -(2*H*(r-1)) by ring,
        show (2*H-2/(r-β))*(r-1) = 2*H*(r-1)-2*(r-1)/(r-β) by ring,
        Real.exp_neg, Real.exp_sub]
      field_simp [pos.ne', (Real.exp_pos (2*H*(r-1))).ne',
        (Real.exp_pos (2*(r-1)/(r-β))).ne']
      all_goals ring
    _ ≤ F 1 := h

end BitGenusAnalyticStarkEndpoint

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkEndpoint.no_exception
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkEndpoint.one_exception
