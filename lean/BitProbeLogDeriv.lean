module

public import RiemannJensen.Dedekind.ZetaLogDerivative
public import Mathlib.NumberTheory.NumberField.DedekindZeta

@[expose] public section

/-! Removing the pole contributes a rational term to the negative logarithmic derivative. -/
noncomputable section
namespace BitProbeLogDeriv
open RiemannJensen
open scoped Topology

theorem agree (K : Type) [Field K] [NumberField K] {R : ℂ → ℂ}
    (hRζ : ∀ s : ℂ, 1 < s.re → R s = (s - 1) * NumberField.dedekindZeta K s)
    (s : ℂ) (hs : s.re = 2) :
    -(deriv R s / R s) = -deriv (RiemannJensen.dedekindEulerLog K) s - 1/(s-1) := by
  have right : 1 < s.re := by rw [hs]; norm_num
  have ne : s ≠ 1 := by rintro rfl; norm_num at hs
  have nz : analyticDedekindZeta K s ≠ 0 := by
    rw [← dedekindEulerLog_exp K right]
    exact Complex.exp_ne_zero _
  have eq : R =ᶠ[𝓝 s] (fun z => (z-1) * analyticDedekindZeta K z) := by
    have op : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [op.mem_nhds (show s ∈ {z : ℂ | 1 < z.re} from right)] with z hz
    rw [hRζ z hz, analyticDedekindZeta_eq_raw K z hz]
    rfl
  have hol := (analyticDedekindZeta_holomorphic K).differentiableAt
    (isOpen_compl_singleton.mem_nhds (show s ∈ ({1}ᶜ : Set ℂ) from ne))
  have d : HasDerivAt (fun z : ℂ => z-1) 1 s := (hasDerivAt_id s).sub_const 1
  have dr := ((d.mul hol.hasDerivAt).congr_of_eventuallyEq eq).deriv
  rw [dr, eq.eq_of_nhds, ← analyticDedekindZeta_logDeriv_eq_derivEulerLog K right]
  field_simp [nz, sub_ne_zero.mpr ne]
  ring

end BitProbeLogDeriv

set_option linter.hashCommand false in
#print axioms BitProbeLogDeriv.agree
