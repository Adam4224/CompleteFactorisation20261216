module

public import BitGenusPhysicalQuotient
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

@[expose] public section

/-! Astra 6.2. Match the customary complex quartic completion to the
physical real completion and transfer its logarithmic derivative. -/
noncomputable section
namespace BitGenusQuarticCompletionMatch

open Filter BitGenusQuarticEstimates LPPActualPicard LPPCMMajorOrder
open LPPWeilFieldModel LPPQuarticRealSubfield
open scoped Topology Polynomial

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]

/-- The standard pole-cleared completion with the actual ideal series
in place of the Dedekind zeta value. -/
def product (R : Regular p a b) (s : ℝ) : ℂ :=
  (s:ℂ)*((s:ℂ)-1)/2 * ((fullDisc R : ℝ):ℂ)^((s:ℂ)/2) *
    Complex.Gammaℝ (s:ℂ)^0 * Complex.Gammaℂ (s:ℂ)^2 *
      (BitGenusIdealZeta.value (QuarticField p a b) s : ℂ)

theorem product_eq (R : Regular p a b) (s : ℝ) :
    product R s = ((2*full R s : ℝ):ℂ) := by
  let D : ℝ := fullDisc R
  let c : ℝ := 2*Real.pi
  let Z := BitGenusIdealZeta.value (QuarticField p a b) s
  have D0 : 0 ≤ D := Nat.cast_nonneg _
  have c0 : 0 ≤ c := by dsimp [c]; positivity
  have hd : (D:ℂ)^((s:ℂ)/2) = (↑(D^(s/2)):ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cpow D0]
  have hc : (2:ℂ)*Real.pi = (c:ℂ) := by
    simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hg : Complex.Gammaℂ (s:ℂ) = (↑(2*c^(-s)*Real.Gamma s):ℂ) := by
    rw [Complex.Gammaℂ_def, hc, ← Complex.ofReal_neg, ← Complex.ofReal_cpow c0,
      Complex.Gamma_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  have power : (c^(-s))^2 = c^(-2*s) := by
    rw [← Real.rpow_mul_natCast c0]
    congr 1
    push_cast
    ring
  have scalar : s*(s-1)/2*D^(s/2)*(2*c^(-s)*Real.Gamma s)^2*Z = 2*full R s := by
    unfold full BitGenusAnalyticTestValue.complete
    change s*(s-1)/2*D^(s/2)*(2*c^(-s)*Real.Gamma s)^2*Z =
      2*(s*(s-1)*D^(s/2)*c^(-2*s)*Real.Gamma s^2*Z)
    rw [mul_pow, mul_pow, power]
    ring
  change (s:ℂ)*((s:ℂ)-1)/2 * (D:ℂ)^((s:ℂ)/2) *
    Complex.Gammaℝ (s:ℂ)^0 * Complex.Gammaℂ (s:ℂ)^2 * (Z:ℂ) = _
  rw [pow_zero, mul_one, hd, hg]
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat] using
    congrArg (fun x : ℝ => (x:ℂ)) scalar

/-- Agreement is only needed on the real ray where the ideal series converges. -/
theorem log_deriv_eq (R : Regular p a b) (G : ℂ → ℂ) {s : ℝ} (hs : 1 < s)
    (diff : DifferentiableAt ℂ G (s:ℂ))
    (agree : ∀ x : ℝ, 1 < x → G (x:ℂ) = product R x) :
    deriv (full R) s / full R s = (deriv G (s:ℂ) / G (s:ℂ)).re := by
  have at_s : G (s:ℂ) = ((2*full R s : ℝ):ℂ) :=
    (agree s hs).trans (product_eq R s)
  have near : (fun x : ℝ => G (x:ℂ)) =ᶠ[𝓝 s] (fun x => ((2*full R x : ℝ):ℂ)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact (agree x hx).trans (product_eq R x)
  have hG := diff.hasDerivAt.comp_ofReal
  have hF := ((BitGenusPhysicalQuotient.full_differentiable R hs).hasDerivAt.const_mul
    (2:ℝ)).ofReal_comp
  have h' : deriv G (s:ℂ) = ((2*deriv (full R) s : ℝ):ℂ) :=
    hG.deriv.symm.trans (hF.congr_of_eventuallyEq near).deriv
  rw [at_s, h', ← Complex.ofReal_div, Complex.ofReal_re]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

end BitGenusQuarticCompletionMatch

set_option linter.hashCommand false in
#print axioms BitGenusQuarticCompletionMatch.product_eq
set_option linter.hashCommand false in
#print axioms BitGenusQuarticCompletionMatch.log_deriv_eq
