module

public import BitGenusPhysicalQuotient
public import BitGenusResidueEndpoint
public import BitGenusResidueCases

@[expose] public section

/-! Astra 6.2. Reduction of the quartic class-number bound to the two
absolute field zeta functions. The trace logarithmic slope is nonnegative,
so the argument needs no factorization over zeros of the relative quotient. -/
noncomputable section
namespace BitGenusAbsoluteZetaReduction
open Set Filter BitGenusHadamardComparison BitGenusAnalyticTestValue
open BitGenusQuarticEstimates BitGenusRealZetaBound BitGenusPhysicalQuotient
open LPPActualPicard LPPActualClassNumber LPPCMMajorOrder LPPQuarticRealSubfield
open LPPTraceField LPPWeilBox LPPWeilFieldModel
open scoped Polynomial Topology

/-- The paired-zero theorem for a single absolute field, with zeros
indexed with multiplicity. The real evaluation at s=1 is used only for
summability, never for the value of the uncontinued Dirichlet series. -/
structure Expansion (F : ℝ → ℝ) (ι : Type*) where
  zero : ι → ℂ
  strip : ∀ i, 0 < (zero i).re ∧ (zero i).re < 1
  summable : ∀ s, 1 ≤ s → Summable (fun i => BitGenusTraceMonotone.paired s (zero i))
  identity : ∀ s, 1 < s → deriv F s/F s = (∑' i, BitGenusTraceMonotone.paired s (zero i)).re

private theorem Expansion.kernels {F : ℝ → ℝ} {ι : Type*} (e : Expansion F ι)
    {s : ℝ} (hs : 1 ≤ s) : Summable (fun i => kernel s (e.zero i)) := by
  have h := Complex.reCLM.summable (e.summable s hs)
  change Summable (fun i => (BitGenusTraceMonotone.paired s (e.zero i)).re) at h
  simpa only [BitGenusTraceMonotone.paired_re] using h

private theorem Expansion.slope {F : ℝ → ℝ} {ι : Type*} (e : Expansion F ι)
    {s : ℝ} (hs : 1 < s) : deriv F s/F s = ∑' i, kernel s (e.zero i) := by
  rw [e.identity s hs]
  have h := Complex.reCLM.map_tsum (e.summable s hs.le)
  change (∑' i, BitGenusTraceMonotone.paired s (e.zero i)).re =
    ∑' i, (BitGenusTraceMonotone.paired s (e.zero i)).re at h
  simpa only [BitGenusTraceMonotone.paired_re] using h

def Rectangle {ι : Type*} (ρ : ι → ℂ) (d : ℝ) : Prop :=
  (∀ i, (ρ i).re ≤ 1-d ∨ d ≤ |(ρ i).im|) ∨
    ∃ j, (ρ j).im=0 ∧ 1-d ≤ (ρ j).re ∧ (ρ j).re ≤ 1-d/4 ∧
      ∀ i, i ≠ j → (ρ i).re ≤ 1-d ∨ d ≤ |(ρ i).im|

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
  [Fact (Irreducible (TracePolynomial a b))]

theorem actual (R : Regular p a b) {ι κ : Type*}
    (quartic : Expansion (full R) ι) (trace : Expansion (traceComplete R) κ)
    (rectangle : Rectangle quartic.zero (cut (fullDisc R)))
    (quarticResidue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (QuarticField p a b) s)
      (𝓝[>] 1) (𝓝 (((2*Real.pi)^2/Real.sqrt (fullDisc R))*maximalInvariant (QuarticField p a b))))
    (traceResidue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (TraceOrder a b) s)
      (𝓝[>] 1) (𝓝 ((4/Real.sqrt (realDisc a b R.regular))*maximalInvariant (TraceOrder a b)))) :
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R := by
  let d := cut (fullDisc R)
  let r := sample (fullDisc R)
  have large := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
  have hd : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [large]))
  have hr : 1 < r := lt_add_of_pos_right 1 hd
  have rd : r-1 = d := by change 1+d-1=d; ring
  have slopeComp (s : ℝ) (hs : 1 < s) :
      deriv (quotient R) s/quotient R s ≤ ∑' i, kernel s (quartic.zero i) := by
    rw [←quartic.slope hs]
    apply BitGenusPhysicalQuotient.log_slope_le R hs
    rw [trace.identity s hs]
    exact BitGenusTraceMonotone.paired_tsum_nonneg trace.zero hs (fun i => (trace.strip i).2)
      (trace.summable s hs.le)
  have choices := slope_cases quartic.zero (H := H R) hd (fun i => (quartic.strip i).2)
    (fun s hs => quartic.kernels hs.1) (quartic.slope hr).ge rectangle
  have residue := BitGenusResidueEndpoint.actual R quarticResidue traceResidue
  have realBound := BitGenusTraceMonotone.inverse_sample R trace.zero trace.strip
    (fun s hs => trace.summable s hs.le) trace.identity
  have fp (s : ℝ) (hs : s ∈ Ioc 1 r) := positive R hs.1
  have fd (s : ℝ) (hs : s ∈ Ioc 1 r) := differentiable R hs.1
  have atSample : quotient R r = full R r*(traceComplete R r)⁻¹ := div_eq_mul_inv _ _
  rcases choices with none | ⟨β,lo,hi,one⟩
  · have result := BitGenusResidueCases.no_exception (F := quotient R) hr residue fp fd
      (fun s hs => (slopeComp s hs.1).trans (none s ⟨hs.1.le,hs.2⟩))
    rw [atSample] at result
    apply BitGenusAnalyticStarkFactors.actual R (Real.exp_pos _) (sample_slope R) (sample_value R)
      realBound BitGenusAnalyticStarkScalars.empty_exceptional
    simpa only [mul_one,mul_assoc] using result
  · have b1 : β < 1 := hi.trans_lt (sub_lt_self _ (div_pos hd (by norm_num)))
    have result := BitGenusResidueCases.one_exception (F := quotient R) hr b1 residue fp fd
      (fun s hs => (slopeComp s hs.1).trans (one s ⟨hs.1.le,hs.2⟩))
    have correction := BitGenusAnalyticStarkScalars.exceptional hd lo hi
    rw [atSample,rd] at result
    apply BitGenusAnalyticStarkFactors.actual R (Real.exp_pos _) (sample_slope R) (sample_value R)
      realBound correction
    change Real.exp (-2*(r-1)*H R) * full R r * (traceComplete R r)⁻¹ *
      ((1-β)/(1+d-β)*Real.exp (2*d/(1+d-β))) ≤ actualRatio R
    have sampleDenom : 1+d-β=r-β := rfl
    simpa only [rd, sampleDenom, mul_assoc] using result

end BitGenusAbsoluteZetaReduction
set_option linter.hashCommand false in
#print axioms BitGenusAbsoluteZetaReduction.actual
