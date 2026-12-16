module

public import BitGenusAbsoluteZetaReduction
public import Batteries.Tactic.OpenPrivate
import all BitGenusAbsoluteZetaReduction

@[expose] public section

/-! Astra 6.2. Integrate the quartic completion and bound the trace invariant at one. -/
noncomputable section
namespace BitGenusQuarticEndpointOnly

open Set Filter BitGenusHadamardComparison BitGenusAnalyticTestValue
open BitGenusQuarticEstimates BitGenusAbsoluteZetaReduction
open LPPActualPicard LPPActualClassNumber LPPCMMajorOrder
open LPPTraceField LPPWeilFieldModel LPPQuarticRealSubfield
open scoped Polynomial Topology
open private Expansion.kernels Expansion.slope from BitGenusAbsoluteZetaReduction

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

theorem actual (R : Regular p a b) {ι : Type*}
    (quartic : Expansion (full R) ι)
    (rectangle : Rectangle quartic.zero (cut (fullDisc R)))
    (quarticResidue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (QuarticField p a b) s)
      (𝓝[>] 1) (𝓝 (((2*Real.pi)^2/Real.sqrt (fullDisc R))*maximalInvariant (QuarticField p a b))))
    (traceUpper : maximalInvariant (TraceOrder a b) ≤
      Real.exp 1 * Real.sqrt (realDisc a b R.regular) * Real.log (realDisc a b R.regular) / 8) :
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R := by
  let d := cut (fullDisc R)
  let r := sample (fullDisc R)
  let T := maximalInvariant (TraceOrder a b)
  let D : ℝ := realDisc a b R.regular
  let M := Real.exp 1 * Real.log D * Real.sqrt D
  have tpos : 0 < T := BitGenusResidueEndpoint.trace_invariant_pos R
  have disc : (1:ℝ) < D := by
    change (1:ℝ) < (realDisc a b R.regular : ℝ)
    have h : 1 < realDisc a b R.regular := (LPPActualIndexData.actual R).deltaReal_gt_one
    exact_mod_cast h
  have mp : 0 < M :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.log_pos disc))
      (Real.sqrt_pos.mpr (zero_lt_one.trans disc))
  have realBound : 8/M ≤ T⁻¹ := by
    have tu : T ≤ M/8 := by
      dsimp only [M]
      rw [mul_right_comm]
      exact traceUpper
    have cross := (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mp tu
    rw [← one_div]
    apply (div_le_div_iff₀ mp tpos).mpr
    simpa only [one_mul, mul_comm] using cross
  have large := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
  have hd : 0 < d := one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [large]))
  have hr : 1 < r := lt_add_of_pos_right 1 hd
  have rd : r-1 = d := by change 1+d-1=d; ring
  have choices := slope_cases quartic.zero (H := H R) hd (fun i => (quartic.strip i).2)
    (fun s hs => Expansion.kernels quartic hs.1) (Expansion.slope quartic hr).ge rectangle
  have residue := BitGenusResidueEndpoint.quartic_limit R quarticResidue
  have fp (s : ℝ) (hs : s ∈ Ioc 1 r) := BitGenusPhysicalQuotient.full_positive R hs.1
  have fd (s : ℝ) (hs : s ∈ Ioc 1 r) := BitGenusPhysicalQuotient.full_differentiable R hs.1
  have assemble (e : ℝ) (he : Real.exp (8/5:ℝ)/5 ≤ e)
      (integrated : Real.exp (-2*(r-1)*H R)*full R r*e ≤ maximalInvariant (QuarticField p a b)) :
      sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R := by
    apply BitGenusAnalyticStarkFactors.actual R (Real.exp_pos _) (sample_slope R) (sample_value R)
      realBound he
    change Real.exp (-2*(r-1)*H R)*full R r*T⁻¹*e ≤ maximalInvariant (QuarticField p a b)/T
    calc
      _ = (Real.exp (-2*(r-1)*H R)*full R r*e)/T := by rw [div_eq_mul_inv, mul_right_comm]
      _ ≤ _ := div_le_div_of_nonneg_right integrated tpos.le
  rcases choices with none | ⟨β,lo,hi,one⟩
  · apply assemble 1 BitGenusAnalyticStarkScalars.empty_exceptional
    rw [mul_one]
    apply BitGenusResidueCases.no_exception hr residue fp fd
    intro s hs
    rw [Expansion.slope quartic hs.1]
    exact none s ⟨hs.1.le,hs.2⟩
  · have b1 : β < 1 := hi.trans_lt (sub_lt_self _ (div_pos hd (by norm_num)))
    let e := (1-β)/(r-β)*Real.exp (2*(r-1)/(r-β))
    apply assemble e
    · have correction := BitGenusAnalyticStarkScalars.exceptional hd lo hi
      have sampleDenom : 1+d-β=r-β := rfl
      simpa only [e, rd, sampleDenom] using correction
    · apply BitGenusResidueCases.one_exception hr b1 residue fp fd
      intro s hs
      rw [Expansion.slope quartic hs.1]
      exact one s ⟨hs.1.le,hs.2⟩

end BitGenusQuarticEndpointOnly

set_option linter.hashCommand false in
#print axioms BitGenusQuarticEndpointOnly.actual
