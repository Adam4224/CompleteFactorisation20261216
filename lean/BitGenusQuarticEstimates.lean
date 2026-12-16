module

public import BitGenusQuarticSlope
public import BitGenusIdealZetaDerivative
public import BitGenusAnalyticStarkFactors

@[expose] public section

/-! Astra 6.2. Discharge the two quartic sample estimates in the local
class-number theorem with the actual sum over integral ideals. -/
noncomputable section
namespace BitGenusQuarticEstimates
open BitGenusAnalyticTestValue BitGenusIdealZeta LPPActualClassNumber LPPActualPicard
open LPPCMMajorOrder LPPTraceField LPPQuarticRealSubfield LPPWeilFieldModel LPPWeilBox
open scoped Polynomial
variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]

def full (R : Regular p a b) (s : ℝ) : ℝ :=
  complete (fullDisc R) s (value (QuarticField p a b) s)

private theorem sample_gt_one (R : Regular p a b) : 1 < sample (fullDisc R) := by
  have h := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
  have l : 0 < Real.log (fullDisc R : ℝ) := by linarith
  unfold sample cut
  linarith only [one_div_pos.mpr (mul_pos (by norm_num : (0:ℝ)<4) l)]

theorem sample_value (R : Regular p a b) :
    Real.sqrt (fullDisc R)/(4*(2*Real.pi)^2*Real.log (fullDisc R)*
      Real.exp (15/8)*slopeScale (fullDisc R)) ≤ full R (sample (fullDisc R)) :=
  BitGenusAnalyticTestValue.actual R (summable _ (sample_gt_one R))

theorem sample_slope (R : Regular p a b) :
    Real.exp (-1/4:ℝ)*slopeScale (fullDisc R) ≤
      Real.exp (-2*(sample (fullDisc R)-1)*
        (deriv (full R) (sample (fullDisc R))/full R (sample (fullDisc R)))) := by
  let L := QuarticField p a b
  have gt := sample_gt_one R
  apply BitGenusQuarticSlope.actual R (value L) _ (antitone L) (hasDerivAt_value L gt).differentiableAt
  exact zero_lt_one.trans_le (one_le_ideal_series L _ (summable L gt))

abbrev H (R : Regular p a b) :=
  deriv (full R) (sample (fullDisc R))/full R (sample (fullDisc R))

theorem from_remaining_estimates (R : Regular p a b) (F : ℝ → ℝ) {invRealValue : ℝ}
    (positive : ∀ s ∈ Set.Icc 1 (sample (fullDisc R)), 0 < F s)
    (differentiable : ∀ s ∈ Set.Icc 1 (sample (fullDisc R)), DifferentiableAt ℝ F s)
    (at_one : F 1 = actualRatio R)
    (at_sample : F (sample (fullDisc R)) = full R (sample (fullDisc R))*invRealValue)
    (realEstimate : 8/(Real.exp 1*Real.log (realDisc a b R.regular)*
      Real.sqrt (realDisc a b R.regular)) ≤ invRealValue)
    (zeros : (∀ s ∈ Set.Icc 1 (sample (fullDisc R)), deriv F s/F s ≤ 2*H R) ∨
      ∃ β, 1-(sample (fullDisc R)-1) ≤ β ∧ β ≤ 1-(sample (fullDisc R)-1)/4 ∧
        ∀ s ∈ Set.Icc 1 (sample (fullDisc R)), deriv F s/F s ≤
          2*H R + 1/(s-β) - 2/(sample (fullDisc R)-β)) :
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R :=
  BitGenusAnalyticStarkFactors.from_local_estimates R F
    (q := slopeScale (fullDisc R)) (H := H R) (Real.exp_pos _)
    positive differentiable at_one at_sample (sample_slope R) (sample_value R) realEstimate zeros

end BitGenusQuarticEstimates
set_option linter.hashCommand false in
#print axioms BitGenusQuarticEstimates.from_remaining_estimates
