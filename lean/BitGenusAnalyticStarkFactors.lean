module

public import BitGenusAnalyticStarkScalars
public import BitGenusAnalyticStarkConstants
public import BitGenusAnalyticStarkEndpoint

@[expose] public section

/-! Astra 6.2. Assemble the four estimates in the proof of LPP II
Proposition 4.2 at the actual Weil-field discriminants. -/

noncomputable section
namespace BitGenusAnalyticStarkFactors

open LPPActualClassNumber LPPActualPicard LPPCMMajorOrder

abbrev rootK {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  Real.sqrt (realDisc a b R.regular:ℝ)

abbrev rootL {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  Real.sqrt (fullDisc R:ℝ)

abbrev logK {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  Real.log (realDisc a b R.regular:ℝ)

abbrev logL {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  Real.log (fullDisc R:ℝ)

/-- The input factors are the exponential of the logarithmic derivative,
the two completed zeta values (the real one inverted), and the correction
for the possible exceptional zero. -/
theorem actual {p : ℕ} {a b : ℤ} (R : Regular p a b)
    {q slope fullValue invRealValue exception : ℝ} (hq : 0 < q)
    (slopeEstimate : Real.exp (-1/4:ℝ)*q ≤ slope)
    (fullEstimate : rootL R/(4*(2*Real.pi)^2*logL R*Real.exp (15/8:ℝ)*q) ≤ fullValue)
    (realEstimate : 8/(Real.exp 1*logK R*rootK R) ≤ invRealValue)
    (exceptionEstimate : Real.exp (8/5:ℝ)/5 ≤ exception)
    (product : slope*fullValue*invRealValue*exception ≤ actualRatio R) :
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R := by
  let data := LPPActualIndexData.actual R
  have kd : (1:ℝ) < realDisc a b R.regular := by
    exact_mod_cast data.deltaReal_gt_one
  have ld : (1:ℝ) < fullDisc R := by
    exact_mod_cast data.deltaK_gt_one
  have kl : 0 < logK R := Real.log_pos kd
  have ll : 0 < logL R := Real.log_pos ld
  have kr : 0 < rootK R := Real.sqrt_pos.mpr (zero_lt_one.trans kd)
  have r := BitGenusAnalyticStarkScalars.four_factors
    (Real.sqrt_nonneg (fullDisc R:ℝ)) kr ll kl hq
    slopeEstimate fullEstimate realEstimate exceptionEstimate product
  have e : 10*Real.pi^2*Real.exp (61/40:ℝ) =
      4*Real.pi*Real.exp (21/40)*(Real.pi*Real.exp 1/2)*5 := by
    rw [show (61/40:ℝ) = 21/40+1 by norm_num, Real.exp_add]
    ring
  change sqrtRatio R/((10*Real.pi^2*Real.exp (61/40:ℝ))*logDisc R) ≤ actualRatio R at r
  rw [e] at r
  exact BitGenusAnalyticStarkConstants.round_bound (div_nonneg (Real.sqrt_nonneg _) kr.le)
    (mul_pos kl ll) r

abbrev testPoint {p : ℕ} {a b : ℤ} (R : Regular p a b) : ℝ :=
  1+1/(4*logL R)

/-- Apply the checked endpoint comparison when the completed relative
function has the actual class-number value at one and the actual quotient
value at the sample point. The derivative hypotheses are the two outcomes
of the zero comparison in the proof of LPP II Proposition 4.2. -/
theorem from_local_estimates {p : ℕ} {a b : ℤ} (R : Regular p a b)
    (F : ℝ → ℝ) {q H fullValue invRealValue : ℝ} (hq : 0 < q)
    (positive : ∀ s ∈ Set.Icc 1 (testPoint R), 0 < F s)
    (differentiable : ∀ s ∈ Set.Icc 1 (testPoint R), DifferentiableAt ℝ F s)
    (at_one : F 1 = actualRatio R)
    (at_test : F (testPoint R) = fullValue*invRealValue)
    (slopeEstimate : Real.exp (-1/4:ℝ)*q ≤ Real.exp (-2*(testPoint R-1)*H))
    (fullEstimate : rootL R/(4*(2*Real.pi)^2*logL R*Real.exp (15/8:ℝ)*q) ≤ fullValue)
    (realEstimate : 8/(Real.exp 1*logK R*rootK R) ≤ invRealValue)
    (zeros : (∀ s ∈ Set.Icc 1 (testPoint R), deriv F s/F s ≤ 2*H) ∨
      ∃ β, 1-(testPoint R-1) ≤ β ∧ β ≤ 1-(testPoint R-1)/4 ∧
      ∀ s ∈ Set.Icc 1 (testPoint R),
        deriv F s/F s ≤ 2*H + 1/(s-β) - 2/(testPoint R-β)) :
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R := by
  have ld : (1:ℝ) < fullDisc R := by
    exact_mod_cast (LPPActualIndexData.actual R).deltaK_gt_one
  have logPos : 0 < logL R := Real.log_pos ld
  have cut : (0:ℝ) < testPoint R-1 := by
    change 0 < (1+1/(4*logL R))-1
    rw [add_sub_cancel_left]
    positivity
  have hcut : 1 ≤ testPoint R := by linarith only [cut]
  rcases zeros with none | ⟨β,low,high,some⟩
  · apply actual R hq slopeEstimate fullEstimate realEstimate
      BitGenusAnalyticStarkScalars.empty_exceptional
    have h := BitGenusAnalyticStarkEndpoint.no_exception hcut positive differentiable none
    rw [at_test, at_one] at h
    simpa only [mul_one,mul_assoc] using h
  · have β1 : β < 1 := high.trans_lt (sub_lt_self _ (div_pos cut (by norm_num)))
    have e := BitGenusAnalyticStarkScalars.exceptional cut low high
    rw [show (1:ℝ)+(testPoint R-1)=testPoint R by ring] at e
    apply actual R hq slopeEstimate fullEstimate realEstimate e
    have h := BitGenusAnalyticStarkEndpoint.one_exception hcut β1 positive differentiable some
    rw [at_test, at_one] at h
    simpa only [mul_assoc] using h


end BitGenusAnalyticStarkFactors

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkFactors.actual


set_option linter.hashCommand false in
#print axioms BitGenusAnalyticStarkFactors.from_local_estimates
