module

public import BitGenusQuarticEstimates
public import BitGenusTraceMonotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! Astra 6.2. The right-half-line quotient of the physical quartic and trace completions. -/
noncomputable section
namespace BitGenusPhysicalQuotient

open BitGenusQuarticEstimates BitGenusRealZetaBound LPPActualPicard LPPCMMajorOrder
open LPPWeilFieldModel LPPWeilBox LPPQuarticRealSubfield LPPTraceField
open scoped Polynomial

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
variable (R : Regular p a b)

private theorem discr_positive : (0:ℝ)<fullDisc R := by
  have h : (1:ℝ)<fullDisc R := by
    exact_mod_cast (LPPActualIndexData.actual R).deltaK_gt_one
  exact zero_lt_one.trans h

theorem full_positive {s : ℝ} (hs : 1<s) : 0<full R s := by
  have sp := zero_lt_one.trans hs
  have z : 1≤BitGenusIdealZeta.value (QuarticField p a b) s :=
    BitGenusAnalyticTestValue.one_le_ideal_series _ _ (BitGenusIdealZeta.summable _ hs)
  unfold full BitGenusAnalyticTestValue.complete
  exact mul_pos
    (mul_pos
      (mul_pos
        (mul_pos (mul_pos sp (sub_pos.mpr hs)) (Real.rpow_pos_of_pos (discr_positive R) _))
        (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _))
      (pow_pos (Real.Gamma_pos_of_pos sp) _))
    (zero_lt_one.trans_le z)

theorem full_differentiable {s : ℝ} (hs : 1<s) : DifferentiableAt ℝ (full R) s := by
  have sp := zero_lt_one.trans hs
  have d := discr_positive R
  have cp : (0:ℝ)<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have idD : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
  have dbase : DifferentiableAt ℝ (fun _ : ℝ => (fullDisc R:ℝ)) s := differentiableAt_const _
  have pbase : DifferentiableAt ℝ (fun _ : ℝ => 2*Real.pi) s := differentiableAt_const _
  have hd := dbase.rpow (idD.div_const (2:ℝ)).differentiableAt d.ne'
  have hp := pbase.rpow (idD.const_mul (-2:ℝ)).differentiableAt cp.ne'
  have hg : DifferentiableAt ℝ Real.Gamma s :=
    Real.differentiableAt_Gamma fun m => ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans_lt sp).ne'
  have hz := (BitGenusIdealZeta.hasDerivAt_value (QuarticField p a b) hs).differentiableAt
  unfold full BitGenusAnalyticTestValue.complete
  exact (((((idD.mul (idD.sub_const (1:ℝ))).differentiableAt.mul hd).mul hp).mul
    (hg.pow 2)).mul hz)

section Trace
variable [Fact (Irreducible (TracePolynomial a b))]

def quotient (s : ℝ) : ℝ := full R s/traceComplete R s

theorem positive {s : ℝ} (hs : 1<s) : 0<quotient R s :=
  div_pos (full_positive R hs) (BitGenusTraceMonotone.positive R hs)

theorem differentiable {s : ℝ} (hs : 1<s) : DifferentiableAt ℝ (quotient R) s :=
  (full_differentiable R hs).div (BitGenusTraceMonotone.differentiable R hs)
    (BitGenusTraceMonotone.positive R hs).ne'

theorem log_slope_le {s : ℝ} (hs : 1<s)
    (traceNonneg : 0≤deriv (traceComplete R) s/traceComplete R s) :
    deriv (quotient R) s/quotient R s≤deriv (full R) s/full R s := by
  have hf := (full_positive R hs).ne'
  have ht := (BitGenusTraceMonotone.positive R hs).ne'
  have scalar (f t df dt : ℝ) (f0 : f ≠ 0) (t0 : t ≠ 0) :
      ((df*t-f*dt)/t^2)/(f/t)=df/f-dt/t := by
    field_simp [f0,t0] <;> ring
  have e : deriv (quotient R) s/quotient R s=
      deriv (full R) s/full R s-deriv (traceComplete R) s/traceComplete R s := by
    unfold quotient
    have h : deriv (fun x => full R x / traceComplete R x) s =
        (deriv (full R) s * traceComplete R s - full R s * deriv (traceComplete R) s) /
          (traceComplete R s)^2 :=
      deriv_div (full_differentiable R hs) (BitGenusTraceMonotone.differentiable R hs) ht
    rw [h]
    exact scalar _ _ _ _ hf ht
  rw [e]
  exact sub_le_self _ traceNonneg

end Trace
end BitGenusPhysicalQuotient

set_option linter.hashCommand false in
#print axioms BitGenusPhysicalQuotient.positive
set_option linter.hashCommand false in
#print axioms BitGenusPhysicalQuotient.differentiable
set_option linter.hashCommand false in
#print axioms BitGenusPhysicalQuotient.log_slope_le
