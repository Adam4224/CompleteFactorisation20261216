module

public import BitGenusRationalGammaBound
public import BitGenusRationalPole
public import BitGenusZetaTail
public import BitGenusRealZetaBound

@[expose] public section

/-! Astra 6.2. The comparison-point estimate from the rational zeta
integral test and Gamma convexity for every actual quadratic trace field. -/
noncomputable section
namespace BitGenusRealSample
open BitGenusRealZetaBound LPPActualPicard LPPCMMajorOrder LPPTraceField
open scoped Polynomial

theorem rational {s : ℝ} (hs : 1 < s) (h3 : s ≤ 3) : rationalXi s ^ 2 ≤ s/4 := by
  have tail := BitGenusZetaTail.zeta_le hs
  rw [←zetaQ_eq_series hs] at tail
  have z : 0 ≤ zetaQ s := by
    rw [zetaQ_eq_series hs]
    exact tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [rationalXi,if_neg hs.ne']
  exact BitGenusRationalGammaBound.xi_sq_le hs h3 z
    (BitGenusRationalPole.bound hs h3 tail)

theorem actual {p : ℕ} {a b : ℤ} [Fact (Irreducible (TracePolynomial a b))]
    (R : Regular p a b)
    (mono : MonotoneOn (traceComplete R) (Set.Ioc 1 (comparisonPoint (realDisc a b R.regular)))) :
    8/(Real.exp 1*Real.log (realDisc a b R.regular)*Real.sqrt (realDisc a b R.regular)) ≤
      (traceComplete R (BitGenusAnalyticTestValue.sample (fullDisc R)))⁻¹ := by
  have d2 := NumberField.abs_discr_gt_two (K := TraceOrder a b) (by rw [finrankTrace]; decide)
  rw [Int.abs_eq_natAbs] at d2
  change 2 < ((realDisc a b R.regular : ℕ) : ℤ) at d2
  have d3 : 3 ≤ realDisc a b R.regular := by omega
  have hd : (3 : ℝ) ≤ realDisc a b R.regular := by exact_mod_cast d3
  exact BitGenusRealZetaBound.actual R
    (rational (comparisonPoint_gt_one (lt_of_lt_of_le (by norm_num) hd)) (comparisonPoint_le_three hd)) mono

end BitGenusRealSample
set_option linter.hashCommand false in
#print axioms BitGenusRealSample.actual
