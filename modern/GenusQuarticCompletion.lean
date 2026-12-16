module
public import RiemannJensen.Dedekind.CompletedZetaAdapter
@[expose] public section

/-! Astra 6.2. The pole-cleared Dedekind completion of a field of signature
(0,2), normalized with the factor 1/2 used in the fibre-count argument. -/
namespace GenusQuarticCompletion
open RiemannJensen
open P2MW.S_NumberField_exists_completedDedekindZeta_package.FLT
open Gapsw80T16XiRightHalfBoundProof (gapsw80_t16_B1_closed)
open Gapsw80T36D1appXiEndpointResidueProof (gapsw80_t36_D1app_closed)

variable (K : Type) [Field K] [NumberField K]

theorem endpoints : entireDedekindXi K 0 ≠ 0 ∧ entireDedekindXi K 1 ≠ 0 := by
  obtain ⟨h₀, h₁⟩ := gapsw80_t36_D1app_closed K (rawDedekindXi K)
    (rawDedekindXi_entire K) (rawDedekindXi_eq K)
  exact ⟨mul_ne_zero (by norm_num) h₀, mul_ne_zero (by norm_num) h₁⟩

theorem growth : ∃ C : ℝ, ∀ s : ℂ, 2 ≤ ‖s‖ →
    Real.log ‖entireDedekindXi K s‖ ≤ C * ‖s‖ * Real.log ‖s‖ := by
  obtain ⟨C, hC⟩ := (Classical.choose_spec (gapsw80_t16_B1_closed K)).2.2
  refine ⟨max C 0, ?_⟩
  intro s hs
  have right : C * ‖s‖ * Real.log ‖s‖ ≤ max C 0 * ‖s‖ * Real.log ‖s‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (Real.log_nonneg (by linarith))
  by_cases h : rawDedekindXi K s = 0
  · simp only [entireDedekindXi_def, h, mul_zero, norm_zero, Real.log_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _)) (Real.log_nonneg (by linarith))
  · apply le_trans _ ((hC s hs).trans right)
    change Real.log ‖entireDedekindXi K s‖ ≤ Real.log ‖rawDedekindXi K s‖
    rw [entireDedekindXi_def, norm_mul, Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr h)]
    have hsmall : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    exact add_le_of_nonpos_left (Real.log_nonpos (norm_nonneg (1 / 2 : ℂ)) hsmall)

theorem actual
    (real_places : NumberField.InfinitePlace.nrRealPlaces K = 0)
    (complex_places : NumberField.InfinitePlace.nrComplexPlaces K = 2) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ s, G (1 - s) = G s) ∧ (∀ s, G (star s) = star (G s)) ∧
      (G 0 ≠ 0 ∧ G 1 ≠ 0) ∧
      (∃ C : ℝ, ∀ s : ℂ, 2 ≤ ‖s‖ → Real.log ‖G s‖ ≤ C * ‖s‖ * Real.log ‖s‖) ∧
      ∀ s : ℂ, 1 < s.re → G s = s * (s - 1) / 2 *
        (dedekindDiscriminantAbs K : ℂ) ^ (s / 2) *
        Complex.Gammaℂ s ^ 2 * NumberField.dedekindZeta K s := by
  refine ⟨entireDedekindXi K, entireDedekindXi_entire K, entireDedekindXi_functional K,
    entireDedekindXi_conj K, endpoints K, growth K, ?_⟩
  intro s hs
  simpa only [dedekindRealPlaces, dedekindComplexPlaces, dedekindGammaC, rawDedekindZeta,
    real_places, complex_places, pow_zero, mul_one] using
    entireDedekindXi_eq_product_of_one_lt_re K s hs

end GenusQuarticCompletion
#print axioms GenusQuarticCompletion.actual
