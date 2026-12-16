module

public import BitGenusDelignePolarization

@[expose] public section

/-! A totally positive algebraic integer has trace at least the field
degree. Equality is rigid. We use the norm and the strict tangent
inequality for log, with all four embeddings counted. -/
noncomputable section
namespace BitGenusTraceMinimum
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceDualLattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200

theorem minimum {K : Type} [Field K] [Algebra ℚ K] [Module.Finite ℚ K]
    (x : K) (integral : IsIntegral ℤ x)
    (real : ∀ σ : K →ₐ[ℚ] ℂ, (σ x).im = 0)
    (pos : ∀ σ : K →ₐ[ℚ] ℂ, 0 < (σ x).re)
    (bound : Algebra.trace ℚ K x ≤ (Module.finrank ℚ K : ℚ)) : x = 1 := by
  let a := fun σ : K →ₐ[ℚ] ℂ => (σ x).re
  have cast (σ : K →ₐ[ℚ] ℂ) : (a σ : ℂ) = σ x := by
    apply Complex.ext
    · rfl
    · exact (real σ).symm
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ integral)
  have prod : (∏ σ, a σ) = (n : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod,Complex.ofReal_intCast]
    simp_rw [cast]
    rw [← Algebra.norm_eq_prod_embeddings,← hn]
    simp
  have pn : (0:ℝ) < n := prod ▸ Finset.prod_pos (s := Finset.univ) (f := a) (fun σ _ => pos σ)
  have big : 1 ≤ ∏ σ, a σ := by
    rw [prod]
    exact_mod_cast (show 1 ≤ n from (show 0 < n by exact_mod_cast pn))
  have sum : (∑ σ, a σ) ≤ Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card]
    have h := congrArg Complex.re (trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ)
    rw [show (∑ σ : K →ₐ[ℚ] ℂ, σ x).re = ∑ σ, a σ from map_sum Complex.reAddGroupHom _ _] at h
    rw [← h]
    change ((Algebra.trace ℚ K x : ℚ) : ℝ) ≤ _
    exact_mod_cast bound
  by_contra ne
  have nonempty : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have strict : (∑ σ, Real.log (a σ)) < ∑ σ, (a σ - 1) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro σ _
    apply Real.log_lt_sub_one_of_pos (pos σ)
    intro h
    change a σ = 1 at h
    exact ne (σ.injective ((cast σ).symm.trans (by rw [h,Complex.ofReal_one,map_one])))
  rw [← Real.log_prod (fun σ _ => (pos σ).ne'),Finset.sum_sub_distrib] at strict
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at strict
  exact (not_lt_of_ge (Real.log_nonneg big)) (strict.trans_le (sub_nonpos.mpr sum))

variable {p : ℕ} {a b : ℤ}
theorem cm (R : Regular p a b) (x : CM p a b) (integral : IsIntegral ℤ x)
    (real : bar p a b x = x) (pos : Positive x) (bound : Algebra.trace ℚ (CM p a b) x ≤ 4) :
    x = 1 := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let e : QuarticField p a b ≃ₐ[ℚ] CM p a b := quarticEquiv R.large R.box R.regular
  have deg : Module.finrank ℚ (QuarticField p a b) = 4 :=
    e.toLinearEquiv.finrank_eq.trans
      ((Module.finrank_eq_card_basis (rationalBasis (p:ℤ) a b)).trans (Fintype.card_fin 4))
  apply e.symm.injective
  rw [map_one]
  refine minimum _ (integral.map e.symm) (fun σ => real_image R real (σ.comp e.symm.toAlgHom))
    (fun σ => pos (σ.comp e.symm.toAlgHom)) ?_
  rw [Algebra.trace_eq_of_algEquiv,deg,Nat.cast_ofNat]
  exact bound

end BitGenusTraceMinimum
set_option linter.hashCommand false in
#print axioms BitGenusTraceMinimum.cm
