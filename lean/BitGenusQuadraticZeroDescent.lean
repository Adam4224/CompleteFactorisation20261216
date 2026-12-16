module

public import BitGenusDirichletGRHImport
public import BitGenusQuarticDiscriminant
public import BitGenusAnalyticNormalTower
public import BitGenusAnalyticTestValue

@[expose] public section

/-! Astra 6.2. Use precisely the rational and Dirichlet conclusions at
the real zero descended by Stark's Lemma 10. -/
noncomputable section
namespace BitGenusQuadraticZeroDescent
open LPPActualPicard LPPActualClassNumber LPPWeilFieldModel
open LPPQuarticRealSubfield LPPCMMajorOrder BitGenusAnalyticTestValue
open scoped Polynomial
set_option synthInstance.maxHeartbeats 1400000
set_option synthInstance.maxSize 240
set_option maxHeartbeats 4000000

theorem quadratic_product_ne_zero (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {m : ℕ} (hm : 0 < m) (χ : CharacterPhases.Character m)
    (nonprincipal : χ ≠ 1) (primitive : DirichletCharacter.IsPrimitive χ) {β : ℝ}
    (lo : 1/2 < β) (hi : β < 1) :
    riemannZeta (β : ℂ) * CharacterAbel.continued χ (β : ℂ) ≠ 0 := by
  apply mul_ne_zero
  · intro zero
    have regular : ¬ ∃ n : ℕ, (β : ℂ) = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, e⟩
      have h := congrArg Complex.re e
      simp at h
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have off : (β : ℂ) ≠ 1 := by
      intro h
      have e := congrArg Complex.re h
      simp at e
      linarith
    exact (ne_of_gt lo) (rh _ zero regular off)
  · intro zero
    exact (ne_of_gt lo) (grh m hm χ nonprincipal primitive β (by change 0 < β; linarith) zero)

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
  [Fact (Irreducible (LPPTraceField.TracePolynomial a b))]

/-- The two external statements have different content. Descent concerns
zeros of the quartic field. Factorization concerns only degree-two fields. -/
theorem separated (R : Regular p a b) {ι : Type*} (ρ : ι → ℂ)
    (subfieldZeta : IntermediateField ℚ (QuarticField p a b) → ℂ → ℂ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (strip : ∀ i, (ρ i).re < 1)
    (descent : ∀ i, (ρ i).im = 0 → 1-cut (fullDisc R)/4 ≤ (ρ i).re →
      ∃ S : IntermediateField ℚ (QuarticField p a b), Module.finrank ℚ S = 2 ∧
        subfieldZeta S ((ρ i).re : ℂ) = 0)
    (factorization : ∀ S : IntermediateField ℚ (QuarticField p a b),
      Module.finrank ℚ S = 2 →
      ∃ (m : ℕ) (_ : 0 < m) (χ : CharacterPhases.Character m), χ ≠ 1 ∧ DirichletCharacter.IsPrimitive χ ∧
        ∀ β : ℝ, 1/2 < β → β < 1 →
          subfieldZeta S β = riemannZeta β * CharacterAbel.continued χ β) :
    ∀ i, (ρ i).im = 0 → (ρ i).re < 1-cut (fullDisc R)/4 := by
  intro i real
  by_contra! near
  obtain ⟨S,deg,zero⟩ := descent i real near
  obtain ⟨m,hm,χ,nc,prim,prod⟩ := factorization S deg
  have large := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
  have small : cut (fullDisc R) < 1 := by
    unfold cut
    apply (div_lt_iff₀ (by linarith only [large])).mpr
    linarith only [large]
  have above : 1/2 < (ρ i).re := by linarith only [small, near]
  rw [prod _ above (strip i)] at zero
  exact quadratic_product_ne_zero rh grh hm χ nc prim above (strip i) zero

end BitGenusQuadraticZeroDescent
set_option linter.hashCommand false in
#print axioms BitGenusQuadraticZeroDescent.separated
