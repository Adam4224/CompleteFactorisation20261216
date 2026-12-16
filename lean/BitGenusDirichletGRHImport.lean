module

public import CharacterAbel
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

/-! Astra 6.2. Transfer the two Alpöge–Claude Dirichlet conclusions through
the characterization of Mathlib's L-function by its series and holomorphy.
Lean 4.8 predates that L-function API, so its function is a parameter here. -/
noncomputable section
namespace BitGenusDirichletGRHImport
open Complex Filter CharacterPhases
open scoped Topology LSeries.notation

theorem zetaStatement :
    RiemannHypothesis ↔
      ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) →
        s ≠ 1 → s.re = 1 / 2 := Iff.rfl

theorem ofAlpogeClaude
    (F : ∀ (m : ℕ) [NeZero m], Character m → ℂ → ℂ)
    (holomorphic : ∀ (m : ℕ) [NeZero m] (χ : Character m), χ ≠ 1 →
      Differentiable ℂ (F m χ))
    (series : ∀ (m : ℕ) [NeZero m] (χ : Character m) (s : ℂ), 1 < s.re →
      F m χ s = LSeries ↗χ s)
    (rightOfHalf : ∀ (m : ℕ) [NeZero m] (χ : Character m) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → F m χ s ≠ 0)
    (zerosOnLine : ∀ (m : ℕ) [NeZero m] (χ : Character m) (s : ℂ),
      0 < s.re → s.re < 1 → F m χ s = 0 → s.re = 1 / 2) :
    CharacterAbel.GRH := by
  intro m hm χ non _ s hs hz
  letI : NeZero m := ⟨hm.ne'⟩
  let U := {z : ℂ | 0 < z.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have cv : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have reg : DifferentiableOn ℂ (CharacterAbel.continued χ) U :=
    fun _ h => (CharacterAbel.regular hm χ non h).differentiableWithinAt
  have atTwo : CharacterAbel.continued χ =ᶠ[𝓝 (2 : ℂ)] F m χ := by
    have rightOpen : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
      change (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [rightOpen.mem_nhds h] with z hz'
    exact (CharacterAbel.agrees hm χ hz').trans (series m χ z hz').symm
  have eq := (reg.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq
    ((holomorphic m χ non).differentiableOn.analyticOnNhd op) cv.isPreconnected
    (z₀ := (2 : ℂ)) (by dsimp [U]; norm_num) atTwo
  have zero : F m χ s = 0 := (eq hs).symm.trans hz
  by_cases h : s.re < 1
  · exact zerosOnLine m χ s hs h zero
  · exact False.elim (rightOfHalf m χ s (by linarith) (Or.inl non) zero)

end BitGenusDirichletGRHImport
#print axioms BitGenusDirichletGRHImport.zetaStatement
#print axioms BitGenusDirichletGRHImport.ofAlpogeClaude
