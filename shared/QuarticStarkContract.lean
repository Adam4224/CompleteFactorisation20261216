module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
@[expose] public section

/-! Astra 6.2. The quartic completion and Stark descent statement
compiled verbatim by Lean 4.8 and 4.36. The specializing modules supply
the field data, the ordinary real ideal series, and analytic multiplicity. -/
namespace QuarticStarkContract
open Filter
open scoped Topology

def Holds (S : Type u) (degree : S → ℕ) (D invK : ℝ)
    (series : ℝ → ℝ) (subseries : S → ℝ → ℝ)
    (mult : (G : ℂ → ℂ) → Differentiable ℂ G → ℂ → ℕ) : Prop :=
  ∃ (G : ℂ → ℂ) (hG : Differentiable ℂ G) (B : ℂ) (Z : S → ℂ → ℂ),
    (∀ z : ℂ, G (1-z) = G z) ∧
    (∀ z : ℂ, G (star z) = star (G z)) ∧
    (G 0 ≠ 0 ∧ G 1 ≠ 0) ∧
    (∀ x : ℝ, 1 < x → G (x:ℂ) =
      (x:ℂ)*((x:ℂ)-1)/2 * (D:ℂ)^((x:ℂ)/2) *
        Complex.Gammaℝ (x:ℂ)^0 * Complex.Gammaℂ (x:ℂ)^2 * (series x:ℂ)) ∧
    (∀ s : ℝ, s < 0 ∨ 1 < s →
      HasSum (fun i : (Σ z : {z : ℂ // G z = 0}, Fin (mult G hG z.val)) =>
        ((s:ℂ)-i.1.val)⁻¹ + i.1.val⁻¹) (deriv G (s:ℂ)/G (s:ℂ)-B)) ∧
    Tendsto (fun s : ℝ => (s-1)*series s) (𝓝[>] 1)
      (𝓝 (((2*Real.pi)^2/Real.sqrt D)*invK)) ∧
    (∀ F : S, DifferentiableOn ℂ (Z F) ({1}ᶜ : Set ℂ) ∧
      ∀ x : ℝ, 1 < x → Z F (x:ℂ) = (subseries F x:ℂ)) ∧
    (∀ β : ℝ, G (β:ℂ) = 0 → 1-1/(16*Real.log D) ≤ β → β < 1 →
      ∃ F : S, degree F = 2 ∧ Z F (β:ℂ) = 0)

end QuarticStarkContract
