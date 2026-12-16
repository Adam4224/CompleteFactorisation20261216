module
public import GenusQuarticResidue
@[expose] public section

/-! Astra 6.2. All completion and residue inputs with the manuscript's
normalization, ideal weights, and multiplicity convention, in one theorem. -/
namespace GenusQuarticPrintedInputs
open RiemannJensen GenusWeilQuartic GenusQuarticResidue GenusQuarticAnalyticInputs Filter
open scoped Topology

theorem actual {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b) :
    let K := QuarticField p a b
    let G := entireDedekindXi K
    Differentiable ℂ G ∧ (∀ z : ℂ, G (1-z) = G z) ∧
    (∀ z : ℂ, G (star z) = star (G z)) ∧ (G 0 ≠ 0 ∧ G 1 ≠ 0) ∧
    (∀ x : ℝ, 1 < x → G (x:ℂ) = (x:ℂ)*((x:ℂ)-1)/2 *
      (dedekindDiscriminantAbs K : ℂ)^((x:ℂ)/2) * Complex.Gammaℝ (x:ℂ)^0 *
      Complex.Gammaℂ (x:ℂ)^2 * (realIdealSeries K x : ℂ)) ∧
    (∃ B : ℂ, ∀ s : ℝ, s < 0 ∨ 1 < s →
      HasSum (fun i : RootCopies K => ((s:ℂ)-i.1.val)⁻¹ + i.1.val⁻¹)
        (deriv G (s:ℂ)/G (s:ℂ)-B)) ∧
    Tendsto (fun s : ℝ => (s-1)*realIdealSeries K s) (𝓝[>] 1)
      (𝓝 (((2*Real.pi)^2/Real.sqrt (dedekindDiscriminantAbs K))*invariant K)) := by
  let K := QuarticField p a b
  refine ⟨entireDedekindXi_entire K,entireDedekindXi_functional K,entireDedekindXi_conj K,
    GenusQuarticCompletion.endpoints K,?_,canonical large box,residue large box⟩
  intro x hx
  rw [pow_zero,mul_one,series K hx]
  exact completion_product large box (x:ℂ) hx

end GenusQuarticPrintedInputs
#print axioms GenusQuarticPrintedInputs.actual
