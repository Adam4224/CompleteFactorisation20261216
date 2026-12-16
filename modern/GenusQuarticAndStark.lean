module
public import GenusQuarticPrintedInputs
public import GenusWeilRegular
import GenusStarkCyclicUnconditional
@[expose] public section

/-! Astra 6.2. Quartic completion and Stark descent from the coefficient
hypotheses used by the genus-two fibre-count argument. -/
noncomputable section
namespace GenusQuarticAndStark
open GenusWeilQuartic GenusQuarticResidue GenusQuarticAnalyticInputs RiemannJensen Filter
open scoped Topology

structure Conclusions (K : Type) [Field K] [NumberField K] : Prop where
  entire : Differentiable ℂ (entireDedekindXi K)
  functional : ∀ z : ℂ, entireDedekindXi K (1-z) = entireDedekindXi K z
  conjugate : ∀ z : ℂ, entireDedekindXi K (star z) = star (entireDedekindXi K z)
  endpoints : entireDedekindXi K 0 ≠ 0 ∧ entireDedekindXi K 1 ≠ 0
  product : ∀ x : ℝ, 1 < x → entireDedekindXi K (x:ℂ) =
    (x:ℂ)*((x:ℂ)-1)/2 * (dedekindDiscriminantAbs K : ℂ)^((x:ℂ)/2) *
    Complex.Gammaℝ (x:ℂ)^0 * Complex.Gammaℂ (x:ℂ)^2 * (realIdealSeries K x : ℂ)
  canonical : ∃ B : ℂ, ∀ s : ℝ, s < 0 ∨ 1 < s →
    HasSum (fun i : RootCopies K => ((s:ℂ)-i.1.val)⁻¹ + i.1.val⁻¹)
      (deriv (entireDedekindXi K) (s:ℂ)/entireDedekindXi K (s:ℂ)-B)
  residue : Tendsto (fun s : ℝ => (s-1)*realIdealSeries K s) (𝓝[>] 1)
    (𝓝 (((2*Real.pi)^2/Real.sqrt (dedekindDiscriminantAbs K))*invariant K))
  descent : ∀ β : ℝ, entireDedekindXi K (β:ℂ) = 0 →
    1-1/(16*Real.log (dedekindDiscriminantAbs K)) ≤ β → β < 1 →
    ∃ S : IntermediateField ℚ K, Module.finrank ℚ S = 2 ∧ analyticDedekindZeta S (β:ℂ) = 0

theorem actual {p : ℕ} {a b : ℤ} (large : 8100 ≤ p) (box : InBox p a b)
    (regular : ¬∃ d : ℤ, d^2 = a^2-4*b) :
    letI : Fact (Irreducible (Quartic p a b)) := ⟨GenusWeilRegular.admissible large box regular⟩
    Conclusions (QuarticField p a b) := by
  letI : Fact (Irreducible (Quartic p a b)) := ⟨GenusWeilRegular.admissible large box regular⟩
  obtain ⟨ent,fe,refl,ends,prod,zeros,res⟩ := GenusQuarticPrintedInputs.actual large box
  exact ⟨ent,fe,refl,ends,prod,zeros,res,
    fun _ hzero lo hi => GenusStarkCyclicUnconditional.actual large box lo hi hzero⟩

end GenusQuarticAndStark
#print axioms GenusQuarticAndStark.actual
