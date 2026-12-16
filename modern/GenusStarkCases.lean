module
public import GenusWeilQuartic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import RiemannJensen.Dedekind.ContinuedZeta
import GenusStarkOctic
import GenusStarkNormalBiquadratic
import GenusWeilQuarticClosureFour
import GenusNormalQuarticSubfields
@[expose] public section

/-! Astra 6.2. Dispatch Stark's exceptional-zero descent for the literal
Weil quartic, isolating the cyclic quartic descent as the remaining input. -/
namespace GenusStarkCases
open GenusWeilQuartic GenusWeilConjugateGeometry RiemannJensen

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
local notation "QF" => QuarticField p a b

def CyclicDescent (K : Type) [Field K] [NumberField K] : Prop :=
  IsGalois ℚ K → IsCyclic (K ≃ₐ[ℚ] K) →
  ∀ {β : ℝ}, 1-1/(16*Real.log (dedekindDiscriminantAbs K)) ≤ β → β < 1 →
    entireDedekindXi K (β:ℂ) = 0 →
    ∃ S : IntermediateField ℚ K, Module.finrank ℚ S = 2 ∧ analyticDedekindZeta S (β:ℂ) = 0

theorem actual (large : 8100 ≤ p) (box : InBox p a b) (cyclicDescent : CyclicDescent QF)
    {β : ℝ} (lo : 1-1/(16*Real.log (dedekindDiscriminantAbs QF)) ≤ β) (hi : β < 1)
    (root : entireDedekindXi QF (β:ℂ) = 0) :
    ∃ S : IntermediateField ℚ QF, Module.finrank ℚ S = 2 ∧ analyticDedekindZeta S (β:ℂ) = 0 := by
  classical
  have hp : p ≠ 0 := by omega
  rcases closure_degree_actual (a:=a) (b:=b) hp with four | eight
  · obtain ⟨x,_,_⟩ := distinct_traces (a:=a) (b:=b) hp
    let normal : IsGalois ℚ QF := GenusWeilQuarticClosureFour.galois four x
    have deg : Module.finrank ℚ QF = 4 :=
      (rootFieldEquiv x).toLinearEquiv.finrank_eq.trans (root_field_degree x)
    by_cases cyclic : IsCyclic (QF ≃ₐ[ℚ] QF)
    · exact cyclicDescent normal cyclic lo hi root
    · obtain ⟨A,B,a2,b2,ne⟩ := GenusNormalQuarticSubfields.exists_distinct_quadratic QF deg cyclic
      exact GenusStarkNormalBiquadratic.actual QF deg A B a2 b2 ne lo hi root
  · exact GenusStarkOctic.actual large box eight lo hi root

end GenusStarkCases

#print axioms GenusStarkCases.actual
