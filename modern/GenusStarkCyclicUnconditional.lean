module
public import GenusStarkCyclicActual
import GenusStarkCyclotomicEmbedding
import GenusWeilConjugateGeometry
@[expose] public section

/-! Astra 6.2. Supply the cyclic Stark descent with the proved cyclotomic
embedding theorem, closing the remaining case of the literal quartic. -/
namespace GenusStarkCyclicUnconditional
open RiemannJensen GenusWeilQuartic GenusWeilConjugateGeometry

theorem actual {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    (large : 8100 ≤ p) (box : InBox p a b)
    {β : ℝ} (lo : 1-1/(16*Real.log (dedekindDiscriminantAbs (QuarticField p a b))) ≤ β)
    (hi : β < 1) (root : entireDedekindXi (QuarticField p a b) (β:ℂ) = 0) :
    ∃ S : IntermediateField ℚ (QuarticField p a b),
      Module.finrank ℚ S = 2 ∧ analyticDedekindZeta S (β:ℂ) = 0 := by
  apply GenusStarkCyclicActual.actual large box _ lo hi root
  intro gal cyc
  let : IsGalois ℚ (QuarticField p a b) := gal
  let : IsCyclic (QuarticField p a b ≃ₐ[ℚ] QuarticField p a b) := cyc
  obtain ⟨x,_,_⟩ := distinct_traces (a:=a) (b:=b) (show p ≠ 0 by omega)
  exact GenusStarkCyclotomicEmbedding.subfield _
    ((rootFieldEquiv x).toLinearEquiv.finrank_eq.trans (root_field_degree x))

end GenusStarkCyclicUnconditional

#print axioms GenusStarkCyclicUnconditional.actual
