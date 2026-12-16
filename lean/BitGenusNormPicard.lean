module

public import BitGenusNormPicardAssembly
public import BitGenusRealNormComparison

@[expose] public section

/-! Astra 6.2. The relative Picard class-number inequality for the actual orders. -/
namespace BitGenusNormPicard
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField
open LPPQuarticRealSubfield LPPActualClassNumber

theorem picard : PicardFormulaInput := by
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  exact BitGenusNormPicardAssembly.mass_of_comparison R
    (BitGenusRealNormComparison.comparison R).le
end BitGenusNormPicard
set_option linter.hashCommand false in
#print axioms BitGenusNormPicard.picard
