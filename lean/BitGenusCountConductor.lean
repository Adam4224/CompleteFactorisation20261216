module

public import BitGenusAnalyticPrimeProductUnconditional
public import BitGenusPlaneOrbit
public import BitGenusInputFibres

@[expose] public section

/-! Astra 6.2. Apply the sharp elementary prime product to the
four physical conductor rings, and use it in the exact raw count. -/
namespace BitGenusCountConductor

theorem conductor : LPPActualClassNumber.ConductorInput :=
  LPPActualConductorSharp.sharp
    (LPPConductorSpectral.finiteRing (LPPConductorLocalDegree.factors LPPPrimaryPolynomial.actual))
    BitGenusAnalyticPrimeProductUnconditional.input

theorem pointCount (stark : LPPStarkGeometry.Proposition42)
    (picard : LPPActualClassNumber.PicardFormulaInput) (geometry : BitGenusPlaneOrbit.OrbitMassInput) :
    CantorPointCountFibres.LPPPointCountFibres :=
  PublishedFibrePointCounts.convert (LPPPrintedFibres.published
    (LPPPrintedFibres.derive77 (LPPActualClassNumber.orderClassNumber
      (LPPStarkGeometry.stark stark) conductor picard))
    (BitGenusPlaneOrbit.exact_boundary.mp geometry))
end BitGenusCountConductor
set_option linter.hashCommand false in
#print axioms BitGenusCountConductor.conductor
