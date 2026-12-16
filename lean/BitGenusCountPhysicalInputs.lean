module

public import BitGenusNormPicard
public import BitGenusCountConductor
public import BitGenusPlaneChartCount

@[expose] public section

/-! Astra 6.2. Assemble the physical order computation and the sharp
conductor estimate in the native raw quintic point-count theorem. -/
namespace BitGenusCountPhysicalInputs
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPTraceField
open LPPQuarticRealSubfield LPPActualClassNumber

theorem pointCount (stark : LPPStarkGeometry.Proposition42)
    (geometry : BitGenusPlaneOrbit.OrbitMassInput) : CantorPointCountFibres.LPPPointCountFibres :=
  BitGenusCountConductor.pointCount stark BitGenusNormPicard.picard geometry

theorem pointCount_of_charts (stark : LPPStarkGeometry.Proposition42)
    (geometry : BitGenusPlaneRealization.RationalCharts) : CantorPointCountFibres.LPPPointCountFibres :=
  BitGenusPlaneChartCount.pointCount (LPPPrintedFibres.derive77
    (orderClassNumber (LPPStarkGeometry.stark stark) BitGenusCountConductor.conductor
      BitGenusNormPicard.picard)) geometry
end BitGenusCountPhysicalInputs
set_option linter.hashCommand false in
#print axioms BitGenusCountPhysicalInputs.pointCount
