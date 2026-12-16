module

public import LPPPrimeProductComplete
public import LPPConductorLocalDegree
public import LPPStarkGeometry

@[expose] public section

/-! Astra 6.2. Exact raw quintic fibres from the remaining primary
arithmetic and geometric inputs. -/
namespace LPPFinalNativeFibres

theorem published
    (stark : LPPActualClassNumber.StarkInput)
    (factors : LPPConductorSpectral.FactorInput)
    (rosser : LPPPrimeProduct59.RosserSchoenfeld)
    (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    GuardedCantorRecognition.PublishedFibres :=
  LPPPrimeProductComplete.published stark (LPPConductorSpectral.finiteRing factors) rosser picard geometry

/-- Exact row-four fibre lower bound using the primary statements of
LPP II 4.2, 5.6, and 6.3, the two estimates in 5.9, and the chart
specialization of polarized Deligne and Torelli. -/
theorem published_by_sources
    (stark : LPPStarkGeometry.Proposition42)
    (polynomial : LPPConductorLocalDegree.PolynomialInput)
    (rosser : LPPPrimeProduct59.RosserSchoenfeld)
    (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) :
    GuardedCantorRecognition.PublishedFibres :=
  published (LPPStarkGeometry.stark stark) (LPPConductorLocalDegree.factors polynomial) rosser picard geometry
end LPPFinalNativeFibres

set_option linter.hashCommand false in
#print axioms LPPFinalNativeFibres.published

set_option linter.hashCommand false in
#print axioms LPPFinalNativeFibres.published_by_sources
