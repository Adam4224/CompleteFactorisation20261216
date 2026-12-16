module

public import LPPResidueDetReadback

@[expose] public section

/-! Astra 6.2. The primary conductor theorem uses the actual four finite
rings. Its polynomial, its unit factors and its local quotient orders require
no analytic or geometric hypothesis. -/
namespace LPPPrimaryPolynomial

theorem actual : LPPConductorLocalDegree.PolynomialInput :=
  LPPActualFrobeniusReadback.polynomial LPPPhysicalGraphCount.count LPPResidueDetReadback.readback

theorem published (stark : LPPStarkGeometry.Proposition42)
    (rosser : LPPPrimeProduct59.RosserSchoenfeld)
    (picard : LPPActualClassNumber.PicardFormulaInput)
    (geometry : LPPGeometryTransfer.PlaneInput) : GuardedCantorRecognition.PublishedFibres :=
  LPPFinalNativeFibres.published_by_sources stark actual rosser picard geometry

end LPPPrimaryPolynomial
set_option linter.hashCommand false in
#print axioms LPPPrimaryPolynomial.actual
set_option linter.hashCommand false in
#print axioms LPPPrimaryPolynomial.published
