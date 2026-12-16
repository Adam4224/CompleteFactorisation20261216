module

public import BitGenusPlaneRealization
public import BitGenusPlaneStabilizer
public import PublishedFibrePointCounts

@[expose] public section

/-! Astra 6.2. Discarding the diagonal orders removes the marked
automorphism comparison from the exact genus-two raw fibre theorem. -/
namespace BitGenusPlaneChartCount
open CantorRawQuinticFibre BitGenusPlaneExceptions BitGenusPlaneRealization

theorem exceptional_orders : FewExtraOrders := by
  intro p _ _ _ large
  refine ⟨BitGenusPlaneStabilizer.orders p,BitGenusPlaneStabilizer.orders_card p,?_⟩
  intro z hz f hf odd
  obtain ⟨deg,sq,eq⟩ := memOrderFibre.mp hf
  exact BitGenusPlaneStabilizer.stabilizer_le_two large.le sq deg odd (eq.symm ▸ hz)

theorem pointCount (arithmetic : LPPPrintedFibres.ClassNumberInput) (geometry : RationalCharts) :
    CantorPointCountFibres.LPPPointCountFibres :=
  PublishedFibrePointCounts.convert (published arithmetic (oddOrbit geometry) exceptional_orders)
end BitGenusPlaneChartCount
set_option linter.hashCommand false in
#print axioms BitGenusPlaneChartCount.pointCount
