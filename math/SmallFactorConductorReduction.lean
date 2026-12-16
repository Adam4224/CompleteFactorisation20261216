module

public import LPPPrimaryPolynomial
public import ProbeTowerCoarseRecognition

@[expose] public section

/-! Astra 6.2. The all-input recognition confidence uses three arithmetic
and geometric source assertions. The conductor estimates are proved on
the actual rings. No explicit prime-product estimate enters this bound. -/
namespace SmallFactorConductorReduction
open ProbeTowerCoarseRecognition

theorem dispatcher (rh : RiemannHypothesis) (stark : LPPStarkGeometry.Proposition42)
    (picard : LPPActualClassNumber.PicardFormulaInput) (geometry : LPPGeometryTransfer.PlaneInput) :
    DispatcherPrice :=
  returnedDyadic rh (ProbeTowerCoarseFibres.fibres (LPPStarkGeometry.stark stark)
    (LPPConductorSpectral.finiteRing (LPPConductorLocalDegree.factors LPPPrimaryPolynomial.actual))
    picard geometry)

open SmallFactorTreeGuarantee SmallFactorTreePrice Filter
open scoped Topology

theorem all_inputs (rh : RiemannHypothesis) (stark : LPPStarkGeometry.Proposition42)
    (picard : LPPActualClassNumber.PicardFormulaInput) (geometry : LPPGeometryTransfer.PlaneInput) :
    ∀ᶠ y : ℕ in atTop,∀ (B a L : ℕ)(pos : 0<a)(le : a≤B),
    2^(128*L)*count (fails (y:=y) (L:=L) (h:=B) pos le)≤2*a.size*Fintype.card (SmallFactorDispatcher.Coins B y L B) :=
  allInputs_of_dispatcher (dispatcher rh stark picard geometry)

end SmallFactorConductorReduction
set_option linter.hashCommand false in
#print axioms SmallFactorConductorReduction.all_inputs
