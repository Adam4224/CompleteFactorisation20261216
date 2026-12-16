module

public import BitGenusQuadraticConductor
public import BitGenusStarkIdentification

@[expose] public section

/-! Close the analytic and class-number parts of the genus-two fibre estimate
under the same RH and Dirichlet GRH used by the factoring argument. -/
noncomputable section
namespace BitGenusAnalyticClosure
open NumberField LPPActualClassNumber LPPActualPicard LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPCMMajorOrder
open BitGenusStarkIdentification BitGenusQuadraticCharacter
open scoped Polynomial
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option maxRecDepth 10000

theorem on_ray (K : Type) [Field K] [NumberField K] {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m)
    (factorization : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s)
    (x : ℝ) (hx : 1 < x) :
    (BitGenusIdealZeta.value K x : ℂ) =
      riemannZeta (x : ℂ) * CharacterAbel.continued χ (x : ℂ) := by
  have h : 1 < (x : ℂ).re := hx
  exact (GenusQuarticResidue.series K hx).trans ((factorization x h).trans
    (congrArg (riemannZeta (x : ℂ) * ·)
      ((χ.LFunction_eq_LSeries h).trans (CharacterAbel.agrees (NeZero.pos m) χ h).symm)))

theorem quadratic (K : Type) [Field K] [NumberField K] :
    BitQuarticStarkImport.QuadraticFactors K := by
  intro S degree
  obtain ⟨m, hm, χ, ne, prim, _, _, fac⟩ := factor S degree
  exact ⟨m, NeZero.pos m, χ, ne, prim, on_ray S χ fac⟩

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
    [Fact (Irreducible (TracePolynomial a b))]

theorem trace_formula (R : Regular p a b) :
    ∃ χ : CharacterPhases.Character (realDisc a b R.regular), χ ≠ 1 ∧
      maximalInvariant (TraceOrder a b) =
        Real.sqrt (realDisc a b R.regular)/4 * (CharacterAbel.continued χ 1).re := by
  let K := TraceOrder a b
  obtain ⟨m, hm, χ, ne, prim, inv, parity, fac⟩ := factor K (finrankTrace a b)
  obtain ⟨r,c⟩ := trace_signature R
  have level : m = realDisc a b R.regular := BitGenusQuadraticConductor.level K χ r c ne prim inv
    (parity (LPPStarkGeometry.allReal R)) fac
  subst m
  exact ⟨χ, ne, BitGenusTraceCharacterResidue.actual R χ ne (trace_residue R) (on_ray K χ fac)⟩

theorem class_bound (R : Regular p a b) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    sqrtRatio R / ((21.243*4.270*5 : ℝ) * logDisc R) ≤ actualRatio R := by
  obtain ⟨χ, nc, formula⟩ := trace_formula R
  exact BitQuarticStarkImport.classBound R rh grh (stark R)
    (quadratic (QuarticField p a b)) χ nc formula

theorem proposition42 (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    LPPStarkGeometry.Proposition42 := by
  intro p a b R
  let : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  intro _
  exact class_bound R rh grh

theorem class_number (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    LPPPrintedFibres.ClassNumberInput :=
  LPPPrintedFibres.derive77 (orderClassNumber
    (LPPStarkGeometry.stark (proposition42 rh grh))
    BitGenusCountConductor.conductor BitGenusNormPicard.picard)

/-- The remaining input is purely geometric. No class-number estimate,
character identity or quartic completion is passed in. -/
theorem pointCount (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (geometry : BitGenusPlaneExceptions.OddOrbitInput) :
    CantorPointCountFibres.LPPPointCountFibres :=
  PublishedFibrePointCounts.convert (BitGenusPlaneExceptions.published
    (class_number rh grh) geometry BitGenusPlaneChartCount.exceptional_orders)

theorem pointCount_of_charts (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (geometry : BitGenusPlaneRealization.RationalCharts) :
    CantorPointCountFibres.LPPPointCountFibres :=
  pointCount rh grh (BitGenusPlaneRealization.oddOrbit geometry)

end BitGenusAnalyticClosure
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticClosure.quadratic
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticClosure.trace_formula
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticClosure.proposition42
set_option linter.hashCommand false in
#print axioms BitGenusAnalyticClosure.pointCount
