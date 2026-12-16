module

public import BitGenusQuadraticZeroDescent
public import BitGenusRectangleUniqueness
public import BitGenusQuarticZeroTest
public import BitGenusCharacterOneBound
public import BitGenusQuarticEndpointOnly
public import BitGenusCountPhysicalInputs
public import BitGenusHadamardDensity
public import BitGenusHadamardNormalization
public import BitGenusHadamardSummability
public import BitGenusQuarticCompletionMatch
public import BitGenusQuarticReflection
public import BitGenusQuarticPhysicalStrip
public import BitGenusZeroDivisorSymmetry

@[expose] public section

/-! Astra 6.2. The physical genus-two count from the quartic analytic
inputs, quadratic Dirichlet identities, and rational curve realization. -/
noncomputable section
namespace BitGenusDirichletFibreCount
open Filter LPPActualPicard LPPActualClassNumber LPPCMMajorOrder LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField BitGenusAnalyticTestValue
open BitGenusAbsoluteZetaReduction BitGenusQuarticEstimates
open scoped Polynomial Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 1400000
set_option synthInstance.maxSize 240
set_option maxHeartbeats 5000000

section Fields
variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
  [Fact (Irreducible (TracePolynomial a b))]

/-- Supply the quartic input from the usual genus-one Hadamard formula
for an entire completion. All convergence at the endpoint and cancellation
of the exponential constant follow here from that formula. -/
def canonicalExpansion (R : Regular p a b) {ι : Type*} (ρ : ι → ℂ) (reflect : ι ≃ ι)
    (strip : ∀ i, 0 < (ρ i).re ∧ (ρ i).re < 1) (symmetry : ∀ i, ρ (reflect i) = 1-ρ i)
    (G : ℂ → ℂ) (entire : Differentiable ℂ G) (fe : ∀ z, G (1-z) = G z)
    (agree : ∀ x : ℝ, 1 < x → G x = BitGenusQuarticCompletionMatch.product R x)
    (b₀ : ℂ) (canonical : ∀ s : ℝ, s < 0 ∨ 1 < s →
      HasSum (fun i => BitGenusHadamardNormalization.regularized s (ρ i))
        (deriv G (s:ℂ)/G (s:ℂ) - b₀)) : Expansion (full R) ι := by
  let L := fun s : ℝ => deriv G (s:ℂ)/G (s:ℂ)
  have atTwo := canonical 2 (Or.inr (by norm_num))
  have weights := BitGenusHadamardDensity.weight ρ strip (by
    simpa only [BitGenusHadamardNormalization.regularized, Complex.ofReal_ofNat] using atTwo.summable)
  apply BitGenusHadamardNormalization.expansion _ ρ reflect L b₀ strip symmetry
  · intro s _
    simpa only [L, Complex.ofReal_sub, Complex.ofReal_one] using
      BitGenusHadamardNormalization.logDeriv_reflect G fe (s:ℂ) (entire _)
  · intro s hs
    exact ⟨(canonical s (Or.inr hs)).summable,
      (canonical (1-s) (Or.inl (by linarith))).summable⟩
  · intro s hs
    have right := (canonical s (Or.inr hs)).tsum_eq
    have left := (canonical (1-s) (Or.inl (by linarith))).tsum_eq
    dsimp only [L]
    rw [right,left]
    constructor <;> ring
  · exact BitGenusHadamardSummability.paired_summable ρ strip weights
  · intro s hs
    exact BitGenusQuarticCompletionMatch.log_deriv_eq R G hs (entire _) agree

/-- Source statements for each actual field. The cutoff in zeroDescent is
exactly that of Stark's Lemma 10. The character in the trace formula has
modulus equal to the absolute trace discriminant. -/
structure Sources (R : Regular p a b) where
  G : ℂ → ℂ
  entire : Differentiable ℂ G
  agree : ∀ x : ℝ, 1 < x → G x = BitGenusQuarticCompletionMatch.product R x
  functional : ∀ z, G (1-z) = G z
  constant : ℂ
  canonical : ∀ s : ℝ, s < 0 ∨ 1 < s →
    HasSum (fun i : BitGenusZeroDivisorSymmetry.Indices G (fun z => entire.analyticAt z) =>
      BitGenusHadamardNormalization.regularized s (BitGenusZeroDivisorSymmetry.root i))
      (deriv G (s:ℂ)/G (s:ℂ) - constant)
  quarticResidue : Tendsto (fun s : ℝ => (s-1)*BitGenusIdealZeta.value (QuarticField p a b) s)
    (𝓝[>] 1) (𝓝 (((2*Real.pi)^2/Real.sqrt (fullDisc R))*maximalInvariant (QuarticField p a b)))
  subfieldZeta : IntermediateField ℚ (QuarticField p a b) → ℂ → ℂ
  zeroDescent : ∀ β : ℝ, G β = 0 → 1-cut (fullDisc R)/4 ≤ β → β < 1 →
    ∃ S : IntermediateField ℚ (QuarticField p a b), Module.finrank ℚ S = 2 ∧
      subfieldZeta S β = 0
  quadraticFactors : ∀ S : IntermediateField ℚ (QuarticField p a b),
    Module.finrank ℚ S = 2 →
    ∃ (m : ℕ) (_ : 0 < m) (χ : CharacterPhases.Character m), χ ≠ 1 ∧ DirichletCharacter.IsPrimitive χ ∧
      ∀ β : ℝ, 1/2 < β → β < 1 →
        subfieldZeta S β = riemannZeta β * CharacterAbel.continued χ β
  traceCharacter : CharacterPhases.Character (realDisc a b R.regular)
  nonprincipal : traceCharacter ≠ 1
  traceClassFormula : maximalInvariant (TraceOrder a b) =
    Real.sqrt (realDisc a b R.regular)/4 * (CharacterAbel.continued traceCharacter 1).re

theorem classBound (R : Regular p a b) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (s : Sources R) :
    sqrtRatio R/((21.243*4.270*5:ℝ)*logDisc R) ≤ actualRatio R := by
  have large := BitGenusQuarticDiscriminant.log_fullDisc_gt_two R
  have hd : 0 < cut (fullDisc R) :=
    one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [large]))
  let analytic := fun z => s.entire.analyticAt z
  let ρ : BitGenusZeroDivisorSymmetry.Indices s.G analytic → ℂ := BitGenusZeroDivisorSymmetry.root
  have nonzero : ∃ z, s.G z ≠ 0 := by
    refine ⟨((2:ℝ):ℂ), ?_⟩
    rw [s.agree 2 (by norm_num),BitGenusQuarticCompletionMatch.product_eq]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num)
      (BitGenusPhysicalQuotient.full_positive R (by norm_num))).ne'
  have roots (i) : s.G (ρ i) = 0 := i.1.property
  have strip (i) := BitGenusQuarticPhysicalStrip.strip R s.entire s.agree s.functional s.quarticResidue (roots i)
  let e := BitGenusZeroDivisorSymmetry.reflection analytic nonzero s.functional
  let quartic := canonicalExpansion R ρ e strip
    (BitGenusZeroDivisorSymmetry.reflection_root analytic nonzero s.functional)
    s.G s.entire s.functional s.agree s.constant s.canonical
  have gap := BitGenusQuadraticZeroDescent.separated R ρ s.subfieldZeta rh grh
    (fun i => (strip i).2) (fun i h low => by
      have eq : ((ρ i).re : ℂ) = ρ i := Complex.ext rfl (by simpa only [Complex.ofReal_im] using h.symm)
      exact s.zeroDescent _ (eq.symm ▸ roots i) low (strip i).2) s.quadraticFactors
  have rectangle := BitGenusRectangleUniqueness.of_expansion quartic hd
    (BitGenusZeroDivisorSymmetry.exists_conjugate_index analytic nonzero
      (BitGenusQuarticReflection.conjugate R s.entire s.agree))
    (BitGenusQuarticZeroTest.actual R) (fun i h => (gap i h).le)
  apply BitGenusQuarticEndpointOnly.actual R quartic rectangle s.quarticResidue
  rw [s.traceClassFormula]
  let q := realDisc a b R.regular
  have d2 := NumberField.abs_discr_gt_two (K := TraceOrder a b) (by rw [finrankTrace]; decide)
  rw [Int.abs_eq_natAbs] at d2
  change 2 < ((q : ℕ) : ℤ) at d2
  have d3 : 3 ≤ q := by omega
  have upper := (Complex.re_le_norm _).trans
    (BitGenusCharacterOneBound.actual d3 s.traceCharacter s.nonprincipal)
  calc
    _ ≤ Real.sqrt q/4 * (Real.exp 1/2*Real.log q) :=
      mul_le_mul_of_nonneg_left upper (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    _ = _ := by dsimp [q]; ring
end Fields

theorem pointCount (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (sources : ∀ (p : ℕ) (a b : ℤ) (R : Regular p a b),
      letI : Fact (Irreducible (Quartic p a b)) :=
        ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
      letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
      LPPStarkGeometry.Conditions R → Nonempty (Sources R))
    (charts : BitGenusPlaneRealization.RationalCharts) : CantorPointCountFibres.LPPPointCountFibres := by
  apply BitGenusCountPhysicalInputs.pointCount_of_charts _ charts
  intro p a b R
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  letI : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  intro h
  obtain ⟨s⟩ := sources p a b R h
  exact classBound R rh grh s

end BitGenusDirichletFibreCount
set_option linter.hashCommand false in
#print axioms BitGenusDirichletFibreCount.pointCount
