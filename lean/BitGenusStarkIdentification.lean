module

public import BitQuarticStarkImport
public import GenusQuarticStarkExport
public import BitGenusTraceCharacterResidue
public import BitGenusRealCMPlaces
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Identify the two regulator conventions and apply the checked Stark export to
the native Weil field. The characteristic polynomial and the ideal sums agree
definitionally. The determinant only needs a simultaneous reindex and a transpose. -/
noncomputable section
namespace BitGenusStarkIdentification
open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open LPPActualClassNumber LPPActualPicard LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceField LPPCMMajorOrder RiemannJensen Filter
open scoped Polynomial Topology Classical
open LPPActualClassNumber (places)
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 255
set_option maxRecDepth 8000

theorem regulator_eq (K : Type) [Field K] [NumberField K] :
    LPPActualClassNumber.regulator K = Units.regulator K := by
  rw [Units.regulator_eq_det K w₀ (places K)]
  let M := Matrix.of fun i w : {w : InfinitePlace K // w ≠ w₀} =>
    (mult w.val : ℝ) * Real.log (w.val (Units.fundSystem K (places K i) : K))
  change _ = |M.det|
  rw [← Matrix.det_reindex_self (places K) M, ← Matrix.det_transpose]
  unfold LPPActualClassNumber.regulator
  congr 2
  ext i j
  simp [Matrix.reindex_apply, M, logEmbedding_component]

theorem invariant_eq (K : Type) [Field K] [NumberField K] :
    maximalInvariant K = GenusQuarticResidue.invariant K := by
  unfold maximalInvariant GenusQuarticResidue.invariant
  rw [regulator_eq]

theorem disc_eq (K : Type) [Field K] [NumberField K] :
    ((NumberField.discr K).natAbs : ℝ) = dedekindDiscriminantAbs K := by
  rw [dedekindDiscriminantAbs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

variable {p : ℕ} {a b : ℤ} [Fact (Irreducible (Quartic p a b))]
  [Fact (Irreducible (TracePolynomial a b))]

omit [Fact (Irreducible (TracePolynomial a b))] in
theorem stark (R : Regular p a b) :
    QuarticStarkContract.Holds (IntermediateField ℚ (QuarticField p a b))
      (fun S => Module.finrank ℚ S) (fullDisc R)
      (maximalInvariant (QuarticField p a b)) (BitGenusIdealZeta.value (QuarticField p a b))
      (fun S => BitGenusIdealZeta.value S)
      (fun G _ z => analyticOrderNatAt G z) := by
  rw [invariant_eq, show (fullDisc R : ℝ) = dedekindDiscriminantAbs (QuarticField p a b)
      from disc_eq (QuarticField p a b)]
  exact GenusQuarticStarkExport.actual (a := a) (b := b) R.large R.box R.regular

theorem trace_signature (R : Regular p a b) :
    nrRealPlaces (TraceOrder a b) = 2 ∧ nrComplexPlaces (TraceOrder a b) = 0 := by
  let K := TraceOrder a b
  have zeros : nrComplexPlaces K = 0 := by
    let : IsEmpty {w : InfinitePlace K // w.IsComplex} :=
      ⟨fun w => (not_isComplex_iff_isReal.mpr (BitGenusRealCMPlaces.trace_isReal R w.val)) w.property⟩
    exact Fintype.card_of_isEmpty
  have two : nrRealPlaces K = 2 := by
    have h := card_add_two_mul_card_eq_rank K
    rw [zeros, show Module.finrank ℚ K = 2 from finrankTrace a b] at h
    omega
  exact ⟨two, zeros⟩

theorem trace_residue (R : Regular p a b) :
    Tendsto (fun s : ℝ => (s-1) * BitGenusIdealZeta.value (TraceOrder a b) s)
      (𝓝[>] 1) (𝓝 ((4 / Real.sqrt (realDisc a b R.regular)) *
        maximalInvariant (TraceOrder a b))) := by
  let K := TraceOrder a b
  obtain ⟨two, zeros⟩ := trace_signature R
  have coefficient : dedekindZeta_residue K =
      4 / Real.sqrt (realDisc a b R.regular) * maximalInvariant K := by
    rw [dedekindZeta_residue_def, two, zeros, invariant_eq,
      show (realDisc a b R.regular : ℝ) = dedekindDiscriminantAbs K from disc_eq K]
    simp only [GenusQuarticResidue.invariant, dedekindDiscriminantAbs, pow_zero, mul_one]
    ring
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  rw [← coefficient]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (1:ℝ))] with s hs
  change _ = (s - 1) * GenusQuarticResidue.realIdealSeries K s
  simp only [Function.comp_apply, ← GenusQuarticResidue.series K hs]
  simp [Complex.mul_re]

end BitGenusStarkIdentification
set_option linter.hashCommand false in
#print axioms BitGenusStarkIdentification.stark
set_option linter.hashCommand false in
#print axioms BitGenusStarkIdentification.trace_residue
