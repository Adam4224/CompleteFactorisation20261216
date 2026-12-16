-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0483
public import DZ436.P0518
public import DZ436.P0534
public import DZ436.P0519
public import DZ436.P0395
public import DZ436.P0484
public import DZ436.P0274
public import DZ436.P0488
public import DZ436.P0407
public import DZ436.P0489
public import Mathlib
public import DZ436.P0479
public import DZ436.P0506
public import DZ436.P0468
public import DZ436.P0429
public import DZ436.P0499
public import DZ436.P0507
public import DZ436.P0481

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SmoothPartitions.LocalTestMultipliers
section







noncomputable section
open scoped Classical NumberField BigOperators
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualPartitionLocalTest
open KPContActualCutoffSmoothDescent KPContActualCutoffTestPairingHolomorphy
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentOverlapRationalBranches KPContActualCotangentPieceHilbertSum
open KPContActualCotangentCountableShrinking KPContActualSectorFiniteSupportPartition
open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {C : KPGlobalTorusInducingPlan.ModelData F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {U : KPMsRationalCompactCrossPairing.Level F ζ hζ}
private theorem coefficient_eq (s : KPContSectorSmoothFramesSupport.Sections F ζ hζ
    (level F ζ hζ C R P H U) R P H)
    (a : ShrunkChart F ζ hζ (level F ζ hζ C R P H U) R P H) (x : omega a) :
    sectionFields s a x = (s a.component).val (labeledA (placeEquiv F ζ hζ) x.val) := by
  simp [sectionFields, LiftedChart.coefficient, isotropyChart, ChartKind.representative]

private theorem local_product {n : ℕ}
    (a : Fin n → ShrunkChart F ζ hζ (level F ζ hζ C R P H U) R P H)
    {K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ (level F ζ hζ C R P H U))}
    (Q : FinitePartition F ζ hζ (level F ζ hζ C R P H U) R P H a K O)
    (φ : Tests F ζ hζ C R P H U) (i : Fin n) :
    ∃ τ : localScalarTests (a i),
      (∀ x : omega (a i), τ.val x = (Q.multiplier i (q (a i) x.val) : ℂ) *
        sectionFields φ.val (a i) x) ∧
      HasCompactSupport (liftExtension (a i) τ.val) ∧
      tsupport (liftExtension (a i) τ.val) ⊆ omega (a i) := by
  let f : omega (a i) → ℂ := fun x => (Q.multiplier i (q (a i) x.val) : ℂ) *
    sectionFields φ.val (a i) x
  let g : KPContCotangentActualOverlap.M F → ℂ := fun x => (Q.lift i (labeledA (placeEquiv F ζ hζ) x) : ℂ) *
    (φ.val (a i).component).val (labeledA (placeEquiv F ζ hζ) x)
  have hf : ∀ x : omega (a i), g x.val = f x := by
    intro x
    have hr := Q.lift_restriction i ⟨labeledA (placeEquiv F ζ hζ) x.val, x.property⟩
    change Q.lift i _ = Q.multiplier i (q (a i) x.val) at hr
    simp only [g, f, hr, coefficient_eq]
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (Complex.ofRealCLM.contDiff.comp ((Q.lift_smooth i).comp
      KPContActualGlobalGreen.contDiff_labeledA)).mul
      ((φ.property.1 (a i).component).comp KPContActualGlobalGreen.contDiff_labeledA)
  have he : liftExtension (a i) f = g := by
    funext x
    by_cases hx : x ∈ omega (a i)
    · simpa [liftExtension, hx] using (hf ⟨x,hx⟩).symm
    · have hz := Q.lift_zero_outside i (labeledA (placeEquiv F ζ hζ) x) hx
      simp [liftExtension, hx, g, hz]
  have hts : tsupport g ⊆ labeledA (placeEquiv F ζ hζ) ⁻¹' tsupport (Q.lift i) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage
      KPContActualGlobalGreen.contDiff_labeledA.continuous)
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by simp [g, hz])
  have hi : tsupport g ⊆ omega (a i) := hts.trans (fun _ hx => Q.lift_support_subset i hx)
  have hcInv : Continuous (labeledAInv (placeEquiv F ζ hζ)) := by
    exact (CotangentLogCoframe.A (d F)).symm.continuous.comp
      (continuous_pi fun k => continuous_apply _)
  have hinv (x : KPContCotangentActualOverlap.M F) : labeledAInv (placeEquiv F ζ hζ)
      (labeledA (placeEquiv F ζ hζ) x) = x := by
    simp [labeledAInv, labeledA]
  have hcompact : HasCompactSupport g := by
    apply ((Q.lift_compact_support i).image hcInv).of_isClosed_subset (isClosed_tsupport g)
    intro x hx
    exact ⟨labeledA (placeEquiv F ζ hζ) x, hts hx, hinv x⟩
  have hlocal : localSupport (a i) f ⊆ tsupport (Q.multiplier i) := by
    apply closure_minimal _ (isClosed_tsupport _)
    rintro x ⟨y, ⟨hy, hfy⟩, rfl⟩
    apply subset_tsupport
    intro hz
    exact hfy (by simp [f, hz])
  refine ⟨⟨f, ⟨⟨g, hg.contDiffOn, hf⟩, ?_,
    (Q.compact_support i).of_isClosed_subset (isClosed_closure) hlocal,
    hlocal.trans (fun _ hx => (Q.support_subset i hx).1)⟩⟩, fun _ => rfl, ?_, ?_⟩
  · intro γ x hx
    have hcoef := (unitary_phase (isotropyArrow (a i) γ)).2.2.2 φ.val x
      (KPContActualCotangentMeasurableFamilies.omega_subset_larger (a i) hx)
    have hq : q (a i) ((isotropyArrow (a i) γ).psi x) = q (a i) x := by
      change KPFiniteCuspAtlas.componentMap F ζ hζ _ _ _ =
        KPFiniteCuspAtlas.componentMap F ζ hζ _ _ _
      congr 1
      simp only [Arrow.psi, coordinateMap, isotropyArrow, isotropyChart,
        ChartKind.representative, inv_one, one_mul, mul_one]
      have hh (z : KPCuspGenuineMonodromy.SymmetricSpace F) :
          labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
        funext k; simp [labeledA, labeledAInv]
      rw [hh]
      apply Quotient.sound
      apply MulAction.orbitRel_apply.mpr
      exact MulAction.mem_orbit_iff.mpr ⟨γ.val.1.val,rfl⟩
    change (Q.multiplier i _ : ℂ) * _ = _
    rw [hq]
    change (Q.multiplier i _ : ℂ) * (isotropyChart (a i)).coefficient φ.val _ = _
    rw [hcoef]
    dsimp [f, sectionFields]
    ring
  · simpa only [he] using hcompact
  · simpa only [he] using hi

theorem localize_test {n : ℕ}
    (a : Fin n → ShrunkChart F ζ hζ (level F ζ hζ C R P H U) R P H)
    {K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ (level F ζ hζ C R P H U))}
    (Q : FinitePartition F ζ hζ (level F ζ hζ C R P H U) R P H a K O)
    (φ : Tests F ζ hζ C R P H U) (i : Fin n) :
    ∃ (ψ : Tests F ζ hζ C R P H U) (τ : localScalarTests (a i)),
      (∀ j z, (ψ.val j).val z =
        (Q.multiplier i (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
          (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j z) : ℂ) *
          (φ.val j).val z) ∧
      (∀ x : omega (a i), τ.val x = (Q.multiplier i (q (a i) x.val) : ℂ) *
        sectionFields φ.val (a i) x) ∧
      HasCompactSupport (liftExtension (a i) τ.val) ∧
      tsupport (liftExtension (a i) τ.val) ⊆ omega (a i) := by
  let s : KPContSectorSmoothFramesSupport.Sections F ζ hζ
      (level F ζ hζ C R P H U) R P H := fun j =>
    ⟨fun z => (Q.multiplier i (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j z) : ℂ) *
        (φ.val j).val z, by
      constructor
      · intro z
        exact Submodule.smul_mem _ _ ((φ.val j).property.1 z)
      · intro γ z
        have hq : KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
            (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j
            ((γ : KPCuspArithmetic.PGL2 F) • z) =
          KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
            (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j z := by
          apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ _ _)
          apply Quotient.sound
          apply MulAction.orbitRel_apply.mpr
          exact MulAction.mem_orbit_iff.mpr ⟨γ,rfl⟩
        dsimp only
        rw [hq, (φ.val j).property.2 γ z]
        ring⟩
  have hs : s ∈ Tests F ζ hζ C R P H U := by
    constructor
    · intro j
      exact (Complex.ofRealCLM.contDiff.comp
        (Q.smooth i ((H.atlas (level F ζ hζ C R P H U)).representative j))).mul
          (φ.property.1 j)
    · obtain ⟨B,hB,hφB⟩ := φ.property.2
      refine ⟨B,hB,?_⟩
      intro j z hz
      change _ * (φ.val j).val z = 0
      rw [hφB j z hz, mul_zero]
  obtain ⟨τ,hτ,hc,hi⟩ := local_product a Q φ i
  exact ⟨⟨s,hs⟩,τ,fun _ _ => rfl,hτ,hc,hi⟩
end DedekindZetaZeroFree.KPContActualPartitionLocalTest

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.TestPairingHolomorphy
section









noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCutoffTestPairingHolomorphy

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

section CompactIntegralMaps

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

 def compactIntegral : C(X, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private lemma compactIntegral_apply (g : C(X, ℂ)) :
    compactIntegral μ g = ∫ x, g x ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ g) = _
  rw [← L1.integral_eq']
  rw [L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ g)

private lemma compactIntegral_holomorphic {Ω : Set ℂ} {j : ℂ → C(X, ℂ)}
    (hj : DifferentiableOn ℂ j Ω) :
    DifferentiableOn ℂ (fun s => ∫ x, j s x ∂μ) Ω := by
  have h := (compactIntegral μ).differentiable.comp_differentiableOn hj
  simpa only [Function.comp_def, compactIntegral_apply] using h

private lemma compactHermitianIntegral_holomorphic {Ω : Set ℂ} {j : ℂ → C(X, ℂ)}
    (hj : DifferentiableOn ℂ j Ω) (ψ : C(X, ℂ)) :
    DifferentiableOn ℂ (fun s => ∫ x, j s x * star (ψ x) ∂μ) Ω := by
  have hmul : DifferentiableOn ℂ (fun s => j s * star ψ) Ω := hj.mul_const (star ψ)
  simpa using compactIntegral_holomorphic μ hmul

private lemma compact_pullback_hermitian {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsFiniteMeasure ν] (q : A → X) (hq : Measurable q)
    {Ω : Set ℂ} {j : ℂ → C(X, ℂ)} (hj : DifferentiableOn ℂ j Ω) (ψ : C(X, ℂ)) :
    (∀ s, Integrable (fun y => j s (q y) * star (ψ (q y))) ν) ∧
      DifferentiableOn ℂ (fun s => ∫ y, j s (q y) * star (ψ (q y)) ∂ν) Ω := by
  have hi (s : ℂ) : Integrable (fun x => j s x * star (ψ x)) (Measure.map q ν) :=
    memLp_one_iff_integrable.mp ((j s * star ψ).memLp (Measure.map q ν) ℂ)
  have he (s : ℂ) : (∫ y, j s (q y) * star (ψ (q y)) ∂ν) =
      ∫ x, j s x * star (ψ x) ∂Measure.map q ν := by
    exact (integral_map hq.aemeasurable (hi s).aestronglyMeasurable).symm
  refine ⟨fun s => (hi s).comp_measurable hq, ?_⟩
  exact (compactHermitianIntegral_holomorphic (Measure.map q ν) hj ψ).congr (fun s _ => he s)

end CompactIntegralMaps

section ActualCharts
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {C : KPGlobalTorusInducingPlan.ModelData F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {U : KPMsRationalCompactCrossPairing.Level F ζ hζ}
variable (a : ShrunkChart F ζ hζ (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)

private lemma chart_measure_finite : IsFiniteMeasure a.liftedMeasure := by
  let V := KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U
  let ν := KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P V
  letI := KPContSectorFixedMeasureLocalFiniteness.sphericalMeasure_finiteOnCompacts F ζ hζ R P V
  let proj : KPCuspGenuineMonodromy.SymmetricSpace F → KPFiniteCuspAtlas.rawXU F ζ hζ V :=
    fun z => (H.atlas V).components ⟨a.component, Quotient.mk _ z⟩
  have hc : Continuous proj :=
    (H.atlas V).components.continuous.comp (continuous_sigmaMk.comp continuous_quot_mk)
  have hK := a.closure_compact.image hc
  have hsub : a.baseDomain ⊆ proj '' closure a.domain := by
    rintro x ⟨y, rfl⟩
    refine ⟨y.val, subset_closure y.property, ?_⟩
    change (H.atlas V).components ⟨a.component, Quotient.mk _ y.val⟩ = _
    rw [(H.atlas V).components_formula]
    rfl
  letI : IsFiniteMeasure (ν.restrict a.baseDomain) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (measure_mono hsub).trans_lt hK.measure_lt_top⟩
  have hp := every_shrunkChart_properties F ζ hζ V R P H a
  letI : IsFiniteMeasure (Measure.map a.toBase a.liftedMeasure) := by
    rw [hp.exact_pushforward]
    exact inferInstance
  exact Measure.isFiniteMeasure_of_map hp.measurable.aemeasurable

open KPContLocalNorm KPContActualCutoffChartJetHolomorphy

 def flattenEquiv : Space (dimension F) ≃ₗᵢ[ℝ] KPContCotangentActualOverlap.M F :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv.symm

private lemma flattenEquiv_apply (x : Space (dimension F)) :
    flattenEquiv (F := F) x = KPContActualCutoffChartJetHolomorphy.coordinates F x := by
  ext i
  simp [flattenEquiv, LinearIsometryEquiv.piLpCongrLeft, KPContActualCutoffChartJetHolomorphy.coordinates]

 def flatCoord (y : KPCuspGenuineMonodromy.SymmetricSpace F) : Space (dimension F) :=
  (flattenEquiv (F := F)).symm (labeledAInv (placeEquiv F ζ hζ) y)

private lemma flatCoord_continuous : Continuous (flatCoord (F := F) (ζ := ζ) (hζ := hζ)) := by
  apply (flattenEquiv (F := F)).symm.continuous.comp
  exact (CotangentLogCoframe.A (d F)).symm.continuous.comp (continuous_pi fun k => continuous_apply _)

private lemma coordinates_flatCoord (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    KPContActualCutoffChartJetHolomorphy.coordinates F (flatCoord (ζ := ζ) (hζ := hζ) y) =
      labeledAInv (placeEquiv F ζ hζ) y := by
  rw [← flattenEquiv_apply]
  exact (flattenEquiv (F := F)).apply_symm_apply _

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
  KPCutoffSource.SmoothCuspCutoff T)
variable (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ)

private lemma chart_continuous_family (hΩ : IsOpen Ω)
    (hΩspectral : Ω ⊆ KPContinuation.spectralDomain) (hf : DifferentiableOn ℂ f Ω)
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι) (b : Bool) :
    let L := flatCoord (F := F) (ζ := ζ) (hζ := hζ) '' closure a.domain
    letI : CompactSpace L := isCompact_iff_compactSpace.mp
      (a.closure_compact.image flatCoord_continuous)
    ∃ j : ℂ → C(L, ℂ), DifferentiableOn ℂ j Ω ∧
      ∀ s ∈ Ω, ∀ x : L, j s x =
        KPContActualCutoffChartJetHolomorphy.pullback F ζ hζ C R P H U ι buffer Ω f χ D
          (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a) b s x := by
  let L := flatCoord (F := F) (ζ := ζ) (hζ := hζ) '' closure a.domain
  have hL : IsCompact L := a.closure_compact.image flatCoord_continuous
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hLD : L ⊆ chartDomain F ζ hζ C R P H U
      (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a) := by
    rintro x ⟨y, hy, rfl⟩
    change KPContActualCutoffChartJetHolomorphy.coordinates F (flatCoord (ζ := ζ) (hζ := hζ) y) ∈
      (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a).omega
    rw [coordinates_flatCoord]
    change labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) ∈ a.larger.neighborhood
    have he : labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
      funext k; simp [labeledA, labeledAInv]
    rw [he]
    exact a.closure_subset hy
  obtain ⟨j, hj, he⟩ := compact_jets_holomorphic F ζ hζ C R P H U ι buffer Ω f χ
    hΩ hΩspectral hf hι hStage D (KPContCotangentActualGenuineTwistIsotropy.isotropyChart a) b L hL hLD 0
  let α : MultiIndex (dimension F) 0 := ⟨fun _ => 0, by simp⟩
  have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : MultiIndex (dimension F) 0 => C(L, ℂ)) α).differentiable.comp_differentiableOn hj
  refine ⟨fun s => j s α, hp, ?_⟩
  intro s hs x
  have hn : α.directions = [] := by
    dsimp [α, MultiIndex.directions]
    induction List.finRange (dimension F) with
    | nil => rfl
    | cons i is ih => simpa using ih
  simpa [coordinateDerivative, hn, coordinateDerivativeList] using he s hs α x

open KPContActualCutoffSmoothDescent KPContActualSectorSmoothTestModules

private theorem pairing_smooth_laplacian {d : ℕ} (g : HyperbolicChart.Space d → ℂ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (HyperbolicChart.laplacian d g) := by
  have hd (f : HyperbolicChart.Space d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin d) (k : Fin 3) :
      ContDiff ℝ (⊤ : ℕ∞) (HyperbolicChart.coordinateDerivative d i k f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  unfold HyperbolicChart.laplacian
  apply ContDiff.sum
  intro i hi
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun q : HyperbolicChart.Space d => (Real.exp (2 * q (i, 2)) : ℂ)) := by
    have hreal : ContDiff ℝ (⊤ : ℕ∞) (fun q : HyperbolicChart.Space d => Real.exp (2 * q (i,2))) := by
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp hreal
  exact ((hd _ (hd g hg i 2) i 2).neg.add (contDiff_const.mul (hd g hg i 2))).sub
    (he.mul ((hd _ (hd g hg i 0) i 0).add (hd _ (hd g hg i 1) i 1)))
private theorem pairing_continuous_laplacian_section (ψ : Tests F ζ hζ C R P H U) :
    ∀ i, Continuous (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U))
      ⟨ψ.val, ψ.property.1⟩ i).val := by
  intro i
  have hi := ψ.property.1 i
  have hg : ContDiff ℝ (⊤ : ℕ∞) ((ψ.val i).val ∘ KPCuspCutoffGraph.toArch F) :=
    hi.comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)
  change Continuous (HyperbolicChart.laplacian _ _ ∘ KPCuspCutoffGraph.fromArch F)
  exact (pairing_smooth_laplacian _ hg).continuous.comp (by
    change Continuous (CotangentLogCoframe.A (KPCuspLogShape.dimension F)).symm
    exact (CotangentLogCoframe.A _).symm.continuous)

private lemma chart_hermitian_holomorphic (hΩ : IsOpen Ω)
    (hΩspectral : Ω ⊆ KPContinuation.spectralDomain) (hf : DifferentiableOn ℂ f Ω)
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι) (b : Bool)
    (t : KPContSectorSmoothFramesSupport.Sections F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    (ht : ∀ i, Continuous (t i).val) :
    DifferentiableOn ℂ (fun s => ∫ y,
      KPContActualSectorSmoothTestModules.sectionFields
        (if b then (D.commutator s).val else (D.cutoff s).val) a
        (KPContActualCotangentPieceHilbertSum.coordinates a y) *
      star (KPContActualSectorSmoothTestModules.sectionFields t a
        (KPContActualCotangentPieceHilbertSum.coordinates a y)) ∂a.liftedMeasure) Ω := by
  let L := flatCoord (F := F) (ζ := ζ) (hζ := hζ) '' closure a.domain
  have hL : IsCompact L := a.closure_compact.image flatCoord_continuous
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  letI : IsFiniteMeasure a.liftedMeasure := chart_measure_finite a
  obtain ⟨j, hj, he⟩ := chart_continuous_family a ι buffer Ω f χ D hΩ hΩspectral hf hι hStage b
  let q : a.domain → L := fun y => ⟨flatCoord (ζ := ζ) (hζ := hζ) y.val,
    ⟨y.val, subset_closure y.property, rfl⟩⟩
  have hq : Continuous q := (flatCoord_continuous.comp continuous_subtype_val).subtype_mk _
  have hA : Continuous (labeledA (placeEquiv F ζ hζ)) := by
    unfold labeledA
    exact continuous_pi fun k => (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  let ψ : C(L, ℂ) := ⟨fun x => (t a.component).val
    (labeledA (placeEquiv F ζ hζ) (KPContActualCutoffChartJetHolomorphy.coordinates F x.val)),
    (ht a.component).comp (hA.comp ((coordinates_contDiff F).continuous.comp continuous_subtype_val))⟩
  have hh := (compact_pullback_hermitian (X := L)
    a.liftedMeasure q hq.measurable hj ψ).2
  apply hh.congr
  intro s hs
  apply integral_congr_ae
  filter_upwards [] with y
  have hjq := he s hs (q y)
  have hqcoord : KPContActualCutoffChartJetHolomorphy.coordinates F (q y).val =
    (KPContActualCotangentPieceHilbertSum.coordinates a y).val := coordinates_flatCoord y.val
  have hψ : ψ (q y) = KPContActualSectorSmoothTestModules.sectionFields t a
      (KPContActualCotangentPieceHilbertSum.coordinates a y) := by
    change (t a.component).val (labeledA _ (KPContActualCutoffChartJetHolomorphy.coordinates F (q y).val)) = _
    rw [hqcoord]
    simp [KPContActualSectorSmoothTestModules.sectionFields,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart, LiftedChart.coefficient,
      ChartKind.representative]
  rw [hψ, hjq]
  unfold KPContActualCutoffChartJetHolomorphy.pullback framePullback
  rw [hqcoord]
  cases b <;> rfl

set_option synthInstance.maxHeartbeats 180000 in
private theorem pairing_testLaplacian_sum {n : ℕ} (ψ : Fin n → Tests F ζ hζ C R P H U) :
    testLaplacian F ζ hζ C R P H U (∑ i, ψ i) =
      fun x => ∑ i, testLaplacian F ζ hζ C R P H U (ψ i) x := by
  unfold testLaplacian
  simp only [← KPCuspCutoffGraph.divergence_differential_local]
  simp only [map_sum, Submodule.coe_sum]
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]

set_option synthInstance.maxHeartbeats 180000 in
private theorem pairing_testScalar_sum {n : ℕ} (ψ : Fin n → Tests F ζ hζ C R P H U) :
    testScalar F ζ hζ C R P H U (∑ i, ψ i) =
      fun x => ∑ i, testScalar F ζ hζ C R P H U (ψ i) x := by
  have he (φ : Tests F ζ hζ C R P H U) : testScalar F ζ hζ C R P H U φ =
      ((KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H).symm φ.val).val := rfl
  simp only [he, Submodule.coe_sum, map_sum]
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]

end ActualCharts

structure PairingConclusions (Ω : Set ℂ)
    (w : ℂ → KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U)
    (ψ : KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U → ℂ) : Prop where
  covered_integrable : ∀ s ∈ Ω, Integrable (coveredPair F ζ hζ C R P H U (w s) ψ)
    (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U))
  quotient_integrable : ∀ s ∈ Ω,
    Integrable (quotientPair F ζ hζ C R P H U (w s) ψ) R.quotientHaar
  integral_identification : ∀ s ∈ Ω,
    (∫ x, quotientPair F ζ hζ C R P H U (w s) ψ x ∂ R.quotientHaar) =
      ∫ x, coveredPair F ζ hζ C R P H U (w s) ψ x
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
          (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)
  covered_holomorphic : DifferentiableOn ℂ
    (fun s => ∫ x, coveredPair F ζ hζ C R P H U (w s) ψ x
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)) Ω
  quotient_holomorphic : DifferentiableOn ℂ
    (fun s => ∫ x, quotientPair F ζ hζ C R P H U (w s) ψ x ∂ R.quotientHaar) Ω

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
  KPCutoffSource.SmoothCuspCutoff T)

structure Conclusions
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ) : Prop where
  cutoff_tests : ∀ ψ : Tests F ζ hζ C R P H U,
    PairingConclusions F ζ hζ C R P H U Ω D.cutoff (testScalar F ζ hζ C R P H U ψ)
  cutoff_laplacian_tests : ∀ φ : Tests F ζ hζ C R P H U,
    PairingConclusions F ζ hζ C R P H U Ω D.cutoff (testLaplacian F ζ hζ C R P H U φ)
  commutator_tests : ∀ ψ : Tests F ζ hζ C R P H U,
    PairingConclusions F ζ hζ C R P H U Ω D.commutator (testScalar F ζ hζ C R P H U ψ)

end DedekindZetaZeroFree.KPContActualCutoffTestPairingHolomorphy

namespace DedekindZetaZeroFree

open KPContActualCutoffSmoothDescent KPContActualCutoffTestPairingHolomorphy
open KPContActualSectorFiniteSupportPartition

private lemma pairing_conclusions_of_covered
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (level F ζ hζ C R P H U) R P H)
    (Ω : Set ℂ) (w : ℂ → SmoothSections F ζ hζ C R P H U)
    (ψ : Covered F ζ hζ C R P H U → ℂ)
    (hint : ∀ s ∈ Ω, Integrable (coveredPair F ζ hζ C R P H U (w s) ψ)
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)))
    (hhol : DifferentiableOn ℂ
      (fun s => ∫ x, coveredPair F ζ hζ C R P H U (w s) ψ x
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
          (level F ζ hζ C R P H U)) Ω) :
    PairingConclusions F ζ hζ C R P H U Ω w ψ := by
  have hf : AEMeasurable (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
      (level F ζ hζ C R P H U)) R.quotientHaar :=
    (KPContSectorQuotientRelationsComparison.piTilde_continuous F ζ hζ
      (level F ζ hζ C R P H U)).aemeasurable
  have hcov : ∀ s ∈ Ω, Integrable (coveredPair F ζ hζ C R P H U (w s) ψ)
      (Measure.map (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
        (level F ζ hζ C R P H U)) R.quotientHaar) := by
    intro s hs
    exact hint s hs
  have hqint : ∀ s ∈ Ω, Integrable (quotientPair F ζ hζ C R P H U (w s) ψ)
      R.quotientHaar := by
    intro s hs
    exact (integrable_map_measure (hcov s hs).aestronglyMeasurable hf).1 (hcov s hs)
  have hid : ∀ s ∈ Ω,
      (∫ x, quotientPair F ζ hζ C R P H U (w s) ψ x ∂ R.quotientHaar) =
        ∫ x, coveredPair F ζ hζ C R P H U (w s) ψ x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
            (level F ζ hζ C R P H U) := by
    intro s hs
    have hmap := integral_map (μ := R.quotientHaar)
      (φ := KPContSectorQuotientRelationsComparison.piTilde F ζ hζ
        (level F ζ hζ C R P H U)) hf (hcov s hs).aestronglyMeasurable
    rw [← hR.covered_pushforward] at hmap
    exact hmap.symm
  exact ⟨hint, hqint, hid, hhol, hhol.congr (fun s hs => hid s hs)⟩

private lemma covered_pairing_holomorphy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (level F ζ hζ C R P H U) R P H T)
    (Ω : Set ℂ) (hopen : IsOpen Ω) (f : ℂ → S)
    (hΩspectral : Ω ⊆ KPContinuation.spectralDomain) (hf : DifferentiableOn ℂ f Ω)
    (hι : Function.Injective ι)
    (hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (D : Descent F ζ hζ C R P H U ι buffer Ω f χ)
    (w : ℂ → SmoothSections F ζ hζ C R P H U) (ψ : Covered F ζ hζ C R P H U → ℂ)
    (hw : w = D.cutoff ∨ w = D.commutator)
    (hψ : (∃ ψ₀ : Tests F ζ hζ C R P H U, ψ = testScalar F ζ hζ C R P H U ψ₀) ∨
      (∃ ψ₀ : Tests F ζ hζ C R P H U, ψ = testLaplacian F ζ hζ C R P H U ψ₀)) :
    (∀ s ∈ Ω, Integrable (coveredPair F ζ hζ C R P H U (w s) ψ)
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U))) ∧
    DifferentiableOn ℂ
      (fun s => ∫ x, coveredPair F ζ hζ C R P H U (w s) ψ x
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
          (level F ζ hζ C R P H U)) Ω := by
    obtain ⟨b, rfl⟩ : ∃ b : Bool, w = fun s => if b then D.commutator s else D.cutoff s := by
      rcases hw with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨φ, l, rfl⟩ : ∃ φ : Tests F ζ hζ C R P H U, ∃ l : Bool,
        ψ = if l then testLaplacian F ζ hζ C R P H U φ else testScalar F ζ hζ C R P H U φ := by
      rcases hψ with ⟨φ, rfl⟩ | ⟨φ, rfl⟩
      · exact ⟨φ, false, rfl⟩
      · exact ⟨φ, true, rfl⟩
    obtain ⟨K, hK, hφK⟩ := φ.property.2
    obtain ⟨n, a, _, _, ⟨Q⟩⟩ := kp_cont_actual_sector_finite_support_partition
      F ζ hζ (level F ζ hζ C R P H U) R P H K Set.univ hK isOpen_univ (Set.subset_univ K)
    have ht := fun i => KPContActualPartitionLocalTest.localize_test a Q φ i
    choose τ σ hτ hσ hc hi using ht
    have hrec : φ = ∑ i, τ i := by
      apply Subtype.ext
      funext j
      apply Subtype.ext
      funext z
      simp only [Finset.sum_apply, Submodule.coe_sum]
      simp only [hτ, ← Finset.sum_mul]
      by_cases hz : KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
          (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j z ∈ K
      · have hh := Q.partition _ (Q.contains_compact hz)
        have hh' : (∑ i, (Q.multiplier i (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
            (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j z) : ℂ)) = 1 := by
          exact_mod_cast hh
        rw [hh', one_mul]
      · rw [hφK j z hz, mul_zero]
    have hsupport (i : Fin n) : ∃ B : Set (KPFiniteCuspAtlas.rawXU F ζ hζ (level F ζ hζ C R P H U)),
        IsCompact B ∧ B ⊆ (a i).baseDomain ∧ ∀ j z,
          KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
            (H.atlas (level F ζ hζ C R P H U)) j z ∉ B → ((τ i).val j).val z = 0 := by
      refine ⟨tsupport (Q.multiplier i), Q.compact_support i, fun x hx => (Q.support_subset i hx).1, ?_⟩
      intro j z hz
      rw [hτ i j z, image_eq_zero_of_notMem_tsupport hz]
      simp
    let p (φ : Tests F ζ hζ C R P H U) :=
      if l then testLaplacian F ζ hζ C R P H U φ else testScalar F ζ hζ C R P H U φ
    let v (s : ℂ) := if b then D.commutator s else D.cutoff s
    let t (i : Fin n) : KPContSectorSmoothFramesSupport.Sections F ζ hζ
        (level F ζ hζ C R P H U) R P H :=
      if l then KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
        (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) ⟨(τ i).val, (τ i).property.1⟩
      else (τ i).val
    have hp (i : Fin n) (s : ℂ) := KPContActualPartitionPairing.single_chart_pairing
      (τ i) (a i) (hsupport i) (v s)
    have hint (i : Fin n) (s : ℂ) : Integrable (coveredPair F ζ hζ C R P H U (v s) (p (τ i)))
        (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R (level F ζ hζ C R P H U)) := by
      cases l
      · exact (hp i s).1
      · exact (hp i s).2.1
    have heq (i : Fin n) (s : ℂ) :
        (∫ x, coveredPair F ζ hζ C R P H U (v s) (p (τ i)) x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R (level F ζ hζ C R P H U)) =
        ∫ y, KPContActualSectorSmoothTestModules.sectionFields (v s).val (a i)
          (KPContActualCotangentPieceHilbertSum.coordinates (a i) y) *
          star (KPContActualSectorSmoothTestModules.sectionFields (t i) (a i)
            (KPContActualCotangentPieceHilbertSum.coordinates (a i) y)) ∂(a i).liftedMeasure := by
      cases l
      · exact (hp i s).2.2.1
      · refine (hp i s).2.2.2.trans ?_
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp [t]
        rw [KPContActualPartitionPairing.canonical_laplacian_chart]
    have hhol (i : Fin n) : DifferentiableOn ℂ
        (fun s => ∫ x, coveredPair F ζ hζ C R P H U (v s) (p (τ i)) x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R (level F ζ hζ C R P H U)) Ω := by
      have ht : ∀ j, Continuous (t i j).val := by
        cases l
        · exact fun j => ((τ i).property.1 j).continuous
        · exact pairing_continuous_laplacian_section (τ i)
      have hh := chart_hermitian_holomorphic (a i) ι buffer Ω f χ D hopen hΩspectral hf hι hStage b (t i) ht
      apply hh.congr
      intro s hs
      cases b <;> simpa only [v, Bool.false_eq_true, if_false, if_true] using heq i s
    have hsum : p φ = fun x => ∑ i, p (τ i) x := by
      rw [hrec]
      cases l
      · exact pairing_testScalar_sum τ
      · exact pairing_testLaplacian_sum τ
    have hpair (s : ℂ) : coveredPair F ζ hζ C R P H U (v s) (p φ) =
        fun x => ∑ i, coveredPair F ζ hζ C R P H U (v s) (p (τ i)) x := by
      rw [hsum]
      funext x
      simp [coveredPair, map_sum, Finset.mul_sum]
    constructor
    · intro s hs
      change Integrable (coveredPair F ζ hζ C R P H U (v s) (p φ)) _
      rw [hpair]
      exact integrable_finsetSum _ (fun i _ => hint i s)
    · change DifferentiableOn ℂ
        (fun s => ∫ x, coveredPair F ζ hζ C R P H U (v s) (p φ) x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R (level F ζ hζ C R P H U)) Ω
      apply (DifferentiableOn.fun_sum (fun i _ => hhol i)).congr
      intro s hs
      rw [hpair, integral_finsetSum _ (fun i _ => hint i s)]

theorem kp_cont_actual_cutoff_test_pairing_holomorphy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩ : Ω ⊆ KPContinuation.spectralDomain) (_hopen : IsOpen Ω)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T) :
    ∀ D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ,
      KPContActualCutoffTestPairingHolomorphy.Conclusions F ζ hζ C R P H U
        ι buffer Ω f χ D := by
  intro D
  have key : ∀ (w : ℂ → KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U)
      (ψ : KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U → ℂ),
      (w = D.cutoff ∨ w = D.commutator) →
      ((∃ ψ₀ : KPContActualCutoffTestPairingHolomorphy.Tests F ζ hζ C R P H U,
          ψ = KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U ψ₀) ∨
        (∃ ψ₀ : KPContActualCutoffTestPairingHolomorphy.Tests F ζ hζ C R P H U,
          ψ = KPContActualCutoffTestPairingHolomorphy.testLaplacian F ζ hζ C R P H U ψ₀)) →
      KPContActualCutoffTestPairingHolomorphy.PairingConclusions F ζ hζ C R P H U Ω w ψ := by
    intro w ψ hw hψ
    obtain ⟨hint, hhol⟩ := covered_pairing_holomorphy F ζ hζ C R P H U ι buffer Ω _hopen f _hΩ _hf _hι _hStage χ
      D w ψ hw hψ
    exact pairing_conclusions_of_covered F ζ hζ C R P H U _hR Ω w ψ hint hhol
  refine ⟨?_, ?_, ?_⟩
  · intro ψ
    exact key D.cutoff
      (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U ψ)
      (Or.inl rfl) (Or.inl ⟨ψ, rfl⟩)
  · intro φ
    exact key D.cutoff
      (KPContActualCutoffTestPairingHolomorphy.testLaplacian F ζ hζ C R P H U φ)
      (Or.inl rfl) (Or.inr ⟨φ, rfl⟩)
  · intro ψ
    exact key D.commutator
      (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U ψ)
      (Or.inr rfl) (Or.inl ⟨ψ, rfl⟩)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Elliptic.PartitionPairingTransport
section







noncomputable section
open scoped Classical NumberField BigOperators
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCutoffPartitionTransport

open KPContActualCutoffSmoothDescent KPContActualCutoffTestPairingHolomorphy
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentOverlapRationalBranches KPContActualCotangentPieceHilbertSum
open KPContActualCotangentCountableShrinking KPContActualSectorFiniteSupportPartition

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

structure Localization (φ : Tests F ζ hζ C R P H U) where
  compact : Set (KPFiniteCuspAtlas.rawXU F ζ hζ (level F ζ hζ C R P H U))
  compact_isCompact : IsCompact compact
  test_supported : ∀ i x,
    KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
      (H.atlas (level F ζ hζ C R P H U)) i x ∉ compact → (φ.val i).val x = 0
  n : ℕ
  chart : Fin n → ShrunkChart F ζ hζ (level F ζ hζ C R P H U) R P H
  partition : FinitePartition F ζ hζ (level F ζ hζ C R P H U) R P H chart compact Set.univ
  test : (i : Fin n) → localScalarTests (chart i)
  test_coefficient : ∀ i (x : omega (chart i)),
    (test i).val x = (partition.multiplier i (q (chart i) x.val) : ℂ) *
      sectionFields φ.val (chart i) x
  test_compact : ∀ i, HasCompactSupport (liftExtension (chart i) (test i).val)
  test_interior : ∀ i, tsupport (liftExtension (chart i) (test i).val) ⊆ omega (chart i)

set_option synthInstance.maxHeartbeats 180000 in
private theorem testLaplacian_sum {n : ℕ} (ψ : Fin n → Tests F ζ hζ C R P H U) :
    testLaplacian F ζ hζ C R P H U (∑ i, ψ i) =
      fun x => ∑ i, testLaplacian F ζ hζ C R P H U (ψ i) x := by
  unfold testLaplacian
  simp only [← KPCuspCutoffGraph.divergence_differential_local]
  simp only [map_sum, Submodule.coe_sum]
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]

set_option synthInstance.maxHeartbeats 180000 in
private theorem testScalar_sum {n : ℕ} (ψ : Fin n → Tests F ζ hζ C R P H U) :
    testScalar F ζ hζ C R P H U (∑ i, ψ i) =
      fun x => ∑ i, testScalar F ζ hζ C R P H U (ψ i) x := by
  have he (φ : Tests F ζ hζ C R P H U) : testScalar F ζ hζ C R P H U φ =
      ((KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H).symm φ.val).val := rfl
  simp only [he, Submodule.coe_sum, map_sum]
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]

theorem finite_chart_pairing_transport (φ : Tests F ζ hζ C R P H U) :
    ∃ L : Localization F ζ hζ C R P H U φ,
      ∀ w : SmoothSections F ζ hζ C R P H U,
        ((∫ x, coveredPair F ζ hζ C R P H U w
            (testLaplacian F ζ hζ C R P H U φ) x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
            (level F ζ hζ C R P H U)) =
          ∑ i, ∫ y, sectionFields w.val (L.chart i) (coordinates (L.chart i) y) *
            star (HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
              (liftExtension (L.chart i) (L.test i).val)
              (coordinates (L.chart i) y).val) ∂(L.chart i).liftedMeasure) ∧
        ((∫ x, coveredPair F ζ hζ C R P H U
            (KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U w)
            (testScalar F ζ hζ C R P H U φ) x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
            (level F ζ hζ C R P H U)) =
          ∑ i, ∫ y, HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
              (liftExtension (L.chart i) (sectionFields w.val (L.chart i)))
              (coordinates (L.chart i) y).val *
            star ((L.test i).val (coordinates (L.chart i) y))
            ∂(L.chart i).liftedMeasure) := by
  obtain ⟨K,hK,hφK⟩ := φ.property.2
  obtain ⟨n,a,_,_,⟨Q⟩⟩ := kp_cont_actual_sector_finite_support_partition
    F ζ hζ (level F ζ hζ C R P H U) R P H K Set.univ hK isOpen_univ (Set.subset_univ K)
  have ht := fun i => KPContActualPartitionLocalTest.localize_test a Q φ i
  choose ψ τ hψ hτ hc hi using ht
  let L : Localization F ζ hζ C R P H U φ :=
    { compact := K, compact_isCompact := hK, test_supported := hφK,
      n := n, chart := a, partition := Q, test := τ, test_coefficient := hτ,
      test_compact := hc, test_interior := hi }
  have hrec : φ = ∑ i, ψ i := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext z
    simp only [Finset.sum_apply, Submodule.coe_sum]
    simp only [hψ, ← Finset.sum_mul]
    by_cases hz : KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
        (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j z ∈ K
    · have hh := Q.partition _ (Q.contains_compact hz)
      have hh' : (∑ i, (Q.multiplier i (KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex
          (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U)) j z) : ℂ)) = 1 := by
        exact_mod_cast hh
      rw [hh', one_mul]
    · rw [hφK j z hz, mul_zero]
  have hsupport (i : Fin n) : ∃ B : Set (KPFiniteCuspAtlas.rawXU F ζ hζ (level F ζ hζ C R P H U)),
      IsCompact B ∧ B ⊆ (a i).baseDomain ∧ ∀ j z,
        KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex (level F ζ hζ C R P H U)
          (H.atlas (level F ζ hζ C R P H U)) j z ∉ B → ((ψ i).val j).val z = 0 := by
    refine ⟨tsupport (Q.multiplier i), Q.compact_support i, fun x hx => (Q.support_subset i hx).1, ?_⟩
    intro j z hz
    rw [hψ i j z, image_eq_zero_of_notMem_tsupport hz]
    simp
  have hfields (i : Fin n) : sectionFields (ψ i).val (a i) = (τ i).val := by
    funext x
    rw [hτ i x]
    simp only [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      KPContCotangentActualOverlap.ChartKind.representative, one_smul]
    rw [hψ]
    simp only [map_one, Units.val_one, one_mul]
    rfl
  refine ⟨L,?_⟩
  intro w
  have hp (i : Fin n) := KPContActualPartitionPairing.single_chart_pairing
    (ψ i) (a i) (hsupport i) w
  have hpΔ (i : Fin n) := KPContActualPartitionPairing.single_chart_pairing
    (ψ i) (a i) (hsupport i) (KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U w)
  constructor
  · rw [congrArg (testLaplacian F ζ hζ C R P H U) hrec, testLaplacian_sum]
    have he : coveredPair F ζ hζ C R P H U w
        (fun x => ∑ i, testLaplacian F ζ hζ C R P H U (ψ i) x) =
        fun x => ∑ i, coveredPair F ζ hζ C R P H U w
          (testLaplacian F ζ hζ C R P H U (ψ i)) x := by
      funext x
      simp [coveredPair, map_sum, Finset.mul_sum]
    rw [he, integral_finsetSum _ (fun i _ => (hp i).2.1)]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [L, hfields] using (hp i).2.2.2
  · rw [congrArg (testScalar F ζ hζ C R P H U) hrec, testScalar_sum]
    have he : coveredPair F ζ hζ C R P H U
        (KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U w)
        (fun x => ∑ i, testScalar F ζ hζ C R P H U (ψ i) x) =
        fun x => ∑ i, coveredPair F ζ hζ C R P H U
          (KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U w)
          (testScalar F ζ hζ C R P H U (ψ i)) x := by
      funext x
      simp [coveredPair, map_sum, Finset.mul_sum]
    rw [he, integral_finsetSum _ (fun i _ => (hpΔ i).1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hpΔ i).2.2.1]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [KPContActualCutoffLocalCommutator.localLaplacian_chart, hfields]

end DedekindZetaZeroFree.KPContCutoffPartitionTransport

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspAngles.FullCuspDomains
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsActualAngularDomainSource
open KPMsActualAngularSource KPMsActualCuspSource
open KPMsResidualTailRestoration.SharpConstantTerm
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (S : SourceRecipe F ζ hζ R P H) (U : KPMsActualAngularSource.Level F ζ hζ)

theorem continuous_archBasepoint :
    Continuous (KPMsFixedHaarDisintegration.archBasepoint F) := by
  apply continuous_pi
  intro i
  have he : (fun a : KPSmoothActualFlowData.GInfinity F =>
      KPMsFixedHaarDisintegration.archBasepoint F a i) =
      (fun a => (a (KPCusp.complexPlace F i)) • ((0,0) : KPArch.H3)) := by
    funext a
    unfold KPMsFixedHaarDisintegration.archBasepoint
    generalize a (KPCusp.complexPlace F i) = g
    obtain ⟨b,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
    exact KPMsActualCuspSource.projective_action_mk b (0,0)
  rw [he]
  exact (continuous_apply _).smul continuous_const

theorem product_splitting :
    ∃ e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ*
      KPMsActualAngularSource.G F ζ hζ,
      ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e,he,hi,hs,hker,hrest⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hf : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ =
      KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    ext g
    constructor
    · intro hg
      have h : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g = 1 :=
        MonoidHom.mem_ker.mp (hker.symm ▸ hg)
      change KPCuspGenuineMonodromy.archProjection F ζ hζ g = 1
      funext w
      have hw := congrFun h w
      rw [KPMsActualCuspSource.projection_compare] at hw
      let eqv := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)
      have hh := congrArg (Matrix.ProjGenLinGroup.map eqv.symm.toRingHom) hw
      dsimp only [eqv] at hh
      simpa only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp,
        RingEquiv.symm_toRingHom_comp_toRingHom, Matrix.ProjGenLinGroup.map_id,
        MonoidHom.id_apply, map_one, Pi.one_apply] using hh
    · intro hg
      rw [← hker]
      apply MonoidHom.mem_ker.mpr
      funext v
      rw [KPMsActualCuspSource.projection_compare]
      have h : KPCuspGenuineMonodromy.archProjection F ζ hζ g = 1 := hg
      rw [h]
      exact map_one _
  change ∃ e : (PGLComplex.AdelicSlicesRaw.ArchGroup F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* _, _
  rw [← hf]
  exact ⟨e,he⟩

end DedekindZetaZeroFree.KPMsActualAngularDomainSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspAngles.TransitionsAndCoordinateDescent
section








section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal Matrix MatrixGroups LinearAlgebra.Projectivization
namespace DedekindZetaZeroFree.KPMsActualAngularTransitionSource
open KPMsActualAngularSource KPMsActualCuspSource
open KPMsResidualTailRestoration.SharpConstantTerm KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (S : SourceRecipe F ζ hζ R P H) (U : KPMsActualAngularSource.Level F ζ hζ)

theorem finiteProjection_centre (ε : rootsOfUnity 3 F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) = 1 := by
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (projection F ζ hζ (centralInjection F ζ hζ ε))) = 1
  have hm : centralInjection F ζ hζ ε ∈ (projection F ζ hζ).ker := by
    rw [← range_centralInjection_eq_ker]
    exact ⟨ε, rfl⟩
  rw [MonoidHom.mem_ker.mp hm, map_one, map_one]

section Rational
variable (F ζ hζ)

theorem rationalLift_mul (g h : KPCuspArithmetic.PGL2 F) :
    rationalLift F ζ hζ (g * h) = rationalLift F ζ hζ g * rationalLift F ζ hζ h := by
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  obtain ⟨b, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective h
  rw [← map_mul, rationalLift_mk, rationalLift_mk, rationalLift_mk, map_mul, map_mul]

@[simp] theorem rationalLift_one : rationalLift F ζ hζ 1 = 1 := by
  rw [← map_one Matrix.ProjGenLinGroup.mk, rationalLift_mk, map_one, map_one]

@[simp] theorem rationalLift_inv (g : KPCuspArithmetic.PGL2 F) :
    rationalLift F ζ hζ g⁻¹ = (rationalLift F ζ hζ g)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← rationalLift_mul, inv_mul_cancel, rationalLift_one]

theorem cusp_fixing_upper (q : KPCuspArithmetic.Cusp F) (σ γ : KPCuspArithmetic.PGL2 F)
    (hσ : σ • KPCuspArithmetic.infinity F = q) (hγ : γ • q = q) :
    KPCuspArithmetic.IsUpperTriangular F (σ⁻¹ * γ * σ) := by
  have hinf : (σ⁻¹ * γ * σ) • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F := by
    rw [mul_smul, mul_smul, hσ, hγ, ← hσ, inv_smul_smul]
  obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (σ⁻¹ * γ * σ)
  refine ⟨A, hA, ?_⟩
  rw [← hA] at hinf
  unfold KPCuspArithmetic.infinity at hinf
  rw [Projectivization.PGL.mk_smul_mk, Projectivization.mk_eq_mk_iff] at hinf
  obtain ⟨a, ha⟩ := hinf
  have h := congrFun ha 1
  have hzero : (a • ![1, 0]) 1 = (0 : F) := by simp
  rw [hzero] at h
  change 0 = ((A : Matrix (Fin 2) (Fin 2) F) *ᵥ ![1, 0]) 1 at h
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm

theorem rationalSubgroup_exists_lift (g : KPMsActualAngularSource.G F ζ hζ)
    (hg : g ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ) :
    ∃ γ : KPCuspArithmetic.PGL2 F, rationalLift F ζ hζ γ = g := by
  obtain ⟨q, hq⟩ := hg
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨Matrix.ProjGenLinGroup.mk A, ?_⟩
  rw [rationalLift_mk]
  rw [← hq]
  exact (KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ A).symm
end Rational

end DedekindZetaZeroFree.KPMsActualAngularTransitionSource

end

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Topology NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsActualAngularDescentSource
open KPMsActualAngularSource KPMsActualAngularDomainSource KPMsActualAngularTransitionSource
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

section Radial
variable (F ζ hζ)
theorem radialSection_eq_diagonalLift (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (r : KPMsFixedHaarDisintegration.Radius) :
    KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r =
      KPGlobalCenterRationalCharacter.diagonalLift F ζ hζ (B.ell r) := by
  unfold KPMsFixedHaarDisintegration.radialSection KPGlobalTorusFunctionData.archDiagonalLift
    KPGlobalCenterRationalCharacter.diagonalLift
  congr 2
  apply Subtype.ext
  funext v
  cases v with
  | inl w =>
    simp only [KPGlobalTorusFunctionData.archDiagonalTuple,
      KPGlobalCenterRationalCharacter.diagonalTuple]
    have hz : KPMsFixedHaarDisintegration.positiveSlots F B.slot r w ≠ 0 := by
      unfold KPMsFixedHaarDisintegration.positiveSlots
      split_ifs
      · exact_mod_cast (Real.sqrt_pos.2 r.property).ne'
      · exact one_ne_zero
    simp only [dif_neg hz]
    congr 1
    apply Units.ext
    change _ = KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w) (B.ell r : KPAdeles F)
    rw [B.ell_slots]
    rfl
  | inr q =>
    simp only [KPGlobalTorusFunctionData.archDiagonalTuple,
      KPGlobalCenterRationalCharacter.diagonalTuple]
    have he : KPGlobalCubicIdelePairing.ideleEval F (Sum.inr q) (B.ell r) = 1 := by
      apply Units.ext
      exact B.ell_finite r q
    rw [he]
    simp

theorem radialSection_mem_center (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (r : KPMsFixedHaarDisintegration.Radius) :
    ∃ t : KPGlobalTorusFunctionData.Z F ζ hζ,
      t.val.val = KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r := by
  let y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) :=
    ⟨B.ell r, B.ell_cube r⟩
  refine ⟨KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y, ?_⟩
  rw [KPGlobalCenterRationalCharacter.cubeLift_formula, radialSection_eq_diagonalLift F ζ hζ]

def framedNormOne (D : Iwasawa F ζ hζ) (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (σ g : G F ζ hζ) : NormOne F ζ hζ D :=
  ⟨framedNormalization F ζ hζ D B σ g,
    (framedNormalization_normOne_continuous F ζ hζ D B σ).1 g⟩
def framedFullAngular (D : Iwasawa F ζ hζ) (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (σ g : G F ζ hζ) : FullOmega F ζ hζ D := Quotient.mk _ (framedNormOne F ζ hζ D B σ g)

theorem framedFullAngular_continuous (D : Iwasawa F ζ hζ)
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ) (σ : G F ζ hζ) :
    Continuous (framedFullAngular F ζ hζ D B σ) :=
  continuous_quotient_mk'.comp
    ((framedNormalization_normOne_continuous F ζ hζ D B σ).2.subtype_mk _)

theorem framedFullAngular_upper_transition (D : Iwasawa F ζ hζ) (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (σ : G F ζ hζ) (g h : KPMsActualAngularSource.G F ζ hζ)
    (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F)
    (hh : σ⁻¹ * h = (KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x * (σ⁻¹ * g)) :
    framedFullAngular F ζ hζ D B σ h = framedFullAngular F ζ hζ D B σ g := by
  have hr : framedRadius F ζ hζ D σ h = framedRadius F ζ hζ D σ g := by
    apply Subtype.ext
    exact congrArg (fun r : (ℝ≥0)ˣ => ((r : ℝ≥0) : ℝ))
        (by
          rw [hh]
          have hm := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul
            F ζ hζ D (KPGlobalTorusFunctionData.s F ζ hζ y) x (σ⁻¹ * g)
          simpa only [KPGlobalTorusBorelNormTwistTransport.delta_rational, one_mul] using hm)
  let r := framedRadius F ζ hζ D σ g
  let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)
  have ht : t.val = KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r := rfl
  obtain ⟨z,hz⟩ := radialSection_mem_center F ζ hζ B r
  have hzt : z.val = t := Subtype.ext (hz.trans ht.symm)
  have hc : Commute t (KPGlobalTorusFunctionData.s F ζ hζ y) := by
    rw [← hzt]
    exact (Subgroup.mem_center_iff.mp z.property _).symm
  have hcc : t.val⁻¹ * (KPGlobalTorusFunctionData.s F ζ hζ y).val =
      (KPGlobalTorusFunctionData.s F ζ hζ y).val * t.val⁻¹ := by
    exact congrArg (fun u : KPGlobalTorusFunctionData.E F ζ hζ => u.val) hc.inv_left.eq
  have hn := ActualBorelRetraction.torus_conjugates_root F ζ hζ t⁻¹ x
  apply Eq.symm
  apply Quotient.sound
  apply Relation.EqvGen.rel
  refine ⟨y, (KPGlobalTorusFunctionData.p F ζ hζ t⁻¹ : KPGlobalTorusFunctionData.Adeles F) * x, ?_⟩
  change (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot
    (framedRadius F ζ hζ D σ h))⁻¹ * (σ⁻¹ * h) = _
  rw [hr, hh]
  change t.val⁻¹ * ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
    KPGlobalTorusFunctionData.N F ζ hζ x * (σ⁻¹ * g)) =
    ((KPGlobalTorusFunctionData.s F ζ hζ y).val * _) * (t.val⁻¹ * (σ⁻¹ * g))
  rw [← hn]
  simp only [Subgroup.coe_inv, inv_inv]
  simp only [← mul_assoc]
  rw [hcc]
  group
theorem rational_upper_literal_factorization (g : KPCuspArithmetic.PGL2 F)
    (hg : KPCuspArithmetic.IsUpperTriangular F g) :
    ∃ (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F),
      KPMsActualCuspSource.rationalLift F ζ hζ g =
        (KPGlobalTorusFunctionData.s F ζ hζ y).val * KPGlobalTorusFunctionData.N F ζ hζ x := by
  obtain ⟨M, rfl, hM⟩ := hg
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero M
  rw [Matrix.det_fin_two, hM, mul_zero, sub_zero] at hdet
  obtain ⟨ha, hd⟩ := mul_ne_zero_iff.mp hdet
  let a : Fˣ := Units.mk0 ((M : Matrix (Fin 2) (Fin 2) F) 0 0) ha
  let d : Fˣ := Units.mk0 ((M : Matrix (Fin 2) (Fin 2) F) 1 1) hd
  let y : Fˣ := a / d
  let b : F := (M : Matrix (Fin 2) (Fin 2) F) 0 1 / (a : F)
  have heq : M = Matrix.GeneralLinearGroup.scalar (Fin 2) d *
      KubotaRankTwo.d F y 1 * KubotaRankTwo.n F b := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.d, KubotaRankTwo.n, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, a, d, y, b, hM]
    all_goals field_simp [ha, hd] <;> ring
  have hs : KPMsActualCuspSource.rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk M) =
      KPMsActualCuspSource.rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d F y 1)) *
        KPMsActualCuspSource.rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n F b)) := by
    rw [heq, map_mul, map_mul, rationalLift_mul, rationalLift_mul]
    have hz : KPMsActualCuspSource.rationalLift F ζ hζ
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) d)) = 1 := by
      rw [KPMsActualCuspSource.rationalLift_mk]
      exact KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ ⟨d, rfl⟩
    rw [hz, one_mul]
  refine ⟨y, algebraMap F (KPGlobalTorusFunctionData.Adeles F) b, ?_⟩
  rw [hs, KPMsActualCuspSource.rationalLift_mk, KPMsActualCuspSource.rationalLift_mk]
  congr 1
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPRationalAdelicSplitting.N_rational F ζ hζ b).symm

end Radial

section CuspDescent
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
variable (S : SourceRecipe F ζ hζ R P H) (U : Level F ζ hζ)

theorem full_quotient_eq_iff_rational_left (g h : G F ζ hζ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ h ↔
    ∃ γ : KPCuspArithmetic.PGL2 F, h = KPMsActualCuspSource.rationalLift F ζ hζ γ * g := by
  constructor
  · intro he
    have hm : h * g⁻¹ ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact he)
    obtain ⟨γ, hγ⟩ := rationalSubgroup_exists_lift F ζ hζ _ hm
    refine ⟨γ, ?_⟩
    rw [hγ]
    group
  · rintro ⟨γ, rfl⟩
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have hm : KPMsActualCuspSource.rationalLift F ζ hζ γ ∈
        KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
      obtain ⟨m,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
      exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F m,
        (KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ m).trans
          (KPMsActualCuspSource.rationalLift_mk F ζ hζ m).symm⟩
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hm

end CuspDescent
end DedekindZetaZeroFree.KPMsActualAngularDescentSource

end

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspAngles.CrossLevelFrameTransport
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsActualAngularCrossLevelFrameSource
open KPMsActualAngularSource KPMsActualAngularDescentSource KPMsActualAngularTransitionSource
open KPMsActualCuspSource KPMsActualAngularShellSource
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
 theorem frame_change_full_angular
    (D : Iwasawa F ζ hζ) (B B' : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (hslot : B.slot = B'.slot) (σ τ g h : KPMsActualAngularSource.G F ζ hζ)
    (y : Fˣ) (n : KPGlobalTorusFunctionData.Adeles F)
    (he : τ⁻¹ * h = (KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ n * (σ⁻¹ * g)) :
    framedFullAngular F ζ hζ D B' τ h = framedFullAngular F ζ hζ D B σ g := by
  have he' : σ⁻¹ * (σ * (τ⁻¹ * h)) =
      (KPGlobalTorusFunctionData.s F ζ hζ y).val *
        KPGlobalTorusFunctionData.N F ζ hζ n * (σ⁻¹ * g) := by
    simpa only [inv_mul_cancel_left] using he
  have hh := framedFullAngular_upper_transition F ζ hζ D B σ g (σ * (τ⁻¹ * h)) y n he'
  convert hh using 1
  unfold framedFullAngular framedNormOne framedNormalization
  congr 1
  apply Subtype.ext
  simp only [framedRadius, inv_mul_cancel_left, hslot]

 theorem all_level_radial_slot_eq
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U V : KPMsFixedHaarDisintegration.Level F ζ hζ) :
    (H.disintegration U).radial.slot = (H.disintegration V).radial.slot := by
  let W : KPMsFixedHaarDisintegration.Level F ζ hζ :=
    ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup,
      U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
  obtain ⟨CU⟩ := H.compatible W U inf_le_left
  obtain ⟨CV⟩ := H.compatible W V inf_le_right
  exact CU.common_slot.symm.trans CV.common_slot

 theorem framed_iwasawaNorm_eq_of_delta_one
    (D : Iwasawa F ζ hζ) (σ g h : KPMsActualAngularSource.G F ζ hζ)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (n : KPGlobalTorusFunctionData.Adeles F)
    (he : σ⁻¹ * h = t.val * KPGlobalTorusFunctionData.N F ζ hζ n * (σ⁻¹ * g))
    (ht : KPGlobalTorusFunctionData.delta F ζ hζ t = 1) :
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (σ⁻¹ * h) =
      KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (σ⁻¹ * g) := by
  rw [he, KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul, ht, one_mul]

end DedekindZetaZeroFree.KPMsActualAngularCrossLevelFrameSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspAngles.RadialRelationTransport
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal ENNReal
namespace DedekindZetaZeroFree.KPMsActualAngularFixedRadiusRelationSource
open KPMsActualAngularSource KPMsActualAngularDomainSource KPMsActualAngularDescentSource
open KPMsActualCuspSource
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem radial_s_commute
    (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
    (r : KPMsFixedHaarDisintegration.Radius) (y : Fˣ) :
    Commute (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r)
      (KPGlobalTorusFunctionData.s F ζ hζ y).val := by
  obtain ⟨z,hz⟩ := radialSection_mem_center F ζ hζ B r
  have hc := ((Subgroup.mem_center_iff.mp z.property (KPGlobalTorusFunctionData.s F ζ hζ y))).symm
  have h := congrArg (fun t : KPGlobalTorusFunctionData.E F ζ hζ => t.val) hc
  change _ * _ = _ * _ at h
  change _ * _ = _ * _
  simpa only [hz] using h

theorem quotientMap_left_rational
    (γ : KPCuspArithmetic.PGL2 F) (g : KPMsActualAngularSource.G F ζ hζ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (rationalLift F ζ hζ γ * g) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  have hmem : rationalLift F ζ hζ γ ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
    unfold rationalLift
    exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F _, rfl⟩
  convert (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ).inv_mem hmem using 1 <;> group

theorem quotientMap_left_s
    (y : Fˣ) (g : KPMsActualAngularSource.G F ζ hζ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      ((KPGlobalTorusFunctionData.s F ζ hζ y).val * g) =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g := by
  have he : (KPGlobalTorusFunctionData.s F ζ hζ y).val =
      rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d F y 1)) := by
    rw [rationalLift_mk]
    rfl
  rw [he, quotientMap_left_rational]

end DedekindZetaZeroFree.KPMsActualAngularFixedRadiusRelationSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspAngles.FixedRadiusOpenQuotients
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsActualAngularFixedRadiusDomainSource
open KPMsActualAngularSource KPMsActualAngularDomainSource KPMsActualAngularDescentSource
open KPGlobalTorusBorelTwistCompatibility
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem root_zero : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
  (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one

private theorem rational_borel_mul (y z : Fˣ) (x v : KPGlobalTorusFunctionData.Adeles F) :
    ((KPGlobalTorusFunctionData.s F ζ hζ z).val * KPGlobalTorusFunctionData.N F ζ hζ v) *
      ((KPGlobalTorusFunctionData.s F ζ hζ y).val * KPGlobalTorusFunctionData.N F ζ hζ x) =
      (KPGlobalTorusFunctionData.s F ζ hζ (z*y)).val *
        KPGlobalTorusFunctionData.N F ζ hζ
          ((KPGlobalTorusFunctionData.p F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ y)⁻¹ :
            KPGlobalTorusFunctionData.Adeles F) * v + x) := by
  have hn := ActualBorelRetraction.torus_conjugates_root F ζ hζ
    (KPGlobalTorusFunctionData.s F ζ hζ y)⁻¹ v
  rw [KPGlobalTorusFunctionData.N_add, ← hn, map_mul]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
  group

private theorem angular_relation_trans (D : KPMsActualAngularSource.Iwasawa F ζ hζ) (U : KPMsActualAngularSource.Level F ζ hζ)
    (a b c : KPMsActualAngularSource.NormOne F ζ hζ D)
    (hab : KPMsActualAngularSource.angularRelation F ζ hζ D U a b)
    (hbc : KPMsActualAngularSource.angularRelation F ζ hζ D U b c) :
    KPMsActualAngularSource.angularRelation F ζ hζ D U a c := by
  obtain ⟨y,x,u,he⟩ := hab
  obtain ⟨z,v,w,hf⟩ := hbc
  refine ⟨z*y, (KPGlobalTorusFunctionData.p F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ y)⁻¹ :
      KPGlobalTorusFunctionData.Adeles F) * v + x, u*w, ?_⟩
  rw [hf,he]
  have hmul := rational_borel_mul (ζ := ζ) (hζ := hζ) y z x v
  simp only [Subgroup.coe_mul]
  rw [← hmul]
  group

private theorem angular_relation_symm (D : KPMsActualAngularSource.Iwasawa F ζ hζ) (U : KPMsActualAngularSource.Level F ζ hζ)
    (a b : KPMsActualAngularSource.NormOne F ζ hζ D) (hab : KPMsActualAngularSource.angularRelation F ζ hζ D U a b) :
    KPMsActualAngularSource.angularRelation F ζ hζ D U b a := by
  obtain ⟨y,x,u,he⟩ := hab
  let v : KPGlobalTorusFunctionData.Adeles F :=
    -(KPGlobalTorusFunctionData.p F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ y) :
      KPGlobalTorusFunctionData.Adeles F) * x
  have hmul := rational_borel_mul (ζ := ζ) (hζ := hζ) y y⁻¹ x v
  have hprod : (KPGlobalTorusFunctionData.p F ζ hζ (KPGlobalTorusFunctionData.s F ζ hζ y)⁻¹ :
      KPGlobalTorusFunctionData.Adeles F) * v + x = 0 := by
    dsimp [v]
    simp [map_inv]
  rw [hprod, inv_mul_cancel, map_one, root_zero] at hmul
  simp only [Subgroup.coe_one, one_mul] at hmul
  refine ⟨y⁻¹,v,u⁻¹,?_⟩
  rw [he]
  simp only [Subgroup.coe_inv]
  calc
    _ = (((KPGlobalTorusFunctionData.s F ζ hζ y⁻¹).val * KPGlobalTorusFunctionData.N F ζ hζ v) *
      ((KPGlobalTorusFunctionData.s F ζ hζ y).val * KPGlobalTorusFunctionData.N F ζ hζ x)) * a.val := by rw [hmul]; simp
    _ = _ := by simp only [map_inv, Subgroup.coe_inv]; group

theorem angular_eqvgen_iff (D : KPMsActualAngularSource.Iwasawa F ζ hζ) (U : KPMsActualAngularSource.Level F ζ hζ)
    (a b : KPMsActualAngularSource.NormOne F ζ hζ D) :
    (KPMsActualAngularSource.angularSetoid F ζ hζ D U).r a b ↔ KPMsActualAngularSource.angularRelation F ζ hζ D U a b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact h
    | refl a => exact ⟨1,0,1,by simp [root_zero]⟩
    | symm a b h ih => exact angular_relation_symm D U a b ih
    | trans a b c h k ih ik => exact angular_relation_trans D U a b c ih ik
  · exact Relation.EqvGen.rel _ _

end DedekindZetaZeroFree.KPMsActualAngularFixedRadiusDomainSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.RadialShapeRescaling
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Topology NNReal ENNReal
namespace DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource
open KPMsActualAngularSource KPMsActualAngularDomainSource

open KPMsResidualTailRestoration.SharpConstantTerm.FiberStability
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

open KPMsActualAngularFixedRadiusRelationSource KPMsActualAngularDescentSource

private theorem positive_diagonal_action (c : ℝ) (hc : 0 < c) (q : KPArch.H3) :
    KPArch.action (KubotaRankTwo.d ℂ (Units.mk0 (c : ℂ) (by exact_mod_cast hc.ne')) 1) q =
      ((c : ℂ) * q.1, q.2 + Real.log c) := by
  apply Prod.ext
  · simp [KPArch.action, KPArch.actionDenominator, KubotaRankTwo.coe_d]
  · simp [KPArch.action, KPArch.actionDenominator, KPArch.height,
      KubotaRankTwo.coe_d, Matrix.det_fin_two]
    rw [abs_of_pos hc, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
 def radialArch (w : NumberField.InfinitePlace F)
    (r : KPMsFixedHaarDisintegration.Radius) : KPSmoothActualFlowData.GInfinity F :=
  fun v => Matrix.ProjGenLinGroup.mk
    (KubotaRankTwo.d ℂ (Units.mk0
      (KPMsFixedHaarDisintegration.positiveSlots F w r v) (by
        unfold KPMsFixedHaarDisintegration.positiveSlots
        split_ifs
        · exact_mod_cast (Real.sqrt_pos.mpr r.property).ne'
        · exact one_ne_zero)) 1)

 theorem radialArch_insertion (w : NumberField.InfinitePlace F)
    (r : KPMsFixedHaarDisintegration.Radius) :
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (radialArch w r) =
      KPMsFixedHaarDisintegration.radialSection F ζ hζ w r := by
  apply KPContinuation.ChamberFlatCasimir.arch_diagonal_insertion

def radialCross (w : NumberField.InfinitePlace F)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (r : KPMsFixedHaarDisintegration.Radius) (p : KPCuspCharts.Cross F) : KPCuspCharts.Cross F :=
  (fun i => KPMsFixedHaarDisintegration.positiveSlots F w r (KPCusp.complexPlace F i) * p.1 i,
    p.2 + KPMsFixedHaarDisintegration.sectionShape F hF w r)

 theorem radialArch_action (w : NumberField.InfinitePlace F)
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (r : KPMsFixedHaarDisintegration.Radius) (p : KPCuspCharts.Cross F) (t : ℝ) :
    (fun i => KPArch.action (radialArch w r (KPCusp.complexPlace F i)).out
      (KPCuspCharts.toArch F (p,t) i)) =
      KPCuspCharts.toArch F
        (radialCross w hF r p, t + KPMsFixedHaarDisintegration.logHeight (F := F) r.val) := by
  funext i
  rw [radialArch, projective_action_mk]
  by_cases hi : KPCusp.complexPlace F i = w
  · have hv : KPMsFixedHaarDisintegration.positiveSlots F w r (KPCusp.complexPlace F i) =
        (Real.sqrt r.val : ℂ) := by simp [KPMsFixedHaarDisintegration.positiveSlots, hi]
    simp only [hv]
    rw [positive_diagonal_action _ (Real.sqrt_pos.mpr r.property)]
    apply Prod.ext
    · simp [KPCuspCharts.toArch, radialCross, hv]
    · change t + (p.2 : _ → ℝ) i + Real.log (Real.sqrt r.val) =
        t + KPMsFixedHaarDisintegration.logHeight (F := F) r.val +
          ((p.2 : _ → ℝ) i + (KPMsFixedHaarDisintegration.sectionShape F hF w r : _ → ℝ) i)
      simp only [KPMsFixedHaarDisintegration.sectionShape,
        KPMsFixedHaarDisintegration.logHeight, hi, ite_true]
      rw [Real.log_sqrt r.property.le]
      ring
  · have hv : KPMsFixedHaarDisintegration.positiveSlots F w r (KPCusp.complexPlace F i) =
        (1 : ℂ) := by simp [KPMsFixedHaarDisintegration.positiveSlots, hi]
    simp only [hv]
    have he := positive_diagonal_action 1 (by norm_num : (0 : ℝ) < 1)
      (KPCuspCharts.toArch F (p,t) i)
    simp only [Complex.ofReal_one] at he
    rw [he]
    apply Prod.ext
    · simp [KPCuspCharts.toArch, radialCross, hv]
    · change t + (p.2 : _ → ℝ) i + Real.log 1 =
        t + KPMsFixedHaarDisintegration.logHeight (F := F) r.val +
          ((p.2 : _ → ℝ) i + (KPMsFixedHaarDisintegration.sectionShape F hF w r : _ → ℝ) i)
      simp only [KPMsFixedHaarDisintegration.sectionShape,
        KPMsFixedHaarDisintegration.logHeight, hi, ite_false, Real.log_one]
      ring

 theorem archBasepoint_radial_rescale
    (σ : KPCuspArithmetic.PGL2 F) (a : KPSmoothActualFlowData.GInfinity F)
    (w : NumberField.InfinitePlace F) (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (r : KPMsFixedHaarDisintegration.Radius) (p : KPCuspCharts.Cross F) (t : ℝ)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F σ (KPCuspCharts.toArch F (p,t))) :
    KPMsFixedHaarDisintegration.archBasepoint F
      (archRational σ * radialArch w r * (archRational σ)⁻¹ * a) =
        KPCuspSiegel.action F σ (KPCuspCharts.toArch F
          (radialCross w hF r p, t + KPMsFixedHaarDisintegration.logHeight (F := F) r.val)) := by
  rw [← archRational_action] at ha ⊢
  funext i
  rw [archBasepoint_mul]
  change KPArch.action ((archRational σ (KPCusp.complexPlace F i) *
    radialArch w r (KPCusp.complexPlace F i)) *
    (archRational σ (KPCusp.complexPlace F i))⁻¹).out
    (KPMsFixedHaarDisintegration.archBasepoint F a i) = _
  rw [ha, projective_action_mul, projective_action_mul, projective_action_inv_cancel]
  exact congrArg (KPArch.action (archRational σ (KPCusp.complexPlace F i)).out)
    (congrFun (radialArch_action w hF r p t) i)

 theorem radial_conjugation_split
    (σ : KPCuspArithmetic.PGL2 F) (w : NumberField.InfinitePlace F)
    (r : KPMsFixedHaarDisintegration.Radius) :
    KPMsActualCuspSource.rationalLift F ζ hζ σ * KPMsFixedHaarDisintegration.radialSection F ζ hζ w r *
      (KPMsActualCuspSource.rationalLift F ζ hζ σ)⁻¹ =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (archRational σ * radialArch w r * (archRational σ)⁻¹) := by
  obtain ⟨v,hv⟩ := rationalLift_split F ζ hζ σ
  change KPMsActualCuspSource.rationalLift F ζ hζ σ = _ at hv
  rw [hv, ← radialArch_insertion (ζ := ζ) (hζ := hζ)]
  have hc := insertion_commutes_cover F ζ hζ (radialArch w r) v
  have hmul := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  let I : KPSmoothActualFlowData.GInfinity F →* KPSmoothActualFlowData.G F ζ hζ :=
    { toFun := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      map_one' := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1
      map_mul' := hmul }
  have hinv (a : KPSmoothActualFlowData.GInfinity F) :
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a⁻¹ =
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)⁻¹ := map_inv I a
  simp only [hmul, hinv]
  calc
    _ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ) *
      (v.val * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (radialArch w r)) *
      (v.val⁻¹ * (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational σ))⁻¹) := by group
    _ = _ := by rw [← hc.eq]; group

 theorem sectionShape_mul
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (w : NumberField.InfinitePlace F) (r t : KPMsFixedHaarDisintegration.Radius) :
    KPMsFixedHaarDisintegration.sectionShape F hF w
      ⟨r.val * t.val, mul_pos r.property t.property⟩ =
      KPMsFixedHaarDisintegration.sectionShape F hF w r +
        KPMsFixedHaarDisintegration.sectionShape F hF w t := by
  apply Subtype.ext
  funext i
  change ((if KPCusp.complexPlace F i = w then Real.log (r.val * t.val) / 2 else 0) -
    Real.log (r.val * t.val) / (2 * (KPCuspLogShape.dimension F : ℝ))) =
    ((if KPCusp.complexPlace F i = w then Real.log r.val / 2 else 0) -
      Real.log r.val / (2 * (KPCuspLogShape.dimension F : ℝ))) +
    ((if KPCusp.complexPlace F i = w then Real.log t.val / 2 else 0) -
      Real.log t.val / (2 * (KPCuspLogShape.dimension F : ℝ)))
  rw [Real.log_mul r.property.ne' t.property.ne']
  split_ifs <;> ring

end DedekindZetaZeroFree.KPMsActualAngularRadialShapeSource

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CuspCoordinates.AngularMeasurableDescent
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField NNReal ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

open KPMsRationalCompactCrossPairing
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent

section Normalization
variable (D : Iwasawa F ζ hζ) (B : KPMsFixedHaarDisintegration.RadialData F ζ hζ)
variable (σ : KPMsRationalCompactCrossPairing.G F ζ hζ)

local instance : IsTopologicalGroup (KPMsRationalCompactCrossPairing.G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1

 def framedRadius (g : KPMsRationalCompactCrossPairing.G F ζ hζ) : KPMsFixedHaarDisintegration.Radius :=
  ⟨((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (σ⁻¹ * g) : ℝ≥0) : ℝ),
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))⟩

private theorem framedRadius_continuous : Continuous (framedRadius F ζ hζ D σ) := by
  apply Continuous.subtype_mk
  exact (fullCusp_iwasawaNorm_continuous F ζ hζ D).comp (continuous_const.mul continuous_id)

 def framedNormOne (g : KPMsRationalCompactCrossPairing.G F ζ hζ) : NormOne F ζ hζ D :=
  ⟨(KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot
    (framedRadius F ζ hζ D σ g))⁻¹ * (σ⁻¹ * g), by
    let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
      (KPMsFixedHaarDisintegration.positiveSlots F B.slot (framedRadius F ζ hζ D σ g))
    have hd : KPGlobalTorusFunctionData.delta F ζ hζ t =
        KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D (σ⁻¹ * g) := by
      apply Units.ext
      apply NNReal.eq
      exact KPMsRationalCompactCrossPairing.compact_radialSection_delta B (framedRadius F ζ hζ D σ g)
    change KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D ((t⁻¹).val * _) = 1
    rw [KPMsClearedTruncationL2.iwasawaNorm_torus_mul (D := D), map_inv, hd, inv_mul_cancel]⟩

private theorem framedNormOne_continuous : Continuous (framedNormOne F ζ hζ D B σ) := by
  apply Continuous.subtype_mk
  exact (B.continuous_section.comp (framedRadius_continuous F ζ hζ D σ)).inv.mul
    (continuous_const.mul continuous_id)

 def framedFullAngular (g : KPMsRationalCompactCrossPairing.G F ζ hζ) : FullOmega F ζ hζ D :=
  Quotient.mk _ (framedNormOne F ζ hζ D B σ g)

 theorem framedFullAngular_continuous : Continuous (framedFullAngular F ζ hζ D B σ) :=
  continuous_quotient_mk'.comp (framedNormOne_continuous F ζ hζ D B σ)

 theorem framedFullAngular_upper_transition (g h : KPMsRationalCompactCrossPairing.G F ζ hζ)
    (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F)
    (hh : σ⁻¹ * h = (KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ x * (σ⁻¹ * g)) :
    framedFullAngular F ζ hζ D B σ h = framedFullAngular F ζ hζ D B σ g := by
  have hr : framedRadius F ζ hζ D σ h = framedRadius F ζ hζ D σ g := by
    apply Subtype.ext
    exact congrArg (fun r : (ℝ≥0)ˣ => ((r : ℝ≥0) : ℝ))
      (KPMsActualAngularCrossLevelFrameSource.framed_iwasawaNorm_eq_of_delta_one D σ g h _ x hh
        (KPGlobalTorusBorelNormTwistTransport.delta_rational F ζ hζ y))
  let r := framedRadius F ζ hζ D σ g
  let t := KPGlobalTorusFunctionData.torusArchChart F ζ hζ
    (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)
  have ht : t.val = KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r := rfl
  obtain ⟨z,hz⟩ := KPMsActualAngularDescentSource.radialSection_mem_center F ζ hζ B r
  have hzt : z.val = t := Subtype.ext (hz.trans ht.symm)
  have hc : Commute t (KPGlobalTorusFunctionData.s F ζ hζ y) := by
    rw [← hzt]
    exact (Subgroup.mem_center_iff.mp z.property _).symm
  have hcc : t.val⁻¹ * (KPGlobalTorusFunctionData.s F ζ hζ y).val =
      (KPGlobalTorusFunctionData.s F ζ hζ y).val * t.val⁻¹ := by
    exact congrArg (fun u : KPGlobalTorusFunctionData.E F ζ hζ => u.val) hc.inv_left.eq
  have hn := ActualBorelRetraction.torus_conjugates_root F ζ hζ t⁻¹ x
  apply Eq.symm
  apply Quotient.sound
  apply Relation.EqvGen.rel
  refine ⟨y, (KPGlobalTorusFunctionData.p F ζ hζ t⁻¹ : KPGlobalTorusFunctionData.Adeles F) * x, ?_⟩
  change (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot
    (framedRadius F ζ hζ D σ h))⁻¹ * (σ⁻¹ * h) = _
  rw [hr, hh]
  change t.val⁻¹ * ((KPGlobalTorusFunctionData.s F ζ hζ y).val *
    KPGlobalTorusFunctionData.N F ζ hζ x * (σ⁻¹ * g)) =
    ((KPGlobalTorusFunctionData.s F ζ hζ y).val * _) * (t.val⁻¹ * (σ⁻¹ * g))
  rw [← hn]
  simp only [Subgroup.coe_inv, inv_inv]
  simp only [← mul_assoc]
  rw [hcc]
  group

open KPMsResidualTailRestoration.SharpConstantTerm

 theorem rational_upper_literal_factorization (g : KPCuspArithmetic.PGL2 F)
    (hg : KPCuspArithmetic.IsUpperTriangular F g) :
    ∃ (y : Fˣ) (x : KPGlobalTorusFunctionData.Adeles F),
      KPMsClearedTruncationL2.rationalLift F ζ hζ g =
        (KPGlobalTorusFunctionData.s F ζ hζ y).val * KPGlobalTorusFunctionData.N F ζ hζ x := by
  obtain ⟨M, rfl, hM⟩ := hg
  have hdet := Matrix.GeneralLinearGroup.det_ne_zero M
  rw [Matrix.det_fin_two, hM, mul_zero, sub_zero] at hdet
  obtain ⟨ha, hd⟩ := mul_ne_zero_iff.mp hdet
  let a : Fˣ := Units.mk0 ((M : Matrix (Fin 2) (Fin 2) F) 0 0) ha
  let d : Fˣ := Units.mk0 ((M : Matrix (Fin 2) (Fin 2) F) 1 1) hd
  let y : Fˣ := a / d
  let b : F := (M : Matrix (Fin 2) (Fin 2) F) 0 1 / (a : F)
  have heq : M = Matrix.GeneralLinearGroup.scalar (Fin 2) d *
      KubotaRankTwo.d F y 1 * KubotaRankTwo.n F b := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.d, KubotaRankTwo.n, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, a, d, y, b, hM]
    all_goals field_simp [ha, hd] <;> ring
  have hs : KPMsClearedTruncationL2.rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk M) =
      KPMsClearedTruncationL2.rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d F y 1)) *
        KPMsClearedTruncationL2.rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n F b)) := by
    have hmul : ∀ (g h : KPCuspArithmetic.PGL2 F),
        KPMsClearedTruncationL2.rationalLift F ζ hζ (g * h) =
          KPMsClearedTruncationL2.rationalLift F ζ hζ g *
            KPMsClearedTruncationL2.rationalLift F ζ hζ h :=
      KPMsActualAngularTransitionSource.rationalLift_mul F ζ hζ
    rw [heq, map_mul, map_mul, hmul, hmul]
    have hz : KPMsClearedTruncationL2.rationalLift F ζ hζ
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.scalar (Fin 2) d)) = 1 := by
      rw [KPMsClearedTruncationL2.rationalLift_mk]
      exact KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ ⟨d, rfl⟩
    rw [hz, one_mul]
  refine ⟨y, algebraMap F (KPGlobalTorusFunctionData.Adeles F) b, ?_⟩
  rw [hs, KPMsClearedTruncationL2.rationalLift_mk, KPMsClearedTruncationL2.rationalLift_mk]
  congr 1
  exact congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ)
    (KPRationalAdelicSplitting.N_rational F ζ hζ b).symm

end Normalization

section CuspDescent
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}
variable {C : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {A : RawCompactComparison F ζ hζ C D R P H}
variable {U : KPMsRationalCompactCrossPairing.Level F ζ hζ}
open KPMsClearedTruncationL2
open KPMsResidualTailRestoration.SharpConstantTerm

include C D U

end CuspDescent

section Patch
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {D : KPMsRationalCompactCrossPairing.Iwasawa F ζ hζ}
variable {C : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable (A : KPMsRationalCompactCrossPairing.RawCompactComparison F ζ hζ C D R P H)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
open KPMsClearedTruncationL2

end Patch

end DedekindZetaZeroFree.FullAngularHaar.Constructor.Step2Proof

noncomputable section
open scoped NumberField ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.FullAngularHaar.Constructor

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {C : KPMsRationalCompactCrossPairing.ModelData F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

end DedekindZetaZeroFree.FullAngularHaar.Constructor

end
end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Elliptic.LocalizedHyperbolicGreenIdentity
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContCutoffLocalizedGreen

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContActualCotangentCountableShrinking
open KPContCotangentOverlapRationalBranches KPContActualCotangentPieceHilbertSum
open KPContActualGlobalGreen

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

private lemma liftExtension_coordinates {F : Type} [Field F] [NumberField F] {ζ : F}
    {hζ : IsPrimitiveRoot ζ 12} {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
    {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
    {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
    (a : ShrunkChart F ζ hζ U R P H)
    (f : omega a → ℂ) (y : a.domain) :
    liftExtension a f (coordinates a y).val = f (coordinates a y) := by
  unfold liftExtension
  rw [dif_pos (coordinates a y).property]

theorem compact_interior_green
    (a : KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H)
    (w : KPContSectorSmoothFramesSupport.smoothSections F ζ hζ U R P H)
    (g : localScalarTests a)
    (hgcompact : HasCompactSupport (liftExtension a g.val))
    (hginterior : tsupport (liftExtension a g.val) ⊆ omega a) :
    (∫ y, sectionFields w.val a (coordinates a y) *
        star (HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
          (liftExtension a g.val) (coordinates a y).val) ∂a.liftedMeasure) =
      ∫ y, HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
          (liftExtension a (sectionFields w.val a)) (coordinates a y).val *
        star (g.val (coordinates a y)) ∂a.liftedMeasure := by
  have h := compact_interior_green_lift (F := F) (ζ := ζ) (hζ := hζ)
    (U := U) (R := R) (P := P) (H := H) a (sectionFields w.val)
    (smoothOnLift_sectionFields a w.val w.property) g hgcompact hginterior
  rw [show (∫ y, sectionFields w.val a (coordinates a y) *
        star (HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
          (liftExtension a g.val) (coordinates a y).val) ∂a.liftedMeasure) =
      (∫ y, liftExtension a (sectionFields w.val a) (coordinates a y).val *
        star (HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
          (liftExtension a g.val) (coordinates a y).val) ∂a.liftedMeasure) from
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only [liftExtension_coordinates])]
  rw [show (∫ y, HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
          (liftExtension a (sectionFields w.val a)) (coordinates a y).val *
        star (g.val (coordinates a y)) ∂a.liftedMeasure) =
      (∫ y, HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
          (liftExtension a (sectionFields w.val a)) (coordinates a y).val *
        star (liftExtension a g.val (coordinates a y).val) ∂a.liftedMeasure) from
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only [liftExtension_coordinates])]
  exact h

end DedekindZetaZeroFree.KPContCutoffLocalizedGreen

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.DistributionEquation
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCutoffDistributionEquation

open KPContActualCutoffSmoothDescent KPContActualCutoffTestPairingHolomorphy

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)

structure Properties
    (D : Descent F ζ hζ C R P H U ι buffer Ω f χ) : Prop where

  pairings : KPContActualCutoffTestPairingHolomorphy.Conclusions
    F ζ hζ C R P H U ι buffer Ω f χ D

  covered_equation : ∀ s ∈ Ω, ∀ φ : Tests F ζ hζ C R P H U,
    (∫ x, coveredPair F ζ hζ C R P H U (D.cutoff s)
      (testLaplacian F ζ hζ C R P H U φ) x
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)) -
    KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s *
      (∫ x, coveredPair F ζ hζ C R P H U (D.cutoff s)
        (testScalar F ζ hζ C R P H U φ) x
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
          (level F ζ hζ C R P H U)) =
    ∫ x, coveredPair F ζ hζ C R P H U (D.commutator s)
      (testScalar F ζ hζ C R P H U φ) x
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)

  quotient_equation : ∀ s ∈ Ω, ∀ φ : Tests F ζ hζ C R P H U,
    (∫ x, quotientPair F ζ hζ C R P H U (D.cutoff s)
      (testLaplacian F ζ hζ C R P H U φ) x ∂ R.quotientHaar) -
    KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s *
      (∫ x, quotientPair F ζ hζ C R P H U (D.cutoff s)
        (testScalar F ζ hζ C R P H U φ) x ∂ R.quotientHaar) =
    ∫ x, quotientPair F ζ hζ C R P H U (D.commutator s)
      (testScalar F ζ hζ C R P H U φ) x ∂ R.quotientHaar

private lemma scalar_add (w₁ w₂ : SmoothSections F ζ hζ C R P H U) :
    scalar F ζ hζ C R P H U (w₁ + w₂) =
      scalar F ζ hζ C R P H U w₁ + scalar F ζ hζ C R P H U w₂ := by
  funext x; simp [scalar, map_add]

private lemma scalar_smul (a : ℂ) (w : SmoothSections F ζ hζ C R P H U) :
    scalar F ζ hζ C R P H U (a • w) = a • scalar F ζ hζ C R P H U w := by
  funext x; simp [scalar, map_smul]

theorem covered_green_pairing
    (w : SmoothSections F ζ hζ C R P H U)
    (φ : Tests F ζ hζ C R P H U) :
    (∫ x, coveredPair F ζ hζ C R P H U w
        (testLaplacian F ζ hζ C R P H U φ) x
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U)) =
    ∫ x, coveredPair F ζ hζ C R P H U
        (KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U w)
        (testScalar F ζ hζ C R P H U φ) x
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
        (level F ζ hζ C R P H U) := by
  obtain ⟨L, htransport⟩ := KPContCutoffPartitionTransport.finite_chart_pairing_transport
    F ζ hζ C R P H U φ
  rw [(htransport w).1, (htransport w).2]
  apply Finset.sum_congr rfl
  intro i _
  exact KPContCutoffLocalizedGreen.compact_interior_green
    F ζ hζ (level F ζ hζ C R P H U) R P H (L.chart i) w (L.test i)
    (L.test_compact i) (L.test_interior i)

end DedekindZetaZeroFree.KPContActualCutoffDistributionEquation

namespace DedekindZetaZeroFree

theorem kp_cont_actual_cutoff_distribution_equation
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩ : Ω ⊆ KPContinuation.spectralDomain) (_hopen : IsOpen Ω)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T)
    (D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ) :
    KPContActualCutoffDistributionEquation.Properties F ζ hζ C R P H U
      ι buffer Ω f χ D := by
  have hpair := kp_cont_actual_cutoff_test_pairing_holomorphy
    F ζ hζ C R P H U _hR buffer ι _hι _hStage Ω _hΩ _hopen f _hf χ D
  have hloc := kp_cont_actual_cutoff_local_commutator
    F ζ hζ C R P H U _hR buffer ι _hι _hStage Ω _hΩ f _hf χ D
  have hcov : ∀ s ∈ Ω, ∀ φ : KPContActualCutoffTestPairingHolomorphy.Tests
        F ζ hζ C R P H U,
      (∫ x, KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
          (D.cutoff s)
          (KPContActualCutoffTestPairingHolomorphy.testLaplacian F ζ hζ C R P H U φ) x
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
          (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)) -
      KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s *
        (∫ x, KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
            (D.cutoff s)
            (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U φ) x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
            (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)) =
      ∫ x, KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
          (D.commutator s)
          (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U φ) x
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
          (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) := by
    intro s hs φ
    have hcut := hpair.cutoff_tests φ
    have hcom := hpair.commutator_tests φ
    have hgreen := KPContActualCutoffDistributionEquation.covered_green_pairing
      F ζ hζ C R P H U (D.cutoff s) φ
    have hsec : KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U (D.cutoff s) =
        KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s •
            D.cutoff s + D.commutator s := by
      have h := hloc.equation s hs
      have h1 : KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U (D.cutoff s) =
          D.commutator s +
            KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s •
              D.cutoff s := by
        calc KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U (D.cutoff s)
            = KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U (D.cutoff s) -
                KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s •
                  D.cutoff s +
                KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s •
                  D.cutoff s := by abel
          _ = D.commutator s +
                KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s •
                  D.cutoff s := by rw [h]
      rwa [add_comm] at h1
    have hpt : KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
          (KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U (D.cutoff s))
          (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U φ)
        = fun x => KPContinuation.spectralCoordinate
              (KPContActualCutoffLocalCommutator.d F : ℤ) s *
            KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
              (D.cutoff s)
              (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U φ) x
          + KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
              (D.commutator s)
              (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U φ) x := by
      funext x
      simp only [KPContActualCutoffTestPairingHolomorphy.coveredPair]
      rw [hsec, KPContActualCutoffDistributionEquation.scalar_add,
        KPContActualCutoffDistributionEquation.scalar_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hInt1 := hcut.covered_integrable s hs
    have hInt2 := hcom.covered_integrable s hs
    have key : (∫ x, KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
          (D.cutoff s)
          (KPContActualCutoffTestPairingHolomorphy.testLaplacian F ζ hζ C R P H U φ) x
        ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
          (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)) =
        KPContinuation.spectralCoordinate (KPContActualCutoffLocalCommutator.d F : ℤ) s *
          (∫ x, KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
              (D.cutoff s)
              (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U φ) x
            ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
              (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)) +
        ∫ x, KPContActualCutoffTestPairingHolomorphy.coveredPair F ζ hζ C R P H U
            (D.commutator s)
            (KPContActualCutoffTestPairingHolomorphy.testScalar F ζ hζ C R P H U φ) x
          ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
            (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) := by
      rw [hgreen, hpt]
      rw [integral_add]
      · rw [integral_const_mul]
      · exact hInt1.const_mul _
      · exact hInt2
    rw [key]
    ring
  refine ⟨hpair, hcov, ?_⟩
  · intro s hs φ
    have hcut := hpair.cutoff_tests φ
    have hlap := hpair.cutoff_laplacian_tests φ
    have hcom := hpair.commutator_tests φ
    rw [hlap.integral_identification s hs, hcut.integral_identification s hs,
      hcom.integral_identification s hs]
    exact hcov s hs φ

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.PoincareInequalities.BoxVariance
section






section

namespace DedekindZetaZeroFree.KPCubeAverageError

open MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def box (n : ℕ) (l : Fin n → ℝ) (h : ℝ) : Set (Space n) :=
  {x | ∀ j, l j ≤ x j ∧ x j < l j + h}

noncomputable def axis {n : ℕ} (x : Space n) (j : Fin n) (t : ℝ) : Space n :=
  x + (t - x j) • EuclideanSpace.basisFun (Fin n) ℝ j

noncomputable def mix {n : ℕ} (x y : Space n) (k : ℕ) : Space n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j => if j.val < k then y j else x j)

variable {I : Type*} [Fintype I] [DecidableEq I]
private theorem hybrid_map (μ : I → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (p : I → Prop) [DecidablePred p] :
    ((Measure.pi μ).prod (Measure.pi μ)).map
      (fun q : (I → ℝ) × (I → ℝ) => fun i => if p i then q.2 i else q.1 i) =
      (Measure.pi μ Set.univ) • Measure.pi μ := by
  let T : ((I → ℝ) × (I → ℝ)) → (I → ℝ) :=
    fun q i => if p i then q.2 i else q.1 i
  have hT : Measurable T := by
    apply measurable_pi_lambda; intro i; dsimp [T]; split_ifs <;> fun_prop
  haveI (i : I) : IsFiniteMeasure ((μ i Set.univ) • μ i) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul]
    finiteness
  apply Eq.trans (Measure.pi_eq (μ := fun i => (μ i Set.univ) • μ i) ?_).symm ?_
  · intro s hs
    rw [Measure.map_apply hT (MeasurableSet.univ_pi hs)]
    have he : T ⁻¹' Set.univ.pi s =
        (Set.univ.pi (fun i => if p i then Set.univ else s i)) ×ˢ
        (Set.univ.pi (fun i => if p i then s i else Set.univ)) := by
      ext q; simp [T, Set.mem_pi]; constructor
      · intro H; constructor
        · intro i; by_cases hi : p i
          · simp [hi]
          · simpa [hi] using H i
        · intro i; by_cases hi : p i
          · simpa [hi] using H i
          · simp [hi]
      · rintro ⟨H,K⟩ i; by_cases hi : p i
        · simpa [T, hi] using K i
        · simpa [T, hi] using H i
    rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    by_cases hi : p i <;> simp [hi, mul_comm]
  · apply Measure.pi_eq (μ := fun i => (μ i Set.univ) • μ i)
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_univ, Measure.pi_pi,
      Finset.prod_mul_distrib]
private theorem update_map (μ : I → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] (j : I) :
    ((Measure.pi μ).prod (μ j)).map
      (fun q : (I → ℝ) × ℝ => Function.update q.1 j q.2) =
      (μ j Set.univ) • Measure.pi μ := by
  let ν : I → Measure ℝ := fun i => (if i = j then μ j Set.univ else 1) • μ i
  haveI (i : I) : IsFiniteMeasure (ν i) := by
    constructor; simp only [ν, Measure.smul_apply, smul_eq_mul]; split_ifs <;> finiteness
  have hm : Measurable (fun q : (I → ℝ) × ℝ => Function.update q.1 j q.2) := by
    apply measurable_pi_lambda; intro i; by_cases hi : i = j <;> simp [Function.update, hi] <;> fun_prop
  apply Eq.trans (Measure.pi_eq (μ := ν) ?_).symm ?_
  · intro s hs
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have he : (fun q : (I → ℝ) × ℝ => Function.update q.1 j q.2) ⁻¹' Set.univ.pi s =
        (Set.univ.pi (Function.update s j Set.univ)) ×ˢ s j := by
      ext q; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro H; constructor
        · intro i; by_cases hi : i = j
          · simp [hi]
          · simpa [Function.update, hi] using H i
        · simpa using H j
      · rintro ⟨H,K⟩ i; by_cases hi : i = j
        · subst i; simpa using K
        · simpa [Function.update, hi] using H i
    rw [he, Measure.prod_prod, Measure.pi_pi]
    simp only [ν, Measure.smul_apply, smul_eq_mul]
    rw [← Finset.prod_erase_mul _ _ (a := j) (by simp),
      ← Finset.prod_erase_mul Finset.univ (fun i => (if i = j then μ j Set.univ else 1) * μ i (s i))
        (by simp : j ∈ Finset.univ)]
    simp only [Function.update_self, if_pos rfl]
    rw [mul_assoc]
    congr 1
    apply Finset.prod_congr rfl; intro i hi
    simp [Function.update, Finset.ne_of_mem_erase hi]
  · apply Measure.pi_eq (μ := ν)
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, ν, Finset.prod_mul_distrib]
    simp
private theorem hybrid_integral (μ : I → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (p : I → Prop) [DecidablePred p] (j : I) (f : (I → ℝ) → ℝ)
    (hf : StronglyMeasurable f) (hfi : Integrable f (Measure.pi μ)) :
    ∫ x, ∫ y, ∫ t, f (Function.update (fun i => if p i then y i else x i) j t)
      ∂μ j ∂Measure.pi μ ∂Measure.pi μ =
      (Measure.pi μ Set.univ).toReal * (μ j Set.univ).toReal * ∫ z, f z ∂Measure.pi μ := by
  let M := Measure.pi μ
  let U : ((I → ℝ) × ℝ) → (I → ℝ) := fun q => Function.update q.1 j q.2
  have hU : Measurable U := by
    apply measurable_pi_lambda; intro i; dsimp [U]; by_cases hi : i = j <;>
      simp [Function.update, hi] <;> fun_prop
  have hmapU : (M.prod (μ j)).map U = (μ j Set.univ) • M := update_map μ j
  have hfu : Integrable (fun q => f (U q)) (M.prod (μ j)) := by
    apply (integrable_map_measure (hf.aestronglyMeasurable) hU.aemeasurable).mp
    rw [hmapU]; exact hfi.smul_measure (by finiteness)
  let H : (I → ℝ) → ℝ := fun x => ∫ t, f (Function.update x j t) ∂μ j
  have hH : StronglyMeasurable H := (hf.comp_measurable hU).integral_prod_right'
  have hiH : Integrable H M := hfu.integral_prod_left
  let T : ((I → ℝ) × (I → ℝ)) → (I → ℝ) :=
    fun q i => if p i then q.2 i else q.1 i
  have hT : Measurable T := by
    apply measurable_pi_lambda; intro i; dsimp [T]; split_ifs <;> fun_prop
  have hmapT : (M.prod M).map T = (M Set.univ) • M := hybrid_map μ p
  have hHT : Integrable (fun q => H (T q)) (M.prod M) := by
    apply (integrable_map_measure hH.aestronglyMeasurable hT.aemeasurable).mp
    rw [hmapT]; exact hiH.smul_measure (by finiteness)
  change ∫ x, ∫ y, H (T (x,y)) ∂M ∂M = _
  rw [← integral_prod _ hHT, ← integral_map hT.aemeasurable hH.aestronglyMeasurable,
    hmapT, integral_smul_measure]
  change (M Set.univ).toReal * (∫ x, ∫ t, f (U (x,t)) ∂μ j ∂M) = _
  rw [← integral_prod _ hfu, ← integral_map hU.aemeasurable hf.aestronglyMeasurable,
    hmapU, integral_smul_measure]
  simp [M, smul_eq_mul, mul_assoc]

private theorem box_integral_pi (n : ℕ) (l : Fin n → ℝ) (h : ℝ)
    (f : Space n → ℝ) :
    ∫ x in box n l h, f x = ∫ x, f ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
      ∂Measure.pi (fun i => volume.restrict (Set.Ico (l i) (l i + h))) := by
  let C := Set.univ.pi (fun i : Fin n => Set.Ico (l i) (l i + h))
  have hp := (PiLp.volume_preserving_ofLp (Fin n)).restrict_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ico) : MeasurableSet C)
  have hc : (WithLp.ofLp : Space n → Fin n → ℝ) ⁻¹' C = box n l h := by
    ext x; simp [C, box]
  rw [hc] at hp
  have hp' : MeasurePreserving (WithLp.ofLp : Space n → Fin n → ℝ)
      (volume.restrict (box n l h))
      (Measure.pi (fun i => volume.restrict (Set.Ico (l i) (l i + h)))) := by
    convert hp using 1
    exact (Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) _).symm
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have ht := hp'.integral_comp e.measurableEmbedding (fun x => f (e.symm x))
  rw [show (fun x : Space n => f (e.symm (WithLp.ofLp x))) = f by
    funext x; exact congrArg f (e.symm_apply_apply x)] at ht
  exact ht

private theorem axis_mix_eq (n : ℕ) (j : Fin n) (x y : Fin n → ℝ) (t : ℝ) :
    axis (mix ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm y) j.val) j t =
    (EuclideanSpace.equiv (Fin n) ℝ).symm
      (Function.update (fun i => if i.val < j.val then y i else x i) j t) := by
  ext i
  simp [axis, mix, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    Function.update]
  split_ifs <;> simp_all

theorem box_hybrid_line_integral (n : ℕ) (l : Fin n → ℝ) (h : ℝ) (hh : 0 < h)
    (j : Fin n) (g : Space n → ℝ) (hg : Continuous g) :
    ∫ x in box n l h, ∫ y in box n l h,
      ∫ t in Set.Icc (l j) (l j + h), g (axis (mix x y j.val) j t) =
      h * (volume (box n l h)).toReal * ∫ z in box n l h, g z := by
  classical
  let μ : Fin n → Measure ℝ := fun i => volume.restrict (Set.Ico (l i) (l i + h))
  haveI (i : Fin n) : IsFiniteMeasure (μ i) := by
    dsimp [μ]; infer_instance
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  let f : (Fin n → ℝ) → ℝ := fun x => g (e.symm x)
  have hf : Continuous f := hg.comp e.symm.continuous
  have hfi : Integrable f (Measure.pi μ) := by
    rw [← Measure.restrict_pi_pi]
    apply IntegrableOn.mono_set
      (hf.continuousOn.integrableOn_compact (isCompact_univ_pi (fun _ => isCompact_Icc)))
    intro x hx i _
    exact ⟨(hx i trivial).1, (hx i trivial).2.le⟩
  have hv : (Measure.pi μ Set.univ).toReal = (volume (box n l h)).toReal := by
    have hp := (PiLp.volume_preserving_ofLp (Fin n)).restrict_preimage
      (MeasurableSet.univ_pi (fun _ => measurableSet_Ico) :
        MeasurableSet (Set.univ.pi (fun i : Fin n => Set.Ico (l i) (l i + h))))
    have hc : (WithLp.ofLp : Space n → Fin n → ℝ) ⁻¹'
        Set.univ.pi (fun i : Fin n => Set.Ico (l i) (l i + h)) = box n l h := by
      ext x; simp [box]
    have ht := hp.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
    simp only [Set.preimage_univ, Measure.restrict_apply_univ] at ht
    rw [hc] at ht
    change (Measure.pi μ Set.univ).toReal = _
    rw [← Measure.restrict_pi_pi, Measure.restrict_apply_univ]
    exact congrArg ENNReal.toReal ht.symm
  have hmj : (μ j Set.univ).toReal = h := by
    simp [μ, Real.volume_Ico, hh.le]
  simp_rw [integral_Icc_eq_integral_Ico]
  rw [box_integral_pi]
  simp_rw [box_integral_pi, axis_mix_eq]
  change (∫ x, ∫ y, ∫ t, f (Function.update
    (fun i => if i.val < j.val then y i else x i) j t) ∂μ j ∂Measure.pi μ ∂Measure.pi μ) = _
  rw [hybrid_integral μ (fun i => i.val < j.val) j f hf.stronglyMeasurable hfi,
    hmj, hv]
  change _ = h * (volume (box n l h)).toReal * ∫ z, f z ∂Measure.pi μ
  ring

end DedekindZetaZeroFree.KPCubeAverageError

end

section
set_option maxHeartbeats 1000000

namespace DedekindZetaZeroFree.KPCubeAverageError

open MeasureTheory

 def closedBox (n : ℕ) (l : Fin n → ℝ) (h : ℝ) : Set (Space n) :=
  {x | ∀ j, l j ≤ x j ∧ x j ≤ l j + h}

private theorem closedBox_compact (n : ℕ) (l : Fin n → ℝ) (h : ℝ) :
    IsCompact (closedBox n l h) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hc : IsCompact {x : Fin n → ℝ | ∀ j, x j ∈ Set.Icc (l j) (l j + h)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  convert hc.image e.symm.continuous using 1
  ext x
  constructor
  · intro hx
    exact ⟨e x, hx, e.symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

private theorem box_meas (n : ℕ) (l : Fin n → ℝ) (h : ℝ) :
    MeasurableSet (box n l h) := by
  have hc := fun j : Fin n => (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).measurable
  simpa only [box, Set.setOf_forall, Set.setOf_and] using
    MeasurableSet.iInter (fun j =>
      (measurableSet_le measurable_const (hc j)).inter
        (measurableSet_lt (hc j) measurable_const))

private theorem box_subset_closed (n : ℕ) (l : Fin n → ℝ) (h : ℝ) :
    box n l h ⊆ closedBox n l h := fun _ hx j => ⟨(hx j).1, (hx j).2.le⟩

private theorem box_ae_closed (n : ℕ) (l : Fin n → ℝ) (h : ℝ) :
    box n l h =ᵐ[volume] closedBox n l h := by
  have he := (PiLp.volume_preserving_ofLp (Fin n)).quasiMeasurePreserving.ae
    (Measure.univ_pi_Ico_ae_eq_Icc (f := l) (g := fun j => l j + h))
  filter_upwards [he] with x hx
  simpa only [box, closedBox, Set.mem_pi, Set.mem_univ, forall_const,
    Set.mem_Ico, Set.mem_Icc, Pi.le_def, Set.mem_setOf_eq, forall_and] using hx

private theorem box_integrable {n : ℕ} {l : Fin n → ℝ} {h : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space n → E} (hg : Continuous g) : IntegrableOn g (box n l h) :=
  (hg.continuousOn.integrableOn_compact (closedBox_compact n l h)).mono_set
    (box_subset_closed n l h)

private theorem box_param_cont {n : ℕ} {l : Fin n → ℝ} {h : ℝ}
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {g : X → Space n → ℝ} (hg : Continuous (Function.uncurry g)) :
    Continuous (fun x => ∫ y in box n l h, g x y) := by
  have he : (fun x => ∫ y in box n l h, g x y) =
      (fun x => ∫ y in closedBox n l h, g x y) := by
    funext x
    exact setIntegral_congr_set (box_ae_closed n l h)
  rw [he]
  exact continuous_parametric_integral_of_continuous hg (closedBox_compact n l h)

private theorem box_volume (n : ℕ) (l : Fin n → ℝ) (h : ℝ) (hh : 0 < h) :
    volume (box n l h) = ENNReal.ofReal (h ^ n) := by
  have hset : box n l h = WithLp.ofLp ⁻¹'
      (Set.univ.pi (fun j : Fin n => Set.Ico (l j) (l j + h))) := by
    ext x
    simp [box]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    ((MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet),
    Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow hh.le]

private theorem mix_continuous (n k : ℕ) :
    Continuous (fun p : Space n × Space n => mix p.1 p.2 k) := by
  unfold mix
  apply (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
  apply continuous_pi
  intro j
  split_ifs
  · exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_snd
  · exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_fst

private theorem line_continuous {n : ℕ} (j : Fin n) :
    Continuous (fun p : (Space n × Space n) × ℝ => axis (mix p.1.1 p.1.2 j.val) j p.2) := by
  have hm : Continuous (fun p : (Space n × Space n) × ℝ => mix p.1.1 p.1.2 j.val) :=
    (mix_continuous n j.val).comp continuous_fst
  unfold axis
  exact hm.add ((continuous_snd.sub
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp hm)).smul continuous_const)

private theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem integral_sq_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ (μ Set.univ).toReal * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let e : Lp ℂ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1
  have he : ‖e‖ ^ 2 = (μ Set.univ).toReal := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcoe := (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := measure_ne_top μ _) (c := (1 : ℂ)))
    simp only [Set.indicator_univ, Pi.one_apply] at hcoe
    calc
      (∫ x, inner ℝ (e x) (e x) ∂μ) = ∫ x, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hcoe] with x hx
        change inner ℝ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) x)
          (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℂ) x) = 1
        rw [hx]
        norm_num [real_inner_self_eq_norm_sq]
      _ = _ := by simp [Measure.real]
  have hi : inner ℂ e (hf.toLp f) = ∫ x, f x ∂μ := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ _),
      Measure.restrict_univ]
    exact integral_congr_ae hf.coeFn_toLp
  calc
    ‖∫ x, f x ∂μ‖ ^ 2 = ‖inner ℂ e (hf.toLp f)‖ ^ 2 := by rw [hi]
    _ ≤ (‖e‖ * ‖hf.toLp f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm e _ ) 2
    _ = (μ Set.univ).toReal * ∫ x, ‖f x‖ ^ 2 ∂μ := by
      rw [mul_pow, he, norm_toLp_sq hf]

theorem box_variance_bound_of_pair_bound (n : ℕ) (l : Fin n → ℝ) (h : ℝ)
    (hh : 0 < h) (f : Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hpair : ∀ x ∈ box n l h, ∀ y ∈ box n l h,
      ‖f x - f y‖ ^ 2 ≤ (n : ℝ) * h *
        ∑ j : Fin n, ∫ t in Set.Icc (l j) (l j + h),
          ‖fderiv ℝ f (axis (mix x y j.val) j t)
            (EuclideanSpace.basisFun (Fin n) ℝ j)‖ ^ 2) :
    ∫ x in box n l h,
      ‖f x - ((volume (box n l h)).toReal : ℂ)⁻¹ *
        (∫ y in box n l h, f y)‖ ^ 2 ≤
      (n : ℝ) * h ^ 2 * ∫ x in box n l h,
        ∑ j : Fin n, ‖fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ j)‖ ^ 2 := by
  classical
  let B := box n l h
  let μ := volume.restrict B
  let v := (volume B).toReal
  have hv : 0 < v := by
    dsimp [v, B]
    rw [box_volume n l h hh, ENNReal.toReal_ofReal (by positivity)]
    positivity
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    dsimp [B]
    rw [box_volume n l h hh]
    exact ENNReal.ofReal_ne_top)
  have hμ : (μ Set.univ).toReal = v := by simp [μ, v]
  let c : ℂ := (v : ℂ)⁻¹ * ∫ y, f y ∂μ
  let G : Fin n → Space n → ℝ := fun j x =>
    ‖fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ j)‖ ^ 2
  have hG : ∀ j, Continuous (G j) := fun j =>
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2
  let L : Fin n → Space n × Space n → ℝ := fun j p =>
    ∫ t in Set.Icc (l j) (l j + h), G j (axis (mix p.1 p.2 j.val) j t)
  have hL : ∀ j, Continuous (L j) := by
    intro j
    exact continuous_parametric_integral_of_continuous
      (f := fun (p : Space n × Space n) (t : ℝ) => G j (axis (mix p.1 p.2 j.val) j t))
      ((hG j).comp (line_continuous j)) isCompact_Icc
  have hS : Continuous (fun p : Space n × Space n => ∑ j, L j p) :=
    continuous_finsetSum _ (fun j _ => hL j)
  have hA : Continuous (fun x => ∫ y in B, ∑ j, L j (x, y)) :=
    box_param_cont hS
  have hif : Integrable f μ := box_integrable hf.continuous
  have hdev : Integrable (fun x => ‖f x - c‖ ^ 2) μ :=
    box_integrable ((hf.continuous.sub continuous_const).norm.pow 2)
  have hpoint : ∀ x ∈ B,
      v * ‖f x - c‖ ^ 2 ≤ (n : ℝ) * h * ∫ y, ∑ j, L j (x, y) ∂μ := by
    intro x hx
    have hgc : Continuous (fun y => f x - f y) := continuous_const.sub hf.continuous
    have hg : MemLp (fun y => f x - f y) 2 μ :=
      (memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).2
        (box_integrable (hgc.norm.pow 2))
    have hid : ∫ y, f x - f y ∂μ = v • (f x - c) := by
      rw [integral_sub (integrable_const _) hif, integral_const]
      change (μ Set.univ).toReal • f x - ∫ y, f y ∂μ = v • (f x - c)
      rw [hμ]
      dsimp only [c]
      simp only [Complex.real_smul, smul_eq_mul, mul_sub]
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hv.ne'), one_mul]
    have hb := integral_sq_bound hg
    rw [hid, hμ, norm_smul, Real.norm_of_nonneg hv.le, mul_pow] at hb
    have hib : ∫ y, ‖f x - f y‖ ^ 2 ∂μ ≤
        (n : ℝ) * h * ∫ y, ∑ j, L j (x, y) ∂μ := by
      rw [← integral_const_mul]
      apply integral_mono_ae (hg.integrable_norm_pow (by norm_num))
        ((box_integrable (hS.comp (continuous_const.prodMk continuous_id))).const_mul _)
      filter_upwards [ae_restrict_mem (box_meas n l h)] with y hy
      exact hpair x hx y hy
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hib hv.le)
    apply (mul_le_mul_iff_right₀ hv).mp
    convert hb' using 1 <;> ring
  have hbound : v * (∫ x, ‖f x - c‖ ^ 2 ∂μ) ≤
      (n : ℝ) * h * ∫ x, ∫ y, ∑ j, L j (x, y) ∂μ ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae (hdev.const_mul _) ((box_integrable hA).const_mul _)
    filter_upwards [ae_restrict_mem (box_meas n l h)] with x hx
    exact hpoint x hx
  have hdouble : (∫ x, ∫ y, ∑ j, L j (x, y) ∂μ ∂μ) =
      h * v * ∫ x, ∑ j, G j x ∂μ := by
    have inner : ∀ x, (∫ y, ∑ j, L j (x, y) ∂μ) =
        ∑ j, ∫ y, L j (x, y) ∂μ := by
      intro x
      exact integral_finsetSum _ (fun j _ =>
        box_integrable ((hL j).comp (continuous_const.prodMk continuous_id)))
    simp_rw [inner]
    rw [integral_finsetSum _ (fun j _ => box_integrable
      (box_param_cont (hL j)))]
    have hj : ∀ j, (∫ x, ∫ y, L j (x, y) ∂μ ∂μ) =
        h * v * ∫ x, G j x ∂μ := by
      intro j
      exact box_hybrid_line_integral n l h hh j (G j) (hG j)
    change (∑ j : Fin n, ∫ x, ∫ y, L j (x, y) ∂μ ∂μ) = _
    simp_rw [hj]
    rw [← Finset.mul_sum, integral_finsetSum _ (fun j _ => box_integrable (hG j))]
  rw [hdouble] at hbound
  change (∫ x, ‖f x - c‖ ^ 2 ∂μ) ≤ (n : ℝ) * h ^ 2 * ∫ x, ∑ j, G j x ∂μ
  apply (mul_le_mul_iff_right₀ hv).mp
  convert hbound using 1 <;> ring

end DedekindZetaZeroFree.KPCubeAverageError

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.HolomorphicFamilies.SolutionJetContinuity
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

open MeasureTheory KPContLocalNorm

theorem finite_jet_bound_of_sobolev_representative {n : ℕ}
    (A C : LocalBall n) (hAC : KPContLocalCubeEmbedding.closedCarrier A ⊆ C.carrier)
    (m : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (w : IntegerSobolev C (m + n)) (g : Space n → ℂ),
      ContDiffOn ℝ (⊤ : ℕ∞) g C.carrier →
      (g =ᵐ[volume.restrict C.carrier]
        (fun x => w.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n (m + n)) x)) →
      ∀ α : MultiIndex n m, ∀ x ∈ KPContLocalCubeEmbedding.closedCarrier A,
        ‖coordinateDerivative α g x‖ ≤ E * w.sobolevNorm := by
  obtain ⟨E, hE, hbound⟩ :=
    KPLocalCubeSobolevJets.finite_order_representative_interior_jet_bound A C hAC m
  refine ⟨E, hE, ?_⟩
  intro w g hg hgw α x hx
  obtain ⟨j, hj, hjbound⟩ := hbound w g (hg.of_le (by simp)) hgw
  letI : CompactSpace (KPContLocalCubeEmbedding.closedCarrier A) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall A.center A.radius)
  rw [← hj α ⟨x, hx⟩]
  exact (ContinuousMap.norm_coe_le_norm (j α) ⟨x, hx⟩).trans
    ((norm_le_pi_norm j α).trans hjbound)

theorem hilbert_difference_small {H : Type*} [NormedAddCommGroup H]
    (O : Set ℂ) (v : ℂ → H) (hv : ContinuousOn v O)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ O, dist z z₀ < δ → ‖v z - v z₀‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (hv z₀ hz₀) ε hε
  exact ⟨δ, hδ, fun z hz hdist => by simpa [dist_eq_norm] using h hz hdist⟩

theorem smooth_holomorphic_jet_continuous {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (h : ℂ → Space n → ℂ)
    (hh : Raw.SmoothCompactOpenHolomorphicOn B h O) :
    Raw.JetContinuousOn B h O := by
  classical
  intro z₀ hz₀ K hK hKB m ε hε
  obtain ⟨ρ, hρ, hρO, coeff, hc⟩ := hh z₀ hz₀
  let r := ρ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : r < ρ := by dsimp [r]; linarith
  obtain ⟨N, hN⟩ := hc.2.2 K hK hKB m r hr.le hrρ (ε / 3) (by positivity)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : ℕ → CompactJets K m := fun q =>
    KPLocalCubeSobolevJets.finiteCompactJet B K hKB (coeff q)
      ((hc.1 q).of_le (by simp))
  let J : ℂ → CompactJets K m := fun z =>
    ∑ q ∈ Finset.range N, (z - z₀) ^ q • j q
  have hJ : Continuous J := by
    dsimp [J]
    fun_prop
  obtain ⟨δ, hδ, hδJ⟩ := Metric.continuousAt_iff.mp hJ.continuousAt
    (ε / 3) (by positivity)
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  intro z hz hdist α x
  have hzr : z ∈ Metric.closedBall z₀ r := by
    exact (Metric.mem_closedBall).mpr ((hdist.trans_le (min_le_right _ _)).le)
  have hzρ : z ∈ Metric.ball z₀ ρ :=
    Metric.closedBall_subset_ball hrρ hzr
  have hz₀r : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
  have hz₀ρ : z₀ ∈ Metric.ball z₀ ρ := Metric.mem_ball_self hρ
  have hrem : ∀ t ∈ Metric.closedBall z₀ r,
      ‖J t α x - coordinateDerivative α (h t) x‖ < ε / 3 := by
    intro t ht
    have htρ := Metric.closedBall_subset_ball hrρ ht
    have he := coordinate_derivative_taylor_remainder B coeff hc.1 (h t)
      (hc.2.1 t htρ) (t - z₀) N α (hKB x.property)
    have hb := hN N le_rfl t ht α x
    rw [he] at hb
    have hval : J t α x = ∑ q ∈ Finset.range N,
        (t - z₀) ^ q * coordinateDerivative α (coeff q) x := by
      simp only [J, Finset.sum_apply, ContinuousMap.sum_apply,
        Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rfl
    rw [hval]
    exact hb
  have hmid : ‖J z α x - J z₀ α x‖ < ε / 3 := by
    have hb := hδJ (hdist.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hb
    exact lt_of_le_of_lt
      ((ContinuousMap.norm_coe_le_norm ((J z - J z₀) α) x).trans
        (norm_le_pi_norm (J z - J z₀) α)) hb
  rw [show coordinateDerivative α (fun y => h z y - h z₀ y) x =
      coordinateDerivative α (h z) x - coordinateDerivative α (h z₀) x from
    finite_coordinate_derivative_sub B (hc.2.1 z hzρ) (hc.2.1 z₀ hz₀ρ)
      α.directions (hKB x.property)]
  have hleft : ‖coordinateDerivative α (h z) x - J z α x‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact hrem z hzr
  have hright := hrem z₀ hz₀r
  calc
    _ = ‖(coordinateDerivative α (h z) x - J z α x) +
        (J z α x - J z₀ α x) + (J z₀ α x - coordinateDerivative α (h z₀) x)‖ := by
      congr 1; ring
    _ ≤ ‖coordinateDerivative α (h z) x - J z α x‖ +
        ‖J z α x - J z₀ α x‖ + ‖J z₀ α x - coordinateDerivative α (h z₀) x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith
 def iteratedDerivativeTest {n : ℕ} {B : LocalBall n}
    (l : List (Fin n)) (φ : TestFunction B.toOpens ℂ ⊤) :
    TestFunction B.toOpens ℂ ⊤ :=
  match l with
  | [] => φ
  | i :: l => TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)
      (iteratedDerivativeTest l φ)

private theorem iteratedDerivativeTest_apply {n : ℕ} {B : LocalBall n}
    (l : List (Fin n)) (φ : TestFunction B.toOpens ℂ ⊤) :
    (fun x => iteratedDerivativeTest l φ x) = coordinateDerivativeList l (fun x => φ x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [iteratedDerivativeTest, coordinateDerivativeList]
    rw [TestFunction.lineDerivCLM_eq_fderivCLM]
    rw [TestFunction.fderivCLM_apply_of_le _ (by simp)]
    change fderiv ℝ (fun y => iteratedDerivativeTest l φ y) x _ = _
    rw [ih]

private theorem lp_mul_test_integrable {n : ℕ} {B : LocalBall n}
    (u : BallL2 B) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => u x * φ x) (volume.restrict B.carrier) :=
  (Lp.memLp u).integrable_mul
    (φ.continuous.memLp_of_hasCompactSupport (p := 2) φ.hasCompactSupport)

private theorem lp_mul_derivative_test_integrable {n k : ℕ} {B : LocalBall n}
    (u : BallL2 B) (α : MultiIndex n k) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => u x * coordinateDerivative α (fun x => φ x) x)
      (volume.restrict B.carrier) := by
  simpa only [iteratedDerivativeTest_apply, coordinateDerivative] using
    lp_mul_test_integrable u (iteratedDerivativeTest α.directions φ)

theorem weak_derivative_sub {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (u₁ u₂ d₁ d₂ : BallL2 B)
    (h₁ : IsWeakDerivative B α u₁ d₁) (h₂ : IsWeakDerivative B α u₂ d₂) :
    IsWeakDerivative B α (u₁ - u₂) (d₁ - d₂) := by
  intro φ
  have hleft : (∫ x in B.carrier, (u₁ - u₂) x *
      coordinateDerivative α (fun y => φ y) x) =
      (∫ x in B.carrier, u₁ x * coordinateDerivative α (fun y => φ y) x) -
      (∫ x in B.carrier, u₂ x * coordinateDerivative α (fun y => φ y) x) := by
    rw [← integral_sub (lp_mul_derivative_test_integrable u₁ α φ)
      (lp_mul_derivative_test_integrable u₂ α φ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u₁ u₂] with x hx
    simp only [hx, Pi.sub_apply, sub_mul]
  have hright : (∫ x in B.carrier, (d₁ - d₂) x * φ x) =
      (∫ x in B.carrier, d₁ x * φ x) - (∫ x in B.carrier, d₂ x * φ x) := by
    rw [← integral_sub (lp_mul_test_integrable d₁ φ) (lp_mul_test_integrable d₂ φ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub d₁ d₂] with x hx
    simp only [hx, Pi.sub_apply, sub_mul]
  change _ = (-1 : ℂ) ^ α.degree * _
  rw [hleft, hright, h₁ φ, h₂ φ, mul_sub]

def subtractSobolev {n k : ℕ} {B : LocalBall n}
    (u v : IntegerSobolev B k) : IntegerSobolev B k where
  derivatives α := u.derivatives α - v.derivatives α
  weak_derivatives α := weak_derivative_sub B α _ _ _ _
    (u.weak_derivatives α) (v.weak_derivatives α)

theorem weak_derivative_smul {n k : ℕ} (B : LocalBall n) (α : MultiIndex n k)
    (c : ℂ) (u d : BallL2 B) (h : IsWeakDerivative B α u d) :
    IsWeakDerivative B α (c • u) (c • d) := by
  intro φ
  have hleft : (∫ x in B.carrier, (c • u) x *
      coordinateDerivative α (fun y => φ y) x) =
      c * (∫ x in B.carrier, u x * coordinateDerivative α (fun y => φ y) x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hright : (∫ x in B.carrier, (c • d) x * φ x) =
      c * (∫ x in B.carrier, d x * φ x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c d] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  change _ = (-1 : ℂ) ^ α.degree * _
  rw [hleft, hright, h φ]
  ring

def scaleSobolev {n k : ℕ} {B : LocalBall n}
    (c : ℂ) (u : IntegerSobolev B k) : IntegerSobolev B k where
  derivatives α := c • u.derivatives α
  weak_derivatives α := weak_derivative_smul B α c _ _ (u.weak_derivatives α)

theorem scaleSobolev_norm {n k : ℕ} {B : LocalBall n}
    (c : ℂ) (u : IntegerSobolev B k) :
    (scaleSobolev c u).sobolevNorm = ‖c‖ * u.sobolevNorm := by
  unfold IntegerSobolev.sobolevNorm IntegerSobolev.normSq
  simp only [scaleSobolev, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_norm]

theorem subtractSobolev_norm_le {n k : ℕ} {B : LocalBall n}
    (u v : IntegerSobolev B k) :
    (subtractSobolev u v).sobolevNorm ≤ 2 * (u.sobolevNorm + v.sobolevNorm) := by
  have hu : 0 ≤ u.sobolevNorm := Real.sqrt_nonneg _
  have hv : 0 ≤ v.sobolevNorm := Real.sqrt_nonneg _
  have hsq : (subtractSobolev u v).sobolevNorm ^ 2 ≤
      2 * (u.sobolevNorm ^ 2 + v.sobolevNorm ^ 2) := by
    rw [IntegerSobolev.sobolevNorm_sq, IntegerSobolev.sobolevNorm_sq,
      IntegerSobolev.sobolevNorm_sq]
    unfold IntegerSobolev.normSq
    simp only [subtractSobolev]
    calc
      _ ≤ ∑ α : MultiIndex n k, 2 * (‖u.derivatives α‖ ^ 2 + ‖v.derivatives α‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro α _
        have h := norm_sub_le (u.derivatives α) (v.derivatives α)
        have hnn := norm_nonneg (u.derivatives α - v.derivatives α)
        nlinarith [norm_nonneg (u.derivatives α), norm_nonneg (v.derivatives α),
          sq_nonneg (‖u.derivatives α‖ - ‖v.derivatives α‖)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hnn : 0 ≤ (subtractSobolev u v).sobolevNorm := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hu hv]

theorem subtractSobolev_represents {n k : ℕ} {B : LocalBall n}
    (u v : IntegerSobolev B k) (f g : Space n → ℂ)
    (hu : (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] f)
    (hv : (fun x => v.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] g) :
    (fun x => (subtractSobolev u v).derivatives
      (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] (fun x => f x - g x) := by
  filter_upwards [hu, hv, Lp.coeFn_sub
    (u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k))
    (v.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k))] with x hx hy hsub
  change (u.derivatives _ - v.derivatives _) x = _
  simpa only [Pi.sub_apply, hx, hy] using hsub

theorem scaleSobolev_represents {n k : ℕ} {B : LocalBall n}
    (c : ℂ) (u : IntegerSobolev B k) (f : Space n → ℂ)
    (hu : (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] f) :
    (fun x => (scaleSobolev c u).derivatives
      (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] (fun x => c * f x) := by
  filter_upwards [hu, Lp.coeFn_smul c
    (u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k))] with x hx hsmul
  change (c • u.derivatives _) x = _
  simpa only [Pi.smul_apply, smul_eq_mul, hx] using hsmul

def addSobolev {n k : ℕ} {B : LocalBall n}
    (u v : IntegerSobolev B k) : IntegerSobolev B k :=
  subtractSobolev u (scaleSobolev (-1) v)

theorem addSobolev_norm_le {n k : ℕ} {B : LocalBall n}
    (u v : IntegerSobolev B k) :
    (addSobolev u v).sobolevNorm ≤ 2 * (u.sobolevNorm + v.sobolevNorm) := by
  simpa only [addSobolev, scaleSobolev_norm, norm_neg, norm_one, one_mul] using
    subtractSobolev_norm_le u (scaleSobolev (-1) v)

theorem addSobolev_represents {n k : ℕ} {B : LocalBall n}
    (u v : IntegerSobolev B k) (f g : Space n → ℂ)
    (hu : (fun x => u.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] f)
    (hv : (fun x => v.derivatives (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] g) :
    (fun x => (addSobolev u v).derivatives
      (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
      =ᵐ[volume.restrict B.carrier] (fun x => f x + g x) := by
  change (fun x => (subtractSobolev u (scaleSobolev (-1) v)).derivatives
      (⟨fun _ => 0, by simp⟩ : MultiIndex n k) x)
    =ᵐ[volume.restrict B.carrier] (fun x => f x + g x)
  simpa only [neg_one_mul, sub_neg_eq_add] using
    subtractSobolev_represents u (scaleSobolev (-1) v) f (fun x => (-1 : ℂ) * g x)
      hu (scaleSobolev_represents (-1) v g hv)

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.HolomorphicFamilies.SmoothHolomorphyFromInteriorEstimates
section







noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

open MeasureTheory KPContLocalNorm

theorem common_disks_imply_smooth_holomorphic {n : ℕ} (B : LocalBall n)
    (O : Set ℂ) (hO : IsOpen O) (f : ℂ → Space n → ℂ)
    (hseries : ∀ z₀ : ℂ, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall z₀ ρ ⊆ O →
      ∃ coeff : ℕ → Space n → ℂ, Raw.SmoothPowerSeriesOn B z₀ ρ coeff f) :
    Raw.SmoothCompactOpenHolomorphicOn B f O := by
  intro z₀ hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO z₀ hz₀
  have hhalf : 0 < ε / 2 := by positivity
  have hclosed : Metric.closedBall z₀ (ε / 2) ⊆ O :=
    (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball
  exact ⟨ε / 2, hhalf, Metric.ball_subset_closedBall.trans hclosed,
    hseries z₀ (ε / 2) hhalf hclosed⟩

theorem holomorphy_of_jet_continuity {n : ℕ} (B : LocalBall n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] BallL2 B)
    (O : Set ℂ) (hO : IsOpen O) (v : ℂ → H) (hv : DifferentiableOn ℂ v O)
    (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) B.carrier ∧
      (f z =ᵐ[volume.restrict B.carrier] (fun x => R (v z) x)))
    (hjets : Raw.JetContinuousOn B f O) :
    Raw.SmoothCompactOpenHolomorphicOn B f O ∧
    (∀ z₀ : ℂ, ∀ ρ : ℝ, 0 < ρ → Metric.closedBall z₀ ρ ⊆ O →
      ∃ coeff : ℕ → Space n → ℂ,
        (∀ j : ℕ,
          (coeff j =ᵐ[volume.restrict B.carrier]
            (fun x => R ((cauchyPowerSeries v z₀ ρ j) (fun _ => (1 : ℂ))) x)) ∧
          (∀ g : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g B.carrier →
            (g =ᵐ[volume.restrict B.carrier]
              (fun x => R ((cauchyPowerSeries v z₀ ρ j) (fun _ => (1 : ℂ))) x)) →
            Set.EqOn g (coeff j) B.carrier)) ∧
        Raw.SmoothPowerSeriesOn B z₀ ρ coeff f) := by
  have hseries := cauchy_coefficients_of_jet_continuity B R O v hv f hf hjets
  refine ⟨common_disks_imply_smooth_holomorphic B O hO f ?_, hseries⟩
  intro z₀ ρ hρ hclosed
  obtain ⟨coeff, _, hc⟩ := hseries z₀ ρ hρ hclosed
  exact ⟨coeff, hc⟩

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade.CauchyAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticEquations.InteriorEstimates.SolutionDifferenceJetBounds
section







noncomputable section
namespace DedekindZetaZeroFree.KPContSmoothPromotion.LocalSolutionEstimates.LocalFamily
open MeasureTheory KPContLocalNorm KPContLocalOrbifold
open KPContLocalEnergy
open KPContLocalHolomorphyUpgrade.CauchyAssembly

private lemma pair_integrable {n : ℕ} {B : LocalBall n}
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (q : BallL2 B) (φ : TestFunction B.toOpens ℂ ⊤) :
    Integrable (fun x => a x * q x * star (φ x)) (volume.restrict B.carrier) :=
  WeakJets.Raw.jet_localTest_integrable ha (WeakJets.Raw.conjugateTest φ) q

private lemma pair_sub {n : ℕ} {B : LocalBall n}
    {a : Space n → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a B.carrier)
    (q r : BallL2 B) (φ : TestFunction B.toOpens ℂ ⊤) :
    (∫ x in B.carrier, a x * (q-r) x * star (φ x)) =
      (∫ x in B.carrier, a x * q x * star (φ x)) -
      (∫ x in B.carrier, a x * r x * star (φ x)) := by
  rw [← integral_sub (pair_integrable ha q φ) (pair_integrable ha r φ)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub q r] with x hx
  simp only [hx, Pi.sub_apply, mul_sub, sub_mul]

private lemma difference_equation {n k : ℕ} {B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (D : Coefficients B cρ Cρ κ Λ) (a₁ a₀ : ℂ)
    (u₁ u₀ : IntegerSobolev B 1) (g₁ g₀ : BallL2 B)
    (h₁ : WeakEquation D a₁ u₁ g₁) (h₀ : WeakEquation D a₀ u₀ g₀)
    (w : IntegerSobolev B k)
    (hw : Represents w (fun x => g₁ x - g₀ x + (a₁-a₀) * value u₁ x)) :
    WeakEquation D a₀ (subtractSobolev u₁ u₀) (value w) := by
  classical
  intro φ
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (D.density x : ℂ)) B.carrier :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn D.density_smooth
  have hρa (i j : Fin n) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (D.density x : ℂ) * (D.matrix x i j : ℂ)) B.carrier :=
    hρ.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (D.matrix_smooth i j))
  let E := fun u : IntegerSobolev B 1 => fun x => (D.density x : ℂ) *
    ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
      star (coordinateDerivativeList [i] (fun y => φ y) x)
  have hE (u : IntegerSobolev B 1) : Integrable (E u) (volume.restrict B.carrier) := by
    have hterm (i j : Fin n) : Integrable (fun x =>
        (D.density x : ℂ) * (D.matrix x i j : ℂ) * gradient u j x *
          star (coordinateDerivativeList [i] (fun y => φ y) x))
        (volume.restrict B.carrier) := by
      exact pair_integrable (hρa i j) (gradient u j)
        (WeakJets.Raw.coordinateDerivativeTest (firstIndex i) φ) |>.congr
        (Filter.Eventually.of_forall (fun x => by
          change (D.density x : ℂ) * (D.matrix x i j : ℂ) * gradient u j x *
            star (coordinateDerivative (firstIndex i) (fun y => φ y) x) = _
          have hd : (firstIndex i).directions = [i] :=
            KPContLocalEnergy.SobolevEnergyEstimates.firstIndex_directions i
          simp only [coordinateDerivative, hd]))
    have hh := integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hterm i j))
    simpa only [E, Finset.mul_sum, mul_assoc] using hh
  have he : (∫ x in B.carrier, E (subtractSobolev u₁ u₀) x) =
      (∫ x in B.carrier, E u₁ x) - (∫ x in B.carrier, E u₀ x) := by
    rw [← integral_sub (hE u₁) (hE u₀)]
    apply integral_congr_ae
    have hs : ∀ᵐ x ∂volume.restrict B.carrier, ∀ j,
        gradient (subtractSobolev u₁ u₀) j x = gradient u₁ j x - gradient u₀ j x := by
      apply ae_all_iff.mpr
      intro j
      exact Lp.coeFn_sub (gradient u₁ j) (gradient u₀ j)
    filter_upwards [hs] with x hx
    simp only [E, hx, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hv : value (subtractSobolev u₁ u₀) = value u₁ - value u₀ := rfl
  have hf : (∫ x in B.carrier, (D.density x : ℂ) * value w x * star (φ x)) =
      (∫ x in B.carrier, (D.density x : ℂ) * g₁ x * star (φ x)) -
      (∫ x in B.carrier, (D.density x : ℂ) * g₀ x * star (φ x)) +
      (a₁-a₀) * (∫ x in B.carrier, (D.density x : ℂ) * value u₁ x * star (φ x)) := by
    calc
      _ = ∫ x in B.carrier,
          ((D.density x : ℂ) * g₁ x * star (φ x) -
            (D.density x : ℂ) * g₀ x * star (φ x)) +
            (a₁-a₀) * ((D.density x : ℂ) * value u₁ x * star (φ x)) := by
        apply integral_congr_ae
        filter_upwards [hw] with x hx
        rw [hx]
        ring
      _ = _ := by
        change (∫ x in B.carrier,
          ((fun x => (D.density x : ℂ) * g₁ x * star (φ x)) -
            (fun x => (D.density x : ℂ) * g₀ x * star (φ x))) x +
            (a₁-a₀) * ((D.density x : ℂ) * value u₁ x * star (φ x))) = _
        rw [integral_add ((pair_integrable hρ g₁ φ).sub (pair_integrable hρ g₀ φ))
          ((pair_integrable hρ (value u₁) φ).const_mul _)]
        simp only [Pi.sub_apply]
        rw [integral_sub (pair_integrable hρ g₁ φ) (pair_integrable hρ g₀ φ),
          integral_const_mul]
  change (∫ x in B.carrier, E (subtractSobolev u₁ u₀) x) -
    a₀ * (∫ x in B.carrier, (D.density x : ℂ) * value (subtractSobolev u₁ u₀) x * star (φ x)) = _
  rw [he, hv, pair_sub hρ, hf]
  linear_combination h₁ φ - h₀ φ

theorem chart_solution_difference_jet_estimate {n : ℕ} (D : LineChart n)
    (K : Set (Space n)) (hK : IsCompact K) (hKD : K ⊆ D.outer.carrier)
    (m : ℕ) (a₀ : ℂ) :
    ∃ C : LocalBall n, Metric.closedBall C.center C.radius ⊆ D.outer.carrier ∧
      ∃ T : ℝ, 0 < T ∧
        ∀ (a₁ : ℂ) (u₁ u₀ : IntegerSobolev D.outer 1)
          (g₁ g₀ : BallL2 D.outer) (f₁ f₀ : Space n → ℂ),
          KPContLocalEnergy.WeakEquation D.coefficients a₁ u₁ g₁ →
          KPContLocalEnergy.WeakEquation D.coefficients a₀ u₀ g₀ →
          ContDiffOn ℝ (⊤ : ℕ∞) f₁ D.outer.carrier →
          ContDiffOn ℝ (⊤ : ℕ∞) f₀ D.outer.carrier →
          KPContLocalEnergy.Represents u₁ f₁ →
          KPContLocalEnergy.Represents u₀ f₀ →
          ∀ w : IntegerSobolev C (m + n),
            KPContLocalEnergy.Represents w
              (fun x => g₁ x - g₀ x + (a₁ - a₀) * f₁ x) →
            ∀ α : MultiIndex n m, ∀ x : K,
              ‖coordinateDerivative α (fun y => f₁ y - f₀ y) x‖ ≤
                T * (‖KPContLocalEnergy.value u₁ - KPContLocalEnergy.value u₀‖ +
                  w.sobolevNorm) := by
  classical
  obtain ⟨r, ⟨hr, hrR⟩, hKr⟩ :=
    exists_pos_lt_subset_ball D.outer.radius_pos hK.isClosed hKD
  let A : LocalBall n := ⟨D.outer.dimension_pos, D.outer.center, r, hr⟩
  let B : LocalBall n := ⟨D.outer.dimension_pos, D.outer.center,
    (r + D.outer.radius) / 2, by linarith [D.outer.radius_pos]⟩
  let C : LocalBall n := ⟨D.outer.dimension_pos, D.outer.center,
    (B.radius + D.outer.radius) / 2, by dsimp [B]; linarith [D.outer.radius_pos]⟩
  have hAB : Metric.closedBall A.center A.radius ⊆ B.carrier :=
    Metric.closedBall_subset_ball (by dsimp [A, B]; linarith)
  have hBCr : B.radius < C.radius := by dsimp [B, C]; linarith
  have hBC : Metric.closedBall B.center B.radius ⊆ C.carrier :=
    Metric.closedBall_subset_ball hBCr
  have hCD : Metric.closedBall C.center C.radius ⊆ D.outer.carrier :=
    Metric.closedBall_subset_ball (by dsimp [C, B]; linarith)
  have hsub : C.carrier ⊆ D.outer.carrier := Metric.ball_subset_closedBall.trans hCD
  let DR : KPContLocalEnergy.SobolevEnergyEstimates.Raw.Coefficients D.outer D.densityLower
      D.densityUpper D.ellipticityLower D.ellipticityUpper :=
    { density := D.coefficients.density
      matrix := D.coefficients.matrix
      density_smooth := D.coefficients.density_smooth
      matrix_smooth := D.coefficients.matrix_smooth
      density_bounds := D.coefficients.density_bounds
      symmetric := D.coefficients.symmetric
      ellipticity := D.coefficients.ellipticity
      upper_bound := D.coefficients.upper_bound }
  let DC : Coefficients C D.densityLower D.densityUpper
      D.ellipticityLower D.ellipticityUpper :=
    { density := D.coefficients.density
      matrix := D.coefficients.matrix
      density_smooth := D.coefficients.density_smooth.mono hsub
      matrix_smooth := fun i j => (D.coefficients.matrix_smooth i j).mono hsub
      density_bounds := fun x hx => D.coefficients.density_bounds x (hsub hx)
      symmetric := fun x hx => D.coefficients.symmetric x (hsub hx)
      ellipticity := fun x hx => D.coefficients.ellipticity x (hsub hx)
      upper_bound := fun x hx => D.coefficients.upper_bound x (hsub hx) }
  have hDC : KPContLocalRegularity.SmoothNearClosedBall DC :=
    ⟨D.outer.carrier, Metric.isOpen_ball, hCD,
      D.coefficients.density_smooth, D.coefficients.matrix_smooth⟩
  obtain ⟨L, hL, he, _⟩ := kp_cont_local_regularity_iterate_fixed_coefficients n B C
    rfl hBCr D.densityLower D.densityUpper D.ellipticityLower D.ellipticityUpper
    ‖a₀‖ D.densityLower_pos D.ellipticityLower_pos (norm_nonneg _) DC hDC (m+n)
  obtain ⟨E, hE, hjet⟩ := finite_jet_bound_of_sobolev_representative A B hAB (m+2)
  refine ⟨C, hCD, E*L, mul_pos hE hL, ?_⟩
  intro a₁ u₁ u₀ g₁ g₀ f₁ f₀ he₁ he₀ hf₁ hf₀ hu₁ hu₀ w hw α x
  have he₁R : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation DR a₁ u₁ g₁ := he₁
  have he₀R : KPContLocalEnergy.SobolevEnergyEstimates.Raw.WeakEquation DR a₀ u₀ g₀ := he₀
  obtain ⟨v₁, q₁, hv₁, hq₁, _, _, heq₁⟩ :=
    KPContLocalRegularity.SobolevIteration.restrict_weak_equation hsub DR a₁ u₁ g₁ he₁R
  obtain ⟨v₀, q₀, hv₀, hq₀, _, _, heq₀⟩ :=
    KPContLocalRegularity.SobolevIteration.restrict_weak_equation hsub DR a₀ u₀ g₀ he₀R
  have hw' : Represents w (fun y => q₁ y - q₀ y + (a₁-a₀) * value v₁ y) := by
    filter_upwards [hw, hq₁, hq₀, hv₁ (zeroIndex n 1),
      ae_restrict_of_ae_restrict_of_subset hsub hu₁] with y hwy hq₁y hq₀y hv₁y hu₁y
    change value w y = _ at hwy ⊢
    change value v₁ y = value u₁ y at hv₁y
    rw [hwy, hq₁y, hq₀y, hv₁y, hu₁y]
  have heq : WeakEquation DC a₀ (subtractSobolev v₁ v₀) (value w) :=
    difference_equation DC a₁ a₀ v₁ v₀ q₁ q₀ heq₁ heq₀ w hw'
  obtain ⟨v, hv, hb⟩ := he a₀ le_rfl (subtractSobolev v₁ v₀) w heq
  have hnorm : ‖value (subtractSobolev v₁ v₀)‖ ≤ ‖value u₁ - value u₀‖ := by
    have heqval : value (subtractSobolev v₁ v₀) =
        restrictBallL2 hsub (value u₁ - value u₀) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (value v₁) (value v₀),
        hv₁ (zeroIndex n 1), hv₀ (zeroIndex n 1),
        restrictBallL2_ae hsub (value u₁ - value u₀),
        ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub (value u₁) (value u₀))]
        with y hs h₁ h₀ hr hs'
      change value v₁ y = value u₁ y at h₁
      change value v₀ y = value u₀ y at h₀
      change (value v₁ - value v₀) y = _
      simp only [Pi.sub_apply] at hs hs'
      rw [hs, h₁, h₀, hr, hs']
    rw [heqval]
    exact norm_restrictBallL2_le hsub _
  have hBD : B.carrier ⊆ D.outer.carrier :=
    Metric.ball_subset_closedBall.trans (hBC.trans hsub)
  have hBCsub : B.carrier ⊆ C.carrier := Metric.ball_subset_closedBall.trans hBC
  have hrep : Represents v (fun y => f₁ y - f₀ y) := by
    have hs₁ : (fun y => value v₁ y) =ᵐ[volume.restrict C.carrier] f₁ := by
      filter_upwards [hv₁ (zeroIndex n 1),
        ae_restrict_of_ae_restrict_of_subset hsub hu₁] with y hvy huy
      exact hvy.trans huy
    have hs₀ : (fun y => value v₀ y) =ᵐ[volume.restrict C.carrier] f₀ := by
      filter_upwards [hv₀ (zeroIndex n 1),
        ae_restrict_of_ae_restrict_of_subset hsub hu₀] with y hvy huy
      exact hvy.trans huy
    have hs := subtractSobolev_represents v₁ v₀ f₁ f₀ hs₁ hs₀
    filter_upwards [hv, ae_restrict_of_ae_restrict_of_subset hBCsub hs] with y hvy hsy
    exact hvy.trans hsy
  have hex : ∃ v' : IntegerSobolev B (m+2+n),
      Represents v' (fun y => f₁ y-f₀ y) ∧
      v'.sobolevNorm ≤ L * (‖value u₁ - value u₀‖ + w.sobolevNorm) := by
    rw [show m+2+n = m+n+2 by omega]
    exact ⟨v, hrep, hb.trans (mul_le_mul_of_nonneg_left
      (by linarith : ‖value (subtractSobolev v₁ v₀)‖ + w.sobolevNorm ≤
        ‖value u₁ - value u₀‖ + w.sobolevNorm) hL.le)⟩
  obtain ⟨v', hv', hb'⟩ := hex
  let β : MultiIndex n (m+2) :=
    ⟨fun i => (α.val i).castLE (by omega),
      by simpa using α.property.trans (by omega : m ≤ m+2)⟩
  have hder : coordinateDerivative β (fun y => f₁ y-f₀ y) =
      coordinateDerivative α (fun y => f₁ y-f₀ y) := rfl
  rw [← hder]
  have hv'ae : (fun y => value v' y) =ᵐ[volume.restrict B.carrier]
      (fun y => f₁ y-f₀ y) := hv'
  exact (hjet v' (fun y => f₁ y-f₀ y) ((hf₁.sub hf₀).mono hBD)
    hv'ae.symm β x (Metric.ball_subset_closedBall (hKr x.property))).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb' hE.le)

end DedekindZetaZeroFree.KPContSmoothPromotion.LocalSolutionEstimates.LocalFamily

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EllipticRegularity.SolutionGraphHolomorphy
section






noncomputable section

namespace DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade

open MeasureTheory
open KPContLocalNorm KPContLocalCubeEmbedding

theorem smooth_forcing_at {n : ℕ} {B : LocalBall n} {O : Set ℂ} {h : ℂ → Space n → ℂ}
    (hh : SmoothCompactOpenHolomorphicOn B h O) {z : ℂ} (hz : z ∈ O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (h z) B.carrier := by
  obtain ⟨ρ, hρ, _, coeff, hc⟩ := hh z hz
  exact hc.2.1 z (by simp [Metric.mem_ball, hρ])

end DedekindZetaZeroFree.KPContLocalHolomorphyUpgrade

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Elliptic.WeightedSolutionJetContinuity
section







noncomputable section
namespace DedekindZetaZeroFree.KPContActualLocalSolutionFamily.CoefficientRestriction
open MeasureTheory KPContLocalNorm KPContLocalEnergy

open KPContLocalHolomorphyUpgrade.CauchyAssembly KPContLocalRegularity

private theorem forcing_jet_continuity {n : ℕ} (A : LocalBall n)
    (Ω : Set ℂ) (h : ℂ → Space n → ℂ)
    (hh : KPCutoffSource.ChartSmoothHolomorphicOn A h Ω) :
    Raw.JetContinuousOn A h Ω := by
  intro z₀ hz₀ K hK hKA m ε hε
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨j, hj, hspec⟩ := hh.2 K hK hKA m
  obtain ⟨δ, hδ, hd⟩ := hilbert_difference_small Ω j hj.continuousOn hz₀ hε
  refine ⟨δ, hδ, ?_⟩
  intro z hz hdist α x
  have hb := hd z hz hdist
  have hp := (ContinuousMap.norm_coe_le_norm ((j z - j z₀) α) x).trans
    (norm_le_pi_norm (j z - j z₀) α)
  change ‖j z α x - j z₀ α x‖ ≤ _ at hp
  rw [hspec z hz α x, hspec z₀ hz₀ α x] at hp
  rw [coordinateDerivative,
    finite_coordinate_derivative_sub A (hh.1 z hz) (hh.1 z₀ hz₀)
      α.directions (hKA x.property), ← coordinateDerivative, ← coordinateDerivative]
  exact hp.trans_lt hb

open KPContLocalOrbifold

private lemma deriv_smooth {n : ℕ} (B : LocalBall n) (u : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier) (l : List (Fin n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) B.carrier := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const

 def normFactor {n : ℕ} (C : LocalBall n) (k : ℕ) : ℝ :=
  (Fintype.card (MultiIndex n k) : ℝ) *
    (measureUnivNNReal (volume.restrict C.carrier) : ℝ) ^ (2 : ℝ)⁻¹ + 1

private lemma normFactor_pos {n : ℕ} (C : LocalBall n) (k : ℕ) :
    0 < normFactor C k := by unfold normFactor; positivity

private lemma smooth_bound {n : ℕ} (B C : LocalBall n)
    (hCB : Metric.closedBall C.center C.radius ⊆ B.carrier) (k : ℕ)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u B.carrier)
    (P : ℝ) (hP : 0 ≤ P)
    (hb : ∀ α : MultiIndex n k, ∀ x ∈ C.carrier, ‖coordinateDerivative α u x‖ ≤ P) :
    ∃ w : IntegerSobolev C k, Represents w u ∧ w.sobolevNorm ≤ normFactor C k * P := by
  classical
  have hsub : C.carrier ⊆ Metric.closedBall C.center C.radius := Metric.ball_subset_closedBall
  haveI : IsFiniteMeasure (volume.restrict C.carrier) := isFiniteMeasure_restrict.mpr
    ((lt_of_le_of_lt (measure_mono hsub)
      ((isCompact_closedBall C.center C.radius).measure_lt_top (μ := volume))).ne)
  have hL2 : ∀ α : MultiIndex n k,
      MemLp (coordinateDerivative α u) 2 (volume.restrict C.carrier) := by
    intro α
    apply MemLp.of_bound
      (((deriv_smooth B u hu α.directions).continuousOn.mono (hsub.trans hCB)).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet) P
    exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun x hx => hb α x hx)
  obtain ⟨w, hw⟩ := smooth_has_integerSobolev_data C u (hu.mono (hsub.trans hCB)) hL2
  have hd : ∀ α : MultiIndex n k, ‖w.derivatives α‖ ≤
      (measureUnivNNReal (volume.restrict C.carrier) : ℝ) ^ (2 : ℝ)⁻¹ * P := by
    intro α
    apply Lp.norm_le_of_ae_bound hP
    rw [hw α]
    filter_upwards [MemLp.coeFn_toLp (hL2 α), ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hxC
    rw [hx]
    exact hb α x hxC
  refine ⟨w, ?_, ?_⟩
  · unfold Represents value
    rw [hw]
    have he : coordinateDerivative (zeroIndex n k) u = u :=
      KPContLocalEnergy.SobolevEnergyEstimates.coordinateDerivative_zeroIndex u
    filter_upwards [MemLp.coeFn_toLp (hL2 (zeroIndex n k))] with x hx
    exact hx.trans (congrFun he x)
  · have hs : w.sobolevNorm ≤ ∑ α : MultiIndex n k, ‖w.derivatives α‖ := by
      apply (Real.sqrt_le_iff).2
      exact ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
        Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩
    have hsum := Finset.sum_le_sum (fun α (_ : α ∈ Finset.univ) => hd α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    unfold normFactor
    nlinarith

private lemma larger_ball {n : ℕ} (A B : LocalBall n)
    (hAB : Metric.closedBall A.center A.radius ⊆ B.carrier) :
    ∃ C : LocalBall n, C.center = A.center ∧ A.radius < C.radius ∧
      Metric.closedBall C.center C.radius ⊆ B.carrier := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall A.center A.radius).exists_cthickening_subset_open
    Metric.isOpen_ball hAB
  rw [cthickening_closedBall hδ.le A.radius_pos.le] at hsub
  exact ⟨⟨A.dimension_pos, A.center, δ + A.radius, add_pos hδ A.radius_pos⟩,
    rfl, by dsimp; linarith, hsub⟩

 def lowIndex {n k l : ℕ} (hkl : k ≤ l) (α : MultiIndex n k) : MultiIndex n l :=
  ⟨fun i => ⟨(α.val i).val, by have := (α.val i).isLt; omega⟩, α.property.trans hkl⟩
 def lowSobolev {n k l : ℕ} {B : LocalBall n} (hkl : k ≤ l)
    (u : IntegerSobolev B l) : IntegerSobolev B k where
  derivatives α := u.derivatives (lowIndex hkl α)
  weak_derivatives α := u.weak_derivatives (lowIndex hkl α)
private lemma low_value {n k l : ℕ} {B : LocalBall n} (hkl : k ≤ l)
    (u : IntegerSobolev B l) : value (lowSobolev hkl u) = value u := rfl
private lemma low_norm {n k l : ℕ} {B : LocalBall n} (hkl : k ≤ l)
    (u : IntegerSobolev B l) : (lowSobolev hkl u).sobolevNorm ≤ u.sobolevNorm := by
  classical
  apply Real.sqrt_le_sqrt
  change (∑ α : MultiIndex n k, ‖u.derivatives (lowIndex hkl α)‖ ^ 2) ≤
    ∑ α : MultiIndex n l, ‖u.derivatives α‖ ^ 2
  apply Finset.sum_le_sum_of_injOn (lowIndex hkl)
  · intro α _ β _ hab
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun a : MultiIndex n l => (a.val i).val) hab
  · intro α _; exact Finset.mem_univ _
  · intro α _; exact le_rfl
  · intro α _ _; exact sq_nonneg _

 def family_restrictCoefficients {n : ℕ} {A B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hAB : A.carrier ⊆ B.carrier) (D : Coefficients B cρ Cρ κ Λ) :
    Coefficients A cρ Cρ κ Λ where
  density := D.density
  matrix := D.matrix
  density_smooth := D.density_smooth.mono hAB
  matrix_smooth i j := (D.matrix_smooth i j).mono hAB
  density_bounds x hx := D.density_bounds x (hAB hx)
  symmetric x hx := D.symmetric x (hAB hx)
  ellipticity x hx := D.ellipticity x (hAB hx)
  upper_bound x hx := D.upper_bound x (hAB hx)
private lemma family_restrictCoefficients_smooth {n : ℕ} {A B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hAB : A.carrier ⊆ B.carrier) (hclosed : Metric.closedBall A.center A.radius ⊆ B.carrier)
    (D : Coefficients B cρ Cρ κ Λ) : SmoothNearClosedBall (family_restrictCoefficients hAB D) := by
  exact ⟨B.carrier, Metric.isOpen_ball, hclosed, D.density_smooth, D.matrix_smooth⟩
private lemma family_weakEquation_restrict {n : ℕ} {A B : LocalBall n} {cρ Cρ κ Λ : ℝ}
    (hAB : A.carrier ⊆ B.carrier) (D : Coefficients B cρ Cρ κ Λ) (z : ℂ)
    (u : IntegerSobolev B 1) (h : BallL2 B) (hw : WeakEquation D z u h) :
    WeakEquation (family_restrictCoefficients hAB D) z (restrictSobolev hAB u) (restrictBallL2 hAB h) := by
  intro φ
  let ψ : TestFunction B.toOpens ℂ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hAB⟩
  have heq := hw ψ
  have hgrad : ∀ᵐ x ∂volume.restrict A.carrier,
      ∀ j, gradient (restrictSobolev hAB u) j x = gradient u j x := by
    apply ae_all_iff.mpr
    intro j
    exact restrictBallL2_ae hAB _
  have hv := restrictSobolev_represents hAB u
  have hh := restrictBallL2_ae hAB h
  change (∫ x in A.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient (restrictSobolev hAB u) j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) -
      z * (∫ x in A.carrier, (D.density x : ℂ) * value (restrictSobolev hAB u) x * star (φ x)) =
        ∫ x in A.carrier, (D.density x : ℂ) * restrictBallL2 hAB h x * star (φ x)
  have hi : (∫ x in A.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient (restrictSobolev hAB u) j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)) =
      ∫ x in B.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x) := by
    trans ∫ x in A.carrier, (D.density x : ℂ) *
      ∑ i, ∑ j, (D.matrix x i j : ℂ) * gradient u j x *
        star (coordinateDerivativeList [i] (fun y => φ y) x)
    · apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      simp only [hx]
    · symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hAB
      intro x hx
      have hz : ∀ i, coordinateDerivativeList [i] (fun y => φ y) x = 0 := by
        intro i
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact hx.2 (φ.tsupport_subset (coordinateDerivativeList_tsupport_subset [i] _ hm))
      simp [hz]
  have h0 (f : BallL2 B) :
      (∫ x in A.carrier, (D.density x : ℂ) * restrictBallL2 hAB f x * star (φ x)) =
      ∫ x in B.carrier, (D.density x : ℂ) * f x * star (φ x) := by
    trans ∫ x in A.carrier, (D.density x : ℂ) * f x * star (φ x)
    · apply integral_congr_ae
      filter_upwards [restrictBallL2_ae hAB f] with x hx
      rw [hx]
    · symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hAB
      intro x hx
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx.2 (φ.tsupport_subset hm))
      simp [hz]
  rw [hi, h0 h]
  change (∫ x in B.carrier, _) - z * (∫ x in A.carrier,
    (D.density x : ℂ) * restrictBallL2 hAB (value u) x * star (φ x)) = _
  rw [h0 (value u)]
  exact heq

private theorem fixed_parameter_forcing_small {n : ℕ} (D : LineChart n)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (R : H →L[ℂ] BallL2 D.outer)
    (O : Set ℂ) (hO : IsOpen O) (a : ℂ → ℂ) (ha : ContinuousOn a O)
    (v : ℂ → H) (hv : ContinuousOn v O)
    (h : ℂ → Space n → ℂ) (hh : KPCutoffSource.ChartSmoothHolomorphicOn D.outer h O)
    (hweak : ∀ z ∈ O, ∃ u : IntegerSobolev D.outer 1,
      KPContLocalEnergy.Represents u (fun x => R (v z) x) ∧
      ∃ g : BallL2 D.outer,
        (h z =ᵐ[volume.restrict D.outer.carrier] (fun x => g x)) ∧
        KPContLocalEnergy.WeakEquation D.coefficients (a z) u g)
    (f : ℂ → Space n → ℂ)
    (hf : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f z) D.outer.carrier ∧
      (f z =ᵐ[volume.restrict D.outer.carrier] (fun x => R (v z) x)))
    (C : LocalBall n) (hCD : Metric.closedBall C.center C.radius ⊆ D.outer.carrier)
    (k : ℕ) (z₀ : ℂ) (hz₀ : z₀ ∈ O) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ O,
      dist z z₀ < δ → ∃ w : IntegerSobolev C k,
        KPContLocalEnergy.Represents w
          (fun x => h z x - h z₀ x + (a z - a z₀) * f z x) ∧
        w.sobolevNorm < η := by
  classical
  have hjcont := forcing_jet_continuity D.outer O h hh
  have hsmooth : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (h z) D.outer.carrier :=
    hh.1
  obtain ⟨B, hBC, hrad, hBD⟩ := larger_ball C D.outer hCD
  have hsub : B.carrier ⊆ D.outer.carrier := Metric.ball_subset_closedBall.trans hBD
  have hCB : C.carrier ⊆ B.carrier := by
    rw [LocalBall.carrier, LocalBall.carrier, hBC]
    exact Metric.ball_subset_ball hrad.le
  let DB := family_restrictCoefficients hsub D.coefficients
  have hDB : SmoothNearClosedBall DB :=
    family_restrictCoefficients_smooth hsub hBD D.coefficients
  obtain ⟨T, hT, hest, _, _⟩ := kp_cont_local_regularity_iterate_fixed_coefficients n C B
    hBC.symm hrad D.densityLower D.densityUpper D.ellipticityLower D.ellipticityUpper
    (‖a z₀‖ + 1) D.densityLower_pos D.ellipticityLower_pos (by positivity) DB hDB k
  let K := Metric.closedBall B.center B.radius
  have hK : IsCompact K := isCompact_closedBall B.center B.radius
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j : CompactJets K k := KPLocalCubeSobolevJets.finiteCompactJet D.outer K hBD
    (h z₀) ((hsmooth z₀ hz₀).of_le (by simp))
  let P : ℝ := ‖j‖ + 1
  have hP : 0 ≤ P := by dsimp [P]; positivity
  obtain ⟨δh, hδh, hdh⟩ := hjcont z₀ hz₀ K hK hBD k 1 zero_lt_one
  obtain ⟨δa, hδa, hda⟩ := hilbert_difference_small O a ha hz₀ zero_lt_one
  obtain ⟨δv, hδv, hdv⟩ := hilbert_difference_small O v hv hz₀ zero_lt_one
  let δb := min δh (min δa δv)
  have hδb : 0 < δb := lt_min hδh (lt_min hδa hδv)
  let U := T * (‖R‖ * (‖v z₀‖ + 1) + normFactor B k * P) + 1
  have hFactorB := normFactor_pos B k
  have hU : 0 < U := by dsimp [U]; positivity
  have hbound : ∀ z ∈ O, dist z z₀ < δb → ∃ q : IntegerSobolev C k,
      Represents q (f z) ∧ q.sobolevNorm ≤ U := by
    intro z hz hdist
    have hzh := hdist.trans_le (min_le_left _ _)
    have hza := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hzv := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have haB : ‖a z‖ ≤ ‖a z₀‖ + 1 := by
      have ht := norm_sub_norm_le (a z) (a z₀)
      have ht' := hda z hz hza
      linarith
    have hvB : ‖v z‖ ≤ ‖v z₀‖ + 1 := by
      have ht := norm_sub_norm_le (v z) (v z₀)
      have ht' := hdv z hz hzv
      linarith
    have hjet : ∀ α : MultiIndex n k, ∀ x ∈ B.carrier,
        ‖coordinateDerivative α (h z) x‖ ≤ P := by
      intro α x hx
      have hxK : x ∈ K := Metric.ball_subset_closedBall hx
      have hsmall := hdh z hz hzh α ⟨x, hxK⟩
      rw [coordinateDerivative, finite_coordinate_derivative_sub D.outer (hsmooth z hz)
        (hsmooth z₀ hz₀) α.directions (hBD hxK), ← coordinateDerivative,
        ← coordinateDerivative] at hsmall
      have hbase : ‖coordinateDerivative α (h z₀) x‖ ≤ ‖j‖ :=
        (ContinuousMap.norm_coe_le_norm (j α) ⟨x, hxK⟩).trans (norm_le_pi_norm j α)
      have ht := norm_sub_norm_le (coordinateDerivative α (h z) x)
        (coordinateDerivative α (h z₀) x)
      dsimp [P]
      linarith
    obtain ⟨g, hg, hgnorm⟩ := smooth_bound D.outer B hBD k (h z) (hsmooth z hz) P hP hjet
    obtain ⟨u, hu, g₀, hg₀, heq⟩ := hweak z hz
    let uB := restrictSobolev hsub u
    have hgval : value g = restrictBallL2 hsub g₀ := by
      apply Lp.ext
      filter_upwards [hg, ae_restrict_of_ae_restrict_of_subset hsub hg₀,
        restrictBallL2_ae hsub g₀] with x hx hy hz'
      exact hx.trans (hy.trans hz'.symm)
    have heqB : WeakEquation DB (a z) uB (value g) := by
      rw [hgval]
      exact family_weakEquation_restrict hsub D.coefficients (a z) u g₀ heq
    obtain ⟨q, hq, hqnorm⟩ := hest (a z) haB uB g heqB
    refine ⟨lowSobolev (Nat.le_add_right k 2) q, ?_, ?_⟩
    · unfold Represents
      rw [low_value]
      filter_upwards [hq, ae_restrict_of_ae_restrict_of_subset hCB
        (restrictSobolev_represents hsub u),
        ae_restrict_of_ae_restrict_of_subset (hCB.trans hsub) hu,
        ae_restrict_of_ae_restrict_of_subset (hCB.trans hsub) (hf z hz).2] with x hx hy ht hf'
      exact hx.trans (hy.trans (ht.trans hf'.symm))
    · have hvalB : ‖value uB‖ ≤ ‖R‖ * (‖v z₀‖ + 1) := by
        have hvu : value u = R (v z) := Lp.ext hu
        change ‖restrictBallL2 hsub (value u)‖ ≤ _
        rw [hvu]
        exact (norm_restrictBallL2_le hsub _).trans
          ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hvB (norm_nonneg _)))
      have hn := low_norm (Nat.le_add_right k 2) q
      have hm := mul_le_mul_of_nonneg_left (add_le_add hvalB hgnorm) hT.le
      dsimp [U]
      linarith
  intro η hη
  let ε := η / (8 * normFactor C k)
  have hε : 0 < ε := by dsimp [ε]; exact div_pos hη (mul_pos (by norm_num) (normFactor_pos C k))
  obtain ⟨δs, hδs, hds⟩ := hjcont z₀ hz₀ (Metric.closedBall C.center C.radius)
    (isCompact_closedBall C.center C.radius) hCD k ε hε
  obtain ⟨δc, hδc, hdc⟩ := hilbert_difference_small O a ha hz₀
    (div_pos hη (mul_pos (by norm_num : (8 : ℝ) > 0) hU))
  refine ⟨min δb (min δs δc), lt_min hδb (lt_min hδs hδc), ?_⟩
  intro z hz hdist
  obtain ⟨q, hq, hqnorm⟩ := hbound z hz (hdist.trans_le (min_le_left _ _))
  obtain ⟨g, hg, hgnorm⟩ := smooth_bound D.outer C hCD k
    (fun x => h z x - h z₀ x) ((hsmooth z hz).sub (hsmooth z₀ hz₀)) ε hε.le
    (fun α x hx => (hds z hz
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))) α
        ⟨x, Metric.ball_subset_closedBall hx⟩).le)
  let w := addSobolev g (scaleSobolev (a z - a z₀) q)
  refine ⟨w, addSobolev_represents _ _ _ _ hg
    (scaleSobolev_represents _ q (f z) hq), ?_⟩
  have hw := addSobolev_norm_le g (scaleSobolev (a z - a z₀) q)
  rw [scaleSobolev_norm] at hw
  have hc := hdc z hz (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hmul := mul_le_mul_of_nonneg_left hqnorm (norm_nonneg (a z - a z₀))
  have hc' : ‖a z - a z₀‖ * U < η / 8 := by
    have hc8 := (lt_div_iff₀ (mul_pos (by norm_num : (8 : ℝ) > 0) hU)).mp hc
    nlinarith
  have heps : normFactor C k * ε = η / 8 := by
    dsimp [ε]
    field_simp [(normFactor_pos C k).ne']
  dsimp [w]
  nlinarith

 def analyticChart {n : ℕ} (A : LocalBall n) {cρ Cρ κ Λ : ℝ}
    (D : Coefficients A cρ Cρ κ Λ) (hcρ : 0 < cρ) (hκ : 0 < κ)
    (hD : SmoothNearClosedBall D) : LineChart n := by
  let B : LocalBall n := ⟨A.dimension_pos, A.center, A.radius / 2,
    div_pos A.radius_pos (by norm_num)⟩
  let η : ContDiffBump A.center :=
    ⟨A.radius / 2, 3 * A.radius / 4, div_pos A.radius_pos (by norm_num),
      by linarith [A.radius_pos]⟩
  exact {
    stabilizer := Unit
    group := inferInstance
    finite := inferInstance
    action := 1
    lineAction := 1
    unitary := by intro g; simp
    inner := B
    outer := A
    concentric := rfl
    radii_lt := by dsimp [B]; linarith [A.radius_pos]
    fixes_center := by intro g; simp
    densityLower := cρ
    densityUpper := Cρ
    ellipticityLower := κ
    ellipticityUpper := Λ
    densityLower_pos := hcρ
    ellipticityLower_pos := hκ
    coefficients := D
    smooth_coefficients := hD
    density_invariant := by intro g x hx; simp
    cutoff := η
    cutoff_smooth := η.contDiff
    cutoff_compact := η.hasCompactSupport
    cutoff_support := by
      rw [η.tsupport_eq]
      exact Metric.closedBall_subset_ball (by change 3 * A.radius / 4 < A.radius; linarith [A.radius_pos])
    cutoff_one := by intro x hx; exact η.one_of_mem_closedBall hx
    cutoff_invariant := by intro g x; simp }

theorem weighted_solution_jet_continuity {n : ℕ} (A : LocalBall n)
    {cρ Cρ κ Λ : ℝ} (D : Coefficients A cρ Cρ κ Λ)
    (hcρ : 0 < cρ) (hκ : 0 < κ)
    (hD : KPContLocalRegularity.SmoothNearClosedBall D)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (a : ℂ → ℂ) (ha : ContinuousOn a Ω)
    (v : ℂ → BallL2 A) (hv : ContinuousOn v Ω)
    (h : ℂ → Space n → ℂ)
    (hh : KPCutoffSource.ChartSmoothHolomorphicOn A h Ω)
    (hhS : ∀ B : LocalBall n, KPContLocalCubeEmbedding.closedCarrier B ⊆ A.carrier →
      KPCutoffSource.ChartSobolevHolomorphicOn B h Ω)
    (hweak : ∀ s ∈ Ω, ∃ w : IntegerSobolev A 1,
      value w = v s ∧ ∃ g : BallL2 A,
        (h s =ᵐ[volume.restrict A.carrier] (fun p => g p)) ∧
          WeakEquation D (a s) w g)
    (f : ℂ → Space n → ℂ)
    (hf : ∀ s ∈ Ω, ContDiffOn ℝ (⊤ : ℕ∞) (f s) A.carrier ∧
      (f s =ᵐ[volume.restrict A.carrier] (fun p => v s p))) :
    KPContLocalHolomorphyUpgrade.CauchyAssembly.Raw.JetContinuousOn A f Ω := by
  classical
  let D' := analyticChart A D hcρ hκ hD
  let R : BallL2 A →L[ℂ] BallL2 A := ContinuousLinearMap.id ℂ (BallL2 A)
  have hweak' : ∀ z ∈ Ω, ∃ w : IntegerSobolev A 1,
      Represents w (fun p => R (v z) p) ∧ ∃ g : BallL2 A,
        (h z =ᵐ[volume.restrict A.carrier] (fun p => g p)) ∧
          WeakEquation D (a z) w g := by
    intro z hz
    obtain ⟨w, hw, g, hg, heq⟩ := hweak z hz
    refine ⟨w, ?_, g, hg, heq⟩
    exact Filter.Eventually.of_forall (fun p => congrArg (fun q : BallL2 A => q p) hw)
  intro z₀ hz₀ K hK hKD m ε hε
  obtain ⟨C, hCD, T, hT, hest⟩ :=
    KPContSmoothPromotion.LocalSolutionEstimates.LocalFamily.chart_solution_difference_jet_estimate D' K hK hKD m (a z₀)
  have hη : 0 < ε / (2 * T) := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hsmall⟩ :=
    fixed_parameter_forcing_small D' R Ω hΩ a ha
      v hv h hh hweak' f hf
      C hCD (m + n) z₀ hz₀ (ε / (2 * T)) hη
  obtain ⟨δ₂, hδ₂, hRsmall⟩ :=
    KPContLocalHolomorphyUpgrade.CauchyAssembly.hilbert_difference_small Ω
      (fun z => R (v z)) (R.continuous.comp_continuousOn hv) hz₀ hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro z hz hdist α x
  obtain ⟨w, hw, hwn⟩ := hsmall z hz (hdist.trans_le (min_le_left _ _))
  obtain ⟨u₁, hu₁, g₁, hg₁, heq₁⟩ := hweak' z hz
  obtain ⟨u₀, hu₀, g₀, hg₀, heq₀⟩ := hweak' z₀ hz₀
  have hu₁f : KPContLocalEnergy.Represents u₁ (f z) :=
    Filter.EventuallyEq.trans hu₁ (hf z hz).2.symm
  have hu₀f : KPContLocalEnergy.Represents u₀ (f z₀) :=
    Filter.EventuallyEq.trans hu₀ (hf z₀ hz₀).2.symm
  have hCB : C.carrier ⊆ D'.outer.carrier := Metric.ball_subset_closedBall.trans hCD
  have hgw : KPContLocalEnergy.Represents w
      (fun y => g₁ y - g₀ y + (a z - a z₀) * f z y) := by
    have hg₁C := ae_restrict_of_ae_restrict_of_subset hCB hg₁
    have hg₀C := ae_restrict_of_ae_restrict_of_subset hCB hg₀
    filter_upwards [hw, hg₁C, hg₀C] with y hwy h₁y h₀y
    simpa only [h₁y, h₀y] using hwy
  have hv₁ : KPContLocalEnergy.value u₁ = R (v z) := Lp.ext hu₁
  have hv₀ : KPContLocalEnergy.value u₀ = R (v z₀) := Lp.ext hu₀
  have hRn := hRsmall z hz (hdist.trans_le (min_le_right _ _))
  have hsum : ‖KPContLocalEnergy.value u₁ - KPContLocalEnergy.value u₀‖ +
      w.sobolevNorm < ε / T := by
    rw [hv₁, hv₀]
    have heq : ε / (2 * T) + ε / (2 * T) = ε / T := by ring
    rw [← heq]
    exact add_lt_add hRn hwn
  exact (hest (a z) u₁ u₀ g₁ g₀ (f z) (f z₀) heq₁ heq₀
    (hf z hz).1 (hf z₀ hz₀).1 hu₁f hu₀f w hgw α x).trans_lt
    (by
      have hm : T * (‖value u₁ - value u₀‖ + w.sobolevNorm) < ε := by
        calc
          _ < T * (ε / T) := mul_lt_mul_of_pos_left hsum hT
          _ = ε := mul_div_cancel₀ ε hT.ne'
      exact hm)

end DedekindZetaZeroFree.KPContActualLocalSolutionFamily.CoefficientRestriction

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.OperatorTheory.Resolvents.BoundedUnboundedSpectrumCorrespondence
section








namespace DedekindZetaZeroFree

theorem realSpectrum_mem_iff_resolventSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hDense : Dense (Δ.domain : Set H))
    (B : H →L[ℂ] H) (hbase : KPResolventPencil.GenuineInverse Δ (-1) B) (μ : ℝ) :
    (μ ∈ KPBelowThreshold.realSpectrum B ↔ (μ : ℂ) ∉ KPResolventPencil.resolventSet Δ) := by
  rw [KPBelowThreshold.realSpectrum]
  simp only [Set.mem_setOf_eq]
  rw [← KPResolventPencil.isUnit_shiftedPencil_iff Δ hDense B hbase (μ : ℂ)]
  rw [not_iff_not]
  congr 1
  rw [KPResolventPencil.shiftedPencil]
  congr 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_num

theorem spectrum_iff_pencil
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (μ : ℝ) (hμ : 0 ≤ μ) :
    (((1 + μ)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ B ↔ ¬ IsUnit (1 - (μ + 1) • B) := by
  have hne : ((1 + μ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hc : (((1 + μ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact inv_ne_zero (by positivity)
  have hinv : ((((1 + μ)⁻¹ : ℝ) : ℂ))⁻¹ = ((1 + μ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, inv_inv]
  have h1 : ((Units.mk0 (((1 + μ)⁻¹ : ℝ) : ℂ) hc) • (1 : H →L[ℂ] H))
      = algebraMap ℂ (H →L[ℂ] H) (((1 + μ)⁻¹ : ℝ) : ℂ) := by
    rw [Units.smul_def, Units.val_mk0, Algebra.algebraMap_eq_smul_one]
  have h2 : ((Units.mk0 (((1 + μ)⁻¹ : ℝ) : ℂ) hc)⁻¹ • B)
      = ((1 + μ : ℝ) : ℂ) • B := by
    rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, hinv]
  rw [spectrum.mem_iff, not_iff_not, ← h1]
  rw [IsUnit.smul_sub_iff_sub_inv_smul (Units.mk0 _ hc) B, h2]
  have heq : (1 - ((1 + μ : ℝ) : ℂ) • B : H →L[ℂ] H) = 1 - (μ + 1) • B := by
    congr 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    push_cast
    rw [add_comm]
    rfl
  rw [heq]

theorem spectrum_mem_iff_resolventSet
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hDense : Dense (Δ.domain : Set H))
    (B : H →L[ℂ] H) (hbase : KPResolventPencil.GenuineInverse Δ (-1) B)
    (μ : ℝ) (hμ : 0 ≤ μ) :
    (((1 + μ)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ B ↔
      (μ : ℂ) ∉ KPResolventPencil.resolventSet Δ := by
  rw [spectrum_iff_pencil B μ hμ]
  rw [← realSpectrum_mem_iff_resolventSet Δ hDense B hbase μ]
  exact Iff.rfl

theorem eigenspace_transfer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hDense : Dense (Δ.domain : Set H))
    (B : H →L[ℂ] H) (hbase : KPResolventPencil.GenuineInverse Δ (-1) B)
    (μ : ℝ) (hμ : 0 ≤ μ) :
    KPBelowThreshold.eigenspace Δ μ =
      KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹) := by
  obtain ⟨hR, hleft0, hright0⟩ := hbase
  have hright : ∀ v : Δ.domain, B (Δ v + (v : H)) = (v : H) := by
    intro v
    have h := hright0 v
    rwa [neg_smul, one_smul, sub_neg_eq_add] at h
  have hleft : ∀ u : H, Δ ⟨B u, hR u⟩ + B u = u := by
    intro u
    have h := hleft0 u
    rwa [neg_smul, one_smul, sub_neg_eq_add] at h
  have hcinv : (((1 + μ : ℝ) : ℂ))⁻¹ = (((1 + μ)⁻¹ : ℝ) : ℂ) :=
    (Complex.ofReal_inv (1 + μ)).symm
  have hβc : (((1 + μ)⁻¹ : ℝ) : ℂ) * ((1 + μ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  have hcβ : ((1 + μ : ℝ) : ℂ) * (((1 + μ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [mul_comm, hβc]
  have hμc : ((1 + μ : ℝ) : ℂ) - 1 = (μ : ℂ) := by push_cast; ring
  have hs : ∀ (a : ℂ) (y : H), a • y - y = (a - 1) • y := by
    intro a y; rw [sub_smul, one_smul]
  ext x
  constructor
  · intro hx
    rw [KPBelowThreshold.eigenspace, Submodule.mem_map] at hx
    obtain ⟨v, hv, hvx⟩ := hx
    rw [LinearMap.mem_ker] at hv
    have hv' : Δ v = (μ : ℂ) • (v : H) := sub_eq_zero.mp hv
    change (B - (((1 + μ)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) x = 0
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_eq_zero]
    have hstep : Δ v + (v : H) = ((1 + μ : ℝ) : ℂ) • (v : H) := by
      rw [hv', Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul, add_comm]
    have hB : B (((1 + μ : ℝ) : ℂ) • (v : H)) = (v : H) := by
      rw [← hstep]; exact hright v
    rw [map_smul] at hB
    have h2 := congrArg (fun y => (((1 + μ : ℝ) : ℂ))⁻¹ • y) hB
    rw [smul_smul, hcinv, hβc, one_smul] at h2
    rw [← hvx]
    exact h2
  · intro hx
    rw [KPIsolatedProjection.eigenspace] at hx
    change (B - (((1 + μ)⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) x = 0 at hx
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, sub_eq_zero] at hx
    rw [KPBelowThreshold.eigenspace, Submodule.mem_map]
    have hx1 : x = ((1 + μ : ℝ) : ℂ) • B x := by
      rw [hx, smul_smul, hcβ, one_smul]
    have hxdom : x ∈ Δ.domain := by
      rw [hx1]; exact Δ.domain.smul_mem _ (hR x)
    refine ⟨⟨x, hxdom⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker]
    show Δ ⟨x, hxdom⟩ - (μ : ℂ) • x = 0
    have hdom : (⟨x, hxdom⟩ : Δ.domain) = ((1 + μ : ℝ) : ℂ) • ⟨B x, hR x⟩ := by
      ext
      simp only [Submodule.coe_smul]
      exact hx1
    have hDx : Δ ⟨x, hxdom⟩ = ((1 + μ : ℝ) : ℂ) • Δ ⟨B x, hR x⟩ := by
      rw [hdom]; exact map_smul Δ.toFun ((1 + μ : ℝ) : ℂ) ⟨B x, hR x⟩
    have hl : Δ ⟨B x, hR x⟩ = x - B x := eq_sub_iff_add_eq.mpr (hleft x)
    rw [hDx, hl, hx, smul_sub, smul_smul, hcβ, one_smul, hs, hμc, sub_self]

private theorem inverse_isPositive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hDense : Dense (Δ.domain : Set H))
    (B : H →L[ℂ] H) (hΔ : IsSelfAdjoint Δ)
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hdom : ∀ u : H, B u ∈ Δ.domain)
    (hleft : ∀ u : H, Δ ⟨B u, hdom u⟩ + B u = u) : B.IsPositive := by
  have hformal : Δ.IsFormalAdjoint Δ := by
    have h := LinearPMap.adjoint_isFormalAdjoint hDense
    rwa [LinearPMap.isSelfAdjoint_def.mp hΔ] at h
  refine ⟨?_, KPBelowThreshold.form_nonneg hpos hdom hleft⟩
  intro x y
  change inner ℂ (B x) y = inner ℂ x (B y)
  calc
    inner ℂ (B x) y = inner ℂ (B x) (Δ ⟨B y, hdom y⟩ + B y) := by rw [hleft]
    _ = inner ℂ (Δ ⟨B x, hdom x⟩ + B x) (B y) := by
      rw [inner_add_right, inner_add_left]
      have hf := hformal ⟨B x, hdom x⟩ ⟨B y, hdom y⟩
      dsimp at hf
      rw [hf]
    _ = inner ℂ x (B y) := by rw [hleft]

private theorem positive_spectrum_interval
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) :
    spectrum ℂ B ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  intro z hz
  have he := hp.isSelfAdjoint.mem_spectrum_eq_re hz
  have hr : z.re ∈ spectrum ℝ B := by
    apply (spectrum.algebraMap_mem_iff ℂ).mp
    change (z.re : ℂ) ∈ spectrum ℂ B
    rwa [← he]
  have h0 := SpectrumRestricts.nnreal_iff.mp hp.spectrumRestricts z.re hr
  have h1 := spectrum.norm_le_norm_mul_of_mem hz
  have hid : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  have hz1 : z.re ≤ 1 := by
    have hh : ‖B‖ * ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by nlinarith [norm_nonneg B, norm_nonneg (1 : H →L[ℂ] H)]
    exact le_trans (Complex.re_le_norm z) (h1.trans hh)
  exact ⟨z.re, ⟨h0, hz1⟩, he.symm⟩

private theorem reciprocal_isolated
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (B : H →L[ℂ] H)
    (hspec : spectrum ℂ B ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1)
    (μ : ℝ) (hμ : 0 ≤ μ)
    (hsp : μ ∈ KPBelowThreshold.realSpectrum B)
    (hi : KPBelowThreshold.IsIsolatedFiniteEigenvalue Δ B μ) :
    KPIsolatedProjection.IsIsolatedSpectralPoint B ((1 + μ)⁻¹) := by
  have hβ : 0 < (1 + μ)⁻¹ := by positivity
  have hf : ContinuousAt (fun t : ℝ => t⁻¹ - 1) ((1 + μ)⁻¹) :=
    (continuousAt_id.inv₀ (ne_of_gt hβ)).sub continuousAt_const
  obtain ⟨η, hη, hi⟩ := hi.2.2
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp hf η hη
  refine ⟨(spectrum_iff_pencil B μ hμ).mpr hsp, min δ ((1 + μ)⁻¹),
    lt_min hδ hβ, ?_⟩
  intro w hw hd
  obtain ⟨t, ht, rfl⟩ := hspec hw
  have hdist : dist t ((1 + μ)⁻¹) < min δ ((1 + μ)⁻¹) := by
    simpa only [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using hd
  have htpos : 0 < t := by
    have hh := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [Real.dist_eq] at hh
    have hh' := (abs_lt.mp hh).1
    linarith
  have hν : 0 ≤ t⁻¹ - 1 := by
    have hh : 1 ≤ t⁻¹ := (one_le_inv₀ htpos).mpr ht.2
    linarith
  have heq : (1 + (t⁻¹ - 1))⁻¹ = t := by
    rw [show 1 + (t⁻¹ - 1) = t⁻¹ by ring, inv_inv]
  have hνspec : t⁻¹ - 1 ∈ KPBelowThreshold.realSpectrum B := by
    apply (spectrum_iff_pencil B (t⁻¹ - 1) hν).mp
    rwa [heq]
  have hclose : |(t⁻¹ - 1) - μ| < η := by
    have hh := hc (lt_of_lt_of_le hdist (min_le_left _ _))
    simpa only [inv_inv, show (1 + μ) - 1 = μ by ring, Real.dist_eq] using hh
  have he : t⁻¹ - 1 = μ := hi _ hνspec hclose
  have htβ : t = (1 + μ)⁻¹ := by
    rw [← he, heq]
  rw [htβ]

theorem kp_cont_resolvent_spectrum_transfer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Δ : H →ₗ.[ℂ] H) (hDense : Dense (Δ.domain : Set H))
    (B : H →L[ℂ] H) (d : ℝ) (hd : 0 < d)
    (hΔ : IsSelfAdjoint Δ)
    (hpos : ∀ v : Δ.domain, 0 ≤ (inner ℂ (v : H) (Δ v)).re)
    (hbase : KPResolventPencil.GenuineInverse Δ (-1) B)
    (hcoercivity : ∀ ε : ℝ, 0 < ε →
      ∃ K : H →L[ℂ] H, IsCompactOperator K ∧
        ∀ u : H, (d - ε) * ‖B u‖ ^ 2 ≤
          (inner ℂ (B u) (u - B u)).re + ‖K u‖ ^ 2) :
    B.IsPositive ∧ IsSelfAdjoint B ∧ ‖B‖ ≤ 1 ∧
    spectrum ℂ B ⊆ Complex.ofReal '' Set.Icc (0 : ℝ) 1 ∧
    (∀ β : ℂ, β ∈ spectrum ℂ B → β ≠ 0 →
      β.im = 0 ∧ 0 < β.re ∧
      0 ≤ β.re⁻¹ - 1 ∧
      β⁻¹ - 1 ∉ KPResolventPencil.resolventSet Δ) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      ((μ : ℂ) ∉ KPResolventPencil.resolventSet Δ ↔
        (((1 + μ)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ B)) ∧
    (∀ μ : ℝ,
      μ ∈ KPBelowThreshold.realSpectrum B ↔
        (μ : ℂ) ∉ KPResolventPencil.resolventSet Δ) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      KPBelowThreshold.eigenspace Δ μ =
        KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹)) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ < d →
      ((μ : ℂ) ∉ KPResolventPencil.resolventSet Δ ↔
        KPBelowThreshold.IsIsolatedFiniteEigenvalue Δ B μ)) ∧
    (∀ μ : ℝ, 0 ≤ μ → μ < d →
      (μ : ℂ) ∉ KPResolventPencil.resolventSet Δ →
        KPIsolatedProjection.IsIsolatedSpectralPoint B ((1 + μ)⁻¹) ∧
        KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹) ≠ ⊥ ∧
        Module.Finite ℂ (KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹))) ∧
    (∀ a b : ℝ, b < d →
      (KPBelowThreshold.realSpectrum B ∩ Set.Icc a b).Finite) ∧
    (∀ a : ℝ, a < d →
      ¬ AccPt a (Filter.principal (KPBelowThreshold.realSpectrum B ∩ Set.Iio d))) := by
  have hbase' := hbase
  obtain ⟨hdom, hl, hr⟩ := hbase'
  have hleft : ∀ u : H, Δ ⟨B u, hdom u⟩ + B u = u := by
    intro u
    simpa only [neg_smul, one_smul, sub_neg_eq_add] using hl u
  have hright : ∀ v : Δ.domain, B (Δ v + (v : H)) = (v : H) := by
    intro v
    simpa only [neg_smul, one_smul, sub_neg_eq_add] using hr v
  have hp := inverse_isPositive Δ hDense B hΔ hpos hdom hleft
  have hn := KPBelowThreshold.norm_le_one hpos hdom hleft
  have hs := positive_spectrum_interval B hp hn
  obtain ⟨_, _, hi, ha⟩ := kp_cont_below_threshold_discreteness
    Δ B d hd hΔ hp.isSelfAdjoint hpos hdom hleft hright hcoercivity
  have hreal := realSpectrum_mem_iff_resolventSet Δ hDense B hbase
  have heig := eigenspace_transfer Δ hDense B hbase
  have hrecip := spectrum_mem_iff_resolventSet Δ hDense B hbase
  have hi_iff : ∀ μ : ℝ, 0 ≤ μ → μ < d →
      ((μ : ℂ) ∉ KPResolventPencil.resolventSet Δ ↔
      KPBelowThreshold.IsIsolatedFiniteEigenvalue Δ B μ) := by
    intro μ hμ hμd
    constructor
    · intro hm
      exact hi μ ((hreal μ).mpr hm) hμd
    · intro hm
      apply (hrecip μ hμ).mp
      rw [ContinuousLinearMap.spectrum_eq]
      apply Module.End.HasEigenvalue.mem_spectrum
      change Module.End.eigenspace (B.toLinearMap) (((1 + μ)⁻¹ : ℝ) : ℂ) ≠ ⊥
      rw [Module.End.eigenspace_def]
      have he : KPIsolatedProjection.eigenspace B ((1 + μ)⁻¹) ≠ ⊥ := by
        rw [← heig μ hμ]
        exact hm.1
      exact he
  refine ⟨hp, hp.isSelfAdjoint, hn, hs, ?_, ?_, hreal, heig, hi_iff, ?_, ?_, ha⟩
  · intro β hβ hβ0
    obtain ⟨t, ht, rfl⟩ := hs hβ
    have ht0 : t ≠ 0 := by
      intro h
      apply hβ0
      simp [h]
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hμ : 0 ≤ t⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ htpos).mpr ht.2)
    refine ⟨by simp, by simpa using htpos, by simpa using hμ, ?_⟩
    have hm := (hrecip (t⁻¹ - 1) hμ).mp
    have he : (1 + (t⁻¹ - 1))⁻¹ = t := by
      rw [show 1 + (t⁻¹ - 1) = t⁻¹ by ring, inv_inv]
    have hm' := hm (by rwa [he])
    simpa only [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one] using hm'
  · intro μ hμ
    exact (hrecip μ hμ).symm
  · intro μ hμ hμd hm
    have his := (hi_iff μ hμ hμd).mp hm
    refine ⟨reciprocal_isolated Δ B hs μ hμ ((hreal μ).mpr hm) his, ?_, ?_⟩
    · rw [← heig μ hμ]
      exact his.1
    · rw [← heig μ hμ]
      exact his.2.1
  · intro a b hbd
    by_contra hfin
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hfin
      (isCompact_Icc : IsCompact (Set.Icc a b)) Set.inter_subset_right
    apply ha x (lt_of_le_of_lt hx.2 hbd)
    apply hacc.mono
    rw [Filter.principal_mono]
    intro y hy
    exact ⟨hy.1, lt_of_le_of_lt hy.2.2 hbd⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.CommutatorSobolevHolomorphy
section






noncomputable section
open scoped Classical NumberField ENNReal NNReal
open MeasureTheory Topology Filter

namespace DedekindZetaZeroFree

 def jetPullback {n : ℕ} (L : Set (KPContLocalNorm.Space n)) (f : C(L, ℂ)) :
    KPContLocalNorm.Space n → ℂ :=
  fun x => if hx : x ∈ L then f ⟨x, hx⟩ else 0

theorem kp_cont_actual_commutator_chart_sobolev_holomorphy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U) R P H T)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (_hΩ : Ω ⊆ KPContinuation.spectralDomain) (_hopen : IsOpen Ω)
    (f : ℂ → S) (_hf : DifferentiableOn ℂ f Ω)
    (χ : KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U →
      KPCutoffSource.SmoothCuspCutoff T) :
    ∀ D : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι buffer Ω f χ,
    ∀ i : Fin (H.atlas (KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U)).componentCount,
    ∀ q : KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U i,
    ∀ B : KPContLocalNorm.LocalBall (KPContActualCutoffChartJetHolomorphy.dimension F),
      Metric.closedBall B.center B.radius ⊆
        KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U q →
      KPCutoffSource.ChartSobolevHolomorphicOn B
        (KPContActualCutoffChartJetHolomorphy.pullback F ζ hζ C R P H U
          ι buffer Ω f χ D q true) Ω := by
  intro D i q B hBsub
  unfold KPCutoffSource.ChartSobolevHolomorphicOn
  intro k
  let L : Set (KPContLocalNorm.Space (KPContActualCutoffChartJetHolomorphy.dimension F)) :=
    Metric.closedBall B.center B.radius
  have hLc : IsCompact L := isCompact_closedBall B.center B.radius
  have hLdom : L ⊆ KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U q :=
    hBsub
  have hBsub' : B.carrier ⊆ L := Metric.ball_subset_closedBall
  have hBmeas : MeasurableSet B.carrier := Metric.isOpen_ball.measurableSet
  haveI : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  obtain ⟨j, hjdiff, hjval, _⟩ :=
    (kp_cont_actual_cutoff_chart_jet_holomorphy F ζ hζ C R P H U _hR buffer ι _hι
      _hStage Ω _hΩ _hopen f _hf χ D i q B hBsub).compact_jets true L hLc hLdom k
  haveI : IsFiniteMeasure (volume.restrict B.carrier) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne

  have hgcont : ∀ f : C(L, ℂ), ContinuousOn (jetPullback L f) L := by
    intro f
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : L.domRestrict (jetPullback L f) = f := by
      funext x
      simp only [Set.domRestrict_apply, jetPullback, dif_pos x.2, Subtype.eta]
    rw [hEq]
    exact f.continuous
  have hmeas : ∀ f : C(L, ℂ), AEStronglyMeasurable (jetPullback L f)
      (volume.restrict B.carrier) :=
    fun f => (hgcont f).aestronglyMeasurable_of_subset_isCompact hLc hBmeas hBsub'
  have hbound : ∀ f : C(L, ℂ),
      ∀ᵐ x ∂(volume.restrict B.carrier), ‖jetPullback L f x‖ ≤ ‖f‖ := by
    intro f
    refine ae_restrict_of_forall_mem hBmeas ?_
    intro x hx
    have hxL : x ∈ L := hBsub' hx
    simp only [jetPullback, dif_pos hxL]
    exact ContinuousMap.norm_coe_le_norm f ⟨x, hxL⟩
  have hgmem : ∀ f : C(L, ℂ), MemLp (jetPullback L f) 2 (volume.restrict B.carrier) :=
    fun f => MemLp.of_bound (hmeas f) ‖f‖ (hbound f)

  let phiLin : C(L, ℂ) →ₗ[ℂ] KPContLocalNorm.BallL2 B :=
    { toFun := fun f => (hgmem f).toLp (jetPullback L f)
      map_add' := by
        intro f₁ f₂
        apply Lp.ext
        filter_upwards [(hgmem (f₁ + f₂)).coeFn_toLp, (hgmem f₁).coeFn_toLp,
          (hgmem f₂).coeFn_toLp,
          Lp.coeFn_add ((hgmem f₁).toLp (jetPullback L f₁))
            ((hgmem f₂).toLp (jetPullback L f₂))] with x h12 h1 h2 hadd
        rw [h12, hadd]
        simp only [Pi.add_apply, h1, h2]
        by_cases hx : x ∈ L <;> simp [jetPullback, hx]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(hgmem (c • f)).coeFn_toLp, (hgmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hgmem f).toLp (jetPullback L f))] with x hcf hf hsmul
        rw [hcf]
        rw [show ⇑((RingHom.id ℂ) c • (hgmem f).toLp (jetPullback L f)) x =
            c • ⇑((hgmem f).toLp (jetPullback L f)) x from hsmul]
        simp only [hf]
        by_cases hx : x ∈ L <;> simp [jetPullback, hx] }
  let c₀ : ℝ := ((measureUnivNNReal (volume.restrict B.carrier)) ^
    ((2 : ℝ≥0∞).toReal)⁻¹ : ℝ≥0)
  let phi : C(L, ℂ) →L[ℂ] KPContLocalNorm.BallL2 B := phiLin.mkContinuous c₀ (by
    intro f
    have hle : ‖(hgmem f).toLp (jetPullback L f)‖ ≤ c₀ * ‖f‖ := by
      have h := Lp.norm_le_of_ae_bound (p := 2) (C := ‖f‖) (norm_nonneg f)
        (by
          filter_upwards [(hgmem f).coeFn_toLp, hbound f] with x hx hb
          rw [hx]; exact hb)
      simpa [c₀] using h
    simpa [phiLin, LinearMap.mkContinuous_apply] using hle)
  refine ⟨fun s α => phi (j s α), ?_, ?_⟩
  ·
    apply differentiableOn_pi.2
    intro α
    have h1 : DifferentiableOn ℂ (fun s => (j s) α) Ω :=
      ((ContinuousLinearMap.proj α : (KPContLocalNorm.MultiIndex
          (KPContActualCutoffChartJetHolomorphy.dimension F) k → C(L, ℂ)) →L[ℂ]
          C(L, ℂ)).differentiable.comp_differentiableOn hjdiff)
    exact phi.differentiable.comp_differentiableOn h1
  · intro s hs α
    have hg_s : ∀ᵐ x ∂(volume.restrict B.carrier),
        jetPullback L (j s α) x =
          KPContLocalNorm.coordinateDerivative α
            (KPContActualCutoffChartJetHolomorphy.pullback F ζ hζ C R P H U
              ι buffer Ω f χ D q true s) x := by
      refine ae_restrict_of_forall_mem hBmeas ?_
      intro x hx
      have hxL : x ∈ L := hBsub' hx
      simp only [jetPullback, dif_pos hxL]
      exact hjval s hs α ⟨x, hxL⟩
    refine ⟨MemLp.ae_eq hg_s (hgmem (j s α)), ?_⟩
    have h1 : (fun x => phi (j s α) x) =ᵐ[volume.restrict B.carrier]
        jetPullback L (j s α) := by
      have hphi : phi (j s α) = (hgmem (j s α)).toLp (jetPullback L (j s α)) := by
        simp [phi, phiLin, LinearMap.mkContinuous_apply]
      rw [hphi]
      exact (hgmem (j s α)).coeFn_toLp
    exact h1.trans hg_s

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.AllCuspSource
section








set_option maxHeartbeats 2400000

noncomputable section
open scoped Classical NumberField ContDiff ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualAllCuspSource

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev level := KPContActualCutoffSmoothDescent.level F ζ hζ C R P H U
abbrev Base := KPContActualCutoffSmoothDescent.Base F ζ hζ C R P H U
abbrev Covered := KPContActualCutoffSmoothDescent.Covered F ζ hζ C R P H U
abbrev Cusps := KPContActualCutoffSmoothDescent.Cusps F ζ hζ C R P H U
abbrev SmoothSections := KPContActualCutoffSmoothDescent.SmoothSections F ζ hζ C R P H U

abbrev Sector := KPContSectorClosedLpSubspace.H F ζ hζ R (level F ζ hζ C R P H U)

abbrev measure := KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R
  (level F ζ hζ C R P H U)

abbrev Tests := KPCuspCutoffGraph.scalarTests F ζ hζ H.totallyComplex
  (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U))

def testSection (φ : Tests F ζ hζ C R P H U) : SmoothSections F ζ hζ C R P H U :=
  ⟨φ.val, φ.property.1⟩

def testScalar (φ : Tests F ζ hζ C R P H U) : Covered F ζ hζ C R P H U → ℂ :=
  KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
    (testSection F ζ hζ C R P H U φ)

def testLaplacian (φ : Tests F ζ hζ C R P H U) : Covered F ζ hζ C R P H U → ℂ :=
  ((KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H).symm
    (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U))
      ⟨φ.val, φ.property.1⟩)).val

def chartCoefficient (w : SmoothSections F ζ hζ C R P H U)
    (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
    (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ (level F ζ hζ C R P H U)) :
    KPContLocalNorm.Space (KPCuspLogShape.dimension F * 3) → ℂ :=
  KPContActualChartRestrictionDensity.frameCoefficient F ζ hζ
    (level F ζ hζ C R P H U) R P H
    ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ (level F ζ hζ C R P H U)
      R P H).symm w).val i m

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)

abbrev K := KPContActualCollarBuffer.collars F ζ hζ
  (level F ζ hζ C R P H U) R P H B.τ T

structure Source (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T) where
  descent : KPContActualCutoffSmoothDescent.Descent F ζ hζ C R P H U ι B Ω f χ
  compact_collars : IsCompact (K F ζ hζ C R P H U B)

  support : ∀ s ∈ Ω, tsupport
    (KPContSectorSmoothFramesSupport.sectionNorm F ζ hζ (level F ζ hζ C R P H U)
      R P H (descent.commutator s).val) ⊆ K F ζ hζ C R P H U B

  local_equation : ∀ s ∈ Ω,
    ∀ (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
      (z : KPFiniteCuspAtlas.SymmetricSpace F),
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      ((descent.cutoff s).val i).val z -
        KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s *
          ((descent.cutoff s).val i).val z = ((descent.commutator s).val i).val z

  test_metric : ∀ (φ : Tests F ζ hζ C R P H U) i z,
    (KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
      (level F ζ hζ C R P H U) (H.atlas (level F ζ hζ C R P H U))
      ⟨φ.val, φ.property.1⟩ i).val z =
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
        (φ.val i).val z
  h : ℂ → Sector F ζ hζ C R P H U
  hilbert_holomorphic : DifferentiableOn ℂ h Ω
  source_memLp : ∀ s ∈ Ω, MemLp
    (KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (descent.commutator s))
    2 (measure F ζ hζ C R P H U)
  source_ae : ∀ s ∈ Ω,
    ((h s : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R (level F ζ hζ C R P H U)) :
      Covered F ζ hζ C R P H U → ℂ) =ᵐ[measure F ζ hζ C R P H U]
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (descent.commutator s)

  line_representative : ∀ s ∈ Ω,
    ∃ g : KPContSectorLineL2Isometry.BorelL2Scalars F ζ hζ
        (level F ζ hζ C R P H U) R,
      g.val.val = KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U
        (descent.commutator s) ∧
      KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ (level F ζ hζ C R P H U)
        R P H g = h s ∧
      KPContSectorScalarLineAlgebra.S F ζ hζ (level F ζ hζ C R P H U) R P H g.val =
        (descent.commutator s).val
  restrictions : KPContActualChartRestrictionDensity.RestrictionFamily F ζ hζ
    (level F ζ hζ C R P H U) R P H

  local_holomorphy :
    ∀ (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
      (x : KPFiniteCuspAtlas.SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ
        (level F ζ hζ C R P H U) R P H i x)
      (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ (level F ζ hζ C R P H U))
      (A : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3)),
    KPContLocalCubeEmbedding.closedCarrier A ⊆
      KPContActualChartRestrictionDensity.chartDomain F ζ hζ
        (level F ζ hζ C R P H U) R P H i x O →
    KPCutoffSource.ChartSmoothHolomorphicOn A
      (fun s => chartCoefficient F ζ hζ C R P H U (descent.cutoff s) i m) Ω ∧
    KPCutoffSource.ChartSmoothHolomorphicOn A
      (fun s => chartCoefficient F ζ hζ C R P H U (descent.commutator s) i m) Ω ∧
    KPCutoffSource.ChartSobolevHolomorphicOn A
      (fun s => chartCoefficient F ζ hζ C R P H U (descent.commutator s) i m) Ω

  restriction_ae :
    ∀ (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
      (x : KPFiniteCuspAtlas.SymmetricSpace F)
      (O : KPContSectorPhaseComponentCharts.OrbifoldChart F ζ hζ
        (level F ζ hζ C R P H U) R P H i x)
      (m : KPContSectorPhaseComponentCharts.PhaseSheets F ζ hζ (level F ζ hζ C R P H U))
      (A : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3))
      (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆
        KPContActualChartRestrictionDensity.chartDomain F ζ hζ
          (level F ζ hζ C R P H U) R P H i x O),
    ∀ s ∈ Ω, (fun p => restrictions.restriction i x O m A hA (h s) p) =ᵐ[volume.restrict A.carrier]
      chartCoefficient F ζ hζ C R P H U (descent.commutator s) i m

  distribution : ∀ s ∈ Ω, ∀ φ : Tests F ζ hζ C R P H U,
    let c := KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (descent.cutoff s)
    let hs := KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (descent.commutator s)
    Integrable (fun x => c x * star (testLaplacian F ζ hζ C R P H U φ x))
      (measure F ζ hζ C R P H U) ∧
    Integrable (fun x => c x * star (testScalar F ζ hζ C R P H U φ x))
      (measure F ζ hζ C R P H U) ∧
    Integrable (fun x => hs x * star (testScalar F ζ hζ C R P H U φ x))
      (measure F ζ hζ C R P H U) ∧
    (∫ x, c x * star (testLaplacian F ζ hζ C R P H U φ x) ∂measure F ζ hζ C R P H U) -
      KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s *
        (∫ x, c x * star (testScalar F ζ hζ C R P H U φ x) ∂measure F ζ hζ C R P H U) =
      ∫ x, hs x * star (testScalar F ζ hζ C R P H U φ x) ∂measure F ζ hζ C R P H U

  pairing_holomorphy : ∀ φ : Tests F ζ hζ C R P H U,
    DifferentiableOn ℂ (fun s => ∫ x,
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (descent.cutoff s) x *
        star (testLaplacian F ζ hζ C R P H U φ x) ∂measure F ζ hζ C R P H U) Ω ∧
    DifferentiableOn ℂ (fun s => ∫ x,
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (descent.cutoff s) x *
        star (testScalar F ζ hζ C R P H U φ x) ∂measure F ζ hζ C R P H U) Ω ∧
    DifferentiableOn ℂ (fun s => ∫ x,
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (descent.commutator s) x *
        star (testScalar F ζ hζ C R P H U φ x) ∂measure F ζ hζ C R P H U) Ω

end DedekindZetaZeroFree.KPContActualAllCuspSource

namespace DedekindZetaZeroFree

private theorem allCusp_coordinate_reindex {n m : ℕ} (h : n = m)
    (p : KPContLocalNorm.Space (m * 3)) :
    (fun i : Fin m => CotangentLogCoframe.A n
      (WithLp.toLp 2 (fun ik : Fin n × Fin 3 =>
        (cast (congrArg (fun k => KPContLocalNorm.Space (k * 3)) h.symm) p)
          (finProdFinEquiv ik))) ((finCongr h).symm i)) =
      (fun i : Fin m => ((⟨p (finProdFinEquiv (i, 0)), p (finProdFinEquiv (i, 1))⟩ : ℂ),
        p (finProdFinEquiv (i, 2)))) := by
  subst m
  funext i
  apply Prod.ext
  · apply Complex.ext <;> simp [CotangentLogCoframe.A, finCongr]
  · simp [CotangentLogCoframe.A, finCongr]

private theorem allCusp_chart_transport {n m : ℕ} (h : n = m)
    (A : KPContLocalNorm.LocalBall m) (g v : ℂ → KPContLocalNorm.Space m → ℂ)
    (g' v' : ℂ → KPContLocalNorm.Space n → ℂ) (Ω : Set ℂ)
    (hg : ∀ s x, g' s (cast (congrArg KPContLocalNorm.Space h.symm) x) = g s x)
    (hv : ∀ s x, v' s (cast (congrArg KPContLocalNorm.Space h.symm) x) = v s x)
    (H : KPCutoffSource.ChartSmoothHolomorphicOn
        (cast (congrArg KPContLocalNorm.LocalBall h.symm) A) g' Ω ∧
      KPCutoffSource.ChartSmoothHolomorphicOn
        (cast (congrArg KPContLocalNorm.LocalBall h.symm) A) v' Ω ∧
      KPCutoffSource.ChartSobolevHolomorphicOn
        (cast (congrArg KPContLocalNorm.LocalBall h.symm) A) v' Ω) :
    KPCutoffSource.ChartSmoothHolomorphicOn A g Ω ∧
      KPCutoffSource.ChartSmoothHolomorphicOn A v Ω ∧
      KPCutoffSource.ChartSobolevHolomorphicOn A v Ω := by
  subst m
  have hgg : g' = g := funext (fun s => funext (hg s))
  have hvv : v' = v := funext (fun s => funext (hv s))
  simpa [hgg, hvv] using H

private theorem allCusp_closedBall_transport {n m : ℕ} (h : n = m)
    (A : KPContLocalNorm.LocalBall m) (V : Set (KPContLocalNorm.Space m))
    (V' : Set (KPContLocalNorm.Space n))
    (hV : ∀ x, cast (congrArg KPContLocalNorm.Space h.symm) x ∈ V' ↔ x ∈ V)
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ V) :
    Metric.closedBall
      (cast (congrArg KPContLocalNorm.LocalBall h.symm) A).center
      (cast (congrArg KPContLocalNorm.LocalBall h.symm) A).radius ⊆ V' := by
  subst m
  intro x hx
  exact (hV x).mpr (hA hx)

private theorem allCusp_sectionFields_injective
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
    {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
    {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
    {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
    (v w : KPContSectorSmoothFramesSupport.Sections F ζ hζ U R P H)
    (h : ∀ (a : KPContActualSectorSmoothTestModules.ActualChart (U := U) (H := H))
      (x : KPContCotangentOverlapRationalBranches.omega a),
      KPContActualSectorSmoothTestModules.sectionFields v a x =
        KPContActualSectorSmoothTestModules.sectionFields w a x) : v = w := by
  classical
  obtain ⟨A⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  funext i
  apply Subtype.ext
  funext z
  let p := (H.atlas U).components ⟨i, KPCuspSiegel.projection F
    (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) z⟩
  have hp : p ∈ ⋃ n, (A.chart n).baseDomain := by rw [A.covers]; trivial
  obtain ⟨n, y, hy⟩ := Set.mem_iUnion.mp hp
  have he : (H.atlas U).components
      ⟨(A.chart n).component, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H (A.chart n).component) y.val⟩ =
      (H.atlas U).components ⟨i, KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) z⟩ := by
    simpa only [KPContActualCotangentCountableShrinking.ShrunkChart.toBase, p,
      (H.atlas U).components_formula] using hy
  have he' := (H.atlas U).components.injective he
  have hi : (A.chart n).component = i := congrArg Sigma.fst he'
  let a := A.chart n
  let x : KPContCotangentOverlapRationalBranches.omega a :=
    KPContActualCotangentPieceHilbertSum.coordinates a y
  have hx := h a x
  have hl : KPContCotangentActualOverlap.labeledA
      (KPContCotangentActualOverlap.placeEquiv F ζ hζ) x.val = y.val := by
    funext k
    simp [x, KPContActualCotangentPieceHilbertSum.coordinates,
      KPContCotangentActualOverlap.labeledA, KPContCotangentActualOverlap.labeledAInv]
  have hvw : (v a.component).val y.val = (w a.component).val y.val := by
    simpa [KPContActualSectorSmoothTestModules.sectionFields,
      KPContCotangentActualGenuineTwistIsotropy.isotropyChart,
      KPContCotangentActualOverlap.LiftedChart.coefficient,
      KPContCotangentActualOverlap.ChartKind.representative, hl] using hx
  have hq : KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i)
      y.val = KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) z := by
    have heq : HEq (KPCuspSiegel.projection F
        (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H (A.chart n).component) y.val)
        (KPCuspSiegel.projection F
          (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H i) z) :=
      (Sigma.mk.inj he').2
    subst i
    exact eq_of_heq heq
  obtain ⟨γ, hγ⟩ := Quotient.exact hq
  have hvw' : (v i).val y.val = (w i).val y.val := by
    change (v (A.chart n).component).val y.val = (w (A.chart n).component).val y.val at hvw
    rw [hi] at hvw
    exact hvw
  change (γ : KPCuspArithmetic.PGL2 F) • z = y.val at hγ
  rw [← hγ, (v i).property.2 γ, (w i).property.2 γ] at hvw'
  exact mul_left_cancel₀ (Units.ne_zero _) hvw'

theorem kp_cont_actual_all_cusp_source
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_hR : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (hι : Function.Injective ι)
    (_hStage : KPContActualSphericalFlatStage.StageConclusions F ζ hζ C R P H U ι)
    (Ω : Set ℂ) (hΩopen : IsOpen Ω) (hΩ : Ω ⊆ KPContinuation.spectralDomain)
    (f : ℂ → S) (hf : DifferentiableOn ℂ f Ω)
    (T : ℝ) (hT : (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).threshold < T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T) :
    ∃ B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T,
      Nonempty (KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ) := by
  obtain ⟨B⟩ := kp_cont_actual_collar_buffer F ζ hζ
    (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H _hR T hT
  obtain ⟨D⟩ := kp_cont_actual_cutoff_smooth_descent F ζ hζ C R P H U _hR B ι hι
    _hStage Ω hΩ f hf χ
  have hloc := kp_cont_actual_cutoff_local_commutator F ζ hζ C R P H U _hR B ι hι
    _hStage Ω hΩ f hf χ D
  obtain ⟨HH⟩ := kp_cont_actual_commutator_hilbert_holomorphy F ζ hζ C R P H U _hR B ι hι
    _hStage Ω hΩopen hΩ f hf χ D
  obtain ⟨RF⟩ := (kp_cont_actual_chart_restriction_density F ζ hζ
    (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H _hR).2
  have hdist := kp_cont_actual_cutoff_distribution_equation F ζ hζ C R P H U _hR B ι hι
    _hStage Ω hΩ hΩopen f hf χ D
  let h : ℂ → KPContActualAllCuspSource.Sector F ζ hζ C R P H U := fun s => HH.J_L (HH.g s)
  refine ⟨B, ⟨{ descent := D,
                 compact_collars := B.compact_collars,
                 support := D.support,
                 local_equation := ?_,
                 test_metric := ?_,
                 h := h,
                 hilbert_holomorphic := HH.hilbert_holomorphic,
                 source_memLp := ?_,
                 source_ae := ?_,
                 line_representative := ?_,
                 restrictions := RF,
                 local_holomorphy := ?_,
                 restriction_ae := ?_,
                 distribution := ?_,
                 pairing_holomorphy := ?_ }⟩⟩
  · intro s hs i z
    have hh := congrArg (fun w : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U =>
      (w.val i).val z) (hloc.equation s hs)
    change KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
        ((D.cutoff s).val i).val z -
      KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s *
        ((D.cutoff s).val i).val z = ((D.commutator s).val i).val z at hh
    exact hh
  · intro φ
    have heq : KPCuspCutoffGraph.localLaplacianSection F ζ hζ H.totallyComplex
        (KPContActualAllCuspSource.level F ζ hζ C R P H U)
        (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U))
        ⟨φ.val, φ.property.1⟩ =
        (KPContActualCutoffLocalCommutator.Δloc F ζ hζ C R P H U
          (KPContActualAllCuspSource.testSection F ζ hζ C R P H U φ)).val := by
      apply allCusp_sectionFields_injective
      intro a x
      rw [KPContActualPartitionPairing.canonical_laplacian_chart,
        KPContActualCutoffLocalCommutator.localLaplacian_chart]
      rfl
    intro i z
    exact congrArg (fun w => (w i).val z) heq
  · intro s hs
    exact (MeasureTheory.Lp.memLp (HH.J_L (HH.g s) :
      KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R
        (KPContActualAllCuspSource.level F ζ hζ C R P H U))).ae_eq (HH.inclusion s hs)
  · intro s hs
    exact HH.inclusion s hs
  · intro s hs
    obtain ⟨b, hb1, hb2, hb3, _hb4⟩ := HH.representative s hs
    refine ⟨b, hb1, ?_, hb3⟩
    show KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b = HH.J_L (HH.g s)
    have hto := KPContSectorLineL2Isometry.sectorLineIsometry_toSector F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b
    have hsym := congrArg (KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm hto
    simp only [LinearIsometryEquiv.symm_apply_apply] at hsym
    rw [show KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b =
      KPContSectorLineL2Isometry.toSector F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
        (KPContSectorLineL2Isometry.borelS F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b) from rfl, hsym, ← hb2]
    simp
  · intro i x O m A hA
    obtain ⟨ε, rfl⟩ := Quotient.mk_surjective m
    let q : KPContActualCutoffChartJetHolomorphy.Chart F ζ hζ C R P H U i :=
      { kind := .orbifold x O
        places := KPContCotangentActualOverlap.placeEquiv F ζ hζ
        splitting := fun _ => ε
        splitting_locallyConstant := IsLocallyConstant.const ε }
    let hd : KPContCotangentActualOverlap.d F = KPCuspLogShape.dimension F :=
      (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm
    let hn : KPContActualCutoffChartJetHolomorphy.dimension F = KPCuspLogShape.dimension F * 3 :=
      congrArg (fun n => n * 3) hd
    let A' : KPContLocalNorm.LocalBall (KPContActualCutoffChartJetHolomorphy.dimension F) :=
      cast (congrArg KPContLocalNorm.LocalBall hn.symm) A
    have hcoord (p : KPContLocalNorm.Space (KPCuspLogShape.dimension F * 3)) :
        KPContCotangentActualOverlap.labeledA q.places
          (KPContActualCutoffChartJetHolomorphy.coordinates F
            (cast (congrArg KPContLocalNorm.Space hn.symm) p)) =
          KPContActualChartRestrictionDensity.coordinates F p := by
      exact allCusp_coordinate_reindex hd p
    have hdom (p : KPContLocalNorm.Space (KPCuspLogShape.dimension F * 3)) :
        cast (congrArg KPContLocalNorm.Space hn.symm) p ∈
          KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U q ↔
        p ∈ KPContActualChartRestrictionDensity.chartDomain F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H i x O := by
      change KPContCotangentActualOverlap.labeledA q.places
        (KPContActualCutoffChartJetHolomorphy.coordinates F _) ∈ O.neighborhood ↔ _
      rw [hcoord]
      rfl
    have hA' : Metric.closedBall A'.center A'.radius ⊆
        KPContActualCutoffChartJetHolomorphy.chartDomain F ζ hζ C R P H U q :=
      allCusp_closedBall_transport hn A _ _ hdom hA
    have hj := kp_cont_actual_cutoff_chart_jet_holomorphy F ζ hζ C R P H U _hR B ι hι
      _hStage Ω hΩ hΩopen f hf χ D i q A' hA'
    have hsob := kp_cont_actual_commutator_chart_sobolev_holomorphy F ζ hζ C R P H U _hR B
      ι hι _hStage Ω hΩ hΩopen f hf χ D i q A' hA'
    have hframe (w : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
        (p : KPContLocalNorm.Space (KPCuspLogShape.dimension F * 3)) :
        KPContActualCutoffChartJetHolomorphy.framePullback F ζ hζ C R P H U q w
          (cast (congrArg KPContLocalNorm.Space hn.symm) p) =
          KPContActualAllCuspSource.chartCoefficient F ζ hζ C R P H U w i
            (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ
              (KPContActualAllCuspSource.level F ζ hζ C R P H U) ε) p := by
      unfold KPContActualAllCuspSource.chartCoefficient
      rw [KPContActualChartRestrictionDensity.frameCoefficient_class]
      have hS : KPContSectorScalarLineAlgebra.S F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
          ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
            (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm w).val = w.val := by
        rw [← KPContSectorSmoothFramesSupport.smoothS_apply]
        simp
      rw [hS]
      simp only [KPContActualCutoffChartJetHolomorphy.framePullback,
        KPContCotangentActualOverlap.LiftedChart.coefficient, q,
        KPContCotangentActualOverlap.ChartKind.representative, one_smul]
      rw [hcoord]
      rfl
    apply allCusp_chart_transport hn A _ _
      (KPContActualCutoffChartJetHolomorphy.pullback F ζ hζ C R P H U ι B Ω f χ D q false)
      (KPContActualCutoffChartJetHolomorphy.pullback F ζ hζ C R P H U ι B Ω f χ D q true) Ω
    · intro s p
      exact hframe (D.cutoff s) p
    · intro s p
      exact hframe (D.commutator s) p
    · exact ⟨hj.on_ball false, hj.on_ball true, hsob⟩
  · intro i x O m A hA s hs
    obtain ⟨b, _hb1, hb2, hb3, _hb4⟩ := HH.representative s hs
    have hb : KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b = h s := by
      show KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b = HH.J_L (HH.g s)
      have hto := KPContSectorLineL2Isometry.sectorLineIsometry_toSector F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b
      have hsym := congrArg (KPContSectorLineL2Isometry.sectorLineIsometry F ζ hζ
        (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm hto
      simp only [LinearIsometryEquiv.symm_apply_apply] at hsym
      rw [show KPContSectorLineL2Isometry.scalarEmbedding F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b =
        KPContSectorLineL2Isometry.toSector F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
          (KPContSectorLineL2Isometry.borelS F ζ hζ
            (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b) from rfl, hsym, ← hb2]
      simp
    obtain ⟨_hmem, hae⟩ := RF.representative i x O m A hA (h s) b hb
    filter_upwards [hae] with p hp
    rw [hp]
    have hS : KPContSectorScalarLineAlgebra.S F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H b.val =
        KPContSectorScalarLineAlgebra.S F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
          ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
            (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm
              (D.commutator s)).val := by
      rw [show KPContSectorScalarLineAlgebra.S F ζ hζ
            (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
            ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
              (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm
                (D.commutator s)).val = (D.commutator s).val from by
        rw [← KPContSectorSmoothFramesSupport.smoothS_apply F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
          ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
            (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm
              (D.commutator s))]
        simp]
      exact hb3
    unfold KPContActualAllCuspSource.chartCoefficient
    simp only [KPContActualChartRestrictionDensity.frameCoefficient]
    rw [hS]
  · intro s hs φ
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hdist.pairings.cutoff_laplacian_tests φ).covered_integrable s hs
    · exact (hdist.pairings.cutoff_tests φ).covered_integrable s hs
    · exact (hdist.pairings.commutator_tests φ).covered_integrable s hs
    · exact hdist.covered_equation s hs φ
  · intro φ
    refine ⟨?_, ?_, ?_⟩
    · exact (hdist.pairings.cutoff_laplacian_tests φ).covered_holomorphic
    · exact (hdist.pairings.cutoff_tests φ).covered_holomorphic
    · exact (hdist.pairings.commutator_tests φ).covered_holomorphic

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspidalOrthogonality.CommutatorFibers
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.IncomingFiberOrthogonality

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)
local notation "K" => KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a
local notation "μ" => KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U

def frameFiber (u : Smooth) (b : KPCuspCharts.Shape F) (t : ℝ) (q : K) : ℂ :=
  KPContActualCutoffSmoothDescent.frameValue F ζ hζ C R P H U u a ((Quotient.out q,b),t)

def AllCuspMeanZero (u : Smooth) : Prop :=
  ∀ a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U,
    ∀ b t, ∫ q, frameFiber F ζ hζ C R P H U a u b t q
      ∂KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a = 0

private theorem frame_horizontal (u : Smooth) (b : KPCuspCharts.Shape F) (t : ℝ) :
    (fun x : KPCuspCharts.Horizontal F =>
      KPContActualCutoffSmoothDescent.frameValue F ζ hζ C R P H U u a ((x,b),t)) ∈
      KPCuspGenuineMonodromy.horizontalSections (ζ := ζ) (hζ := hζ)
        (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a)
        (KPContFlatCuspIncomingEvaluation.Coefficient F ζ hζ C R P H U) := by
  constructor
  · intro x
    exact (KPContSectorSmoothFramesSupport.cuspCoefficient F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H u.val a.1 a.2 ((x,b),t)).property
  · intro l x
    have h := (KPContSectorSmoothFramesSupport.cuspCoefficient_transition F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H u.val a.1 a.2
      ((KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a).inclusion
        (Multiplicative.ofAdd l)) (x,b) t).1
    have he := KPMeanZeroWeightedEnergy.GapCoercivity.CrossSection.crossAction_inclusion
      (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a) l (x,b)
    rw [he] at h
    exact congrArg Subtype.val h

theorem frameFiber_mk (u : Smooth) (b : KPCuspCharts.Shape F) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) :
    frameFiber F ζ hζ C R P H U a u b t (QuotientAddGroup.mk x) =
      KPContActualCutoffSmoothDescent.frameValue F ζ hζ C R P H U u a ((x,b),t) := by
  let v := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).realization.symm
    ⟨_, frame_horizontal F ζ hζ C R P H U a u b t⟩
  have he (y : KPCuspCharts.Horizontal F) : v.val (QuotientAddGroup.mk y) =
      KPContActualCutoffSmoothDescent.frameValue F ζ hζ C R P H U u a ((y,b),t) := by
    have hh := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).realization_formula v y
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm
  unfold frameFiber
  rw [← he]
  have hq : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x : K)) : K) =
      QuotientAddGroup.mk x := Quotient.out_eq _
  rw [hq]
  exact he x

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)

theorem commutator_frameFiber_eq_constant (s : ℂ) (hs : s ∈ Ω)
    (b : KPCuspCharts.Shape F) (t : ℝ) (ht : B.τ < t) (q : K) :
    frameFiber F ζ hζ C R P H U a (source.descent.commutator s) b t q =
      KPCutoffSource.incomingCommutatorMultiplier (Module.finrank ℚ F / 2)
        (χ a).toFun s t *
        (KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s (f s) t b).val 0 := by
  rw [frameFiber, source.descent.commutator_frame s hs a ((Quotient.out q,b),t) ht]
  congr 1

theorem commutator_fiber_pairing_eq_zero (s : ℂ) (hs : s ∈ Ω)
    (u : Smooth) (hu : AllCuspMeanZero F ζ hζ C R P H U u)
    (b : KPCuspCharts.Shape F) (t : ℝ) (ht : B.τ < t) :
    (∫ q, frameFiber F ζ hζ C R P H U a (source.descent.commutator s) b t q *
      star (frameFiber F ζ hζ C R P H U a u b t q) ∂μ) = 0 := by
  simp_rw [commutator_frameFiber_eq_constant F ζ hζ C R P H U a ι B Ω f χ source s hs b t ht]
  rw [integral_const_mul]
  have hav : (∫ q, star (frameFiber F ζ hζ C R P H U a u b t q) ∂μ) = 0 := by
    simpa only [map_zero, starRingEnd_apply] using
      (integral_conj (f := frameFiber F ζ hζ C R P H U a u b t)).trans
        (congrArg (starRingEnd ℂ) (hu a b t))
  rw [hav, mul_zero]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.IncomingFiberOrthogonality

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspidalOrthogonality.CentralAveraging
section






noncomputable section
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
local instance : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _

theorem integral_central_average (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Integrable g (coveredMeasure F ζ hζ R U)) :
    (∫ v, (3 : ℂ)⁻¹ * ∑ ε : rootsOfUnity 3 F, g (z F ζ hζ U ε v)
      ∂coveredMeasure F ζ hζ R U) = ∫ v, g v ∂coveredMeasure F ζ hζ R U := by
  have hmp (ε : rootsOfUnity 3 F) :=
    KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε
  have hi (ε : rootsOfUnity 3 F) : Integrable (fun v => g (z F ζ hζ U ε v))
      (coveredMeasure F ζ hζ R U) :=
    (hmp ε).integrable_comp_of_integrable hg
  rw [integral_const_mul, integral_finsetSum _ (fun ε _ => hi ε)]
  have he (ε : rootsOfUnity 3 F) :
      (∫ v, g (z F ζ hζ U ε v) ∂coveredMeasure F ζ hζ R U) =
        ∫ v, g v ∂coveredMeasure F ζ hζ R U :=
    (hmp ε).integral_comp (z F ζ hζ U ε).measurableEmbedding g
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    KPContSectorFiniteOrbitIntegral.card_cubic_center F ζ hζ, nsmul_eq_mul]
  norm_num
  ring

def centralComplexAverage (g : CoveredSpherical F ζ hζ U → ℂ) :
    CoveredSpherical F ζ hζ U → ℂ :=
  fun v => (3 : ℂ)⁻¹ * ∑ ε : rootsOfUnity 3 F, g (z F ζ hζ U ε v)

 theorem centralComplexAverage_invariant (g : CoveredSpherical F ζ hζ U → ℂ)
    (ε : rootsOfUnity 3 F) (v : CoveredSpherical F ζ hζ U) :
    centralComplexAverage F ζ hζ U g (z F ζ hζ U ε v) =
      centralComplexAverage F ζ hζ U g v := by
  unfold centralComplexAverage
  congr 1
  calc
    _ = ∑ δ : rootsOfUnity 3 F, g (z F ζ hζ U (δ * ε) v) := by
      apply Finset.sum_congr rfl
      intro δ _
      congr 1
      exact (mul_smul δ ε v).symm
    _ = _ := Equiv.sum_comp (Equiv.mulRight ε) (fun δ => g (z F ζ hζ U δ v))

 theorem centralComplexAverage_measurable (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Measurable g) : Measurable (centralComplexAverage F ζ hζ U g) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro ε _
  exact hg.comp (z F ζ hζ U ε).continuous.measurable

 theorem centralComplexAverage_integrable (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Integrable g (coveredMeasure F ζ hζ R U)) :
    Integrable (centralComplexAverage F ζ hζ U g) (coveredMeasure F ζ hζ R U) := by
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro ε _
  exact (KPContSectorCentralHaarInvariance.z_measurePreserving F ζ hζ R U ε).integrable_comp_of_integrable hg

private theorem complex_measurable_iff_comp_q
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ) :
    Measurable a ↔ Measurable (a ∘ q F ζ hζ U) := by
  have hmap := Continuous.map_borel_eq
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U)
    (KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U)
  change @Measurable _ _ (borel (KPFiniteCuspAtlas.rawXU F ζ hζ U)) _ a ↔
    @Measurable _ _ (borel (CoveredSpherical F ζ hζ U)) _ (a ∘ q F ζ hζ U)
  rw [measurable_iff_le_map, measurable_iff_le_map, ← hmap, MeasurableSpace.map_comp]

 theorem exists_complex_borel_descent (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Measurable g) :
    ∃ a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ,
      Measurable a ∧ ∀ v, a (q F ζ hζ U v) = centralComplexAverage F ζ hζ U g v := by
  have hm := centralComplexAverage_measurable F ζ hζ U g hg
  have hfiber : ∀ v w, q F ζ hζ U v = q F ζ hζ U w →
      centralComplexAverage F ζ hζ U g v = centralComplexAverage F ζ hζ U g w := by
    intro v w hvw
    obtain ⟨ε, rfl⟩ :=
      (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ U v w).mp hvw
    exact (centralComplexAverage_invariant F ζ hζ U g ε v).symm
  obtain ⟨b, hb⟩ :=
    (KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U).hasRightInverse
  refine ⟨fun x => centralComplexAverage F ζ hζ U g (b x), ?_, ?_⟩
  · rw [complex_measurable_iff_comp_q F ζ hζ U]
    have he : (fun x => centralComplexAverage F ζ hζ U g (b x)) ∘ q F ζ hζ U =
        centralComplexAverage F ζ hζ U g := by
      funext v
      exact hfiber _ _ (hb _)
    rw [he]
    exact hm
  · intro v
    exact hfiber _ _ (hb _)

 theorem integral_complex_borel_descent
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Integrable g (coveredMeasure F ζ hζ R U))
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ) (ha : Measurable a)
    (he : ∀ v, a (q F ζ hζ U v) = centralComplexAverage F ζ hζ U g v) :
    (∫ v, g v ∂coveredMeasure F ζ hζ R U) =
      ∫ b, a b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U := by
  rw [← map_q_coveredMeasure F ζ hζ R P U,
    integral_map (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable.aemeasurable ha.aestronglyMeasurable]
  simp_rw [he]
  exact (integral_central_average F ζ hζ R U g hg).symm

 theorem complex_borel_descent_integrable
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Integrable g (coveredMeasure F ζ hζ R U))
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ) (ha : Measurable a)
    (he : ∀ v, a (q F ζ hζ U v) = centralComplexAverage F ζ hζ U g v) :
    Integrable a (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) := by
  rw [← map_q_coveredMeasure F ζ hζ R P U]
  apply (integrable_map_measure ha.aestronglyMeasurable
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable.aemeasurable).mpr
  simp_rw [Function.comp_def, he]
  exact centralComplexAverage_integrable F ζ hζ R U g hg

 theorem complex_borel_descent_zero_off
    (g : CoveredSpherical F ζ hζ U → ℂ)
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℂ)
    (he : ∀ v, a (q F ζ hζ U v) = centralComplexAverage F ζ hζ U g v)
    (E : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hE : ∀ v, q F ζ hζ U v ∉ E → g v = 0) :
    ∀ b, b ∉ E → a b = 0 := by
  intro b hb
  obtain ⟨v,rfl⟩ := KPContSectorQuotientRelationsComparison.q_surjective F ζ hζ U b
  rw [he]
  unfold centralComplexAverage
  have hz (ε : rootsOfUnity 3 F) : g (z F ζ hζ U ε v) = 0 := by
    apply hE
    simpa only [q_z] using hb
  simp_rw [hz]
  simp
end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport
open KPMsFixedHaarDisintegration
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : SphericalTransport F ζ hζ)
variable (H : AllLevels F ζ hζ R P)
variable (U : Level F ζ hζ)
local notation "A" => H.atlas U
local notation "D" => H.disintegration U

def cuspKernel : Kernel (Omega A) (CrossSection A) where
  toFun := (H.disintegration U).unipotent
  measurable' := Measure.measurable_of_measurable_coe _ (H.disintegration U).measurable_kernel

instance : IsMarkovKernel (cuspKernel F ζ hζ R P H U) where
  isProbabilityMeasure ω := (H.disintegration U).probability_unipotent ω

def cuspRadial (Y : ℝ) : Measure (Set.Ioi Y) :=
  Measure.comap (Subtype.val : Set.Ioi Y → ℝ) radialMeasure

 theorem sigmaFinite_comap {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (f : X → Z) (hf : MeasurableEmbedding f) (ν : Measure Z) [SigmaFinite ν] :
    SigmaFinite (ν.comap f) := by
  apply Measure.sigmaFinite_of_countable (Set.countable_range (fun n : ℕ => f ⁻¹' spanningSets ν n))
  · rintro _ ⟨n, rfl⟩
    rw [hf.comap_apply]
    exact lt_of_le_of_lt (measure_mono (Set.image_preimage_subset _ _)) (measure_spanningSets_lt_top ν n)
  · simp only [Set.sUnion_range, ← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]

instance (Y : ℝ) : SFinite (cuspRadial Y) := by
  unfold cuspRadial
  letI : SigmaFinite radialMeasure := by unfold radialMeasure; infer_instance
  letI := sigmaFinite_comap (Subtype.val : Set.Ioi Y → ℝ)
    (MeasurableEmbedding.subtype_coe isOpen_Ioi.measurableSet) radialMeasure
  infer_instance

def cuspJoint (Y : ℝ) : Measure (((Set.Ioi Y) × Omega A) × CrossSection A) :=
  ((H.disintegration U).beta Set.univ) • ((cuspRadial Y).prod (probability A (H.disintegration U).beta) ⊗ₘ
    (cuspKernel F ζ hζ R P H U).comap (fun p : Set.Ioi Y × Omega A => p.2) measurable_snd)

def cuspJointChart (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    ((Set.Ioi Y × Omega A) × CrossSection A) → Spherical F ζ hζ U :=
  fun p => (H.disintegration U).chart Y hY (p.2,p.1.1)

theorem cuspJointChart_measurable (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    Measurable (cuspJointChart F ζ hζ R P H U Y hY) := by
  exact ((H.disintegration U).measurable_chart Y hY).comp (measurable_snd.prodMk (measurable_fst.fst))

 theorem map_cuspJoint (Y : ℝ) (hY : AdmissibleCutoff A Y) :
    Measure.map (cuspJointChart F ζ hζ R P H U Y hY)
      (cuspJoint F ζ hζ R P H U Y) =
      (sphericalMeasure F ζ hζ R P U).restrict (cuspEnds A Y) := by
  letI := (H.disintegration U).probability_mass
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply (cuspJointChart_measurable F ζ hζ R P H U Y hY) hE]
  rw [← lintegral_indicator_one hE]
  change _ = ∫⁻ x in cuspEnds A Y, E.indicator (fun _ => 1) x ∂sphericalMeasure F ζ hζ R P U
  rw [(H.disintegration U).cusp_integral Y hY (E.indicator (fun _ => 1)) (measurable_const.indicator hE)]
  unfold cuspJoint
  rw [Measure.smul_apply, Measure.compProd_apply]
  rw [lintegral_prod]
  · congr 1
    apply lintegral_congr
    intro r
    apply lintegral_congr
    intro ω
    rw [Kernel.comap_apply]
    change (H.disintegration U).unipotent ω
      ((fun x : CrossSection A => (H.disintegration U).chart Y hY (x,r)) ⁻¹' E) = _
    have hxE : MeasurableSet ((fun x : CrossSection A => (H.disintegration U).chart Y hY (x,r)) ⁻¹' E) :=
      hE.preimage ((H.disintegration U).measurable_chart Y hY |>.comp (measurable_id.prodMk (measurable_const (a := r))))
    rw [← lintegral_indicator_one hxE]
    apply lintegral_congr
    intro x
    by_cases hx : (H.disintegration U).chart Y hY (x,r) ∈ E <;> simp [hx]
  · exact (Kernel.measurable_kernel_prodMk_left
      (hE.preimage (cuspJointChart_measurable F ζ hζ R P H U Y hY))).aemeasurable
  · exact hE.preimage (cuspJointChart_measurable F ζ hζ R P H U Y hY)

 theorem integral_cuspJoint (Y : ℝ)
    (f : ((Set.Ioi Y × Omega A) × CrossSection A) → ℂ)
    (hf : Integrable f (cuspJoint F ζ hζ R P H U Y)) :
    (∫ p, f p ∂cuspJoint F ζ hζ R P H U Y) =
      ((H.disintegration U).beta Set.univ).toReal *
        ∫ r, ∫ ω, ∫ x, f ((r,ω),x) ∂(H.disintegration U).unipotent ω
          ∂probability A (H.disintegration U).beta ∂cuspRadial Y := by
  letI := (H.disintegration U).probability_mass
  have hc0 := (H.disintegration U).positive_beta
  have hct : (H.disintegration U).beta Set.univ ≠ ⊤ := by
    letI := (H.disintegration U).finite_beta
    exact measure_ne_top _ _
  have hi : Integrable f ((cuspRadial Y).prod (probability A (H.disintegration U).beta) ⊗ₘ
      (cuspKernel F ζ hζ R P H U).comap (fun p : Set.Ioi Y × Omega A => p.2) measurable_snd) :=
    (integrable_smul_measure hc0 hct).mp hf
  unfold cuspJoint
  rw [integral_smul_measure, Measure.integral_compProd hi]
  simp_rw [Kernel.comap_apply]
  have hiter : Integrable (fun a : Set.Ioi Y × Omega A =>
      ∫ x, f (a,x) ∂(cuspKernel F ζ hζ R P H U) a.2)
      ((cuspRadial Y).prod (probability A (H.disintegration U).beta)) := by
    simpa [Kernel.prodMkLeft_apply, Kernel.comap_apply] using hi.integral_compProd
  rw [integral_prod _ hiter]
  rfl

 theorem integral_cusp_disintegration (Y : ℝ) (hY : AdmissibleCutoff A Y)
    (g : Spherical F ζ hζ U → ℂ)
    (hg : Integrable g ((sphericalMeasure F ζ hζ R P U).restrict (cuspEnds A Y))) :
    (∫ b in cuspEnds A Y, g b ∂sphericalMeasure F ζ hζ R P U) =
      ((H.disintegration U).beta Set.univ).toReal *
        ∫ r : Set.Ioi Y, ∫ ω, ∫ x, g ((H.disintegration U).chart Y hY (x,r))
          ∂(H.disintegration U).unipotent ω ∂probability A (H.disintegration U).beta ∂cuspRadial Y := by
  have hp : MeasurePreserving (cuspJointChart F ζ hζ R P H U Y hY)
      (cuspJoint F ζ hζ R P H U Y)
      ((sphericalMeasure F ζ hζ R P U).restrict (cuspEnds A Y)) :=
    ⟨cuspJointChart_measurable F ζ hζ R P H U Y hY, map_cuspJoint F ζ hζ R P H U Y hY⟩
  have hi := hp.integrable_comp_of_integrable hg
  rw [← hp.map_eq]
  rw [integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hg.aestronglyMeasurable)]
  exact integral_cuspJoint F ζ hζ R P H U Y _ hi

 theorem integral_cusp_eq_zero_of_kernel (Y : ℝ) (hY : AdmissibleCutoff A Y)
    (g : Spherical F ζ hζ U → ℂ)
    (hg : Integrable g ((sphericalMeasure F ζ hζ R P U).restrict (cuspEnds A Y)))
    (hzero : ∀ r : Set.Ioi Y, ∀ ω,
      (∫ x, g ((H.disintegration U).chart Y hY (x,r)) ∂(H.disintegration U).unipotent ω) = 0) :
    (∫ b in cuspEnds A Y, g b ∂sphericalMeasure F ζ hζ R P U) = 0 := by
  rw [integral_cusp_disintegration F ζ hζ R P H U Y hY g hg]
  simp_rw [hzero]
  simp
end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport

noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport
open KPMsFixedHaarDisintegration KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : SphericalTransport F ζ hζ) (H : AllLevels F ζ hζ R P) (U : Level F ζ hζ)
 theorem covered_integral_eq_zero_of_cusp_kernel (Y : ℝ)
    (hY : AdmissibleCutoff (H.atlas U) Y)
    (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Integrable g (coveredMeasure F ζ hζ R U))
    (hgm : Measurable g)
    (hsupp : ∀ v, q F ζ hζ U v ∉ cuspEnds (H.atlas U) Y → g v = 0)
    (hzero : ∀ a : Spherical F ζ hζ U → ℂ, Measurable a →
      (∀ v, a (q F ζ hζ U v) = centralComplexAverage F ζ hζ U g v) →
      ∀ r : Set.Ioi Y, ∀ ω,
        (∫ x, a ((H.disintegration U).chart Y hY (x,r)) ∂(H.disintegration U).unipotent ω) = 0) :
    (∫ v, g v ∂coveredMeasure F ζ hζ R U) = 0 := by
  obtain ⟨a,ha,he⟩ := exists_complex_borel_descent F ζ hζ U g hgm
  rw [integral_complex_borel_descent F ζ hζ R U P g hg a ha he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (complex_borel_descent_zero_off F ζ hζ U g a he _ hsupp)]
  exact integral_cusp_eq_zero_of_kernel F ζ hζ R P H U Y hY a
    ((complex_borel_descent_integrable F ζ hζ R U P g hg a ha he).restrict) (hzero a ha he)
end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField
open MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport
variable (F : Type) [Field F] [NumberField F]
variable (K L : AddSubgroup F) (hKL : K ≤ L)

def horizontalTorusMap : KPCuspCharts.Torus F K →+ KPCuspCharts.Torus F L :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by
    intro x hx
    obtain ⟨r,hr,he⟩ := AddSubgroup.mem_map.mp hx
    exact AddSubgroup.mem_map.mpr ⟨r,hKL hr,he⟩)

 theorem horizontalTorusMap_continuous : Continuous (horizontalTorusMap F K L hKL) := by
  apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk

 theorem horizontalTorusMap_surjective : Function.Surjective (horizontalTorusMap F K L hKL) := by
  apply QuotientAddGroup.map_surjective_of_surjective
  exact QuotientAddGroup.mk_surjective

 theorem horizontalTorusMap_probabilityHaar
    [BorelSpace (KPCuspCharts.Torus F K)] [BorelSpace (KPCuspCharts.Torus F L)]
    [LocallyCompactSpace (KPCuspCharts.Torus F L)]
    (μ : Measure (KPCuspCharts.Torus F K)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (ν : Measure (KPCuspCharts.Torus F L)) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    Measure.map (horizontalTorusMap F K L hKL) μ = ν := by
  have hc := horizontalTorusMap_continuous F K L hKL
  letI : (Measure.map (horizontalTorusMap F K L hKL) μ).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ _ hc
      (horizontalTorusMap_surjective F K L hKL)
  letI : IsProbabilityMeasure (Measure.map (horizontalTorusMap F K L hKL) μ) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

 theorem horizontalTorus_integral_eq_zero
    [BorelSpace (KPCuspCharts.Torus F K)] [BorelSpace (KPCuspCharts.Torus F L)]
    [LocallyCompactSpace (KPCuspCharts.Torus F L)]
    (μ : Measure (KPCuspCharts.Torus F K)) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (ν : Measure (KPCuspCharts.Torus F L)) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν]
    (g : KPCuspCharts.Torus F L → ℂ) (hg : Measurable g)
    (hzero : (∫ q, g (horizontalTorusMap F K L hKL q) ∂μ) = 0) :
    (∫ q, g q ∂ν) = 0 := by
  rw [← horizontalTorusMap_probabilityHaar F K L hKL μ ν,
    integral_map (horizontalTorusMap_continuous F K L hKL).measurable.aemeasurable hg.aestronglyMeasurable]
  exact hzero
end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContActualCutoffSmoothDescent
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "V" => level F ζ hζ C R P H U
local notation "A" => H.atlas V
local notation "D" => H.disintegration V
local notation "CS" => KPMsFixedHaarDisintegration.CrossSection A
local notation "X" => Covered F ζ hζ C R P H U
local instance : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _

theorem scalar_continuous (u : SmoothSections F ζ hζ C R P H U) :
    Continuous (scalar F ζ hζ C R P H U u) := by
  exact (KPContSectorLineL2Isometry.continuous_iff F ζ hζ V R P H u.val).mp
    (fun i => (u.property i).continuous)

theorem scalar_central (u : SmoothSections F ζ hζ C R P H U) (ε : rootsOfUnity 3 F) (v : X) :
    scalar F ζ hζ C R P H U u (z F ζ hζ V ε v) =
      (chi F ζ hζ ε : ℂ) * scalar F ζ hζ C R P H U u v := by
  exact ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ V R P H).symm u).val.property ε v

theorem pairing_centralAverage (u h : SmoothSections F ζ hζ C R P H U) (v : X) :
    Transport.centralComplexAverage F ζ hζ V
      (fun x => star (scalar F ζ hζ C R P H U u x) * scalar F ζ hζ C R P H U h x) v =
        star (scalar F ζ hζ C R P H U u v) * scalar F ζ hζ C R P H U h v := by
  unfold Transport.centralComplexAverage
  simp_rw [scalar_central]
  have hc (ε : rootsOfUnity 3 F) : star (chi F ζ hζ ε : ℂ) * (chi F ζ hζ ε : ℂ) = 1 := by
    rw [show star (chi F ζ hζ ε : ℂ) = (starRingEnd ℂ) (chi F ζ hζ ε : ℂ) from rfl,
      Complex.conj_mul', Circle.norm_coe]
    norm_num
  have he (ε : rootsOfUnity 3 F) :
      star ((chi F ζ hζ ε : ℂ) * scalar F ζ hζ C R P H U u v) *
        ((chi F ζ hζ ε : ℂ) * scalar F ζ hζ C R P H U h v) =
          star (scalar F ζ hζ C R P H U u v) * scalar F ζ hζ C R P H U h v := by
    rw [star_mul]
    calc
      _ = (star (chi F ζ hζ ε : ℂ) * (chi F ζ hζ ε : ℂ)) *
        (star (scalar F ζ hζ C R P H U u v) * scalar F ζ hζ C R P H U h v) := by ring
      _ = _ := by rw [hc,one_mul]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
    KPContSectorFiniteOrbitIntegral.card_cubic_center F ζ hζ,nsmul_eq_mul]
  norm_num
  ring

 theorem chart_pairing (u h : SmoothSections F ζ hζ C R P H U)
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ V → ℂ)
    (ha : ∀ v : X, a (q F ζ hζ V v) =
      star (scalar F ζ hζ C R P H U u v) * scalar F ζ hζ C R P H U h v)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (j : KPMsFixedHaarDisintegration.CuspIndex A) (p : KPCuspCharts.Cross F) (r : Set.Ioi Y) :
    a ((H.disintegration V).chart Y hY (⟨j,Quotient.mk _ p⟩,r)) =
      star (frameValue F ζ hζ C R P H U u j
        ((p.1,p.2 + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
          (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩),
            KPMsFixedHaarDisintegration.logHeight (F := F) r.val)) *
      frameValue F ζ hζ C R P H U h j
        ((p.1,p.2 + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
          (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩),
            KPMsFixedHaarDisintegration.logHeight (F := F) r.val) := by
  rw [(H.disintegration V).chart_formula]
  change a (KPContActualCollarBuffer.chartLift F ζ hζ V R P H j
    ((p.1,p.2 + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
      (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩),
        KPMsFixedHaarDisintegration.logHeight (F := F) r.val)) = _
  rw [← KPContActualCutoffSmoothDescent.coveredPoint_base F ζ hζ C R P H U j 1]
  rw [ha,scalar_coveredPoint,scalar_coveredPoint]
  simp

 theorem kernel_pairing_eq_zero
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ V R P H T)
    (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)
    (u : SmoothSections F ζ hζ C R P H U)
    (hu : IncomingFiberOrthogonality.AllCuspMeanZero F ζ hζ C R P H U u)
    (s : ℂ) (hs : s ∈ Ω)
    (a : KPFiniteCuspAtlas.rawXU F ζ hζ V → ℂ) (ha : Measurable a)
    (he : ∀ v : X, a (q F ζ hζ V v) =
      star (scalar F ζ hζ C R P H U u v) * scalar F ζ hζ C R P H U (source.descent.commutator s) v)
    (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
    (r : Set.Ioi Y) (ht : B.τ < KPMsFixedHaarDisintegration.logHeight (F := F) r.val)
    (ω : KPMsFixedHaarDisintegration.Omega A) :
    (∫ x, a ((H.disintegration V).chart Y hY (x,r)) ∂(H.disintegration V).unipotent ω) = 0 := by
  obtain ⟨j,b⟩ := ω
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨dn,hhaar,hprob,hmap⟩ := (H.disintegration V).fiber_formula j b
  let L := (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U j).L
  let K := KPCuspGenuineMonodromy.kernelLattice
    (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U j)
    (KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U j)
    (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U j)
  let μ := KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U j
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U j).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U j
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U j
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U j
  let G := KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U j
  letI : MeasurableSpace (KPCuspCharts.CrossQuotient F
    (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U j)) := borel _
  letI : BorelSpace (KPCuspCharts.CrossQuotient F
    (KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U j)) := ⟨rfl⟩
  obtain ⟨hdisc,_⟩ := G.lattice
  letI : DiscreteTopology (KPCuspCharts.translationLattice F L) := hdisc
  letI : IsClosed (KPCuspCharts.translationLattice F L : Set (KPCuspCharts.Horizontal F)) :=
    AddSubgroup.isClosed_of_discreteTopology
  letI : BorelSpace (KPCuspCharts.Torus F L) := QuotientAddGroup.borelSpace
  letI : CompactSpace (KPCuspCharts.Torus F L) := G.compact_torus
  letI := hhaar
  letI := hprob
  let π := Transport.horizontalTorusMap F K L
    (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U j).kernel_le
  have hπ : Measure.map π μ = dn :=
    Transport.horizontalTorusMap_probabilityHaar F K L _ μ dn
  have hf : Measurable (fun z : KPCuspCharts.Torus F L =>
      a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (z,b)⟩,r))) :=
    ha.comp ((H.disintegration V).measurable_chart Y hY |>.comp
      (((continuous_sigmaMk (i := j)).measurable.comp (G.atlas.continuous_lift.measurable.comp
        (measurable_id.prodMk measurable_const))).prodMk measurable_const))
  rw [hmap, integral_map]
  · rw [← hπ, integral_map (Transport.horizontalTorusMap_continuous F K L _).measurable.aemeasurable hf.aestronglyMeasurable]
    have hval (q : KPCuspCharts.Torus F K) :
      a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (π q,b)⟩,r)) =
        star (IncomingFiberOrthogonality.frameFiber F ζ hζ C R P H U j u
          (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
            (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩)
          (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) q) *
        IncomingFiberOrthogonality.frameFiber F ζ hζ C R P H U j (source.descent.commutator s)
          (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
            (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩)
          (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) q := by
      induction q using Quotient.inductionOn with | h x =>
        change a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (QuotientAddGroup.mk x,b)⟩,r)) = _
        rw [G.atlas.lift_formula]
        rw [chart_pairing F ζ hζ C R P H U u (source.descent.commutator s) a he]
        rw [IncomingFiberOrthogonality.frameFiber_mk,IncomingFiberOrthogonality.frameFiber_mk]
    change (∫ x, a ((H.disintegration V).chart Y hY (⟨j,G.atlas.lift (π x,b)⟩,r)) ∂μ) = 0
    simp_rw [hval]
    have hz := IncomingFiberOrthogonality.commutator_fiber_pairing_eq_zero
      F ζ hζ C R P H U j ι B Ω f χ source s hs u hu
      (b + KPMsFixedHaarDisintegration.sectionShape F H.totallyComplex
        (H.disintegration V).radial.slot ⟨r.val,lt_trans hY.1 r.property⟩)
      (KPMsFixedHaarDisintegration.logHeight (F := F) r.val) ht
    simpa only [mul_comm] using hz
  · exact ((continuous_sigmaMk (i := j)).measurable.comp (G.atlas.continuous_lift.measurable.comp
      (measurable_id.prodMk measurable_const))).aemeasurable
  · exact (ha.comp ((H.disintegration V).measurable_chart Y hY |>.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable

 theorem logHeight_exp (t : ℝ) (hd : 0 < KPCuspLogShape.dimension F) :
    KPMsFixedHaarDisintegration.logHeight (F := F)
      (Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t)) = t := by
  unfold KPMsFixedHaarDisintegration.logHeight
  rw [Real.log_exp]
  field_simp

 theorem logHeight_gt (Y : ℝ) (hY : 0 < Y) (r : Set.Ioi Y)
    (hd : 0 < KPCuspLogShape.dimension F) :
    KPMsFixedHaarDisintegration.logHeight (F := F) Y <
      KPMsFixedHaarDisintegration.logHeight (F := F) r.val := by
  unfold KPMsFixedHaarDisintegration.logHeight
  apply div_lt_div_of_pos_right
  · exact Real.strictMonoOn_log hY (lt_trans hY r.property) r.property
  · positivity

 theorem source_proof
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ V R P H T)
    (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)
    (u : SmoothSections F ζ hζ C R P H U)
    (u_H : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hu_H : ((u_H.val : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V) : X → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F ζ hζ C R P H U] scalar F ζ hζ C R P H U u)
    (hu : IncomingFiberOrthogonality.AllCuspMeanZero F ζ hζ C R P H U u)
    (s : ℂ) (hs : s ∈ Ω) : inner ℂ u_H (source.h s) = 0 := by
  let m := KPContActualAllCuspSource.measure F ζ hζ C R P H U
  let v := source.descent.commutator s
  let g : X → ℂ := fun x => star (scalar F ζ hζ C R P H U u x) * scalar F ζ hζ C R P H U v x
  have hint : Integrable g m := by
    apply (L2.integrable_inner u_H.val (source.h s).val).congr
    filter_upwards [hu_H, source.source_ae s hs] with x hx hy
    simp only [hx,hy,RCLike.inner_apply]
    exact mul_comm _ _
  change inner ℂ u_H.val (source.h s).val = _
  rw [L2.inner_def]
  have hpair : (∫ x, inner ℂ (u_H.val x) ((source.h s).val x) ∂m) = ∫ x,g x ∂m := by
    apply integral_congr_ae
    filter_upwards [hu_H, source.source_ae s hs] with x hx hy
    simp only [hx,hy,RCLike.inner_apply]
    exact mul_comm _ _
  rw [hpair]
  have hgm : Measurable g := ((scalar_continuous F ζ hζ C R P H U u).star.measurable).mul
    (scalar_continuous F ζ hζ C R P H U v).measurable
  let Y := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * B.τ)
  have hd : 0 < KPCuspLogShape.dimension F := by
    exact KPCuspCharts.positive_dimension F H.totallyComplex
  have hy : KPMsFixedHaarDisintegration.logHeight (F := F) Y = B.τ := logHeight_exp F B.τ hd
  have hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y :=
    ⟨Real.exp_pos _, by rw [hy]; exact B.chart_threshold_le⟩
  apply Transport.covered_integral_eq_zero_of_cusp_kernel F ζ hζ R P H V Y hY g hint hgm
  · intro x hx
    have hx' : ∀ j, x ∉ ends F ζ hζ C R P H U B j := by
      intro j hj
      apply hx
      unfold KPMsFixedHaarDisintegration.cuspEnds
      rw [hy]
      exact Set.mem_iUnion.mpr ⟨j,hj⟩
    exact mul_eq_zero_of_right _ (source.descent.off_ends s hs x hx').2
  · intro a ha he r ω
    have he' : ∀ x : X, a (q F ζ hζ V x) = g x := by
      intro x
      rw [he, pairing_centralAverage]
    exact kernel_pairing_eq_zero F ζ hζ C R P H U ι B Ω f χ source u hu s hs a ha he' Y hY r
      (by rw [← hy]; exact logHeight_gt F Y hY.1 r hd) ω
end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge

noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
variable (Ω : Set ℂ) (f : ℂ → S)
variable (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)

theorem source_inner_eq_zero
    (u : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
    (u_H : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hu_H : ((u_H.val : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R
        (KPContActualAllCuspSource.level F ζ hζ C R P H U)) :
        KPContActualAllCuspSource.Covered F ζ hζ C R P H U → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F ζ hζ C R P H U]
        KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U u)
    (hu : IncomingFiberOrthogonality.AllCuspMeanZero F ζ hζ C R P H U u)
    (s : ℂ) (hs : s ∈ Ω) : inner ℂ u_H (source.h s) = 0 := by
  exact Bridge.source_proof F ζ hζ C R P H U ι B Ω f χ source u u_H hu_H hu s hs

end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality

end
end
end
end
end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.ResidualCommutator.CuspPairingDisintegration
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped Classical NumberField ENNReal Topology
open MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport
open KPMsFixedHaarDisintegration KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : SphericalTransport F ζ hζ) (H : AllLevels F ζ hζ R P) (U : Level F ζ hζ)
 theorem covered_integral_cusp_disintegration (Y : ℝ)
    (hY : AdmissibleCutoff (H.atlas U) Y)
    (g : CoveredSpherical F ζ hζ U → ℂ)
    (hg : Integrable g (coveredMeasure F ζ hζ R U))
    (hgm : Measurable g)
    (hsupp : ∀ v, q F ζ hζ U v ∉ cuspEnds (H.atlas U) Y → g v = 0)
    : ∃ a : Spherical F ζ hζ U → ℂ, Measurable a ∧
      (∀ v, a (q F ζ hζ U v) = centralComplexAverage F ζ hζ U g v) ∧
      (∫ v, g v ∂coveredMeasure F ζ hζ R U) =
        ((H.disintegration U).beta Set.univ).toReal *
          ∫ r : Set.Ioi Y, ∫ ω, ∫ x, a ((H.disintegration U).chart Y hY (x,r))
            ∂(H.disintegration U).unipotent ω ∂probability (H.atlas U) (H.disintegration U).beta
            ∂cuspRadial Y := by
  obtain ⟨a,ha,he⟩ := exists_complex_borel_descent F ζ hζ U g hgm
  refine ⟨a,ha,he,?_⟩
  rw [integral_complex_borel_descent F ζ hζ R U P g hg a ha he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (complex_borel_descent_zero_off F ζ hζ U g a he _ hsupp)]
  exact integral_cusp_disintegration F ζ hζ R P H U Y hY a
    ((complex_borel_descent_integrable F ζ hζ R U P g hg a ha he).restrict)

end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Transport
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContActualCutoffSmoothDescent
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "V" => level F ζ hζ C R P H U
local notation "A" => H.atlas V
local notation "D" => H.disintegration V
local notation "CS" => KPMsFixedHaarDisintegration.CrossSection A
local notation "X" => Covered F ζ hζ C R P H U
local instance : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _

 theorem source_pairing_cusp_disintegration
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ V R P H T)
    (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)
    (u : SmoothSections F ζ hζ C R P H U)
    (u_H : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hu_H : ((u_H.val : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V) : X → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F ζ hζ C R P H U] scalar F ζ hζ C R P H U u)
    (s : ℂ) (hs : s ∈ Ω) :
    ∃ (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
      (a : KPMsFixedHaarDisintegration.Spherical F ζ hζ V → ℂ),
      Measurable a ∧
      (∀ x : X, a (q F ζ hζ V x) =
        star (scalar F ζ hζ C R P H U u x) *
          scalar F ζ hζ C R P H U (source.descent.commutator s) x) ∧
      inner ℂ u_H (source.h s) =
        ((H.disintegration V).beta Set.univ).toReal *
          ∫ r : Set.Ioi Y, ∫ ω, ∫ x, a ((H.disintegration V).chart Y hY (x,r))
            ∂(H.disintegration V).unipotent ω
            ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta
            ∂Transport.cuspRadial Y := by
  let m := KPContActualAllCuspSource.measure F ζ hζ C R P H U
  let v := source.descent.commutator s
  let g : X → ℂ := fun x => star (scalar F ζ hζ C R P H U u x) * scalar F ζ hζ C R P H U v x
  have hint : Integrable g m := by
    apply (L2.integrable_inner u_H.val (source.h s).val).congr
    filter_upwards [hu_H, source.source_ae s hs] with x hx hy
    simp only [hx,hy,RCLike.inner_apply]
    exact mul_comm _ _
  have hpair : (∫ x, inner ℂ (u_H.val x) ((source.h s).val x) ∂m) = ∫ x,g x ∂m := by
    apply integral_congr_ae
    filter_upwards [hu_H, source.source_ae s hs] with x hx hy
    simp only [hx,hy,RCLike.inner_apply]
    exact mul_comm _ _
  have hgm : Measurable g := ((scalar_continuous F ζ hζ C R P H U u).star.measurable).mul
    (scalar_continuous F ζ hζ C R P H U v).measurable
  let Y := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * B.τ)
  have hd : 0 < KPCuspLogShape.dimension F := by
    exact KPCuspCharts.positive_dimension F H.totallyComplex
  have hy : KPMsFixedHaarDisintegration.logHeight (F := F) Y = B.τ := logHeight_exp F B.τ hd
  have hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y :=
    ⟨Real.exp_pos _, by rw [hy]; exact B.chart_threshold_le⟩
  obtain ⟨a,ha,he,hi⟩ := Transport.covered_integral_cusp_disintegration
    F ζ hζ R P H V Y hY g hint hgm (by
      intro x hx
      have hx' : ∀ j, x ∉ ends F ζ hζ C R P H U B j := by
        intro j hj
        apply hx
        unfold KPMsFixedHaarDisintegration.cuspEnds
        rw [hy]
        exact Set.mem_iUnion.mpr ⟨j,hj⟩
      exact mul_eq_zero_of_right _ (source.descent.off_ends s hs x hx').2)
  refine ⟨Y,hY,a,ha,?_,?_⟩
  · intro x
    rw [he,pairing_centralAverage]
  · change inner ℂ u_H.val (source.h s).val = _
    rw [L2.inner_def,hpair]
    exact hi

end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspPairings.ExactDisintegration
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge
open KPContSectorCoveredQuotientVocabulary KPContSectorFixedPushforwardSupport
open KPContActualCutoffSmoothDescent
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "V" => level F ζ hζ C R P H U
local notation "A" => H.atlas V
local notation "D" => H.disintegration V
local notation "CS" => KPMsFixedHaarDisintegration.CrossSection A
local notation "X" => Covered F ζ hζ C R P H U
local instance exactDisintegrationRoots : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _

 theorem source_pairing_cusp_disintegration_exact
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    {T : ℝ} (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ V R P H T)
    (Ω : Set ℂ) (f : ℂ → S)
    (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι B Ω f χ)
    (u : SmoothSections F ζ hζ C R P H U)
    (u_H : KPContActualAllCuspSource.Sector F ζ hζ C R P H U)
    (hu_H : ((u_H.val : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R V) : X → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F ζ hζ C R P H U] scalar F ζ hζ C R P H U u)
    (s : ℂ) (hs : s ∈ Ω) :
    ∃ (Y : ℝ) (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y)
      (a : KPMsFixedHaarDisintegration.Spherical F ζ hζ V → ℂ),
      Y = Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * B.τ) ∧
      Measurable a ∧
      (∀ x : X, a (q F ζ hζ V x) =
        star (scalar F ζ hζ C R P H U u x) *
          scalar F ζ hζ C R P H U (source.descent.commutator s) x) ∧
      inner ℂ u_H (source.h s) =
        ((H.disintegration V).beta Set.univ).toReal *
          ∫ r : Set.Ioi Y, ∫ ω, ∫ x, a ((H.disintegration V).chart Y hY (x,r))
            ∂(H.disintegration V).unipotent ω
            ∂KPMsFixedHaarDisintegration.probability A (H.disintegration V).beta
            ∂Transport.cuspRadial Y := by
  let m := KPContActualAllCuspSource.measure F ζ hζ C R P H U
  let v := source.descent.commutator s
  let g : X → ℂ := fun x => star (scalar F ζ hζ C R P H U u x) * scalar F ζ hζ C R P H U v x
  have hint : Integrable g m := by
    apply (L2.integrable_inner u_H.val (source.h s).val).congr
    filter_upwards [hu_H, source.source_ae s hs] with x hx hy
    simp only [hx,hy,RCLike.inner_apply]
    exact mul_comm _ _
  have hpair : (∫ x, inner ℂ (u_H.val x) ((source.h s).val x) ∂m) = ∫ x,g x ∂m := by
    apply integral_congr_ae
    filter_upwards [hu_H, source.source_ae s hs] with x hx hy
    simp only [hx,hy,RCLike.inner_apply]
    exact mul_comm _ _
  have hgm : Measurable g := ((scalar_continuous F ζ hζ C R P H U u).star.measurable).mul
    (scalar_continuous F ζ hζ C R P H U v).measurable
  let Y := Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * B.τ)
  have hd : 0 < KPCuspLogShape.dimension F := by
    exact KPCuspCharts.positive_dimension F H.totallyComplex
  have hy : KPMsFixedHaarDisintegration.logHeight (F := F) Y = B.τ := logHeight_exp F B.τ hd
  have hY : KPMsFixedHaarDisintegration.AdmissibleCutoff A Y :=
    ⟨Real.exp_pos _, by rw [hy]; exact B.chart_threshold_le⟩
  obtain ⟨a,ha,he,hi⟩ := Transport.covered_integral_cusp_disintegration
    F ζ hζ R P H V Y hY g hint hgm (by
      intro x hx
      have hx' : ∀ j, x ∉ ends F ζ hζ C R P H U B j := by
        intro j hj
        apply hx
        unfold KPMsFixedHaarDisintegration.cuspEnds
        rw [hy]
        exact Set.mem_iUnion.mpr ⟨j,hj⟩
      exact mul_eq_zero_of_right _ (source.descent.off_ends s hs x hx').2)
  refine ⟨Y,hY,a,rfl,ha,?_,?_⟩
  · intro x
    rw [he,pairing_centralAverage]
  · change inner ℂ u_H.val (source.h s).val = _
    rw [L2.inner_def,hpair]
    exact hi

end DedekindZetaZeroFree.KPGlobalResidualConstruction.SourceCuspidalOrthogonality.Bridge

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.Cubic.AllCuspProjection
section






noncomputable section
open scoped NumberField Classical
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S) (hι : Function.Injective ι)
variable (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
variable (s : ℂ) (hs : s ∈ KPContActualChamberNormalSeries.V)
include hι hf hs

theorem actual_projected_upper_constantTerm_eq
    (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U)
    (t : ℝ) (b : KPCuspCharts.Shape F) :
    KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
      (fun ε => ∫ q : KPCompactFourier.AdditiveQuotient F,
        KPContActualChamberNormalSeries.E F ζ hζ U ι f s
          (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
            KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε)
        ∂KPWildKernelUpperBound.quotientHaar F) =
    KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t •
      (KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s
        (by change -(1 : ℝ) / 6 < s.re; change (1 : ℝ) / 3 < s.re at hs; linarith)
        (f s)).val b +
    KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
      (fun ε => ∫ y : Adeles F,
        KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
          (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y *
            KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε)
        ∂KPAdditiveHaar.adelicMeasure F) := by
  have hsΩ : s ∈ spectralDomain := by
    change -(1 : ℝ) / 6 < s.re
    change (1 : ℝ) / 3 < s.re at hs
    linarith
  have he : (fun ε => ∫ q : KPCompactFourier.AdditiveQuotient F,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
          KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε)
      ∂KPWildKernelUpperBound.quotientHaar F) =
    (fun ε => KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
      (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε)) +
    (fun ε => ∫ y : Adeles F,
      KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s)
        (ForwardWeyl F ζ hζ * KPGlobalTorusFunctionData.N F ζ hζ y *
          KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t 0 b ε)
      ∂KPAdditiveHaar.adelicMeasure F) := by
    funext ε
    exact actual_upper_constantTerm_eq F ζ hζ U ι f hι hf s hs _
  rw [he, map_add]
  congr 1
  rw [← KPContFlatCuspIncomingEvaluation.incoming_formula F ζ hζ C R P H U a ι s hsΩ (f s) t b]
  unfold KPContFlatCuspIncomingEvaluation.W
  congr 1
  funext ε
  exact (KPContFlatCuspIncomingEvaluation.identitySheet_reindexed F ζ hζ C R P H U a ι s (f s) t 0 b ε).symm

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Archimedean.BorelCharacter
section








noncomputable section
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry

section ArchCharacter
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def archUnit (z : KPGlobalTorusFunctionData.TorusArch F) (w : InfinitePlace F) : w.Completionˣ :=
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (KPHilbert.infinite_isComplex F ζ hζ w)
  if h : z w = 0 then 1 else Units.mk0 (e.symm (z w))
    (by exact fun h0 => h (by simpa using congrArg e h0))
 def archIdele (z : KPGlobalTorusFunctionData.TorusArch F) : KPGlobalTorusFunctionData.Ideles F where
  val := (fun w => (archUnit F ζ hζ z w).val, 1)
  inv := (fun w => (archUnit F ζ hζ z w).inv, 1)
  val_inv := by
    apply Prod.ext
    · funext w; exact (archUnit F ζ hζ z w).val_inv
    · exact one_mul _
  inv_val := by
    apply Prod.ext
    · funext w; exact (archUnit F ζ hζ z w).inv_val
    · exact one_mul _
private theorem arch_eval (z : KPGlobalTorusFunctionData.TorusArch F) (v : KPHilbert.Place F) :
    KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z) =
      (match v with | Sum.inl w => archUnit F ζ hζ z w | Sum.inr q => 1) := by
  cases v with
  | inl w => apply Units.ext; rfl
  | inr q => apply Units.ext; rfl
private theorem arch_cube (z : KPGlobalTorusFunctionData.TorusArch F) :
    archIdele F ζ hζ z ∈ CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) := by
  apply (QuotientGroup.eq_one_iff _).mp
  apply KPGlobalCubicIdelePairing.classComparison_injective F
  rw [map_one]
  apply RestrictedProduct.ext
  intro v
  change KPGlobalCubicIdelePairing.localClass F v (KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z)) = 1
  cases v with
  | inl w =>
    letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
    exact Subsingleton.elim _ _
  | inr q => rw [arch_eval]; exact map_one _
private theorem arch_tuple (z : KPGlobalTorusFunctionData.TorusArch F) :
    KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ (archIdele F ζ hζ z) =
      KPGlobalTorusFunctionData.archDiagonalTuple F ζ hζ z := by
  apply RestrictedProduct.ext
  intro v
  change KPStandardLocalRootLifts.A F ζ hζ v (KPGlobalCubicIdelePairing.ideleEval F v (archIdele F ζ hζ z)) = _
  rw [arch_eval]
  cases v with
  | inl w => rfl
  | inr q => exact KPStandardLocalRootLifts.A_one F ζ hζ (Sum.inr q)
 theorem arch_center (z : KPGlobalTorusFunctionData.TorusArch F) :
    ∃ c : KPGlobalCenterRationalCharacter.Z F ζ hζ,
      c.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
      KPGlobalCenterRationalCharacter.omegaA F ζ hζ c =
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ c.val) := by
  let y : CubicCharacters.cubes (KPGlobalTorusFunctionData.Ideles F) :=
    ⟨archIdele F ζ hζ z, arch_cube F ζ hζ z⟩
  let c := KPGlobalCenterRationalCharacter.cubeLift F ζ hζ y
  have hc : c.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z := by
    apply Subtype.ext
    rw [KPGlobalCenterRationalCharacter.cubeLift_formula]
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ
        (KPGlobalCenterRationalCharacter.diagonalTuple F ζ hζ (archIdele F ζ hζ z))) = _
    rw [arch_tuple]
    rfl
  refine ⟨c, hc, ?_⟩
  have ho := KPGlobalCenterRationalCharacter.omegaA_cube F ζ hζ y
  have hn := KPGlobalCenterRationalCharacter.omegaA_norm F ζ hζ c
  have hp (u : (ℝ≥0)ˣ) :
      ‖((KPGlobalCenterRationalCharacter.positiveComplex u : ℂˣ) : ℂ)‖ = ((u : ℝ≥0) : ℝ) := by
    change ‖(((u : ℝ≥0) : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [ho, hp] at hn
  have hu : KPGlobalCenterRationalCharacter.sixthPower (KPGlobalTorusFunctionData.ideleAbs F y.val) =
      KPGlobalCenterRationalCharacter.nu F ζ hζ c.val := by
    apply Units.ext
    exact NNReal.eq hn
  exact ho.trans (congrArg KPGlobalCenterRationalCharacter.positiveComplex hu)

theorem source_arch_chart_character (z : KPGlobalTorusFunctionData.TorusArch F) :
    ∃ h : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).H,
      h.val = KPGlobalTorusFunctionData.torusArchChart F ζ hζ z ∧
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character h =
        KPGlobalCenterRationalCharacter.positiveComplex
          (KPGlobalCenterRationalCharacter.nu F ζ hζ h.val) := by
  obtain ⟨c, hc, hχ⟩ := arch_center F ζ hζ z
  have hr : c.val ∈ KPGlobalCenterRationalCharacter.R F ζ hζ :=
    Subgroup.mem_sup_right c.property
  let r : KPGlobalCenterRationalCharacter.R F ζ hζ := ⟨c.val, hr⟩
  have hP : KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0 =
      KPGlobalTorusPeriodizationInverse.rationalModel F ζ hζ :=
    KPContFlatSourceRecipe.sourcePolarization_zero F ζ hζ
  refine ⟨⟨c.val, ?_⟩, hc, ?_⟩
  · rw [hP]
    exact hr
  · have he : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0).character
        ⟨c.val, by rw [hP]; exact hr⟩ = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r := by
      change KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r *
        KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ 0 c.val = _
      have hzero : KPGlobalTorusBorelTwistCompatibility.normCharacter F ζ hζ 0 c.val = 1 := by
        apply Units.ext
        change Complex.exp (0 * _) = 1
        simp
      rw [hzero, mul_one]
    rw [he, KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ r 1 c (by simp [r]), hχ]

end ArchCharacter

theorem source_arch_borel_covariance
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (z : KPGlobalTorusFunctionData.TorusArch F)
    (hz : z ∈ KPGlobalTorusFunctionData.torusArchDomain F)
    (x : KPGlobalTorusFunctionData.Adeles F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    t.val.val (((KPGlobalTorusFunctionData.torusArchChart F ζ hζ z).val *
      KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      ((∏ w : InfinitePlace F, ‖z w‖ ^ 2) ^ (2 / 3 : ℝ) : ℝ) * t.val.val g := by
  obtain ⟨h, he, hχ⟩ := source_arch_chart_character F ζ hζ z
  have hc := t.val.property h x g
  rw [he] at hc
  rw [hc, hχ]
  have hd : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ h.val : ℝ≥0) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero
      (KPGlobalTorusFunctionData.delta F ζ hζ h.val)))
  have hν : (KPGlobalCenterRationalCharacter.positiveComplex
      (KPGlobalCenterRationalCharacter.nu F ζ hζ h.val) : ℂ) =
      (((KPGlobalTorusFunctionData.delta F ζ hζ h.val : ℝ≥0) : ℝ) ^ (1 / 6 : ℝ) : ℝ) := by
    change (((KPGlobalCenterRationalCharacter.nu F ζ hζ h.val : ℝ≥0) : ℝ) : ℂ) = _
    rw [KPGlobalCenterRationalCharacter.nu_formula]
    rfl
  rw [he] at hd hν
  rw [he, hν, KPGlobalTorusFunctionData.deltaHalf, ← Complex.ofReal_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_add hd]
  have hexp : (1 / 2 : ℝ) + 1 / 6 = 2 / 3 := by norm_num
  rw [hexp, KPGlobalTorusBorelNormTwistTransport.AnalyticInputs.delta_chart_formula F ζ hζ z hz]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry

end

end
