-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0492
public import DZ436.P0468
public import DZ436.P0349
public import DZ436.P0460
public import DZ436.P0470
public import DZ436.P0429
public import DZ436.P0499
public import DZ436.P0484
public import DZ436.P0362
public import DZ436.P0471
public import DZ436.P0380
public import DZ436.P0488
public import DZ436.P0427
public import DZ436.P0425
public import DZ436.P0321
public import DZ436.P0479
public import DZ436.P0489

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Cubic.SphericalFlatFamilies
section






noncomputable section
set_option maxHeartbeats 2000000
open scoped Classical NumberField BigOperators

namespace DedekindZetaZeroFree.KPContActualSphericalFlatStage

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev Stage (U : KPMsRationalCompactCrossPairing.Level F ζ hζ) :=
  KPContFlatCommonLevelKernel.CommonSphericalStage F ζ hζ U

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
variable [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] Stage F ζ hζ U)

abbrev coreInclusion := (Stage F ζ hζ U).subtype.comp ι

abbrev L := KPContFlatCommonLevelKernel.L F ζ hζ U ι

theorem stage_smooth (v : S) :
    (coreInclusion F ζ hζ U ι v).val ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
  have h := (coreInclusion F ζ hζ U ι v).property
  change (coreInclusion F ζ hζ U ι v).val ∈ KPGlobalEisensteinData.hcHeckeCore _ _ _ at h
  apply (show KPGlobalEisensteinData.hcHeckeCore _ _ _ ≤
    KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) from ?_) h
  unfold KPGlobalEisensteinData.hcHeckeCore
  exact iSup_le fun _ => iSup_le fun _ => inf_le_left.trans inf_le_left

theorem sourceFlat_eq (s : ℂ) (v : S) :
    let _ := C; let _ := R; let _ := P; let _ := H
    L F ζ hζ U ι s v =
      (KPContFlatSourceRecipe.flatR F ζ hζ s (coreInclusion F ζ hζ U ι v)).val := by
  rfl

def Covariance : Prop :=
  ∀ (s : ℂ), s ∈ KPContinuation.spectralDomain →
    (∀ (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
      L F ζ hζ U ι s v (g * u.val) = L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (k : KPContSectorArchSphericalFibers.KInfinity F),
      L F ζ hζ U ι s v
        (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k.val) =
          L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ) (ε : rootsOfUnity 3 F),
      L F ζ hζ U ι s v (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * g) =
        (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ ε : ℂ) * L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (a : KPGlobalResidualKernel.rationalBorel F ζ hζ),
      L F ζ hζ U ι s v (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ a.val * g) =
        L F ζ hζ U ι s v g) ∧
    (∀ (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (h : (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).H)
      (x : KPGlobalTorusFunctionData.Adeles F),
      L F ζ hζ U ι s v ((h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
          ((KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ s).character h : ℂ) *
            L F ζ hζ U ι s v g)

theorem covariance : Covariance F ζ hζ U ι := by
  intro s hs
  obtain ⟨hU, hK, hχ, _, hB⟩ := KPContFlatCommonLevelKernel.stage_properties F ζ hζ U ι s hs
  refine ⟨hU, hK, fun v g ε => hχ v ε g, ?_, fun v g h x => hB v h x g⟩
  intro v g a
  exact KPContFlatRationalCosetCovariance.L_rationalBorel F ζ hζ s
    (coreInclusion F ζ hζ U ι v) a g

def SmoothHolomorphy : Prop :=
  (∀ (s : ℂ) (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L F ζ hζ U ι s v
      (KPGlobalTorusBorelTwistCompatibility.groupArchChart F ζ hζ z * g))
      (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)) ∧
  (∀ (f : ℂ → S), DifferentiableOn ℂ f KPContinuation.spectralDomain →
    ∀ (g : KPGlobalTorusFunctionData.G F ζ hζ) (n : ℕ)
      (Q : KPGlobalTorusFunctionData.JetCompact
        (KPGlobalTorusBorelTwistCompatibility.groupArchDomain F)),
    letI : CompactSpace Q.set := isCompact_iff_compactSpace.mp Q.compact
    DifferentiableOn ℂ
      (fun s => KPContFlatStageJetHolomorphy.compactJet F ζ hζ
        (coreInclusion F ζ hζ U ι) (stage_smooth F ζ hζ U ι) g n Q s (f s))
      KPContinuation.spectralDomain)

theorem smoothHolomorphy (hι : Function.Injective ι) :
    SmoothHolomorphy F ζ hζ U ι := by
  refine ⟨?_, ?_⟩
  · intro s v g
    exact KPContFlatStageJetHolomorphy.L_contDiffOn F ζ hζ
      (coreInclusion F ζ hζ U ι) (stage_smooth F ζ hζ U ι) (fun _ => v) s g
  · intro f hf g n Q
    exact KPContFlatStageJetHolomorphy.compactJet_holomorphic F ζ hζ
      (coreInclusion F ζ hζ U ι) (stage_smooth F ζ hζ U ι)
      ((Stage F ζ hζ U).injective_subtype.comp hι) f hf g n Q

abbrev Cusps := KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U

variable (a : Cusps F ζ hζ C R P H U)

theorem incoming_formula (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain)
    (v : S) (t : ℝ) (b : KPCuspCharts.Shape F) :
    KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s v t b =
      Complex.exp (((Module.finrank ℚ F / 2 : ℕ) : ℂ) * ((4 : ℂ) / 3 + 2 * s) * (t : ℂ)) •
        (KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val b := by
  exact KPContFlatCuspIncomingEvaluation.incoming_formula F ζ hζ C R P H U a ι s hs v t b

end DedekindZetaZeroFree.KPContActualSphericalFlatStage

namespace DedekindZetaZeroFree.KPContActualSphericalFlatStage

def coordinateDirection (d : ℕ) (i : Fin d) (j : Fin 3) : KPArch.Space d :=
  Pi.single i (if j = 0 then (1, 0) else if j = 1 then (Complex.I, 0) else (0, 1))

def inverseMetricWeight (d : ℕ) (z : KPArch.Space d) (i : Fin d) (j : Fin 3) : ℝ :=
  if j = 2 then 1 else KPArch.height (z i) ^ 2

def localLaplacian (d : ℕ) (f : KPArch.Space d → ℂ) (z : KPArch.Space d) : ℂ :=
  -((KPArch.volumeDensity d z : ℂ)⁻¹ *
    ∑ i : Fin d, ∑ j : Fin 3,
      fderiv ℝ (fun y =>
        ((KPArch.volumeDensity d y * inverseMetricWeight d y i j : ℝ) : ℂ) *
          fderiv ℝ f y (coordinateDirection d i j)) z (coordinateDirection d i j))

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] Stage F ζ hζ U)
variable (a : Cusps F ζ hζ C R P H U)

def incomingOnArch (s : ℂ) (v : S)
    (q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a)
    (z : KPArch.Space (KPCuspLogShape.dimension F)) : ℂ :=
  let p := (KPCuspCharts.toArchHomeomorph F
    (KPCuspLogShape.dimension_pos F H.totallyComplex)).symm z
  (KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s v p.2 p.1.2).val q

structure StageConclusions : Prop where
  source : ∀ (s : ℂ) (v : S), L F ζ hζ U ι s v =
    (KPContFlatSourceRecipe.flatR F ζ hζ s (coreInclusion F ζ hζ U ι v)).val
  covariance : Covariance F ζ hζ U ι
  smooth_holomorphy : SmoothHolomorphy F ζ hζ U ι
  archimedean_parameter : ∀ (s : ℂ) (v : S)
    (u : NumberField.InfinitePlace F → ℝ) (g : KPGlobalTorusFunctionData.G F ζ hζ),
    L F ζ hζ U ι s v ((KPContFlatArchDiagonalMultiplier.aInfinity F ζ hζ u).val * g) =
      Complex.exp ((1 + 2 * KPIncomingCasimir.nu s) * ((∑ v, u v : ℝ) : ℂ)) *
        L F ζ hζ U ι s v g
  incoming : ∀ (a : Cusps F ζ hζ C R P H U) (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S) (t : ℝ) (b : KPCuspCharts.Shape F),
    KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s v t b =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s t •
        (KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val b
  coefficient : ∀ (a : Cusps F ζ hζ C R P H U)
    (j : Fin (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).atlas.chartCount),
    (∀ (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S),
      IsLocallyConstant (fun b :
        (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).atlas.shapeLift j =>
          (KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val b.val)) ∧
    (∀ b : (KPContFlatCuspIncomingEvaluation.geometry F ζ hζ C R P H U a).atlas.shapeLift j,
      DifferentiableOn ℂ
        (KPContFlatCuspCoefficientTransition.frameCoefficient F ζ hζ C R P H U a ι b.val)
        KPContinuation.spectralDomain)
  frame_recipe : ∀ (a : Cusps F ζ hζ C R P H U) (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S) (b : KPCuspCharts.Shape F),
    KPContFlatCuspCoefficientTransition.frameCoefficient F ζ hζ C R P H U a ι b s v =
      (KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val b
  transition : ∀ (a : Cusps F ζ hζ C R P H U) (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (g : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
    (b : KPCuspCharts.Shape F)
    (q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a),
    let B := KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v
    let Dₐ := KPContFlatCuspIncomingEvaluation.parabolic F ζ hζ C R P H U a
    let T := (KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem
    B.val (b + KPCuspLogShape.logarithm F H.totallyComplex Dₐ.E Dₐ.integralUnits
      (Additive.ofMul (Dₐ.ratio g))) = T.transport (Dₐ.ratio g) (B.val b) ∧
    (T.transport (Dₐ.ratio g) (B.val b)).val q =
      (KPCuspGenuineMonodromy.chi F ζ hζ
        (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g) : ℂ) *
          (B.val b).val
            ((KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).monodromy g⁻¹ q)
  metric_radial : ∀ (a : Cusps F ζ hζ C R P H U) (s : ℂ),
    s ∈ KPContinuation.spectralDomain → ∀ (v : S) (p : KPCuspCharts.Coordinates F)
      (q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a),
    localLaplacian (KPCuspLogShape.dimension F)
      (incomingOnArch F ζ hζ C R P H U ι a s v q) (KPCuspCharts.toArch F p) =
        KPIncomingCasimir.radialLaplacian (Module.finrank ℚ F / 2)
          (fun t => (KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s v t p.1.2).val q) p.2
  casimir : ∀ (a : Cusps F ζ hζ C R P H U) (s : ℂ),
    s ∈ KPContinuation.spectralDomain → ∀ (v : S)
      (q : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a)
      (z : KPArch.Space (KPCuspLogShape.dimension F)),
    localLaplacian (KPCuspLogShape.dimension F)
      (incomingOnArch F ζ hζ C R P H U ι a s v q) z =
        KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ) s *
          incomingOnArch F ζ hζ C R P H U ι a s v q z
  rational_index : ∀ (s : ℂ) (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (γ : Matrix.ProjGenLinGroup (Fin 2) F),
    KPContFlatRationalCosetCovariance.rationalTerm F ζ hζ s (coreInclusion F ζ hζ U ι v) g
      (KPContFlatRationalCosetCovariance.cosetEquiv F ζ hζ
        (KPChamberBruhatTwoCells.rationalCoset F γ)) =
      L F ζ hζ U ι s v (KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ γ * g)

private theorem lap_eq (d : ℕ) (f : KPArch.Space d → ℂ) (z : KPArch.Space d) :
    localLaplacian d f z = KPContFlatCuspCasimirSpecialization.Δloc d f z := by
  rfl
 theorem stageConclusions (hι : Function.Injective ι) : StageConclusions F ζ hζ C R P H U ι := by
  refine {
    source := sourceFlat_eq F ζ hζ C R P H U ι
    covariance := covariance F ζ hζ U ι
    smooth_holomorphy := smoothHolomorphy F ζ hζ U ι hι
    archimedean_parameter := ?_
    incoming := ?_
    coefficient := ?_
    frame_recipe := ?_
    transition := ?_
    metric_radial := ?_
    casimir := ?_
    rational_index := ?_ }
  · intro s v u g
    have he : 1 + 2 * KPIncomingCasimir.nu s = 4 / 3 + 2 * s := by
      unfold KPIncomingCasimir.nu
      ring
    rw [he]
    exact KPContFlatArchDiagonalMultiplier.flatR_covariance F ζ hζ s u
      (coreInclusion F ζ hζ U ι v) g
  · intro a s hs v t b
    simpa [KPIncomingCasimir.heightFactor, KPIncomingCasimir.nu] using
      incoming_formula F ζ hζ C R P H U ι a s hs v t b
  · intro a j
    exact ⟨fun s hs v => KPContFlatCuspCoefficientTransition.locally_parallel
      F ζ hζ C R P H U a ι s hs v j,
      fun b => KPContFlatCuspCoefficientTransition.frameCoefficient_holomorphic
        F ζ hζ C R P H U a ι j b⟩
  · intro a s hs v b
    exact KPContFlatCuspCoefficientTransition.frameCoefficient_formula
      F ζ hζ C R P H U a ι s hs v b
  · intro a s hs v g b q
    exact ⟨(KPContFlatCuspCoefficientTransition.transport_formula F ζ hζ C R P H U a ι
      s hs v g b).1,
      (KPContFlatCuspIncomingEvaluation.frequencies F ζ hζ C R P H U a).constantSystem.transition_formula
        g ((KPContFlatCuspIncomingEvaluation.b F ζ hζ C R P H U a ι s hs v).val b) q⟩
  · intro a s hs v p q
    rw [lap_eq]
    exact KPContFlatCuspCasimirSpecialization.metric_radial_scalar F ζ hζ C R P H U ι a s hs v p q
  · intro a s hs v q z
    rw [lap_eq]
    exact KPContFlatCuspCasimirSpecialization.incoming_casimir_scalar F ζ hζ C R P H U ι a s hs v q z
  · intro s v g γ
    simpa only [KPContFlatRationalCosetCovariance.cosetEquiv_mk,
      KPContFlatRationalCosetCovariance.L, L,
      KPContFlatCommonLevelKernel.L, LinearMap.comp_apply, Submodule.coe_subtype] using
      KPContFlatRationalCosetCovariance.rationalTerm_transport_mk F ζ hζ s
        (coreInclusion F ζ hζ U ι v) g γ

end DedekindZetaZeroFree.KPContActualSphericalFlatStage

namespace DedekindZetaZeroFree

open KPContActualSphericalFlatStage

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RationalSummands.MixedJets
section








noncomputable section
open scoped Classical NumberField NNReal BigOperators
open Topology

namespace DedekindZetaZeroFree.KPContActualChamberNormalSeries

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev V : Set ℂ := KPChamberL2Defect.chamber

abbrev Q := KPChamberBruhatTwoCells.RationalQuotient F

abbrev G := KPGlobalTorusFunctionData.G F ζ hζ

def lift (q : Q F) : G F ζ hζ :=
  KPContFlatRationalCosetCovariance.matrixRationalHom F ζ hζ (Quotient.out q)

abbrev Word := List (KPSmoothActualFlowData.B F)

def rightWord (w : Word F) (u : G F ζ hζ → ℂ) : G F ζ hζ → ℂ :=
  w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v) u

def mixedJet (u : ℂ → G F ζ hζ → ℂ) (k : ℕ) (w : Word F)
    (s : ℂ) : G F ζ hζ → ℂ :=
  rightWord F ζ hζ w (fun g => iteratedDerivWithin k (fun z => u z g) V s)

variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S)

def term (q : Q F) (s : ℂ) (g : G F ζ hζ) : ℂ :=
  KPContActualSphericalFlatStage.L F ζ hζ U ι s (f s) (lift F ζ hζ q * g)

end DedekindZetaZeroFree.KPContActualChamberNormalSeries

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.SphericalFlatSection
section








noncomputable section
open scoped Classical NumberField

namespace DedekindZetaZeroFree.KPContinuation.ChamberFlatSource

private theorem actual_right_chart_smooth
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (s : ℂ) (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => KPContActualSphericalFlatStage.L F ζ hζ U ι s v
      (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  have hleft := KPContFlatStageJetHolomorphy.L_contDiffOn F ζ hζ
    (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι)
    (KPContActualSphericalFlatStage.stage_smooth F ζ hζ U ι) (fun _ => v) s
    (g * KPGlobalResidualConstruction.archChart F ζ hζ x₀)
  have hc := hleft.comp hq hqO
  apply (hc.congr (fun x hx => congrArg
    (KPContActualSphericalFlatStage.L F ζ hζ U ι s v) (heq x hx))).mono
  exact Set.inter_subset_right

private theorem actual_scalar_kfinite
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (v : S) :
    KPLiteralRaw.KFinite F ζ hζ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K
      (KPContActualSphericalFlatStage.L F ζ hζ U ι 0 v) := by
  letI : IsTopologicalGroup (KPGlobalTorusFunctionData.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : Nonempty (KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) := ⟨U⟩
  let f := KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v
  obtain ⟨J, T, hT⟩ := KPGlobalResidualKernel.CommonSourceStage.hcHeckeCore_mem_stage
    _ _ _ f.property
  let A := (KPMsRationalCompactCrossPairing.Source F ζ hζ 0).subtype
  let W := T.space.map A
  have hW : FiniteDimensional ℂ W :=
    (Submodule.fg_iff_finiteDimensional _).mp
      (((Submodule.fg_iff_finiteDimensional _).mpr T.finiteDimensional).map A)
  refine ⟨W, hW, ?_, ?_⟩
  · refine ⟨f.val, hT.2, ?_⟩
    funext g
    simp [A, f, KPContFlatCommonLevelKernel.L_formula]
  · intro k w hw
    obtain ⟨w', hw', rfl⟩ := hw
    refine ⟨(KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)) k.val w',
      T.invariant k w' hw', ?_⟩
    rfl

private theorem actual_level_all
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (s : ℂ) (v : S) (g : KPGlobalTorusFunctionData.G F ζ hζ)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
    KPContActualSphericalFlatStage.L F ζ hζ U ι s v (g * u.val) =
      KPContActualSphericalFlatStage.L F ζ hζ U ι s v g := by
  have hc := (ι v).property.1 g u
  rw [KPContFlatCommonLevelKernel.L_formula, KPContFlatCommonLevelKernel.L_formula, hc.1]
  rcases mul_eq_zero.mp hc.2 with ha | hz
  · have he : KPContFlatSourceRecipe.alpha F ζ hζ (g * u.val) =
        KPContFlatSourceRecipe.alpha F ζ hζ g := sub_eq_zero.mp
      (Complex.ofReal_eq_zero.mp ha)
    rw [he]
  · rw [hz, mul_zero, mul_zero]

private theorem half_modulus_multiplier
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (s : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ t *
      KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s t =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) (1 / 2 + s) := by
  have hr : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
  unfold KPGlobalTorusFunctionData.deltaHalf
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  unfold KPGlobalExceptionalParameter.realLogPower KPGlobalTorusBorelTwistCompatibility.normPower
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem actual_fixedVector_flat
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (v : S) :
    ∃ φ : KPLiteralRaw.Flat F ζ hζ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K,
      ∀ (s : ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ),
        φ.val s g = KPContActualSphericalFlatStage.L F ζ hζ U ι s v g := by
  refine ⟨⟨fun s => KPContActualSphericalFlatStage.L F ζ hζ U ι s v, ?_, ?_,
    actual_scalar_kfinite F ζ hζ U ι v⟩, fun _ _ => rfl⟩
  · intro s
    dsimp only
    refine ⟨⟨?_, actual_right_chart_smooth F ζ hζ U ι s v, ?_⟩, ?_⟩
    · have he : KPContActualSphericalFlatStage.L F ζ hζ U ι s v =
        fun g => Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) *
          (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v).val.val g :=
        funext (fun g => KPContFlatCommonLevelKernel.L_formula F ζ hζ U ι s v g)
      rw [he]
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (KPContFlatLogNormSmooth.alpha_continuous F ζ hζ)))).mul
        (KPMsRationalCompactCrossPairingProof.sourceCore_continuous
          (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v))
    · refine ⟨U, ?_⟩
      intro g u hu
      exact actual_level_all F ζ hζ U ι s v g ⟨u, hu⟩
    · intro r x g
      have hcov := (KPContFlatSourceRecipe.flatR F ζ hζ s
        (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι v)).property r x g
      change KPContActualSphericalFlatStage.L F ζ hζ U ι s v
          ((r.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val *
          ((KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
            KPGlobalTorusBorelTwistCompatibility.normPower F ζ hζ s r.val) *
          KPContActualSphericalFlatStage.L F ζ hζ U ι s v g at hcov
      rw [hcov]
      rw [← half_modulus_multiplier]
      ring
  · intro s t k
    dsimp only
    rw [KPContFlatCommonLevelKernel.L_formula, KPContFlatCommonLevelKernel.L_formula]
    have ha : KPContFlatSourceRecipe.alpha F ζ hζ (t.val * k.val) =
        Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) := by
      have h := KPContFlatFullProductIwasawa.alpha_borel_mul F ζ hζ t 0 k.val
      have hk : KPContFlatFullProductIwasawa.alpha F ζ hζ k.val = 0 := by
        have he := KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ 1 k
        simpa using he
      have hN : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
        (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
      simpa only [hN, mul_one, hk, add_zero] using h
    rw [ha]
    simp only [zero_mul, Complex.exp_zero, one_mul]
    rfl

end DedekindZetaZeroFree.KPContinuation.ChamberFlatSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RationalSummands.RightFlowDerivatives
section









noncomputable section
open scoped Classical NumberField BigOperators Topology ContDiff Matrix Matrix.Norms.Operator

namespace DedekindZetaZeroFree.KPContinuation.ChamberNormalTerm

open KPContActualChamberNormalSeries

section ParameterSource

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
  (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
  (f : ℂ → S)

theorem actual_parameterTerm_formula
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (k : ℕ) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s g =
      ∑ i : Fin (Module.finrank ℂ S), ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℂ) *
        iteratedDerivWithin j (fun z => (Module.finBasis ℂ S).repr (f z) i) V s *
        KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
          (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι)
          (k - j) s ((Module.finBasis ℂ S) i) (lift F ζ hζ q * g) := by
  let B := Module.finBasis ℂ S
  let α := fun g : G F ζ hζ => (KPContFlatSourceRecipe.alpha F ζ hζ (lift F ζ hζ q * g) : ℂ)
  let c := fun i : Fin (Module.finrank ℂ S) => fun z : ℂ => B.repr (f z) i
  let v := fun i : Fin (Module.finrank ℂ S) => fun g : G F ζ hζ =>
    KPContActualSphericalFlatStage.L F ζ hζ U ι 0 (B i) (lift F ζ hζ q * g)
  have hVΩ : V ⊆ KPContinuation.spectralDomain := by
    intro z hz; change -(1 : ℝ)/6 < z.re; change (1 : ℝ)/3 < z.re at hz; linarith
  have hc : ∀ i, ContDiffOn ℂ (⊤ : WithTop ℕ∞) (c i) V := by
    intro i
    exact ((⟨B.coord i, (B.coord i).continuous_of_finiteDimensional⟩ : S →L[ℂ] ℂ).differentiable.comp_differentiableOn
      (hf.mono hVΩ)).contDiffOn KPChamberL2Defect.chamber_isOpen
  have heq : (fun z => term F ζ hζ U ι f q z g) =
      fun z => ∑ i, (c i z * Complex.exp (α g * z)) * v i g := by
    funext z
    unfold term
    conv_lhs => rw [← B.sum_repr (f z)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, v, α, KPContFlatCommonLevelKernel.L_formula, zero_mul, Complex.exp_zero, one_mul]
    rw [mul_comm z]
    ring
  change iteratedDerivWithin k (fun z => term F ζ hζ U ι f q z g) V s = _
  have hsum : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ S))),
      ContDiffWithinAt ℂ (k : WithTop ℕ∞) (fun z => (c i z * Complex.exp (α g*z)) * v i g) V s := by
    intro i _
    exact ((hc i s hs).of_le (by simp)).mul (by fun_prop) |>.mul contDiffWithinAt_const
  rw [heq, iteratedDerivWithin_fun_sum hs KPChamberL2Defect.chamber_isOpen.uniqueDiffOn hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_mul_const_field]
  change iteratedDerivWithin k (c i * (fun z => Complex.exp (α g*z))) V s * _ = _
  rw [iteratedDerivWithin_mul hs KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
    ((hc i s hs).of_le (by simp)) (by fun_prop), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [iteratedDerivWithin_of_isOpen KPChamberL2Defect.chamber_isOpen hs,
    iteratedDeriv_cexp_const_mul]
  change _ = (k.choose j : ℂ) * iteratedDeriv j (c i) s *
    KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
      (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) (k-j) s (B i) _
  simp only [KPContFlatStageJetHolomorphy.parameterSection,
    KPContFlatStageJetHolomorphy.L, KPContFlatCommonLevelKernel.L_formula, v,
    zero_mul, Complex.exp_zero, one_mul]
  change _ = _ * (α g ^ (k-j) * (Complex.exp (s * α g) * _))
  rw [mul_comm s]
  change _ = _ * (α g ^ (k-j) * (Complex.exp (α g * s) *
    (ι (B i)).val.val.val (lift F ζ hζ q * g)))
  ring

theorem actual_parameterSection_right_chart_smooth
    (m : ℕ) (s : ℂ) (v : S) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
        (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) m s v
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  have hleft := KPContFlatStageJetHolomorphy.parameterSection_contDiffOn F ζ hζ
    (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι)
    (KPContActualSphericalFlatStage.stage_smooth F ζ hζ U ι)
    (g * KPGlobalResidualConstruction.archChart F ζ hζ x₀) m s v
  have hc := hleft.comp hq hqO
  apply (hc.congr (fun x hx => congrArg
    (KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
      (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) m s v)
    (heq x hx))).mono
  exact Set.inter_subset_right

theorem actual_parameterTerm_right_chart_smooth
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (k : ℕ) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  simp_rw [actual_parameterTerm_formula F ζ hζ U ι f hf q k s hs]
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  apply contDiffOn_const.mul
  simpa only [mul_assoc] using
    actual_parameterSection_right_chart_smooth F ζ hζ U ι (k-j) s
      ((Module.finBasis ℂ S) i) (lift F ζ hζ q * g)

theorem actual_parameterSection_level (m : ℕ) (s : ℂ) (v : S)
    (g : G F ζ hζ) (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
    KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
      (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) m s v (g*u.val) =
    KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
      (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) m s v g := by
  have hc := (ι v).property.1 g u
  change (KPContFlatSourceRecipe.alpha F ζ hζ (g*u.val) : ℂ)^m *
      KPContActualSphericalFlatStage.L F ζ hζ U ι s v (g*u.val) =
    (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)^m *
      KPContActualSphericalFlatStage.L F ζ hζ U ι s v g
  rw [KPContFlatCommonLevelKernel.L_formula, KPContFlatCommonLevelKernel.L_formula, hc.1]
  rcases mul_eq_zero.mp hc.2 with ha | hz
  · have he : KPContFlatSourceRecipe.alpha F ζ hζ (g*u.val) =
        KPContFlatSourceRecipe.alpha F ζ hζ g := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ha)
    rw [he]
  · rw [hz]
    simp

theorem actual_parameterTerm_level
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (g : G F ζ hζ) (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
    mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s (g*u.val) =
      mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s g := by
  simp_rw [actual_parameterTerm_formula F ζ hζ U ι f hf q k s hs, ← mul_assoc,
    actual_parameterSection_level F ζ hζ U ι]

end ParameterSource

namespace PositiveChart
open Filter
open KPGlobalResidualConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def flowMatrix (b : KPSmoothActualFlowData.B F) (t : ℝ)
    (v : NumberField.InfinitePlace F) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  KPSmoothActualFlowData.matrixExponential
    (KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0))
 def theta (b : KPSmoothActualFlowData.B F) (t : ℝ) : ArchCoordinates F :=
  fun v => KPContinuation.ChamberFlatSource.ChartMatrix.chartCoordinates (flowMatrix F b t v).val
private theorem flowMatrix_zero (b : KPSmoothActualFlowData.B F) (v : NumberField.InfinitePlace F) :
    flowMatrix F b 0 v = 1 := by
  apply Units.ext
  change (NormedSpace.exp _) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [show KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then (0 : ℝ) else 0) = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [KPSmoothActualFlowData.sl2Matrix]]
  exact NormedSpace.exp_zero
private theorem theta_zero (b : KPSmoothActualFlowData.B F) : theta F b 0 = archBase F := by
  funext v i
  rw [theta, flowMatrix_zero]
  fin_cases i <;> simp [KPContinuation.ChamberFlatSource.ChartMatrix.chartCoordinates, archBase]
private theorem flowEntry_smooth (b : KPSmoothActualFlowData.B F)
    (v : NumberField.InfinitePlace F) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) := by
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  let L : ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun t => KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = b then t else 0)
      map_add' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring
      map_smul' := by intro x y; ext i j; fin_cases i <;> fin_cases j <;>
        simp [KPSmoothActualFlowData.sl2Matrix]; all_goals split_ifs <;> simp <;> ring }
  let ev : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) Set.univ from fun _ _ => NormedSpace.exp_analytic _).contDiff
  exact ev.toContinuousLinearMap.contDiff.comp (he.comp L.toContinuousLinearMap.contDiff)

private theorem theta_smooth (b : KPSmoothActualFlowData.B F) :
    ContDiffAt ℝ (⊤ : ℕ∞) (theta F b) 0 := by
  apply contDiffAt_pi.mpr; intro v
  apply contDiffAt_pi.mpr; intro i
  have hc (i j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val i j) 0 :=
    (flowEntry_smooth F b v i j).contDiffAt
  have hn : (flowMatrix F b 0 v).val 1 1 ≠ 0 := by rw [flowMatrix_zero]; simp
  fin_cases i <;> simp only [theta, KPContinuation.ChamberFlatSource.ChartMatrix.chartCoordinates, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 0 1 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 0 1).mul ((hc 1 1).inv hn)
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val.det / (flowMatrix F b t v).val 1 1 ^ 2) 0
    simp only [Matrix.det_fin_two]
    simpa only [div_eq_mul_inv] using! (((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))).mul
      (((hc 1 1).pow 2).inv (pow_ne_zero _ hn))
  · change ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (flowMatrix F b t v).val 1 0 / (flowMatrix F b t v).val 1 1) 0
    simpa only [div_eq_mul_inv] using! (hc 1 0).mul ((hc 1 1).inv hn)
private theorem theta_chart (b : KPSmoothActualFlowData.B F) :
    ∀ᶠ t in nhds (0 : ℝ), KPGlobalResidualConstruction.archChart F ζ hζ (theta F b t) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t) := by
  have hn : ∀ᶠ t in nhds (0 : ℝ), ∀ v : NumberField.InfinitePlace F,
      (flowMatrix F b t v).val 1 1 ≠ 0 := by
    rw [Filter.eventually_all]
    intro v
    have hc : ContinuousAt (fun t => (flowMatrix F b t v).val 1 1) 0 :=
      (flowEntry_smooth F b v 1 1).continuous.continuousAt
    exact hc.eventually_ne (by rw [flowMatrix_zero]; simp)
  filter_upwards [hn] with t ht
  rw [KPContinuation.ChamberFlatSource.ChartMatrix.archChart_eq_insertion_chartMatrix]
  congr 1
  funext v
  exact KPContinuation.ChamberFlatSource.ChartMatrix.chartCoordinates_reconstruct (flowMatrix F b t v) (ht v)
 def chartProduct (p : ArchCoordinates F × ArchCoordinates F) : ArchCoordinates F := fun q =>
  ![p.1 q 0 + p.1 q 1 * p.2 q 0 / (1 + p.1 q 2 * p.2 q 0),
    p.1 q 1 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)^2,
    p.2 q 2 + p.1 q 2 * p.2 q 1 / (1 + p.1 q 2 * p.2 q 0)]
private theorem chartProduct_base_right (x : ArchCoordinates F) :
    chartProduct F (x,archBase F) = x := by
  funext q i
  fin_cases i <;> simp [chartProduct, archBase]
 def transport (b : KPSmoothActualFlowData.B F) (p : ArchCoordinates F × ℝ) : ArchCoordinates F :=
  chartProduct F (p.1, theta F b p.2)
 def field (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) : ArchCoordinates F :=
  fderiv ℝ (transport F b) (x,0) (0,1)
private theorem transport_zero (b : KPSmoothActualFlowData.B F) (x : ArchCoordinates F) :
    transport F b (x,0) = x := by
  simp [transport, theta_zero, chartProduct_base_right]
private theorem transport_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    ContDiffAt ℝ (⊤ : ℕ∞) (transport F b) (x,0) := by
  have hpair : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ArchCoordinates F × ℝ => (p.1,theta F b p.2)) (x,0) :=
    contDiffAt_fst.prodMk ((theta_smooth F b).comp (x,0) contDiffAt_snd)
  exact (hμ.contDiffAt ((hVo.prod hVo).mem_nhds ⟨hx, by simpa [theta_zero] using hb⟩)).comp (x,0) hpair
private theorem field_smooth (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (field F b) V := by
  intro x hx
  have ht := transport_smooth F b V hVo hb hμ x hx
  have hd := (ht.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)
  exact (hd.clm_apply contDiffAt_const).contDiffWithinAt
private theorem transport_hasDeriv (b : KPSmoothActualFlowData.B F)
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V)) (x : ArchCoordinates F) (hx : x ∈ V) :
    HasDerivAt (fun t => transport F b (x,t)) (field F b x) 0 := by
  have ht := (transport_smooth F b V hVo hb hμ x hx).differentiableAt (by simp)
  exact ht.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))

 def coordWord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (fields : ι → E → E) : List ι → (E → ℂ) → E → ℂ
  | [], u => u
  | b :: w, u => fun x => fderiv ℝ (coordWord fields w u) x (fields b x)
private theorem coordWord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (fields : ι → E → E) (U : Set E)
    (hU : IsOpen U) (hf : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) U)
    (w : List ι) (u : E → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordWord fields w u) U := by
  induction w with
  | nil => exact hu
  | cons b w ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply (hf b)

private theorem scalar_word_in_chart
    (u : KPContActualChamberNormalSeries.G F ζ hζ → ℂ)
    (huAll : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (V : Set (ArchCoordinates F)) (hVo : IsOpen V) (hb : archBase F ∈ V)
    (hVD : V ⊆ archDomain F)
    (hμ : ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (V ×ˢ V))
    (hprod : ∀ y ∈ V, ∀ x ∈ V, archChart F ζ hζ (chartProduct F (y,x)) =
      archChart F ζ hζ y * archChart F ζ hζ x)
    (w : List (KPSmoothActualFlowData.B F)) (g : KPContActualChamberNormalSeries.G F ζ hζ) :
    ∀ x ∈ V,
      w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v)
        (u) (g * archChart F ζ hζ x) =
      coordWord (field F) w (fun y => u (g * archChart F ζ hζ y)) x := by
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => u (g * archChart F ζ hζ y)) V :=
    (huAll g).mono hVD
  have hf := fun b => field_smooth F b V hVo hb hμ
  induction w with
  | nil => intro x hx; rfl
  | cons b w ih =>
    intro x hx
    let u₀ := fun y => u (g * archChart F ζ hζ y)
    let q := coordWord (field F) w u₀
    have hq : ContDiffOn ℝ (⊤ : ℕ∞) q V := coordWord_smooth (field F) V hVo hf w u₀ hu
    have hqt := ((hq.contDiffAt (hVo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have htr := transport_hasDeriv F b V hVo hb hμ x hx
    have htr0 := transport_zero F b x
    have hder : HasDerivAt (fun t => q (transport F b (x,t)))
        (fderiv ℝ q x (field F b x)) 0 := by
      have hh := (show HasFDerivAt q (fderiv ℝ q x) (transport F b (x,0)) from htr0.symm ▸ hqt).comp_hasDerivAt 0 htr
      simpa only [htr0, Function.comp_def] using! hh
    have he : (fun t : ℝ =>
        w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v)
          (u) ((g * archChart F ζ hζ x) *
            KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)))
        =ᶠ[nhds 0] (fun t => q (transport F b (x,t))) := by
      have htV : ∀ᶠ t in nhds (0 : ℝ), theta F b t ∈ V :=
        (theta_smooth F b).continuousAt.eventually (by simpa [theta_zero] using hVo.mem_nhds hb)
      have hpV : ∀ᶠ t in nhds (0 : ℝ), transport F b (x,t) ∈ V :=
        htr.continuousAt.eventually (by simpa only [htr0] using (show ∀ᶠ y in nhds x, y ∈ V from hVo.mem_nhds hx))
      filter_upwards [theta_chart F ζ hζ b, htV, hpV] with t ht htV hpV
      rw [← ht, mul_assoc, ← hprod x hx (theta F b t) htV]
      exact ih (transport F b (x,t)) hpV
    change deriv _ 0 = fderiv ℝ q x (field F b x)
    rw [he.deriv_eq]
    exact hder.deriv

theorem rightWord_hasDerivAt_of_chart_smooth
    (u : KPContActualChamberNormalSeries.G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (w : Word F) (b : KPSmoothActualFlowData.B F) (g : KPContActualChamberNormalSeries.G F ζ hζ) :
    HasDerivAt (fun t : ℝ => rightWord F ζ hζ w u
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b t)))
      (rightWord F ζ hζ (b :: w) u g) 0 := by
  obtain ⟨O, hOo, hb, hOD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  change ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (O ×ˢ O) at hμ
  change ∀ y ∈ O, ∀ x ∈ O, archChart F ζ hζ (chartProduct F (y,x)) =
    archChart F ζ hζ y * archChart F ζ hζ x at hprod
  let q := coordWord (field F) w (fun y => u (g * archChart F ζ hζ y))
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q O :=
    coordWord_smooth (field F) O hOo (fun b => field_smooth F b O hOo hb hμ)
      w _ ((hu g).mono hOD)
  have hθ := theta_smooth F b
  have hθO : ∀ᶠ t in nhds (0 : ℝ), theta F b t ∈ O :=
    hθ.continuousAt.eventually (by simpa [theta_zero] using hOo.mem_nhds hb)
  have he : (fun t : ℝ => rightWord F ζ hζ w u
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b t))) =ᶠ[nhds 0]
      (fun t => q (theta F b t)) := by
    filter_upwards [theta_chart F ζ hζ b, hθO] with t ht htO
    rw [← ht]
    exact scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod w g _ htO
  have hd : DifferentiableAt ℝ (fun t => q (theta F b t)) 0 := by
    exact (((hq.contDiffAt (by simpa [theta_zero] using hOo.mem_nhds hb)).comp 0 hθ).differentiableAt (by simp))
  have hd' := hd.congr_of_eventuallyEq he
  exact hd'.hasDerivAt

theorem rightWord_level
    (u : KPContActualChamberNormalSeries.G F ζ hζ → ℂ)
    (a : KPContActualChamberNormalSeries.G F ζ hζ)
    (ha : ∀ x, Commute (archChart F ζ hζ x) a)
    (hu : ∀ g, u (g*a) = u g) (w : Word F)
    (g : KPContActualChamberNormalSeries.G F ζ hζ) :
    rightWord F ζ hζ w u (g*a) = rightWord F ζ hζ w u g := by
  induction w generalizing g with
  | nil => exact hu g
  | cons b w ih =>
    change deriv _ 0 = deriv _ 0
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [theta_chart F ζ hζ b] with t ht
    rw [← ht, mul_assoc, (ha (theta F b t)).eq.symm, ← mul_assoc]
    exact ih _

theorem rightWord_continuous_of_chart_smooth
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (u : KPContActualChamberNormalSeries.G F ζ hζ → ℂ)
    (hu : ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u (g * archChart F ζ hζ x)) (archDomain F))
    (hlevel : ∀ g, ∀ a : KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
      u (g*a.val) = u g) (w : Word F) :
    Continuous (rightWord F ζ hζ w u) := by
  letI : IsTopologicalGroup (KPContActualChamberNormalSeries.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨O, hOo, hb, hOD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  change ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (O ×ˢ O) at hμ
  change ∀ y ∈ O, ∀ x ∈ O, archChart F ζ hζ (chartProduct F (y,x)) =
    archChart F ζ hζ y * archChart F ζ hζ x at hprod
  apply continuous_iff_continuousAt.mpr
  intro g
  let q := coordWord (field F) w (fun y => u (g * archChart F ζ hζ y))
  have hq : ContDiffOn ℝ (⊤ : ℕ∞) q O :=
    coordWord_smooth (field F) O hOo (fun b => field_smooth F b O hOo hb hμ)
      w _ ((hu g).mono hOD)
  have hbase : q (archBase F) = rightWord F ζ hζ w u g := by
    have hh := scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod w g _ hb
    simpa only [KPInterface.ResidueConstruction.Raw.archChart_base, mul_one, rightWord, q] using hh.symm
  apply tendsto_def.mpr
  intro N hN
  have hn : q ⁻¹' N ∈ nhds (archBase F) :=
    (hq.continuousOn.continuousAt (hOo.mem_nhds hb)).preimage_mem_nhds (hbase.symm ▸ hN)
  obtain ⟨W, hWN, hWo, hbW⟩ := mem_nhds_iff.mp (Filter.inter_mem hn (hOo.mem_nhds hb))
  have hWO : W ⊆ O := fun x hx => (hWN hx).2
  have hT := hthick W hWo hbW hWO U
  change ∀ᶠ y in nhds (1 : KPContActualChamberNormalSeries.G F ζ hζ),
    ∃ x ∈ W, ∃ a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
      y = archChart F ζ hζ x * a at hT
  have hg : ∀ᶠ y in nhds g, ∃ x ∈ W,
      ∃ a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U,
        g⁻¹*y = archChart F ζ hζ x * a :=
    (show ContinuousAt (fun y : KPContActualChamberNormalSeries.G F ζ hζ => g⁻¹*y) g from
      continuousAt_const.mul continuousAt_id).eventually (by simpa using hT)
  filter_upwards [hg] with y hy
  obtain ⟨x, hx, a, ha, he⟩ := hy
  have hy' : y = (g * archChart F ζ hζ x)*a := by
    calc y = g*(g⁻¹*y) := by simp
         _ = _ := by rw [he, mul_assoc]
  change rightWord F ζ hζ w u y ∈ N
  rw [hy', rightWord_level F ζ hζ u a (fun x => hcomm U a ha x)
    (fun g => hlevel g ⟨a,ha⟩) w]
  change w.foldr (fun b v => KPMsGreenFlux.rightDerivative F ζ hζ b.1 b.2 v) u
    (g * archChart F ζ hζ x) ∈ N
  rw [scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod w g x (hWO hx)]
  exact (hWN hx).1

theorem rightWord_chart_realization :
    ∃ (O : Set (ArchCoordinates F)) (fields : KPSmoothActualFlowData.B F → ArchCoordinates F → ArchCoordinates F),
      IsOpen O ∧ archBase F ∈ O ∧ O ⊆ archDomain F ∧
      (∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O) ∧
      ∀ (u : KPContActualChamberNormalSeries.G F ζ hζ → ℂ),
        (∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => u (g * archChart F ζ hζ x)) (archDomain F)) →
        ∀ (w : Word F) (g : KPContActualChamberNormalSeries.G F ζ hζ) (x : ArchCoordinates F),
          x ∈ O → rightWord F ζ hζ w u (g * archChart F ζ hζ x) =
            RightFrame.PullbackWords.directionalWord fields w
              (fun y => u (g * archChart F ζ hζ y)) x := by
  obtain ⟨O, hOo, hb, hOD, hμ, hmaps, hprod, hthick, hcomm⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  change ContDiffOn ℝ (⊤ : ℕ∞) (chartProduct F) (O ×ˢ O) at hμ
  change ∀ y ∈ O, ∀ x ∈ O, archChart F ζ hζ (chartProduct F (y,x)) =
    archChart F ζ hζ y * archChart F ζ hζ x at hprod
  refine ⟨O, field F, hOo, hb, hOD, fun b => field_smooth F b O hOo hb hμ, ?_⟩
  intro u hu w g x hx
  have he : coordWord (field F) w = RightFrame.PullbackWords.directionalWord (field F) w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [coordWord, RightFrame.PullbackWords.directionalWord, ih]
  rw [← he]
  exact scalar_word_in_chart F ζ hζ u hu O hOo hb hOD hμ hprod w g x hx

end PositiveChart

theorem actual_parameterTerm_word_flow
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V)
    (b : KPSmoothActualFlowData.B F) (g : G F ζ hζ) :
    HasDerivAt (fun t : ℝ => mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s
      (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (KPSmoothActualFlowData.flow F b t)))
      (mixedJet F ζ hζ (term F ζ hζ U ι f q) k (b :: w) s g) 0 := by
  exact PositiveChart.rightWord_hasDerivAt_of_chart_smooth F ζ hζ
    (mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s)
    (actual_parameterTerm_right_chart_smooth F ζ hζ U ι f hf q k s hs) w b g

theorem actual_term_mixed_flow
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) :
    Continuous (mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s) ∧
    ∀ (b : KPSmoothActualFlowData.B F) (g : G F ζ hζ),
      HasDerivAt
        (fun t : ℝ => mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s
          (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPSmoothActualFlowData.flow F b t)))
        (mixedJet F ζ hζ (term F ζ hζ U ι f q) k (b :: w) s g) 0 := by
  constructor
  · exact PositiveChart.rightWord_continuous_of_chart_smooth F ζ hζ U
      (mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] s)
      (actual_parameterTerm_right_chart_smooth F ζ hζ U ι f hf q k s hs)
      (actual_parameterTerm_level F ζ hζ U ι f hf q k s hs) w
  · exact actual_parameterTerm_word_flow F ζ hζ U ι f hf q k w s hs

end DedekindZetaZeroFree.KPContinuation.ChamberNormalTerm

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.IncomingCuspModes.Realization
section







noncomputable section
open scoped Classical NumberField BigOperators ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

abbrev level := KPContFlatCuspIncomingEvaluation.atlasLevel F ζ hζ C R P H U
abbrev Base := KPContActualCollarBuffer.Base F ζ hζ (level F ζ hζ C R P H U)
abbrev Covered := KPContActualCollarBuffer.Covered F ζ hζ (level F ζ hζ C R P H U)
abbrev Cusps := KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable {T : ℝ}
variable (B : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T)

def ends (a : Cusps F ζ hζ C R P H U) : Set (Covered F ζ hζ C R P H U) :=
  KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U) ⁻¹'
    KPContActualCollarBuffer.endSet F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a

def height (a : Cusps F ζ hζ C R P H U) (x : Covered F ζ hζ C R P H U) : ℝ :=
  KPContActualCollarBuffer.height F ζ hζ (level F ζ hζ C R P H U) R P H B.τ a
    (KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U) x)

def coveredPoint (a : Cusps F ζ hζ C R P H U) (ε : rootsOfUnity 3 F)
    (z : KPCuspCharts.Coordinates F) : Covered F ζ hζ C R P H U :=
  Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
    (level F ζ hζ C R P H U))
    (KPContSectorSmoothFramesSupport.cuspPoint F ζ hζ (level F ζ hζ C R P H U)
      R P H a.1 a.2 z,
      KPCuspGenuineMonodromy.central F ζ hζ ε *
        (KPContFlatCuspIncomingEvaluation.atlas F ζ hζ C R P H U).representative a.1)

def incomingValue (a : Cusps F ζ hζ C R P H U) (s : ℂ) (v : S)
    (z : KPCuspCharts.Coordinates F) : ℂ :=
  (KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s v z.2 z.1.2).val
    (QuotientAddGroup.mk z.1.1)

structure EndLift (x : Covered F ζ hζ C R P H U) where
  cusp : Cusps F ζ hζ C R P H U
  sheet : rootsOfUnity 3 F
  coordinates : KPCuspCharts.Coordinates F
  high : B.τ < coordinates.2
  point : coveredPoint F ζ hζ C R P H U cusp sheet coordinates = x

 def identitySheet_add (a : Cusps F ζ hζ C R P H U) (s : ℂ) (v w : S) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s (v+w) t x b ε =
      KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s v t x b ε +
      KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s w t x b ε := by
  rw [KPContFlatCuspIncomingEvaluation.identitySheet_reindexed,
      KPContFlatCuspIncomingEvaluation.identitySheet_reindexed,
      KPContFlatCuspIncomingEvaluation.identitySheet_reindexed]
  exact congr_fun (map_add (KPContFlatCommonLevelKernel.L F ζ hζ U ι s) v w)
    (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t x b ε)

 def identitySheet_smul (a : Cusps F ζ hζ C R P H U) (s : ℂ) (c : ℂ) (v : S) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s (c • v) t x b ε =
      c * KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s v t x b ε := by
  rw [KPContFlatCuspIncomingEvaluation.identitySheet_reindexed,
      KPContFlatCuspIncomingEvaluation.identitySheet_reindexed]
  exact congr_fun (map_smul (KPContFlatCommonLevelKernel.L F ζ hζ U ι s) c v)
    (KPContFlatCuspIncomingEvaluation.localGroup F ζ hζ C R P H U a t x b ε)

 def incomingValue_add (a : Cusps F ζ hζ C R P H U) (s : ℂ) (v w : S)
    (z : KPCuspCharts.Coordinates F) :
    incomingValue F ζ hζ C R P H U ι a s (v + w) z =
      incomingValue F ζ hζ C R P H U ι a s v z + incomingValue F ζ hζ C R P H U ι a s w z := by
  simp only [incomingValue, KPContFlatCuspIncomingEvaluation.W]
  have hfun : (fun ε => KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s (v+w) z.2 0 z.1.2 ε) =
      (fun ε => KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s v z.2 0 z.1.2 ε) +
      (fun ε => KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s w z.2 0 z.1.2 ε) := by
    funext ε; exact identitySheet_add F ζ hζ C R P H U ι a s v w z.2 0 z.1.2 ε
  rw [hfun, map_add]
  rfl

 def incomingValue_smul (a : Cusps F ζ hζ C R P H U) (s : ℂ) (c : ℂ) (v : S)
    (z : KPCuspCharts.Coordinates F) :
    incomingValue F ζ hζ C R P H U ι a s (c • v) z =
      c * incomingValue F ζ hζ C R P H U ι a s v z := by
  simp only [incomingValue, KPContFlatCuspIncomingEvaluation.W]
  have hfun : (fun ε => KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s (c • v) z.2 0 z.1.2 ε) =
      c • (fun ε => KPContFlatCuspIncomingEvaluation.identitySheet F ζ hζ C R P H U a ι s v z.2 0 z.1.2 ε) := by
    funext ε; rw [identitySheet_smul F ζ hζ C R P H U ι a s c v z.2 0 z.1.2 ε]; rfl
  rw [hfun, map_smul]
  rfl

def incomingRealization (s : ℂ) : S →ₗ[ℂ] (Covered F ζ hζ C R P H U → ℂ) where
  toFun v x := if h : Nonempty (EndLift F ζ hζ C R P H U B x) then
    let l := Classical.choice h
    (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ l.sheet : ℂ) *
      incomingValue F ζ hζ C R P H U ι l.cusp s v l.coordinates
    else 0
  map_add' := by
    intro v w
    funext x
    by_cases h : Nonempty (EndLift F ζ hζ C R P H U B x)
    · simp only [Pi.add_apply, dif_pos h]
      rw [incomingValue_add, mul_add]
    · simp only [Pi.add_apply, dif_neg h]
      simp
  map_smul' := by
    intro c v
    funext x
    by_cases h : Nonempty (EndLift F ζ hζ C R P H U B x)
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos h]
      rw [incomingValue_smul]
      ring
    · simp only [Pi.smul_apply, dif_neg h]
      simp

end DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.LevelRestriction
section







noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryRelevel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
def meetLevel (U J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
  ⟨U.toOpenSubgroup ⊓ J.toOpenSubgroup, U.isCompact.inter_right J.toOpenSubgroup.isClosed⟩
def restrictStage (U V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U) :
    KPContActualSphericalFlatStage.Stage F ζ hζ V :=
  ⟨v.val, by
    refine ⟨?_, v.property.2⟩
    intro g u
    exact v.property.1 g ⟨u.val, Subgroup.map_mono h u.property⟩⟩
@[simp] theorem restrictStage_val (U V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (h : V.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U) :
    (restrictStage F ζ hζ U V h v).val = v.val := rfl
theorem level_idempotent (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    KPShift81CoherentLevel.level F ζ hζ (KPShift81CoherentLevel.level F ζ hζ U) =
      KPShift81CoherentLevel.level F ζ hζ U := by
  unfold KPShift81CoherentLevel.level
  simp only [inf_assoc, inf_idem]
end DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryRelevel

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.IncomingCuspModes.CuspLiftTransport
section







noncomputable section
open scoped Classical NumberField BigOperators ContDiff

namespace DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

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
  (level F ζ hζ C R P H U) R P H T)

private theorem transport_coveredPoint_base (a : Cusps F ζ hζ C R P H U)
    (ε : rootsOfUnity 3 F) (z : KPCuspCharts.Coordinates F) :
    KPContSectorCoveredQuotientVocabulary.q F ζ hζ (level F ζ hζ C R P H U)
      (coveredPoint F ζ hζ C R P H U a ε z) =
      KPContActualCollarBuffer.chartLift F ζ hζ (level F ζ hζ C R P H U) R P H a z := by
  have he : coveredPoint F ζ hζ C R P H U a ε z =
      KPContSectorCoveredQuotientVocabulary.z F ζ hζ (level F ζ hζ C R P H U) ε
        (coveredPoint F ζ hζ C R P H U a 1 z) := by
    simp [coveredPoint, KPContSectorCoveredQuotientVocabulary.z_mk, map_one]
  rw [he, KPContSectorCoveredQuotientVocabulary.q_z]
  simp [coveredPoint, KPContSectorCoveredQuotientVocabulary.q_mk, map_one,
    KPContActualCollarBuffer.chartLift, KPContSectorSmoothFramesSupport.cuspPoint,
    KPContFlatCuspIncomingEvaluation.atlas]

private theorem transport_lift_pins
    (x : Covered F ζ hζ C R P H U) (l m : EndLift F ζ hζ C R P H U B x) :
    l.cusp = m.cusp ∧ l.coordinates.2 = m.coordinates.2 := by
  have hl : KPContActualCollarBuffer.chartLift F ζ hζ (level F ζ hζ C R P H U)
      R P H l.cusp l.coordinates = KPContSectorCoveredQuotientVocabulary.q F ζ hζ
        (level F ζ hζ C R P H U) x := by
    rw [← transport_coveredPoint_base F ζ hζ C R P H U, l.point]
  have hm : KPContActualCollarBuffer.chartLift F ζ hζ (level F ζ hζ C R P H U)
      R P H m.cusp m.coordinates = KPContSectorCoveredQuotientVocabulary.q F ζ hζ
        (level F ζ hζ C R P H U) x := by
    rw [← transport_coveredPoint_base F ζ hζ C R P H U, m.point]
  have hab : l.cusp = m.cusp := by
    by_contra hne
    have hlmem : _ ∈ KPContActualCollarBuffer.chartLift F ζ hζ
        (level F ζ hζ C R P H U) R P H l.cusp '' {z | B.τ < z.2} :=
      ⟨l.coordinates, l.high, rfl⟩
    have hmmem : _ ∈ KPContActualCollarBuffer.chartLift F ζ hζ
        (level F ζ hζ C R P H U) R P H m.cusp '' {z | B.τ < z.2} :=
      ⟨m.coordinates, m.high, rfl⟩
    rw [B.lift_range, hl] at hlmem
    rw [B.lift_range, hm] at hmmem
    exact Set.disjoint_left.mp (B.disjoint_ends hne) hlmem hmmem
  refine ⟨hab, ?_⟩
  have hh := B.height_coordinates l.cusp l.coordinates l.high
  have hh' := B.height_coordinates m.cusp m.coordinates m.high
  rw [hl] at hh
  rw [hm, ← hab] at hh'
  exact hh.symm.trans hh'

private theorem transport_incoming_formula (a : Cusps F ζ hζ C R P H U)
    (s : ℂ) (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (z : KPCuspCharts.Coordinates F) :
    incomingValue F ζ hζ C R P H U ι a s v z =
      KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s z.2 *
        KPContFlatCuspIncomingEvaluation.projectedScalar F ζ hζ C R P H U a
          (KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U a ι s v) := by
  simp only [incomingValue, KPContFlatCuspIncomingEvaluation.incoming_formula F ζ hζ C R P H U a ι s hs v,
    KPContFlatCuspIncomingEvaluation.b_formula, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, KPContFlatCuspIncomingEvaluation.zeroProjection_formula]

private theorem transport_central_comm (ε : rootsOfUnity 3 F)
    (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c =
      c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

private theorem transport_component_mem (γ : KPCuspArithmetic.PGL2 F)
    (c : KPCuspGenuineMonodromy.FiniteCover F ζ hζ)
    (ε η : rootsOfUnity 3 F) (u : (level F ζ hζ C R P H U).toOpenSubgroup)
    (he : KPCuspGenuineMonodromy.central F ζ hζ η * c =
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        (KPCuspGenuineMonodromy.central F ζ hζ ε * c) * u) :
    γ ∈ KPCuspGenuineMonodromy.Component F ζ hζ (level F ζ hζ C R P H U) c := by
  have hz : ∀ e : rootsOfUnity 3 F,
      KPCuspGenuineMonodromy.finiteBase F ζ hζ
        (KPCuspGenuineMonodromy.central F ζ hζ e) = 1 := by
    intro e
    have hk : KPCuspGenuineMonodromy.central F ζ hζ e ∈
        (KPCuspGenuineMonodromy.finiteBase F ζ hζ).ker := by
      rw [← (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1]
      exact ⟨e, rfl⟩
    exact hk
  have he' := congrArg (KPCuspGenuineMonodromy.finiteBase F ζ hζ) he
  simp only [map_mul, hz, one_mul] at he'
  have hlift : KPCuspGenuineMonodromy.finiteBase F ζ hζ
      (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) =
      KPFiniteComponents.diagonal F γ :=
    congrArg (fun f : KPCuspArithmetic.PGL2 F →* KPFiniteComponents.FinitePGL2 F => f γ)
      (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1
  rw [hlift] at he'
  change KPFiniteComponents.diagonal F γ ∈
    ((level F ζ hζ C R P H U).toOpenSubgroup.toSubgroup.map
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
      (MulAut.conj (KPCuspGenuineMonodromy.finiteBase F ζ hζ c)).toMonoidHom
  refine ⟨KPCuspGenuineMonodromy.finiteBase F ζ hζ (u⁻¹ :
    (level F ζ hζ C R P H U).toOpenSubgroup), ⟨_, (u⁻¹).property, rfl⟩, ?_⟩
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply,
    ]
  have h := congrArg (fun g : KPFiniteComponents.FinitePGL2 F =>
    g * (KPCuspGenuineMonodromy.finiteBase F ζ hζ (u : KPCuspGenuineMonodromy.FiniteCover F ζ hζ))⁻¹ *
      (KPCuspGenuineMonodromy.finiteBase F ζ hζ c)⁻¹) he'
  simpa [mul_assoc] using h

private theorem transport_sheet_pin (a : Cusps F ζ hζ C R P H U)
    (ε η : rootsOfUnity 3 F) (z w : KPCuspCharts.Coordinates F)
    (hz : B.τ < z.2) (hw : B.τ < w.2)
    (he : coveredPoint F ζ hζ C R P H U a ε z =
      coveredPoint F ζ hζ C R P H U a η w) :
    ∃ (g : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a)
      (δ : rootsOfUnity 3 F),
      δ ∈ KPContSectorPhaseComponentCharts.centralLevel F ζ hζ (level F ζ hζ C R P H U) ∧
      η = ε * (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g)⁻¹ * δ := by
  obtain ⟨γ, u, hx, hc⟩ := Quotient.exact he
  simp only [KPContSectorSmoothFramesSupport.cuspPoint] at hx hc
  let At := KPContFlatCuspIncomingEvaluation.atlas F ζ hζ C R P H U
  let σ := (At.cuspAtlas a.1).representative a.2
  let q := (At.cuspAtlas a.1).cusp a.2
  let Γ := KPContFlatCuspIncomingEvaluation.component F ζ hζ C R P H U a
  let c := At.representative a.1
  have hγ : γ ∈ Γ := transport_component_mem F ζ hζ C R P H U γ c ε η u hc
  let γc : Γ := ⟨γ, hγ⟩
  have hd : 0 < KPCuspLogShape.dimension F := (At.cuspAtlas a.1).geometry a.2 |>.positive_dimension
  have hzt : (At.cuspAtlas a.1).threshold < z.2 :=
    lt_of_le_of_lt (by rw [At.common_threshold]; exact B.chart_threshold_le) hz
  have hwt : (At.cuspAtlas a.1).threshold < w.2 :=
    lt_of_le_of_lt (by rw [At.common_threshold]; exact B.chart_threshold_le) hw
  have hz' : σ • KPCuspCharts.toArch F z ∈
      KPCuspSiegel.highCusp F σ (At.cuspAtlas a.1).threshold := by
    refine ⟨KPCuspCharts.toArch F z, ?_, rfl⟩
    change (At.cuspAtlas a.1).threshold < KPCuspLogShape.meanHeight _ _
    rw [KPCuspCharts.toArch_meanHeight F hd]; exact hzt
  have hw' : γ • (σ • KPCuspCharts.toArch F z) ∈
      KPCuspSiegel.highCusp F σ (At.cuspAtlas a.1).threshold := by
    rw [← hx]
    refine ⟨KPCuspCharts.toArch F w, ?_, rfl⟩
    change (At.cuspAtlas a.1).threshold < KPCuspLogShape.meanHeight _ _
    rw [KPCuspCharts.toArch_meanHeight F hd]; exact hwt
  have hp := KPContGenericEndMapRigidity.actual_high_intersection_of_endMap_injective
    F hd Γ q σ (At.cuspAtlas a.1).threshold ((At.cuspAtlas a.1).end_embedding a.2).injective
    γc (σ • KPCuspCharts.toArch F z) hz' hw'
  let g : KPContFlatCuspIncomingEvaluation.stabilizer F ζ hζ C R P H U a :=
    ⟨σ⁻¹ * γ * σ, Subgroup.mem_map.mpr ⟨γ, hp, by
      change σ⁻¹ * γ * (σ⁻¹)⁻¹ = σ⁻¹ * γ * σ
      rw [inv_inv]⟩⟩
  have hg : (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ g : KPCuspArithmetic.PGL2 F) = γ := by
    rw [KPCuspGenuineMonodromy.cuspInclusion_formula]
    change σ * (σ⁻¹ * γ * σ) * σ⁻¹ = γ
    group
  obtain ⟨v, hv⟩ := (At.line a.1).finite_comparison
    (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ g)
  change KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ
    (KPCuspGenuineMonodromy.cuspInclusion F Γ q σ g) * c =
      KPCuspGenuineMonodromy.central F ζ hζ
        (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g)⁻¹ * c * v at hv
  rw [hg] at hv
  let β := ε * (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U a g)⁻¹
  have hf : KPCuspGenuineMonodromy.central F ζ hζ η * c =
      KPCuspGenuineMonodromy.central F ζ hζ β * c * (v * u) := by
    change KPCuspGenuineMonodromy.central F ζ hζ η * c = _ at hc
    rw [← mul_assoc, ← transport_central_comm F ζ hζ ε, mul_assoc
      (KPCuspGenuineMonodromy.central F ζ hζ ε), hv] at hc
    simpa [β, map_mul, mul_assoc] using hc
  let δ := β⁻¹ * η
  refine ⟨g, δ, ?_, ?_⟩
  · change KPCuspGenuineMonodromy.central F ζ hζ δ ∈ (level F ζ hζ C R P H U).toOpenSubgroup
    have hδ : KPCuspGenuineMonodromy.central F ζ hζ δ = (v * u :
        (level F ζ hζ C R P H U).toOpenSubgroup) := by
      have hh := congrArg (fun d : KPCuspGenuineMonodromy.FiniteCover F ζ hζ =>
        c⁻¹ * (KPCuspGenuineMonodromy.central F ζ hζ β)⁻¹ * d) hf
      have hccomm : (KPCuspGenuineMonodromy.central F ζ hζ β)⁻¹ *
          KPCuspGenuineMonodromy.central F ζ hζ η * c =
          c * ((KPCuspGenuineMonodromy.central F ζ hζ β)⁻¹ *
            KPCuspGenuineMonodromy.central F ζ hζ η) := by
        rw [← map_inv, ← map_mul]
        exact transport_central_comm F ζ hζ (β⁻¹ * η) c
      have hh' : c⁻¹ * ((KPCuspGenuineMonodromy.central F ζ hζ β)⁻¹ *
          KPCuspGenuineMonodromy.central F ζ hζ η * c) =
          (v * u : (level F ζ hζ C R P H U).toOpenSubgroup) := by
        simpa [mul_assoc] using hh
      rw [hccomm, inv_mul_cancel_left] at hh'
      simpa only [δ, map_mul, map_inv] using hh'
    rw [hδ]; exact (v * u).property
  · change η = β * (β⁻¹ * η)
    group

theorem actual_endLift_incoming_transport (s : ℂ)
    (hs : s ∈ KPContinuation.spectralDomain) (v : S)
    (x : Covered F ζ hζ C R P H U)
    (l m : EndLift F ζ hζ C R P H U B x) :
    (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ l.sheet : ℂ) *
      incomingValue F ζ hζ C R P H U ι l.cusp s v l.coordinates =
    (KPContSectorCoveredQuotientVocabulary.chi F ζ hζ m.sheet : ℂ) *
      incomingValue F ζ hζ C R P H U ι m.cusp s v m.coordinates := by
  obtain ⟨hab, ht⟩ := transport_lift_pins F ζ hζ C R P H U B x l m
  have he := l.point.trans m.point.symm
  rw [← hab] at he
  obtain ⟨g, δ, hδ, hsheet⟩ := transport_sheet_pin F ζ hζ C R P H U B
    l.cusp l.sheet m.sheet l.coordinates m.coordinates l.high m.high he
  let e := KPContFlatCuspIncomingEvaluation.sheetEvaluation F ζ hζ C R P H U l.cusp ι s v
  let a := KPContFlatCuspIncomingEvaluation.projectedScalar F ζ hζ C R P H U l.cusp e
  have hr : (KPCuspGenuineMonodromy.chi F ζ hζ
      (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U l.cusp g)⁻¹ : ℂ) * a = a := by
    have h := KPContFlatCuspIncomingEvaluation.projectedScalar_stabilizer
      F ζ hζ C R P H U l.cusp ι s hs v g⁻¹
    simpa only [map_inv] using h
  have ha : a ∈ KPContFlatCuspIncomingEvaluation.Coefficient F ζ hζ C R P H U :=
    (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U l.cusp e).property.1.1 0
  have hd : (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ) * a = a := ha δ hδ
  rw [← hab, transport_incoming_formula F ζ hζ C R P H U ι l.cusp s hs v,
    transport_incoming_formula F ζ hζ C R P H U ι l.cusp s hs v, ← ht,
    KPContSectorCoveredQuotientVocabulary.chi_coe,
    KPContSectorCoveredQuotientVocabulary.chi_coe, hsheet]
  simp only [map_mul, Units.val_mul]
  change (KPCuspGenuineMonodromy.chi F ζ hζ l.sheet : ℂ) * (_ * a) =
    (((KPCuspGenuineMonodromy.chi F ζ hζ l.sheet : ℂ) *
      (KPCuspGenuineMonodromy.chi F ζ hζ
        (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U l.cusp g)⁻¹ : ℂ)) *
      (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ)) * (_ * a)
  calc
    _ = (KPCuspGenuineMonodromy.chi F ζ hζ l.sheet : ℂ) *
        (KPIncomingCasimir.heightFactor (Module.finrank ℚ F / 2) s l.coordinates.2 *
          ((KPCuspGenuineMonodromy.chi F ζ hζ
            (KPContFlatCuspIncomingEvaluation.rho F ζ hζ C R P H U l.cusp g)⁻¹ : ℂ) *
            ((KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ) * a))) := by rw [hd, hr]
    _ = _ := by ring

end DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.IncomingCuspModes.LocalCubicSheetLifts
section






noncomputable section
open scoped Classical NumberField ContDiff
open Topology

namespace DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

 def inverseLinear (F : Type) [Field F] [NumberField F] (hd : 0 < KPCuspLogShape.dimension F) :
    KPArch.Space (KPCuspLogShape.dimension F) →ₗ[ℝ] KPCuspCharts.Coordinates F where
  toFun := (KPCuspCharts.toArchHomeomorph F hd).symm
  map_add' z w := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        ext i
        simp [KPCuspCharts.toArchHomeomorph, KPCuspLogShape.shapeCoordinates,
          KPCuspLogShape.meanHeight, Finset.sum_add_distrib]
        ring
    · simp [KPCuspCharts.toArchHomeomorph, KPCuspLogShape.meanHeight, Finset.sum_add_distrib]
      ring
  map_smul' c z := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · apply Subtype.ext
        ext i
        simp [KPCuspCharts.toArchHomeomorph, KPCuspLogShape.shapeCoordinates,
          KPCuspLogShape.meanHeight, Finset.mul_sum]
        rw [← Finset.mul_sum]
        ring
    · simp [KPCuspCharts.toArchHomeomorph, KPCuspLogShape.meanHeight]
      rw [← Finset.mul_sum]
      ring

private theorem inverse_smooth (F : Type) [Field F] [NumberField F] (hd : 0 < KPCuspLogShape.dimension F) :
    ContDiff ℝ (⊤ : ℕ∞) (KPCuspCharts.toArchHomeomorph F hd).symm :=
  (inverseLinear F hd).toContinuousLinearMap.contDiff

private theorem action_smooth (F : Type) [Field F] [NumberField F]
    (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : KPCuspGenuineMonodromy.SymmetricSpace F => γ • x) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  rw [← hG]
  have he : (fun x : KPCuspGenuineMonodromy.SymmetricSpace F =>
      (Matrix.ProjGenLinGroup.mk G : KPCuspArithmetic.PGL2 F) • x) = KPCuspSiegel.glAction F G := by
    funext x; exact KPCuspSiegel.action_mk F G x
  rw [he]
  exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
    (fun k => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F k).embedding G)).of_le le_top

theorem actual_end_local_smooth_lift
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {T : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (level F ζ hζ C R P H U) R P H T)
    (a : Cusps F ζ hζ C R P H U)
    (i : Fin (H.atlas (level F ζ hζ C R P H U)).componentCount)
    (y : KPCuspGenuineMonodromy.SymmetricSpace F)
    (hy : Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
        (level F ζ hζ C R P H U))
      (y, (H.atlas (level F ζ hζ C R P H U)).representative i) ∈
        ends F ζ hζ C R P H U buffer a) :
    ∃ V : Set (KPCuspGenuineMonodromy.SymmetricSpace F), IsOpen V ∧ y ∈ V ∧
      ∃ ε : rootsOfUnity 3 F,
      ∃ z : KPCuspGenuineMonodromy.SymmetricSpace F → KPCuspCharts.Coordinates F,
        ContDiffOn ℝ (⊤ : ℕ∞) z V ∧
        ∀ y' ∈ V, buffer.τ < (z y').2 ∧
          coveredPoint F ζ hζ C R P H U a ε (z y') =
            Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ
              (level F ζ hζ C R P H U))
              (y', (H.atlas (level F ζ hζ C R P H U)).representative i) := by
  let Vlevel := level F ζ hζ C R P H U
  let A := H.atlas Vlevel
  have hbase : KPContSectorCoveredQuotientVocabulary.q F ζ hζ Vlevel
      (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ Vlevel)
        (y, A.representative i)) ∈
      KPContActualCollarBuffer.endSet F ζ hζ Vlevel R P H buffer.τ a := hy
  rw [← buffer.lift_range a] at hbase
  obtain ⟨p, hp, hpbase⟩ := hbase
  have hq : KPContSectorCoveredQuotientVocabulary.q F ζ hζ Vlevel
      (coveredPoint F ζ hζ C R P H U a 1 p) =
      KPContSectorCoveredQuotientVocabulary.q F ζ hζ Vlevel
      (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ Vlevel)
        (y, A.representative i)) := by
    change Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ Vlevel)
      (_, _) = _
    simpa only [coveredPoint, map_one, one_mul,
      KPContSectorSmoothFramesSupport.cuspPoint,
      KPContFlatCuspIncomingEvaluation.atlas, KPContActualCollarBuffer.chartLift] using hpbase
  obtain ⟨ε, hε⟩ := (KPContSectorQuotientRelationsComparison.q_eq_iff F ζ hζ Vlevel _ _).mp hq
  have hpoint : coveredPoint F ζ hζ C R P H U a ε p =
      Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ Vlevel)
        (y, A.representative i) := by
    have ht := hε.symm
    unfold coveredPoint at ht
    simp only [map_one, one_mul] at ht
    change KPContSectorCoveredQuotientVocabulary.z F ζ hζ Vlevel ε
      (Quotient.mk (KPContSectorCoveredQuotientVocabulary.coveredRelation F ζ hζ Vlevel)
        (KPContSectorSmoothFramesSupport.cuspPoint F ζ hζ Vlevel R P H a.1 a.2 p,
          A.representative a.1)) = _ at ht
    rw [KPContSectorCoveredQuotientVocabulary.z_mk] at ht
    exact ht
  obtain ⟨γ, u, harch, hfin⟩ := Quotient.exact hpoint
  let σ := ((H.atlas Vlevel).cuspAtlas a.1).representative a.2
  let δ := γ * σ
  let z := fun y' : KPCuspGenuineMonodromy.SymmetricSpace F =>
    (KPCuspCharts.toArchHomeomorph F buffer.positive_dimension).symm (δ⁻¹ • y')
  have hz : ContDiff ℝ (⊤ : ℕ∞) z :=
    (inverse_smooth F buffer.positive_dimension).comp (action_smooth F δ⁻¹)
  have hδ : y = δ • KPCuspCharts.toArch F p := by
    simpa only [coveredPoint, KPContSectorSmoothFramesSupport.cuspPoint, mul_smul,
      σ, δ] using harch
  have hzy : z y = p := by
    dsimp [z]
    rw [hδ, inv_smul_smul]
    exact (KPCuspCharts.toArchHomeomorph F buffer.positive_dimension).symm_apply_apply p
  refine ⟨{y' | buffer.τ < (z y').2}, ?_, ?_, ε, z, hz.contDiffOn, ?_⟩
  · exact isOpen_lt continuous_const hz.continuous.snd
  · change buffer.τ < (z y).2
    rwa [hzy]
  · intro y' hy'
    refine ⟨hy', Quotient.sound ?_⟩
    refine ⟨γ, u, ?_, hfin⟩
    change y' = γ • (σ • KPCuspCharts.toArch F (z y'))
    rw [← mul_smul]
    change y' = δ • (KPCuspCharts.toArchHomeomorph F buffer.positive_dimension) (z y')
    dsimp only [z]
    rw [(KPCuspCharts.toArchHomeomorph F buffer.positive_dimension).apply_symm_apply,
      smul_inv_smul]

end DedekindZetaZeroFree.KPContActualCutoffSmoothDescent

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RationalSummands.ParameterDerivatives
section






noncomputable section
open scoped Classical NumberField BigOperators Topology ContDiff

namespace DedekindZetaZeroFree.KPContinuation.ChamberNormalTerm

open KPContActualChamberNormalSeries

section GenericChart
open scoped Topology
variable {A E Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option backward.isDefEq.respectTransparency.types false in

theorem chartPartialEq (h : A → E → Y) (s : A) (z : E)
    (hh : DifferentiableAt ℝ (Function.uncurry h) (s, z)) :
    fderiv ℝ (h s) z =
      (fderiv ℝ (Function.uncurry h) (s, z)).comp (ContinuousLinearMap.inr ℝ A E) := by
  exact (hh.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv

set_option backward.isDefEq.respectTransparency.types false in

theorem chartMixedPartial (h : A → E → Y) (s : A) (z : E)
    (hh : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry h) (s, z)) (v : A) (w : E) :
    (fderiv ℝ (fun t => fderiv ℝ (h t) z) s) v w =
      (fderiv ℝ (fun x => fderiv ℝ (fun t => h t x) s) z) w v := by
  let H := Function.uncurry h
  let D := fderiv ℝ H
  let L := ContinuousLinearMap.inl ℝ A E
  let R := ContinuousLinearMap.inr ℝ A E
  let CR := (ContinuousLinearMap.compL ℝ E (A × E) Y).flip R
  let CL := (ContinuousLinearMap.compL ℝ A (A × E) Y).flip L
  have hD : HasFDerivAt D (fderiv ℝ D (s, z)) (s, z) :=
    (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp) |>.hasFDerivAt
  have hs : (fun t => fderiv ℝ (h t) z) =ᶠ[𝓝 s]
      (fun t => CR (D (t, z))) := by
    have hn := (hh.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually hn] with t ht
    exact chartPartialEq h t z (ht.differentiableAt (by simp))
  have hz : (fun x => fderiv ℝ (fun t => h t x) s) =ᶠ[𝓝 z]
      (fun x => CL (D (s, x))) := by
    have hn := (hh.of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)).eventually (by simp)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hn] with x hx
    have hd : HasFDerivAt H (D (s, x)) (s, x) := (hx.differentiableAt (by simp)).hasFDerivAt
    have hleft : HasFDerivAt (fun t : A => H (t, x)) (CL (D (s, x))) s :=
      by convert hd.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x) using 1 <;> rfl
    exact hleft.fderiv
  have hsd := CR.hasFDerivAt.comp s (hD.comp s (hasFDerivAt_prodMk_left s z))
  have hzd := CL.hasFDerivAt.comp z (hD.comp z (hasFDerivAt_prodMk_right s z))
  have hsde := hsd.fderiv
  have hzde := hzd.fderiv
  dsimp only [Function.comp_def] at hsde hzde
  rw [hs.fderiv_eq, hz.fderiv_eq, hsde, hzde]
  exact (hh.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, w)

end GenericChart

namespace ParameterChart
open Filter
variable {A E Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y]
set_option backward.isDefEq.respectTransparency.types false in
private lemma partial_snd_hasDeriv (h k : ℂ → E → Y) (Ω : Set ℂ) (hΩ : IsOpen Ω) (U : Set E) (hU : IsOpen U)
 (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Ω ×ˢ U))
 (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Ω ×ˢ U))
 (hd : ∀ s ∈ Ω, ∀ z, z ∈ U → HasDerivAt (fun t => h t z) (k s z) s)
 (s : ℂ) (hs : s ∈ Ω) (z : E) (hz : z ∈ U) :
 HasDerivAt (fun t => fderiv ℝ (h t) z) (fderiv ℝ (k s) z) s := by
 have hlocal := hh.contDiffAt ((hΩ.prod hU).mem_nhds (show (s,z) ∈ Ω ×ˢ U from ⟨hs,hz⟩))
 have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
     (fun q : ℂ × E => h q.1 q.2) (s,z) := hlocal
 have hder : DifferentiableAt ℝ (fun t => fderiv ℝ (h t) z) s := by
   have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
       (Function.uncurry (fun t x => h t x)) (s,z) := hlocal
   exact (h2.fderiv (g := fun _ : ℂ => z) (m := (⊤ : ℕ∞)) contDiffAt_const (by simp)).differentiableAt (by simp)
 have heq : (ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ (k s) z)).restrictScalars ℝ =
     fderiv ℝ (fun t => fderiv ℝ (h t) z) s := by
   ext d w
   rw [chartMixedPartial h s z hlocal d w]
   have ht : (fun x => (fderiv ℝ (fun t => h t x) s) d) =ᶠ[𝓝 z]
       (fun x => d • k s x) := by
     filter_upwards [hU.mem_nhds hz] with x hx
     rw [((hd s hs x hx).hasFDerivAt.restrictScalars ℝ).fderiv]
     rfl
   have hp := (hk.contDiffAt ((hΩ.prod hU).mem_nhds (show (s,z) ∈ Ω ×ˢ U from ⟨hs,hz⟩))).comp
     z (contDiffAt_const.prodMk contDiffAt_id)
   have hf := hp.differentiableAt (by simp)
   have hswap : ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (fun x t => h t x)) (z,s) :=
     hlocal.comp (z,s) (contDiff_snd.prodMk contDiff_fst).contDiffAt
   have happ := (ContinuousLinearMap.apply ℝ Y d).hasFDerivAt.comp z
     ((hswap.fderiv (g := fun _ : E => s) (m := (⊤ : ℕ∞)) contDiffAt_const (by simp)).differentiableAt (by simp)).hasFDerivAt
   have he : (fderiv ℝ (fun x => (fderiv ℝ (fun t => h t x) s) d) z) w =
       ((fderiv ℝ (fun x => fderiv ℝ (fun t => h t x) s) z) w) d := by
     have he := happ.fderiv
     dsimp only [Function.comp_def] at he
     convert congrArg (fun T : E →L[ℝ] Y => T w) he using 1 <;> rfl
   rw [← he, ht.fderiv_eq]
   have hf' : DifferentiableAt ℝ (k s) z := hf
   change (d • fderiv ℝ (k s) z) w = (fderiv ℝ (d • k s) z) w
   rw [fderiv_const_smul hf' d]
 exact hasFDerivAt_of_restrictScalars ℝ hder.hasFDerivAt heq

section Words
variable {B : Type*}
open RightFrame.PullbackWords

private lemma joint_word (Ω : Set ℂ) (hΩ : IsOpen Ω) (O : Set E) (hO : IsOpen O)
    (fields : B → E → E) (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O)
    (h : ℂ → E → ℂ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Ω ×ˢ O)) (w : List B) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℂ × E => directionalWord fields w (h p.1) p.2) (Ω ×ˢ O) := by
  induction w with
  | nil => exact hh
  | cons b w ih =>
    intro p hp
    have hlocal := ih.contDiffAt ((hΩ.prod hO).mem_nhds hp)
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : (ℂ × E) × E => directionalWord fields w (h q.1.1) q.2) (p,p.2) :=
      hlocal.comp (p,p.2) (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
    have hd := ContDiffAt.fderiv (f := fun q : ℂ × E => directionalWord fields w (h q.1))
      (g := fun q : ℂ × E => q.2) (m := (⊤ : ℕ∞)) hcomp contDiff_snd.contDiffAt (by simp)
    exact (hd.clm_apply ((hfields b).contDiffAt (hO.mem_nhds hp.2) |>.comp p contDiffAt_snd)).contDiffWithinAt

theorem word_hasDeriv (Ω : Set ℂ) (hΩ : IsOpen Ω) (O : Set E) (hO : IsOpen O)
    (fields : B → E → E) (hfields : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (fields b) O)
    (h k : ℂ → E → ℂ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry h) (Ω ×ˢ O))
    (hk : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry k) (Ω ×ˢ O))
    (hd : ∀ s ∈ Ω, ∀ x ∈ O, HasDerivAt (fun z => h z x) (k s x) s)
    (w : List B) (s : ℂ) (hs : s ∈ Ω) (x : E) (hx : x ∈ O) :
    HasDerivAt (fun z => directionalWord fields w (h z) x)
      (directionalWord fields w (k s) x) s := by
  induction w generalizing s x with
  | nil => exact hd s hs x hx
  | cons b w ih =>
    have hp := partial_snd_hasDeriv
      (fun z x => directionalWord fields w (h z) x)
      (fun z x => directionalWord fields w (k z) x) Ω hΩ O hO
      (joint_word Ω hΩ O hO fields hfields h hh w)
      (joint_word Ω hΩ O hO fields hfields k hk w) ih s hs x hx
    let ev : (E →L[ℝ] ℂ) →L[ℂ] ℂ :=
      { toFun := fun T => T (fields b x)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl
        cont := (ContinuousLinearMap.apply ℝ ℂ (fields b x)).continuous }
    exact ev.hasFDerivAt.comp_hasDerivAt s hp

end Words

end ParameterChart

section ActualSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U) (f : ℂ → S)

private theorem term_holomorphic
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (q : Q F) (g : G F ζ hζ) :
    DifferentiableOn ℂ (fun s => term F ζ hζ U ι f q s g) V := by
  let ev : S →ₗ[ℂ] ℂ :=
    (LinearMap.proj (lift F ζ hζ q * g)).comp
      (KPContActualSphericalFlatStage.L F ζ hζ U ι 0)
  have hev : DifferentiableOn ℂ (fun s => ev (f s)) KPContinuation.spectralDomain :=
    ((⟨ev, ev.continuous_of_finiteDimensional⟩ : S →L[ℂ] ℂ).differentiable.comp_differentiableOn hf)
  have heq : (fun s => term F ζ hζ U ι f q s g) = fun s =>
      Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ (lift F ζ hζ q * g) : ℂ)) *
        ev (f s) := by
    funext s
    simp only [term, ev, LinearMap.comp_apply, LinearMap.proj_apply,
      KPContFlatCommonLevelKernel.L_formula, zero_mul, Complex.exp_zero, one_mul]
  rw [heq]
  apply ((Differentiable.differentiableOn (by fun_prop)).mul hev).mono
  intro z hz; change -(1 : ℝ)/6 < z.re; change (1 : ℝ)/3 < z.re at hz; linarith

theorem actual_parameterTerm_hasDeriv
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (q : Q F)
    (k : ℕ) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    HasDerivAt (fun z => mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] z g)
      (mixedJet F ζ hζ (term F ζ hζ U ι f q) (k+1) [] s g) s := by
  have hd := ((term_holomorphic F ζ hζ U ι f hf q g).contDiffOn
    (n := ⊤) KPChamberL2Defect.chamber_isOpen).differentiableOn_iteratedDerivWithin
    (m := k) (by simp) KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
  have hh := (hd.differentiableAt (KPChamberL2Defect.chamber_isOpen.mem_nhds hs)).hasDerivAt
  change HasDerivAt (fun z => iteratedDerivWithin k (fun t => term F ζ hζ U ι f q t g) V z)
    (iteratedDerivWithin (k+1) (fun t => term F ζ hζ U ι f q t g) V s) s
  rw [iteratedDerivWithin_succ, derivWithin_of_isOpen KPChamberL2Defect.chamber_isOpen hs]
  exact hh

private theorem alpha_right_chart_smooth (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (KPContFlatSourceRecipe.alpha F ζ hζ
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x) : ℂ))
      (KPGlobalResidualConstruction.archDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨O, q, hO, hxO, hq, hqO, heq⟩ :=
    KPLiteralChamber.literal_right_to_left_chart_local_transition F ζ hζ g x₀ hx₀
  refine ⟨O, hO, hxO, ?_⟩
  have hleft := (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (KPContFlatLogNormSmooth.alpha_groupArchChart_mul_contDiffOn F ζ hζ
      (g * KPGlobalResidualConstruction.archChart F ζ hζ x₀))).of_le
    (show (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≤ ω by simp)
  have hc := hleft.comp hq hqO
  apply (hc.congr (fun x hx => congrArg
    (fun g => (KPContFlatSourceRecipe.alpha F ζ hζ g : ℂ)) (heq x hx))).mono
  exact Set.inter_subset_right

theorem actual_parameterSection_joint_right_chart_smooth
    (m : ℕ) (v : S) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℂ × KPGlobalResidualConstruction.ArchCoordinates F =>
        KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
          (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) m p.1 v
          (g * KPGlobalResidualConstruction.archChart F ζ hζ p.2))
      (Set.univ ×ˢ KPGlobalResidualConstruction.archDomain F) := by
  have hmaps : Set.MapsTo (fun p : ℂ × KPGlobalResidualConstruction.ArchCoordinates F => p.2)
      (Set.univ ×ˢ KPGlobalResidualConstruction.archDomain F)
      (KPGlobalResidualConstruction.archDomain F) := fun p hp => hp.2
  have hα := (alpha_right_chart_smooth F ζ hζ g).comp contDiffOn_snd hmaps
  have hzero := (actual_parameterSection_right_chart_smooth F ζ hζ U ι 0 0 v g).comp
    contDiffOn_snd hmaps
  have heq : (fun p : ℂ × KPGlobalResidualConstruction.ArchCoordinates F =>
      KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
        (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) m p.1 v
        (g * KPGlobalResidualConstruction.archChart F ζ hζ p.2)) =
      fun p => (KPContFlatSourceRecipe.alpha F ζ hζ
        (g * KPGlobalResidualConstruction.archChart F ζ hζ p.2) : ℂ)^m *
      Complex.exp (p.1 * (KPContFlatSourceRecipe.alpha F ζ hζ
        (g * KPGlobalResidualConstruction.archChart F ζ hζ p.2) : ℂ)) *
      KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
        (KPContActualSphericalFlatStage.coreInclusion F ζ hζ U ι) 0 0 v
        (g * KPGlobalResidualConstruction.archChart F ζ hζ p.2) := by
    funext p
    simp only [KPContFlatStageJetHolomorphy.parameterSection,
      KPContFlatStageJetHolomorphy.L, KPContFlatSourceRecipe.flatR_formula,
      pow_zero, zero_mul, Complex.exp_zero, one_mul]
    ring
  rw [heq]
  exact ((hα.pow m).mul (contDiffOn_fst.mul hα).cexp).mul hzero

theorem actual_parameterTerm_joint_right_chart_smooth
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (q : Q F)
    (k : ℕ) (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℂ × KPGlobalResidualConstruction.ArchCoordinates F =>
        mixedJet F ζ hζ (term F ζ hζ U ι f q) k [] p.1
          (g * KPGlobalResidualConstruction.archChart F ζ hζ p.2))
      (V ×ˢ KPGlobalResidualConstruction.archDomain F) := by
  let B := Module.finBasis ℂ S
  have hVΩ : V ⊆ KPContinuation.spectralDomain := by
    intro z hz; change -(1 : ℝ)/6 < z.re; change (1 : ℝ)/3 < z.re at hz; linarith
  have hc (i : Fin (Module.finrank ℂ S)) (j : ℕ) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (iteratedDerivWithin j (fun z => B.repr (f z) i) V) V := by
    have hh : DifferentiableOn ℂ (fun z => B.repr (f z) i) V :=
      ((⟨B.coord i, (B.coord i).continuous_of_finiteDimensional⟩ : S →L[ℂ] ℂ).differentiable.comp_differentiableOn
        (hf.mono hVΩ))
    exact (((hh.contDiffOn (n := ⊤) KPChamberL2Defect.chamber_isOpen).differentiableOn_iteratedDerivWithin
      (m := j) (by simp) KPChamberL2Defect.chamber_isOpen.uniqueDiffOn).contDiffOn
      (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) KPChamberL2Defect.chamber_isOpen).restrict_scalars ℝ
  apply ContDiffOn.congr _ (fun p (hp : p ∈ V ×ˢ KPGlobalResidualConstruction.archDomain F) =>
    actual_parameterTerm_formula F ζ hζ U ι f hf q k p.1 hp.1 _)
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  have hcoeff := (hc i j).comp contDiffOn_fst
    (show Set.MapsTo (fun p : ℂ × KPGlobalResidualConstruction.ArchCoordinates F => p.1)
      (V ×ˢ KPGlobalResidualConstruction.archDomain F) V from fun p hp => hp.1)
  have hsection := (actual_parameterSection_joint_right_chart_smooth F ζ hζ U ι (k-j)
    (B i) (lift F ζ hζ q * g)).mono (Set.prod_mono (Set.subset_univ V) Set.Subset.rfl)
  exact (contDiffOn_const.mul hcoeff).mul (by simpa only [mul_assoc] using hsection)

theorem actual_mixedTerm_hasDeriv
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain) (q : Q F)
    (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    HasDerivAt (fun z => mixedJet F ζ hζ (term F ζ hζ U ι f q) k w z g)
      (mixedJet F ζ hζ (term F ζ hζ U ι f q) (k+1) w s g) s := by
  obtain ⟨O, fields, hOo, hb, hOD, hfields, hword⟩ :=
    PositiveChart.rightWord_chart_realization F ζ hζ
  let H := fun (j : ℕ) (z : ℂ) (x : KPGlobalResidualConstruction.ArchCoordinates F) =>
    mixedJet F ζ hζ (term F ζ hζ U ι f q) j [] z
      (g * KPGlobalResidualConstruction.archChart F ζ hζ x)
  have hH (j : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (H j)) (V ×ˢ O) :=
    (actual_parameterTerm_joint_right_chart_smooth F ζ hζ U ι f hf q j g).mono
      (Set.prod_mono Set.Subset.rfl hOD)
  have hd : ∀ z ∈ V, ∀ x ∈ O, HasDerivAt (fun t => H k t x) (H (k+1) z x) z := by
    intro z hz x hx
    exact actual_parameterTerm_hasDeriv F ζ hζ U ι f hf q k z hz _
  have hp := ParameterChart.word_hasDeriv V KPChamberL2Defect.chamber_isOpen
    O hOo fields hfields (H k) (H (k+1)) (hH k) (hH (k+1)) hd w s hs
    (KPGlobalResidualConstruction.archBase F) hb
  have heq (j : ℕ) (z : ℂ) (hz : z ∈ V) :
      mixedJet F ζ hζ (term F ζ hζ U ι f q) j w z g =
        RightFrame.PullbackWords.directionalWord fields w (H j z)
          (KPGlobalResidualConstruction.archBase F) := by
    have hh := hword (mixedJet F ζ hζ (term F ζ hζ U ι f q) j [] z)
      (actual_parameterTerm_right_chart_smooth F ζ hζ U ι f hf q j z hz) w g
      (KPGlobalResidualConstruction.archBase F) hb
    simpa only [KPInterface.ResidueConstruction.Raw.archChart_base, mul_one, H,
      mixedJet, rightWord, List.foldr_nil] using hh
  rw [← heq (k+1) s hs] at hp
  exact hp.congr_of_eventuallyEq (Filter.Eventually.mono
    (KPChamberL2Defect.chamber_isOpen.mem_nhds hs) (fun z hz => heq k z hz))

end ActualSource

theorem actual_term_word_parameter
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (q : Q F) (k : ℕ) (w : Word F) (s : ℂ) (hs : s ∈ V) (g : G F ζ hζ) :
    (iteratedDerivWithin k (fun z => rightWord F ζ hζ w (term F ζ hζ U ι f q z) g) V s =
      mixedJet F ζ hζ (term F ζ hζ U ι f q) k w s g) ∧
    HasDerivAt (fun z => mixedJet F ζ hζ (term F ζ hζ U ι f q) k w z g)
      (mixedJet F ζ hζ (term F ζ hζ U ι f q) (k + 1) w s g) s := by
  have heq (j : ℕ) (z : ℂ) (hz : z ∈ V) :
      iteratedDerivWithin j (fun t => rightWord F ζ hζ w (term F ζ hζ U ι f q t) g) V z =
        mixedJet F ζ hζ (term F ζ hζ U ι f q) j w z g := by
    induction j generalizing z with
    | zero => simp only [mixedJet, iteratedDerivWithin_zero]
    | succ j ih =>
      rw [iteratedDerivWithin_succ]
      rw [derivWithin_congr (fun t ht => ih t ht) (ih z hz)]
      exact (actual_mixedTerm_hasDeriv F ζ hζ U ι f hf q j w z hz g).hasDerivWithinAt.derivWithin
        (KPChamberL2Defect.chamber_isOpen.uniqueDiffWithinAt hz)
  exact ⟨heq k s hs, actual_mixedTerm_hasDeriv F ζ hζ U ι f hf q k w s hs g⟩

end DedekindZetaZeroFree.KPContinuation.ChamberNormalTerm

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.Cusps.CutoffDerivativeBounds
section








section

noncomputable section
open scoped ContDiff
open Filter Topology Real
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.RadialProfile

def theta (t : ℝ) : ℝ := 1 - smoothTransition t

theorem theta_smooth : ContDiff ℝ (⊤ : ℕ∞) theta :=
  contDiff_const.sub smoothTransition.contDiff

theorem theta_one {t : ℝ} (ht : t ≤ 0) : theta t = 1 := by
  simp [theta, smoothTransition.zero_of_nonpos ht]

theorem theta_zero {t : ℝ} (ht : 1 ≤ t) : theta t = 0 := by
  simp [theta, smoothTransition.one_of_one_le ht]

private theorem theta_deriv_zero {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) 1) :
    deriv theta t = 0 := by
  have h : theta =ᶠ[nhds t] (fun _ => theta t) := by
    by_cases h0 : 0 ≤ t
    · have h1 : 1 < t := lt_of_not_ge (fun h1 => ht ⟨h0,h1⟩)
      filter_upwards [eventually_gt_nhds h1] with u hu
      rw [theta_zero hu.le, theta_zero h1.le]
    · have h0' : t < 0 := lt_of_not_ge h0
      filter_upwards [eventually_lt_nhds h0'] with u hu
      rw [theta_one hu.le, theta_one h0'.le]
  rw [h.deriv_eq]
  simp

theorem theta_deriv_compact : HasCompactSupport (deriv theta) := by
  exact HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun t ht => theta_deriv_zero ht)

theorem theta_derivatives_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
    ‖deriv theta t‖ ≤ B ∧ ‖deriv (deriv theta) t‖ ≤ B := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv theta) := theta_smooth.deriv'
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv theta)) := h1.deriv'
  obtain ⟨B1,hB1⟩ := theta_deriv_compact.isCompact.exists_bound_of_continuousOn'
    (f := fun t => Multiplicative.ofAdd (deriv theta t)) h1.continuous.continuousOn
  obtain ⟨B2,hB2⟩ := theta_deriv_compact.deriv.isCompact.exists_bound_of_continuousOn'
    (f := fun t => Multiplicative.ofAdd (deriv (deriv theta) t)) h2.continuous.continuousOn
  refine ⟨max 0 (max B1 B2), le_max_left _ _, fun t => ⟨?_, ?_⟩⟩
  · by_cases ht : t ∈ tsupport (deriv theta)
    · exact (hB1 t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_left _ _
  · by_cases ht : t ∈ tsupport (deriv (deriv theta))
    · exact (hB2 t ht).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_left _ _

def mean (d : ℕ) : HyperbolicChart.Space d →L[ℝ] ℝ :=
  (d : ℝ)⁻¹ • ∑ i : Fin d,
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin 3 => ℝ) (i,2)

theorem mean_apply (d : ℕ) (p : HyperbolicChart.Space d) :
    mean d p = (d : ℝ)⁻¹ * ∑ i : Fin d, p (i,2) := by
  simp [mean]

theorem mean_coordinate (d : ℕ) (i : Fin d) (k : Fin 3) :
    mean d (HyperbolicChart.coordinateVector d i k) =
      if k = 2 then (d : ℝ)⁻¹ else 0 := by
  simp only [mean_apply, HyperbolicChart.coordinateVector]
  rw [Finset.sum_eq_single i]
  · simp [eq_comm]
  · intro j hj hji
    simp [hji]
  · simp

theorem radial_partial (d : ℕ) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (i : Fin d) (k : Fin 3) (p : HyperbolicChart.Space d) :
    HyperbolicChart.coordinateDerivative d i k (fun q => g (mean d q)) p =
      if k = 2 then (d : ℂ)⁻¹ * deriv g (mean d p) else 0 := by
  unfold HyperbolicChart.coordinateDerivative
  change fderiv ℝ (g ∘ mean d) p _ = _
  rw [fderiv_comp p (hg _) (mean d).differentiableAt,
    ContinuousLinearMap.comp_apply, (mean d).fderiv, fderiv_eq_smul_deriv,
    mean_coordinate]
  split_ifs <;> simp [Algebra.smul_def, mul_comm]

theorem radial_differential (d : ℕ) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (p : HyperbolicChart.Space d) (i : Fin d) (k : Fin 3) :
    HyperbolicChart.differential d (fun q => g (mean d q)) p i k =
      if k = 0 then (d : ℂ)⁻¹ * deriv g (mean d p) else 0 := by
  fin_cases k <;> simp [HyperbolicChart.differential, radial_partial d g hg]

theorem radial_laplacian (d : ℕ) (hd : 0 < d) (g : ℝ → ℂ)
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (p : HyperbolicChart.Space d) :
    HyperbolicChart.laplacian d (fun q => g (mean d q)) p =
      -(d : ℂ)⁻¹ * deriv (deriv g) (mean d p) + 2 * deriv g (mean d p) := by
  have h2 (i : Fin d) : HyperbolicChart.coordinateDerivative d i 2
      (fun q => g (mean d q)) = fun q => (d : ℂ)⁻¹ * deriv g (mean d q) := by
    funext q; simp [radial_partial d g hg]
  have h0 (i : Fin d) : HyperbolicChart.coordinateDerivative d i 0
      (fun q => g (mean d q)) = 0 := by
    funext q; simp [radial_partial d g hg]
  have h1 (i : Fin d) : HyperbolicChart.coordinateDerivative d i 1
      (fun q => g (mean d q)) = 0 := by
    funext q; simp [radial_partial d g hg]
  have hder : deriv (fun t => (d : ℂ)⁻¹ * deriv g t) =
      fun t => (d : ℂ)⁻¹ * deriv (deriv g) t := by
    funext t; exact deriv_const_mul _ (hg' t)
  unfold HyperbolicChart.laplacian
  simp_rw [h2, h0, h1]
  have hz (i : Fin d) (k : Fin 3) :
      HyperbolicChart.coordinateDerivative d i k (0 : HyperbolicChart.Space d → ℂ) p = 0 := by
    simp [HyperbolicChart.coordinateDerivative]
  simp only [hz, add_zero, mul_zero, sub_zero]
  change (∑ i : Fin d, (-HyperbolicChart.coordinateDerivative d i 2
    (fun q => ((fun t => (d : ℂ)⁻¹ * deriv g t) (mean d q))) p +
      2 * ((d : ℂ)⁻¹ * deriv g (mean d p)))) = _
  simp_rw [radial_partial d _ (hg'.const_mul _) _ _ _]
  simp only [ite_true, hder]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem radial_gradient_sq (d : ℕ) (g : ℝ → ℂ) (hg : Differentiable ℝ g)
    (p : HyperbolicChart.Space d) :
    (∑ i : Fin d, ∑ k : Fin 3,
      ‖HyperbolicChart.differential d (fun q => g (mean d q)) p i k‖ ^ 2) =
      (d : ℝ) * ‖(d : ℂ)⁻¹ * deriv g (mean d p)‖ ^ 2 := by
  simp_rw [radial_differential d g hg]
  simp [Fin.sum_univ_succ]

theorem radial_derivative_bound (d : ℕ) (hd : 0 < d) (g : ℝ → ℂ)
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (B : ℝ) (hB : 0 ≤ B) (h1 : ∀ t, ‖deriv g t‖ ≤ B)
    (h2 : ∀ t, ‖deriv (deriv g) t‖ ≤ B) (p : HyperbolicChart.Space d) :
    Real.sqrt (∑ i : Fin d, ∑ k : Fin 3,
      ‖HyperbolicChart.differential d (fun q => g (mean d q)) p i k‖ ^ 2) +
      ‖HyperbolicChart.laplacian d (fun q => g (mean d q)) p‖ ≤
        (Real.sqrt (d : ℝ) + 3) * B := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hi : ‖(d : ℂ)⁻¹‖ ≤ 1 := by
    simp only [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hd1
  have hmul (z : ℂ) (hz : ‖z‖ ≤ B) : ‖(d : ℂ)⁻¹ * z‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hi (norm_nonneg z)).trans (by simpa using hz)
  have hgB : Real.sqrt (∑ i : Fin d, ∑ k : Fin 3,
      ‖HyperbolicChart.differential d (fun q => g (mean d q)) p i k‖ ^ 2) ≤
      Real.sqrt (d : ℝ) * B := by
    rw [radial_gradient_sq d g hg, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hmul _ (h1 _)) (Real.sqrt_nonneg _)
  have hlB : ‖HyperbolicChart.laplacian d (fun q => g (mean d q)) p‖ ≤ 3 * B := by
    rw [radial_laplacian d hd g hg hg']
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_neg, norm_mul]
    have hh := hmul (deriv (deriv g) (mean d p)) (h2 _)
    rw [norm_mul] at hh
    have ht : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [ht]
    linarith [h1 (mean d p)]
  nlinarith

theorem translated_transition_bound (d : ℕ) (hd : 0 < d) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (shift : ℝ) (p : HyperbolicChart.Space d),
      Real.sqrt (∑ i : Fin d, ∑ k : Fin 3,
        ‖HyperbolicChart.differential d
          (fun q => (smoothTransition (mean d q - shift) : ℂ)) p i k‖ ^ 2) +
        ‖HyperbolicChart.laplacian d
          (fun q => (smoothTransition (mean d q - shift) : ℂ)) p‖ ≤ B := by
  obtain ⟨B,hB,hθ⟩ := theta_derivatives_bounded
  refine ⟨(Real.sqrt (d : ℝ) + 3) * B, mul_nonneg (by positivity) hB, ?_⟩
  intro shift p
  let g : ℝ → ℂ := fun t => (smoothTransition (t - shift) : ℂ)
  have hs : ContDiff ℝ (⊤ : ℕ∞) smoothTransition := smoothTransition.contDiff
  have hs' : ContDiff ℝ (⊤ : ℕ∞) (deriv smoothTransition) := hs.deriv'
  have hθ1 : deriv theta = -deriv smoothTransition := by
    funext t
    exact ((hs.differentiable (by simp) t).hasDerivAt.const_sub 1).deriv
  have hθ2 : deriv (deriv theta) = -deriv (deriv smoothTransition) := by
    rw [hθ1]
    funext t
    simp [deriv_neg]
  have h1 : deriv g = fun t => ((deriv smoothTransition (t - shift) : ℝ) : ℂ) := by
    funext t
    simpa [g, Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((hs.differentiable (by simp)) (t-shift)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const shift))).deriv
  have h2 : deriv (deriv g) =
      fun t => ((deriv (deriv smoothTransition) (t - shift) : ℝ) : ℂ) := by
    rw [h1]
    funext t
    simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((hs'.differentiable (by simp)) (t-shift)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const shift))).deriv
  have hg : Differentiable ℝ g := Complex.ofRealCLM.differentiable.comp
    ((hs.differentiable (by simp)).comp (differentiable_id.sub_const shift))
  have hg' : Differentiable ℝ (deriv g) := by
    rw [h1]
    exact Complex.ofRealCLM.differentiable.comp
      ((hs'.differentiable (by simp)).comp (differentiable_id.sub_const shift))
  apply radial_derivative_bound d hd g hg hg' B hB _ _ p
  · intro t
    rw [h1]
    have h := (hθ (t-shift)).1
    rw [hθ1] at h
    simpa using h
  · intro t
    rw [h2]
    have h := (hθ (t-shift)).2
    rw [hθ2] at h
    simpa using h

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.RadialProfile

end

end

section

noncomputable section
open scoped Classical NumberField ContDiff
open Topology Real
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.CutoffScalars
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
variable (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
abbrev Cusp := Σ i : Fin a.componentCount, Fin (a.cuspAtlas i).cuspCount
abbrev X := KPFiniteCuspAtlas.rawXU F ζ hζ U

def lift (c : Cusp a) (z : KPCuspCharts.Coordinates F) : X (F := F) (ζ := ζ) (hζ := hζ) (U := U) :=
  Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
    (((a.cuspAtlas c.1).representative c.2 • KPCuspCharts.toArch F z), a.representative c.1)

def endRegion (T : ℝ) (c : Cusp a) : Set (X (F := F) (ζ := ζ) (hζ := hζ) (U := U)) :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative c.1) ''
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative c.1))
      ((a.cuspAtlas c.1).representative c.2) T

def height (c : Cusp a) (x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)) : ℝ :=
  if h : ∃ z : KPCuspCharts.Coordinates F, a.threshold < z.2 ∧ lift a c z = x
  then (Classical.choose h).2 else 0

def shift (n : ℕ) : ℝ := max (n : ℝ) (a.threshold + 1)

def eta (n : ℕ) (c : Cusp a) : X (F := F) (ζ := ζ) (hζ := hζ) (U := U) → ℝ :=
  (endRegion a a.threshold c).indicator (fun x => smoothTransition (height a c x - shift a n))

def rho (n : ℕ) (x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)) : ℝ :=
  1 - ∑ c : Cusp a, eta a n c x

private theorem range_lift (T : ℝ) (hT : a.threshold ≤ T) (c : Cusp a) :
    lift a c '' {z : KPCuspCharts.Coordinates F | T < z.2} = endRegion a T c :=
  (KPActualCollarBuffer.actual_height_descent F ζ hζ hF U a T hT).1 c

private theorem height_lift (c : Cusp a) (z : KPCuspCharts.Coordinates F)
    (hz : a.threshold < z.2) : height a c (lift a c z) = z.2 :=
  (KPActualCollarBuffer.actual_height_descent F ζ hζ hF U a a.threshold le_rfl).2.1 c z hz

private theorem component_injective (i : Fin a.componentCount) :
    Function.Injective (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)) := by
  intro x y he
  have hh : a.components ⟨i,x⟩ = a.components ⟨i,y⟩ := by
    simpa only [a.components_formula] using he
  exact eq_of_heq (Sigma.mk.inj (a.components.injective hh)).2

private theorem end_unique (c d : Cusp a) (x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U))
    (hc : x ∈ endRegion a a.threshold c) (hd : x ∈ endRegion a a.threshold d) : c = d := by
  obtain ⟨y,hy,he⟩ := hc
  obtain ⟨z,hz,hz'⟩ := hd
  have hh : a.components ⟨c.1,y⟩ = a.components ⟨d.1,z⟩ := by
    simpa only [a.components_formula] using he.trans hz'.symm
  have hi : c.1 = d.1 := Sigma.mk.inj (a.components.injective hh) |>.1
  rcases c with ⟨i,c⟩
  rcases d with ⟨j,d⟩
  dsimp at hi
  subst j
  have heq : y = z := component_injective a i (he.trans hz'.symm)
  subst z
  have hcd : c = d := by
    by_contra hn
    have hdis := (a.cuspAtlas i).disjoint_ends hn
    rw [a.common_threshold i] at hdis
    exact Set.disjoint_left.mp hdis hy hz
  subst d
  rfl

private theorem eta_zero_off (n : ℕ) (c : Cusp a) {x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)}
    (hx : x ∉ endRegion a a.threshold c) : eta a n c x = 0 := by
  exact Set.indicator_of_notMem hx _

private theorem eta_bounds (n : ℕ) (c : Cusp a) (x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)) :
    0 ≤ eta a n c x ∧ eta a n c x ≤ 1 := by
  by_cases hx : x ∈ endRegion a a.threshold c
  · simp only [eta, Set.indicator_of_mem hx]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · rw [eta_zero_off a n c hx]
    norm_num

private theorem sum_eq_eta (n : ℕ) (c : Cusp a) {x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)}
    (hx : x ∈ endRegion a a.threshold c) : ∑ d : Cusp a, eta a n d x = eta a n c x := by
  apply Finset.sum_eq_single c
  · intro d _ hdc
    apply eta_zero_off
    exact fun hd => hdc (end_unique a d c x hd hx)
  · simp

theorem rho_bounds (n : ℕ) (x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)) :
    0 ≤ rho a n x ∧ rho a n x ≤ 1 := by
  by_cases hx : ∃ c : Cusp a, x ∈ endRegion a a.threshold c
  · obtain ⟨c,hc⟩ := hx
    unfold rho
    rw [sum_eq_eta a n c hc]
    have hh := eta_bounds a n c x
    constructor <;> linarith
  · have he : ∀ c : Cusp a, eta a n c x = 0 := fun c =>
      eta_zero_off a n c (fun hc => hx ⟨c,hc⟩)
    simp [rho, he]

private theorem profile_zero (n : ℕ) {t : ℝ} (ht : t ≤ a.threshold + 1) :
    smoothTransition (t - shift a n) = 0 := by
  apply smoothTransition.zero_of_nonpos
  have hs := le_max_right (n : ℝ) (a.threshold + 1)
  dsimp [shift]
  linarith

theorem rho_smooth (n : ℕ) (i : Fin a.componentCount) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : KPFiniteCuspAtlas.SymmetricSpace F => rho a n
      (KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
        (KPCuspSiegel.projection F _ x))) := by
  have he (c : Cusp a) :=
    (GenericZeroExtension.scalar_zeroExtension_smooth_continuous a a.threshold
      (a.threshold + 1) le_rfl (by linarith) c
      (fun t => smoothTransition (t - shift a n))
      (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
      (fun t ht => profile_zero a n ht)).1 i
  exact contDiff_const.sub (ContDiff.sum fun c _ => he c)

theorem rho_on_sublevel (n : ℕ) {x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)}
    (hx : x ∉ ⋃ c : Cusp a, endRegion a (shift a n) c) : rho a n x = 1 := by
  have he (c : Cusp a) : eta a n c x = 0 := by
    by_cases hc : x ∈ endRegion a a.threshold c
    · rw [← range_lift a a.threshold le_rfl c] at hc
      obtain ⟨z,hz,rfl⟩ := hc
      have ht : z.2 ≤ shift a n := by
        by_contra hn
        apply hx
        apply Set.mem_iUnion.mpr
        refine ⟨c, ?_⟩
        rw [← range_lift a (shift a n) (by
          dsimp [shift]; have := le_max_right (n : ℝ) (a.threshold + 1); linarith) c]
        exact ⟨z, lt_of_not_ge hn, rfl⟩
      have hm : lift a c z ∈ endRegion a a.threshold c := by
        rw [← range_lift a a.threshold le_rfl c]
        exact ⟨z,hz,rfl⟩
      simp only [eta, Set.indicator_of_mem hm, height_lift a c z hz]
      exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)
    · exact eta_zero_off a n c hc
  simp [rho, he]

theorem rho_on_lift (n : ℕ) (c : Cusp a) (z : KPCuspCharts.Coordinates F)
    (hz : a.threshold < z.2) : rho a n (lift a c z) = RadialProfile.theta (z.2 - shift a n) := by
  have hc : lift a c z ∈ endRegion a a.threshold c := by
    rw [← range_lift a a.threshold le_rfl c]
    exact ⟨z,hz,rfl⟩
  unfold rho
  rw [sum_eq_eta a n c hc]
  simp only [eta, Set.indicator_of_mem hc, height_lift a c z hz, RadialProfile.theta]

theorem rho_compact_support (n : ℕ) : HasCompactSupport (rho a n) := by
  letI := CoreChartLocalizers.quotient_hausdorff F ζ hζ hF U a
  let K := (⋃ c : Cusp a, endRegion a (shift a n + 1) c)ᶜ
  have hK : IsCompact K := by
    simpa only [K, endRegion, Set.iUnion_sigma, Set.compl_eq_univ_sdiff] using
      GenericZeroExtension.height_sublevel_isCompact a (shift a n + 1)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  have hm : x ∈ ⋃ c : Cusp a, endRegion a (shift a n + 1) c := by
    simpa only [K, Set.mem_compl_iff, not_not] using hn
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hm
  have hS : a.threshold ≤ shift a n + 1 := by
    dsimp [shift]; have := le_max_right (n : ℝ) (a.threshold + 1); linarith
  rw [← range_lift a (shift a n + 1) hS c] at hc
  obtain ⟨z,hz,rfl⟩ := hc
  have hz0 : a.threshold < z.2 := lt_of_le_of_lt hS hz
  have he : rho a n (lift a c z) = 0 := by
    rw [rho_on_lift a n c z hz0]
    exact RadialProfile.theta_zero (by change shift a n + 1 < z.2 at hz; linarith)
  exact hx he

def heightBound : ℕ := Nat.ceil (a.threshold + 1)

theorem above_threshold : a.threshold < (heightBound a : ℝ) := by
  have hh : a.threshold + 1 ≤ (heightBound a : ℝ) := Nat.le_ceil _
  linarith

private theorem shift_eq (n : ℕ) (hn : heightBound a ≤ n) : shift a n = n := by
  have hh : a.threshold + 1 ≤ (heightBound a : ℝ) := Nat.le_ceil _
  have hn' : (heightBound a : ℝ) ≤ n := by exact_mod_cast hn
  exact max_eq_left (hh.trans hn')

theorem rho_on_integer_sublevel (n : ℕ) (hn : heightBound a ≤ n)
    {x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)}
    (hx : x ∉ ⋃ c : Cusp a, endRegion a (n : ℝ) c) : rho a n x = 1 := by
  apply rho_on_sublevel
  simpa only [shift_eq a n hn] using hx

theorem rho_on_core (n : ℕ) {x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)}
    (hx : x ∉ ⋃ c : Cusp a, endRegion a a.threshold c) : rho a n x = 1 := by
  have he (c : Cusp a) : eta a n c x = 0 :=
    eta_zero_off a n c (fun hc => hx (Set.mem_iUnion.mpr ⟨c,hc⟩))
  simp [rho, he]

theorem rho_above_next (n : ℕ) (hn : heightBound a ≤ n)
    {x : X (F := F) (ζ := ζ) (hζ := hζ) (U := U)}
    (hx : x ∈ ⋃ i : Fin a.componentCount, ⋃ c : Fin (a.cuspAtlas i).cuspCount,
      KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
        (KPCuspSiegel.projection F
          (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i)) ''
          (KPCuspSiegel.action F ((a.cuspAtlas i).representative c) ''
            {z | (n : ℝ) + 1 ≤ KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z}))) :
    rho a n x = 0 := by
  obtain ⟨i,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨c,hx⟩ := Set.mem_iUnion.mp hx
  obtain ⟨_, ⟨_, ⟨y,hy,rfl⟩,rfl⟩,rfl⟩ := hx
  let z := (KPCuspCharts.toArchHomeomorph F (KPCuspCharts.positive_dimension F hF)).symm y
  have he : KPCuspCharts.toArch F z = y :=
    (KPCuspCharts.toArchHomeomorph F (KPCuspCharts.positive_dimension F hF)).apply_symm_apply y
  have ht : z.2 = KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) y := by
    rw [← he, KPCuspCharts.toArch_meanHeight F (KPCuspCharts.positive_dimension F hF)]
  have hn' : a.threshold < (n : ℝ) :=
    (above_threshold a).trans_le (by exact_mod_cast hn)
  have hz : a.threshold < z.2 := by
    rw [ht]
    change (n : ℝ) + 1 ≤ KPCuspLogShape.meanHeight _ y at hy
    linarith
  rw [← he]
  change rho a n (lift a ⟨i,c⟩ z) = 0
  rw [rho_on_lift a n ⟨i,c⟩ z hz, shift_eq a n hn]
  apply RadialProfile.theta_zero
  rw [ht]
  change (n : ℝ) + 1 ≤ KPCuspLogShape.meanHeight _ y at hy
  linarith

theorem eta_local_model (n : ℕ) (c : Cusp a) (i : Fin a.componentCount)
    (x : KPFiniteCuspAtlas.SymmetricSpace F) :
    let Q := fun y : KPFiniteCuspAtlas.SymmetricSpace F =>
      KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
        (KPCuspSiegel.projection F _ y)
    (fun y => eta a n c (Q y)) =ᶠ[𝓝 x] 0 ∨
      ∃ γ : KPCuspArithmetic.PGL2 F,
        (fun y => eta a n c (Q y)) =ᶠ[𝓝 x]
          (fun y => smoothTransition
            (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (γ • y) - shift a n)) := by
  exact GenericZeroExtension.scalar_zeroExtension_local_model a a.threshold
    (a.threshold + 1) le_rfl (by linarith) c
    (fun t => smoothTransition (t - shift a n)) (fun t ht => profile_zero a n ht) i x

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.CutoffScalars

end

end

section

noncomputable section
open scoped Classical NumberField BigOperators ContDiff
open Filter Topology
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.ScalarIsometry
private theorem sum_real_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (L : EuclideanSpace ℝ I →L[ℝ] ℝ) :
    ∑ i, (L (b i)) ^ 2 = ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I)).symm L‖ ^ 2 := by
  simpa only [InnerProductSpace.toDual_symm_apply] using
    b.sum_sq_inner_left ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ I)).symm L)

private theorem sum_complex_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b c : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (L : EuclideanSpace ℝ I →L[ℝ] ℂ) :
    ∑ i, ‖L (b i)‖ ^ 2 = ∑ i, ‖L (c i)‖ ^ 2 := by
  have hRe := (sum_real_basis b (Complex.reCLM.comp L)).trans
    (sum_real_basis c (Complex.reCLM.comp L)).symm
  have hIm := (sum_real_basis b (Complex.imCLM.comp L)).trans
    (sum_real_basis c (Complex.imCLM.comp L)).symm
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hRe hIm
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib]
  simpa only [pow_two] using congrArg₂ (· + ·) hRe hIm

private theorem differential_frame (d : ℕ) (f : HyperbolicChart.Space d → ℂ) (x : HyperbolicChart.Space d) (k : Fin d × Fin 3) :
    (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) k =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ k)) := by
  rcases k with ⟨i, k⟩
  fin_cases k
  · have hh : CotangentLogCoframe.H d x (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))) =
        HyperbolicChart.coordinateVector d i 2 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
    change (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) (i, (0 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ (i, (0 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative]
  · have hh : CotangentLogCoframe.H d x (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector d i 0 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) (i, (1 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ (i, (1 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]
  · have hh : CotangentLogCoframe.H d x (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))) =
        Real.exp (x (i, 2)) • HyperbolicChart.coordinateVector d i 1 := by
      ext ⟨j, k⟩
      fin_cases k <;> simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        HyperbolicChart.coordinateVector, EuclideanSpace.basisFun_apply, eq_comm]
      split_ifs with h <;> simp_all
    change (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) (i, (2 : Fin 3)) =
      fderiv ℝ f x (CotangentLogCoframe.H d x
        (EuclideanSpace.basisFun _ ℝ (i, (2 : Fin 3))))
    rw [hh]
    simp [CotangentLogCoframe.j, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, RCLike.real_smul_eq_coe_mul]

private theorem differential_norm_isometry (d : ℕ)
    (ψ : HyperbolicChart.Space d → HyperbolicChart.Space d)
    (x : HyperbolicChart.Space d)
    (hψ : DifferentiableAt ℝ ψ x)
    (hm : ∀ v w, HyperbolicChart.metric d (ψ x)
      (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) = HyperbolicChart.metric d x v w)
    (f : HyperbolicChart.Space d → ℂ) (hf : DifferentiableAt ℝ f (ψ x)) :
    (∑ i, ∑ k, ‖HyperbolicChart.differential d (f ∘ ψ) x i k‖ ^ 2) =
    ∑ i, ∑ k, ‖HyperbolicChart.differential d f (ψ x) i k‖ ^ 2 := by
  let Q : EuclideanSpace ℝ (Fin d × Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) :=
    (CotangentLogCoframe.C d (ψ x)).toContinuousLinearMap.comp
      ((fderiv ℝ ψ x).comp (CotangentLogCoframe.H d x).toContinuousLinearMap)
  have hQ : ∀ v w, inner ℝ (Q v) (Q w) = inner ℝ v w := by
    intro v w
    change inner ℝ (CotangentLogCoframe.C d (ψ x)
      (fderiv ℝ ψ x (CotangentLogCoframe.H d x v)))
      (CotangentLogCoframe.C d (ψ x) (fderiv ℝ ψ x (CotangentLogCoframe.H d x w))) = _
    rw [CotangentLogCoframe.inner_C, hm, ← CotangentLogCoframe.inner_C]
    simp [CotangentLogCoframe.H]
  let q : EuclideanSpace ℝ (Fin d × Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) :=
    LinearIsometryEquiv.ofSurjective
      {toLinearMap := Q.toLinearMap,
       norm_map' := (LinearMap.norm_map_iff_inner_map_map Q).2 hQ}
      (by
        apply LinearMap.surjective_of_injective
        exact (show EuclideanSpace ℝ (Fin d × Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d × Fin 3) from
          {toLinearMap := Q.toLinearMap,
           norm_map' := (LinearMap.norm_map_iff_inner_map_map Q).2 hQ}).injective)
  let L := (fderiv ℝ f (ψ x)).comp (CotangentLogCoframe.H d (ψ x)).toContinuousLinearMap
  have hh : ∀ v, fderiv ℝ ψ x (CotangentLogCoframe.H d x v) =
      CotangentLogCoframe.H d (ψ x) (q v) := by
    intro v
    apply (CotangentLogCoframe.C d (ψ x)).injective
    simp only [CotangentLogCoframe.H, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hsum := sum_complex_basis ((EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).map q)
    (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ) L
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  convert hsum using 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [← CotangentLogCoframe.j_apply d (HyperbolicChart.differential d (f ∘ ψ) x) i k,
      differential_frame, fderiv_comp x hf hψ]
    simp only [ContinuousLinearMap.comp_apply, hh, OrthonormalBasis.map_apply, L]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    rw [← CotangentLogCoframe.j_apply d (HyperbolicChart.differential d f (ψ x)) i k,
      differential_frame]
    rfl

private theorem differential_evaluation (d : ℕ) (f : HyperbolicChart.Space d → ℂ)
    (x u : HyperbolicChart.Space d) :
    (∑ ik, (CotangentLogCoframe.j d (HyperbolicChart.differential d f x)) ik *
      ((CotangentLogCoframe.C d x u) ik : ℂ)) = fderiv ℝ f x u := by
  simp_rw [differential_frame]
  have he := (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).sum_repr (CotangentLogCoframe.C d x u)
  have hh := congrArg (fun v => fderiv ℝ f x (CotangentLogCoframe.H d x v)) he
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr,
    CotangentLogCoframe.H, ContinuousLinearEquiv.symm_apply_apply, Complex.real_smul, mul_comm] using hh

private theorem smooth_differential (d : ℕ) (f : HyperbolicChart.Space d → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (HyperbolicChart.differential d f) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro k
  have hD (j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞)
      (HyperbolicChart.coordinateDerivative d i j f) := by
    have hh : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact hh.clm_apply contDiff_const
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : HyperbolicChart.Space d => (Real.exp (p (i,2)) : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (by fun_prop))
  fin_cases k
  · exact hD 2
  · exact hE.mul (hD 0)
  · exact hE.mul (hD 1)

theorem laplacian_isometry (d : ℕ) (hd : 1 ≤ d)
    (ψ : HyperbolicChart.Space d → HyperbolicChart.Space d)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hm : ∀ x u v, HyperbolicChart.metric d (ψ x) (fderiv ℝ ψ x u)
      (fderiv ℝ ψ x v) = HyperbolicChart.metric d x u v)
    (f : HyperbolicChart.Space d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : HyperbolicChart.Space d) :
    HyperbolicChart.laplacian d (f ∘ ψ) x = HyperbolicChart.laplacian d f (ψ x) := by
  let V := fun y => CotangentLogCoframe.j d (HyperbolicChart.differential d (f ∘ ψ) y)
  let W := fun y => CotangentLogCoframe.j d (HyperbolicChart.differential d f y)
  have hj : ContDiff ℝ (⊤ : ℕ∞) (CotangentLogCoframe.j d) :=
    (CotangentLogCoframe.j d).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ |>.contDiff
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := hj.comp (smooth_differential d _ (hf.comp hψ))
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hj.comp (smooth_differential d _ hf)
  have hp (y : HyperbolicChart.Space d) (u : HyperbolicChart.Space d) :
      ∑ ik, W (ψ y) ik * ((CotangentLogCoframe.C d (ψ y) (fderiv ℝ ψ y u)) ik : ℂ) =
      ∑ ik, V y ik * ((CotangentLogCoframe.C d y u) ik : ℂ) := by
    rw [differential_evaluation, differential_evaluation, fderiv_comp y
      (hf.differentiable (by simp) _ ) (hψ.differentiable (by simp) _)]
    rfl
  have ht := coframe_codifferential_isometry d ψ V W x
    (hψ.contDiffAt.of_le (by simp)) hV.contDiffAt hW.contDiffAt
    (Eventually.of_forall (hm ·)) (Eventually.of_forall hp)
  have hA : (CotangentLogCoframe.j d).symm ∘ V = HyperbolicChart.differential d (f ∘ ψ) := by
    funext y; exact (CotangentLogCoframe.j d).symm_apply_apply _
  have hB : (CotangentLogCoframe.j d).symm ∘ W = HyperbolicChart.differential d f := by
    funext y; exact (CotangentLogCoframe.j d).symm_apply_apply _
  rw [hA,hB, HyperbolicChart.codifferential_differential d hd _ hf,
    HyperbolicChart.codifferential_differential d hd _ (hf.comp hψ)] at ht
  exact ht.symm

theorem derivative_control_isometry (d : ℕ) (hd : 1 ≤ d)
    (ψ : HyperbolicChart.Space d → HyperbolicChart.Space d)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hm : ∀ x u v, HyperbolicChart.metric d (ψ x) (fderiv ℝ ψ x u)
      (fderiv ℝ ψ x v) = HyperbolicChart.metric d x u v)
    (f : HyperbolicChart.Space d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : HyperbolicChart.Space d) :
    Real.sqrt (∑ i, ∑ k, ‖HyperbolicChart.differential d (f ∘ ψ) x i k‖ ^ 2) +
      ‖HyperbolicChart.laplacian d (f ∘ ψ) x‖ =
    Real.sqrt (∑ i, ∑ k, ‖HyperbolicChart.differential d f (ψ x) i k‖ ^ 2) +
      ‖HyperbolicChart.laplacian d f (ψ x)‖ := by
  rw [differential_norm_isometry d ψ x (hψ.differentiable (by simp) _)
    (hm x) f (hf.differentiable (by simp) _), laplacian_isometry d hd ψ hψ hm f hf x]

def actionCoordinates (F : Type) [Field F] [NumberField F]
    (γ : KPCuspArithmetic.PGL2 F) (x : HyperbolicChart.Space (KPCuspLogShape.dimension F)) :=
  (CotangentLogCoframe.A _).symm (γ • CotangentLogCoframe.A _ x)

private theorem action_smooth_metric (F : Type) [Field F] [NumberField F]
    (γ : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (actionCoordinates F γ) ∧
      ∀ x u v, HyperbolicChart.metric (KPCuspLogShape.dimension F) (actionCoordinates F γ x)
        (fderiv ℝ (actionCoordinates F γ) x u) (fderiv ℝ (actionCoordinates F γ) x v) =
        HyperbolicChart.metric (KPCuspLogShape.dimension F) x u v := by
  obtain ⟨B, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  let n := KPCuspLogShape.dimension F
  let A := CotangentLogCoframe.A n
  let g := fun k => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F k).embedding B
  have he : actionCoordinates F (Matrix.ProjGenLinGroup.mk B) =
      fun x => A.symm (KPArch.productAction n g (A x)) := by
    funext x
    unfold actionCoordinates
    change A.symm (KPCuspSiegel.action F (Matrix.ProjGenLinGroup.mk B) (A x)) = _
    rw [KPCuspSiegel.action_mk]
    rfl
  rw [he]
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => A.symm (KPArch.productAction n g (A x))) :=
    A.symm.contDiff.comp (((KPArch.productAction_contDiff n g).of_le
      (show (⊤ : ℕ∞) ≤ (⊤ : ℕ∞ω) from le_top)).comp A.contDiff)
  refine ⟨hs, ?_⟩
  have hquad : ∀ x v, HyperbolicChart.metric n (A.symm (KPArch.productAction n g (A x)))
      (fderiv ℝ (fun x => A.symm (KPArch.productAction n g (A x))) x v)
      (fderiv ℝ (fun x => A.symm (KPArch.productAction n g (A x))) x v) =
      HyperbolicChart.metric n x v v := by
    intro x v
    have hder := A.symm.hasFDerivAt.comp x
      (((KPArch.productAction_contDiff n g).differentiable (by simp) (A x)).hasFDerivAt.comp x
        A.hasFDerivAt)
    change HasFDerivAt (fun x => A.symm (KPArch.productAction n g (A x))) _ x at hder
    rw [← CotangentLogCoframe.metric_A, hder.fderiv]
    change KPArch.metric n (A (A.symm (KPArch.productAction n g (A x))))
      (A ((A.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (KPArch.productAction n g) (A x)).comp A.toContinuousLinearMap)) v)) = _
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    exact (KPArch.metric_invariant n g (A x) (A v)).trans (CotangentLogCoframe.metric_A n x v)
  have hpolar : ∀ x u w, HyperbolicChart.metric n x (u+w) (u+w) =
      HyperbolicChart.metric n x u u + 2 * HyperbolicChart.metric n x u w +
        HyperbolicChart.metric n x w w := by
    intro x u w
    simp only [← CotangentLogCoframe.inner_C, map_add, inner_add_left, inner_add_right,
      real_inner_comm (CotangentLogCoframe.C n x w) (CotangentLogCoframe.C n x u)]
    ring
  intro x v w
  have hp := hquad x (v+w)
  rw [map_add, hpolar, hpolar, hquad x v, hquad x w] at hp
  linarith

theorem translated_transition_action_bound (F : Type) [Field F] [NumberField F]
    (hd : 0 < KPCuspLogShape.dimension F) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (shift : ℝ) (γ : KPCuspArithmetic.PGL2 F)
      (x : HyperbolicChart.Space (KPCuspLogShape.dimension F)),
      let f := fun q => (Real.smoothTransition
        (RadialProfile.mean (KPCuspLogShape.dimension F) (actionCoordinates F γ q) - shift) : ℂ)
      Real.sqrt (∑ i, ∑ k, ‖HyperbolicChart.differential (KPCuspLogShape.dimension F) f x i k‖ ^ 2) +
        ‖HyperbolicChart.laplacian (KPCuspLogShape.dimension F) f x‖ ≤ B := by
  obtain ⟨B,hB,hbound⟩ := RadialProfile.translated_transition_bound _ hd
  refine ⟨B,hB, ?_⟩
  intro shift γ x
  let f := fun q => (Real.smoothTransition
    (RadialProfile.mean (KPCuspLogShape.dimension F) q - shift) : ℂ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((RadialProfile.mean _).contDiff.sub contDiff_const))
  have hs := action_smooth_metric F γ
  change Real.sqrt (∑ i, ∑ k, ‖HyperbolicChart.differential (KPCuspLogShape.dimension F)
    (f ∘ actionCoordinates F γ) x i k‖ ^ 2) +
      ‖HyperbolicChart.laplacian (KPCuspLogShape.dimension F) (f ∘ actionCoordinates F γ) x‖ ≤ B
  rw [derivative_control_isometry _ hd (actionCoordinates F γ) hs.1 hs.2 f hf x]
  exact hbound shift (actionCoordinates F γ x)
end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.ScalarIsometry

end

end

section
noncomputable section
open scoped Classical NumberField ContDiff BigOperators
open Filter Topology Real
namespace DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.CutoffBounds
open HyperbolicChart
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
variable (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

private theorem differential_congr (d : ℕ) {f g : Space d → ℂ} {x : Space d}
    (h : f =ᶠ[nhds x] g) (i : Fin d) (k : Fin 3) :
    differential d f x i k = differential d g x i k := by
  unfold differential coordinateDerivative
  rw [h.fderiv_eq]

private theorem mean_fromArch (x : Arch F) :
    RadialProfile.mean (KPCuspLogShape.dimension F) (fromArch F x) =
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x := by
  simp [RadialProfile.mean_apply, fromArch, KPCuspLogShape.meanHeight, div_eq_mul_inv, mul_comm]

private theorem A_eq : (CotangentLogCoframe.A (KPCuspLogShape.dimension F) : Coordinates F → Arch F) = toArch F := by
  funext p i
  apply Prod.ext
  · apply Complex.ext <;> simp [CotangentLogCoframe.A, toArch]
  · rfl

private theorem action_mean (γ : KPCuspArithmetic.PGL2 F) (q : Coordinates F) :
    RadialProfile.mean (KPCuspLogShape.dimension F) (ScalarIsometry.actionCoordinates F γ q) =
      KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (γ • toArch F q) := by
  change RadialProfile.mean _ (fromArch F (γ • CotangentLogCoframe.A _ q)) = _
  rw [mean_fromArch, A_eq]

private theorem coord_zero (d : ℕ) (j : Fin d) (k : Fin 3) : coordinateDerivative d j k 0 = 0 := by
  funext p
  simp [coordinateDerivative]

 def etaLift (n : ℕ) (c : CutoffScalars.Cusp a) (i : Fin a.componentCount) :
    Coordinates F → ℂ :=
  fun p => (CutoffScalars.eta a n c (basePoint F ζ hζ hF U a i (toArch F p)) : ℂ)

private theorem etaLift_smooth (n : ℕ) (c : CutoffScalars.Cusp a) (i : Fin a.componentCount) :
    ContDiff ℝ (⊤ : ℕ∞) (etaLift a n c i) := by
  have he := (GenericZeroExtension.scalar_zeroExtension_smooth_continuous a a.threshold
    (a.threshold + 1) le_rfl (by linarith) c
    (fun t => smoothTransition (t - CutoffScalars.shift a n))
    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    (by intro t ht; apply smoothTransition.zero_of_nonpos
        have hh := le_max_right (n : ℝ) (a.threshold + 1)
        dsimp [CutoffScalars.shift]; linarith)).1 i
  exact Complex.ofRealCLM.contDiff.comp (he.comp (cutoff_toArch_contDiff F))

private theorem eta_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n c i (p : Coordinates F),
    sqrt (∑ j, ∑ k, ‖differential (KPCuspLogShape.dimension F) (etaLift a n c i) p j k‖ ^ 2) +
      ‖laplacian (KPCuspLogShape.dimension F) (etaLift a n c i) p‖ ≤ B := by
  obtain ⟨B,hB,hbound⟩ := ScalarIsometry.translated_transition_action_bound F
    (KPCuspLogShape.dimension_pos F hF)
  refine ⟨B,hB, ?_⟩
  intro n c i p
  have hm := CutoffScalars.eta_local_model a n c i (toArch F p)
  rcases hm with hz | ⟨γ,hγ⟩
  · have he : etaLift a n c i =ᶠ[nhds p] 0 := by
      have hh := hz.comp_tendsto ((cutoff_toArch_contDiff F).continuous.tendsto p)
      exact hh.mono fun q hq => by simpa [etaLift, basePoint] using congrArg (fun t : ℝ => (t : ℂ)) hq
    have hd : ∀ j k, differential (KPCuspLogShape.dimension F) (etaLift a n c i) p j k = 0 := by
      intro j k
      rw [differential_congr _ he]
      fin_cases k <;> simp [differential, coordinateDerivative]
    rw [laplacian_congr_nhds _ he]
    simpa [hd, laplacian, coord_zero] using hB
  · have he : etaLift a n c i =ᶠ[nhds p]
        (fun q => (smoothTransition (RadialProfile.mean (KPCuspLogShape.dimension F)
          (ScalarIsometry.actionCoordinates F γ q) - CutoffScalars.shift a n) : ℂ)) := by
      have hh := hγ.comp_tendsto ((cutoff_toArch_contDiff F).continuous.tendsto p)
      apply hh.mono
      intro q hq
      simpa only [etaLift, basePoint, action_mean, Function.comp_apply] using
        congrArg (fun t : ℝ => (t : ℂ)) hq
    have hd (j) (k) := differential_congr _ he j k
    simp_rw [hd]
    rw [laplacian_congr_nhds _ he]
    exact hbound (CutoffScalars.shift a n) γ p

private theorem coord_sum {C : Type*} [Fintype C] (d : ℕ) (f : C → Space d → ℂ)
    (hf : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (f c)) (j : Fin d) (k : Fin 3) :
    coordinateDerivative d j k (fun p => ∑ c, f c p) =
      fun p => ∑ c, coordinateDerivative d j k (f c) p := by
  funext p
  unfold coordinateDerivative
  rw [fderiv_fun_sum (fun c _ => (hf c).differentiable (by simp) p)]
  simp

private theorem lap_sum {C : Type*} [Fintype C] (d : ℕ) (f : C → Space d → ℂ)
    (hf : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (f c)) (p : Space d) :
    laplacian d (fun q => ∑ c, f c q) p = ∑ c, laplacian d (f c) p := by
  have hdf (j : Fin d) (k : Fin 3) (c : C) :
      ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative d j k (f c)) :=
    ((hf c).fderiv_right (by simp)).clm_apply contDiff_const
  simp only [laplacian, coord_sum d f hf, coord_sum d _ (hdf _ _)]
  rw [Finset.sum_comm (f := fun c j =>
    -coordinateDerivative d j 2 (coordinateDerivative d j 2 (f c)) p +
      2 * coordinateDerivative d j 2 (f c) p -
      (Real.exp (2 * p (j,2)) : ℂ) *
        (coordinateDerivative d j 0 (coordinateDerivative d j 0 (f c)) p +
          coordinateDerivative d j 1 (coordinateDerivative d j 1 (f c)) p))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum, mul_add]

private theorem coord_const_sub (d : ℕ) (f : Space d → ℂ) (j : Fin d) (k : Fin 3) :
    coordinateDerivative d j k (fun q => 1 - f q) = -coordinateDerivative d j k f := by
  funext p
  simp [coordinateDerivative, fderiv_const_sub]

private theorem lap_const_sub (d : ℕ) (f : Space d → ℂ) (p : Space d) :
    laplacian d (fun q => 1 - f q) p = -laplacian d f p := by
  have hn (j : Fin d) (k : Fin 3) :
      coordinateDerivative d j k (-coordinateDerivative d j k f) =
        -coordinateDerivative d j k (coordinateDerivative d j k f) := by
    funext q
    unfold coordinateDerivative
    rw [fderiv_neg]
    rfl
  simp only [laplacian, coord_const_sub, hn]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.neg_apply]
  ring

 def diffVec (d : ℕ) (f : Space d → ℂ) (p : Space d) :
    EuclideanSpace ℂ (Fin d × Fin 3) := WithLp.toLp 2 (fun jk => differential d f p jk.1 jk.2)

private theorem diffVec_norm (d : ℕ) (f : Space d → ℂ) (p : Space d) :
    ‖diffVec d f p‖ = sqrt (∑ j, ∑ k, ‖differential d f p j k‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  rfl

private theorem diffVec_const_sub_sum {C : Type*} [Fintype C] (d : ℕ) (f : C → Space d → ℂ)
    (hf : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (f c)) (p : Space d) :
    diffVec d (fun q => 1 - ∑ c, f c q) p = -∑ c, diffVec d (f c) p := by
  ext ⟨j,k⟩
  fin_cases k <;>
    simp [diffVec, differential, coord_const_sub, coord_sum d f hf, Finset.mul_sum]

theorem rho_derivative_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n i x,
    scalarGradientNorm F ζ hζ hF U a (CutoffScalars.rho a n) i x +
      ‖scalarLaplacian F ζ hζ hF U a (CutoffScalars.rho a n) i x‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := eta_bound a
  refine ⟨Fintype.card (CutoffScalars.Cusp a) * B, mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
  intro n i x
  let f := fun c => etaLift a n c i
  have hf := fun c => etaLift_smooth a n c i
  have he : scalarLift F ζ hζ hF U a (CutoffScalars.rho a n) i =
      fun p => 1 - ∑ c, f c p := by
    funext p
    simp [scalarLift, CutoffScalars.rho, f, etaLift]
  change sqrt (∑ j, ∑ k, ‖differential (KPCuspLogShape.dimension F) _ (fromArch F x) j k‖ ^ 2) +
    ‖laplacian (KPCuspLogShape.dimension F) _ (fromArch F x)‖ ≤ _
  rw [he, ← diffVec_norm, diffVec_const_sub_sum _ f hf,
    lap_const_sub, lap_sum _ f hf, norm_neg, norm_neg]
  calc
    _ ≤ (∑ c, ‖diffVec _ (f c) (fromArch F x)‖) +
        ∑ c, ‖laplacian _ (f c) (fromArch F x)‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ∑ c, (‖diffVec _ (f c) (fromArch F x)‖ +
        ‖laplacian _ (f c) (fromArch F x)‖) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ _c : CutoffScalars.Cusp a, B := by
      apply Finset.sum_le_sum
      intro c _
      rw [diffVec_norm]
      exact hb n c i (fromArch F x)
    _ = _ := by simp

end DedekindZetaZeroFree.KPCuspCutoffGraphApproximation.CutoffBounds

end

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Cusps.CutoffGraphApproximation
section








set_option maxHeartbeats 400000
noncomputable section
open scoped Classical NumberField ContDiff
open MeasureTheory Filter
namespace DedekindZetaZeroFree
namespace KPCuspCutoffGraph

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
  (U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

abbrev Fiber := KPCuspGenuineMonodromy.scalarFiber F ζ hζ U
abbrev Coordinates := HyperbolicChart.Space (KPCuspLogShape.dimension F)
abbrev Arch := KPFiniteCuspAtlas.SymmetricSpace F

def toArch (p : Coordinates F) : Arch F :=
  fun i => (⟨p (i,0), p (i,1)⟩, p (i,2))

def fromArch (x : Arch F) : Coordinates F :=
  WithLp.toLp 2 (fun ik => ![(x ik.1).1.re, (x ik.1).1.im, (x ik.1).2] ik.2)

abbrev Cotangent := PiLp 2 (fun _ : Fin (KPCuspLogShape.dimension F) × Fin 3 =>
  Fiber F ζ hζ U)

variable (a : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

abbrev Presentation := Σ _ : Fin a.componentCount, Arch F

def measure : Measure (Presentation F ζ hζ hF U a) :=
  Measure.sum fun i => Measure.map (fun x => (⟨i,x⟩ : Presentation F ζ hζ hF U a))
    ((KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict
      (a.cuspAtlas i).fundamentalDomain)

abbrev H := Lp (Fiber F ζ hζ U) 2 (measure F ζ hζ hF U a)
abbrev V := Lp (Cotangent F ζ hζ U) 2 (measure F ζ hζ hF U a)

abbrev Sections := ∀ i : Fin a.componentCount,
  KPCuspGenuineMonodromy.sections F ζ hζ U (a.representative i) (a.line i).rho

def basePoint (i : Fin a.componentCount) (x : Arch F) : KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i)
    (KPCuspSiegel.projection F _ x)

def IsCompactlySupported (s : Sections F ζ hζ hF U a) : Prop :=
  ∃ K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), IsCompact K ∧
    ∀ i x, basePoint F ζ hζ hF U a i x ∉ K → (s i).val x = 0

def IsSmooth (s : Sections F ζ hζ hF U a) : Prop :=
  ∀ i, ContDiff ℝ (⊤ : ℕ∞) (s i).val

def scalarTests : Submodule ℂ (Sections F ζ hζ hF U a) where
  carrier := {s | IsSmooth F ζ hζ hF U a s ∧ IsCompactlySupported F ζ hζ hF U a s}
  zero_mem' := by
    refine ⟨fun i => contDiff_const, ∅, isCompact_empty, ?_⟩
    intro i x hx
    rfl
  add_mem' := by
    rintro s t ⟨hs, K, hK, hsK⟩ ⟨ht, L, hL, htL⟩
    refine ⟨fun i => (hs i).add (ht i), K ∪ L, hK.union hL, ?_⟩
    intro i x hx
    simp only [Set.mem_union, not_or] at hx
    change (s i).val x + (t i).val x = 0
    rw [hsK i x hx.1, htL i x hx.2, add_zero]
  smul_mem' := by
    rintro c s ⟨hs, K, hK, hsK⟩
    refine ⟨fun i => (hs i).const_smul c, K, hK, ?_⟩
    intro i x hx
    change c • (s i).val x = 0
    rw [hsK i x hx, smul_zero]

def smoothSections : Submodule ℂ (Sections F ζ hζ hF U a) where
  carrier := {s | IsSmooth F ζ hζ hF U a s}
  zero_mem' := by exact fun i => contDiff_const
  add_mem' := by intro s t hs ht; exact fun i => (hs i).add (ht i)
  smul_mem' := by intro c s hs; exact fun i => (hs i).const_smul c

def scalarValue (s : Sections F ζ hζ hF U a) : Presentation F ζ hζ hF U a → Fiber F ζ hζ U :=
  fun p => ⟨(s p.1).val p.2, (s p.1).property.1 p.2⟩

def gradientComplex (s : Sections F ζ hζ hF U a) (i : Fin a.componentCount)
    (x : Arch F) (ik : Fin (KPCuspLogShape.dimension F) × Fin 3) : ℂ :=
  HyperbolicChart.differential (KPCuspLogShape.dimension F)
    ((s i).val ∘ toArch F) (fromArch F x) ik.1 ik.2

theorem gradient_mem_fiber (s : smoothSections F ζ hζ hF U a)
    (i : Fin a.componentCount) (x : Arch F) (ik : Fin (KPCuspLogShape.dimension F) × Fin 3) :
    gradientComplex F ζ hζ hF U a s.val i x ik ∈ Fiber F ζ hζ U := by
  rcases (a.line i).rank with h | h
  · have hz : (s.val i).val = 0 := by
      funext y
      have hy := (s.val i).property.1 y
      rw [h] at hy
      exact hy
    rcases ik with ⟨j,k⟩
    fin_cases k <;>
      simp [gradientComplex, hz, HyperbolicChart.differential,
        HyperbolicChart.coordinateDerivative, Fiber, h]
  · change _ ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U
    rw [h]
    trivial

def gradient (s : smoothSections F ζ hζ hF U a) :
    Presentation F ζ hζ hF U a → Cotangent F ζ hζ U :=
  fun p => WithLp.toLp 2 (fun ik => ⟨gradientComplex F ζ hζ hF U a s.val p.1 p.2 ik,
    gradient_mem_fiber F ζ hζ hF U a s p.1 p.2 ik⟩)

def localLaplacianComplex (s : Sections F ζ hζ hF U a) (i : Fin a.componentCount)
    (x : Arch F) : ℂ :=
  HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
    ((s i).val ∘ toArch F) (fromArch F x)

theorem localLaplacian_is_section (s : smoothSections F ζ hζ hF U a) :
    ∀ i, localLaplacianComplex F ζ hζ hF U a s.val i ∈
      KPCuspGenuineMonodromy.sections F ζ hζ U (a.representative i) (a.line i).rho := by
  intro i
  have hsm : ContDiff ℝ (⊤ : ℕ∞) ((s.val i).val ∘ toArch F) :=
    (s.property i).comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)
  refine ⟨?_, ?_⟩
  · intro x
    rcases (a.line i).rank with h | h
    · have hz : (s.val i).val = 0 := by
        funext y
        have hy := (s.val i).property.1 y
        rw [h] at hy
        exact hy
      have hd (j : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
          HyperbolicChart.coordinateDerivative (KPCuspLogShape.dimension F) j k 0 = 0 := by
        funext p
        simp [HyperbolicChart.coordinateDerivative]
      simp [localLaplacianComplex, hz, HyperbolicChart.laplacian, hd, Fiber, h]
    · rw [h]; trivial
  · intro γ x
    obtain ⟨A, hA⟩ := Matrix.ProjGenLinGroup.mk_surjective (γ : KPCuspArithmetic.PGL2 F)
    let g : Fin (KPCuspLogShape.dimension F) → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      fun j => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F j).embedding A
    have ha (y : Arch F) : KPArch.productAction (KPCuspLogShape.dimension F) g y =
        (γ : KPCuspArithmetic.PGL2 F) • y := by
      change _ = KPCuspSiegel.action F _ y
      rw [← hA, KPCuspSiegel.action_mk]
      rfl
    have hi (y : Arch F) : toArch F (fromArch F y) = y := by
      funext j
      simp [fromArch, toArch]
    have hc : (fun y : Coordinates F => (s.val i).val
        (toArch F (fromArch F (KPArch.productAction _ g (toArch F y))))) =ᶠ[nhds (fromArch F x)]
        (fun y => (KPCuspGenuineMonodromy.chi F ζ hζ ((a.line i).rho γ) : ℂ) *
          (s.val i).val (toArch F y)) := by
      apply Filter.Eventually.of_forall
      intro y
      dsimp only
      rw [hi, ha]
      exact (s.val i).property.2 γ _
    have hl := KPCompactGreenRadialIntegrability.laplacian_action_invariant
      (KPCuspLogShape.dimension F) g ((s.val i).val ∘ toArch F) (fromArch F x)
      (KPCuspGenuineMonodromy.chi F ζ hζ ((a.line i).rho γ) : ℂ) hc
      (hsm.contDiffAt) (hsm.contDiffAt)
    change HyperbolicChart.laplacian _ _ _ = _
    change HyperbolicChart.laplacian _ _
        (fromArch F (KPArch.productAction _ g (toArch F (fromArch F x)))) = _ at hl
    rw [hi, ha] at hl
    exact hl

def localLaplacianSection (s : smoothSections F ζ hζ hF U a) : Sections F ζ hζ hF U a :=
  fun i => ⟨localLaplacianComplex F ζ hζ hF U a s.val i,
    localLaplacian_is_section F ζ hζ hF U a s i⟩

def covector (W : Cotangent F ζ hζ U) (x v : Arch F) : ℂ :=
  ∑ i, ((W (i,0) : ℂ) * (v i).2 + (Real.exp (-(x i).2) : ℂ) *
    ((W (i,1) : ℂ) * (v i).1.re + (W (i,2) : ℂ) * (v i).1.im))

def IsCotangentTest (W : ∀ i : Fin a.componentCount, Arch F → Cotangent F ζ hζ U) : Prop :=
  (∀ i, ContDiff ℝ (⊤ : ℕ∞) (W i)) ∧
  (∀ i (γ : KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i)) x v,
    covector F ζ hζ U (W i ((γ : KPCuspArithmetic.PGL2 F) • x))
      ((γ : KPCuspArithmetic.PGL2 F) • x)
      (fderiv ℝ (fun y : Arch F => (γ : KPCuspArithmetic.PGL2 F) • y) x v) =
    (KPCuspGenuineMonodromy.chi F ζ hζ ((a.line i).rho γ) : ℂ) *
      covector F ζ hζ U (W i x) x v) ∧
  ∃ K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U), IsCompact K ∧
    ∀ i x, basePoint F ζ hζ hF U a i x ∉ K → W i x = 0

 theorem covector_add (A B : Cotangent F ζ hζ U) (x v : Arch F) :
    covector F ζ hζ U (A + B) x v =
      covector F ζ hζ U A x v + covector F ζ hζ U B x v := by
  simp only [covector, PiLp.add_apply, Submodule.coe_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

 theorem covector_smul (c : ℂ) (A : Cotangent F ζ hζ U) (x v : Arch F) :
    covector F ζ hζ U (c • A) x v = c * covector F ζ hζ U A x v := by
  simp only [covector, PiLp.smul_apply, Submodule.coe_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

def cotangentTests : Submodule ℂ (∀ i : Fin a.componentCount, Arch F → Cotangent F ζ hζ U) where
  carrier := {W | IsCotangentTest F ζ hζ hF U a W}
  zero_mem' := by
    refine ⟨fun i => contDiff_const, ?_, ∅, isCompact_empty, ?_⟩
    · intro i γ x v
      simp [covector]
    · intro i x _
      rfl
  add_mem' := by
    rintro W W' ⟨hW1, hW2, K, hKc, hK⟩ ⟨hW1', hW2', L, hLc, hL⟩
    refine ⟨fun i => (hW1 i).add (hW1' i), ?_, K ∪ L, hKc.union hLc, ?_⟩
    · intro i γ x v
      simp only [Pi.add_apply]
      rw [covector_add, covector_add, hW2 i γ x v, hW2' i γ x v]
      ring
    · intro i x hx
      simp only [Set.mem_union, not_or] at hx
      simp only [Pi.add_apply]
      rw [hK i x hx.1, hL i x hx.2, add_zero]
  smul_mem' := by
    rintro c W ⟨hW1, hW2, K, hKc, hK⟩
    refine ⟨fun i => (hW1 i).const_smul c, ?_, K, hKc, ?_⟩
    · intro i γ x v
      simp only [Pi.smul_apply]
      rw [covector_smul, covector_smul, hW2 i γ x v]
      ring
    · intro i x hx
      simp only [Pi.smul_apply]
      rw [hK i x hx, smul_zero]

 def archCLM : Coordinates F →L[ℝ] Arch F :=
  LinearMap.toContinuousLinearMap {
    toFun := toArch F
    map_add' := by intro x y; ext i <;> simp [toArch]; rfl
    map_smul' := by intro c x; ext i : 1; apply Prod.ext <;> simp [toArch, Complex.real_smul]; apply Complex.ext <;> simp }
 def realCLM : Arch F →L[ℝ] Coordinates F :=
  LinearMap.toContinuousLinearMap {
    toFun := fromArch F
    map_add' := by intro x y; ext i; rcases i with ⟨i,k⟩; fin_cases k <;> simp [fromArch, Complex.real_smul]
    map_smul' := by intro c x; ext i; rcases i with ⟨i,k⟩; fin_cases k <;> simp [fromArch, Complex.real_smul] }
private lemma arch_real (x : Arch F) : toArch F (fromArch F x) = x := by
  funext j; simp [fromArch, toArch]

private lemma differential_smooth (d : ℕ) (f : HyperbolicChart.Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (HyperbolicChart.differential d f) := by
  apply contDiff_pi.mpr; intro j
  apply contDiff_pi.mpr; intro k
  have hd (l : Fin 3) : ContDiff ℝ ∞ (HyperbolicChart.coordinateDerivative d j l f) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hr : ContDiff ℝ ∞ (fun p : HyperbolicChart.Space d => Real.exp (p (j,2))) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin 3 => ℝ) (j,2)).contDiff.exp
  have he : ContDiff ℝ ∞ (fun p : HyperbolicChart.Space d => (Real.exp (p (j,2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hr
  fin_cases k
  · simpa [HyperbolicChart.differential] using hd 2
  · simpa [HyperbolicChart.differential] using he.mul (hd 0)
  · simpa [HyperbolicChart.differential] using he.mul (hd 1)
private lemma gradient_smooth (s : scalarTests F ζ hζ hF U a) (i : Fin a.componentCount) :
    ContDiff ℝ ∞ (fun x : Arch F => gradient F ζ hζ hF U a ⟨s.val,s.property.1⟩ ⟨i,x⟩) := by
  apply (contDiff_piLp 2).mpr
  intro ik
  have hh := differential_smooth _ ((s.val i).val ∘ toArch F)
    ((s.property.1 i).comp (archCLM F).contDiff)
  have hc : ContDiff ℝ ∞ (fun x : Arch F => gradientComplex F ζ hζ hF U a s.val i x ik) :=
    ((contDiff_pi.mp (contDiff_pi.mp hh ik.1) ik.2).comp (realCLM F).contDiff)
  let P := (Fiber F ζ hζ U).orthogonalProjectionOnto
  convert (P.restrictScalars ℝ).contDiff.comp hc using 1
  funext x
  exact (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm
private lemma clm_coordinate_sum (L : Coordinates F →L[ℝ] ℂ) (p : Coordinates F) :
    L p = ∑ j, ∑ k, (p (j,k) : ℂ) * L (HyperbolicChart.coordinateVector _ j k) := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin (KPCuspLogShape.dimension F) × Fin 3) ℝ).sum_repr p)
  rw [map_sum] at h
  rw [← h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  simp only [map_smul, EuclideanSpace.basisFun_repr, Complex.real_smul]
  congr 2
  ext ik
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, HyperbolicChart.coordinateVector]
private lemma covector_gradient (s : scalarTests F ζ hζ hF U a)
    (i : Fin a.componentCount) (x v : Arch F) :
    covector F ζ hζ U (gradient F ζ hζ hF U a ⟨s.val,s.property.1⟩ ⟨i,x⟩) x v =
      fderiv ℝ (s.val i).val x v := by
  let L := fderiv ℝ ((s.val i).val ∘ toArch F) (fromArch F x)
  have hL : L = (fderiv ℝ (s.val i).val x).comp (archCLM F) := by
    change fderiv ℝ ((s.val i).val ∘ (archCLM F)) (fromArch F x) = _
    rw [fderiv_comp _ ((s.property.1 i).differentiable (by simp) _) (archCLM F).differentiableAt,
      (archCLM F).fderiv]
    change (fderiv ℝ (s.val i).val (toArch F (fromArch F x))).comp _ = _
    rw [arch_real]
  have hh := clm_coordinate_sum F L (fromArch F v)
  have he : L (fromArch F v) = fderiv ℝ (s.val i).val x v := by
    rw [hL]; change (fderiv ℝ (s.val i).val x) (toArch F (fromArch F v)) = _
    rw [arch_real]
  rw [← he, hh]
  unfold covector
  apply Finset.sum_congr rfl; intro j _
  simp only [Fin.sum_univ_three, gradient, gradientComplex, WithLp.ofLp_toLp,
    HyperbolicChart.differential, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have he : (Real.exp (-(x j).2) : ℂ) * (Real.exp ((fromArch F x) (j,2)) : ℂ) = 1 := by
    simp only [fromArch, WithLp.ofLp_toLp, Matrix.cons_val_two]
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  change L (HyperbolicChart.coordinateVector _ j 2) * (v j).2 +
    (Real.exp (-(x j).2) : ℂ) *
      ((Real.exp ((fromArch F x) (j,2)) : ℂ) * L (HyperbolicChart.coordinateVector _ j 0) * (v j).1.re +
        (Real.exp ((fromArch F x) (j,2)) : ℂ) * L (HyperbolicChart.coordinateVector _ j 1) * (v j).1.im) =
    (v j).1.re * L (HyperbolicChart.coordinateVector _ j 0) +
      (v j).1.im * L (HyperbolicChart.coordinateVector _ j 1) +
      (v j).2 * L (HyperbolicChart.coordinateVector _ j 2)
  calc
    _ = ((Real.exp (-(x j).2) : ℂ) * (Real.exp ((fromArch F x) (j,2)) : ℂ)) *
        ((v j).1.re * L (HyperbolicChart.coordinateVector _ j 0) + (v j).1.im * L (HyperbolicChart.coordinateVector _ j 1)) +
        (v j).2 * L (HyperbolicChart.coordinateVector _ j 2) := by ring
    _ = _ := by rw [he]; ring
private lemma arithmetic_action_differentiable (γ : KPCuspArithmetic.PGL2 F) :
    Differentiable ℝ (fun x : Arch F => γ • x) := by
  obtain ⟨A,hA⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  let g : Fin (KPCuspLogShape.dimension F) → Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    fun j => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F j).embedding A
  have ha : (fun x : Arch F => γ • x) = KPArch.productAction _ g := by
    funext x
    change KPCuspSiegel.action F γ x = _
    rw [← hA, KPCuspSiegel.action_mk]; rfl
  rw [ha]
  exact (KPArch.productAction_contDiff _ g).differentiable (by simp)
private lemma basePoint_continuous (i : Fin a.componentCount) :
    Continuous (basePoint F ζ hζ hF U a i) := by
  have h : Continuous (fun x : Arch F => a.components ⟨i, KPCuspSiegel.projection F _ x⟩) :=
    a.components.continuous.comp (continuous_sigmaMk.comp (KPCuspSiegel.continuous_projection F _))
  change Continuous (fun x : Arch F => basePoint F ζ hζ hF U a i x)
  simpa only [basePoint, a.components_formula] using h

theorem differential_test (s : scalarTests F ζ hζ hF U a) :
    IsCotangentTest F ζ hζ hF U a
      (fun i x => gradient F ζ hζ hF U a ⟨s.val, s.property.1⟩ ⟨i,x⟩) := by
  refine ⟨gradient_smooth F ζ hζ hF U a s, ?_, ?_⟩
  · intro i γ x v
    rw [covector_gradient, covector_gradient]
    have hd : (fderiv ℝ (s.val i).val ((γ : KPCuspArithmetic.PGL2 F) • x)).comp
        (fderiv ℝ (fun y : Arch F => (γ : KPCuspArithmetic.PGL2 F) • y) x) =
        (KPCuspGenuineMonodromy.chi F ζ hζ ((a.line i).rho γ) : ℂ) • fderiv ℝ (s.val i).val x := by
      rw [← fderiv_comp x ((s.property.1 i).differentiable (by simp) _)
        (arithmetic_action_differentiable F _ x)]
      have he : ((s.val i).val ∘ (fun y : Arch F => (γ : KPCuspArithmetic.PGL2 F) • y)) =
          (KPCuspGenuineMonodromy.chi F ζ hζ ((a.line i).rho γ) : ℂ) • (s.val i).val := by
        funext y; exact (s.val i).property.2 γ y
      rw [he, (((s.property.1 i).differentiable (by simp) x).hasFDerivAt.const_smul _).fderiv]
    exact congrArg (fun L : Arch F →L[ℝ] ℂ => L v) hd
  · obtain ⟨K,hK,hsK⟩ := s.property.2
    refine ⟨K,hK,?_⟩
    intro i x hx
    letI := CoreChartLocalizers.quotient_hausdorff F ζ hζ hF U a
    have hn : ∀ᶠ p : Coordinates F in nhds (fromArch F x),
        basePoint F ζ hζ hF U a i (toArch F p) ∉ K :=
      ((hK.isClosed.isOpen_compl).preimage ((basePoint_continuous F ζ hζ hF U a i).comp
        (archCLM F).continuous)).mem_nhds (by change basePoint F ζ hζ hF U a i (toArch F (fromArch F x)) ∉ K; rw [arch_real]; exact hx)
    have hz : ((s.val i).val ∘ toArch F) =ᶠ[nhds (fromArch F x)] 0 :=
      hn.mono fun p hp => hsK i _ hp
    have hfd := hz.fderiv_eq (𝕜 := ℝ)
    apply PiLp.ext; intro ik; apply Subtype.ext
    rcases ik with ⟨j,k⟩
    fin_cases k <;> simp [gradient, gradientComplex, HyperbolicChart.differential,
      HyperbolicChart.coordinateDerivative, hfd]

 theorem diff_add (d : ℕ) (f g : HyperbolicChart.Space d → ℂ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (p : HyperbolicChart.Space d)
    (j : Fin d) (k : Fin 3) :
    HyperbolicChart.differential d (fun q => f q + g q) p j k =
      HyperbolicChart.differential d f p j k + HyperbolicChart.differential d g p j k := by
  fin_cases k <;> simp [HyperbolicChart.differential, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    KPCuspCutoffGraphApproximation.coordinateDerivative_add d _ _ f g hf hg] <;> ring
 theorem diff_smul (d : ℕ) (f : HyperbolicChart.Space d → ℂ)
    (hf : Differentiable ℝ f) (c : ℂ) (p : HyperbolicChart.Space d)
    (j : Fin d) (k : Fin 3) :
    HyperbolicChart.differential d (fun q => c * f q) p j k =
      c * HyperbolicChart.differential d f p j k := by
  have hc (l : Fin 3) : HyperbolicChart.coordinateDerivative d j l (fun q => c * f q) p =
      c * HyperbolicChart.coordinateDerivative d j l f p := by
    unfold HyperbolicChart.coordinateDerivative
    rw [show (fun q => c * f q) = c • f by rfl]
    rw [((hf p).hasFDerivAt.const_smul c).fderiv]
    rfl
  fin_cases k <;> simp [HyperbolicChart.differential, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, hc] <;> ring

def differential : scalarTests F ζ hζ hF U a →ₗ[ℂ] cotangentTests F ζ hζ hF U a where
  toFun s := ⟨fun i x => gradient F ζ hζ hF U a ⟨s.val, s.property.1⟩ ⟨i,x⟩,
    differential_test F ζ hζ hF U a s⟩
  map_add' := by
    intro s t
    apply Subtype.ext
    funext i x
    apply PiLp.ext
    intro ik
    apply Subtype.ext
    exact diff_add _ _ _
      (((s.property.1 i).comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)).differentiable (by simp))
      (((t.property.1 i).comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)).differentiable (by simp))
      (fromArch F x) ik.1 ik.2
  map_smul' := by
    intro c s
    apply Subtype.ext
    funext i x
    apply PiLp.ext
    intro ik
    apply Subtype.ext
    exact diff_smul _ _
      (((s.property.1 i).comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)).differentiable (by simp))
      c (fromArch F x) ik.1 ik.2

def divergenceComplex (W : cotangentTests F ζ hζ hF U a) (i : Fin a.componentCount)
    (x : Arch F) : ℂ :=
  HyperbolicChart.codifferential (KPCuspLogShape.dimension F)
    (fun p j k => (W.val i (toArch F p) (j,k) : ℂ)) (fromArch F x)

theorem divergence_is_section (W : cotangentTests F ζ hζ hF U a) :
    ∀ i, divergenceComplex F ζ hζ hF U a W i ∈
      KPCuspGenuineMonodromy.sections F ζ hζ U (a.representative i) (a.line i).rho := by
  intro i
  refine ⟨?_, ?_⟩
  · intro x
    rcases (a.line i).rank with h | h
    · have hz : W.val i = 0 := by
        funext y
        ext ik
        have hy := (W.val i y ik).property
        change (W.val i y ik : ℂ) ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U at hy
        rw [h] at hy
        exact hy
      simp [divergenceComplex, hz, HyperbolicChart.codifferential,
        HyperbolicChart.coordinateDerivative, Fiber, h]
    · rw [h]; trivial
  · intro γ x
    exact KPCuspCutoffGraphApproximation.arithmetic_codifferential_covariant F ζ hζ U (W.val i)
      (W.property.1 i) (γ : KPCuspArithmetic.PGL2 F)
      (KPCuspGenuineMonodromy.chi F ζ hζ ((a.line i).rho γ) : ℂ)
      (W.property.2.1 i γ) x

def divergenceSection (W : cotangentTests F ζ hζ hF U a) : Sections F ζ hζ hF U a :=
  fun i => ⟨divergenceComplex F ζ hζ hF U a W i,
    divergence_is_section F ζ hζ hF U a W i⟩

private theorem smooth_codifferential (d : ℕ)
    (W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    (hW : ∀ j k, ContDiff ℝ ∞ (fun p => W p j k)) :
    ContDiff ℝ ∞ (HyperbolicChart.codifferential d W) := by
  apply ContDiff.sum; intro j _
  have hd (l k : Fin 3) : ContDiff ℝ ∞
      (HyperbolicChart.coordinateDerivative d j l (fun p => W p j k)) :=
    ((hW j k).fderiv_right (by simp)).clm_apply contDiff_const
  have hr : ContDiff ℝ ∞ (fun p : HyperbolicChart.Space d => Real.exp (p (j,2))) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin 3 => ℝ) (j,2)).contDiff.exp
  have he : ContDiff ℝ ∞ (fun p : HyperbolicChart.Space d => (Real.exp (p (j,2)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hr
  exact (((hd 2 0).neg.add (contDiff_const.mul (hW j 0))).sub
    (he.mul (hd 0 1))).sub (he.mul (hd 1 2))

private theorem cotangent_coefficient_smooth
    (W : cotangentTests F ζ hζ hF U a) (i : Fin a.componentCount)
    (j : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    ContDiff ℝ ∞ (fun p : Coordinates F => (W.val i (toArch F p) (j,k) : ℂ)) := by
  have h : ContDiff ℝ ∞ (fun p : Coordinates F => W.val i (toArch F p)) :=
    (W.property.1 i).comp (archCLM F).contDiff
  have hp := (contDiff_piLp 2).mp h (j,k)
  exact ((Fiber F ζ hζ U).subtypeL.restrictScalars ℝ).contDiff.comp hp

theorem divergence_test (W : cotangentTests F ζ hζ hF U a) :
    divergenceSection F ζ hζ hF U a W ∈ scalarTests F ζ hζ hF U a := by
  refine ⟨?_, ?_⟩
  · intro i
    exact (smooth_codifferential _ _
      (cotangent_coefficient_smooth F ζ hζ hF U a W i)).comp (realCLM F).contDiff
  · obtain ⟨K,hK,hWK⟩ := W.property.2.2
    refine ⟨K,hK,?_⟩
    intro i x hx
    letI := CoreChartLocalizers.quotient_hausdorff F ζ hζ hF U a
    have hn : ∀ᶠ p : Coordinates F in nhds (fromArch F x),
        basePoint F ζ hζ hF U a i (toArch F p) ∉ K :=
      ((hK.isClosed.isOpen_compl).preimage ((basePoint_continuous F ζ hζ hF U a i).comp
        (archCLM F).continuous)).mem_nhds
        (by change basePoint F ζ hζ hF U a i (toArch F (fromArch F x)) ∉ K
            rw [arch_real]; exact hx)
    have hz (j : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
        (fun p : Coordinates F => (W.val i (toArch F p) (j,k) : ℂ)) =ᶠ[nhds (fromArch F x)] 0 :=
      hn.mono fun p hp => by dsimp only; rw [hWK i _ hp]; rfl
    have hd (j : Fin (KPCuspLogShape.dimension F)) (l k : Fin 3) :
        HyperbolicChart.coordinateDerivative _ j l
          (fun p : Coordinates F => (W.val i (toArch F p) (j,k) : ℂ)) (fromArch F x) = 0 := by
      simp [HyperbolicChart.coordinateDerivative, (hz j k).fderiv_eq]
    change divergenceComplex F ζ hζ hF U a W i x = 0
    simp [divergenceComplex, HyperbolicChart.codifferential, hd, arch_real, hWK i x hx]

 theorem codiff_add (d : ℕ) (W W' : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    (hW : ∀ j k, Differentiable ℝ (fun p => W p j k))
    (hW' : ∀ j k, Differentiable ℝ (fun p => W' p j k)) (p : HyperbolicChart.Space d) :
    HyperbolicChart.codifferential d (fun q j k => W q j k + W' q j k) p =
      HyperbolicChart.codifferential d W p + HyperbolicChart.codifferential d W' p := by
  simp only [HyperbolicChart.codifferential]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [KPCuspCutoffGraphApproximation.coordinateDerivative_add _ _ _ _ _ (hW j 0) (hW' j 0),
    KPCuspCutoffGraphApproximation.coordinateDerivative_add _ _ _ _ _ (hW j 1) (hW' j 1),
    KPCuspCutoffGraphApproximation.coordinateDerivative_add _ _ _ _ _ (hW j 2) (hW' j 2)]
  ring
 theorem codiff_smul (d : ℕ) (W : HyperbolicChart.Space d → HyperbolicChart.Cotangent d)
    (hW : ∀ j k, Differentiable ℝ (fun p => W p j k)) (c : ℂ) (p : HyperbolicChart.Space d) :
    HyperbolicChart.codifferential d (fun q j k => c * W q j k) p =
      c * HyperbolicChart.codifferential d W p := by
  have hc (j : Fin d) (l k : Fin 3) :
      HyperbolicChart.coordinateDerivative d j l (fun q => c * W q j k) p =
      c * HyperbolicChart.coordinateDerivative d j l (fun q => W q j k) p := by
    unfold HyperbolicChart.coordinateDerivative
    rw [show (fun q => c * W q j k) = c • (fun q => W q j k) by rfl]
    rw [((hW j k p).hasFDerivAt.const_smul c).fderiv]
    rfl
  simp only [HyperbolicChart.codifferential]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hc, hc, hc]; ring

set_option synthInstance.maxHeartbeats 200000 in
 theorem cotangent_coefficient_differentiable
    (W : cotangentTests F ζ hζ hF U a) (i : Fin a.componentCount)
    (j : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    Differentiable ℝ (fun p : Coordinates F => (W.val i (toArch F p) (j,k) : ℂ)) := by
  have h : ContDiff ℝ ∞ (fun p : Coordinates F => W.val i (toArch F p)) :=
    (W.property.1 i).comp (KPCuspCutoffGraphApproximation.cutoff_toArch_contDiff F)
  let P : Cotangent F ζ hζ U →L[ℝ] Fiber F ζ hζ U :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (KPCuspLogShape.dimension F) × Fin 3 => Fiber F ζ hζ U)
      (j,k)
  have hP : ContDiff ℝ ∞ (fun p : Coordinates F => W.val i (toArch F p) (j,k)) := by
    simpa only [Function.comp_def, P, ContinuousLinearMap.coe_restrictScalars, PiLp.proj_apply] using
      P.contDiff.comp h
  have h' : ContDiff ℝ ∞ (fun p : Coordinates F => (W.val i (toArch F p) (j,k) : ℂ)) := by
    exact ((Fiber F ζ hζ U).subtypeL.restrictScalars ℝ).contDiff.comp hP
  exact h'.differentiable (by simp)

def divergence : cotangentTests F ζ hζ hF U a →ₗ[ℂ] scalarTests F ζ hζ hF U a where
  toFun W := ⟨divergenceSection F ζ hζ hF U a W, divergence_test F ζ hζ hF U a W⟩
  map_add' := by
    intro W W'
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    exact codiff_add _ _ _
      (cotangent_coefficient_differentiable F ζ hζ hF U a W i)
      (cotangent_coefficient_differentiable F ζ hζ hF U a W' i) (fromArch F x)
  map_smul' := by
    intro c W
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext x
    exact codiff_smul _ _ (cotangent_coefficient_differentiable F ζ hζ hF U a W i)
      c (fromArch F x)

private theorem toArch_contDiff : ContDiff ℝ ∞ (toArch F) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · have h : (fun p : Coordinates F => (⟨p (i,0), p (i,1)⟩ : ℂ)) =
        fun p => Complex.ofRealCLM (p (i,0)) + Complex.ofRealCLM (p (i,1)) * Complex.I := by
      funext p
      rw [Complex.mk_eq_add_mul_I, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]
    rw [h]; fun_prop
  · fun_prop

private theorem fromArch_toArch (p : Coordinates F) : fromArch F (toArch F p) = p := by
  ext ik
  rcases ik with ⟨i,k⟩
  fin_cases k <;> simp [fromArch, toArch]

private theorem gradient_apply (s : scalarTests F ζ hζ hF U a) (i : Fin a.componentCount)
    (p : Coordinates F) (j : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    (((differential F ζ hζ hF U a s).val i (toArch F p)) (j,k) : ℂ) =
      HyperbolicChart.differential (KPCuspLogShape.dimension F)
        (fun q : Coordinates F => (s.val i).val (toArch F q)) (fromArch F (toArch F p)) j k :=
  rfl

theorem divergence_differential_local (s : scalarTests F ζ hζ hF U a) :
    (divergence F ζ hζ hF U a (differential F ζ hζ hF U a s)).val =
      localLaplacianSection F ζ hζ hF U a ⟨s.val, s.property.1⟩ := by
  funext i
  apply Subtype.ext
  funext x
  have hd : 1 ≤ KPCuspLogShape.dimension F :=
    Nat.succ_le_of_lt (KPCuspLogShape.dimension_pos F hF)
  have hf : ContDiff ℝ ∞ (fun p : Coordinates F => (s.val i).val (toArch F p)) :=
    (s.property.1 i).comp (toArch_contDiff F)
  show HyperbolicChart.codifferential (KPCuspLogShape.dimension F)
      (fun p : Coordinates F => fun j : Fin (KPCuspLogShape.dimension F) => fun k : Fin 3 =>
        (((differential F ζ hζ hF U a s).val i (toArch F p)) (j,k) : ℂ)) (fromArch F x)
    = HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
      (fun p : Coordinates F => (s.val i).val (toArch F p)) (fromArch F x)
  rw [show (fun p : Coordinates F => fun j : Fin (KPCuspLogShape.dimension F) => fun k : Fin 3 =>
        (((differential F ζ hζ hF U a s).val i (toArch F p)) (j,k) : ℂ)) =
      (fun p : Coordinates F => fun j : Fin (KPCuspLogShape.dimension F) => fun k : Fin 3 =>
        HyperbolicChart.differential (KPCuspLogShape.dimension F)
          (fun q : Coordinates F => (s.val i).val (toArch F q)) (fromArch F (toArch F p)) j k) from by
    funext p j k
    exact gradient_apply F ζ hζ hF U a s i p j k]
  rw [show (fun p : Coordinates F => fun j : Fin (KPCuspLogShape.dimension F) => fun k : Fin 3 =>
        HyperbolicChart.differential (KPCuspLogShape.dimension F)
          (fun q : Coordinates F => (s.val i).val (toArch F q)) (fromArch F (toArch F p)) j k) =
      HyperbolicChart.differential (KPCuspLogShape.dimension F)
        (fun q : Coordinates F => (s.val i).val (toArch F q)) from by
    funext p j k
    rw [fromArch_toArch]]
  rw [HyperbolicChart.codifferential_differential _ hd _ hf]

def highEnds (T : ℝ) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  ⋃ i : Fin a.componentCount, ⋃ c : Fin (a.cuspAtlas i).cuspCount,
    KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
      KPFiniteCuspAtlas.endSet F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i))
        ((a.cuspAtlas i).representative c) T

def closedHighEnds (T : ℝ) : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  ⋃ i : Fin a.componentCount, ⋃ c : Fin (a.cuspAtlas i).cuspCount,
    KPFiniteCuspAtlas.componentMap F ζ hζ U (a.representative i) ''
      (KPCuspSiegel.projection F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (a.representative i)) ''
        (KPCuspSiegel.action F ((a.cuspAtlas i).representative c) ''
          {x | T ≤ KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x}))

def core : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) :=
  Set.univ \ highEnds F ζ hζ hF U a a.threshold

def scalarLift (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ) (i : Fin a.componentCount) :
    Coordinates F → ℂ :=
  fun p => (r (basePoint F ζ hζ hF U a i (toArch F p)) : ℂ)

def scalarGradientNorm (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (i : Fin a.componentCount) (x : Arch F) : ℝ :=
  Real.sqrt (∑ j : Fin (KPCuspLogShape.dimension F), ∑ k : Fin 3,
    ‖HyperbolicChart.differential (KPCuspLogShape.dimension F)
      (scalarLift F ζ hζ hF U a r i) (fromArch F x) j k‖ ^ 2)

def scalarLaplacian (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (i : Fin a.componentCount) (x : Arch F) : ℂ :=
  HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
    (scalarLift F ζ hζ hF U a r i) (fromArch F x)

structure Cutoffs where
  rho : ℕ → KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ
  smooth : ∀ n i, ContDiff ℝ (⊤ : ℕ∞)
    (fun x : Arch F => rho n (basePoint F ζ hζ hF U a i x))
  compact_support : ∀ n, HasCompactSupport (rho n)
  nonnegative : ∀ n x, 0 ≤ rho n x
  le_one : ∀ n x, rho n x ≤ 1

  height_bound : ℕ
  above_atlas_threshold : a.threshold < (height_bound : ℝ)
  on_core : ∀ n, height_bound ≤ n → ∀ x ∈ core F ζ hζ hF U a, rho n x = 1
  on_sublevel : ∀ n, height_bound ≤ n →
    ∀ x ∉ highEnds F ζ hζ hF U a n, rho n x = 1
  above_next : ∀ n, height_bound ≤ n →
    ∀ x ∈ closedHighEnds F ζ hζ hF U a (n+1), rho n x = 0
  bound : ℝ
  bound_nonnegative : 0 ≤ bound
  derivative_bound : ∀ n i x,
    scalarGradientNorm F ζ hζ hF U a (rho n) i x +
      ‖scalarLaplacian F ζ hζ hF U a (rho n) i x‖ ≤ bound

theorem cutoffs_exist : Nonempty (Cutoffs F ζ hζ hF U a) := by
  let r := KPCuspCutoffGraphApproximation.CutoffScalars.rho a
  obtain ⟨B,hB,hbound⟩ := KPCuspCutoffGraphApproximation.CutoffBounds.rho_derivative_bound a
  refine ⟨{
    rho := r
    smooth := KPCuspCutoffGraphApproximation.CutoffScalars.rho_smooth a
    compact_support := KPCuspCutoffGraphApproximation.CutoffScalars.rho_compact_support a
    nonnegative := fun n x => (KPCuspCutoffGraphApproximation.CutoffScalars.rho_bounds a n x).1
    le_one := fun n x => (KPCuspCutoffGraphApproximation.CutoffScalars.rho_bounds a n x).2
    height_bound := KPCuspCutoffGraphApproximation.CutoffScalars.heightBound a
    above_atlas_threshold := KPCuspCutoffGraphApproximation.CutoffScalars.above_threshold a
    on_core := ?_
    on_sublevel := ?_
    above_next := KPCuspCutoffGraphApproximation.CutoffScalars.rho_above_next a
    bound := B
    bound_nonnegative := hB
    derivative_bound := hbound }⟩
  · intro n _ x hx
    apply KPCuspCutoffGraphApproximation.CutoffScalars.rho_on_core
    simpa only [core, highEnds, Set.mem_diff, Set.mem_univ, true_and,
      KPCuspCutoffGraphApproximation.CutoffScalars.endRegion, Set.iUnion_sigma] using hx
  · intro n hn x hx
    apply KPCuspCutoffGraphApproximation.CutoffScalars.rho_on_integer_sublevel a n hn
    simpa only [highEnds, KPCuspCutoffGraphApproximation.CutoffScalars.endRegion,
      Set.iUnion_sigma] using hx

theorem cutoff_is_section (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (s : Sections F ζ hζ hF U a) :
    ∀ i, (fun x => (r (basePoint F ζ hζ hF U a i x) : ℂ) * (s i).val x) ∈
      KPCuspGenuineMonodromy.sections F ζ hζ U (a.representative i) (a.line i).rho := by
  intro i
  refine ⟨fun x => (Fiber F ζ hζ U).smul_mem
    (r (basePoint F ζ hζ hF U a i x) : ℂ) ((s i).property.1 x), ?_⟩
  intro γ x
  have hb : basePoint F ζ hζ hF U a i ((γ : KPCuspArithmetic.PGL2 F) • x) =
      basePoint F ζ hζ hF U a i x := by
    unfold basePoint
    congr 1
    exact KPCuspSiegel.projection_action F _ γ x
  dsimp only
  rw [hb, (s i).property.2 γ x]
  ring

def cutoffSection (r : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (s : Sections F ζ hζ hF U a) : Sections F ζ hζ hF U a :=
  fun i => ⟨fun x => (r (basePoint F ζ hζ hF U a i x) : ℂ) * (s i).val x,
    cutoff_is_section F ζ hζ hF U a r s i⟩

 def rawCutoffs (r : Cutoffs F ζ hζ hF U a) :
    KPCuspCutoffGraphApproximation.Cutoffs F ζ hζ hF U a where
  rho := r.rho
  smooth := r.smooth
  compact_support := r.compact_support
  nonnegative := r.nonnegative
  le_one := r.le_one
  height_bound := r.height_bound
  above_atlas_threshold := r.above_atlas_threshold
  on_core := r.on_core
  on_sublevel := r.on_sublevel
  above_next := r.above_next
  bound := r.bound
  bound_nonnegative := r.bound_nonnegative
  derivative_bound := r.derivative_bound

end KPCuspCutoffGraph

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Hyperbolic.Laplacian.LogarithmicCoordinates
section







noncomputable section
open scoped ContDiff

namespace DedekindZetaZeroFree.KPContArchLaplacianCoordinateBridge

variable (F : Type) [Field F] [NumberField F]

 def archCLM :
    KPCuspCutoffGraph.Coordinates F →L[ℝ] KPCuspCutoffGraph.Arch F :=
  LinearMap.toContinuousLinearMap {
    toFun := KPCuspCutoffGraph.toArch F
    map_add' := by intro x y; ext i <;> simp [KPCuspCutoffGraph.toArch]; rfl
    map_smul' := by
      intro c x
      ext i : 1
      apply Prod.ext <;> simp [KPCuspCutoffGraph.toArch, Complex.real_smul]
      apply Complex.ext <;> simp }

private lemma toArch_coordinateVector (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    KPCuspCutoffGraph.toArch F (HyperbolicChart.coordinateVector (KPCuspLogShape.dimension F) i k)
      = KPContFlatCuspCasimirSpecialization.coordinateDirection
          (KPCuspLogShape.dimension F) i k := by
  funext j
  simp only [KPCuspCutoffGraph.toArch, KPContFlatCuspCasimirSpecialization.coordinateDirection,
    HyperbolicChart.coordinateVector, WithLp.toLp]
  by_cases hj : j = i
  · subst hj
    fin_cases k <;>
      simp [Pi.single_eq_same, Prod.ext_iff, Complex.ext_iff, Prod.mk.injEq]
  · rw [Pi.single_eq_of_ne hj]
    simp [hj, Prod.ext_iff, Complex.ext_iff, Prod.mk.injEq]

private lemma archCLM_coordinateVector (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) :
    archCLM F (HyperbolicChart.coordinateVector (KPCuspLogShape.dimension F) i k)
      = KPContFlatCuspCasimirSpecialization.coordinateDirection
          (KPCuspLogShape.dimension F) i k :=
  toArch_coordinateVector F i k

private lemma toArch_fromArch (x : KPCuspCutoffGraph.Arch F) :
    KPCuspCutoffGraph.toArch F (KPCuspCutoffGraph.fromArch F x) = x := by
  funext j; simp [KPCuspCutoffGraph.fromArch, KPCuspCutoffGraph.toArch]

private lemma first_deriv (f : KPCuspCutoffGraph.Arch F → ℂ) (hf : ContDiff ℝ 2 f)
    (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3)
    (p : KPCuspCutoffGraph.Coordinates F) :
    fderiv ℝ (f ∘ KPCuspCutoffGraph.toArch F) p
        (HyperbolicChart.coordinateVector (KPCuspLogShape.dimension F) i k)
      = fderiv ℝ f (KPCuspCutoffGraph.toArch F p)
          (KPContFlatCuspCasimirSpecialization.coordinateDirection
            (KPCuspLogShape.dimension F) i k) := by
  have hT : HasFDerivAt (KPCuspCutoffGraph.toArch F) (archCLM F) p :=
    (archCLM F).hasFDerivAt
  have hd : DifferentiableAt ℝ f (KPCuspCutoffGraph.toArch F p) :=
    hf.differentiable (by simp) _
  have h := (hd.hasFDerivAt.comp p hT).fderiv
  rw [h]
  simp only [ContinuousLinearMap.comp_apply]
  rw [archCLM_coordinateVector]

private lemma differentiableAt_fderiv_apply (f : KPCuspCutoffGraph.Arch F → ℂ)
    (hf : ContDiff ℝ 2 f) (z : KPCuspCutoffGraph.Arch F)
    (v : KPCuspCutoffGraph.Arch F) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := by
  fun_prop

private lemma second_deriv (f : KPCuspCutoffGraph.Arch F → ℂ) (hf : ContDiff ℝ 2 f)
    (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) (x : KPCuspCutoffGraph.Arch F) :
    fderiv ℝ (fun q => fderiv ℝ (f ∘ KPCuspCutoffGraph.toArch F) q
        (HyperbolicChart.coordinateVector (KPCuspLogShape.dimension F) i k))
      (KPCuspCutoffGraph.fromArch F x)
      (HyperbolicChart.coordinateVector (KPCuspLogShape.dimension F) i k)
      = fderiv ℝ (fun y => fderiv ℝ f y
          (KPContFlatCuspCasimirSpecialization.coordinateDirection
            (KPCuspLogShape.dimension F) i k)) x
          (KPContFlatCuspCasimirSpecialization.coordinateDirection
            (KPCuspLogShape.dimension F) i k) := by
  have hfun : (fun q => fderiv ℝ (f ∘ KPCuspCutoffGraph.toArch F) q
        (HyperbolicChart.coordinateVector (KPCuspLogShape.dimension F) i k))
      = (fun y => fderiv ℝ f y
          (KPContFlatCuspCasimirSpecialization.coordinateDirection
            (KPCuspLogShape.dimension F) i k)) ∘ KPCuspCutoffGraph.toArch F := by
    funext q
    exact first_deriv F f hf i k q
  rw [hfun]
  have hT : HasFDerivAt (KPCuspCutoffGraph.toArch F) (archCLM F)
      (KPCuspCutoffGraph.fromArch F x) := (archCLM F).hasFDerivAt
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y
      (KPContFlatCuspCasimirSpecialization.coordinateDirection
        (KPCuspLogShape.dimension F) i k))
      (KPCuspCutoffGraph.toArch F (KPCuspCutoffGraph.fromArch F x)) :=
    differentiableAt_fderiv_apply F f hf _ _
  have h := (hd.hasFDerivAt.comp _ hT).fderiv
  rw [h]
  simp only [ContinuousLinearMap.comp_apply]
  rw [toArch_fromArch, archCLM_coordinateVector]

private lemma fromArch_apply_two (i : Fin (KPCuspLogShape.dimension F))
    (x : KPCuspCutoffGraph.Arch F) :
    (KPCuspCutoffGraph.fromArch F x) (i, 2) = (x i).2 := by
  simp [KPCuspCutoffGraph.fromArch]

private lemma heightCoeff (i : Fin (KPCuspLogShape.dimension F))
    (x : KPCuspCutoffGraph.Arch F) :
    ((KPArch.height (x i) ^ 2 : ℝ) : ℂ)
      = (Real.exp (2 * (KPCuspCutoffGraph.fromArch F x) (i, 2)) : ℂ) := by
  rw [fromArch_apply_two]
  rw [KPArch.height]
  congr 1
  rw [show (2 : ℝ) * (x i).2 = (x i).2 + (x i).2 by ring, Real.exp_add, pow_two]

private lemma first_deriv_cd (f : KPCuspCutoffGraph.Arch F → ℂ) (hf : ContDiff ℝ 2 f)
    (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3)
    (p : KPCuspCutoffGraph.Coordinates F) :
    HyperbolicChart.coordinateDerivative (KPCuspLogShape.dimension F) i k
        (f ∘ KPCuspCutoffGraph.toArch F) p
      = fderiv ℝ f (KPCuspCutoffGraph.toArch F p)
          (KPContFlatCuspCasimirSpecialization.coordinateDirection
            (KPCuspLogShape.dimension F) i k) :=
  first_deriv F f hf i k p

private lemma second_deriv_cd (f : KPCuspCutoffGraph.Arch F → ℂ) (hf : ContDiff ℝ 2 f)
    (i : Fin (KPCuspLogShape.dimension F)) (k : Fin 3) (x : KPCuspCutoffGraph.Arch F) :
    HyperbolicChart.coordinateDerivative (KPCuspLogShape.dimension F) i k
        (HyperbolicChart.coordinateDerivative (KPCuspLogShape.dimension F) i k
          (f ∘ KPCuspCutoffGraph.toArch F)) (KPCuspCutoffGraph.fromArch F x)
      = fderiv ℝ (fun y => fderiv ℝ f y
          (KPContFlatCuspCasimirSpecialization.coordinateDirection
            (KPCuspLogShape.dimension F) i k)) x
          (KPContFlatCuspCasimirSpecialization.coordinateDirection
            (KPCuspLogShape.dimension F) i k) :=
  second_deriv F f hf i k x

theorem bridge (F : Type) [Field F] [NumberField F]
    (f : KPArch.Space (KPCuspLogShape.dimension F) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : KPArch.Space (KPCuspLogShape.dimension F)) :
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) f x =
      HyperbolicChart.laplacian (KPCuspLogShape.dimension F)
        (f ∘ KPCuspCutoffGraph.toArch F) (KPCuspCutoffGraph.fromArch F x) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  rw [show KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) f x
      = KPContFlatCuspCasimirSpecialization.Δloc (KPCuspLogShape.dimension F) f x from rfl]
  rw [KPContFlatCuspCasimirSpecialization.Δloc_coordinate_expression _ f hf2 x]
  rw [HyperbolicChart.laplacian]
  apply Finset.sum_congr rfl
  intro i _
  rw [first_deriv_cd F f hf2 i 2 (KPCuspCutoffGraph.fromArch F x),
      second_deriv_cd F f hf2 i 2 x, second_deriv_cd F f hf2 i 0 x,
      second_deriv_cd F f hf2 i 1 x,
      toArch_fromArch, heightCoeff F i x]
  simp only [smul_eq_mul]

 def labeled (d n : ℕ) (places : Fin d ≃ Fin n) :
    HyperbolicChart.Space d ≃L[ℝ] KPArch.Space n :=
  (CotangentLogCoframe.A d).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => KPArch.H3) places)
private lemma labeled_apply (d n : ℕ) (places : Fin d ≃ Fin n)
    (x : HyperbolicChart.Space d) (k : Fin n) :
    labeled d n places x k = CotangentLogCoframe.A d x (places.symm k) := by
  simp [labeled, ContinuousLinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.piCongrLeft'_apply]
private lemma labeled_vector (d n : ℕ) (places : Fin d ≃ Fin n) (i : Fin d) (k : Fin 3) :
    labeled d n places (HyperbolicChart.coordinateVector d i k) =
      KPContFlatCuspCasimirSpecialization.coordinateDirection n (places i) k := by
  funext j
  simp only [labeled_apply, CotangentLogCoframe.A_apply,
    HyperbolicChart.coordinateVector, WithLp.toLp,
    KPContFlatCuspCasimirSpecialization.coordinateDirection]
  by_cases h : places.symm j = i
  · have hj : j = places i := by simpa using congrArg places h
    subst j
    fin_cases k <;> simp [Pi.single_eq_same]
  · have hj : j ≠ places i := by
      intro he
      exact h (by simp [he])
    simp [h, hj]
private lemma labeled_first (d n : ℕ) (places : Fin d ≃ Fin n)
    (f : KPArch.Space n → ℂ) (hf : ContDiff ℝ 2 f) (i : Fin d) (k : Fin 3)
    (x : HyperbolicChart.Space d) :
    HyperbolicChart.coordinateDerivative d i k (f ∘ labeled d n places) x =
      fderiv ℝ f (labeled d n places x)
        (KPContFlatCuspCasimirSpecialization.coordinateDirection n (places i) k) := by
  have hh := ((hf.differentiable (by simp) _).hasFDerivAt.comp x
    (labeled d n places).hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ labeled d n places) x _ = _
  rw [hh, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f (labeled d n places x)) (labeled_vector d n places i k)
private lemma labeled_second (d n : ℕ) (places : Fin d ≃ Fin n)
    (f : KPArch.Space n → ℂ) (hf : ContDiff ℝ 2 f) (i : Fin d) (k : Fin 3)
    (x : HyperbolicChart.Space d) :
    HyperbolicChart.coordinateDerivative d i k
      (HyperbolicChart.coordinateDerivative d i k (f ∘ labeled d n places)) x =
      fderiv ℝ (fun y => fderiv ℝ f y
        (KPContFlatCuspCasimirSpecialization.coordinateDirection n (places i) k))
        (labeled d n places x)
        (KPContFlatCuspCasimirSpecialization.coordinateDirection n (places i) k) := by
  have hfun : HyperbolicChart.coordinateDerivative d i k (f ∘ labeled d n places) =
      (fun y => fderiv ℝ f y
        (KPContFlatCuspCasimirSpecialization.coordinateDirection n (places i) k)) ∘ labeled d n places := by
    funext y
    exact labeled_first d n places f hf i k y
  rw [hfun]
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y
      (KPContFlatCuspCasimirSpecialization.coordinateDirection n (places i) k))
      (labeled d n places x) := by fun_prop
  have hh := (hd.hasFDerivAt.comp x (labeled d n places).hasFDerivAt).fderiv
  change fderiv ℝ _ x _ = _
  rw [hh, ContinuousLinearMap.comp_apply]
  exact congrArg _ (labeled_vector d n places i k)

theorem bridge_equiv (d n : ℕ) (places : Fin d ≃ Fin n)
    (f : KPArch.Space n → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : HyperbolicChart.Space d) :
    KPContActualSphericalFlatStage.localLaplacian n f
        (fun k => CotangentLogCoframe.A d x (places.symm k)) =
      HyperbolicChart.laplacian d
        (fun y => f (fun k => CotangentLogCoframe.A d y (places.symm k))) x := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hm : (fun y => (fun k => CotangentLogCoframe.A d y (places.symm k))) =
      labeled d n places := by
    funext y k
    exact (labeled_apply d n places y k).symm
  rw [show (fun k => CotangentLogCoframe.A d x (places.symm k)) = labeled d n places x by
    exact congrFun hm x]
  conv_rhs => rw [show (fun y => f (fun k => CotangentLogCoframe.A d y (places.symm k))) =
      f ∘ labeled d n places by rw [← hm]; rfl]
  change KPContFlatCuspCasimirSpecialization.Δloc n f (labeled d n places x) =
    HyperbolicChart.laplacian d (f ∘ labeled d n places) x
  rw [KPContFlatCuspCasimirSpecialization.Δloc_coordinate_expression n f hf2,
    HyperbolicChart.laplacian]
  rw [← Equiv.sum_comp places]
  apply Finset.sum_congr rfl
  intro i _
  rw [labeled_first d n places f hf2 i 2 x,
    labeled_second d n places f hf2 i 2 x,
    labeled_second d n places f hf2 i 0 x,
    labeled_second d n places f hf2 i 1 x]
  have hheight : ((KPArch.height (labeled d n places x (places i)) ^ 2 : ℝ) : ℂ) =
      (Real.exp (2 * x (i,2)) : ℂ) := by
    simp only [labeled_apply, Equiv.symm_apply_apply, CotangentLogCoframe.A_apply, KPArch.height]
    congr 1
    rw [show (2 : ℝ) * x (i,2) = x (i,2) + x (i,2) by ring, Real.exp_add, pow_two]
  rw [hheight]
  simp only [smul_eq_mul]

end DedekindZetaZeroFree.KPContArchLaplacianCoordinateBridge

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.Cusps.CompactKernelRepresentatives
section






noncomputable section
open scoped Classical NumberField
open Topology

namespace DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

theorem compact_kernel_representatives
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U) :
    ∃ B : Set (KPCuspCharts.Horizontal F), IsCompact B ∧
      ∀ z : KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a,
        ∃ x ∈ B, (QuotientAddGroup.mk x :
          KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a) = z := by
  let T := KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  have hrep : ∀ z : T, ∃ x : KPCuspCharts.Horizontal F, (QuotientAddGroup.mk x : T) = z :=
    fun z => Quotient.exists_rep z
  choose x hx using hrep
  choose B hB hBn using fun z : T => exists_compact_mem_nhds (x z)
  have hn : ∀ z : T, (QuotientAddGroup.mk : KPCuspCharts.Horizontal F → T) '' B z ∈ 𝓝 z := by
    intro z
    have hh : (QuotientAddGroup.mk : KPCuspCharts.Horizontal F → T) '' B z ∈
        𝓝 (QuotientAddGroup.mk (x z) : T) :=
      QuotientAddGroup.isOpenMap_coe.image_mem_nhds (hBn z)
    simpa only [hx z] using hh
  obtain ⟨J, hJ⟩ := finite_cover_nhds hn
  refine ⟨⋃ z ∈ J, B z, ?_, ?_⟩
  · exact J.finite_toSet.isCompact_biUnion (fun z _ => hB z)
  · intro z
    have hz : z ∈ ⋃ y ∈ J, (QuotientAddGroup.mk : KPCuspCharts.Horizontal F → T) '' B y := by
      rw [hJ]; trivial
    simp only [Set.mem_iUnion] at hz
    obtain ⟨y, hy, v, hv, he⟩ := hz
    exact ⟨v, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hv⟩⟩, he⟩

end DedekindZetaZeroFree.KPContinuation.ChamberModerateGrowth

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.HermitianPairings.CompactScalarTransport
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContActualPartitionTransport
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
open KPContSectorSmoothFramesSupport KPContActualCotangentCountableShrinking
open KPContActualSectorSmoothTestModules KPContActualCotangentPieceHilbertSum

open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra

 theorem unit_product (u : Circle) (z w : ℂ) :
    (u : ℂ) * z * star ((u : ℂ) * w) = z * star w := by
  have hu : (u : ℂ) * star (u : ℂ) = 1 := by
    simpa [Complex.mul_conj] using u.normSq_coe
  rw [star_mul]
  calc _ = ((u : ℂ) * star (u : ℂ)) * (z * star w) := by ring
       _ = _ := by rw [hu, one_mul]

 def componentPair {V : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (s t : Sections F ζ hζ V R P H) (i : Fin (H.atlas V).componentCount) :
    KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ V ((H.atlas V).representative i)) → ℂ :=
  Quotient.lift (fun x => (s i).val x * star ((t i).val x)) (by
    intro x y hxy
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy)
    rw [← hγ]
    change (s i).val ((γ : KPCuspArithmetic.PGL2 F) • y) *
      star ((t i).val ((γ : KPCuspArithmetic.PGL2 F) • y)) = _
    rw [(s i).property.2 γ y, (t i).property.2 γ y]
    rw [← chi_coe F ζ hζ]
    exact unit_product _ _ _)

 def basePair {V : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (s t : Sections F ζ hζ V R P H) : KPMsFixedHaarDisintegration.Spherical F ζ hζ V → ℂ :=
  fun b => let p := (H.atlas V).components.symm b; componentPair s t p.1 p.2

private theorem basePair_component {V : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (s t : Sections F ζ hζ V R P H) (i : Fin (H.atlas V).componentCount)
    (x : SymmetricSpace F) :
    basePair s t ((H.atlas V).components ⟨i, Quotient.mk _ x⟩) =
      (s i).val x * star ((t i).val x) := by
  simp only [basePair, componentPair]
  rw [Homeomorph.symm_apply_apply, Quotient.lift_mk]

private theorem basePair_continuous {V : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (s t : Sections F ζ hζ V R P H)
    (hs : ∀ i, Continuous (s i).val) (ht : ∀ i, Continuous (t i).val) :
    Continuous (basePair s t) := by
  have hc : Continuous (fun p : Σ i, KPCuspSiegel.OrbitQuotient F
      (KPCuspGenuineMonodromy.Component F ζ hζ V ((H.atlas V).representative i)) =>
      componentPair s t p.1 p.2) := by
    apply continuous_sigma
    intro i
    apply continuous_coinduced_dom.mpr
    change Continuous (fun x => (s i).val x * star ((t i).val x))
    exact (hs i).mul (ht i).star
  exact hc.comp (H.atlas V).components.symm.continuous

private theorem basePair_pullback {V : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (s t : Sections F ζ hζ V R P H) (v : CoveredSpherical F ζ hζ V) :
    basePair s t (q F ζ hζ V v) =
      ((S F ζ hζ V R P H).symm s).val v *
      star (((S F ζ hζ V R P H).symm t).val v) := by
  obtain ⟨⟨i, w⟩, rfl⟩ :=
    (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ V R P H).surjective v
  refine Quotient.inductionOn w ?_
  rintro ⟨m, x⟩
  refine Quotient.inductionOn m ?_
  intro ε
  rw [KPContSectorPhaseComponentCharts.componentHomeomorph_forget]
  change basePair s t ((H.atlas V).components ⟨i, Quotient.mk _ x⟩) = _
  rw [basePair_component, phase_component_restriction, phase_component_restriction]
  simp only [LinearEquiv.apply_symm_apply, phaseCoefficient_class]
  exact (unit_product _ _ _).symm

private theorem basePair_zero {V : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (s t : Sections F ζ hζ V R P H)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ V))
    (hT : ∀ j z, KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex V (H.atlas V) j z ∉ K →
      (t j).val z = 0) (b : KPFiniteCuspAtlas.rawXU F ζ hζ V) (hb : b ∉ K) :
    basePair s t b = 0 := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (H.atlas V).components.surjective b
  refine Quotient.inductionOn x (fun z hb => ?_) hb
  rw [basePair_component, hT i z, star_zero, mul_zero]
  simpa only [KPCuspCutoffGraph.basePoint, KPCuspSiegel.projection,
    (H.atlas V).components_formula] using hb

private theorem basePair_chart {V : KPMsFixedHaarDisintegration.Level F ζ hζ}
    (s t : Sections F ζ hζ V R P H) (a : ShrunkChart F ζ hζ V R P H) (y : a.domain) :
    basePair s t (a.toBase y) = sectionFields s a (coordinates a y) *
      star (sectionFields t a (coordinates a y)) := by
  have hf : a.toBase y = (H.atlas V).components ⟨a.component, Quotient.mk _ y.val⟩ :=
    ((H.atlas V).components_formula _ _).symm
  rw [hf, basePair_component]
  have hi : KPContCotangentActualOverlap.labeledA
      (KPContCotangentActualOverlap.placeEquiv F ζ hζ)
      (KPContCotangentActualOverlap.labeledAInv
        (KPContCotangentActualOverlap.placeEquiv F ζ hζ) y.val) = y.val := by
    funext k
    simp [KPContCotangentActualOverlap.labeledA,
      KPContCotangentActualOverlap.labeledAInv]
  simp [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
    KPContCotangentActualGenuineTwistIsotropy.isotropyChart, coordinates, hi,
    KPContCotangentActualOverlap.ChartKind.representative]

theorem compact_original_scalar_chart_transport
    (V : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (s t : Sections F ζ hζ V R P H)
    (hs : ∀ i, Continuous (s i).val) (ht : ∀ i, Continuous (t i).val)
    (a : ShrunkChart F ζ hζ V R P H)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ V)) (hK : IsCompact K)
    (hKa : K ⊆ a.baseDomain)
    (hT : ∀ j z, KPCuspCutoffGraph.basePoint F ζ hζ H.totallyComplex V (H.atlas V) j z ∉ K →
      (t j).val z = 0) :
    Integrable (fun x => ((KPContSectorScalarLineAlgebra.S F ζ hζ V R P H).symm s).val x *
      star (((KPContSectorScalarLineAlgebra.S F ζ hζ V R P H).symm t).val x))
      (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R V) ∧
    ((∫ x, ((KPContSectorScalarLineAlgebra.S F ζ hζ V R P H).symm s).val x *
      star (((KPContSectorScalarLineAlgebra.S F ζ hζ V R P H).symm t).val x)
      ∂KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R V) =
      ∫ y, sectionFields s a (coordinates a y) *
        star (sectionFields t a (coordinates a y)) ∂a.liftedMeasure) := by
  let μ := KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R V
  let ν := KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P V
  have ha := every_shrunkChart_properties F ζ hζ V R P H a
  have hc := basePair_continuous s t hs ht
  have hzero := basePair_zero s t K hT
  have hcomp : HasCompactSupport (basePair s t) := HasCompactSupport.intro hK hzero
  letI := KPContSectorFixedMeasureLocalFiniteness.sphericalMeasure_finiteOnCompacts F ζ hζ R P V
  have hi : Integrable (basePair s t) ν := hc.integrable_of_hasCompactSupport hcomp
  have hq := (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ V).measurable
  have hmap : Measure.map (q F ζ hζ V) μ = ν :=
    KPContSectorFixedPushforwardSupport.map_q_coveredMeasure F ζ hζ R P V
  have hip : Integrable (basePair s t ∘ q F ζ hζ V) μ := by
    exact (hmap.symm ▸ hi).comp_measurable hq
  have hcov : (fun x => ((S F ζ hζ V R P H).symm s).val x *
      star (((S F ζ hζ V R P H).symm t).val x)) = basePair s t ∘ q F ζ hζ V := by
    funext x
    exact (basePair_pullback s t x).symm
  rw [hcov]
  refine ⟨hip, ?_⟩
  calc
    (∫ x, (basePair s t ∘ q F ζ hζ V) x ∂μ) = ∫ b, basePair s t b ∂ν := by
      rw [← hmap]
      exact (integral_map hq.aemeasurable hc.aestronglyMeasurable).symm
    _ = ∫ b in a.baseDomain, basePair s t b ∂ν := by
      rw [← setIntegral_univ]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ _)
      intro b hb
      exact hzero b (fun h => hb.2 (hKa h))
    _ = ∫ y, basePair s t (a.toBase y) ∂a.liftedMeasure := by
      rw [← ha.exact_pushforward]
      exact integral_map ha.measurable.aemeasurable
        hc.aestronglyMeasurable
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (basePair_chart s t a))

end DedekindZetaZeroFree.KPContActualPartitionTransport

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.LineSections.ChartRestrictionDensity
section









noncomputable section
open scoped Classical NumberField ENNReal
attribute [-instance] DedekindZetaZeroFree.CoreChartLocalizers.instMeasurableSpaceX
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChartRestrictionDensity

open KPContSectorCoveredQuotientVocabulary KPContSectorPhaseComponentCharts
open KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry KPContSectorScalarLineAlgebra
open KPContLocalNorm

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

def coordinates : Space (KPCuspLogShape.dimension F * 3) ≃ₜ SymmetricSpace F :=
  KPArchRealCoordinates.coordinates (KPCuspLogShape.dimension F)

def density (p : Space (KPCuspLogShape.dimension F * 3)) : ℝ :=
  KPArchRealCoordinates.density (KPCuspLogShape.dimension F) p

theorem coordinate_volume : Measure.map (coordinates F) volume =
    (volume : Measure (SymmetricSpace F)) := by
  exact KPArchRealCoordinates.coordinate_volume (KPCuspLogShape.dimension F)

theorem density_smooth : ContDiff ℝ (⊤ : ℕ∞) (density F) := by
  exact KPArchRealCoordinates.density_smooth (KPCuspLogShape.dimension F)

theorem density_positive (p : Space (KPCuspLogShape.dimension F * 3)) :
    0 < density F p := by
  exact KPArchRealCoordinates.density_positive (KPCuspLogShape.dimension F) p

theorem density_bounds (A : LocalBall (KPCuspLogShape.dimension F * 3)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ p ∈ KPContLocalCubeEmbedding.closedCarrier A,
      a ≤ density F p ∧ density F p ≤ b := by
  have hK : IsCompact (KPContLocalCubeEmbedding.closedCarrier A) :=
    isCompact_closedBall A.center A.radius
  have hne : (KPContLocalCubeEmbedding.closedCarrier A).Nonempty :=
    ⟨A.center, Metric.mem_closedBall_self A.radius_pos.le⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne (density_smooth F).continuous.continuousOn
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne (density_smooth F).continuous.continuousOn
  exact ⟨density F p, density F q, density_positive F p, fun z hz => ⟨hmin hz, hmax hz⟩⟩

theorem metric_volume : Measure.map (coordinates F)
    (volume.withDensity (fun p => ENNReal.ofReal (density F p))) =
      KPArch.hyperbolicVolume (KPCuspLogShape.dimension F) := by
  exact KPArchRealCoordinates.metric_volume (KPCuspLogShape.dimension F)

def chartDomain (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : Set (Space (KPCuspLogShape.dimension F * 3)) :=
  coordinates F ⁻¹' O.neighborhood

def basePoint (i : Fin (H.atlas U).componentCount)
    (p : Space (KPCuspLogShape.dimension F * 3)) : KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  (H.atlas U).components ⟨i, Quotient.mk _ (coordinates F p)⟩

def isotropyOrder (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F) : ℕ :=
  Nat.card (MulAction.stabilizer (Component F ζ hζ U R P H i) x)

def chartMeasure (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) : Measure (Space (KPCuspLogShape.dimension F * 3)) :=
  ((H.disintegration U).componentWeight i /
    (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)) •
      ((volume.restrict (chartDomain F ζ hζ U R P H i x O)).withDensity
        (fun p => ENNReal.ofReal (density F p)))

theorem isotropyOrder_pos (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :
    0 < isotropyOrder F ζ hζ U R P H i x := by
  letI := chart_stabilizer_finite F ζ hζ U R P H i x O
  exact Nat.card_pos

theorem null_sets (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    (chartMeasure F ζ hζ U R P H i x O).restrict A.carrier ≪ volume.restrict A.carrier ∧
    volume.restrict A.carrier ≪ (chartMeasure F ζ hζ U R P H i x O).restrict A.carrier := by
  have hAD : A.carrier ⊆ chartDomain F ζ hζ U R P H i x O :=
    (Metric.ball_subset_closedBall).trans hA
  have hAmeas : MeasurableSet A.carrier := Metric.isOpen_ball.measurableSet
  have heq : (chartMeasure F ζ hζ U R P H i x O).restrict A.carrier =
      ((H.disintegration U).componentWeight i /
        (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)) •
        ((volume.restrict A.carrier).withDensity (fun p => ENNReal.ofReal (density F p))) := by
    rw [chartMeasure, Measure.restrict_smul, restrict_withDensity hAmeas,
      Measure.restrict_restrict_of_subset hAD]
  have hw : AEMeasurable (fun p => ENNReal.ofReal (density F p)) (volume.restrict A.carrier) :=
    (ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable).aemeasurable
  have hn : ∀ᵐ p ∂volume.restrict A.carrier, ENNReal.ofReal (density F p) ≠ 0 :=
    Filter.Eventually.of_forall fun p => ne_of_gt (ENNReal.ofReal_pos.mpr (density_positive F p))
  have hc : ((H.disintegration U).componentWeight i /
      (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)) ≠ 0 := by
    apply ENNReal.div_ne_zero.mpr
    constructor
    · exact ne_of_gt ((H.disintegration U).positive_componentWeight i)
    · exact ENNReal.natCast_ne_top _
  rw [heq]
  exact ⟨Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _),
    (withDensity_absolutelyContinuous' hw hn).trans (Measure.absolutelyContinuous_smul hc)⟩

def frameCoefficient (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (p : Space (KPCuspLogShape.dimension F * 3)) : ℂ :=
  (liftFrame F ζ hζ U (coordinates F p)
    (phaseCoefficient F ζ hζ U R P H (S F ζ hζ U R P H f) i m
      (coordinates F p)) : ℂ)

theorem covered_coefficient (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : p ∈ chartDomain F ζ hζ U R P H i x O) :
    frameCoefficient F ζ hζ U R P H f i m p =
      f.val (coveredChart F ζ hζ U R P H i x O
        (Quotient.mk _ (m, (⟨coordinates F p, hp⟩ : O.neighborhood)))).val := by
  exact (orbifold_restriction_commutes F ζ hζ U R P H f i x O m
      ⟨coordinates F p, hp⟩).symm

theorem frameCoefficient_class (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (ε : rootsOfUnity 3 F)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    frameCoefficient F ζ hζ U R P H f i (phaseClass F ζ hζ U ε) p =
      (chi F ζ hζ ε : ℂ) * (S F ζ hζ U R P H f i).val (coordinates F p) := by
  exact phaseCoefficient_class F ζ hζ U R P H (S F ζ hζ U R P H f) i ε (coordinates F p)

def overlapCoordinate (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i)
    (p : Space (KPCuspLogShape.dimension F * 3)) : Space (KPCuspLogShape.dimension F * 3) :=
  (coordinates F).symm ((γ : KPCuspArithmetic.PGL2 F) • coordinates F p)

def overlapTransition (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) (ε : rootsOfUnity 3 F) : Circle :=
  chi F ζ hζ ε * chi F ζ hζ (((H.atlas U).line i).rho γ)⁻¹

theorem transition_unitary (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) (ε : rootsOfUnity 3 F) :
    ‖(overlapTransition F ζ hζ U R P H i γ ε : ℂ)‖ = 1 :=
  Circle.norm_coe _

theorem frameCoefficient_overlap (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (m m' : PhaseSheets F ζ hζ U)
    (ε : rootsOfUnity 3 F) (γ : Component F ζ hζ U R P H i)
    (hm : m = phaseClass F ζ hζ U ε * m')
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    frameCoefficient F ζ hζ U R P H f i m p =
      (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
        frameCoefficient F ζ hζ U R P H f i m'
          (overlapCoordinate F ζ hζ U R P H i γ p) := by
  obtain ⟨η, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m'
  change m = phaseClass F ζ hζ U ε * phaseClass F ζ hζ U η at hm
  change frameCoefficient F ζ hζ U R P H f i m p =
    (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
      frameCoefficient F ζ hζ U R P H f i (phaseClass F ζ hζ U η)
        (overlapCoordinate F ζ hζ U R P H i γ p)
  rw [hm, ← map_mul, frameCoefficient_class, frameCoefficient_class]
  have hs := (S F ζ hζ U R P H f i).property.2 γ (coordinates F p)
  change (S F ζ hζ U R P H f i).val ((γ : KPCuspArithmetic.PGL2 F) • coordinates F p) =
    (chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ) *
      (S F ζ hζ U R P H f i).val (coordinates F p) at hs
  simp only [overlapCoordinate, Homeomorph.apply_symm_apply]
  rw [hs]
  simp only [overlapTransition, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv]
  have hn : (chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ) ≠ 0 :=
    Circle.coe_ne_zero _
  field_simp

theorem overlapCoordinate_quasiMeasurePreserving (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) :
    MeasureTheory.QuasiMeasurePreserving (overlapCoordinate F ζ hζ U R P H i γ) volume volume := by
  let ν : Measure (Space (KPCuspLogShape.dimension F * 3)) :=
    volume.withDensity (fun p => ENNReal.ofReal (density F p))
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  have hc : MeasurePreserving (coordinates F) ν μ :=
    ⟨(coordinates F).continuous.measurable, metric_volume F⟩
  have hs : MeasurePreserving (coordinates F).symm μ ν :=
    hc.symm (coordinates F).toMeasurableEquiv
  have hg := KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F
    (γ : KPCuspArithmetic.PGL2 F)
  have hτ : MeasureTheory.QuasiMeasurePreserving (overlapCoordinate F ζ hζ U R P H i γ) ν ν :=
    (hs.quasiMeasurePreserving.comp hg.quasiMeasurePreserving).comp hc.quasiMeasurePreserving
  have hvν : volume ≪ ν :=
    withDensity_absolutelyContinuous'
      ((ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable).aemeasurable)
      (Filter.Eventually.of_forall fun p => ne_of_gt
        (ENNReal.ofReal_pos.mpr (density_positive F p)))
  exact (hτ.mono_left hvν).mono_right (withDensity_absolutelyContinuous _ _)

open scoped Pointwise in

theorem quotient_measure (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) :
    Measure.map (basePoint F ζ hζ U R P H i) (chartMeasure F ζ hζ U R P H i x O) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        (baseChartImage F ζ hζ U R P H i x O) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := F)
  letI : Countable (Matrix (Fin 2) (Fin 2) F) := by
    change Countable (Fin 2 → Fin 2 → F); infer_instance
  letI : Countable (Matrix.GeneralLinearGroup (Fin 2) F) :=
    Function.Injective.countable Units.val_injective
  letI : Countable (KPCuspArithmetic.PGL2 F) :=
    Function.Surjective.countable Matrix.ProjGenLinGroup.mk_surjective
  let Γ := Component F ζ hζ U R P H i
  let μ := KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  let π := KPCuspSiegel.projection F Γ
  let j := KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative i)
  let T := MulAction.stabilizer Γ x
  letI : Finite T := chart_stabilizer_finite F ζ hζ U R P H i x O
  letI : Fintype T := Fintype.ofFinite T
  letI : MeasurableConstSMul Γ (SymmetricSpace F) :=
    ⟨fun g => (KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val).measurable⟩
  letI : SMulInvariantMeasure Γ (SymmetricSpace F) μ := by
    constructor; intro g s hs
    have hp := KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F g.val
    change (KPArch.hyperbolicVolume _) ((fun z => g.val • z) ⁻¹' s) = _
    rw [← Measure.map_apply hp.measurable hs, hp.map_eq]
  have hΓ (g : Γ) : complexProjectiveEmbedding F g.val ∈ ArchComponent F ζ hζ U R P H i :=
    Subgroup.mem_map.mpr ⟨g.val, g.property, rfl⟩
  have hinv (g : T) : (g.val : Γ) • O.neighborhood = O.neighborhood := by
    let a : ArchComponent F ζ hζ U R P H i := ⟨complexProjectiveEmbedding F g.val.val, hΓ g.val⟩
    have ha : a ∈ MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x := by
      change complexProjectiveEmbedding F g.val.val • x = x
      rw [complexProjectiveEmbedding_smul]
      exact g.property
    have ho := O.invariant ⟨a,ha⟩
    change (fun z => complexProjectiveEmbedding F g.val.val • z) '' O.neighborhood = O.neighborhood at ho
    simp only [complexProjectiveEmbedding_smul] at ho
    change (fun z => g.val.val • z) '' O.neighborhood = O.neighborhood
    exact ho
  have hsep (g : Γ) (z : SymmetricSpace F) (hz : z ∈ O.neighborhood)
      (hgz : g • z ∈ O.neighborhood) : g ∈ T := by
    let a : ArchComponent F ζ hζ U R P H i := ⟨complexProjectiveEmbedding F g.val, hΓ g⟩
    have ha : a ∈ MulAction.stabilizer (ArchComponent F ζ hζ U R P H i) x := by
      apply O.separated a
      refine ⟨g • z, ⟨z,hz,?_⟩,hgz⟩
      exact complexProjectiveEmbedding_smul F g.val z
    change complexProjectiveEmbedding F g.val • x = x at ha
    change g.val • x = x
    rwa [complexProjectiveEmbedding_smul] at ha
  have hlocal := CoreChartLocalizers.CutoffConstruction.finite_isotropy_quotient_measure
    μ T ((H.atlas U).cuspAtlas i).fundamentalDomain O.neighborhood
    ((H.atlas U).cuspAtlas i).measurable_fundamentalDomain O.isOpen.measurableSet
    ((H.atlas U).cuspAtlas i).isFundamentalDomain hinv hsep
  have hj : Topology.IsOpenEmbedding j := by
    have he : j = (H.atlas U).components ∘ Sigma.mk i := by
      funext z; exact ((H.atlas U).components_formula i z).symm
    rw [he]
    exact (H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
  letI : OpensMeasurableSpace (KPCuspSiegel.OrbitQuotient F Γ) := ⟨by
    exact MeasurableSpace.generateFrom_le (fun s hs =>
      measurableSet_quotient.mpr ((hs.preimage (show Continuous π from continuous_quotient_mk')).measurableSet))⟩
  letI : BorelSpace (KPFiniteCuspAtlas.rawXU F ζ hζ U) := ⟨rfl⟩
  have hjm : Measurable j := hj.continuous.measurable
  have hπm : Measurable π := measurable_quotient_mk''
  have hb : basePoint F ζ hζ U R P H i = j ∘ π ∘ coordinates F := by
    funext p
    exact (H.atlas U).components_formula i _
  have hcoord : Measure.map (coordinates F)
      ((volume.restrict (chartDomain F ζ hζ U R P H i x O)).withDensity
        (fun p => ENNReal.ofReal (density F p))) = μ.restrict O.neighborhood := by
    unfold chartDomain
    rw [← restrict_withDensity ((coordinates F).continuous.measurable O.isOpen.measurableSet)]
    rw [← Measure.restrict_map (coordinates F).continuous.measurable O.isOpen.measurableSet,
      metric_volume]
  have hcomp := hjm.comp (hπm.comp (coordinates F).continuous.measurable)
  rw [chartMeasure, hb, Measure.map_smul _ hcomp.aemeasurable,
    ← Function.comp_assoc, ← Measure.map_map (hjm.comp hπm) (coordinates F).continuous.measurable,
    hcoord, ← Measure.map_map hjm hπm]
  have hc : ((H.disintegration U).componentWeight i /
      (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)) =
      (H.disintegration U).componentWeight i * (Fintype.card T : ℝ≥0∞)⁻¹ := by
    rw [div_eq_mul_inv]
    congr 2
    exact_mod_cast (Nat.card_eq_fintype_card (α := T))
  rw [hc, ← smul_smul, ← Measure.map_smul _ hjm.aemeasurable,
    ← Measure.map_smul _ hπm.aemeasurable]
  change (H.disintegration U).componentWeight i • Measure.map j
    (Measure.map π ((Fintype.card T : ℝ≥0∞)⁻¹ • μ.restrict O.neighborhood)) = _
  change Measure.map π ((Fintype.card T : ℝ≥0∞)⁻¹ • μ.restrict O.neighborhood) =
    (KPFiniteCuspAtlas.quotientVolume F Γ ((H.atlas U).cuspAtlas i).fundamentalDomain).restrict
      (π '' O.neighborhood) at hlocal
  rw [hlocal]
  have hB : baseChartImage F ζ hζ U R P H i x O = j '' (π '' O.neighborhood) := by
    unfold baseChartImage
    congr 1
    funext z
    exact (H.atlas U).components_formula i z
  have hBopen : IsOpen (baseChartImage F ζ hζ U R P H i x O) :=
    baseChartImage_isOpen F ζ hζ U R P H i x O
  have hpre : j ⁻¹' baseChartImage F ζ hζ U R P H i x O = π '' O.neighborhood := by
    rw [hB, Set.preimage_image_eq _ hj.injective]
  rw [← Measure.map_smul _ hjm.aemeasurable, ← Measure.restrict_smul]
  rw [← hpre, ← Measure.restrict_map hjm hBopen.measurableSet,
    Measure.map_smul _ hjm.aemeasurable]
  have hsub : baseChartImage F ζ hζ U R P H i x O ⊆ Set.range j := by
    rw [hB]; exact Set.image_subset_range _ _
  rw [← (H.disintegration U).component_measure i,
    Measure.restrict_restrict_of_subset hsub]

structure DensityIdentities : Prop where
  coordinate_volume : Measure.map (coordinates F) volume =
    (volume : Measure (SymmetricSpace F))
  density_smooth : ContDiff ℝ (⊤ : ℕ∞) (density F)
  density_positive : ∀ p, 0 < density F p
  metric_volume : Measure.map (coordinates F)
    (volume.withDensity (fun p => ENNReal.ofReal (density F p))) =
      KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)
  isotropy_positive : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (_O : OrbifoldChart F ζ hζ U R P H i x),
    0 < isotropyOrder F ζ hζ U R P H i x

  quotient_measure : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x),
    Measure.map (basePoint F ζ hζ U R P H i) (chartMeasure F ζ hζ U R P H i x O) =
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U).restrict
        (baseChartImage F ζ hζ U R P H i x O)
  local_integral : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    (g : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0∞), Measurable g →
    (∫⁻ b in baseChartImage F ζ hζ U R P H i x O, g b
      ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) =
    ((H.disintegration U).componentWeight i /
      (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)) *
    ∫⁻ p in chartDomain F ζ hζ U R P H i x O,
      g (basePoint F ζ hζ U R P H i p) * ENNReal.ofReal (density F p)
  density_bounds : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    (A : LocalBall (KPCuspLogShape.dimension F * 3)),
    KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O →
    ∃ a b : ℝ, 0 < a ∧ ∀ p ∈ KPContLocalCubeEmbedding.closedCarrier A,
      a ≤ density F p ∧ density F p ≤ b

  null_sets : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    (A : LocalBall (KPCuspLogShape.dimension F * 3)),
    KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O →
    (chartMeasure F ζ hζ U R P H i x O).restrict A.carrier ≪ volume.restrict A.carrier ∧
    volume.restrict A.carrier ≪ (chartMeasure F ζ hζ U R P H i x O).restrict A.carrier

theorem densityIdentities : DensityIdentities F ζ hζ U R P H := by
  refine ⟨coordinate_volume F, density_smooth F, density_positive F, metric_volume F,
    isotropyOrder_pos F ζ hζ U R P H, quotient_measure F ζ hζ U R P H, ?_,
    fun _ _ _ A _ => density_bounds F A, null_sets F ζ hζ U R P H⟩
  intro i x O g hg
  have hb : Measurable (basePoint F ζ hζ U R P H i) := by
    have he : basePoint F ζ hζ U R P H i =
      fun p => Quotient.mk _ (coordinates F p, (H.atlas U).representative i) := by
      funext p
      exact (H.atlas U).components_formula i _
    rw [he]
    exact (continuous_quotient_mk'.comp
      ((coordinates F).continuous.prodMk continuous_const)).measurable
  rw [← quotient_measure F ζ hζ U R P H i x O, lintegral_map hg hb,
    chartMeasure, lintegral_smul_measure]
  congr 1
  rw [lintegral_withDensity_eq_lintegral_mul]
  · simp only [Pi.mul_apply, mul_comm]
  · exact (ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable)
  · exact hg.comp hb

theorem basePoint_measurable (i : Fin (H.atlas U).componentCount) :
    Measurable (basePoint F ζ hζ U R P H i) := by
  have he : basePoint F ζ hζ U R P H i =
      fun p => Quotient.mk _ (coordinates F p, (H.atlas U).representative i) := by
    funext p; exact (H.atlas U).components_formula i _
  rw [he]
  exact (continuous_quotient_mk'.comp
    ((coordinates F).continuous.prodMk continuous_const)).measurable

theorem frameCoefficient_measurable (f : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U) :
    Measurable (frameCoefficient F ζ hζ U R P H f.val i m) := by
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  change Measurable (frameCoefficient F ζ hζ U R P H f.val i (phaseClass F ζ hζ U ε))
  have he : frameCoefficient F ζ hζ U R P H f.val i (phaseClass F ζ hζ U ε) =
    fun p => (chi F ζ hζ ε : ℂ) *
      f.val.val (Quotient.mk (coveredRelation F ζ hζ U) (coordinates F p, (H.atlas U).representative i)) := by
    funext p; rw [frameCoefficient_class, S_apply]
  rw [he]
  apply Measurable.const_mul
  apply f.property.1.comp
  exact (continuous_quotient_mk'.comp
    ((coordinates F).continuous.prodMk continuous_const)).measurable

theorem frameCoefficient_norm_sq (f : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    ENNReal.ofReal (‖frameCoefficient F ζ hζ U R P H f.val i m p‖ ^ 2) =
      KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H f.val
        (basePoint F ζ hζ U R P H i p) := by
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  change ENNReal.ofReal (‖frameCoefficient F ζ hζ U R P H f.val i (phaseClass F ζ hζ U ε) p‖ ^ 2) = _
  rw [frameCoefficient_class, norm_mul, Circle.norm_coe, one_mul]
  exact (kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H f.val f.property.1).component i _ |>.symm

theorem frameCoefficient_weighted_memLp (f : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U) :
    MemLp (frameCoefficient F ζ hζ U R P H f.val i m) 2 (chartMeasure F ζ hζ U R P H i x O) := by
  have hf := frameCoefficient_measurable F ζ hζ U R P H f i m
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  have he : (fun p => ‖frameCoefficient F ζ hζ U R P H f.val i m p‖ₑ ^ (2 : ℝ≥0∞).toReal) =
    fun p => KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H f.val
      (basePoint F ζ hζ U R P H i p) := by
    funext p
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact frameCoefficient_norm_sq F ζ hζ U R P H f i m p
  rw [he, ← lintegral_map
    (kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H f.val f.property.1).borel
    (basePoint_measurable F ζ hζ U R P H i), quotient_measure]
  have ht := (borelS F ζ hζ U R P H f).property.2
  change (∫⁻ b, KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H f.val b
    ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) < ⊤ at ht
  apply lt_of_le_of_lt _ ht
  exact MeasureTheory.lintegral_mono' Measure.restrict_le_self le_rfl

theorem ball_measure_domination (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ volume.restrict A.carrier ≤
      c • (chartMeasure F ζ hζ U R P H i x O).restrict A.carrier := by
  obtain ⟨a,b,ha,hab⟩ := density_bounds F A
  let k := (H.disintegration U).componentWeight i /
    (isotropyOrder F ζ hζ U R P H i x : ℝ≥0∞)
  have hk0 : k ≠ 0 := ENNReal.div_ne_zero.mpr
    ⟨ne_of_gt ((H.disintegration U).positive_componentWeight i), ENNReal.natCast_ne_top _⟩
  have hktop : k ≠ ⊤ := ENNReal.div_ne_top
    ((H.disintegration U).finite_componentWeight i).ne
    (by exact_mod_cast (isotropyOrder_pos F ζ hζ U R P H i x O).ne')
  have hAD : A.carrier ⊆ chartDomain F ζ hζ U R P H i x O := Metric.ball_subset_closedBall.trans hA
  have hAmeas : MeasurableSet A.carrier := Metric.isOpen_ball.measurableSet
  have heq : (chartMeasure F ζ hζ U R P H i x O).restrict A.carrier =
      k • (volume.restrict A.carrier).withDensity (fun p => ENNReal.ofReal (density F p)) := by
    rw [chartMeasure, Measure.restrict_smul, restrict_withDensity hAmeas,
      Measure.restrict_restrict_of_subset hAD]
  have hlow : (ENNReal.ofReal a) • volume.restrict A.carrier ≤
      (volume.restrict A.carrier).withDensity (fun p => ENNReal.ofReal (density F p)) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hAmeas] with p hp
    exact ENNReal.ofReal_le_ofReal (hab p (Metric.ball_subset_closedBall hp)).1
  have ha0 : ENNReal.ofReal a ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  refine ⟨(ENNReal.ofReal a)⁻¹ * k⁻¹, ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr ha0) (ENNReal.inv_ne_top.mpr hk0), ?_⟩
  rw [heq, ← smul_smul, smul_smul k⁻¹ k, ENNReal.inv_mul_cancel hk0 hktop, one_smul]
  calc
    volume.restrict A.carrier = (ENNReal.ofReal a)⁻¹ • (ENNReal.ofReal a) •
        volume.restrict A.carrier := by
      rw [smul_smul, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := smul_le_smul_left (ENNReal.ofReal a)⁻¹ hlow

theorem frameCoefficient_memLp (f : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    MemLp (frameCoefficient F ζ hζ U R P H f.val i m) 2 (volume.restrict A.carrier) := by
  obtain ⟨c,hc,hdom⟩ := ball_measure_domination F ζ hζ U R P H i x O A hA
  exact MemLp.of_measure_le_smul hc hdom
    ((frameCoefficient_weighted_memLp F ζ hζ U R P H f i x O m).restrict A.carrier)

theorem frameCoefficient_ae_eq (f g : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (hfg : scalarEmbedding F ζ hζ U R P H f = scalarEmbedding F ζ hζ U R P H g) :
    frameCoefficient F ζ hζ U R P H f.val i m =ᵐ[volume.restrict A.carrier]
      frameCoefficient F ζ hζ U R P H g.val i m := by
  have hmk : mk F ζ hζ U R P H (borelS F ζ hζ U R P H f) =
      mk F ζ hζ U R P H (borelS F ζ hζ U R P H g) := by
    rw [← sectorLineIsometry_toSector, ← sectorLineIsometry_toSector]
    exact congrArg (sectorLineIsometry F ζ hζ U R P H) hfg
  have hn := (mk_eq_mk_iff F ζ hζ U R P H _ _).mp hmk
  change squaredNorm F ζ hζ U R P H (S F ζ hζ U R P H f.val - S F ζ hζ U R P H g.val) =ᵐ[
    KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U] 0 at hn
  rw [← map_sub] at hn
  have ht : MeasureTheory.QuasiMeasurePreserving (basePoint F ζ hζ U R P H i)
      (chartMeasure F ζ hζ U R P H i x O)
      (KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) := by
    refine ⟨(basePoint_measurable F ζ hζ U R P H i).aemeasurable, ?_⟩
    rw [quotient_measure]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hz := ht.ae hn
  have hzA := hz.filter_mono (Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self (μ := chartMeasure F ζ hζ U R P H i x O) (s := A.carrier))).ae_le
  have hzvol := hzA.filter_mono (null_sets F ζ hζ U R P H i x O A hA).2.ae_le
  have he : ∀ p, squaredNorm F ζ hζ U R P H (S F ζ hζ U R P H (f.val - g.val))
      (basePoint F ζ hζ U R P H i p) =
      ENNReal.ofReal (‖frameCoefficient F ζ hζ U R P H (f-g).val i m p‖ ^ 2) := by
    intro p
    exact (frameCoefficient_norm_sq F ζ hζ U R P H (f-g) i m p).symm
  have hlin : ∀ p, frameCoefficient F ζ hζ U R P H (f-g).val i m p =
      frameCoefficient F ζ hζ U R P H f.val i m p - frameCoefficient F ζ hζ U R P H g.val i m p := by
    obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
    intro p
    change frameCoefficient F ζ hζ U R P H (f-g).val i (phaseClass F ζ hζ U ε) p =
      frameCoefficient F ζ hζ U R P H f.val i (phaseClass F ζ hζ U ε) p -
      frameCoefficient F ζ hζ U R P H g.val i (phaseClass F ζ hζ U ε) p
    rw [frameCoefficient_class, frameCoefficient_class, frameCoefficient_class]
    change (chi F ζ hζ ε : ℂ) * (S F ζ hζ U R P H (f.val-g.val) i).val (coordinates F p) = _
    rw [map_sub]
    change (chi F ζ hζ ε : ℂ) * ((S F ζ hζ U R P H f.val i).val (coordinates F p) -
      (S F ζ hζ U R P H g.val i).val (coordinates F p)) = _
    exact mul_sub _ _ _
  filter_upwards [hzvol] with p hp
  rw [he, hlin] at hp
  have hzero : ‖frameCoefficient F ζ hζ U R P H f.val i m p -
      frameCoefficient F ζ hζ U R P H g.val i m p‖ ^ 2 = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

theorem frameCoefficient_weighted_eLpNorm_le (f : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U) :
    eLpNorm (frameCoefficient F ζ hζ U R P H f.val i m) 2
      (chartMeasure F ζ hζ U R P H i x O) ≤
        ENNReal.ofReal ‖scalarEmbedding F ζ hζ U R P H f‖ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (frameCoefficient_weighted_memLp F ζ hζ U R P H f i x O m).aestronglyMeasurable]
  have he : (fun p => ‖frameCoefficient F ζ hζ U R P H f.val i m p‖ₑ ^ (2 : ℝ≥0∞).toReal) =
      fun p => KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H f.val
        (basePoint F ζ hζ U R P H i p) := by
    funext p
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact frameCoefficient_norm_sq F ζ hζ U R P H f i m p
  rw [he, ← lintegral_map
    (kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H f.val f.property.1).borel
    (basePoint_measurable F ζ hζ U R P H i), quotient_measure]
  have hle : (∫⁻ b in baseChartImage F ζ hζ U R P H i x O,
      KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H f.val b
      ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U) ≤
      normIntegral F ζ hζ U R P H (borelS F ζ hζ U R P H f).val :=
    MeasureTheory.lintegral_mono' Measure.restrict_le_self le_rfl
  have hnorm : normIntegral F ζ hζ U R P H (borelS F ζ hζ U R P H f).val =
      ENNReal.ofReal (‖scalarEmbedding F ζ hζ U R P H f‖ ^ 2) := by
    rw [← ofReal_norm_sq, ← sectorLineIsometry_toSector,
      LinearIsometryEquiv.norm_map]
    rfl
  rw [hnorm] at hle
  have hr := ENNReal.rpow_le_rpow hle (show (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal by norm_num)
  have hroot : ENNReal.ofReal (‖scalarEmbedding F ζ hζ U R P H f‖ ^ 2) ^
      (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal ‖scalarEmbedding F ζ hζ U R P H f‖ := by
    rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg
      (sq_nonneg ‖scalarEmbedding F ζ hζ U R P H f‖) (show (0 : ℝ) ≤ 1/2 by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  rw [hroot] at hr
  exact hr

theorem frameCoefficient_norm_bound (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : BorelL2Scalars F ζ hζ U R,
      ‖(frameCoefficient_memLp F ζ hζ U R P H f i x O m A hA).toLp
        (frameCoefficient F ζ hζ U R P H f.val i m)‖ ≤
          C * ‖scalarEmbedding F ζ hζ U R P H f‖ := by
  obtain ⟨c,hc,hdom⟩ := ball_measure_domination F ζ hζ U R P H i x O A hA
  let d : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞).toReal)
  have hd : d ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hc).ne
  refine ⟨d.toReal + 1, by positivity, ?_⟩
  intro f
  have hle := eLpNorm_le_of_measure_le_smul (f := frameCoefficient F ζ hζ U R P H f.val i m)
    (p := (2 : ℝ≥0∞)) hdom
  have hl : eLpNorm (frameCoefficient F ζ hζ U R P H f.val i m) 2
      (volume.restrict A.carrier) ≤ d * ENNReal.ofReal ‖scalarEmbedding F ζ hζ U R P H f‖ := by
    have hw := (eLpNorm_mono_measure (frameCoefficient F ζ hζ U R P H f.val i m)
      (Measure.restrict_le_self (s := A.carrier))).trans
        (frameCoefficient_weighted_eLpNorm_le F ζ hζ U R P H f i x O m)
    have hdEq : c ^ (1 / (2 : ℝ≥0∞)).toReal = d := by
      dsimp [d]; norm_num
    rw [hdEq] at hle
    exact hle.trans (mul_le_mul_right hw d)
  rw [Lp.norm_toLp]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hd ENNReal.ofReal_ne_top) hl
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at ht
  nlinarith [norm_nonneg (scalarEmbedding F ζ hζ U R P H f)]

theorem scalarEmbedding_surjective : Function.Surjective (scalarEmbedding F ζ hζ U R P H) := by
  intro u
  obtain ⟨g,hg,hgLp,hgU,f,hf,hfLp,havg,hfU,hgen,hiso⟩ :=
    KPContSectorExactBorelRepresentatives.exists_exact_borel_representative F ζ hζ R U u
  let f' : BorelL2Scalars F ζ hζ U R := ⟨⟨f,hgen⟩,hf,hfLp⟩
  refine ⟨f', ?_⟩
  apply Subtype.ext
  rw [scalarEmbedding_coe]
  exact hfU

 def exactRepresentative (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    BorelL2Scalars F ζ hζ U R :=
  Classical.choose (scalarEmbedding_surjective F ζ hζ U R P H u)

 theorem exactRepresentative_spec (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    scalarEmbedding F ζ hζ U R P H (exactRepresentative F ζ hζ U R P H u) = u :=
  Classical.choose_spec (scalarEmbedding_surjective F ζ hζ U R P H u)

def representativeL2 (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (f : BorelL2Scalars F ζ hζ U R) : BallL2 A :=
  (frameCoefficient_memLp F ζ hζ U R P H f i x O m A hA).toLp
    (frameCoefficient F ζ hζ U R P H f.val i m)

 theorem representativeL2_ae (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (f : BorelL2Scalars F ζ hζ U R) :
    representativeL2 F ζ hζ U R P H i x O m A hA f =ᵐ[volume.restrict A.carrier]
      frameCoefficient F ζ hζ U R P H f.val i m :=
  MemLp.coeFn_toLp _

 theorem representativeL2_eq (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (f g : BorelL2Scalars F ζ hζ U R)
    (hfg : scalarEmbedding F ζ hζ U R P H f = scalarEmbedding F ζ hζ U R P H g) :
    representativeL2 F ζ hζ U R P H i x O m A hA f =
      representativeL2 F ζ hζ U R P H i x O m A hA g := by
  apply Lp.ext
  exact (representativeL2_ae F ζ hζ U R P H i x O m A hA f).trans
    ((frameCoefficient_ae_eq F ζ hζ U R P H f g i x O m A hA hfg).trans
      (representativeL2_ae F ζ hζ U R P H i x O m A hA g).symm)

 theorem coefficient_add (f g : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    frameCoefficient F ζ hζ U R P H (f+g).val i m p =
      frameCoefficient F ζ hζ U R P H f.val i m p + frameCoefficient F ζ hζ U R P H g.val i m p := by
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  change frameCoefficient F ζ hζ U R P H (f+g).val i (phaseClass F ζ hζ U ε) p =
    frameCoefficient F ζ hζ U R P H f.val i (phaseClass F ζ hζ U ε) p +
    frameCoefficient F ζ hζ U R P H g.val i (phaseClass F ζ hζ U ε) p
  rw [frameCoefficient_class, frameCoefficient_class, frameCoefficient_class]
  change (chi F ζ hζ ε : ℂ) * (S F ζ hζ U R P H (f.val+g.val) i).val (coordinates F p) = _
  rw [map_add]
  exact mul_add _ _ _

 theorem coefficient_smul (a : ℂ) (f : BorelL2Scalars F ζ hζ U R)
    (i : Fin (H.atlas U).componentCount) (m : PhaseSheets F ζ hζ U)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    frameCoefficient F ζ hζ U R P H (a • f).val i m p =
      a * frameCoefficient F ζ hζ U R P H f.val i m p := by
  obtain ⟨ε, rfl⟩ := QuotientGroup.mk'_surjective (centralLevel F ζ hζ U) m
  change frameCoefficient F ζ hζ U R P H (a • f).val i (phaseClass F ζ hζ U ε) p =
    a * frameCoefficient F ζ hζ U R P H f.val i (phaseClass F ζ hζ U ε) p
  rw [frameCoefficient_class, frameCoefficient_class]
  change (chi F ζ hζ ε : ℂ) * (S F ζ hζ U R P H (a • f.val) i).val (coordinates F p) = _
  rw [map_smul]
  change (chi F ζ hζ ε : ℂ) * (a * (S F ζ hζ U R P H f.val i).val (coordinates F p)) = _
  ring

 def restrictionLinear (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    KPContSectorClosedLpSubspace.H F ζ hζ R U →ₗ[ℂ] BallL2 A where
  toFun u := representativeL2 F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H u)
  map_add' u v := by
    rw [representativeL2_eq F ζ hζ U R P H i x O m A hA
      (exactRepresentative F ζ hζ U R P H (u+v))
      (exactRepresentative F ζ hζ U R P H u + exactRepresentative F ζ hζ U R P H v)
      (by rw [map_add, exactRepresentative_spec, exactRepresentative_spec, exactRepresentative_spec])]
    apply Lp.ext
    filter_upwards [representativeL2_ae F ζ hζ U R P H i x O m A hA
      (exactRepresentative F ζ hζ U R P H u + exactRepresentative F ζ hζ U R P H v),
      Lp.coeFn_add (representativeL2 F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H u))
        (representativeL2 F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H v)),
      representativeL2_ae F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H u),
      representativeL2_ae F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H v)] with p hp hsum hu hv
    rw [hp, hsum]
    simp only [Pi.add_apply, hu, hv, coefficient_add]
  map_smul' a u := by
    rw [representativeL2_eq F ζ hζ U R P H i x O m A hA
      (exactRepresentative F ζ hζ U R P H (a • u)) (a • exactRepresentative F ζ hζ U R P H u)
      (by rw [map_smul, exactRepresentative_spec, exactRepresentative_spec])]
    apply Lp.ext
    filter_upwards [representativeL2_ae F ζ hζ U R P H i x O m A hA
      (a • exactRepresentative F ζ hζ U R P H u),
      Lp.coeFn_smul a (representativeL2 F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H u)),
      representativeL2_ae F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H u)] with p hp hs hu
    simp only [RingHom.id_apply]
    rw [hp, hs]
    simp only [Pi.smul_apply, smul_eq_mul, hu, coefficient_smul]

def restriction (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O) :
    KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ] BallL2 A :=
  (restrictionLinear F ζ hζ U R P H i x O m A hA).mkContinuousOfExistsBound (by
    obtain ⟨C,hC,hbound⟩ := frameCoefficient_norm_bound F ζ hζ U R P H i x O m A hA
    exact ⟨C, fun u => by simpa only [restrictionLinear, LinearMap.coe_mk, AddHom.coe_mk,
      representativeL2, exactRepresentative_spec] using hbound (exactRepresentative F ζ hζ U R P H u)⟩)

theorem restriction_representative (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) (f : BorelL2Scalars F ζ hζ U R)
    (hf : scalarEmbedding F ζ hζ U R P H f = u) :
    restriction F ζ hζ U R P H i x O m A hA u =ᵐ[volume.restrict A.carrier]
      frameCoefficient F ζ hζ U R P H f.val i m := by
  change representativeL2 F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H u) =ᵐ[_] _
  rw [representativeL2_eq F ζ hζ U R P H i x O m A hA _ f
    ((exactRepresentative_spec F ζ hζ U R P H u).trans hf.symm)]
  exact representativeL2_ae F ζ hζ U R P H i x O m A hA f

theorem restriction_smaller_ball (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A B : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (hB : KPContLocalCubeEmbedding.closedCarrier B ⊆ chartDomain F ζ hζ U R P H i x O)
    (hAB : A.carrier ⊆ B.carrier) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    ∀ᵐ p ∂volume.restrict A.carrier,
      restriction F ζ hζ U R P H i x O m A hA u p =
        restriction F ζ hζ U R P H i x O m B hB u p := by
  let f := exactRepresentative F ζ hζ U R P H u
  have ha := restriction_representative F ζ hζ U R P H i x O m A hA u f
    (exactRepresentative_spec F ζ hζ U R P H u)
  have hb := restriction_representative F ζ hζ U R P H i x O m B hB u f
    (exactRepresentative_spec F ζ hζ U R P H u)
  exact ha.trans (hb.filter_mono
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hAB le_rfl)).ae_le).symm

theorem restriction_overlap (i : Fin (H.atlas U).componentCount) (x y : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (O' : OrbifoldChart F ζ hζ U R P H i y)
    (m m' : PhaseSheets F ζ hζ U) (ε : rootsOfUnity 3 F)
    (γ : Component F ζ hζ U R P H i) (A B : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (hB : KPContLocalCubeEmbedding.closedCarrier B ⊆ chartDomain F ζ hζ U R P H i y O')
    (hm : m = phaseClass F ζ hζ U ε * m') (u : KPContSectorClosedLpSubspace.H F ζ hζ R U) :
    ∀ᵐ p ∂volume.restrict (A.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B.carrier),
      restriction F ζ hζ U R P H i x O m A hA u p =
        (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
          restriction F ζ hζ U R P H i y O' m' B hB u (overlapCoordinate F ζ hζ U R P H i γ p) := by
  let f := exactRepresentative F ζ hζ U R P H u
  have ha := restriction_representative F ζ hζ U R P H i x O m A hA u f
    (exactRepresentative_spec F ζ hζ U R P H u)
  have hb := restriction_representative F ζ hζ U R P H i y O' m' B hB u f
    (exactRepresentative_spec F ζ hζ U R P H u)
  have hb' := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hb
  have hτ := (overlapCoordinate_quasiMeasurePreserving F ζ hζ U R P H i γ).ae hb'
  have haS := ha.filter_mono (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono (s := A.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B.carrier)
      Set.inter_subset_left le_rfl)).ae_le
  have hτS := hτ.filter_mono (Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self (s := A.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B.carrier))).ae_le
  have hcoord : Measurable (overlapCoordinate F ζ hζ U R P H i γ) :=
    (coordinates F).symm.continuous.measurable.comp
      ((KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F
        (γ : KPCuspArithmetic.PGL2 F)).measurable.comp (coordinates F).continuous.measurable)
  have hS : MeasurableSet (A.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B.carrier) :=
    Metric.isOpen_ball.measurableSet.inter
      (hcoord Metric.isOpen_ball.measurableSet)
  filter_upwards [haS, hτS, ae_restrict_mem hS] with p hp htp hmem
  rw [hp, htp hmem.2]
  exact frameCoefficient_overlap F ζ hζ U R P H f.val i m m' ε γ hm p

structure RestrictionFamily where
  restriction : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3)),
    KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O →
    KPContSectorClosedLpSubspace.H F ζ hζ R U →L[ℂ] BallL2 A

  representative : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (u : KPContSectorClosedLpSubspace.H F ζ hζ R U)
    (f : BorelL2Scalars F ζ hζ U R), scalarEmbedding F ζ hζ U R P H f = u →
    MemLp (frameCoefficient F ζ hζ U R P H f.val i m) 2 (volume.restrict A.carrier) ∧
    ∀ᵐ p ∂volume.restrict A.carrier,
      restriction i x O m A hA u p = frameCoefficient F ζ hζ U R P H f.val i m p

  covered_coefficient : ∀ (f : GenuineCoveredScalars F ζ hζ U)
    (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (p : Space (KPCuspLogShape.dimension F * 3)) (hp : p ∈ chartDomain F ζ hζ U R P H i x O),
    frameCoefficient F ζ hζ U R P H f i m p =
      f.val (coveredChart F ζ hζ U R P H i x O
        (Quotient.mk _ (m, (⟨coordinates F p, hp⟩ : O.neighborhood)))).val
  bound : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O),
    ∃ c : ℝ, 0 < c ∧ ∀ u, ‖restriction i x O m A hA u‖ ≤ c * ‖u‖
  smaller_ball : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A B : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (hB : KPContLocalCubeEmbedding.closedCarrier B ⊆ chartDomain F ζ hζ U R P H i x O),
    A.carrier ⊆ B.carrier → ∀ u, ∀ᵐ p ∂volume.restrict A.carrier,
      restriction i x O m A hA u p = restriction i x O m B hB u p

  overlap : ∀ (i : Fin (H.atlas U).componentCount) (x y : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (O' : OrbifoldChart F ζ hζ U R P H i y)
    (m m' : PhaseSheets F ζ hζ U) (ε : rootsOfUnity 3 F)
    (γ : Component F ζ hζ U R P H i)
    (A B : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (hB : KPContLocalCubeEmbedding.closedCarrier B ⊆ chartDomain F ζ hζ U R P H i y O'),
    m = phaseClass F ζ hζ U ε * m' → ∀ u,
    ∀ᵐ p ∂volume.restrict (A.carrier ∩ overlapCoordinate F ζ hζ U R P H i γ ⁻¹' B.carrier),
      restriction i x O m A hA u p =
        (overlapTransition F ζ hζ U R P H i γ ε : ℂ) *
          restriction i y O' m' B hB u (overlapCoordinate F ζ hζ U R P H i γ p)
  transition_unitary : ∀ (i : Fin (H.atlas U).componentCount)
    (γ : Component F ζ hζ U R P H i) (ε : rootsOfUnity 3 F),
    ‖(overlapTransition F ζ hζ U R P H i γ ε : ℂ)‖ = 1

  stabilizer : ∀ (i : Fin (H.atlas U).componentCount) (x : SymmetricSpace F)
    (O : OrbifoldChart F ζ hζ U R P H i x) (m : PhaseSheets F ζ hζ U)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : KPContLocalCubeEmbedding.closedCarrier A ⊆ chartDomain F ζ hζ U R P H i x O)
    (σ : MulAction.stabilizer (Component F ζ hζ U R P H i) x) (u : KPContSectorClosedLpSubspace.H F ζ hζ R U),
    ∀ᵐ p ∂volume.restrict (A.carrier ∩ overlapCoordinate F ζ hζ U R P H i σ.val ⁻¹' A.carrier),
      restriction i x O m A hA u (overlapCoordinate F ζ hζ U R P H i σ.val p) =
        (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) * restriction i x O m A hA u p

def restrictionFamily : RestrictionFamily F ζ hζ U R P H where
  restriction := restriction F ζ hζ U R P H
  representative i x O m A hA u f hf :=
    ⟨frameCoefficient_memLp F ζ hζ U R P H f i x O m A hA,
      restriction_representative F ζ hζ U R P H i x O m A hA u f hf⟩
  covered_coefficient := covered_coefficient F ζ hζ U R P H
  bound i x O m A hA := by
    obtain ⟨C,hC,hb⟩ := frameCoefficient_norm_bound F ζ hζ U R P H i x O m A hA
    refine ⟨C,hC,fun u => ?_⟩
    change ‖representativeL2 F ζ hζ U R P H i x O m A hA (exactRepresentative F ζ hζ U R P H u)‖ ≤ C * ‖u‖
    simpa only [representativeL2, exactRepresentative_spec] using hb (exactRepresentative F ζ hζ U R P H u)
  smaller_ball := restriction_smaller_ball F ζ hζ U R P H
  overlap := restriction_overlap F ζ hζ U R P H
  transition_unitary := transition_unitary F ζ hζ U R P H
  stabilizer i x O m A hA σ u := by
    have ho := restriction_overlap F ζ hζ U R P H i x x O O m m 1 σ.val A A hA hA
      (by simp) u
    filter_upwards [ho] with p hp
    have ht : (overlapTransition F ζ hζ U R P H i σ.val 1 : ℂ) =
        (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ)⁻¹ := by
      simp [overlapTransition, map_inv]
    rw [ht] at hp
    have hne : (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    have h := congrArg (fun z : ℂ => (chi F ζ hζ (((H.atlas U).line i).rho σ.val) : ℂ) * z) hp
    simpa only [← mul_assoc, mul_inv_cancel₀ hne, one_mul] using h.symm

end DedekindZetaZeroFree.KPContActualChartRestrictionDensity

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chart_restriction_density
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (_actual : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualChartRestrictionDensity.DensityIdentities F ζ hζ U R P H ∧
      Nonempty (KPContActualChartRestrictionDensity.RestrictionFamily F ζ hζ U R P H) := by
  exact ⟨KPContActualChartRestrictionDensity.densityIdentities F ζ hζ U R P H,
    ⟨KPContActualChartRestrictionDensity.restrictionFamily F ζ hζ U R P H⟩⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Friedrichs.TensorReynoldsCancellation
section









noncomputable section
open scoped Classical NumberField ContDiff ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPContFriedrichsTensorReynolds
open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContActualCotangentCountableShrinking KPContCotangentActualOverlap
open KPContActualCotangentMeasurableFamilies KPContCotangentOverlapRationalBranches
open KPContSectorPhaseComponentCharts
open KPContSectorCoveredQuotientVocabulary KPContSectorSmoothFramesSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

open KPContCotangentActualGenuineTwistIsotropy
open KPContCotangentRealOrthogonalComplexification

private theorem labeled_roundtrip (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
    labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) y) = y := by
  funext k
  simp [labeledA, labeledAInv]

 def geometricLift (a : ShrunkChart F ζ hζ U R P H) (σ : a.Isotropy) : Gamma a :=
  ⟨(σ, ((H.atlas U).line a.component).rho σ.val),
    ((H.atlas U).line a.component).finite_comparison σ.val⟩

private theorem geometricLift_phase (a : ShrunkChart F ζ hζ U R P H) (σ : a.Isotropy)
    (x : KPContCotangentActualOverlap.M F) :
    (isotropyArrow a (geometricLift a σ)).phase x =
      (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ) := by
  simp [Arrow.phase, isotropyArrow, geometricLift, isotropyChart, chi_coe]

private theorem geometricLift_psi (a : ShrunkChart F ζ hζ U R P H) (σ : a.Isotropy)
    (x : KPContCotangentActualOverlap.M F) :
    (isotropyArrow a (geometricLift a σ)).psi x =
      labeledAInv (placeEquiv F ζ hζ)
        ((σ.val : KPCuspArithmetic.PGL2 F) • labeledA (placeEquiv F ζ hζ) x) := by
  simp [Arrow.psi, coordinateMap, isotropyArrow, geometricLift, isotropyChart,
    ChartKind.representative]

private theorem geometric_mem (a : ShrunkChart F ζ hζ U R P H) (σ : a.Isotropy)
    (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : coordinates F p ∈ a.domain) :
    coordinates F (overlapCoordinate F ζ hζ U R P H a.component σ.val p) ∈ a.domain := by
  have h := Set.mem_image_of_mem
    (fun y => (σ.val : KPCuspArithmetic.PGL2 F) • y) hp
  rw [a.invariant σ] at h
  simpa only [overlapCoordinate, Homeomorph.apply_symm_apply] using h

private theorem geometric_preserving (a : ShrunkChart F ζ hζ U R P H) (σ : a.Isotropy) :
    MeasurePreserving (overlapCoordinate F ζ hζ U R P H a.component σ.val)
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        ((coordinates F) ⁻¹' a.domain))
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        ((coordinates F) ⁻¹' a.domain)) := by
  have hc : MeasurePreserving (coordinates F)
      (volume.withDensity (fun p => ENNReal.ofReal (density F p)))
      (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)) :=
    ⟨(coordinates F).continuous.measurable, metric_volume F⟩
  have hg := (hc.symm (coordinates F).toMeasurableEquiv).comp
    ((KPFiniteAdelicCuspEnds.arch_smul_measurePreserving F σ.val.val).comp hc)
  have he : overlapCoordinate F ζ hζ U R P H a.component σ.val ⁻¹'
      ((coordinates F) ⁻¹' a.domain) = ((coordinates F) ⁻¹' a.domain) := by
    ext p
    constructor
    · intro hp
      have h := geometric_mem a σ⁻¹ _ hp
      change coordinates F p ∈ a.domain
      simpa only [overlapCoordinate, Homeomorph.apply_symm_apply, Subgroup.coe_inv,
        inv_smul_smul, Homeomorph.symm_apply_apply] using h
    · exact geometric_mem a σ p
  let : ContinuousConstSMul (KPCuspArithmetic.PGL2 F) (SymmetricSpace F) :=
    ⟨KPCuspSiegel.continuous_action F⟩
  let h := ((coordinates F).trans (Homeomorph.smul (σ.val : KPCuspArithmetic.PGL2 F))).trans (coordinates F).symm
  have hem : MeasurableEmbedding (overlapCoordinate F ζ hζ U R P H a.component σ.val) :=
    h.measurableEmbedding
  have hm := hg.restrict_preimage_emb hem ((coordinates F) ⁻¹' a.domain)
  change MeasurePreserving (overlapCoordinate F ζ hζ U R P H a.component σ.val)
    ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
      (overlapCoordinate F ζ hζ U R P H a.component σ.val ⁻¹' ((coordinates F) ⁻¹' a.domain)))
    _ at hm
  rwa [he] at hm

private theorem coefficient_mem_scalarFiber (a : ShrunkChart F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (x : omega a) (k : Fin (d F) × Fin 3) :
    coefficient W a x k ∈ KPCuspGenuineMonodromy.scalarFiber F ζ hζ U := by
  intro η hη
  let γ : Gamma a := ⟨(1, η), central_label_mem a η hη⟩
  have hγ : (isotropyArrow a γ).psi = id := by
    change (identity (isotropyChart a)).psi = id
    exact KPContCotangentActualGroupoidIdentities.identity_psi _
  have hcov := W.property.2.1 a γ x.val x.property
  have hQ : Q (isotropyArrow a γ) x.val = ContinuousLinearMap.id ℝ (V F) := by
    ext w k
    simp [Q, hγ, CotangentLogCoframe.H]
  have hphase : (isotropyArrow a γ).phase x.val =
      (KPCuspGenuineMonodromy.chi F ζ hζ η : ℂ) := by
    change (KPCuspGenuineMonodromy.chi F ζ hζ (1 * η * 1⁻¹) : ℂ) = _
    simp
  change coefficient W a ⟨_, _⟩ = twistedOperator (isotropyArrow a γ) x.val (coefficient W a x) at hcov
  have hx : (⟨(isotropyArrow a γ).psi x.val, isotropy_mem a γ x.val x.property⟩ : omega a) = x := by
    apply Subtype.ext
    exact congrFun hγ x.val
  rw [hx] at hcov
  simp only [twistedOperator, hQ, hphase, operatorComplexification_id,
    smul_apply, ContinuousLinearMap.id_apply] at hcov
  have hk := congrArg (fun v : E F => v k) hcov
  exact hk.symm

 def orthGradient (f : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) : E F :=
  WithLp.toLp 2 (fun k => fderiv ℝ f x (CotangentLogCoframe.H (d F) x
    (EuclideanSpace.basisFun _ ℝ k)))

private theorem orthGradient_pair_transport
    {I : Type*} [Fintype I] [DecidableEq I]
    (q : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I)
    (L : EuclideanSpace ℝ I →L[ℝ] ℂ) (v : EuclideanSpace ℂ I) :
    inner ℂ (WithLp.toLp 2 (fun k => L (q (EuclideanSpace.basisFun _ ℝ k)))) v =
      inner ℂ (WithLp.toLp 2 (fun k => L (EuclideanSpace.basisFun _ ℝ k)))
        (orthogonalComplexification I q v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply']
  have hex : ∀ k, L (q (EuclideanSpace.basisFun _ ℝ k)) =
      ∑ l, ((q (EuclideanSpace.basisFun _ ℝ k) l : ℝ) : ℂ) *
        L (EuclideanSpace.basisFun _ ℝ l) := by
    intro k
    conv_lhs => rw [← OrthonormalBasis.sum_repr (EuclideanSpace.basisFun _ ℝ)
      (q (EuclideanSpace.basisFun _ ℝ k))]
    simp [EuclideanSpace.basisFun_repr, map_sum, map_smul,
      RCLike.real_smul_eq_coe_mul]
  simp only [hex, map_sum, map_mul, Complex.conj_ofReal]
  have hq : orthogonalComplexification I q v =
      operatorComplexification I q.toContinuousLinearEquiv.toContinuousLinearMap v := by
    rw [← orthogonalComplexification_toContinuousLinearMap]
    rfl
  rw [hq]
  simp only [operatorComplexification_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change ((q (EuclideanSpace.basisFun I ℝ j) i : ℝ) : ℂ) *
      starRingEnd ℂ (L (EuclideanSpace.basisFun I ℝ i)) * v j =
      starRingEnd ℂ (L (EuclideanSpace.basisFun I ℝ i)) *
        (((q (EuclideanSpace.basisFun I ℝ j) i : ℝ) : ℂ) * v j)
  ring

private theorem orthGradient_arrow_pair (a : ShrunkChart F ζ hζ U R P H)
    (σ : a.Isotropy) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega a)
    (f : KPContCotangentActualOverlap.M F → ℂ) (hf : DifferentiableAt ℝ f ((isotropyArrow a (geometricLift a σ)).psi x))
    (W : Family (U := U) (H := H)) :
    inner ℂ (orthGradient (f ∘ (isotropyArrow a (geometricLift a σ)).psi) x)
      (coefficient W a ⟨x,hx⟩) =
      (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ *
        inner ℂ (orthGradient f ((isotropyArrow a (geometricLift a σ)).psi x))
          (coefficient W a ⟨_, isotropy_mem a (geometricLift a σ) x hx⟩) := by
  let e := isotropyArrow a (geometricLift a σ)
  have hx' : x ∈ e.domain := omega_subset_larger a hx
  have he := ((smooth_metric e).1.differentiableOn (by simp) x hx').differentiableAt
    (e.isOpen_domain.mem_nhds hx')
  have hcov := W.property.2.1 a (geometricLift a σ) x hx
  change coefficient W a ⟨e.psi x, _⟩ = T e x hx' (coefficient W a ⟨x,hx⟩) at hcov
  rw [hcov, T_apply, inner_smul_right]
  rw [geometricLift_phase]
  rw [← mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero _), one_mul]
  have hframe : ∀ v : V F, fderiv ℝ e.psi x (CotangentLogCoframe.H (d F) x v) =
      CotangentLogCoframe.H (d F) (e.psi x) (q e x hx' v) := by
    intro v
    apply (CotangentLogCoframe.C (d F) (e.psi x)).injective
    simp only [CotangentLogCoframe.H, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hgrad : orthGradient (f ∘ e.psi) x =
      WithLp.toLp 2 (fun k =>
        ((fderiv ℝ f (e.psi x)).comp (CotangentLogCoframe.H (d F) (e.psi x)).toContinuousLinearMap)
          (q e x hx' (EuclideanSpace.basisFun _ ℝ k))) := by
    apply PiLp.ext
    intro k
    change fderiv ℝ (f ∘ e.psi) x _ = _
    rw [fderiv_comp x hf he, ContinuousLinearMap.comp_apply, hframe]
    rfl
  rw [hgrad]
  exact orthGradient_pair_transport (q e x hx') _ _

 def flatIndex : Fin (KPCuspLogShape.dimension F * 3) ≃ (Fin (d F) × Fin 3) :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (placeEquiv F ζ hζ).symm (Equiv.refl (Fin 3)))
 def flatMap : Space (KPCuspLogShape.dimension F * 3) ≃ₗᵢ[ℝ] KPContCotangentActualOverlap.M F :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (flatIndex (F := F) (ζ := ζ) (hζ := hζ))
private theorem flatMap_apply (p : Space (KPCuspLogShape.dimension F * 3)) :
    flatMap (ζ := ζ) (hζ := hζ) p = labeledAInv (placeEquiv F ζ hζ) (coordinates F p) := by
  apply PiLp.ext
  rintro ⟨i,k⟩
  fin_cases k <;> simp [flatMap, flatIndex, labeledAInv, coordinates,
    KPArchRealCoordinates.coordinates, CotangentLogCoframe.A, Equiv.piCongrLeft']
private theorem flatMap_action (a : ShrunkChart F ζ hζ U R P H) (σ : a.Isotropy)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    flatMap (ζ := ζ) (hζ := hζ) (overlapCoordinate F ζ hζ U R P H a.component σ.val p) =
      (isotropyArrow a (geometricLift a σ)).psi (flatMap (ζ := ζ) (hζ := hζ) p) := by
  rw [flatMap_apply, flatMap_apply, geometricLift_psi, labeled_roundtrip]
  simp only [overlapCoordinate, Homeomorph.apply_symm_apply]
private theorem flatMap_single (i : Fin (d F)) (k : Fin 3) :
    (flatMap (ζ := ζ) (hζ := hζ)).symm (EuclideanSpace.single (i,k) 1) =
      EuclideanSpace.single (finProdFinEquiv ((placeEquiv F ζ hζ) i,k)) 1 := by
  ext j
  simp [flatMap, flatIndex, LinearIsometryEquiv.piLpCongrLeft_symm,
    ]
set_option maxHeartbeats 1200000 in
private theorem flatMap_H (p : Space (KPCuspLogShape.dimension F * 3))
    (i : Fin (d F)) (k : Fin 3) :
    (flatMap (ζ := ζ) (hζ := hζ)).symm
      (CotangentLogCoframe.H (d F) (flatMap (ζ := ζ) (hζ := hζ) p)
        (EuclideanSpace.basisFun _ ℝ (i,k))) =
      (if k = 0 then 1 else Real.exp ((coordinates F p ((placeEquiv F ζ hζ) i)).2)) •
        EuclideanSpace.single
          (finProdFinEquiv ((placeEquiv F ζ hζ) i, ![2,0,1] k)) 1 := by
  have hheight : flatMap (ζ := ζ) (hζ := hζ) p (i,2) =
      (coordinates F p ((placeEquiv F ζ hζ) i)).2 := by
    rw [flatMap_apply]
    simp [labeledAInv, CotangentLogCoframe.A]
  have hh : CotangentLogCoframe.H (d F) (flatMap (ζ := ζ) (hζ := hζ) p)
      (EuclideanSpace.basisFun _ ℝ (i,k)) =
      (if k = 0 then 1 else Real.exp ((coordinates F p ((placeEquiv F ζ hζ) i)).2)) •
        EuclideanSpace.single (i, ![2,0,1] k) 1 := by
    fin_cases k <;> ext ⟨l,c⟩ <;> fin_cases c <;>
      simp [CotangentLogCoframe.H, CotangentLogCoframe.C,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single, eq_comm]
    all_goals split_ifs <;> simp_all
  rw [hh, map_smul, flatMap_single]

private theorem orthGradient_flat (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hf : Differentiable ℝ f) (p : Space (KPCuspLogShape.dimension F * 3))
    (i : Fin (d F)) (k : Fin 3) :
    orthGradient (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm) (flatMap (ζ := ζ) (hζ := hζ) p) (i,k) =
      (if k = 0 then 1 else (Real.exp ((coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ)) *
        coordinateDerivativeList [finProdFinEquiv ((placeEquiv F ζ hζ) i, ![2,0,1] k)] f p := by
  change fderiv ℝ (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
    (flatMap (ζ := ζ) (hζ := hζ) p) _ = _
  rw [fderiv_comp _ hf.differentiableAt (flatMap (ζ := ζ) (hζ := hζ)).symm.differentiableAt]
  have hd : fderiv ℝ (fun x => (flatMap (ζ := ζ) (hζ := hζ)).symm x)
      (flatMap (ζ := ζ) (hζ := hζ) p) =
      (flatMap (ζ := ζ) (hζ := hζ)).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    (flatMap (ζ := ζ) (hζ := hζ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  change fderiv ℝ f p ((flatMap (ζ := ζ) (hζ := hζ)).symm _) = _
  rw [flatMap_H, map_smul]
  fin_cases k <;> simp [coordinateDerivativeList, RCLike.real_smul_eq_coe_mul]

 def flatPair (a : ShrunkChart F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (p : Space (KPCuspLogShape.dimension F * 3)) : ℂ :=
  inner ℂ (orthGradient (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
    (flatMap (ζ := ζ) (hζ := hζ) p))
    (liftExtension a (coefficient W a) (flatMap (ζ := ζ) (hζ := hζ) p))

private theorem flatPair_action (a : ShrunkChart F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (σ : a.Isotropy) (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : coordinates F p ∈ a.domain) :
    flatPair a W (f ∘ overlapCoordinate F ζ hζ U R P H a.component σ.val) p =
      (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ *
        flatPair a W f (overlapCoordinate F ζ hζ U R P H a.component σ.val p) := by
  let L := flatMap (F := F) (ζ := ζ) (hζ := hζ)
  let e := isotropyArrow a (geometricLift a σ)
  have hx : L p ∈ omega a := by
    rw [flatMap_apply]
    change labeledA (placeEquiv F ζ hζ) _ ∈ a.domain
    rwa [labeled_roundtrip]
  have hy : L (overlapCoordinate F ζ hζ U R P H a.component σ.val p) ∈ omega a := by
    rw [flatMap_action]
    exact isotropy_mem a (geometricLift a σ) _ hx
  have hcomp : (f ∘ overlapCoordinate F ζ hζ U R P H a.component σ.val) ∘ L.symm =
      (f ∘ L.symm) ∘ e.psi := by
    funext x
    have he := flatMap_action a σ (L.symm x)
    change L _ = e.psi (L (L.symm x)) at he
    rw [L.apply_symm_apply] at he
    have hh := congrArg L.symm he
    simp only [L.symm_apply_apply] at hh
    exact congrArg f hh
  unfold flatPair
  rw [hcomp]
  have hxL : flatMap (ζ := ζ) (hζ := hζ) p ∈ omega a := hx
  have hyL : flatMap (ζ := ζ) (hζ := hζ)
      (overlapCoordinate F ζ hζ U R P H a.component σ.val p) ∈ omega a := hy
  rw [liftExtension, dite_eq_left hxL, liftExtension, dite_eq_left hyL]
  simp only [flatMap_action]
  exact orthGradient_arrow_pair a σ _ hx _
    ((hf.comp L.symm.contDiff).differentiable (by simp)).differentiableAt W

private theorem orthGradient_project_pair (a : ShrunkChart F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (x : omega a)
    (f : KPContCotangentActualOverlap.M F → ℂ) (hf : Differentiable ℝ f) :
    inner ℂ (orthGradient ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection ∘ f) x.val)
      (coefficient W a x) = inner ℂ (orthGradient f x.val) (coefficient W a x) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k hk
  change inner ℂ (fderiv ℝ ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection ∘ f) x.val _)
    (coefficient W a x k) = inner ℂ (fderiv ℝ f x.val _) (coefficient W a x k)
  have hc := fderiv_comp x.val
    ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection.restrictScalars ℝ).differentiableAt
    hf.differentiableAt
  change fderiv ℝ ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection ∘ f) x.val = _ at hc
  rw [hc]
  simp only [ContinuousLinearMap.comp_apply]
  have hd := (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection.restrictScalars ℝ |>.fderiv
    (x := f x.val)
  rw [hd]
  exact Submodule.inner_starProjection_left_eq_right _ _ _ |>.trans
    (by rw [Submodule.starProjection_eq_self_iff.mpr (coefficient_mem_scalarFiber a W x k)])

private theorem flatPair_project (a : ShrunkChart F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (p : Space (KPCuspLogShape.dimension F * 3)) (hp : coordinates F p ∈ a.domain) :
    flatPair a W ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection ∘ f) p =
      flatPair a W f p := by
  have hx : flatMap (ζ := ζ) (hζ := hζ) p ∈ omega a := by
    rw [flatMap_apply]
    change labeledA (placeEquiv F ζ hζ) _ ∈ a.domain
    rwa [labeled_roundtrip]
  unfold flatPair
  rw [liftExtension, dite_eq_left hx]
  exact orthGradient_project_pair a W ⟨_,hx⟩ _
    ((hf.comp (flatMap (ζ := ζ) (hζ := hζ)).symm.contDiff).differentiable (by simp))

private theorem flatPair_const_mul (a : ShrunkChart F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    flatPair a W (fun y => c * f y) p = star c * flatPair a W f p := by
  unfold flatPair
  have he : (fun y => c * f y) ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm =
      c • (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm) := rfl
  rw [he]
  have hg : orthGradient (c • (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm))
      (flatMap (ζ := ζ) (hζ := hζ) p) =
      c • orthGradient (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
        (flatMap (ζ := ζ) (hζ := hζ) p) := by
    apply PiLp.ext
    intro k
    change fderiv ℝ (c • (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)) _ _ = _
    rw [fderiv_const_smul ((hf.comp (flatMap (ζ := ζ) (hζ := hζ)).symm.contDiff).differentiable
      (by simp)).differentiableAt]
    rfl
  rw [hg, inner_smul_left]
  rfl

private theorem flatPair_sum {I : Type*} (s : Finset I)
    (a : ShrunkChart F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (f : I → Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    flatPair a W (fun y => ∑ i ∈ s, f i y) p = ∑ i ∈ s, flatPair a W (f i) p := by
  unfold flatPair
  have hg : orthGradient ((fun y => ∑ i ∈ s, f i y) ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
      (flatMap (ζ := ζ) (hζ := hζ) p) =
      ∑ i ∈ s, orthGradient (f i ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
        (flatMap (ζ := ζ) (hζ := hζ) p) := by
    apply PiLp.ext
    intro k
    simp only [orthGradient, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp]
    have hsum : ((fun y => ∑ i ∈ s, f i y) ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm) =
        (fun y => ∑ i ∈ s, (f i ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm) y) := rfl
    rw [hsum, fderiv_fun_sum (fun i hi =>
      ((hf i hi).comp (flatMap (ζ := ζ) (hζ := hζ)).symm.contDiff).differentiable (by simp) |>.differentiableAt)]
    simp
  rw [hg, sum_inner]

private theorem overlap_smooth (a : ShrunkChart F ζ hζ U R P H) (σ : a.Isotropy) :
    ContDiff ℝ (⊤ : ℕ∞) (overlapCoordinate F ζ hζ U R P H a.component σ.val) := by
  exact (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_symm_contDiff _).comp
    ((CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff F σ.val.val).comp
      (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_contDiff _))

private theorem flatPair_reynolds_term (a : ShrunkChart F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (σ : a.Isotropy)
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (p : Space (KPCuspLogShape.dimension F * 3)) (hp : coordinates F p ∈ a.domain) :
    flatPair a W (fun y =>
      (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ *
        (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
          (f (overlapCoordinate F ζ hζ U R P H a.component σ.val y))) p =
      flatPair a W f (overlapCoordinate F ζ hζ U R P H a.component σ.val p) := by
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun y =>
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
        (f (overlapCoordinate F ζ hζ U R P H a.component σ.val y))) := by
    exact ((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection.restrictScalars ℝ).contDiff.comp
      (hf.comp (overlap_smooth a σ))
  have hproject : (fun y => (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
      (f (overlapCoordinate F ζ hζ U R P H a.component σ.val y))) =
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection ∘
        (f ∘ overlapCoordinate F ζ hζ U R P H a.component σ.val) := rfl
  rw [flatPair_const_mul a W _
    hproj, hproject, flatPair_project a W _ (hf.comp (overlap_smooth a σ)) p hp,
    flatPair_action a W σ f hf p hp]
  have hc : star (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ =
      (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ) := by
    rw [← Circle.coe_inv, Complex.star_def, ← Circle.coe_inv_eq_conj, inv_inv]
  rw [hc, ← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_mul]

private theorem flat_field_memLp (a : ShrunkChart F ζ hζ U R P H)
    (W : SquareFiniteFamily (U := U) (H := H)) :
    MemLp (fun p => liftExtension a (coefficient W.val a) (flatMap (ζ := ζ) (hζ := hζ) p)) 2
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        ((coordinates F) ⁻¹' a.domain)) := by
  let : Finite a.Isotropy := chart_stabilizer_finite F ζ hζ U R P H a.component a.center a.larger
  let c := (H.disintegration U).componentWeight a.component / (Nat.card a.Isotropy : ℝ≥0∞)
  have hc : c ≠ 0 := by
    apply ENNReal.div_ne_zero.mpr
    exact ⟨ne_of_gt ((H.disintegration U).positive_componentWeight a.component), ENNReal.natCast_ne_top _⟩
  let μ := (KPArch.hyperbolicVolume (KPCuspLogShape.dimension F)).restrict a.domain
  have hl := KPContActualCotangentChartRestriction.localCoefficient_memLp a W
  change MemLp _ 2 (c • Measure.comap (Subtype.val : a.domain → _) μ) at hl
  have hl' : MemLp (KPContActualCotangentChartRestriction.localCoefficient a W.val) 2
      (Measure.comap (Subtype.val : a.domain → _) μ) := by
    apply hl.of_measure_le_smul (c := c⁻¹) (ENNReal.inv_ne_top.mpr hc)
    rw [← smul_assoc, smul_eq_mul, ENNReal.inv_mul_cancel hc (by
      exact ENNReal.div_ne_top ((H.disintegration U).finite_componentWeight a.component).ne
        (by exact_mod_cast Nat.card_pos.ne' : (Nat.card a.Isotropy : ℝ≥0∞) ≠ 0)), one_smul]
  let g : SymmetricSpace F → E F := fun z =>
    liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) z)
  have hg : MemLp g 2 μ := by
    have hs := (MeasurableEmbedding.subtype_coe a.domain_open.measurableSet).memLp_map_measure_iff
      (g := g) (p := (2 : ℝ≥0∞)) (μ := Measure.comap (Subtype.val : a.domain → _) μ)
    rw [map_comap_subtype_coe a.domain_open.measurableSet,
      Measure.restrict_restrict a.domain_open.measurableSet, Set.inter_self] at hs
    apply hs.mpr
    convert hl' using 1
    funext y
    have hx : labeledAInv (placeEquiv F ζ hζ) y.val ∈ omega a := by
      change labeledA (placeEquiv F ζ hζ) _ ∈ a.domain
      rw [labeled_roundtrip]
      exact y.property
    simp only [g, Function.comp_apply, liftExtension, dite_eq_left hx,
      KPContActualCotangentChartRestriction.localCoefficient,
      KPContActualCotangentPieceHilbertSum.coordinates]
  have hmp : MeasurePreserving (coordinates F)
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        ((coordinates F) ⁻¹' a.domain)) μ := by
    refine ⟨(coordinates F).continuous.measurable, ?_⟩
    rw [← Measure.restrict_map (coordinates F).continuous.measurable a.domain_open.measurableSet,
      metric_volume F]
  have h := hg.comp_measurePreserving hmp
  have he : (g ∘ coordinates F) =
      (fun p => liftExtension a (coefficient W.val a) (flatMap (ζ := ζ) (hζ := hζ) p)) := by
    funext p
    simp only [g, Function.comp_apply, flatMap_apply]
  rw [he] at h
  exact h

private theorem weighted_finite_compacts :
    IsFiniteMeasureOnCompacts (volume.withDensity (fun p : Space (KPCuspLogShape.dimension F * 3) =>
      ENNReal.ofReal (density F p))) := by
  constructor
  intro K hK
  rw [withDensity_apply _ hK.measurableSet]
  have hi : IntegrableOn (density F) K volume :=
    ((density_smooth F).continuous.continuousOn).integrableOn_compact hK
  have h := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at h
  apply lt_of_le_of_lt _ h
  apply lintegral_mono
  intro p
  change ENNReal.ofReal (density F p) ≤ ‖density F p‖ₑ
  rw [Real.enorm_eq_ofReal (density_positive F p).le]

private theorem flat_gradient_memLp (a : ShrunkChart F ζ hζ U R P H)
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    MemLp (fun p => orthGradient (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
      (flatMap (ζ := ζ) (hζ := hζ) p)) 2
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        ((coordinates F) ⁻¹' a.domain)) := by
  have : IsFiniteMeasureOnCompacts (volume.withDensity
      (fun p : Space (KPCuspLogShape.dimension F * 3) => ENNReal.ofReal (density F p))) := weighted_finite_compacts
  apply Continuous.memLp_of_hasCompactSupport
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin (d F) × Fin 3 => ℂ)).comp
    apply continuous_pi
    rintro ⟨i,k⟩
    have hder := (hf.comp (flatMap (ζ := ζ) (hζ := hζ)).symm.contDiff).continuous_fderiv (by simp)
    exact (hder.comp (flatMap (ζ := ζ) (hζ := hζ)).continuous).clm_apply
      (((CotangentLogCoframe.contDiff_H (d F)).continuous.comp
        (flatMap (ζ := ζ) (hζ := hζ)).continuous).clm_apply continuous_const)
  · have hs : tsupport (fun p => orthGradient (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
        (flatMap (ζ := ζ) (hζ := hζ) p)) ⊆ tsupport f := by
      apply closure_minimal _ (isClosed_tsupport f)
      intro p hp
      by_contra hn
      apply hp
      apply PiLp.ext
      rintro ⟨i,k⟩
      rw [orthGradient_flat f (hf.differentiable (by simp))]
      change _ * fderiv ℝ f p _ = 0
      rw [fderiv_of_notMem_tsupport ℝ hn]
      simp
    exact hfc.of_isClosed_subset isClosed_closure hs

private theorem flatPair_integrable (a : ShrunkChart F ζ hζ U R P H)
    (W : SquareFiniteFamily (U := U) (H := H))
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    Integrable (flatPair a W.val f)
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict
        ((coordinates F) ⁻¹' a.domain)) :=
  KPTestL2.integrable_pairing _ _ _ (flat_gradient_memLp a f hf hfc) (flat_field_memLp a W)

private theorem flatPair_reynolds (a : ShrunkChart F ζ hζ U R P H)
    (W : SquareFiniteFamily (U := U) (H := H))
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    [Fintype a.Isotropy] :
    (∫ p in (coordinates F) ⁻¹' a.domain,
      flatPair a W.val (fun y => (Nat.card a.Isotropy : ℂ)⁻¹ * ∑ σ : a.Isotropy,
        (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ *
          (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
            (f (overlapCoordinate F ζ hζ U R P H a.component σ.val y))) p
      ∂volume.withDensity (fun p => ENNReal.ofReal (density F p))) =
      ∫ p in (coordinates F) ⁻¹' a.domain, flatPair a W.val f p
        ∂volume.withDensity (fun p => ENNReal.ofReal (density F p)) := by
  let t := fun σ : a.Isotropy => fun y : Space (KPCuspLogShape.dimension F * 3) =>
    (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ *
      (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
        (f (overlapCoordinate F ζ hζ U R P H a.component σ.val y))
  have ht : ∀ σ, ContDiff ℝ (⊤ : ℕ∞) (t σ) := by
    intro σ
    exact contDiff_const.mul
      (((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection.restrictScalars ℝ).contDiff.comp
        (hf.comp (overlap_smooth a σ)))
  have he : ∀ σ, (∫ p in (coordinates F) ⁻¹' a.domain, flatPair a W.val (t σ) p
      ∂volume.withDensity (fun p => ENNReal.ofReal (density F p))) =
      ∫ p in (coordinates F) ⁻¹' a.domain, flatPair a W.val f p
        ∂volume.withDensity (fun p => ENNReal.ofReal (density F p)) := by
    intro σ
    rw [integral_congr_ae (show flatPair a W.val (t σ) =ᵐ[
      (volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict ((coordinates F) ⁻¹' a.domain)]
      (flatPair a W.val f ∘ overlapCoordinate F ζ hζ U R P H a.component σ.val) from by
        filter_upwards [ae_restrict_mem ((coordinates F).continuous.measurable a.domain_open.measurableSet)] with p hp
        exact flatPair_reynolds_term a W.val σ f hf p hp)]
    let : ContinuousConstSMul (KPCuspArithmetic.PGL2 F) (SymmetricSpace F) := ⟨KPCuspSiegel.continuous_action F⟩
    exact (geometric_preserving a σ).integral_comp
      (((coordinates F).trans (Homeomorph.smul σ.val.val)).trans (coordinates F).symm).measurableEmbedding _
  have hi : ∀ σ, Integrable (flatPair a W.val (t σ))
      ((volume.withDensity (fun p => ENNReal.ofReal (density F p))).restrict ((coordinates F) ⁻¹' a.domain)) := by
    intro σ
    have hi' := flatPair_integrable a W f hf hfc
    rw [← (geometric_preserving a σ).map_eq] at hi'
    have htcomp := hi'.comp_measurable (geometric_preserving a σ).measurable
    apply htcomp.congr
    filter_upwards [ae_restrict_mem ((coordinates F).continuous.measurable a.domain_open.measurableSet)] with p hp
    exact (flatPair_reynolds_term a W.val σ f hf p hp).symm
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ σ, t σ y) := ContDiff.sum (fun σ _ => ht σ)
  change (∫ p in (coordinates F) ⁻¹' a.domain,
    flatPair a W.val (fun y => (Nat.card a.Isotropy : ℂ)⁻¹ * ∑ σ, t σ y) p
    ∂volume.withDensity (fun p => ENNReal.ofReal (density F p))) = _
  simp_rw [flatPair_const_mul a W.val _ hsm]
  have hsum : (fun p => flatPair a W.val (fun y => ∑ σ, t σ y) p) =
      (fun p => ∑ σ, flatPair a W.val (t σ) p) := by
    funext p
    exact flatPair_sum Finset.univ a W.val t (fun σ _ => ht σ) p
  rw [integral_const_mul, hsum, integral_finsetSum _ (fun σ _ => hi σ)]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have hr : star (Fintype.card a.Isotropy : ℂ)⁻¹ = (Fintype.card a.Isotropy : ℂ)⁻¹ := by simp
  rw [hr, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne'), one_mul]

 def decoded (p : Space (KPCuspLogShape.dimension F * 3)) (v : E F)
    (j : Fin (KPCuspLogShape.dimension F * 3)) : ℂ :=
  let ik := finProdFinEquiv.symm j
  let q := labeledAInv (placeEquiv F ζ hζ) (coordinates F p)
  let k := (placeEquiv F ζ hζ).symm ik.1
  ![(Real.exp (-q (k, 2)) : ℂ) * v (k, 1),
    (Real.exp (-q (k, 2)) : ℂ) * v (k, 2), v (k, 0)] ik.2
 def coordinatePair (a : ShrunkChart F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (p : Space (KPCuspLogShape.dimension F * 3)) : ℂ :=
  ∑ j : Fin (KPCuspLogShape.dimension F * 3),
    (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
      Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
      decoded (ζ := ζ) (hζ := hζ) p
        (liftExtension a (coefficient W a) (flatMap (ζ := ζ) (hζ := hζ) p)) j *
        star (coordinateDerivativeList [j] f p)

private theorem coordinatePair_eq (a : ShrunkChart F ζ hζ U R P H) (W : Family (U := U) (H := H))
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (p : Space (KPCuspLogShape.dimension F * 3)) :
    coordinatePair a W f p = flatPair a W f p := by
  unfold coordinatePair flatPair
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (placeEquiv F ζ hζ), PiLp.inner_apply]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  have hheight : labeledAInv (placeEquiv F ζ hζ) (coordinates F p) (i,2) =
      (coordinates F p ((placeEquiv F ζ hζ) i)).2 := by simp [labeledAInv, CotangentLogCoframe.A]
  simp only [Fin.sum_univ_three, decoded, Equiv.symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, hheight,
    orthGradient_flat f (hf.differentiable (by simp)), RCLike.inner_apply']
  dsimp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    ite_false, ite_true, map_mul, Complex.ofReal_one, Complex.conj_ofReal,
    map_one, Complex.star_def]
  have hex : (Real.exp (2 * (coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ) *
      (Real.exp (-(coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ) =
      (Real.exp ((coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  calc
    _ = ((Real.exp (2 * (coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ) *
      (Real.exp (-(coordinates F p ((placeEquiv F ζ hζ) i)).2) : ℂ)) *
      ((liftExtension a (coefficient W a) (flatMap (ζ := ζ) (hζ := hζ) p)) (i,1) *
        starRingEnd ℂ (coordinateDerivativeList [finProdFinEquiv ((placeEquiv F ζ hζ) i,0)] f p) +
       (liftExtension a (coefficient W a) (flatMap (ζ := ζ) (hζ := hζ) p)) (i,2) *
        starRingEnd ℂ (coordinateDerivativeList [finProdFinEquiv ((placeEquiv F ζ hζ) i,1)] f p)) +
      (liftExtension a (coefficient W a) (flatMap (ζ := ζ) (hζ := hζ) p)) (i,0) *
        starRingEnd ℂ (coordinateDerivativeList [finProdFinEquiv ((placeEquiv F ζ hζ) i,2)] f p) := by ring
    _ = _ := by rw [hex]; ring

private theorem flatPair_zero (a : ShrunkChart F ζ hζ U R P H)
    (W : Family (U := U) (H := H)) (f : Space (KPCuspLogShape.dimension F * 3) → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : Space (KPCuspLogShape.dimension F * 3))
    (hp : p ∉ tsupport f) : flatPair a W f p = 0 := by
  unfold flatPair
  have hz : orthGradient (f ∘ (flatMap (ζ := ζ) (hζ := hζ)).symm)
      (flatMap (ζ := ζ) (hζ := hζ) p) = 0 := by
    apply PiLp.ext
    rintro ⟨i,k⟩
    rw [orthGradient_flat f (hf.differentiable (by simp))]
    change _ * fderiv ℝ f p _ = 0
    rw [fderiv_of_notMem_tsupport ℝ hp]
    simp
  rw [hz, inner_zero_left]

private theorem weighted_integral (a : ShrunkChart F ζ hζ U R P H)
    (f : Space (KPCuspLogShape.dimension F * 3) → ℂ) :
    (∫ p in (coordinates F) ⁻¹' a.domain, f p
      ∂volume.withDensity (fun p => ENNReal.ofReal (density F p))) =
      ∫ p in (coordinates F) ⁻¹' a.domain, (density F p : ℂ) * f p := by
  have hd := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := volume) (f := fun p => ENNReal.ofReal (density F p))
    (ENNReal.measurable_ofReal.comp (density_smooth F).continuous.measurable).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f
    ((coordinates F).continuous.measurable a.domain_open.measurableSet)
  simp only [ENNReal.toReal_ofReal (density_positive F _).le, RCLike.real_smul_eq_coe_mul] at hd
  exact hd

theorem tensor_reynolds_integral
    (a : ShrunkChart F ζ hζ U R P H)
    (A : LocalBall (KPCuspLogShape.dimension F * 3))
    (hA : coordinates F '' KPContLocalCubeEmbedding.closedCarrier A ⊆ a.domain)
    (ε : rootsOfUnity 3 F) (W : SquareFiniteFamily (U := U) (H := H))
    (φ : TestFunction A.toOpens ℂ ⊤) :
    letI : Finite a.Isotropy := chart_stabilizer_finite F ζ hζ U R P H
      a.component a.center a.larger
    letI : Fintype a.Isotropy := Fintype.ofFinite a.Isotropy
    let ψ : Space (KPCuspLogShape.dimension F * 3) → ℂ := fun p =>
      (Nat.card a.Isotropy : ℂ)⁻¹ * ∑ σ : a.Isotropy,
        (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ *
          (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
            (φ (overlapCoordinate F ζ hζ U R P H a.component σ.val p))
    let b : Space (KPCuspLogShape.dimension F * 3) → Fin (KPCuspLogShape.dimension F * 3) → ℂ :=
      fun p j =>
        let ik := finProdFinEquiv.symm j
        let q := labeledAInv (placeEquiv F ζ hζ) (coordinates F p)
        let k := (placeEquiv F ζ hζ).symm ik.1
        let v := liftExtension a (coefficient W.val a) q
        (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
          ![(Real.exp (-q (k, 2)) : ℂ) * v (k, 1),
            (Real.exp (-q (k, 2)) : ℂ) * v (k, 2), v (k, 0)] ik.2
    (∫ p in (coordinates F) ⁻¹' a.domain, (density F p : ℂ) *
      ∑ j : Fin (KPCuspLogShape.dimension F * 3),
        (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
          Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
          b p j * star (coordinateDerivativeList [j] ψ p)) =
    ∫ p in A.carrier, (density F p : ℂ) *
      ∑ j : Fin (KPCuspLogShape.dimension F * 3),
        (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
          Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
          b p j * star (coordinateDerivativeList [j] (fun q => φ q) p) := by
  dsimp only
  let : Finite a.Isotropy := chart_stabilizer_finite F ζ hζ U R P H a.component a.center a.larger
  let : Fintype a.Isotropy := Fintype.ofFinite a.Isotropy
  let ψ : Space (KPCuspLogShape.dimension F * 3) → ℂ := fun p =>
    (Nat.card a.Isotropy : ℂ)⁻¹ * ∑ σ : a.Isotropy,
      (chi F ζ hζ (((H.atlas U).line a.component).rho σ.val) : ℂ)⁻¹ *
        (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection
          (φ (overlapCoordinate F ζ hζ U R P H a.component σ.val p))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply contDiff_const.mul
    apply ContDiff.sum
    intro σ hσ
    exact contDiff_const.mul
      (((KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).starProjection.restrictScalars ℝ).contDiff.comp
        (φ.contDiff.comp (overlap_smooth a σ)))
  have he := flatPair_reynolds a W (fun p => φ p) φ.contDiff φ.hasCompactSupport
  rw [weighted_integral a, weighted_integral a] at he
  have hAB : A.carrier ⊆ (coordinates F) ⁻¹' a.domain := by
    intro p hp
    exact hA ⟨p, Metric.ball_subset_closedBall hp, rfl⟩
  have hc : (∫ p in (coordinates F) ⁻¹' a.domain,
      (density F p : ℂ) * flatPair a W.val (fun q => φ q) p) =
      ∫ p in A.carrier, (density F p : ℂ) * flatPair a W.val (fun q => φ q) p := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      ((coordinates F).continuous.measurable a.domain_open.measurableSet).nullMeasurableSet hAB
    filter_upwards with p hp
    rw [flatPair_zero a W.val _ φ.contDiff p (fun ht => hp.2 (φ.tsupport_subset ht)), mul_zero]
  rw [hc] at he
  change (∫ p in (coordinates F) ⁻¹' a.domain,
    (density F p : ℂ) * ∑ j,
      (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
        Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
        ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
          decoded (ζ := ζ) (hζ := hζ) p
            (liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j) *
          star (coordinateDerivativeList [j] ψ p)) = _
  have hfactor : ∀ (f : Space (KPCuspLogShape.dimension F * 3) → ℂ) p,
      (∑ j, (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
        Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
        ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
          decoded (ζ := ζ) (hζ := hζ) p
            (liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j) *
          star (coordinateDerivativeList [j] f p)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * coordinatePair a W.val f p := by
    intro f p
    unfold coordinatePair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [flatMap_apply]
    ring
  change (∫ p in (coordinates F) ⁻¹' a.domain,
    (density F p : ℂ) * ∑ j,
      (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
        Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
        ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * decoded (ζ := ζ) (hζ := hζ) p
          (liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j) *
          star (coordinateDerivativeList [j] ψ p)) =
    ∫ p in A.carrier, (density F p : ℂ) * ∑ j,
      (((if (finProdFinEquiv.symm j).2 = 2 then 1 else
        Real.exp (2 * (coordinates F p (finProdFinEquiv.symm j).1).2)) : ℝ) : ℂ) *
        ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * decoded (ζ := ζ) (hζ := hζ) p
          (liftExtension a (coefficient W.val a) (labeledAInv (placeEquiv F ζ hζ) (coordinates F p))) j) *
          star (coordinateDerivativeList [j] (fun q => φ q) p)
  simp_rw [hfactor]
  have hleft : (fun p => (density F p : ℂ) *
      ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * coordinatePair a W.val ψ p)) =
      (fun p => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        ((density F p : ℂ) * flatPair a W.val ψ p)) := by
    funext p
    rw [coordinatePair_eq a W.val ψ hψ]
    ring
  have hright : (fun p => (density F p : ℂ) *
      ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * coordinatePair a W.val (fun q => φ q) p)) =
      (fun p => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        ((density F p : ℂ) * flatPair a W.val (fun q => φ q) p)) := by
    funext p
    rw [coordinatePair_eq a W.val _ φ.contDiff]
    ring
  rw [hleft, hright, integral_const_mul, integral_const_mul]
  exact congrArg ((KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * ·) he

end DedekindZetaZeroFree.KPContFriedrichsTensorReynolds

end

end
