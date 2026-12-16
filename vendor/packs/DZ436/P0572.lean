-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0385
public import DZ436.P0417
public import DZ436.P0559
public import DZ436.P0243
public import DZ436.P0530
public import DZ436.P0567
public import DZ436.P0380
public import DZ436.P0526
public import DZ436.P0534
public import DZ436.P0470
public import DZ436.P0560
public import DZ436.P0535
public import DZ436.P0299
public import DZ436.P0523
public import DZ436.P0519
public import DZ436.P0545
public import DZ436.P0454
public import DZ436.P0505
public import DZ436.P0481
public import DZ436.P0394
public import Mathlib
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0348
public import DZ436.P0359
public import DZ436.P0336
public import DZ436.P0503
public import DZ436.P0468
public import DZ436.P0386
public import DZ436.P0489
public import DZ436.P0484
public import DZ436.P0318

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.ArchimedeanTraceCoordinates
section









noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.TraceHaarTransport
open NumberField MeasureTheory KPCplxCharacterHaar
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance : MeasurableSpace (InfiniteAdeleRing F) := borel (InfiniteAdeleRing F)
local instance : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩

open DedekindZetaZeroFree.ArchSelfDual (pi_complexMeasure_eq_smul_volume)

 def complexPlacesEquiv : InfinitePlace F ≃ {w : InfinitePlace F // w.IsComplex} where
  toFun w := ⟨w, KPHilbert.infinite_isComplex F ζ hζ w⟩
  invFun w := w.val
  left_inv _ := rfl
  right_inv _ := rfl

def archTraceCoordinates : InfiniteAdeleRing F ≃ᵐ (InfinitePlace F → ℂ) where
  toEquiv := Equiv.piCongrRight (fun w =>
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toEquiv)
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro w
    exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).continuous.measurable.comp
      (@Continuous.measurable (InfiniteAdeleRing F) w.Completion _ _ _ _ _ _
        (fun a => a w) (continuous_apply w))
  measurable_invFun := by
    apply Continuous.measurable
    apply continuous_pi
    intro w
    exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm.continuous.comp
      (continuous_apply w)

@[simp] theorem archTraceCoordinates_apply (a : InfiniteAdeleRing F) (w : InfinitePlace F) :
    archTraceCoordinates F ζ hζ a w =
      InfinitePlace.Completion.extensionEmbedding w (a w) := rfl

theorem measurePreserving_archTraceCoordinates :
    MeasurePreserving (archTraceCoordinates F ζ hζ) (KPAdditiveHaar.archMeasure F)
      (Measure.pi (fun _ : InfinitePlace F => characterHaar standardComplexParameter)) := by
  refine ⟨(archTraceCoordinates F ζ hζ).measurable, ?_⟩
  let : IsTotallyComplex F := primitive12_totallyComplex F ζ hζ
  let : IsEmpty {w : InfinitePlace F // w.IsReal} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.mpr
      (KPHilbert.infinite_isComplex F ζ hζ w.val)) w.property⟩
  let e := MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace F => ℂ)
    (complexPlacesEquiv F ζ hζ).symm
  let u := PoissonArch.infiniteAdeleToSpace F
  let v := mixedEmbedding.euclidean.toMixed F
  have hcoord : (archTraceCoordinates F ζ hζ : InfiniteAdeleRing F → _) =
      fun a => e ((v (u a)).2) := by
    funext a w
    simp only [e, MeasurableEquiv.piCongrLeft, complexPlacesEquiv]
    rw [PoissonArch.infiniteAdeleToSpace_coordinates]
    rfl
  rw [hcoord, KPAdditiveHaar.archMeasure]
  have hu : Measurable u := u.continuous.measurable
  have hv : Measurable v := v.continuous.measurable
  have he : Measurable e := e.measurable
  have hmap : Measure.map (fun a : InfiniteAdeleRing F => e ((v (u a)).2))
      (Measure.map u.symm (PoissonArch.traceMeasure F)) =
      Measure.map e (Measure.map Prod.snd (Measure.map v (PoissonArch.traceMeasure F))) := by
    have hf : Measurable (fun a : InfiniteAdeleRing F => e ((v (u a)).2)) :=
      he.comp (measurable_snd.comp (hv.comp hu))
    rw [Measure.map_map hf u.symm.continuous.measurable]
    have hc : (fun a : InfiniteAdeleRing F => e ((v (u a)).2)) ∘ u.symm =
        e ∘ Prod.snd ∘ v := by funext a; simp
    rw [hc, ← Measure.map_map he (measurable_snd.comp hv), ← Measure.map_map measurable_snd hv]
  rw [hmap, PoissonArch.traceMeasure_map_toMixed, Measure.map_smul]
  change Measure.map e (ENNReal.ofReal (PoissonArch.haarScalar F) •
    Measure.map Prod.snd ((volume : Measure ({w : InfinitePlace F // w.IsReal} → ℝ)).prod
      (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ)))) = _
  rw [Measure.map_snd_prod]
  have hm : (volume : Measure ({w : InfinitePlace F // w.IsReal} → ℝ)) Set.univ = 1 := by
    change (Measure.pi (fun _ => (volume : Measure ℝ))) Set.univ = _
    simp
  rw [hm, one_smul]
  have hp := measurePreserving_piCongrLeft
    (fun _ : InfinitePlace F => (volume : Measure ℂ)) (complexPlacesEquiv F ζ hζ).symm
  change Measure.map e
    (ENNReal.ofReal (PoissonArch.haarScalar F) •
      (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ))) = _
  rw [Measure.map_smul]
  have hp' : Measure.map e (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ)) =
      (volume : Measure (InfinitePlace F → ℂ)) := hp.map_eq
  rw [hp', show (fun _ : InfinitePlace F => characterHaar standardComplexParameter) =
    (fun _ => ArchSelfDual.complexMeasure) by
      funext w; rw [standard_complex_mass]; rfl, pi_complexMeasure_eq_smul_volume]
  congr 1
  simp [PoissonArch.haarScalar, ENNReal.ofReal_pow, InfinitePlace.nrComplexPlaces,
    Fintype.card_congr (complexPlacesEquiv F ζ hζ)]
  all_goals fun_prop

theorem archTraceCharacter_eq_standard (w : InfinitePlace F) (z : w.Completion) :
    archTraceCharacter w z = character (standardComplexParameter : ℂ)
      (archTraceCoordinates F ζ hζ (Pi.single w z) w) := by
  rw [archTraceCoordinates_apply, Pi.single_eq_same,
    archTraceCharacter_of_isComplex w (KPHilbert.infinite_isComplex F ζ hζ w)]
  change Circle.exp (2 * Real.pi * (2 * (InfinitePlace.Completion.extensionEmbedding w z).re)) =
    Circle.exp ((((4 * Real.pi : ℝ) : ℂ) * InfinitePlace.Completion.extensionEmbedding w z).re)
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem adelicTraceCharacter_arch_finite (a : InfiniteAdeleRing F)
    (b : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :
    (adelicTraceCharacter F ((a, b) : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) : ℂ) =
      (∏ w : InfinitePlace F, (character (standardComplexParameter : ℂ)
        (archTraceCoordinates F ζ hζ a w) : ℂ)) *
      (adelicTraceCharacter F ((0, b) : NumberField.AdeleRing (NumberField.RingOfIntegers F) F) : ℂ) := by
  have h (w : InfinitePlace F) : archTraceCharacter w (a w) =
      character (standardComplexParameter : ℂ) (archTraceCoordinates F ζ hζ a w) := by
    simpa only [archTraceCoordinates_apply, Pi.single_eq_same] using
      archTraceCharacter_eq_standard F ζ hζ w (a w)
  simp only [adelicTraceCharacter_apply]
  rw [show (∏ w : InfinitePlace F, archTraceCharacter w (a w)) =
      ∏ w : InfinitePlace F, character (standardComplexParameter : ℂ)
        (archTraceCoordinates F ζ hζ a w) from Finset.prod_congr rfl (fun w _ => h w)]
  simp only [Circle.coe_mul]
  have hp := map_prod Circle.coeHom (fun w : InfinitePlace F =>
    character (standardComplexParameter : ℂ) (archTraceCoordinates F ζ hζ a w)) Finset.univ
  change (↑(∏ w, character (standardComplexParameter : ℂ) (archTraceCoordinates F ζ hζ a w)) : ℂ) =
    ∏ w, (character (standardComplexParameter : ℂ) (archTraceCoordinates F ζ hζ a w) : ℂ) at hp
  rw [hp]
  congr 1
  have hz : (∏ w : InfinitePlace F, archTraceCharacter w ((0 : InfiniteAdeleRing F) w)) = 1 := by
    apply Finset.prod_eq_one
    intro w hw
    exact (archTraceCharacter w).map_zero_eq_one
  rw [hz, Circle.coe_one, one_mul]

theorem integrable_archTraceCoordinates_iff (f : (InfinitePlace F → ℂ) → ℂ) :
    Integrable (fun a => f (archTraceCoordinates F ζ hζ a)) (KPAdditiveHaar.archMeasure F) ↔
      Integrable f (Measure.pi (fun _ : InfinitePlace F => characterHaar standardComplexParameter)) := by
  have h := measurePreserving_archTraceCoordinates F ζ hζ
  rw [← h.map_eq, (archTraceCoordinates F ζ hζ).measurableEmbedding.integrable_map_iff]
  rfl

theorem integral_archTraceCoordinates (f : (InfinitePlace F → ℂ) → ℂ) :
    (∫ a, f (archTraceCoordinates F ζ hζ a) ∂KPAdditiveHaar.archMeasure F) =
      ∫ x, f x ∂Measure.pi (fun _ : InfinitePlace F => characterHaar standardComplexParameter) := by
  have h := measurePreserving_archTraceCoordinates F ζ hζ
  rw [← h.map_eq, (archTraceCoordinates F ζ hζ).measurableEmbedding.integral_map]

end DedekindZetaZeroFree.TraceHaarTransport

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.OpenCellGeometry
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField KPLiteralRaw KPCplxCharacterHaar KPCplxPrincipalSeriesCharts TraceHaarTransport
open KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit KPLiteralScalarHCSliceCharts
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def openCellFiniteTuple (u : RestrictedCover F ζ hζ) : RestrictedCover F ζ hζ :=
  ⟨fun v => match v with
    | Sum.inl _ => 1
    | Sum.inr q => u (Sum.inr q), by
    filter_upwards [u.property] with v hv
    cases v with
    | inl w => exact Subgroup.one_mem _
    | inr q => exact hv⟩

def openCellFiniteFactor (u : RestrictedCover F ζ hζ) :
    KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  ⟨scalarQuotient F ζ hζ (amalgamation F ζ hζ (openCellFiniteTuple F ζ hζ u)), by
    refine ⟨openCellFiniteTuple F ζ hζ u, ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    rfl⟩

def openCellFiniteUpper (b : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :
    KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  ⟨KPGlobalTorusFunctionData.N F ζ hζ (0, b), by
    refine ⟨KPGlobalTorusFunctionData.rootTuple F ζ hζ (0, b), ?_, rfl⟩
    apply Subgroup.mem_iInf.mpr
    intro w
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) 0 = 1
    exact KPStandardLocalRootLifts.N_zero F ζ hζ (Sum.inl w)⟩

theorem openCell_arch_upper (a : InfiniteAdeleRing F) :
    KPGlobalTorusFunctionData.N F ζ hζ (a, 0) =
      archMatrixInsertion F ζ hζ (fun w => upperUnipotent (archTraceCoordinates F ζ hζ a w)) := by
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ
    (KPGlobalTorusFunctionData.rootTuple F ζ hζ (a, 0))) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (KPLiteralChamber.sectionTuple F ζ hζ
        (fun w => upperUnipotent (archTraceCoordinates F ζ hζ a w))))
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q =>
    change KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) 0 = 1
    exact KPStandardLocalRootLifts.N_zero F ζ hζ (Sum.inr q)
  | inl w =>
    change KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _ =
      KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KubotaRankTwo.n, upperUnipotent, Matrix.GeneralLinearGroup.map,
        archTraceCoordinates, Equiv.piCongrRight]
    change a w = (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)) (a w))
    exact ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm_apply_apply _).symm

theorem openCell_weyl :
    KPRationalAdelicSplitting.pglW F ζ hζ =
      (openCellFiniteFactor F ζ hζ (KPRationalAdelicSplitting.WTuple F ζ hζ)).val *
        archMatrixInsertion F ζ hζ (fun _ => weyl) := by
  change scalarQuotient F ζ hζ
    (amalgamation F ζ hζ (KPRationalAdelicSplitting.WTuple F ζ hζ)) = _
  change scalarQuotient F ζ hζ (amalgamation F ζ hζ _) =
    scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (openCellFiniteTuple F ζ hζ (KPRationalAdelicSplitting.WTuple F ζ hζ))) *
    scalarQuotient F ζ hζ (amalgamation F ζ hζ
      (KPLiteralChamber.sectionTuple F ζ hζ (fun _ => weyl)))
  rw [← map_mul, ← map_mul]
  congr 2
  apply RestrictedProduct.ext
  intro v
  cases v with
  | inr q =>
    change (KPRationalAdelicSplitting.WTuple F ζ hζ) (Sum.inr q) =
      (KPRationalAdelicSplitting.WTuple F ζ hζ) (Sum.inr q) * 1
    exact (mul_one _).symm
  | inl w =>
    change KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _ = 1 *
      KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _
    rw [one_mul]
    congr 1
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [KPStandardLocalRootLifts.weylSwap, weyl, Matrix.GeneralLinearGroup.map]

theorem openCell_arch_finite (a : InfiniteAdeleRing F)
    (b : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
    (g : InfinitePlace F → ComplexGL2) :
    KPRationalAdelicSplitting.pglW F ζ hζ *
      KPGlobalTorusFunctionData.N F ζ hζ (a, b) * archMatrixInsertion F ζ hζ g =
    ((openCellFiniteFactor F ζ hζ (KPRationalAdelicSplitting.WTuple F ζ hζ)) *
      openCellFiniteUpper F ζ hζ b).val * archMatrixInsertion F ζ hζ
        (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w) * g w) := by
  have hN : KPGlobalTorusFunctionData.N F ζ hζ (a, b) =
      KPGlobalTorusFunctionData.N F ζ hζ (a, 0) *
        KPGlobalTorusFunctionData.N F ζ hζ (0, b) := by
    rw [← KPGlobalTorusFunctionData.N_add]
    congr 1
    change (a, b) = (a + 0, 0 + b)
    rw [add_zero, zero_add]
  rw [hN, openCell_arch_upper, openCell_weyl]
  have hc := archMatrixInsertion_commutes_finite F ζ hζ
    (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w))
    (openCellFiniteUpper F ζ hζ b)
  change (_ * _) * (_ * (openCellFiniteUpper F ζ hζ b).val) * _ = _
  simp only [Subgroup.coe_mul]
  calc
    _ = (openCellFiniteFactor F ζ hζ (KPRationalAdelicSplitting.WTuple F ζ hζ)).val *
        (archMatrixInsertion F ζ hζ (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w)) *
          (openCellFiniteUpper F ζ hζ b).val) * archMatrixInsertion F ζ hζ g := by
            rw [show (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w)) =
              (fun _ => weyl) * (fun w => upperUnipotent (archTraceCoordinates F ζ hζ a w)) from rfl,
              map_mul]
            group
    _ = _ := by
      rw [hc.eq, show (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w) * g w) =
        (fun w => weyl * upperUnipotent (archTraceCoordinates F ζ hζ a w)) * g from rfl, map_mul]
      group

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.OffsetWeightedMass
section






noncomputable section
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming component → component
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming ends → ends
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming component_continuous → component_continuous
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming end_measurable → end_measurable
open _root_.DedekindZetaZeroFree.KPMsFixedHaar.RadialIntegrationSteps renaming end_preimage → end_preimage
open _root_.DedekindZetaZeroFree.KPMsFixedHaarDisintegration renaming toRawTransport → toRawTransport

namespace DedekindZetaZeroFree.KPMsNativeOffsetMass

 theorem pinned_cusp_lintegral
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaar.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaar.GeometricDisintegration A R P)
    (j : KPMsFixedHaar.CuspIndex A) (Z : ℝ)
    (hZ : KPMsFixedHaar.AdmissibleCutoff A Z)
    (φ : KPMsFixedHaar.Spherical F ζ hζ U → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in component A j.1 '' ends A j (KPMsFixedHaar.logHeight (F := F) Z),
      φ x ∂KPMsFixedHaar.sphericalMeasure F ζ hζ R P U) =
    (D.componentWeight j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
      ∫⁻ r : Set.Ioi Z, ∫⁻ p, φ (D.chart Z hZ (⟨j,p⟩,r))
        ∂(KPMsFixedHaar.Geometry A j).sectionMeasure
        ∂Measure.comap Subtype.val KPMsFixedHaar.radialMeasure := by
  let E := component A j.1 '' ends A j (KPMsFixedHaar.logHeight (F := F) Z)
  have hE : MeasurableSet E := end_measurable A j _
  have heq : ((KPMsFixedHaar.sphericalMeasure F ζ hζ R P U).restrict
      (Set.range (component A j.1))).restrict E =
      (KPMsFixedHaar.sphericalMeasure F ζ hζ R P U).restrict E := by
    rw [Measure.restrict_restrict hE,
      Set.inter_eq_left.mpr (Set.image_subset_range _ _)]
  change (∫⁻ x, φ x ∂(KPMsFixedHaar.sphericalMeasure F ζ hζ R P U).restrict E) = _
  rw [← heq, D.component_measure, Measure.restrict_smul,
    Measure.restrict_map (component_continuous A j.1).measurable hE,
    lintegral_smul_measure, lintegral_map hφ (component_continuous A j.1).measurable,
    end_preimage A j]
  rw [KPMsFixedHaar.RadialIntegrationSteps.pinned_end A R P D j Z hZ φ hφ]
  simp only [div_eq_mul_inv, mul_assoc, smul_eq_mul]

private theorem pinned_cusp_shell_mass
    {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {U : KPMsFixedHaar.Level F ζ hζ}
    (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaar.SphericalTransport F ζ hζ)
    (D : KPMsFixedHaar.GeometricDisintegration A R P)
    (j : KPMsFixedHaar.CuspIndex A) (Z : ℝ)
    (hZ : KPMsFixedHaar.AdmissibleCutoff A Z) :
    KPMsFixedHaar.sphericalMeasure F ζ hζ R P U
      ((component A j.1 '' ends A j (KPMsFixedHaar.logHeight (F := F) Z)) ∩
        {x | Z < D.modulus x ∧ D.modulus x ≤ 2 * Z}) =
    (D.componentWeight j.1 / ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
      (KPMsFixedHaar.Geometry A j).sectionMeasure Set.univ *
        (ENNReal.ofReal (2 * Z))⁻¹ := by
  let E := {x : KPMsFixedHaar.Spherical F ζ hζ U | Z < D.modulus x ∧ D.modulus x ≤ 2 * Z}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const D.measurable_modulus).inter
      (measurableSet_le D.measurable_modulus measurable_const)
  have hi := pinned_cusp_lintegral A R P D j Z hZ (E.indicator (fun _ => 1))
    (measurable_const.indicator hE)
  rw [lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ,
    Measure.restrict_apply hE, Set.inter_comm, one_mul] at hi
  have he : ∀ (r : Set.Ioi Z) (p : KPCuspCharts.CrossQuotient F
      (KPCuspArithmetic.conjugatedStabilizer F
        (KPCuspGenuineMonodromy.Component F ζ hζ U (A.representative j.1))
        ((A.cuspAtlas j.1).cusp j.2) ((A.cuspAtlas j.1).representative j.2))),
      E.indicator (fun _ => (1 : ℝ≥0∞)) (D.chart Z hZ (⟨j,p⟩,r)) =
        (Set.Iic (2 * Z)).indicator (fun _ => (1 : ℝ≥0∞)) r.val := by
    intro r p
    have hr : Z < r.val := r.property
    simp only [E, Set.indicator_apply, Set.mem_ofPred_eq, D.chart_modulus, Set.mem_Iic,
      hr, true_and]
  simp_rw [he, lintegral_const, ← Set.indicator_mul_const, one_mul] at hi
  rw [lintegral_subtype_comap measurableSet_Ioi,
    lintegral_indicator measurableSet_Iic, lintegral_const,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iic] at hi
  have hI : Set.Iic (2 * Z) ∩ Set.Ioi Z = Set.Ioc Z (2 * Z) := by
    ext r
    simp [and_comm]
  rw [hI, KPMsFixedHaar.RadialIntegrationSteps.radial_shell Z hZ.1] at hi
  have hpos : 0 < 2 * Z := mul_pos (by norm_num) hZ.1
  simpa only [E, mul_assoc, ENNReal.ofReal_inv_of_pos hpos] using hi

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (S : NativeRecipe F ζ hζ R P) (V : KPMsActualAngularSource.Level F ζ hζ)

private theorem actual_cusp_shell_mass
    (j : NativeCusp F ζ hζ R P S V) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S V Y) :
    R.quotientHaar (cuspShell F ζ hζ R P S V j Y) =
      ((nativeDisintegration F ζ hζ R P S V).componentWeight j.1 /
        ENNReal.ofReal (2 * (KPCuspLogShape.dimension F : ℝ))) *
      (KPMsFixedHaarDisintegration.Geometry (nativeAtlas F ζ hζ R P S V) j).sectionMeasure
        Set.univ * (ENNReal.ofReal (2 * Y / (cuspOffset F ζ hζ R P S V j).val))⁻¹ := by
  let A := nativeAtlas F ζ hζ R P S V
  let U := S.atlasLevel (cofinalLevel F ζ hζ V)
  let D := (KPMsActualNativeHaarFamily.rawFamily F ζ hζ R P).disintegration U
  let Z := Y / (cuspOffset F ζ hζ R P S V j).val
  let E := (component A j.1 '' ends A j (KPMsFixedHaar.logHeight (F := F) Z)) ∩
    {x | Z < D.modulus x ∧ D.modulus x ≤ 2 * Z}
  have hE : MeasurableSet E :=
    (end_measurable A j _).inter
      ((measurableSet_lt measurable_const D.measurable_modulus).inter
        (measurableSet_le D.measurable_modulus measurable_const))
  have heq : cuspShell F ζ hζ R P S V j Y = P.projection U ⁻¹' E := by
    simp only [cuspShell, KPMsActualCuspSource.cuspEnd, Set.preimage_inter,
      Set.preimage_ofPred_eq, E, Z, A, U, D, nativeDisintegration, nativeAtlas,
      nativeFamily, KPMsActualNativeHaarFamily.family]
    congr 1
    ext x
    rw [mul_div_assoc]
    rfl
  rw [heq, ← Measure.map_apply (P.continuous U).measurable hE]
  have hi := pinned_cusp_shell_mass A R (toRawTransport F ζ hζ P) D j Z (hY j)
  change KPMsFixedHaar.sphericalMeasure F ζ hζ R (toRawTransport F ζ hζ P) U E = _
  convert hi using 1
  rw [mul_div_assoc]
  rfl

 theorem forward_offset_factor (Y c : ℝ) (hY : 0 < Y) (hc : 0 < c) :
    ENNReal.ofReal (2 * Y) * (ENNReal.ofReal (2 * Y / c))⁻¹ = ENNReal.ofReal c := by
  have ht : 0 < 2 * Y := mul_pos (by norm_num) hY
  rw [ENNReal.ofReal_div_of_pos hc,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
      (Or.inr (ENNReal.ofReal_pos.mpr ht).ne'), div_eq_mul_inv,
    ← mul_assoc, mul_comm (ENNReal.ofReal (2 * Y)),
    ENNReal.mul_inv_cancel_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]

theorem fullShell_mass (Y : ℝ) (hY : OffsetAdmissible F ζ hζ R P S V Y) :
    fullShell F ζ hζ R P S V Y Set.univ = weightedBeta F ζ hζ R P S V Set.univ := by
  let A := nativeAtlas F ζ hζ R P S V
  let D := nativeDisintegration F ζ hζ R P S V
  let c : NativeCusp F ζ hζ R P S V → ℝ≥0∞ :=
    fun j => ENNReal.ofReal (cuspOffset F ζ hζ R P S V j).val
  have hweighted := congrArg (fun μ => μ Set.univ)
    (KPMsActualNativeWeightedShapeMeasure.cusp_section_shape_measure A D c)
  rw [Measure.map_apply (KPMsActualNativeWeightedShapeMeasure.angularProjection_measurable A)
    MeasurableSet.univ, Set.preimage_univ] at hweighted
  change _ = weightedBeta F ζ hζ R P S V Set.univ at hweighted
  rw [← hweighted, fullShell, KPMsActualNativeWeightedShapeMeasure.cuspWeightedSection]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_apply_of_aemeasurable
    (fullCoordinate_aemeasurable F ζ hζ R P S V j Y hY) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ,
    actual_cusp_shell_mass F ζ hζ R P S V j Y hY]
  have hm : Measurable (fun x => (⟨j,x⟩ : KPMsFixedHaarDisintegration.CrossSection A)) :=
    continuous_sigmaMk.measurable
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  have hpos : 0 < Y := by
    have hz := (hY j).1
    exact (div_pos_iff.mp hz).resolve_right (fun h => (not_lt_of_gt
      (cuspOffset F ζ hζ R P S V j).property) h.2) |>.1
  have hf := forward_offset_factor Y (cuspOffset F ζ hζ R P S V j).val hpos
    (cuspOffset F ζ hζ R P S V j).property
  change ENNReal.ofReal (2 * Y) * ((_ / _) * _ * _) = (c j * (_ / _)) * _
  dsimp only [c, A, D]
  rw [← hf]
  ring

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.FullAngularSupport
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology NNReal ENNReal Matrix MatrixGroups LinearAlgebra.Projectivization BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
namespace FullSupportGeometry
open KPMsActualAngularSource KPMsActualCuspSource KPMsActualAngularDescentSource
open KPMsActualAngularTransitionSource KPAdelicCoverRestrictedProduct
open KPMsResidualTailRestoration.SharpConstantTerm
open KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (S : NativeRecipe F ζ hζ R P) (U : KPMsActualAngularSource.Level F ζ hζ)
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
abbrev Cusp := NativeCusp F ζ hζ R P S U
abbrev cuspEnd (j : Cusp S U) (Y : ℝ) := KPMsActualCuspSource.cuspEnd
  (H := nativeFamily F ζ hζ R P) (S.atlasLevel (cofinalLevel F ζ hζ U)) j Y
abbrev cuspRepresentative (j : Cusp S U) := rationalLift F ζ hζ
  (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
def cuspLift (j : Cusp S U) (Y : ℝ) (x : X F ζ hζ) : KPMsActualAngularSource.G F ζ hζ :=
  if hx : x ∈ cuspEnd S U j Y then
    Classical.choose (cusp_lift_exists (H := nativeFamily F ζ hζ R P)
      (S.atlasLevel (cofinalLevel F ζ hζ U)) (S.level_matching _) j Y x hx)
  else Quotient.out x
theorem cuspLift_frame (j : Cusp S U) (Y : ℝ) (x : X F ζ hζ)
    (hx : x ∈ cuspEnd S U j Y) :
    AdmissibleFrame (H := nativeFamily F ζ hζ R P) (U := cofinalLevel F ζ hζ U)
      (S.atlasLevel (cofinalLevel F ζ hζ U)) j Y x (cuspLift S U j Y x) := by
  rw [cuspLift, dif_pos hx]
  exact (Classical.choose_spec (cusp_lift_exists (H := nativeFamily F ζ hζ R P)
    (S.atlasLevel (cofinalLevel F ζ hζ U)) (S.level_matching _) j Y x hx)).2
theorem cuspLift_quotient (j : Cusp S U) (Y : ℝ) (x : X F ζ hζ) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (cuspLift S U j Y x) = x := by
  by_cases hx : x ∈ cuspEnd S U j Y
  · exact (cuspLift_frame S U j Y x hx).1
  · simp only [cuspLift, dif_neg hx]; exact Quotient.out_eq x
def fullCuspDomain (j : Cusp S U) (Y : ℝ) : Set (KPMsActualAngularSource.G F ζ hζ) :=
  {g | ∃ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (t : ℝ) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U)),
    KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
    KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F
        (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t)) ∧
    g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val}

theorem cuspLift_mem_fullCuspDomain (j : Cusp S U) (Y : ℝ)
    (x : X F ζ hζ) (hx : x ∈ cuspEnd S U j Y) :
    cuspLift S U j Y x ∈ fullCuspDomain S U j Y := (cuspLift_frame S U j Y x hx).2

theorem quotientMap_mem_cuspEnd_of_mem_fullCuspDomain
    (j : Cusp S U) (Y : ℝ)
    (g : KPMsActualAngularSource.G F ζ hζ) (hg : g ∈ fullCuspDomain S U j Y) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g ∈ cuspEnd S U j Y := by
  obtain ⟨a,p,t,ε,u,ht,ha,rfl⟩ := hg
  have hu : (u.val : KPMsActualAngularSource.G F ζ hζ) ∈ (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup.toSubgroup.map
      (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
    simpa only [← S.level_matching (cofinalLevel F ζ hζ U)] using u.property
  obtain ⟨v,hv,hu⟩ := hu
  let v' : (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup := ⟨v,hv⟩
  let c : KPFiniteCuspAtlas.FiniteCover F ζ hζ :=
    (nativeAtlas F ζ hζ R P S U).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * v
  have he : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
      ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
    rw [← hu]
    simp only [c, Subgroup.coe_mul, mul_assoc]
    rfl
  rw [he]
  unfold FullSupportGeometry.cuspEnd KPMsActualCuspSource.cuspEnd
  simp only [Set.mem_preimage]
  rw [P.formula]
  have hc : (Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ U)))
      (KPMsFixedHaarDisintegration.archBasepoint F a,c)) =
      Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,
        (nativeAtlas F ζ hζ R P S U).representative j.1) := by
    apply Eq.symm
    apply Quotient.sound
    refine ⟨1, ε, v', by simp, ?_⟩
    simp only [map_one, one_mul]
    change c = KPCuspGenuineMonodromy.central F ζ hζ ε *
      (nativeAtlas F ζ hζ R P S U).representative j.1 * v
    unfold c
    congr 1
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
        ⟨ε, rfl⟩) _
  rw [hc]
  refine ⟨KPCuspSiegel.projection F _
    (KPMsFixedHaarDisintegration.archBasepoint F a), ?_, rfl⟩
  refine ⟨KPMsFixedHaarDisintegration.archBasepoint F a, ?_, rfl⟩
  refine ⟨KPCuspCharts.toArch F (p,t), ?_, ha.symm⟩
  change KPMsFixedHaarDisintegration.logHeight (F := F) Y <
    KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F (p,t))
  rw [KPCuspCharts.toArch_meanHeight F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)]
  exact ht

theorem quotientMap_image_fullCuspDomain
    (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff
      (nativeAtlas F ζ hζ R P S U) Y) :
    KPSmoothLocalQuotientCharts.quotientMap F ζ hζ '' fullCuspDomain S U j Y =
      cuspEnd S U j Y := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact quotientMap_mem_cuspEnd_of_mem_fullCuspDomain S U j Y g hg
  · intro x hx
    exact ⟨cuspLift S U j Y x, cuspLift_mem_fullCuspDomain S U j Y x hx,
      cuspLift_quotient S U j Y x⟩

theorem fullCusp_arch_constraint_iff
    (j : Cusp S U) (Y : ℝ)
    (a : KPSmoothActualFlowData.GInfinity F) :
    (∃ (p : KPCuspCharts.Cross F) (t : ℝ),
      KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
      KPMsFixedHaarDisintegration.archBasepoint F a =
        KPCuspSiegel.action F
          (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
          (KPCuspCharts.toArch F (p,t))) ↔
    KPMsFixedHaarDisintegration.archBasepoint F a ∈
      KPCuspSiegel.highCusp F
        (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
        (KPMsFixedHaarDisintegration.logHeight (F := F) Y) := by
  have hd := KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex
  constructor
  · rintro ⟨p,t,ht,ha⟩
    refine ⟨KPCuspCharts.toArch F (p,t), ?_, ha.symm⟩
    change KPMsFixedHaarDisintegration.logHeight (F := F) Y <
      KPCuspLogShape.meanHeight _ (KPCuspCharts.toArch F (p,t))
    rwa [KPCuspCharts.toArch_meanHeight F hd]
  · rintro ⟨z,hz,he⟩
    let c := (KPCuspCharts.toArchHomeomorph F hd).symm z
    have hc : KPCuspCharts.toArch F c = z :=
      (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply z
    refine ⟨c.1,c.2,?_,?_⟩
    · rw [← KPCuspCharts.toArch_meanHeight F hd c, hc]
      exact hz
    · rw [show (c.1,c.2) = c from rfl, hc]
      exact he.symm

theorem isOpen_fullCusp_arch_constraint
    (j : Cusp S U) (Y : ℝ) :
    IsOpen {a : KPSmoothActualFlowData.GInfinity F |
      ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
        KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t))} := by
  have he : {a : KPSmoothActualFlowData.GInfinity F |
      ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
        KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F
            (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t))} =
      KPMsFixedHaarDisintegration.archBasepoint F ⁻¹'
        KPCuspSiegel.highCusp F
          (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
          (KPMsFixedHaarDisintegration.logHeight (F := F) Y) := by
    ext a
    exact fullCusp_arch_constraint_iff S U j Y a
  rw [he]
  exact (KPCuspSiegel.isOpen_highCusp F _ _).preimage KPMsActualAngularDomainSource.continuous_archBasepoint

def fullCuspFiniteDomain (j : Cusp S U) : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ) :=
  ⋃ ε : rootsOfUnity 3 F,
    (fun u => (nativeAtlas F ζ hζ R P S U).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * u) ''
        ((S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup : Set (KPFiniteCuspAtlas.FiniteCover F ζ hζ))

theorem isOpen_fullCuspFiniteDomain (j : Cusp S U) :
    IsOpen (fullCuspFiniteDomain S U j) := by
  letI : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  apply isOpen_iUnion
  intro ε
  exact (Homeomorph.mulLeft _).isOpenMap _ (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup.isOpen

theorem fullCuspDomain_product_image (j : Cusp S U) (Y : ℝ)
    (e : (KPSmoothActualFlowData.GInfinity F × KPFiniteCuspAtlas.FiniteCover F ζ hζ) ≃ₜ* KPMsActualAngularSource.G F ζ hζ)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) :
    fullCuspDomain S U j Y = e ''
      ({a | ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
        KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
        KPMsFixedHaarDisintegration.archBasepoint F a =
          KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
            (KPCuspCharts.toArch F (p,t))} ×ˢ fullCuspFiniteDomain S U j) := by
  ext g
  constructor
  · rintro ⟨a,p,t,ε,u,ht,ha,hg⟩
    have hu : (u.val : KPMsActualAngularSource.G F ζ hζ) ∈ (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup.toSubgroup.map
        (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
      simpa only [← S.level_matching (cofinalLevel F ζ hζ U)] using u.property
    obtain ⟨v,hv,hu⟩ := hu
    refine ⟨(a, (nativeAtlas F ζ hζ R P S U).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * v), ⟨⟨p,t,ht,ha⟩, ?_⟩, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨ε, ⟨v,hv,rfl⟩⟩
    · rw [he, hg, ← hu]
      simp only [Subgroup.coe_mul, mul_assoc]
      rfl
  · rintro ⟨⟨a,c⟩,⟨⟨p,t,ht,ha⟩,hc⟩,rfl⟩
    obtain ⟨ε,v,hv,hc⟩ := Set.mem_iUnion.mp hc
    have hu : v.val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U) := by
      rw [S.level_matching (cofinalLevel F ζ hζ U)]
      exact ⟨v,hv,rfl⟩
    refine ⟨a,p,t,ε,⟨v.val,hu⟩,ht,ha,?_⟩
    change (nativeAtlas F ζ hζ R P S U).representative j.1 *
      KPCuspGenuineMonodromy.central F ζ hζ ε * v = c at hc
    rw [he, ← hc]
    simp only [Subgroup.coe_mul, mul_assoc]
    rfl

theorem isOpen_fullCuspDomain (j : Cusp S U) (Y : ℝ) :
    IsOpen (fullCuspDomain S U j Y) := by
  obtain ⟨e,he⟩ := KPMsActualAngularDomainSource.product_splitting (F := F) (ζ := ζ) (hζ := hζ)
  rw [fullCuspDomain_product_image S U j Y e he]
  exact e.toHomeomorph.isOpenMap _
    ((isOpen_fullCusp_arch_constraint S U j Y).prod (isOpen_fullCuspFiniteDomain S U j))

theorem finiteProjection_level (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U)) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ u.val ∈
      (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ) := by
  have hu : u.val ∈ (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup.toSubgroup.map
      (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
    simpa only [← S.level_matching (cofinalLevel F ζ hζ U)] using u.property
  obtain ⟨w, hw, hwu⟩ := hu
  exact ⟨w, hw, congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hwu⟩

theorem frame_transition_component
    (j : Cusp S U)
    (a₁ a₂ : KPSmoothActualFlowData.GInfinity F)
    (ε₁ ε₂ : rootsOfUnity 3 F)
    (u₁ u₂ : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U))
    (γ : KPCuspArithmetic.PGL2 F)
    (he : rationalLift F ζ hζ γ *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₁ *
        ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₁ * u₁.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₂ *
        ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₂ * u₂.val) :
    γ ∈ KPCuspGenuineMonodromy.Component F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ U))
      ((nativeAtlas F ζ hζ R P S U).representative j.1) := by
  have hp := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) he
  simp only [map_mul, KPMsActualCuspSource.finiteProjection_rationalLift, KPMsActualCuspSource.finiteProjection_insertion,
    KPMsActualAngularTransitionSource.finiteProjection_centre, one_mul, mul_one] at hp
  let c := KPCuspGenuineMonodromy.finiteBase F ζ hζ
    ((nativeAtlas F ζ hζ R P S U).representative j.1)
  let w := KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₂.val *
    (KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₁.val)⁻¹
  change KPFiniteComponents.diagonal F γ ∈
    (((S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup.toSubgroup.map (KPCuspGenuineMonodromy.finiteBase F ζ hζ)).map
      (MulAut.conj c).toMonoidHom)
  refine ⟨w, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (finiteProjection_level S U u₂)
      (Subgroup.inv_mem _ (finiteProjection_level S U u₁))
  · change c * w * c⁻¹ = KPFiniteComponents.diagonal F γ
    change KPFiniteComponents.diagonal F γ * (c * _) = c * _ at hp
    dsimp [w]
    calc
      _ = (c * KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₂.val) *
          (c * KPCuspGenuineMonodromy.finiteProjection F ζ hζ u₁.val)⁻¹ := by group
      _ = KPFiniteComponents.diagonal F γ := by rw [← hp]; group

theorem high_frame_transition_fixes_cusp
    (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y)
    (a₁ a₂ : KPSmoothActualFlowData.GInfinity F)
    (p₁ p₂ : KPCuspCharts.Cross F) (t₁ t₂ : ℝ)
    (ε₁ ε₂ : rootsOfUnity 3 F)
    (u₁ u₂ : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U))
    (ht₁ : KPMsFixedHaarDisintegration.logHeight (F := F) Y < t₁)
    (ht₂ : KPMsFixedHaarDisintegration.logHeight (F := F) Y < t₂)
    (ha₁ : KPMsFixedHaarDisintegration.archBasepoint F a₁ =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p₁,t₁)))
    (ha₂ : KPMsFixedHaarDisintegration.archBasepoint F a₂ =
      KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p₂,t₂)))
    (γ : KPCuspArithmetic.PGL2 F)
    (he : rationalLift F ζ hζ γ *
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₁ *
        ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₁ * u₁.val) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a₂ *
        ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε₂ * u₂.val) :
    γ • (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).cusp j.2) =
      (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).cusp j.2) := by
  let c := (nativeAtlas F ζ hζ R P S U).representative j.1
  have hlevel_arch (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U)) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ u.val = 1 := by
    have hu : u.val ∈ (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup.toSubgroup.map
        (KPFiniteCuspAtlas.FiniteCover F ζ hζ).subtype := by
      simpa only [← S.level_matching (cofinalLevel F ζ hζ U)] using u.property
    obtain ⟨w, hw, hwu⟩ := hu
    change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ u.val = 1
    rw [← hwu]
    change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ w.val = 1
    funext v
    rw [KPMsActualCuspSource.projection_compare]
    have h := MonoidHom.mem_ker.mp w.property
    rw [h]
    exact map_one _
  have hfinite_arch (w : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ w.val = 1 := by
    funext v
    rw [KPMsActualCuspSource.projection_compare]
    rw [MonoidHom.mem_ker.mp w.property]
    exact map_one _
  have hcentre_arch (ε : rootsOfUnity 3 F) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
        (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) = 1 :=
    hfinite_arch (KPCuspGenuineMonodromy.central F ζ hζ ε)
  have hp := congrArg (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ) he
  simp only [map_mul, KPMsActualCuspSource.rationalLift_archProjection,
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion,
    hfinite_arch, hlevel_arch, hcentre_arch, mul_one] at hp
  have hi (a : KPSmoothActualFlowData.GInfinity F) :
      PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = a :=
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion F ζ hζ a
  rw [hi, hi] at hp
  have hbp : KPCuspSiegel.action F γ (KPMsFixedHaarDisintegration.archBasepoint F a₁) =
      KPMsFixedHaarDisintegration.archBasepoint F a₂ := by
    rw [← hp, KPMsActualCuspSource.archBasepoint_rational_mul]
  have hγ := frame_transition_component S U j a₁ a₂ ε₁ ε₂ u₁ u₂ γ he
  apply atlas_high_overlap_stabilizes_cusp (nativeAtlas F ζ hζ R P S U) j Y hY
    ⟨γ, hγ⟩ (KPMsFixedHaarDisintegration.archBasepoint F a₁)
  · rw [ha₁]
    refine ⟨KPCuspCharts.toArch F (p₁,t₁), ?_, rfl⟩
    change KPMsFixedHaarDisintegration.logHeight (F := F) Y < _
    rw [KPCuspCharts.toArch_meanHeight F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)]
    exact ht₁
  · change KPCuspSiegel.action F γ _ ∈ _
    rw [hbp, ha₂]
    refine ⟨KPCuspCharts.toArch F (p₂,t₂), ?_, rfl⟩
    change KPMsFixedHaarDisintegration.logHeight (F := F) Y < _
    rw [KPCuspCharts.toArch_meanHeight F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)]
    exact ht₂

theorem actual_full_frame_invariant (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y)
    (a b : KPMsActualAngularSource.G F ζ hζ) (ha : a ∈ fullCuspDomain S U j Y) (hb : b ∈ fullCuspDomain S U j Y)
    (he : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ b) :
    framedFullAngular F ζ hζ (nativeDatum F ζ hζ) (nativeDisintegration F ζ hζ R P S U).radial
        (cuspRepresentative S U j) a =
      framedFullAngular F ζ hζ (nativeDatum F ζ hζ) (nativeDisintegration F ζ hζ R P S U).radial
        (cuspRepresentative S U j) b := by
  obtain ⟨η,rfl⟩ := (full_quotient_eq_iff_rational_left a b).mp he
  obtain ⟨a₁,p₁,t₁,ε₁,u₁,ht₁,ha₁,he₁⟩ := ha
  obtain ⟨a₂,p₂,t₂,ε₂,u₂,ht₂,ha₂,he₂⟩ := hb
  have hfix := high_frame_transition_fixes_cusp S U j Y hY a₁ a₂ p₁ p₂ t₁ t₂
    ε₁ ε₂ u₁ u₂ ht₁ ht₂ ha₁ ha₂ η (he₁ ▸ he₂)
  let σ := ((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2
  obtain ⟨y,x,hupper⟩ := rational_upper_literal_factorization F ζ hζ (σ⁻¹ * η * σ)
    (KPMsActualAngularTransitionSource.cusp_fixing_upper F _ σ η
      (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative_formula j.2) hfix)
  apply Eq.symm
  apply framedFullAngular_upper_transition F ζ hζ (nativeDatum F ζ hζ)
    (nativeDisintegration F ζ hζ R P S U).radial (cuspRepresentative S U j) a _ y x
  rw [← hupper, KPMsActualAngularTransitionSource.rationalLift_mul, KPMsActualAngularTransitionSource.rationalLift_mul, KPMsActualAngularTransitionSource.rationalLift_inv]
  dsimp [σ, cuspRepresentative]
  group

theorem cuspFullAngular_continuousOn (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y) :
    ContinuousOn (fun x => (framedFullAngular F ζ hζ (nativeDatum F ζ hζ)
        (nativeDisintegration F ζ hζ R P S U).radial (cuspRepresentative S U j) (cuspLift S U j Y x) :
      FullOmega F ζ hζ (nativeDatum F ζ hζ))) (cuspEnd S U j Y) := by
  letI : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hq : Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) := continuous_quotient_mk'
  have hqo : IsOpenMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) := isOpenMap_quotient_mk'_mul
  have hs : ∀ x ∈ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ '' fullCuspDomain S U j Y,
      cuspLift S U j Y x ∈ fullCuspDomain S U j Y ∧
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (cuspLift S U j Y x) = x := by
    intro x hx
    rw [quotientMap_image_fullCuspDomain S U j Y hY] at hx
    exact ⟨cuspLift_mem_fullCuspDomain S U j Y x hx, cuspLift_quotient S U j Y x⟩
  have hc := continuousOn_section_of_fiber_invariance hq hqo
    (isOpen_fullCuspDomain S U j Y) hs
    (framedFullAngular_continuous F ζ hζ (nativeDatum F ζ hζ) (nativeDisintegration F ζ hζ R P S U).radial
      (cuspRepresentative S U j)).continuousOn
    (fun a ha b hb he => actual_full_frame_invariant S U j Y hY a b ha hb he)
  rw [quotientMap_image_fullCuspDomain S U j Y hY] at hc
  exact hc
theorem cuspEnd_isOpen (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y) :
    IsOpen (cuspEnd S U j Y) := by
  letI : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  rw [← quotientMap_image_fullCuspDomain S U j Y hY]
  exact isOpenMap_quotient_mk'_mul _ (isOpen_fullCuspDomain S U j Y)

theorem chart_projection (j : Cusp S U)
    (a : KPSmoothActualFlowData.GInfinity F) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U)) :
    P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) =
      Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,
        (nativeAtlas F ζ hζ R P S U).representative j.1) := by
  have hu := u.property
  simp only [S.level_matching (cofinalLevel F ζ hζ U)] at hu
  obtain ⟨uf, huf, heq⟩ := hu
  let uf' : (S.atlasLevel (cofinalLevel F ζ hζ U)).toOpenSubgroup := ⟨uf, huf⟩
  have heq' : uf'.val.val = u.val := heq
  have hcentre : (KPCuspGenuineMonodromy.central F ζ hζ ε).val =
      KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε := rfl
  rw [← heq', ← hcentre]
  simp only [mul_assoc]
  rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, P.formula]
  apply Quotient.sound
  change (KPFiniteCuspAtlas.sphericalRelation F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ U))).r _ _
  refine ⟨1, ε⁻¹, uf'⁻¹, by simp, ?_⟩
  simp only [map_one, one_mul, mul_assoc]
  have hc : KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
      (nativeAtlas F ζ hζ R P S U).representative j.1 =
      (nativeAtlas F ζ hζ R P S U).representative j.1 *
        KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ := by
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp
      (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ
        ⟨ε⁻¹, rfl⟩) _).symm
  rw [← mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹), hc]
  simp [map_inv, mul_assoc]

theorem spherical_modulus_of_cusp_basepoint
    (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff
      (nativeAtlas F ζ hζ R P S U) Y)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (t : ℝ) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U))
    (ht : KPMsFixedHaarDisintegration.logHeight (F := F) Y < t)
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a =
      KPCuspSiegel.action F
        (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t))) :
    (nativeDisintegration F ζ hζ R P S U).modulus
      (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U))
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
            ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val))) =
      Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  have hd : (0 : ℝ) < (KPCuspLogShape.dimension F : ℝ) := by
    exact_mod_cast KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex
  have hd2 : (0 : ℝ) < 2 * (KPCuspLogShape.dimension F : ℝ) := by linarith
  have hlog : Real.log Y < 2 * (KPCuspLogShape.dimension F : ℝ) * t := by
    have h1 : Real.log Y < t * (2 * (KPCuspLogShape.dimension F : ℝ)) :=
      (div_lt_iff₀ hd2).mp ht
    linarith [mul_comm t (2 * (KPCuspLogShape.dimension F : ℝ))]
  have hYexp : Y < Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) :=
    (Real.log_lt_iff_lt_exp hY.1).mp hlog
  let r : Set.Ioi Y := ⟨Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t), hYexp⟩
  have hrval : r.val = Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := rfl
  have hlh : KPMsFixedHaarDisintegration.logHeight (F := F) r.val = t := by
    rw [KPMsFixedHaarDisintegration.logHeight, hrval, Real.log_exp]
    exact mul_div_cancel_left₀ t (ne_of_gt hd2)
  have hproj := chart_projection S U j a ε u
  rw [hproj, ha]
  set shift : KPCuspCharts.Shape F :=
    KPMsFixedHaarDisintegration.sectionShape F (nativeFamily F ζ hζ R P).totallyComplex
      ((nativeDisintegration F ζ hζ R P S U).radial.slot)
      ⟨r.val, lt_trans hY.1 r.property⟩ with hS
  let p₀ : KPCuspCharts.Cross F := (p.1, p.2 - shift)
  have hcross : (p₀.1, p₀.2 + shift) = p := by
    apply Prod.ext
    · rfl
    · dsimp only [p₀]; exact sub_add_cancel p.2 shift
  have hcoord : ((p₀.1, p₀.2 + shift),
      KPMsFixedHaarDisintegration.logHeight (F := F) r.val) = (p, t) := by
    rw [hcross, hlh]
  have hchart : (nativeDisintegration F ζ hζ R P S U).chart Y hY
      (⟨j, Quotient.mk _ p₀⟩, r) =
      Quotient.mk _ (KPCuspSiegel.action F
        (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
        (KPCuspCharts.toArch F (p,t)),
        (nativeAtlas F ζ hζ R P S U).representative j.1) := by
    rw [(nativeDisintegration F ζ hζ R P S U).chart_formula Y hY j p₀ r]
    simp only [KPFiniteCuspAtlas.componentMap, KPCuspSiegel.projection,
      Quotient.lift_mk]
    rw [← hS, hcoord]
    rfl
  rw [← hchart, (nativeDisintegration F ζ hζ R P S U).chart_modulus Y hY _ r]

private lemma upper_of_infinity_fixed (b : KPCuspArithmetic.PGL2 F)
    (hb : b • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F) :
    KPCuspArithmetic.IsUpperTriangular F b := by
  simpa using KPMsActualAngularTransitionSource.cusp_fixing_upper (F := F) (KPCuspArithmetic.infinity F) 1 b (by simp) hb

theorem finite_frame (S : NativeRecipe F ζ hζ R P)
    (U : KPMsActualAngularSource.Level F ζ hζ) (g : KPMsActualAngularSource.G F ζ hζ) :
    ∃ (j : Cusp S U) (b : KPCuspArithmetic.PGL2 F)
      (a : KPSmoothActualFlowData.GInfinity F) (ε : rootsOfUnity 3 F)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U)),
      KPCuspArithmetic.IsUpperTriangular F b ∧
      cuspRepresentative S U j * rationalLift F ζ hζ b * g =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
            KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val := by
  obtain ⟨a,c,hg⟩ := KPMsActualCuspSource.arch_finite_factorization F ζ hζ g
  let T := nativeAtlas F ζ hζ R P S U
  obtain ⟨⟨i,q⟩,hq⟩ := T.components.surjective (Quotient.mk _ (KPMsFixedHaarDisintegration.archBasepoint F a,c))
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective q
  rw [T.components_formula] at hq
  obtain ⟨δ,ε,u,hz,hc⟩ := Quotient.exact hq.symm
  change T.representative i = KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ *
    KPCuspGenuineMonodromy.central F ζ hζ ε * c * u.val at hc
  obtain ⟨j,η,hη⟩ := (T.cuspAtlas i).exhaustive (δ • KPCuspArithmetic.infinity F)
  change η.val • (T.cuspAtlas i).cusp j = δ • KPCuspArithmetic.infinity F at hη
  let σ := (T.cuspAtlas i).representative j
  let b := σ⁻¹ * η.val⁻¹ * δ
  have hb : b • KPCuspArithmetic.infinity F = KPCuspArithmetic.infinity F := by
    dsimp [b]
    rw [mul_smul, mul_smul, ← hη, inv_smul_smul,
      ← (T.cuspAtlas i).representative_formula j, inv_smul_smul]
  obtain ⟨θ,v,hv⟩ := KPCuspGenuineMonodromy.finiteComparison_exists F ζ hζ
    (S.atlasLevel (cofinalLevel F ζ hζ U)) (T.representative i) η⁻¹
  let tau := η.val⁻¹ * δ
  obtain ⟨ρ,hρ⟩ := KPMsActualCuspSource.rationalLift_finite_factor F ζ hζ tau
  change rationalLift F ζ hζ tau = _ at hρ
  let a' := KPMsActualCuspSource.archRational F tau * a
  let e := ρ * θ * ε⁻¹
  let w : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U) :=
    ⟨((v * u⁻¹).val : KPFiniteCuspAtlas.FiniteCover F ζ hζ).val, by
      rw [S.level_matching (cofinalLevel F ζ hζ U)]
      exact ⟨(v*u⁻¹).val,(v*u⁻¹).property,rfl⟩⟩
  have hfin : KPCuspGenuineMonodromy.central F ζ hζ ρ *
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ tau * c =
      T.representative i * KPCuspGenuineMonodromy.central F ζ hζ e * (v*u⁻¹).val := by
    have comm : ∀ (e : rootsOfUnity 3 F) (d : KPFiniteCuspAtlas.FiniteCover F ζ hζ),
        KPCuspGenuineMonodromy.central F ζ hζ e * d = d * KPCuspGenuineMonodromy.central F ζ hζ e := by
      intro e d
      apply Subtype.ext
      exact (Subgroup.mem_center_iff.mp
        (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨e,rfl⟩) _).symm
    have hc' : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ * c =
        KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ * T.representative i * u.val⁻¹ := by
      rw [hc, map_inv]
      rw [← comm ε (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ δ)]
      group
    dsimp only [tau,e]
    rw [map_mul]
    rw [mul_assoc, mul_assoc, hc']
    calc
      _ = KPCuspGenuineMonodromy.central F ζ hζ ρ *
          KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
          (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ η.val⁻¹ * T.representative i) * u.val⁻¹ := by
        simp only [← mul_assoc]
        rw [mul_assoc (KPCuspGenuineMonodromy.central F ζ hζ ρ), ← comm ε⁻¹]
        simp only [←mul_assoc]
      _ = _ := by
        rw [show η.val⁻¹ = (η⁻¹).val from rfl, hv]
        simp only [map_mul]
        have h1 : KPCuspGenuineMonodromy.central F ζ hζ ρ *
            KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ * KPCuspGenuineMonodromy.central F ζ hζ θ =
            KPCuspGenuineMonodromy.central F ζ hζ (ρ*θ*ε⁻¹) := by
          rw [← map_mul, ← map_mul]
          congr 1
          exact by ac_rfl
        simp only [← mul_assoc]
        rw [h1, comm]
        simp only [mul_assoc]
        simp only [map_mul,mul_assoc]
        rfl
  refine ⟨⟨i,j⟩,b,a',e,w,upper_of_infinity_fixed b hb,?_⟩
  have htau : cuspRepresentative S U (⟨i,j⟩ : Cusp S U) * rationalLift F ζ hζ b = rationalLift F ζ hζ tau := by
    change rationalLift F ζ hζ σ * rationalLift F ζ hζ b = _
    rw [← KPMsActualAngularTransitionSource.rationalLift_mul]
    congr 1
    dsimp [cuspRepresentative, b, σ, tau, T]
    group
  rw [htau, hg, hρ]
  calc
    _ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a' *
        (((KPCuspGenuineMonodromy.central F ζ hζ ρ * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ tau) * c).val) := by
      rw [show KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a' =
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (KPMsActualCuspSource.archRational F tau) *
          KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a from
          (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1 _ _]
      rw [Subgroup.coe_mul]
      let d := KPCuspGenuineMonodromy.central F ζ hζ ρ * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ tau
      change _ * d.val * (_ * c.val) = (_ * _) * (d.val * c.val)
      rw [mul_assoc, ← mul_assoc d.val, ← (insertion_commutes F ζ hζ a d).eq]
      group
    _ = _ := by
      have hfin' := congrArg Subtype.val hfin
      have hcentre : (KPCuspGenuineMonodromy.central F ζ hζ e).val = KPSmoothLocalQuotientCharts.centreMap F ζ hζ e := rfl
      simp only [Subgroup.coe_mul,hcentre] at hfin'
      simpa only [w,T,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc] using
        congrArg (fun d : KPMsActualAngularSource.G F ζ hζ => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a' * d) hfin'

theorem finite_archProjection (w : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ w.val = 1 := by
  funext v
  rw [KPMsActualCuspSource.projection_compare]
  rw [MonoidHom.mem_ker.mp w.property]
  exact map_one _

theorem norm_centre (g : KPMsActualAngularSource.G F ζ hζ) (ε : rootsOfUnity 3 F) :
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
      (g * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) =
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ) g := by
  let z := KPGlobalCenterRationalCharacter.centralRoot F ζ hζ ε
  have hz : z.val.val = KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε :=
    KPGlobalCenterRationalCharacter.centralRoot_formula F ζ hζ ε
  have hd : KPGlobalTorusFunctionData.delta F ζ hζ z.val = 1 := by
    apply Units.val_injective
    apply NNReal.rpow_left_injective (show (1 / 6 : ℝ) ≠ 0 by norm_num)
    change (KPGlobalCenterRationalCharacter.nu F ζ hζ z.val : ℝ≥0) =
      (1 : ℝ≥0) ^ (1 / 6 : ℝ)
    rw [KPGlobalCenterRationalCharacter.nu_centralRoot]
    simp
  have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
    (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  have he := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul F ζ hζ
    (nativeDatum F ζ hζ) z.val 0 g
  have hc := Subgroup.mem_center_iff.mp
    (KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩) g
  simpa only [hn, mul_one, hd, one_mul, hz, hc] using he

theorem offset_frame (j : Cusp S U) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U)) :
    KPMsAngularSourceRecipe.finiteOffset F ζ hζ (cuspRepresentative S U j)
      (((nativeAtlas F ζ hζ R P S U).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val) =
      cuspOffset F ζ hζ R P S U j := by
  have hu := u.property
  simp only [S.level_matching (cofinalLevel F ζ hζ U)] at hu
  obtain ⟨w, hw, hwu⟩ := hu
  have hp : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ u.val = 1 := by
    rw [← hwu]; exact finite_archProjection w
  have hz := finite_archProjection (KPCuspGenuineMonodromy.central F ζ hζ ε)
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
    (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) = 1 at hz
  have hf : KPMsAngularSourceRecipe.finiteComponent F ζ hζ
      ((cuspRepresentative S U j)⁻¹ *
        (((nativeAtlas F ζ hζ R P S U).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) =
      KPMsAngularSourceRecipe.finiteComponent F ζ hζ
        ((cuspRepresentative S U j)⁻¹ *
          ((nativeAtlas F ζ hζ R P S U).representative j.1).val) *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val := by
    unfold KPMsAngularSourceRecipe.finiteComponent
    simp only [map_mul, hz, hp, mul_one]
    group
  apply Subtype.ext
  change ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
    (KPMsAngularSourceRecipe.finiteComponent F ζ hζ _) : ℝ≥0) : ℝ) = _
  rw [hf, KPShift81CoherentLevel.norm_right_level, norm_centre]
  rfl

theorem frame_norm (j : Cusp S U)
    (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
    (t : ℝ) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ U))
    (ha : KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F
      (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
      (KPCuspCharts.toArch F (p,t))) :
    ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
      ((cuspRepresentative S U j)⁻¹ *
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S U).representative j.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) : ℝ≥0) : ℝ) =
      (cuspOffset F ζ hζ R P S U j).val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
  have he := S.height_normalized (cofinalLevel F ζ hζ U) j a p t ε u ha
  dsimp only at he
  rw [offset_frame S U j ε u] at he
  simpa only [KPMsAngularSourceRecipe.frame, mul_assoc] using he

theorem radius_eq_offset_modulus (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y)
    (x : X F ζ hζ) (hx : x ∈ cuspEnd S U j Y) :
    (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j)
      (cuspLift S U j Y x)).val = (cuspOffset F ζ hζ R P S U j).val *
        (nativeDisintegration F ζ hζ R P S U).modulus (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x) := by
  have hg := cuspLift_frame S U j Y x hx
  obtain ⟨a,p,t,ε,u,ht,ha,he⟩ := hg.2
  have hm := spherical_modulus_of_cusp_basepoint S U j Y hY a p t ε u ht ha
  rw [← he, hg.1] at hm
  rw [hm]
  change ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
    ((cuspRepresentative S U j)⁻¹ * cuspLift S U j Y x) : ℝ≥0) : ℝ) = _
  rw [he]
  exact frame_norm S U j a p t ε u ha

theorem cuspRadius_continuousOn (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y) :
    ContinuousOn (fun x => (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j) (cuspLift S U j Y x)).val) (cuspEnd S U j Y) := by
  letI : IsTopologicalGroup (KPMsActualAngularSource.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hq : Continuous (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) := continuous_quotient_mk'
  have hqo : IsOpenMap (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) := isOpenMap_quotient_mk'_mul
  have hs : ∀ x ∈ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ '' fullCuspDomain S U j Y,
      cuspLift S U j Y x ∈ fullCuspDomain S U j Y ∧
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (cuspLift S U j Y x) = x := by
    intro x hx
    rw [quotientMap_image_fullCuspDomain S U j Y hY] at hx
    exact ⟨cuspLift_mem_fullCuspDomain S U j Y x hx, cuspLift_quotient S U j Y x⟩
  have hfi : ∀ a ∈ fullCuspDomain S U j Y, ∀ b ∈ fullCuspDomain S U j Y,
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ a =
        KPSmoothLocalQuotientCharts.quotientMap F ζ hζ b →
      (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j) a).val =
        (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j) b).val := by
    intro a ha b hb he
    obtain ⟨η,rfl⟩ := (full_quotient_eq_iff_rational_left a b).mp he
    obtain ⟨a₁,p₁,t₁,ε₁,u₁,ht₁,ha₁,he₁⟩ := ha
    obtain ⟨a₂,p₂,t₂,ε₂,u₂,ht₂,ha₂,he₂⟩ := hb
    have hfix := high_frame_transition_fixes_cusp S U j Y hY a₁ a₂ p₁ p₂ t₁ t₂
      ε₁ ε₂ u₁ u₂ ht₁ ht₂ ha₁ ha₂ η (he₁ ▸ he₂)
    let σ := ((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2
    obtain ⟨y,x,hupper⟩ := rational_upper_literal_factorization F ζ hζ (σ⁻¹ * η * σ)
      (KPMsActualAngularTransitionSource.cusp_fixing_upper F _ σ η
        (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative_formula j.2) hfix)
    have hframe : (cuspRepresentative S U j)⁻¹ * (KPMsActualCuspSource.rationalLift F ζ hζ η * a) =
        ((KPGlobalTorusFunctionData.s F ζ hζ y).val * KPGlobalTorusFunctionData.N F ζ hζ x) *
          ((cuspRepresentative S U j)⁻¹ * a) := by
      rw [← hupper, KPMsActualAngularTransitionSource.rationalLift_mul, KPMsActualAngularTransitionSource.rationalLift_mul, KPMsActualAngularTransitionSource.rationalLift_inv]
      dsimp [σ, cuspRepresentative]
      group
    change ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
      ((cuspRepresentative S U j)⁻¹ * a) : ℝ≥0) : ℝ) = _
    rw [show (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j)
      (KPMsActualCuspSource.rationalLift F ζ hζ η * a)).val =
      ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
        ((cuspRepresentative S U j)⁻¹ * (KPMsActualCuspSource.rationalLift F ζ hζ η * a)) : ℝ≥0) : ℝ) from rfl,
      hframe, KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul,
      KPGlobalTorusBorelNormTwistTransport.delta_rational, one_mul]
  have hf : Continuous (fun a : KPMsActualAngularSource.G F ζ hζ =>
      (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j) a).val) :=
    (KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_iwasawaNorm_continuous
      F ζ hζ (nativeDatum F ζ hζ)).comp (by fun_prop)
  have hc := continuousOn_section_of_fiber_invariance hq hqo
    (isOpen_fullCuspDomain S U j Y) hs hf.continuousOn hfi
  rw [quotientMap_image_fullCuspDomain S U j Y hY] at hc
  exact hc

theorem fullCoordinate_continuousOn (j : Cusp S U) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y) :
    ContinuousOn (fullCoordinate F ζ hζ R P S U j Y)
      (cuspEnd S U j (Y / (cuspOffset F ζ hζ R P S U j).val)) :=
  cuspFullAngular_continuousOn S U j _ (hY j)

theorem modulus_continuousOn (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y) :
    ContinuousOn (fun x => (nativeDisintegration F ζ hζ R P S U).modulus
      (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x)) (cuspEnd S U j Y) := by
  apply ((cuspRadius_continuousOn S U j Y hY).div_const
    (cuspOffset F ζ hζ R P S U j).val).congr
  intro x hx
  dsimp only
  rw [radius_eq_offset_modulus S U j Y hY x hx,
    mul_div_cancel_left₀ _ (ne_of_gt (cuspOffset F ζ hζ R P S U j).property)]

theorem cuspShell_measurable (j : Cusp S U) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y) :
    MeasurableSet (cuspShell F ζ hζ R P S U j Y) := by
  have hm := ((nativeDisintegration F ζ hζ R P S U).measurable_modulus.comp
    (P.continuous (S.atlasLevel (cofinalLevel F ζ hζ U))).measurable) (measurableSet_Ioc (a := Y / (cuspOffset F ζ hζ R P S U j).val)
      (b := 2 * Y / (cuspOffset F ζ hζ R P S U j).val))
  exact (cuspEnd_isOpen S U j _ (hY j)).measurableSet.inter hm

theorem fullCoordinate_aemeasurable (j : Cusp S U) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y) :
    AEMeasurable (fullCoordinate F ζ hζ R P S U j Y)
      (R.quotientHaar.restrict (cuspShell F ζ hζ R P S U j Y)) := by
  letI : BorelSpace (FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩
  exact ((fullCoordinate_continuousOn S U j Y hY).mono Set.inter_subset_left).aemeasurable
    (cuspShell_measurable S U j Y hY)

theorem shell_reaches (S : NativeRecipe F ζ hζ R P)
    (U : KPMsActualAngularSource.Level F ζ hζ) (Y r₀ : ℝ)
    (hYpos : 0 < Y) (hY : OffsetAdmissible F ζ hζ R P S U Y)
    (hr : Y < r₀ ∧ r₀ < 2 * Y) (q : FullOmega F ζ hζ (nativeDatum F ζ hζ)) :
    ∃ (j : NativeCusp F ζ hζ R P S U) (x : X F ζ hζ),
      x ∈ cuspEnd S U j (Y / (cuspOffset F ζ hζ R P S U j).val) ∧
      Y / (cuspOffset F ζ hζ R P S U j).val <
        (nativeDisintegration F ζ hζ R P S U).modulus (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x) ∧
      (nativeDisintegration F ζ hζ R P S U).modulus (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x) <
        2 * Y / (cuspOffset F ζ hζ R P S U j).val ∧
      (nativeDisintegration F ζ hζ R P S U).modulus
        (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x) =
          r₀ / (cuspOffset F ζ hζ R P S U j).val ∧
      fullCoordinate F ζ hζ R P S U j Y x = q := by
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
  let B := (nativeDisintegration F ζ hζ R P S U).radial
  let r : KPMsFixedHaarDisintegration.Radius := ⟨r₀, lt_trans hYpos hr.1⟩
  let t₀ := KPGlobalTorusFunctionData.torusArchChart F ζ hζ (KPMsFixedHaarDisintegration.positiveSlots F B.slot r)
  let v := KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot r * g.val
  have hdelt : ((KPGlobalTorusFunctionData.delta F ζ hζ t₀ : ℝ≥0) : ℝ) = r.val := by
    change ((KPGlobalTorusFunctionData.ideleAbs F
      (KPGlobalTorusFunctionData.p F ζ hζ t₀) : ℝ≥0) : ℝ) = _
    rw [B.lift_ratio, B.ell_norm]
  have hvnorm : ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ) v : ℝ≥0) : ℝ) = r.val := by
    have hn : KPGlobalTorusFunctionData.N F ζ hζ 0 = 1 :=
      (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
    have hm := KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul F ζ hζ (nativeDatum F ζ hζ) t₀ 0 g.val
    simp only [hn, mul_one, g.property] at hm
    exact (congrArg (fun n : (ℝ≥0)ˣ => ((n : ℝ≥0) : ℝ)) hm).trans hdelt
  obtain ⟨j,b,a,ε,u,hb,he⟩ := finite_frame S U v
  obtain ⟨y,z,hb'⟩ := rational_upper_literal_factorization F ζ hζ b hb
  let σ := cuspRepresentative S U j
  let h := σ * rationalLift F ζ hζ b * v
  have hframe : σ⁻¹ * h = (KPGlobalTorusFunctionData.s F ζ hζ y).val * KPGlobalTorusFunctionData.N F ζ hζ z * v := by
    dsimp only [h]
    rw [hb']
    group
  have hnorm : ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ) (σ⁻¹*h) : ℝ≥0) : ℝ) = r.val := by
    rw [hframe, KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul,
      KPGlobalTorusBorelNormTwistTransport.delta_rational, one_mul]
    exact hvnorm
  let Z := Y / (cuspOffset F ζ hζ R P S U j).val
  have hZ := hY j
  let σ₀ := ((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2
  let c := (KPCuspCharts.toArchHomeomorph F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)).symm
    (KPCuspSiegel.action F σ₀⁻¹ (KPMsFixedHaarDisintegration.archBasepoint F a))
  have hc : KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F σ₀ (KPCuspCharts.toArch F c) := by
    have hc₀ : KPCuspCharts.toArch F c = KPCuspSiegel.action F σ₀⁻¹ (KPMsFixedHaarDisintegration.archBasepoint F a) :=
      (KPCuspCharts.toArchHomeomorph F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)).apply_symm_apply _
    rw [hc₀]
    exact (smul_inv_smul σ₀ _).symm
  have hnsource : r.val = (cuspOffset F ζ hζ R P S U j).val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * c.2) := by
    apply hnorm.symm.trans
    dsimp only [h, σ]
    rw [he]
    exact frame_norm S U j a c.1 c.2 ε u hc
  have hd : 0 < 2 * (KPCuspLogShape.dimension F : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex))
  have ht : KPMsFixedHaarDisintegration.logHeight (F := F) Z < c.2 := by
    rw [KPMsFixedHaarDisintegration.logHeight,div_lt_iff₀ hd]
    have hzexp : Z < Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * c.2) := by
      apply (div_lt_iff₀ (cuspOffset F ζ hζ R P S U j).property).mpr
      rw [mul_comm, ← hnsource]
      exact hr.1
    rw [← Real.exp_log (show 0 < Z from hZ.1)] at hzexp
    simpa only [mul_comm] using Real.exp_lt_exp.mp hzexp
  have hh : h ∈ fullCuspDomain S U j Z := ⟨a,c.1,c.2,ε,u,ht,hc,he⟩
  let x := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ h
  have hx : x ∈ cuspEnd S U j Z := quotientMap_mem_cuspEnd_of_mem_fullCuspDomain S U j Z h hh
  have hbmem := cuspLift_mem_fullCuspDomain S U j Z x hx
  have heq : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ h =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (cuspLift S U j Z x) := (cuspLift_quotient S U j Z x).symm
  have hang := actual_full_frame_invariant S U j Z hZ h (cuspLift S U j Z x) hh hbmem heq
  have hm := spherical_modulus_of_cusp_basepoint S U j Z hZ a c.1 c.2 ε u ht hc
  rw [← he] at hm
  have hmod : (nativeDisintegration F ζ hζ R P S U).modulus
      (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x) = r.val / (cuspOffset F ζ hζ R P S U j).val := by
    rw [hm, hnsource, mul_div_cancel_left₀ _ (ne_of_gt (cuspOffset F ζ hζ R P S U j).property)]
  have hang₀ := framedFullAngular_upper_transition F ζ hζ (nativeDatum F ζ hζ) B σ (σ*v) h y z (by
    simpa only [inv_mul_cancel_left] using hframe)
  have hangg : framedFullAngular F ζ hζ (nativeDatum F ζ hζ) B σ (σ*v) = Quotient.mk _ g := by
    unfold framedFullAngular framedNormOne framedNormalization
    congr 1
    apply Subtype.ext
    simp only [inv_mul_cancel_left]
    have hr₀ : framedRadius F ζ hζ (nativeDatum F ζ hζ) σ (σ*v) = r := by
      apply Subtype.ext
      simpa only [framedRadius,inv_mul_cancel_left] using hvnorm
    change (KPMsFixedHaarDisintegration.radialSection F ζ hζ B.slot
      (framedRadius F ζ hζ (nativeDatum F ζ hζ) σ (σ*v)))⁻¹ * v = g.val
    rw [hr₀]
    dsimp [v]
    group
  have hfull : fullCoordinate F ζ hζ R P S U j Y x = Quotient.mk _ g := by
    change framedFullAngular F ζ hζ (nativeDatum F ζ hζ) B σ (cuspLift S U j Z x) = _
    exact hang.symm.trans (hang₀.trans hangg)
  refine ⟨j, x, hx, ?_, ?_, hmod, hfull⟩
  · rw [hmod]; exact (div_lt_div_iff_of_pos_right (cuspOffset F ζ hζ R P S U j).property).mpr hr.1
  · rw [hmod]; exact (div_lt_div_iff_of_pos_right (cuspOffset F ζ hζ R P S U j).property).mpr hr.2

theorem cusp_mass_pos (j : Cusp S U) (Y : ℝ)
    (hYpos : 0 < Y) (hY : OffsetAdmissible F ζ hζ R P S U Y)
    (E : Set (FullOmega F ζ hζ (nativeDatum F ζ hζ))) (hE : IsOpen E)
    (x : X F ζ hζ)
    (hx : x ∈ cuspEnd S U j (Y / (cuspOffset F ζ hζ R P S U j).val))
    (hr : Y / (cuspOffset F ζ hζ R P S U j).val <
        (nativeDisintegration F ζ hζ R P S U).modulus (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x) ∧
      (nativeDisintegration F ζ hζ R P S U).modulus (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) x) <
        2 * Y / (cuspOffset F ζ hζ R P S U j).val)
    (hEx : fullCoordinate F ζ hζ R P S U j Y x ∈ E) :
    0 < (ENNReal.ofReal (2 * Y) • Measure.map (fullCoordinate F ζ hζ R P S U j Y)
      (R.quotientHaar.restrict (cuspShell F ζ hζ R P S U j Y))) E := by
  letI : BorelSpace (FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩
  letI : R.quotientHaar.IsOpenPosMeasure :=
    (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1
  let Z := Y / (cuspOffset F ζ hζ R P S U j).val
  let m := fun z => (nativeDisintegration F ζ hζ R P S U).modulus
    (P.projection (S.atlasLevel (cofinalLevel F ζ hζ U)) z)
  let A := cuspEnd S U j Z ∩ m ⁻¹' Set.Ioo Z (2 * Y / (cuspOffset F ζ hζ R P S U j).val)
  have hopenA : IsOpen A := (modulus_continuousOn S U j Z (hY j)).isOpen_inter_preimage
    (cuspEnd_isOpen S U j Z (hY j)) isOpen_Ioo
  let T := A ∩ fullCoordinate F ζ hζ R P S U j Y ⁻¹' E
  have hopen : IsOpen T := ((fullCoordinate_continuousOn S U j Y hY).mono
    Set.inter_subset_left).isOpen_inter_preimage hopenA hE
  have hpos : 0 < R.quotientHaar T := hopen.measure_pos _ ⟨x, ⟨⟨hx, hr⟩, hEx⟩⟩
  have hsub : T ⊆ fullCoordinate F ζ hζ R P S U j Y ⁻¹' E ∩ cuspShell F ζ hζ R P S U j Y := by
    rintro z ⟨⟨hz, hzr⟩, hzE⟩
    exact ⟨hzE, hz, hzr.1, hzr.2.le⟩
  rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable
    (fullCoordinate_aemeasurable S U j Y hY) hE.measurableSet,
    Measure.restrict_apply' (cuspShell_measurable S U j Y hY), smul_eq_mul]
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hYpos),
    lt_of_lt_of_le hpos (measure_mono hsub)⟩

end FullSupportGeometry

open KPMsActualAngularSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (S : NativeRecipe F ζ hζ R P) (V : Level F ζ hζ)

theorem full_shell_reaches (Y r : ℝ) (hYpos : 0 < Y)
    (hY : OffsetAdmissible F ζ hζ R P S V Y) (hr : Y < r ∧ r < 2 * Y)
    (q : FullOmega F ζ hζ (nativeDatum F ζ hζ)) :
    ∃ (j : NativeCusp F ζ hζ R P S V) (x : KPSmoothLocalQuotientCharts.X F ζ hζ),
      x ∈ cuspShell F ζ hζ R P S V j Y ∧
      (nativeDisintegration F ζ hζ R P S V).modulus
        (P.projection (S.atlasLevel (cofinalLevel F ζ hζ V)) x) =
          r / (cuspOffset F ζ hζ R P S V j).val ∧
      fullCoordinate F ζ hζ R P S V j Y x = q := by
  obtain ⟨j,x,hx,hlo,hhi,hm,hq⟩ := FullSupportGeometry.shell_reaches S V Y r hYpos hY hr q
  exact ⟨j,x,⟨hx,hlo,hhi.le⟩,hm,hq⟩

theorem fullShell_support (Y : ℝ) (hY : OffsetAdmissible F ζ hζ R P S V Y) :
    (fullShell F ζ hζ R P S V Y).IsOpenPosMeasure := by
  refine ⟨?_⟩
  intro E hE hNE
  obtain ⟨q,hq⟩ := hNE
  obtain ⟨g,hg⟩ := Quotient.mk_surjective q
  obtain ⟨j₀,b,a,ε,u,hb,he⟩ := FullSupportGeometry.finite_frame S V g.val
  have hYpos : 0 < Y := (div_pos_iff_of_pos_right (cuspOffset F ζ hζ R P S V j₀).property).mp (hY j₀).1
  obtain ⟨j,x,hx,hlo,hhi,hm,hxq⟩ := FullSupportGeometry.shell_reaches S V Y (3*Y/2)
    hYpos hY (by constructor <;> linarith) q
  have hp := FullSupportGeometry.cusp_mass_pos S V j Y hYpos hY E hE x hx ⟨hlo,hhi⟩ (hxq.symm ▸ hq)
  apply ne_of_gt
  apply lt_of_lt_of_le hp
  rw [fullShell, Measure.finsetSum_apply]
  exact Finset.single_le_sum
    (f := fun k : NativeCusp F ζ hζ R P S V =>
      (ENNReal.ofReal (2 * Y) • Measure.map (fullCoordinate F ζ hζ R P S V k Y)
        (R.quotientHaar.restrict (cuspShell F ζ hζ R P S V k Y))) E)
    (fun k _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ j)

end DedekindZetaZeroFree.KPMsNativeOffsetMass

namespace DedekindZetaZeroFree.KPMsNativeOffsetMass.FullSupportProof
open KPMsActualAngularSource
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}

theorem finiteOffset_right_center_level
    (S : NativeRecipe F ζ hζ R P)
    (V : KPMsActualAngularSource.Level F ζ hζ) (σ f : KPMsActualAngularSource.G F ζ hζ) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
    KPMsAngularSourceRecipe.finiteOffset F ζ hζ σ
      (f * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val) =
        KPMsAngularSourceRecipe.finiteOffset F ζ hζ σ f := by
  have hu : u.val ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    have hm := u.property
    simp only [S.level_matching (cofinalLevel F ζ hζ V)] at hm
    obtain ⟨v,hv,he⟩ := hm
    rw [← he]
    exact v.property
  have hp := FullSupportGeometry.finite_archProjection (ζ := ζ) (hζ := hζ) ⟨u.val,hu⟩
  have he := FullSupportGeometry.finite_archProjection (ζ := ζ) (hζ := hζ)
    (KPCuspGenuineMonodromy.central F ζ hζ ε)
  change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
    (KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε) = 1 at he
  have hf : KPMsAngularSourceRecipe.finiteComponent F ζ hζ
      (σ⁻¹ * (f * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val)) =
        KPMsAngularSourceRecipe.finiteComponent F ζ hζ (σ⁻¹*f) *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val := by
    unfold KPMsAngularSourceRecipe.finiteComponent
    simp only [map_mul,he,hp,mul_one]
    group
  apply Subtype.ext
  change ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
    (KPMsAngularSourceRecipe.finiteComponent F ζ hζ _) : ℝ≥0) : ℝ) = _
  rw [hf,KPShift81CoherentLevel.norm_right_level,FullSupportGeometry.norm_centre]
  rfl

end DedekindZetaZeroFree.KPMsNativeOffsetMass.FullSupportProof

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.OffsetTransport
section







noncomputable section
open scoped Classical NumberField Topology NNReal ENNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFullDomain → nativeFullDomain
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming nativeFrameInvariant → nativeFrameInvariant
open _root_.DedekindZetaZeroFree.KPMsNativeOffsetMass.CoordinateProof renaming actualFrame_spec → actualFrame_spec

theorem cuspOffset_right_center_cofinal
    (S : NativeRecipe F ζ hζ R P) (V : KPMsActualAngularSource.Level F ζ hζ)
    (j : NativeCusp F ζ hζ R P S V) (ε : rootsOfUnity 3 F)
    (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)) :
    KPMsAngularSourceRecipe.finiteOffset F ζ hζ
      (KPMsActualCuspSource.rationalLift F ζ hζ
        (((nativeAtlas F ζ hζ R P S V).cuspAtlas j.1).representative j.2))
      (((nativeAtlas F ζ hζ R P S V).representative j.1).val *
        KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val) =
      cuspOffset F ζ hζ R P S V j :=
  FullSupportProof.finiteOffset_right_center_level S V _ _ ε u

theorem offset_shell_lintegral (d : ℕ) (hd : 0 < d)
    (c : ℝ) (hc : 0 < c) (Y : ℝ) (hY : 0 < Y) (a : ℝ≥0∞) :
    ENNReal.ofReal (2 * Y) *
      (∫⁻ t in Set.Ioi (Real.log (Y / c) / (2 * (d : ℝ))),
        if c * Real.exp (2 * (d : ℝ) * t) ≤ 2 * Y then a else 0
        ∂KPCuspCharts.radialMeasure d) =
      ENNReal.ofReal (c / (2 * (d : ℝ))) * a := by
  have hh := KPMsOffsetRadialCoarea.offset_radial_lintegral d hd c hc Y hY
    ((Set.Ioc Y (2 * Y)).indicator (fun _ => a))
  have hleft : (∫⁻ r in Set.Ioi Y, (Set.Ioc Y (2 * Y)).indicator (fun _ => a) r
      ∂KPMsFixedHaar.radialMeasure) = (ENNReal.ofReal (2 * Y))⁻¹ * a := by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, lintegral_const,
      Measure.restrict_apply_univ, KPMsFixedHaar.RadialIntegrationSteps.radial_shell Y hY,
      mul_comm]
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [hleft] at hh
  have htest : (∫⁻ t in Set.Ioi (Real.log (Y / c) / (2 * (d : ℝ))),
      (Set.Ioc Y (2 * Y)).indicator (fun _ => a) (c * Real.exp (2 * (d : ℝ) * t))
      ∂KPCuspCharts.radialMeasure d) =
      ∫⁻ t in Set.Ioi (Real.log (Y / c) / (2 * (d : ℝ))),
        if c * Real.exp (2 * (d : ℝ) * t) ≤ 2 * Y then a else 0
        ∂KPCuspCharts.radialMeasure d := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hr : Y < c * Real.exp (2 * (d : ℝ) * t) := by
      have hq : 0 < 2 * (d : ℝ) := by positivity
      have hl : Real.log (Y / c) < 2 * (d : ℝ) * t := by
        simpa only [mul_comm] using (div_lt_iff₀ hq).mp ht
      have he := Real.exp_lt_exp.mpr hl
      rw [Real.exp_log (div_pos hY hc)] at he
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp he
    simp [Set.indicator, Set.mem_Ioc, hr]
  rw [htest] at hh
  rw [hh]
  have h2 : ENNReal.ofReal (2 * Y) ≠ 0 := by positivity
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (2 * Y)), mul_assoc,
    ENNReal.mul_inv_cancel_left h2 ENNReal.ofReal_ne_top]

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspShells.LevelTransport
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.KPMsNativeOffsetMass
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (S : NativeRecipe F ζ hζ R P)

namespace CrossLevelProof
open KPMsActualAngularSource KPMsActualAngularDescentSource KPMsActualAngularTransitionSource
open KPMsActualCuspSource
open FullSupportGeometry
open _root_.DedekindZetaZeroFree.KPMsActualAngularCrossLevelFrameSource renaming frame_change_full_angular → frame_change_full_angular
open _root_.DedekindZetaZeroFree.KPMsActualAngularCrossLevelFrameSource renaming all_level_radial_slot_eq → all_level_radial_slot_eq
open _root_.DedekindZetaZeroFree.KPMsActualAngularCrossLevelFrameSource renaming framed_iwasawaNorm_eq_of_delta_one → framed_iwasawaNorm_eq_of_delta_one
local instance : MulAction (KPCuspArithmetic.PGL2 F) (KPArch.Space (KPCuspLogShape.dimension F)) :=
  KPCuspSiegel.instMulActionPGL2SpaceDimension F
variable (U V : KPMsActualAngularSource.Level F ζ hζ)
private theorem nativeFrameTransport
    (j : Cusp S U) (g : KPMsActualAngularSource.G F ζ hζ) :
    ∃ (k : Cusp S V) (h : KPMsActualAngularSource.G F ζ hζ),
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g =
        KPSmoothLocalQuotientCharts.quotientMap F ζ hζ h ∧
      framedFullAngular F ζ hζ (nativeDatum F ζ hζ) (nativeDisintegration F ζ hζ R P S U).radial
        (cuspRepresentative S U j) g =
        framedFullAngular F ζ hζ (nativeDatum F ζ hζ) (nativeDisintegration F ζ hζ R P S V).radial
          (cuspRepresentative S V k) h ∧
      (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j) g).val =
        (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S V k) h).val ∧
      ∃ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
        (t : ℝ) (ε : rootsOfUnity 3 F)
        (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ (cofinalLevel F ζ hζ V)),
        KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F
          (((nativeAtlas F ζ hζ R P S V).cuspAtlas k.1).representative k.2)
          (KPCuspCharts.toArch F (p,t)) ∧
        h = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
          ((nativeAtlas F ζ hζ R P S V).representative k.1).val *
          KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val := by
  let σ := cuspRepresentative S U j
  obtain ⟨k,b,a,ε,u,hb,he⟩ := finite_frame S V (σ⁻¹ * g)
  let τ := cuspRepresentative S V k
  let h := τ * rationalLift F ζ hζ b * (σ⁻¹ * g)
  obtain ⟨y,n,hy⟩ := rational_upper_literal_factorization F ζ hζ b hb
  have hframe : τ⁻¹ * h = (KPGlobalTorusFunctionData.s F ζ hζ y).val *
      KPGlobalTorusFunctionData.N F ζ hζ n * (σ⁻¹ * g) := by
    dsimp only [h]
    rw [hy]
    group
  have hq : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g =
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ h := by
    let δ := (((nativeAtlas F ζ hζ R P S V).cuspAtlas k.1).representative k.2) * b *
      (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)⁻¹
    apply (full_quotient_eq_iff_rational_left (F := F) (ζ := ζ) (hζ := hζ) g h).mpr
    refine ⟨δ, ?_⟩
    dsimp only [h,τ,σ,FullSupportGeometry.cuspRepresentative,δ]
    rw [KPMsActualAngularTransitionSource.rationalLift_mul,KPMsActualAngularTransitionSource.rationalLift_mul,KPMsActualAngularTransitionSource.rationalLift_inv]
    group
  let c := (KPCuspCharts.toArchHomeomorph F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)).symm
    (KPCuspSiegel.action F (((nativeAtlas F ζ hζ R P S V).cuspAtlas k.1).representative k.2)⁻¹
      (KPMsFixedHaarDisintegration.archBasepoint F a))
  have hc : KPMsFixedHaarDisintegration.archBasepoint F a = KPCuspSiegel.action F
      (((nativeAtlas F ζ hζ R P S V).cuspAtlas k.1).representative k.2) (KPCuspCharts.toArch F c) := by
    have hc₀ : KPCuspCharts.toArch F c = _ :=
      (KPCuspCharts.toArchHomeomorph F (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)).apply_symm_apply _
    rw [hc₀]
    exact (smul_inv_smul (((nativeAtlas F ζ hζ R P S V).cuspAtlas k.1).representative k.2)
      (KPMsFixedHaarDisintegration.archBasepoint F a)).symm
  refine ⟨k,h,hq,?_,?_,a,c.1,c.2,ε,u,hc,he⟩
  · exact (frame_change_full_angular (nativeDatum F ζ hζ) _ _ (all_level_radial_slot_eq (nativeFamily F ζ hζ R P) (S.atlasLevel (cofinalLevel F ζ hζ U)) (S.atlasLevel (cofinalLevel F ζ hζ V)))
      σ τ g h y n hframe).symm
  · have hr := framed_iwasawaNorm_eq_of_delta_one (D := (nativeDatum F ζ hζ)) 1
      (σ⁻¹*g) (τ⁻¹*h) _ n (by simpa only [inv_one,one_mul] using hframe)
      (KPGlobalTorusBorelNormTwistTransport.delta_rational F ζ hζ y)
    simpa only [framedRadius,inv_one,one_mul] using
      (congrArg (fun r : (ℝ≥0)ˣ => ((r : ℝ≥0) : ℝ)) hr).symm

private theorem frameCoordinate (j : Cusp S U) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y)
    (g : KPMsActualAngularSource.G F ζ hζ)
    (hg : g ∈ fullCuspDomain S U j (Y / (cuspOffset F ζ hζ R P S U j).val)) :
    fullCoordinate F ζ hζ R P S U j Y (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) =
      framedFullAngular F ζ hζ (nativeDatum F ζ hζ)
        (nativeDisintegration F ζ hζ R P S U).radial (cuspRepresentative S U j) g := by
  let x := KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g
  have hx := quotientMap_mem_cuspEnd_of_mem_fullCuspDomain S U j _ g hg
  have hb := cuspLift_mem_fullCuspDomain S U j _ x hx
  have hq := (cuspLift_quotient S U j (Y / (cuspOffset F ζ hζ R P S U j).val) x).symm
  exact (actual_full_frame_invariant S U j _ (hY j) g _ hg hb hq).symm

private theorem pointTransport (j : Cusp S U) (Y : ℝ)
    (hU : OffsetAdmissible F ζ hζ R P S U Y)
    (hV : OffsetAdmissible F ζ hζ R P S V Y)
    (x : KPSmoothLocalQuotientCharts.X F ζ hζ)
    (hx : x ∈ cuspShell F ζ hζ R P S U j Y) :
    ∃ k : Cusp S V, x ∈ cuspShell F ζ hζ R P S V k Y ∧
      fullCoordinate F ζ hζ R P S U j Y x = fullCoordinate F ζ hζ R P S V k Y x := by
  let z := Y / (cuspOffset F ζ hζ R P S U j).val
  let g := cuspLift S U j z x
  have hg : g ∈ fullCuspDomain S U j z := cuspLift_mem_fullCuspDomain S U j z x hx.1
  have hqx : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g = x := cuspLift_quotient S U j z x
  have hrad := radius_eq_offset_modulus S U j z (hU j) x hx.1
  have hr : Y < (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j) g).val ∧
      (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S U j) g).val ≤ 2 * Y := by
    rw [hrad]
    constructor
    · exact (div_lt_iff₀ (cuspOffset F ζ hζ R P S U j).property).mp hx.2.1 |>.trans_eq (mul_comm _ _)
    · simpa only [mul_comm] using (le_div_iff₀ (cuspOffset F ζ hζ R P S U j).property).mp hx.2.2
  obtain ⟨k,h,hq,hang,hrad',a,p,t,ε,u,ha,he⟩ := nativeFrameTransport F ζ hζ R P S U V j g
  have hn : (framedRadius F ζ hζ (nativeDatum F ζ hζ) (cuspRepresentative S V k) h).val =
      (cuspOffset F ζ hζ R P S V k).val * Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
    change ((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ (nativeDatum F ζ hζ)
      ((cuspRepresentative S V k)⁻¹ * h) : ℝ≥0) : ℝ) = _
    rw [he]
    exact frame_norm S V k a p t ε u ha
  have ht : KPMsFixedHaarDisintegration.logHeight (F := F)
      (Y / (cuspOffset F ζ hζ R P S V k).val) < t := by
    have hl := hr.1
    rw [hrad',hn] at hl
    have hr' : Y / (cuspOffset F ζ hζ R P S V k).val <
        Real.exp (2 * (KPCuspLogShape.dimension F : ℝ) * t) := by
      exact (div_lt_iff₀ (cuspOffset F ζ hζ R P S V k).property).mpr (by simpa only [mul_comm] using hl)
    have hd : 0 < 2 * (KPCuspLogShape.dimension F : ℝ) :=
      mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex))
    apply (div_lt_iff₀ hd).mpr
    simpa only [mul_comm] using (Real.log_lt_iff_lt_exp (hV k).1).mpr hr'
  have hh : h ∈ fullCuspDomain S V k (Y / (cuspOffset F ζ hζ R P S V k).val) :=
    ⟨a,p,t,ε,u,ht,ha,he⟩
  have hhx : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ h = x := hq.symm.trans hqx
  have hxend := quotientMap_mem_cuspEnd_of_mem_fullCuspDomain S V k _ h hh
  rw [hhx] at hxend
  have hmod := spherical_modulus_of_cusp_basepoint S V k _ (hV k) a p t ε u ht ha
  rw [← he,hhx] at hmod
  refine ⟨k,⟨hxend,?_⟩,?_⟩
  · change _ < _ ∧ _ ≤ _
    rw [hmod]
    constructor
    · exact (Real.log_lt_iff_lt_exp (hV k).1).mp ((div_lt_iff₀ (by
        exact mul_pos (by norm_num) (Nat.cast_pos.mpr (KPCuspLogShape.dimension_pos F (nativeFamily F ζ hζ R P).totallyComplex)))).mp ht |>.trans_eq (mul_comm _ _))
    · apply (le_div_iff₀ (cuspOffset F ζ hζ R P S V k).property).mpr
      have hle := hr.2
      rw [hrad',hn] at hle
      simpa only [mul_comm] using hle
  · have hsrc := frameCoordinate F ζ hζ R P S U j Y hU g hg
    have htgt := frameCoordinate F ζ hζ R P S V k Y hV h hh
    rw [hqx] at hsrc
    rw [hhx] at htgt
    exact hsrc.trans (hang.trans htgt.symm)
private theorem endSet_mono_threshold (j : Cusp S U) (Y : ℝ)
    (hY : KPMsFixedHaarDisintegration.AdmissibleCutoff (nativeAtlas F ζ hζ R P S U) Y) :
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ U))
        ((nativeAtlas F ζ hζ R P S U).representative j.1))
      (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
      (KPMsFixedHaarDisintegration.logHeight (F := F) Y) ⊆
    KPFiniteCuspAtlas.endSet F
      (KPCuspGenuineMonodromy.Component F ζ hζ (S.atlasLevel (cofinalLevel F ζ hζ U))
        ((nativeAtlas F ζ hζ R P S U).representative j.1))
      (((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2)
      ((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).threshold := by
  rintro x ⟨w, hw, rfl⟩
  obtain ⟨v, hv, rfl⟩ := hw
  refine ⟨(((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).representative j.2) • v, ?_, rfl⟩
  refine ⟨v, ?_, rfl⟩
  have hT : ((nativeAtlas F ζ hζ R P S U).cuspAtlas j.1).threshold ≤
      KPMsFixedHaarDisintegration.logHeight (F := F) Y := by
    rw [(nativeAtlas F ζ hζ R P S U).common_threshold]
    exact hY.2
  exact lt_of_le_of_lt hT hv

private theorem shiftedEndsDisjoint (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y) :
    Pairwise (fun j l : Cusp S U => Disjoint (cuspEnd S U j (Y / (cuspOffset F ζ hζ R P S U j).val)) (cuspEnd S U l (Y / (cuspOffset F ζ hζ R P S U l).val))) := by
  intro j l hjl
  apply Set.disjoint_left.mpr
  intro x hxj hxl
  obtain ⟨a, ha, hea⟩ := hxj
  obtain ⟨b, hb, heb⟩ := hxl
  have hcomp : (nativeAtlas F ζ hζ R P S U).components ⟨j.1,a⟩ =
      (nativeAtlas F ζ hζ R P S U).components ⟨l.1,b⟩ := by
    rw [(nativeAtlas F ζ hζ R P S U).components_formula,
      (nativeAtlas F ζ hζ R P S U).components_formula, hea, heb]
  have hs := (nativeAtlas F ζ hζ R P S U).components.injective hcomp
  have hi : j.1 = l.1 := Sigma.mk.inj_iff.mp hs |>.1
  cases j with
  | mk i j =>
    cases l with
    | mk n l =>
      dsimp only at hi
      subst n
      have hab : a = b := by simpa using hs
      subst b
      have hne : j ≠ l := by
        intro he
        exact hjl (congrArg (Sigma.mk i) he)
      exact Set.disjoint_left.mp (((nativeAtlas F ζ hζ R P S U).cuspAtlas i).disjoint_ends hne)
        (endSet_mono_threshold F ζ hζ R P S U ⟨i,j⟩ _ (hY ⟨i,j⟩) ha)
        (endSet_mono_threshold F ζ hζ R P S U ⟨i,l⟩ _ (hY ⟨i,l⟩) hb)

private theorem testSet_measurable (j : Cusp S U) (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y)
    (E : Set (FullOmega F ζ hζ (nativeDatum F ζ hζ))) (hE : MeasurableSet E) :
    MeasurableSet ((fullCoordinate F ζ hζ R P S U j Y ⁻¹' E) ∩
      cuspShell F ζ hζ R P S U j Y) := by
  let B := cuspEnd S U j (Y / (cuspOffset F ζ hζ R P S U j).val)
  have hB : MeasurableSet B := (cuspEnd_isOpen S U j _ (hY j)).measurableSet
  let q₀ := fullCoordinate F ζ hζ R P S U j Y (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ 1)
  letI : BorelSpace (FullOmega F ζ hζ (nativeDatum F ζ hζ)) := ⟨rfl⟩
  have hm : Measurable (B.piecewise (fullCoordinate F ζ hζ R P S U j Y) (fun _ => q₀)) :=
    (fullCoordinate_continuousOn S U j Y hY).measurable_piecewise continuousOn_const hB
  have he : ((fullCoordinate F ζ hζ R P S U j Y ⁻¹' E) ∩ cuspShell F ζ hζ R P S U j Y) =
      ((B.piecewise (fullCoordinate F ζ hζ R P S U j Y) (fun _ => q₀)) ⁻¹' E) ∩
        cuspShell F ζ hζ R P S U j Y := by
    ext x
    by_cases hx : x ∈ cuspShell F ζ hζ R P S U j Y
    · have hb : x ∈ B := hx.1
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.piecewise_eq_of_mem B _ _ hb,hx]
    · simp only [Set.mem_inter_iff,hx,and_false]
  rw [he]
  exact (hE.preimage hm).inter (cuspShell_measurable S U j Y hY)

private theorem testSet_disjoint (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y)
    (E : Set (FullOmega F ζ hζ (nativeDatum F ζ hζ))) :
    Pairwise (fun j l : Cusp S U => Disjoint
      ((fullCoordinate F ζ hζ R P S U j Y ⁻¹' E) ∩ cuspShell F ζ hζ R P S U j Y)
      ((fullCoordinate F ζ hζ R P S U l Y ⁻¹' E) ∩ cuspShell F ζ hζ R P S U l Y)) := by
  intro j l hjl
  exact (shiftedEndsDisjoint F ζ hζ R P S U Y hY hjl).mono
    (fun _ hx => hx.2.1) (fun _ hx => hx.2.1)

private theorem testUnion_eq (Y : ℝ)
    (hU : OffsetAdmissible F ζ hζ R P S U Y)
    (hV : OffsetAdmissible F ζ hζ R P S V Y)
    (E : Set (FullOmega F ζ hζ (nativeDatum F ζ hζ))) :
    (⋃ j : Cusp S U, (fullCoordinate F ζ hζ R P S U j Y ⁻¹' E) ∩
      cuspShell F ζ hζ R P S U j Y) =
    (⋃ k : Cusp S V, (fullCoordinate F ζ hζ R P S V k Y ⁻¹' E) ∩
      cuspShell F ζ hζ R P S V k Y) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨j,hE,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨k,hk,he⟩ := pointTransport F ζ hζ R P S U V j Y hU hV x hx
    exact Set.mem_iUnion.mpr ⟨k,by simpa only [Set.mem_preimage,← he] using hE,hk⟩
  · intro x hx
    obtain ⟨k,hE,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj,he⟩ := pointTransport F ζ hζ R P S V U k Y hV hU x hx
    exact Set.mem_iUnion.mpr ⟨j,by simpa only [Set.mem_preimage,← he] using hE,hj⟩

private theorem fullShell_apply (Y : ℝ)
    (hY : OffsetAdmissible F ζ hζ R P S U Y)
    (E : Set (FullOmega F ζ hζ (nativeDatum F ζ hζ))) (hE : MeasurableSet E) :
    fullShell F ζ hζ R P S U Y E = ENNReal.ofReal (2 * Y) *
      R.quotientHaar (⋃ j : Cusp S U, (fullCoordinate F ζ hζ R P S U j Y ⁻¹' E) ∩
        cuspShell F ζ hζ R P S U j Y) := by
  rw [measure_iUnion (testSet_disjoint F ζ hζ R P S U Y hY E)
    (fun j => testSet_measurable F ζ hζ R P S U j Y hY E hE), tsum_fintype]
  unfold fullShell
  rw [Measure.finsetSum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply_of_aemeasurable (KPMsNativeOffsetMass.fullCoordinate_aemeasurable F ζ hζ R P S U j Y hY) hE,
    Measure.restrict_apply' (cuspShell_measurable S U j Y hY)]

end CrossLevelProof

theorem fullShell_cofinal_independent
    (V W : KPMsActualAngularSource.Level F ζ hζ) (Y : ℝ)
    (hV : OffsetAdmissible F ζ hζ R P S V Y)
    (hW : OffsetAdmissible F ζ hζ R P S W Y) :
    fullShell F ζ hζ R P S V Y = fullShell F ζ hζ R P S W Y := by
  apply Measure.ext
  intro E hE
  rw [CrossLevelProof.fullShell_apply F ζ hζ R P S V Y hV E hE,
    CrossLevelProof.fullShell_apply F ζ hζ R P S W Y hW E hE,
    CrossLevelProof.testUnion_eq F ζ hζ R P S V W Y hV hW E]

end DedekindZetaZeroFree.KPMsNativeOffsetMass

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Whittaker.ChamberUnfolding
section







noncomputable section
open MeasureTheory NumberField
open scoped NumberField ENNReal
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPLiteralResidueKernelTests.FiniteFactorSplit.FourierChamber
open KPCompactFourier (char_integral_zero)
variable (F : Type) [Field F] [NumberField F]
 abbrev A := NumberField.AdeleRing (𝓞 F) F
 abbrev Q := A F ⧸ NumberField.AdeleRing.principalSubgroup (𝓞 F) F

private theorem weighted_period (dx : Measure (A F)) (dq : Measure (Q F))
    [dx.IsAddHaarMeasure] [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
    (hcompat : KPChamberAdditivePeriodization.CompatibleHaar F dx dq)
    (h : A F → ℂ) (hmeas : Measurable h) (hint : Integrable h dx)
    (χ : AddChar (Q F) Circle) (hχ : Continuous χ) :
    Integrable (fun q : Q F => KPChamberAdditivePeriodization.complexPeriod F h q *
      star (χ q : ℂ)) dq ∧
    (∫ q : Q F, KPChamberAdditivePeriodization.complexPeriod F h q * star (χ q : ℂ) ∂dq) =
      ∫ x : A F, h x * star (χ (QuotientAddGroup.mk x) : ℂ) ∂dx := by
  let w : A F → ℂ := fun x => h x * star (χ (QuotientAddGroup.mk x) : ℂ)
  have hc : Continuous (fun x : A F => star (χ (QuotientAddGroup.mk x) : ℂ)) :=
    (continuous_subtype_val.comp hχ).comp QuotientAddGroup.continuous_mk |>.star
  have hwmeas : Measurable w := hmeas.mul hc.measurable
  have hwint : Integrable w dx :=
    hint.mul_bdd hc.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall (by
      intro x
      simp [Circle.norm_coe]))
  have htw := (KPChamberAdditivePeriodization.lintegral_nonnegativePeriod F dx dq hcompat
      (fun x => ENNReal.ofReal ‖w x‖) hwmeas.norm.ennreal_ofReal)
  have hfinite : ∫⁻ q : Q F, KPChamberAdditivePeriodization.normPeriod F w q ∂dq < ⊤ := by
    rw [show (fun q : Q F => KPChamberAdditivePeriodization.normPeriod F w q) =
        (fun q : Q F => KPChamberAdditivePeriodization.nonnegativePeriod F
          (fun x => ENNReal.ofReal ‖w x‖) q) from rfl, htw]
    simpa only [ofReal_norm, HasFiniteIntegral] using hwint.hasFiniteIntegral
  have hi := (KPChamberAdditivePeriodization.integral_complexPeriod F dx dq hcompat
    w hwmeas hfinite).2.2
  have hweq (q : Q F) : KPChamberAdditivePeriodization.complexPeriod F w q =
      KPChamberAdditivePeriodization.complexPeriod F h q * star (χ q : ℂ) := by
    have hmk : (QuotientAddGroup.mk (Quotient.out q : A F) : Q F) = q := Quotient.out_eq _
    unfold KPChamberAdditivePeriodization.complexPeriod
    simp only [w]
    have hs (t : F) :
        (χ (QuotientAddGroup.mk ((algebraMap F (A F)) t + (Quotient.out q : A F))) : ℂ) = (χ q : ℂ) := by
      have hz : (QuotientAddGroup.mk ((algebraMap F (A F)) t) : Q F) = 0 := by
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨t, rfl⟩
      rw [QuotientAddGroup.mk_add, hz, zero_add, hmk]
    simp_rw [hs]
    exact tsum_mul_right
  have heq : KPChamberAdditivePeriodization.complexPeriod F w =
      (fun q => KPChamberAdditivePeriodization.complexPeriod F h q * star (χ q : ℂ)) := funext hweq
  rw [heq] at hi
  exact hi
private theorem two_cells_weighted
    {G : Type*} [Group G]
    (r : Matrix.ProjGenLinGroup (Fin 2) F →* G)
    (n : Multiplicative (A F) →* G) (f : G → ℂ)
    (hB : KPChamberBruhatTwoCells.ScalarRationalBorelInvariant F r f)
    (hN : KPChamberBruhatTwoCells.ScalarUnipotentInvariant F n f)
    (hlift : KPChamberBruhatTwoCells.CompatibleUnipotentLift F r n)
    (dx : Measure (A F)) (dq : Measure (Q F))
    [dx.IsAddHaarMeasure] [dq.IsAddHaarMeasure] [IsProbabilityMeasure dq]
    (hcompat : KPChamberAdditivePeriodization.CompatibleHaar F dx dq)
    (g : G)
    (hsum : ∀ q : Q F, KPGlobalEisensteinData.EisensteinSummable
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F => r (Quotient.out c))
      f (n (Multiplicative.ofAdd (Quotient.out q)) * g))
    (hmeas : Measurable (fun x : A F => f (r (KPChamberBruhatTwoCells.rationalWeyl F) *
      n (Multiplicative.ofAdd x) * g)))
    (hint : Integrable (fun x : A F => f (r (KPChamberBruhatTwoCells.rationalWeyl F) *
      n (Multiplicative.ofAdd x) * g)) dx)
    (χ : AddChar (Q F) Circle) (hχ : Continuous χ) (hne : χ ≠ 1) :
    (∫ q : Q F, KPGlobalEisensteinData.eisenstein
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F => r (Quotient.out c))
      f (n (Multiplicative.ofAdd (Quotient.out q)) * g) (hsum q) * star (χ q : ℂ) ∂dq) =
    ∫ x : A F, f (r (KPChamberBruhatTwoCells.rationalWeyl F) *
      n (Multiplicative.ofAdd x) * g) * star (χ (QuotientAddGroup.mk x) : ℂ) ∂dx := by
  let h : A F → ℂ := fun x => f (r (KPChamberBruhatTwoCells.rationalWeyl F) *
    n (Multiplicative.ofAdd x) * g)
  have hp := weighted_period F dx dq hcompat h hmeas hint χ hχ
  have hformula (q : Q F) : KPGlobalEisensteinData.eisenstein
      (fun c : KPChamberBruhatTwoCells.RationalQuotient F => r (Quotient.out c))
      f (n (Multiplicative.ofAdd (Quotient.out q)) * g) (hsum q) =
      f g + KPChamberAdditivePeriodization.complexPeriod F h q := by
    rw [KPChamberBruhatTwoCells.eisenstein_two_cells F r f hB, hN]
    congr 1
    apply tsum_congr
    intro t
    simpa only [h, mul_assoc] using
      KPChamberBruhatTwoCells.open_cell_translate F r n hlift f t (Quotient.out q) g
  have hi : Integrable (fun q : Q F => f g * star (χ q : ℂ)) dq := by
    apply Integrable.const_mul
    exact (((continuous_subtype_val.comp hχ).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hz : (∫ q : Q F, star (χ q : ℂ) ∂dq) = 0 := by
    change (∫ q : Q F, (starRingEnd ℂ) (χ q : ℂ) ∂dq) = 0
    rw [integral_conj, KPCompactFourier.char_integral_zero dq χ hne, map_zero]
  simp_rw [hformula, add_mul]
  rw [integral_add hi hp.1, integral_const_mul, hz, mul_zero, zero_add, hp.2]

open KPLiteralRaw KPLiteralChamber
open KPGlobalResidualKernel.RawStageL2.Outgoing
open KPLiteralChamberWeight (standard_measurable standard_integrable)

theorem literal_nontrivial_fourier_unfolding
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (f : Flat F ζ hζ K) (z : ℂ) (hz : (1 : ℝ) / 3 < z.re)
    (χ : AddChar (KPAdditiveQuotient F) Circle) (hχ : Continuous χ) (hne : χ ≠ 1)
    (g : G F ζ hζ) :
    (∫ y : KPAdditiveQuotient F, eisenstein F ζ hζ K f z
        (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out y) * g) * star (χ y : ℂ)
        ∂KPWildKernelUpperBound.quotientHaar F) =
      ∫ x : KPAdeles F, f.val z (KPRationalAdelicSplitting.pglW F ζ hζ *
        KPGlobalTorusFunctionData.N F ζ hζ x * g) * star (χ (QuotientAddGroup.mk x) : ℂ)
        ∂KPAdditiveHaar.adelicMeasure F := by
  letI : CompactSpace (KPAdditiveQuotient F) :=
    (additiveAdeleQuotient_compactHausdorff F).1
  letI : T2Space (KPAdditiveQuotient F) :=
    (additiveAdeleQuotient_compactHausdorff F).2
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let r := ActualBruhat.rational F ζ hζ
  let n := KPGlobalTorusFunctionData.Nhom F ζ hζ
  let v := literalSource F ζ hζ K f z
  have hsum (y : KPAdditiveQuotient F) :
      KPGlobalEisensteinData.EisensteinSummable
        (fun c : KPChamberBruhatTwoCells.RationalQuotient F => r (Quotient.out c))
        (f.val z) (n (Multiplicative.ofAdd (Quotient.out y)) * g) := by
    simpa only [KPGlobalEisensteinData.EisensteinSummable, r,
      ← KPLiteralExceptionalResidue.rationalLift_eq_constructed] using
      (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK f z hz
        (n (Multiplicative.ofAdd (Quotient.out y)) * g)).norm
  have heq : (fun x : KPAdeles F => f.val z
      (r (KPChamberBruhatTwoCells.rationalWeyl F) * n (Multiplicative.ofAdd x) * g)) =
      (fun x : KPAdeles F => f.val z (KPRationalAdelicSplitting.pglW F ζ hζ *
        KPGlobalTorusFunctionData.N F ζ hζ x * g)) := by
    funext x
    simpa only [r, n, v, literalSource, mul_assoc, KPRationalAdelicSplitting.pglW,
      KPCubicCoverConstruction.adelicW, KPGlobalTorusFunctionData.Nhom,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using
      ActualBruhat.section_signed_weyl F ζ hζ z v
        (KPGlobalTorusFunctionData.N F ζ hζ x * g)
  have hm := standard_measurable F ζ hζ K f z g
  have hi := standard_integrable F ζ hζ K hK f z hz g
  have h := two_cells_weighted F r n (f.val z)
    (ActualBruhat.scalar_rational_borel_invariant F ζ hζ z v)
    (ActualBruhat.scalar_unipotent_invariant F ζ hζ z v)
    (ActualBruhat.compatible_unipotent F ζ hζ)
    (KPAdditiveHaar.adelicMeasure F) (KPWildKernelUpperBound.quotientHaar F)
    (KPContinuation.ChamberOutgoingSource.actual_quotientHaar_compatible F) g hsum
    (heq.symm ▸ hm) (heq.symm ▸ hi) χ hχ hne
  calc
    _ = ∫ y : Q F, KPGlobalEisensteinData.eisenstein
        (fun c : KPChamberBruhatTwoCells.RationalQuotient F => r (Quotient.out c))
        (f.val z) (n (Multiplicative.ofAdd (Quotient.out y)) * g) (hsum y) *
          star (χ y : ℂ) ∂KPWildKernelUpperBound.quotientHaar F := by
      apply integral_congr_ae
      filter_upwards [] with y
      congr 1
      unfold eisenstein KPGlobalEisensteinData.eisenstein
      apply tsum_congr
      intro c
      rw [KPLiteralExceptionalResidue.rationalLift_eq_constructed]
      rfl
    _ = _ := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact congrArg (fun c : ℂ => c * star (χ (QuotientAddGroup.mk x) : ℂ)) (congrFun heq x)

end DedekindZetaZeroFree.KPLiteralResidueKernelTests.FiniteFactorSplit.FourierChamber

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedFourierChamber
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (Q : AdmissibleFlatSources R)
open KPLiteralChamberWeight

theorem selected_quotientHaar_eq :
    Q.dq = KPWildKernelUpperBound.quotientHaar F := by
  letI := Q.quotientHaar
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  exact MeasureTheory.Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem selected_chamber_fourier_integrable (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    Integrable (fun q => KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
      Q.K (Q.flat v) s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  have hi := CompactPeriodAnalyticity.Chamber.upper_integrable F R.A.zeta12 R.A.primitive_zeta12
    Q.K Q.iwasawa (Q.flat v) Q.dq Q.quotientHaar s hs g
  exact hi.mul_bdd
    ((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).star).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall (fun q => by simp))

theorem selected_open_cell_fourier_integrable (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    Integrable (fun x : KPAdeles F => (Q.flat v).val s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) *
      star (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ))
      (KPAdditiveHaar.adelicMeasure F) := by
  have hi := standard_integrable F R.A.zeta12 R.A.primitive_zeta12
    Q.K Q.iwasawa (Q.flat v) s hs g
  exact hi.mul_bdd
    (((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).comp
      QuotientAddGroup.continuous_mk).star).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall (fun x => by simp))

theorem selected_chamber_fourier_unfolding (v : R.A.UnitQuotient)
    (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) (g : Group R) :
    fourier R Q.dq
      (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s) g =
    ∫ x : KPAdeles F, (Q.flat v).val s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
        KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g) *
      star (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ)
      ∂KPAdditiveHaar.adelicMeasure F := by
  have hi := selected_chamber_fourier_integrable R Q v s hs g
  have hu := selected_open_cell_fourier_integrable R Q v s hs g
  unfold MomentSources.fourier
  rw [selected_quotientHaar_eq R Q]
  exact KPLiteralResidueKernelTests.FiniteFactorSplit.FourierChamber.literal_nontrivial_fourier_unfolding
    F R.A.zeta12 R.A.primitive_zeta12 Q.K Q.iwasawa (Q.flat v) s hs
    (adelicTraceQuotientCharacter F) (continuous_adelicTraceQuotientCharacter F)
    (adelicTraceQuotientCharacter_ne_one F) g

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.OpenCellSeparation
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open NumberField KPLiteralRaw KPCplxCharacterHaar KPCplxPrincipalSeriesCharts TraceHaarTransport
open KPAdelicCoverRestrictedProduct KPLiteralScalarHCCompactOrbit MeasureTheory
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def openCellFiniteArgument (b : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) :
    KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  openCellFiniteFactor F ζ hζ (KPRationalAdelicSplitting.WTuple F ζ hζ) *
    openCellFiniteUpper F ζ hζ b

def openCellComplexAmplitude (s : ℂ) (h : KPLiteralTensor.harmonicPlus)
    (g : ComplexGL2) (x : ℂ) : ℂ :=
  literalLocalDeformation s h (weyl * upperUnipotent x * g) *
    star (character (standardComplexParameter : ℂ) x : ℂ)

theorem openCell_fourier_separation (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (p : Fin n → (InfinitePlace F → ComplexGL2))
      (b : Fin n → ℂ) (h : Fin n → InfinitePlace F → KPLiteralTensor.harmonicPlus),
      ∀ (s : ℂ) (a : InfiniteAdeleRing F)
        (t : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)
        (g : InfinitePlace F → ComplexGL2),
        f.val s (KPRationalAdelicSplitting.pglW F ζ hζ *
          KPGlobalTorusFunctionData.N F ζ hζ (a,t) * archMatrixInsertion F ζ hζ g) *
          star (adelicTraceCharacter F ((a,t) : KPAdeles F) : ℂ) =
        ∑ i, (b i * literalArchProduct F ζ hζ K f (openCellFiniteArgument F ζ hζ t) (p i) *
          literalFiniteDeformation F ζ hζ K hK s (openCellFiniteArgument F ζ hζ t) *
          star (adelicTraceCharacter F ((0,t) : KPAdeles F) : ℂ)) *
          ∏ w, openCellComplexAmplitude s (h i w) (g w) (archTraceCoordinates F ζ hζ a w) := by
  obtain ⟨n,p,b,h,he⟩ := literalFlat_full_separation F ζ hζ K hK f
  refine ⟨n,p,b,h,?_⟩
  intro s a t g
  rw [openCell_arch_finite, adelicTraceCharacter_arch_finite F ζ hζ a t,
    show ((openCellFiniteFactor F ζ hζ (KPRationalAdelicSplitting.WTuple F ζ hζ)) *
      openCellFiniteUpper F ζ hζ t) = openCellFiniteArgument F ζ hζ t from rfl,
    he, star_mul, star_prod, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [openCellComplexAmplitude, Finset.prod_mul_distrib]
  ring

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedFourierGerm
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory Filter
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

def complexFourierExtraction (dq : Measure (KPAdditiveQuotient F)) [IsFiniteMeasure dq] :
    C(KPAdditiveQuotient F, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ q, h q * star (adelicTraceQuotientCharacter F q : ℂ) ∂dq
      map_add' := fun h k => by
        simp only [ContinuousMap.add_apply, add_mul]
        apply integral_add
        all_goals
          exact (Continuous.mul (by fun_prop)
            ((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).star)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
      map_smul' := fun c h => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _ }
    (dq.real Set.univ) (fun h => by
      change ‖∫ q, h q * star (adelicTraceQuotientCharacter F q : ℂ) ∂dq‖ ≤ dq.real Set.univ * ‖h‖
      rw [mul_comm]
      apply norm_integral_le_of_norm_le_const
      apply Eventually.of_forall
      intro q
      simpa only [norm_mul, norm_star, Circle.norm_coe, mul_one] using h.norm_coe_le_norm q)

theorem selected_cleared_fourier_integrable (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (g : Group R) :
    Integrable (fun q => T.cleared v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  exact (CompactPeriodAnalyticity.CompactPeriod.cleared_integrable T v s hs g).mul_bdd
    ((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).star).aestronglyMeasurable
    (c := 1) (Eventually.of_forall (fun q => by simp))

theorem selected_fourier_cleared_analyticOnNhd (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    AnalyticOnNhd ℂ (fun s => fourier R Q.dq (T.cleared v s) g)
      (Metric.ball (0 : ℂ) T.radius) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  have hi := selected_cleared_fourier_integrable T v
  have ha := ((complexFourierExtraction Q.dq).differentiable.comp_differentiableOn
    (CompactPeriodAnalyticity.UpperPeriodContinuation.clearedIntegrand_holomorphic T v g)).analyticOnNhd Metric.isOpen_ball
  intro s hs
  apply (ha s hs).congr
  filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
  change complexFourierExtraction Q.dq
    (CompactPeriodAnalyticity.UpperPeriodContinuation.clearedIntegrand T v t g) = _
  unfold complexFourierExtraction MomentSources.fourier
  apply integral_congr_ae
  filter_upwards with q
  rw [CompactPeriodAnalyticity.UpperPeriodContinuation.clearedIntegrand_apply T v t ht g q]

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SpectralJacquet
section








noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.SheetRescaling
open MeasureTheory KPCplxCharacterHaar KPCplxPrincipalSeriesCharts TraceHaarTransport
open KPReferenceChange.StandardComplexImage.FamilyCorrect
open KPComplexIntertwinerParameterMajorant
open DedekindZetaZeroFree.KPLiteralScatteringGlobalContinuation
  (exponential_integral_differentiable)
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def spectralJacquet (f : PrincipalSeries positiveParameter) (s : ℂ) (g : ComplexGL2) : ℂ :=
  ∫ x : ℂ, plusValue f s (weyl * upperUnipotent x * g) *
    star (character (standardComplexParameter : ℂ) x : ℂ) ∂characterHaar standardComplexParameter

theorem literalLocalDeformation_eq_plusValue (s : ℂ)
    (h : KPLiteralTensor.harmonicPlus) (g : ComplexGL2) :
    literalLocalDeformation s h g = plusValue h.val s g := by
  unfold literalLocalDeformation plusValue twist height rowRatio
  rw [Real.log_pow]
  push_cast
  congr 2
  ring

theorem spectralJacquet_integrable (f : PrincipalSeries positiveParameter)
    (s : ℂ) (hs : s ∈ chamber) (g : ComplexGL2) :
    Integrable (fun x : ℂ => plusValue f s (weyl * upperUnipotent x * g) *
      star (character (standardComplexParameter : ℂ) x : ℂ))
      (characterHaar standardComplexParameter) := by
  exact (chamber_integrable standardComplexParameter s hs f g).mul_bdd
    (show Continuous (fun x : ℂ => star (character (standardComplexParameter : ℂ) x : ℂ)) from by
      change Continuous (fun x : ℂ =>
        star (Circle.exp ((standardComplexParameter : ℂ) * x).re : ℂ))
      fun_prop).aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall (fun x => by simp))

theorem spectralJacquet_analytic (f : PrincipalSeries positiveParameter)
    (g : ComplexGL2) : AnalyticOnNhd ℂ (fun s => spectralJacquet f s g) chamber := by
  let l : ℂ → ℝ := fun x => Real.log (height (weyl * upperUnipotent x * g))
  let c : ℂ → ℂ := fun x => f (weyl * upperUnipotent x * g) *
    star (character (standardComplexParameter : ℂ) x : ℂ)
  have he (s : ℂ) (x : ℂ) :
      Complex.exp (s * (l x : ℂ)) * c x =
      plusValue f s (weyl * upperUnipotent x * g) *
        star (character (standardComplexParameter : ℂ) x : ℂ) := by
    dsimp [l,c,plusValue,twist]
    ring
  have hi (s : ℂ) (hs : -(1 / 6 : ℝ) < s.re) :
      Integrable (fun x => Complex.exp (s * (l x : ℂ)) * c x)
        (characterHaar standardComplexParameter) := by
    simpa only [he] using spectralJacquet_integrable f s (by
      change (-1 / 6 : ℝ) < s.re
      linarith) g
  have ha := (exponential_integral_differentiable
    (characterHaar standardComplexParameter) l c (-(1/6)) hi).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hf : (fun s => spectralJacquet f s g) =
      (fun s => ∫ x, Complex.exp (s * (l x : ℂ)) * c x
        ∂characterHaar standardComplexParameter) := by
    funext s
    unfold spectralJacquet
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (he s x).symm))
  rw [hf]
  convert ha using 1
  ext s
  simp only [chamber, Set.mem_setOf_eq]
  norm_num

theorem spectralJacquet_zero (f : PrincipalSeries positiveParameter) (g : ComplexGL2) :
    spectralJacquet f 0 g = KPCplxJacquetFunctional.jacquetIntegral standardComplexParameter
      (KPCplxPrincipalSeriesCharts.pi positiveParameter (Matrix.ProjGenLinGroup.mk g) f) := by
  unfold spectralJacquet KPCplxJacquetFunctional.jacquetIntegral
  simp only [plusValue_zero, pi_mk, rightTranslate]
  apply integral_congr_ae
  filter_upwards with x
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

def spectralJacquetMap (s : ℂ) : PrincipalSeries positiveParameter →ₗ[ℂ] (ComplexGL2 → ℂ) := by
  by_cases hs : s ∈ chamber
  · exact {
      toFun f g := spectralJacquet f s g
      map_add' f h := by
        funext g
        unfold spectralJacquet
        have he : (fun x : ℂ => plusValue (f+h) s (weyl * upperUnipotent x * g) *
            star (character (standardComplexParameter : ℂ) x : ℂ)) =
          (fun x => plusValue f s (weyl * upperUnipotent x * g) *
            star (character (standardComplexParameter : ℂ) x : ℂ) +
            plusValue h s (weyl * upperUnipotent x * g) *
            star (character (standardComplexParameter : ℂ) x : ℂ)) := by
          funext x
          simp only [plusValue, Pi.add_apply, twist]
          change _ * (f _ + h _) * _ = _
          ring
        rw [he]
        exact integral_add (spectralJacquet_integrable f s hs g)
          (spectralJacquet_integrable h s hs g)
      map_smul' c f := by
        funext g
        unfold spectralJacquet
        have he : (fun x : ℂ => plusValue (c • f) s (weyl * upperUnipotent x * g) *
            star (character (standardComplexParameter : ℂ) x : ℂ)) =
          (fun x => c * (plusValue f s (weyl * upperUnipotent x * g) *
            star (character (standardComplexParameter : ℂ) x : ℂ))) := by
          funext x
          simp only [plusValue, twist]
          change _ * (c * f _) * _ = _
          ring
        rw [he]
        exact integral_const_mul c _ }
  · exact 0

theorem spectralJacquetMap_apply (s : ℂ) (hs : s ∈ chamber)
    (f : PrincipalSeries positiveParameter) (g : ComplexGL2) :
    spectralJacquetMap s f g = spectralJacquet f s g := by
  simp only [spectralJacquetMap, dif_pos hs, LinearMap.coe_mk, AddHom.coe_mk]

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CompactPeriod.Analyticity
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory Filter
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod

section CompactIntegral
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem compact_integral_analyticOnNhd (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℂ → X → ℂ) (O : Set ℂ) (hO : IsOpen O)
    (hc : Continuous (fun p : O × X => f p.1.val p.2))
    (ha : ∀ x, AnalyticOnNhd ℂ (fun s => f s x) O) :
    AnalyticOnNhd ℂ (fun s => ∫ x, f s x ∂μ) O := by
  suffices DifferentiableOn ℂ (fun s => ∫ x, f s x ∂μ) O from this.analyticOnNhd hO
  have hi (s : ℂ) (hs : s ∈ O) : Integrable (f s) μ := by
    have hcs : Continuous (f s) := hc.comp
      ((continuous_const (y := (⟨s, hs⟩ : O))).prodMk continuous_id)
    simpa using hcs.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ
  let J : O → C(X, ℂ) := fun s =>
    ⟨f s.val, hc.comp (continuous_const.prodMk continuous_id)⟩
  have hJ : Continuous J := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hc
  intro z hz
  obtain ⟨t, ht, htb⟩ := Metric.isOpen_iff.mp hO z hz
  let r : ℝ := t / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : Metric.closedBall z r ⊆ O := by
    intro s hs
    apply htb
    have hd : dist s z ≤ r := hs
    change dist s z < t
    dsimp [r] at hd
    linarith
  let Jb : Metric.closedBall z r → C(X, ℂ) := fun s => J ⟨s.val, hsub s.property⟩
  have hJb : Continuous Jb := hJ.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hJb.continuousOn
  have hb (s : ℂ) (hs : s ∈ Metric.closedBall z r) (x : X) : ‖f s x‖ ≤ B := by
    exact (J ⟨s, hsub hs⟩).norm_coe_le_norm x |>.trans (hB ⟨s, hs⟩ (Set.mem_univ _))
  let D : ℂ → X → ℂ := fun s x => deriv (fun w => f w x) s
  have hdm : AEStronglyMeasurable (D z) μ := by
    let ft : ℂ → X → ℂ := fun s => if s ∈ O then f s else f z
    have hft (s : ℂ) : AEStronglyMeasurable (ft s) μ := by
      by_cases hs : s ∈ O
      · simpa [ft, hs] using (hi s hs).aestronglyMeasurable
      · simpa [ft, hs] using (hi z hz).aestronglyMeasurable
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z)
      (f := fun s x => slope (fun w => ft w x) z s)
    · intro s
      exact ((hft s).sub (hft z)).const_smul ((s-z)⁻¹)
    · apply ae_of_all μ
      intro x
      have he : (fun w => ft w x) =ᶠ[𝓝 z] (fun w => f w x) := by
        filter_upwards [hO.mem_nhds hz] with w hw
        simp [ft, hw]
      exact (((ha x z hz).differentiableAt.hasDerivAt).congr_of_eventuallyEq he).tendsto_slope
  have hder (s : ℂ) (hs : s ∈ Metric.ball z (r / 2)) (x : X) :
      ‖D s x‖ ≤ B / (r / 2) := by
    have hss : Metric.closedBall s (r / 2) ⊆ Metric.closedBall z r :=
      Metric.closedBall_subset_closedBall' (by have := Metric.mem_ball.mp hs; linarith)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
      (((ha x).mono (hss.trans hsub)).differentiableOn.diffContOnCl_ball Set.Subset.rfl)
      (fun w hw => hb w (hss (Metric.sphere_subset_closedBall hw)) x)
  have hnear : Metric.ball z (r / 2) ⊆ O :=
    (Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hsub)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := D) (bound := fun _ => B / (r / 2))
    (Metric.ball_mem_nhds z (by positivity : 0 < r / 2))
    (eventually_of_mem (Metric.ball_mem_nhds z (by positivity : 0 < r / 2))
      (fun s hs => (hi s (hnear hs)).aestronglyMeasurable))
    (hi z hz) hdm (ae_of_all μ fun x s hs => hder s hs x)
    (integrable_const _) (ae_of_all μ fun x s hs =>
      (ha x s (hnear hs)).differentiableAt.hasDerivAt)
  exact hd.2.differentiableAt.differentiableWithinAt
end CompactIntegral

open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem upper_cleared_analyticOnNhd (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) :
    AnalyticOnNhd ℂ (fun s => upper R Q.dq (T.cleared v s) g)
      (Metric.ball (0 : ℂ) T.radius) := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  exact compact_integral_analyticOnNhd Q.dq _ _ Metric.isOpen_ball
    (cleared_quotient_joint_continuous T v g)
    (fun q => T.analytic v _)

end DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.CompactPeriod.LocalMeromorphicContinuation
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

def numeratorProfile (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : Metric.ball (0 : ℂ) T.radius) (g : Group R) : C(KPAdditiveQuotient F, ℂ) :=
  ⟨fun q => T.cleared v s.val
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g),
    cleared_integrand_continuous T v s.val s.property g⟩

def upperCLM (Q : AdmissibleFlatSources R) : C(KPAdditiveQuotient F, ℂ) →L[ℂ] ℂ := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  let L : C(KPAdditiveQuotient F, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ q, f q ∂Q.dq
      map_add' := fun f h => integral_add
        (by simpa using f.continuous.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
        (by simpa using h.continuous.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
      map_smul' := fun c f => by simpa using integral_smul c (fun q => f q) }
  exact L.mkContinuous 1 (fun f => by
    change ‖∫ q, f q ∂Q.dq‖ ≤ 1 * ‖f‖
    simpa using norm_integral_le_of_norm_le_const (μ := Q.dq)
      (Filter.Eventually.of_forall f.norm_coe_le_norm))

@[simp] theorem upperCLM_apply (f : C(KPAdditiveQuotient F, ℂ)) :
    upperCLM Q f = ∫ q, f q ∂Q.dq := rfl

@[simp] theorem upperCLM_numeratorProfile (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : Metric.ball (0 : ℂ) T.radius) (g : Group R) :
    upperCLM Q (numeratorProfile T v s g) = upper R Q.dq (T.cleared v s.val) g := rfl

def localPeriod (T : Realization R Q) (v : R.A.UnitQuotient) (s : ℂ)
    (g : Group R) : ℂ := upper R Q.dq (T.cleared v s) g / s

theorem localPeriod_meromorphic (T : Realization R Q) (v : R.A.UnitQuotient)
    (g : Group R) : MeromorphicOn (fun s => localPeriod T v s g)
      (Metric.ball (0 : ℂ) T.radius) :=
  (upper_cleared_analyticOnNhd T v g).meromorphicOn.div analyticOnNhd_id.meromorphicOn

theorem localPeriod_clears (T : Realization R Q) (v : R.A.UnitQuotient)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) T.radius) (hs0 : s ≠ 0) (g : Group R) :
    Integrable (fun q => T.cleared v s
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g)) Q.dq ∧
    upper R Q.dq (T.cleared v s) g = s * localPeriod T v s g := by
  refine ⟨cleared_integrable T v s hs g, ?_⟩
  dsimp [localPeriod]
  field_simp

end DedekindZetaZeroFree.CompactPeriodAnalyticity.CompactPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.ChamberAnalyticity
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.Chamber
open MomentSources
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming literal_two_cells → literal_two_cells
open _root_.DedekindZetaZeroFree.KPLiteralChamberWeight renaming standard_integrable → standard_integrable
open _root_.DedekindZetaZeroFree.KPLiteralScatteringGlobalContinuation renaming exponential_integral_differentiable → exponential_integral_differentiable
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}

theorem upper_analyticOnNhd (Q : AdmissibleFlatSources R) (v : R.A.UnitQuotient)
    (g : Group R) :
    AnalyticOnNhd ℂ (fun s => upper R Q.dq
      (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s) g)
      {s : ℂ | (1 / 3 : ℝ) < s.re} := by
  let A : ℂ → ℂ := fun s => ∫ x : KPAdeles F, (Q.flat v).val s
    (KPLiteralRaw.rationalLift F R.A.zeta12 R.A.primitive_zeta12
      (KPChamberBruhatTwoCells.rationalWeyl F) *
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)
    ∂KPAdditiveHaar.adelicMeasure F
  have he (s : ℂ) : A s = ∫ x : KPAdeles F, (Q.flat v).val s
      (KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)
      ∂KPAdditiveHaar.adelicMeasure F := by
    unfold A
    congr 1
    funext x
    rw [KPLiteralExceptionalResidue.rationalLift_eq_constructed, mul_assoc]
    have hw := KPGlobalResidualKernel.RawStageL2.Outgoing.ActualBruhat.section_signed_weyl
      F R.A.zeta12 R.A.primitive_zeta12 s
      (KPLiteralChamber.literalSource F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s)
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g)
    simpa only [KPLiteralChamber.literalSource, KPRationalAdelicSplitting.pglW, mul_assoc] using hw
  let arg : KPAdeles F → Group R := fun x =>
    KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g
  let p := fun x => KPLiteralChamber.iwasawaTriple F R.A.zeta12
    R.A.primitive_zeta12 Q.K Q.iwasawa (arg x)
  let l : KPAdeles F → ℝ := fun x => Real.log
    (((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 (p x).1 : NNReal) : ℝ))
  let c : KPAdeles F → ℂ := fun x => (Q.flat v).val 0 ((p x).1.val * (p x).2.2.val)
  have hf (s : ℂ) (x : KPAdeles F) :
      (Q.flat v).val s (arg x) = Complex.exp (s * (l x : ℂ)) * c x := by
    rw [← KPLiteralChamber.compactExtension_eq_flat F R.A.zeta12 R.A.primitive_zeta12
      Q.K Q.iwasawa (Q.flat v) s (arg x)]
    rfl
  have hint (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) :
      Integrable (fun x => Complex.exp (s * (l x : ℂ)) * c x)
        (KPAdditiveHaar.adelicMeasure F) := by
    simpa only [← hf] using standard_integrable F R.A.zeta12 R.A.primitive_zeta12
      Q.K Q.iwasawa (Q.flat v) s hs g
  have hA : AnalyticOnNhd ℂ A {s : ℂ | (1 / 3 : ℝ) < s.re} := by
    have hd := exponential_integral_differentiable (KPAdditiveHaar.adelicMeasure F) l c
      ((1 : ℝ) / 3) hint
    have heq : A = (fun s => ∫ x, Complex.exp (s * (l x : ℂ)) * c x
        ∂KPAdditiveHaar.adelicMeasure F) := by
      funext s
      rw [he]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => hf s x)
    rw [heq]
    exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hflat : AnalyticOnNhd ℂ (fun s => (Q.flat v).val s g) Set.univ :=
    (EisensteinFourierContinuation.flat_entire R Q v g).differentiableOn.analyticOnNhd isOpen_univ
  apply (hflat.mono (Set.subset_univ _)).add hA |>.congr
    (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  have hi := upper_integrable F R.A.zeta12 R.A.primitive_zeta12
    Q.K Q.iwasawa (Q.flat v) Q.dq Q.quotientHaar s hs g
  have ht := literal_two_cells F R.A.zeta12 R.A.primitive_zeta12
    Q.K Q.iwasawa Q.dq Q.quotientHaar (Q.flat v) s hs g
  have hmass : Q.dq.real Set.univ = 1 := by simp [Measure.real, Q.probability]
  rw [hmass, Complex.ofReal_one, one_mul] at ht
  change (Q.flat v).val s g + A s = _
  rw [he]
  exact ht.symm

end DedekindZetaZeroFree.CompactPeriodAnalyticity.Chamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactPeriodMeromorphy
section







noncomputable section
open scoped Classical Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly

 theorem finite_compact_numerator
    {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (O : Set ℂ) (B : ∀ i, J i → ℂ → ℂ)
    (A N : ∀ i, J i → ℂ → V)
    (hB : ∀ i j, AnalyticOnNhd ℂ (B i j) O)
    (hA : ∀ i j, MeromorphicOn (A i j) O)
    (r : ∀ i, J i → ℝ) (hr : ∀ i j, 0 < r i j)
    (_hb : ∀ i j, Metric.ball (0 : ℂ) (r i j) ⊆ O)
    (hN : ∀ i j, AnalyticOnNhd ℂ (N i j) (Metric.ball (0 : ℂ) (r i j)))
    (he : ∀ i j, ∀ s ∈ Metric.ball (0 : ℂ) (r i j), s ≠ 0 → N i j s = s • A i j s)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hb₀ : Metric.ball (0 : ℂ) r₀ ⊆ O) :
    MeromorphicOn (fun s => ∑ i, ∑ j, B i j s • A i j s) O ∧
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r₀ ∧
        AnalyticOnNhd ℂ (fun s => ∑ i, ∑ j, B i j s • N i j s) (Metric.ball (0 : ℂ) ρ) ∧
        ∀ s ∈ Metric.ball (0 : ℂ) ρ, s ≠ 0 →
          (∑ i, ∑ j, B i j s • N i j s) = s • (∑ i, ∑ j, B i j s • A i j s) := by
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ),
      s ∈ Metric.ball (0 : ℂ) r₀ ∧ ∀ i j, s ∈ Metric.ball (0 : ℂ) (r i j) := by
    apply Filter.Eventually.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr i j))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨?_, ρ, hρ, fun s hs => (hρsub hs).1, ?_, ?_⟩
  · intro s hs
    apply MeromorphicAt.fun_sum
    intro i _
    apply MeromorphicAt.fun_sum
    intro j _
    exact ((hB i j) s hs).meromorphicAt.fun_smul (hA i j s hs)
  · intro s hs
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    apply Finset.univ.analyticAt_fun_sum
    intro j _
    exact ((hB i j) s (hb₀ (hρsub hs).1)).smul (hN i j s ((hρsub hs).2 i j))
  · intro s hs hn
    simp_rw [he _ _ s ((hρsub hs).2 _ _) hn, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _

open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.GlobalScalarPin renaming germ_eq_of_open_agreement → germ_eq_of_open_agreement

 theorem native_center_eq_same_clearing
    (E c M Q S T : ℂ → ℂ) (U W V : Set ℂ)
    (hU : IsPreconnected U) (hW : IsPreconnected W)
    (hV : IsOpen V) (hne : V.Nonempty) (hVU : V ⊆ U) (hVW : V ⊆ W)
    (hzU : (0 : ℂ) ∈ U) (hzW : (0 : ℂ) ∈ W)
    (hE : MeromorphicOn E U) (hS : MeromorphicOn S W)
    (hM : MeromorphicOn M Set.univ) (hQ : AnalyticOnNhd ℂ Q W) (hQ0 : Q 0 = 1)
    (hEc : Set.EqOn E M V) (hSc : Set.EqOn S (fun s => Q s * M s) V)
    (hc : AnalyticAt ℂ c 0) (hT : AnalyticAt ℂ T 0)
    (hclear : c =ᶠ[𝓝[≠] (0 : ℂ)] fun s => s * E s)
    (hnum : T =ᶠ[𝓝[≠] (0 : ℂ)] fun s => s * S s) :
    T 0 = c 0 := by
  have hEg := germ_eq_of_open_agreement E M U V hU hV hne hVU hE
    (fun s _ => hM s (Set.mem_univ s)) hEc 0 hzU
  have hSg := germ_eq_of_open_agreement S (fun s => Q s * M s) W V
    hW hV hne hVW hS
    (fun s hs => ((hQ s hs).meromorphicAt).mul (hM s (Set.mem_univ s))) hSc 0 hzW
  have he : T =ᶠ[𝓝[≠] (0 : ℂ)] fun s => Q s * c s := by
    filter_upwards [hEg, hSg, hclear, hnum] with s he hs hc ht
    rw [ht, hs, hc, he]
    ring
  have hQc : ContinuousAt (fun s => Q s * c s) 0 := (hQ 0 hzW).continuousAt.mul hc.continuousAt
  have he0 := ((hT.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hQc).mp he).eq_of_nhds
  simpa only [hQ0, one_mul] using he0

open MeasureTheory

 theorem extension_evaluates_native_pullback
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (q : C(X, Y)) (hq : Function.Surjective q) (μ : Measure Y) [IsFiniteMeasure μ]
    (L : C(X, ℂ) →L[ℂ] ℂ)
    (hL : ∀ f : C(Y, ℂ), L (f.comp q) = ∫ y, f y ∂μ)
    (A : C(X, ℂ)) (c : Y → ℂ) (he : ∀ x, A x = c (q x)) :
    L A = ∫ y, c y ∂μ := by
  have hc : Continuous c := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
    exact A.continuous.congr he
  let f : C(Y, ℂ) := ⟨c, hc⟩
  have hA : A = f.comp q := ContinuousMap.ext he
  rw [hA, hL]
  rfl

end DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactWordNumerator
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator
open KPLiteralRaw KPContActualSphericalRightFieldIdentification
open KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_line_construction → scalar_line_construction
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
open _root_.DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy renaming continuous_of_pieces → continuous_of_pieces
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "level" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U

 theorem scalar_eq_lift (v : Smooth) :
    groupScalar F ζ hζ C R P H U v =
      KPContActualCommonDiskRightHolomorphy.lift F ζ hζ level R P H v.val := by
  unfold groupScalar KPContActualCommonDiskRightHolomorphy.lift
  unfold KPContActualCutoffSmoothDescent.scalar
  rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
  rfl

 theorem singleton_combination (w : List (Fin (groupDimension F)))
    (u : G F ζ hζ → ℂ) :
    KPContActualCommonDiskRightHolomorphy.rightCombination F ζ hζ [(1, w)] u =
      actualRightWord F ζ hζ w u := by
  funext g
  simp [KPContActualCommonDiskRightHolomorphy.rightCombination]

 theorem compact_word_holomorphy
    (D : Set (G F ζ hζ)) (hD : IsCompact D)
    (O : Set ℂ) (hO : IsOpen O) (Z : ℂ → Smooth)
    (hZ : SmoothTaylorData F ζ hζ C R P H U O Z)
    (w : List (Fin (groupDimension F))) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∃ A : ℂ → C(D, ℂ), AnalyticOnNhd ℂ A O ∧
      ∀ s g, A s g = actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s)) g := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let re : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H :=
    canonicalRealization
  let terms : KPContActualCommonDiskRightHolomorphy.Combination F := [(1, w)]
  obtain ⟨n, p, hp⟩ := KPContActualRightCanonicalRefinement.compact_refinement re D hD
  have hc (s : ℂ) : ContinuousOn
      (actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s))) D := by
    simpa only [terms, singleton_combination, scalar_eq_lift] using
      continuous_of_pieces F ζ hζ level R P H p D hp terms (Z s)
  let A : ℂ → C(D, ℂ) := fun s => ⟨fun g =>
    actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s)) g,
    (hc s).restrict⟩
  refine ⟨A, ?_, fun _ _ => rfl⟩
  intro z hz
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hO.mem_nhds hz)
  obtain ⟨b, hb, _⟩ := hZ.disks z ρ hρ hρO
  obtain ⟨f, a, hf, _, hfd, _, _⟩ :=
    (kp_cont_actual_common_disk_right_holomorphy F ζ hζ level R P H re O hO
      Z b z ρ hρ (Metric.ball_subset_closedBall.trans hρO) hb D hD terms).2.2
  have heq : Set.EqOn A f (Metric.ball z ρ) := by
    intro s hs
    ext g
    change actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s)) g = f s g
    simpa [terms, KPContActualCommonDiskRightHolomorphy.rightCombination,
      scalar_eq_lift] using (hf s hs g).symm
  exact ((hfd.congr heq).analyticOnNhd Metric.isOpen_ball) z (Metric.mem_ball_self hρ)

include C R P H in

private theorem spherical_word_compact_producer
    (D : Set (G F ζ hζ)) (hD : IsCompact D)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∃ A N : ℂ → C(D, ℂ),
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        A s g = actualRightWord F ζ hζ w
          (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      MeromorphicOn A KPContinuation.spectralDomain ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        (∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • A s) ∧
        AnalyticOnNhd ℂ N (Metric.ball (0 : ℂ) r) := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  by_cases hv : v = 0
  · subst v
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, 1 / 6, by norm_num,
      KPContinuation.exceptionalBall_subset_spectralDomain, ?_, ?_⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
        funext h
        simp
      rw [hz]
      simp only [tsum_zero, word_zero]
      rfl
    · exact fun _ _ => analyticAt_const.meromorphicAt
    · intro s hs hn
      simp
    · exact fun _ _ => analyticAt_const
  · obtain ⟨Z, hch, hlocal⟩ := scalar_line_construction F ζ hζ C R P H U v hv
    let re : KPContActualFixedSectorRealization.LevelRealization F ζ hζ level R P H :=
      canonicalRealization
    let terms : KPContActualCommonDiskRightHolomorphy.Combination F := [(1, w)]
    obtain ⟨n, p, hp⟩ := KPContActualRightCanonicalRefinement.compact_refinement re D hD
    have hc (s : ℂ) : ContinuousOn
        (actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s))) D := by
      simpa only [terms, singleton_combination, scalar_eq_lift] using
        continuous_of_pieces F ζ hζ level R P H p D hp terms (Z s)
    let A : ℂ → C(D, ℂ) := fun s => ⟨fun g =>
      actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U (Z s)) g, (hc s).restrict⟩
    have hAnum (z : ℂ) (hz : z ∈ KPContinuation.spectralDomain) :
        ∃ (r : ℝ) (N : ℂ → C(D, ℂ)), 0 < r ∧
          Metric.ball z r ⊆ KPContinuation.spectralDomain ∧
          AnalyticOnNhd ℂ N (Metric.ball z r) ∧
          ∀ s ∈ Metric.ball z r, s ≠ z → N s = (s - z) • A s := by
      obtain ⟨r, hr, hb, W, hW, he⟩ := hlocal z hz
      obtain ⟨N, hN, hNe⟩ := compact_word_holomorphy F ζ hζ C R P H U D hD
        (Metric.ball z r) Metric.isOpen_ball W hW w
      refine ⟨r, N, hr, hb, hN, ?_⟩
      intro s hs hn
      ext g
      rw [hNe, he s hs hn, word_smul]
      rfl
    have hm : MeromorphicOn A KPContinuation.spectralDomain := by
      intro z hz
      obtain ⟨r, N, hr, hb, hN, he⟩ := hAnum z hz
      have hn := (hN z (Metric.mem_ball_self hr)).meromorphicAt
      have hq : MeromorphicAt (fun s => (s - z)⁻¹ • N s) z :=
        ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).smul hn
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)),
        self_mem_nhdsWithin] with s hs hne
      rw [he s hs hne]
      exact inv_smul_smul₀ (sub_ne_zero.mpr hne) _
    obtain ⟨r, N, hr, hb, hN, he⟩ := hAnum 0 (by norm_num [KPContinuation.spectralDomain])
    refine ⟨A, N, ?_, hm, r, hr, hb, ?_, hN⟩
    · intro s hs g
      have hz : groupScalar F ζ hζ C R P H U (Z s) =
          fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
            (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
              (rationalLift F ζ hζ (Quotient.out c) * h) := funext (hch s hs)
      exact congrFun (congrArg (actualRightWord F ζ hζ w) hz) g
    · simpa only [sub_zero] using he

open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.FiniteCompactAssembly renaming finite_compact_numerator → finite_compact_numerator

include C R P H in

 theorem finite_literal_compact_numerator
    (D : Set (G F ζ hζ)) (hD : IsCompact D)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∃ (Q : ℂ → ℂ) (S T : ℂ → C(D, ℂ)) (r : ℝ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      MeromorphicOn S KPContinuation.spectralDomain ∧
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g, S s g = Q s * eisenstein F ζ hζ K f s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ T (Metric.ball (0 : ℂ) r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → T s = s • S s := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  obtain ⟨n, U, m, v, w, Q, B, hQ, hQ0, ⟨r₀, hr₀, hb₀, _⟩, hB, _, hch⟩ :=
    literal_finite_word_chamber F ζ hζ K hK f
  have hp (i : Fin n) (j : Fin (m i)) :=
    spherical_word_compact_producer F ζ hζ C R P H (U i) D hD (v i j) (w i j)
  choose A N hAc hAm r hr hb hclear hNa using hp
  obtain ⟨hS, ρ, hρ, hρsub, hT, he⟩ := finite_compact_numerator
    KPContinuation.spectralDomain B A N hB hAm r hr hb hNa hclear r₀ hr₀ hb₀
  refine ⟨Q, (fun s => ∑ i, ∑ j, B i j s • A i j s),
    (fun s => ∑ i, ∑ j, B i j s • N i j s), ρ, hQ, hQ0, hS, ?_, hρ,
    hρsub.trans hb₀, hT, he⟩
  intro s hs g
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [hAc _ _ s hs]
  exact (hch s hs g).symm

end DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.UpperPeriods.CompactInducingSources
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming finite_literal_compact_numerator → finite_literal_compact_numerator

theorem native_compact_numerator
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (D : Set (G F ζ hζ)) (hD : IsCompact D)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∃ (Q : ℂ → ℂ) (S T : ℂ → C(D, ℂ)) (r : ℝ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      MeromorphicOn S KPContinuation.spectralDomain ∧
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g, S s g = Q s * eisenstein F ζ hζ K f s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ T (Metric.ball (0 : ℂ) r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → T s = s • S s := by
  exact finite_literal_compact_numerator F ζ hζ C R P H D hD K hK f

theorem native_compact_source_exists
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (D : Set (G F ζ hζ)) (hD : IsCompact D)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∃ (Q : ℂ → ℂ) (S : ℂ → C(D, ℂ)),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      MeromorphicOn S KPContinuation.spectralDomain ∧
      (∀ s, (1 : ℝ) / 3 < s.re → ∀ g, S s g = Q s * eisenstein F ζ hζ K f s g) := by
  letI : T2Space (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨C, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨R, _, _, P, ⟨H⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ (MeasureTheory.Measure.haar : MeasureTheory.Measure (G F ζ hζ)) inferInstance
  obtain ⟨Q, S, T, r, hQ, hQ0, hS, hch, _⟩ :=
    native_compact_numerator F ζ hζ C R P H D hD K hK f
  exact ⟨Q, S, hQ, hQ0, hS, hch⟩

end DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.SelectedJacquet.SelectedFourierContinuation
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory Filter
open CompactPeriodAnalyticity.UpperPeriodContinuation
open DedekindZetaZeroFree.KPLiteralScatteringGlobalContinuation
  (exponential_integral_differentiable)
open KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit
open KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
local instance : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem selected_chamber_fourier_analytic (v : R.A.UnitQuotient) (g : Group R) :
    AnalyticOnNhd ℂ (fun s => fourier R Q.dq
      (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s) g)
      {s : ℂ | (1 / 3 : ℝ) < s.re} := by
  let arg : KPAdeles F → Group R := fun x =>
    KPRationalAdelicSplitting.pglW F R.A.zeta12 R.A.primitive_zeta12 *
      KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x * g
  let p := fun x => KPLiteralChamber.iwasawaTriple F R.A.zeta12
    R.A.primitive_zeta12 Q.K Q.iwasawa (arg x)
  let l : KPAdeles F → ℝ := fun x => Real.log
    (((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 (p x).1 : NNReal) : ℝ))
  let c : KPAdeles F → ℂ := fun x =>
    (Q.flat v).val 0 ((p x).1.val * (p x).2.2.val) *
      star (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ)
  have hf (s : ℂ) (x : KPAdeles F) :
      (Q.flat v).val s (arg x) *
        star (adelicTraceQuotientCharacter F (QuotientAddGroup.mk x) : ℂ) =
      Complex.exp (s * (l x : ℂ)) * c x := by
    rw [← KPLiteralChamber.compactExtension_eq_flat F R.A.zeta12
      R.A.primitive_zeta12 Q.K Q.iwasawa (Q.flat v) s (arg x)]
    exact mul_assoc _ _ _
  have hint (s : ℂ) (hs : (1 / 3 : ℝ) < s.re) :
      Integrable (fun x => Complex.exp (s * (l x : ℂ)) * c x)
        (KPAdditiveHaar.adelicMeasure F) := by
    simpa only [← hf] using selected_open_cell_fourier_integrable R Q v s hs g
  have ha := (exponential_integral_differentiable
    (KPAdditiveHaar.adelicMeasure F) l c (1 / 3) hint).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  apply ha.congr (isOpen_lt continuous_const Complex.continuous_re)
  intro s hs
  dsimp only
  rw [selected_chamber_fourier_unfolding R Q v s hs g]
  exact integral_congr_ae (Eventually.of_forall (fun x => (hf s x).symm))

theorem fourier_of_representative_source (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (q : C(X, KPAdditiveQuotient F)) (hq : Function.Surjective q)
    (L : C(X, ℂ) →L[ℂ] ℂ)
    (hL : ∀ f : C(KPAdditiveQuotient F, ℂ),
      L (f.comp q) = complexFourierExtraction Q.dq f)
    (b : ℂ → ℂ) (J : ℂ → C(X, ℂ))
    (hb : AnalyticOnNhd ℂ b KPContinuation.spectralDomain) (hb0 : b 0 = 1)
    (hJ : MeromorphicOn J KPContinuation.spectralDomain)
    (hch : ∀ s, (1 / 3 : ℝ) < s.re → ∀ x,
      J s x = b s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        Q.K (Q.flat v) s
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out (q x)) * g)) :
    ∃ I : ℂ → ℂ, MeromorphicOn I KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → I s = fourier R Q.dq
        (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s) g) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) T.radius, s ≠ 0 →
        fourier R Q.dq (T.cleared v s) g = s * I s := by
  letI : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
  let Ω := KPContinuation.spectralDomain
  let B := Metric.ball (0 : ℂ) T.radius
  have h0 : (0 : ℂ) ∈ Ω := by norm_num [Ω, KPContinuation.spectralDomain]
  let K : ℂ → C(X, ℂ) := fun s => (localMeromorphicIntegrand T v s g).comp q
  have hK : MeromorphicOn K B := by
    intro z hz
    obtain ⟨n, hn⟩ := localMeromorphicIntegrand_meromorphic T v g z hz
    exact ⟨n, ((ContinuousMap.compCLM ℂ ℂ q).analyticAt _).comp hn⟩
  have hJK : J =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => b s • K s) := by
    apply compact_meromorphic_germ_of_evaluation_germs (hJ 0 h0)
      ((hb 0 h0).meromorphicAt.smul (hK 0 (Metric.mem_ball_self T.radius_pos)))
    intro x
    let a := KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12
      (Quotient.out (q x)) * g
    have hjx : MeromorphicOn (fun s => J s x) Ω := by
      intro z hz
      obtain ⟨n, hn⟩ := hJ z hz
      refine ⟨n, ?_⟩
      simpa only [Function.comp_def, map_smul, ContinuousMap.evalCLM_apply] using
        ((ContinuousMap.evalCLM ℂ x).analyticAt _).comp hn
    have he := chamber_identity_germ hjx (hb.meromorphicOn.mul (T.meromorphic v a))
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain
      (fun s hs => by
        change J s x = b s * T.E v s a
        rw [hch s hs, T.chamber v s hs]) 0 h0
    filter_upwards [he, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos), self_mem_nhdsWithin] with s he hs hn
    change J s x = b s * localMeromorphicIntegrand T v s g (q x)
    rw [localMeromorphicIntegrand_apply T v s hs hn]
    exact he
  let a : ℂ → ℂ := fun s => L (J s) / b s
  have ha : MeromorphicOn a Ω := (meromorphicOn_observation L J Ω hJ).div hb.meromorphicOn
  let I := toMeromorphicNFOn a Ω
  let k : ℂ → ℂ := fun s => fourier R Q.dq (T.cleared v s) g / s
  have hk : MeromorphicOn k B :=
    (selected_fourier_cleared_analyticOnNhd T v g).meromorphicOn.div analyticOnNhd_id.meromorphicOn
  have hnear : a =ᶠ[𝓝[≠] (0 : ℂ)] k := by
    have hbne : ∀ᶠ s in 𝓝 (0 : ℂ), b s ≠ 0 :=
      (hb 0 h0).continuousAt.eventually_ne (by rw [hb0]; exact one_ne_zero)
    filter_upwards [hJK, nhdsWithin_le_nhds hbne, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) T.radius_pos)] with s he hn hs
    dsimp [a]
    rw [he, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hn, hL]
    change complexFourierExtraction Q.dq (s⁻¹ • clearedIntegrand T v s g) = _
    rw [map_smul, smul_eq_mul]
    unfold complexFourierExtraction k MomentSources.fourier
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      clearedIntegrand_apply T v s hs]
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨I, (meromorphicNFOn_toMeromorphicNFOn _ _).meromorphicOn, ?_, ?_⟩
  · apply ResidueContinuity.normalized_division_eq_chamber
      KPContinuation.spectralDomain_isConnected.isPreconnected
      KPContinuation.convergenceHalfPlane_subset_spectralDomain
      (isOpen_lt continuous_const Complex.continuous_re) b (fun s => L (J s))
      (fun s => fourier R Q.dq
        (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s) g)
      hb hb0 h0 (meromorphicOn_observation L J Ω hJ)
      (selected_chamber_fourier_analytic v g)
    intro s hs
    let c : KPAdditiveQuotient F → ℂ := fun y => b s *
      KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        Q.K (Q.flat v) s
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out y) * g)
    have hc : Continuous c := by
      apply (Topology.IsQuotientMap.of_surjective_continuous hq q.continuous).continuous_iff.mpr
      exact (J s).continuous.congr (hch s hs)
    let f : C(KPAdditiveQuotient F, ℂ) := ⟨c, hc⟩
    have he : J s = f.comp q := by ext x; exact hch s hs x
    rw [he, hL]
    change (∫ y, (b s * _) * _ ∂Q.dq) = _
    simp only [mul_assoc]
    exact integral_const_mul _ _
  · intro s hs hn
    have ht0 : meromorphicOrderAt (a-k) 0 = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [hnear] with t ht
      exact sub_eq_zero.mpr ht
    have had : MeromorphicOn a B := fun t ht => ha t (T.disc_domain ht)
    have hts := (had.sub hk).meromorphicOrderAt_eq_top_of_isPreconnected
      (convex_ball (0 : ℂ) T.radius).isPreconnected
      (Metric.mem_ball_self T.radius_pos) hs ht0
    have hes : a =ᶠ[𝓝[≠] s] k := by
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hts] with t ht
      exact sub_eq_zero.mp ht
    have hka : AnalyticAt ℂ k s :=
      (selected_fourier_cleared_analyticOnNhd T v g s hs).div analyticAt_id hn
    have hid : I s = k s := by
      dsimp [I]
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt ha (T.disc_domain hs)]
      have he := (toMeromorphicNFAt_eventuallyEq_nhds_congr hes).eq_of_nhds
      rw [toMeromorphicNFAt_eq_self.mpr hka.meromorphicNFAt] at he
      exact he
    rw [hid]
    exact (mul_div_cancel₀ _ hn).symm

end DedekindZetaZeroFree.SheetRescaling

end

section

noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SheetRescaling
open MomentSources NumberField MeasureTheory Filter
open CompactPeriodAnalyticity.UpperPeriodContinuation
open _root_.DedekindZetaZeroFree.KPLiteralScatteringGlobalContinuation renaming exponential_integral_differentiable → exponential_integral_differentiable
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming upper_fiber_eq → upper_fiber_eq
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.QuotientUpperOrbit renaming compact_additive_representatives → compact_additive_representatives
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.CompactPeriodDescent renaming extension_of_compact_period → extension_of_compact_period
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
local instance : IsProbabilityMeasure Q.dq := ⟨Q.probability⟩
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem selected_fourier_continuation_exists (T : Realization R Q)
    (v : R.A.UnitQuotient) (g : Group R) :
    ∃ I : ℂ → ℂ, MeromorphicOn I KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → I s = fourier R Q.dq
        (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s) g) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) T.radius, s ≠ 0 →
        fourier R Q.dq (T.cleared v s) g = s * I s := by
  letI : IsTopologicalGroup (Group R) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover
      F R.A.zeta12 R.A.primitive_zeta12).2.2.1
  obtain ⟨X, hX, hqX⟩ := compact_additive_representatives F
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let q : C(X, KPAdditiveQuotient F) :=
    ⟨fun x => QuotientAddGroup.mk x.val,
      QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hq : Function.Surjective q := by
    intro y
    have hy : y ∈ (QuotientAddGroup.mk : KPAdeles F → KPAdditiveQuotient F) '' X := by
      rw [hqX]
      exact Set.mem_univ y
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, he⟩
  let j : C(X, Group R) :=
    ⟨fun x => KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 x.val * g,
      ((KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous
        F R.A.zeta12 R.A.primitive_zeta12).comp continuous_subtype_val).mul continuous_const⟩
  let D := j '' Set.univ
  have hD : IsCompact D := isCompact_univ.image j.continuous
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let jj : C(X, D) :=
    ⟨fun x => ⟨j x, ⟨x, Set.mem_univ x, rfl⟩⟩, j.continuous.subtype_mk _⟩
  obtain ⟨b, A, hb, hb0, hA, hch⟩ := native_compact_source_exists
    F R.A.zeta12 R.A.primitive_zeta12 D hD Q.K Q.iwasawa (Q.flat v)
  let J : ℂ → C(X, ℂ) := fun s => (A s).comp jj
  have hJ : MeromorphicOn J KPContinuation.spectralDomain := by
    intro z hz
    obtain ⟨n, hn⟩ := hA z hz
    refine ⟨n, ?_⟩
    simpa only [Function.comp_def, map_smul, ContinuousMap.compCLM_apply] using
      ((ContinuousMap.compCLM ℂ ℂ jj).analyticAt _).comp hn
  obtain ⟨L, hL⟩ := extension_of_compact_period q hq Q.dq
  let weight : C(X, ℂ) := ⟨fun x => star (adelicTraceQuotientCharacter F (q x) : ℂ),
    (((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).comp q.continuous).star)⟩
  let Lχ : C(X, ℂ) →L[ℂ] ℂ := L.comp (ContinuousLinearMap.mul ℂ C(X, ℂ) weight)
  have hLχ (f : C(KPAdditiveQuotient F, ℂ)) :
      Lχ (f.comp q) = complexFourierExtraction Q.dq f := by
    let fχ : C(KPAdditiveQuotient F, ℂ) :=
      ⟨fun y => f y * star (adelicTraceQuotientCharacter F y : ℂ),
        f.continuous.mul ((continuous_subtype_val.comp (continuous_adelicTraceQuotientCharacter F)).star)⟩
    have he : weight * f.comp q = fχ.comp q := by
      ext x
      exact mul_comm _ _
    change L (weight * f.comp q) = _
    rw [he, hL]
    rfl
  apply fourier_of_representative_source T v g q hq Lχ hLχ b J hb hb0 hJ
  intro s hs x
  change A s (jj x) = b s * _
  rw [hch s hs (jj x)]
  congr 1
  exact (upper_fiber_eq F R.A.zeta12 R.A.primitive_zeta12
    (KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s)
    (KPLiteralExceptionalResidue.ResidueAutomorphy.eisenstein_rational
      F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s hs) g x.val).symm

end DedekindZetaZeroFree.SheetRescaling

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Automorphy.ArchimedeanSmoothness
section








noncomputable section
open scoped NumberField Classical Topology ContDiff BigOperators
open Filter MeasureTheory
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy.NativeArchSmooth
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_line_construction → scalar_line_construction
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber

open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.NativeWordAction renaming native_word_smooth → native_word_smooth
open _root_.DedekindZetaZeroFree.KPContActualCutoffPlusClearedGerm.ChartSeriesBridge renaming tensor_lifted_smooth → tensor_lifted_smooth
open _root_.DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy renaming level_projection → level_projection
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

private theorem lift_arch_smooth
    (V : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (u : KPContSectorSmoothFramesSupport.smoothSections F ζ hζ V R P H)
    (g : KPLiteralRaw.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => KPContActualCommonDiskRightHolomorphy.lift F ζ hζ V R P H u.val
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨e, he, Q, W, hWo, hpx, hWd, τ, hτ, hτ0, hτc, hτQ, hτsm, hτj, hprod⟩ :=
    KPGlobalResidualConstruction.ActualMovingLocal.moving_inverse_local
      F ζ hζ V R P H g x hx
  let A : Set (KPGlobalResidualConstruction.ArchCoordinates F) := {y | (g,y) ∈ W}
  have hAo : IsOpen A := hWo.preimage (continuous_const.prodMk continuous_id)
  refine ⟨A, hAo, hpx, ?_⟩
  have hsm := (tensor_lifted_smooth Q u).comp (hτsm g) (fun y hy => hτQ hy)
  apply (hsm.congr (fun y hy => ?_)).mono Set.inter_subset_right
  obtain ⟨v, hv⟩ := hprod (g,y) hy
  rw [hv]
  unfold KPContActualCommonDiskRightHolomorphy.lift
  rw [level_projection F ζ hζ V v]
  rfl

 theorem groupScalar_word_arch_smooth
    (u : KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U)
    (w : List (Fin (groupDimension F))) :
    ∀ g, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => actualRightWord F ζ hζ w (groupScalar F ζ hζ C R P H U u)
        (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
      (KPGlobalResidualConstruction.archDomain F) := by
  rw [scalar_eq_lift F ζ hζ C R P H U u]
  exact native_word_smooth F ζ hζ _
    (lift_arch_smooth F ζ hζ R P H
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) u) w

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.ResidueAutomorphy.NativeArchSmooth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactScalarNumerators
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.SharedSource
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming finite_literal_compact_numerator → finite_literal_compact_numerator
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}

theorem literal_compact_numerator_exists
    (D : Set (G F ζ hζ)) (hD : IsCompact D)
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    ∃ (q : ℂ → ℂ) (A N : ℂ → C(D, ℂ)) (r : ℝ),
      AnalyticOnNhd ℂ q KPContinuation.spectralDomain ∧ q 0 = 1 ∧
      MeromorphicOn A KPContinuation.spectralDomain ∧
      (∀ s, (1 / 3 : ℝ) < s.re → ∀ g, A s g = q s * eisenstein F ζ hζ K f s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      AnalyticOnNhd ℂ N (Metric.ball (0 : ℂ) r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • A s := by
  letI : T2Space (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨M, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨μ, _, _, P, ⟨J⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ
      (MeasureTheory.Measure.haar : MeasureTheory.Measure (G F ζ hζ)) inferInstance
  exact finite_literal_compact_numerator F ζ hζ M μ P J D hD K hK f

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Complex.FiniteEvaluationAnalyticFrames
section






noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open scoped Classical Topology
namespace DedekindZetaZeroFree.SheetRescaling
open Filter
open _root_.DedekindZetaZeroFree.KPLiteralScalarArchIndependentSlices renaming finite_interpolation → finite_interpolation

private theorem frame_det_analytic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℂ → Matrix ι ι ℂ) {Ω : Set ℂ}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun s => A s i j) Ω) :
    AnalyticOnNhd ℂ (fun s => (A s).det) Ω := by
  intro s hs
  simp_rw [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.const_smul
  apply Finset.analyticAt_fun_prod
  intro i _
  exact hA (σ i) i s hs

private theorem frame_inv_analytic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℂ → Matrix ι ι ℂ) (hA : ∀ i j, AnalyticAt ℂ (fun s => A s i j) 0)
    (hzero : A 0 = 1) : ∀ i j, AnalyticAt ℂ (fun s => (A s)⁻¹ i j) 0 := by
  have hd : AnalyticAt ℂ (fun s => (A s).det) 0 := by
    simp_rw [Matrix.det_apply]
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.const_smul
    apply Finset.analyticAt_fun_prod
    intro i _
    exact hA (σ i) i
  have hn : (A 0).det ≠ 0 := by rw [hzero, Matrix.det_one]; exact one_ne_zero
  intro i j
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply (hd.inv hn).mul
  simp_rw [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.const_smul
  apply Finset.analyticAt_fun_prod
  intro k _
  by_cases hk : σ k = j
  · simp only [Matrix.updateRow_self, hk]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hk]
    exact hA (σ k) k

private theorem frame_inv_meromorphic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℂ → Matrix ι ι ℂ) {Ω : Set ℂ}
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun s => A s i j) Ω) :
    ∀ i j, MeromorphicOn (fun s => (A s)⁻¹ i j) Ω := by
  intro i j
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply (frame_det_analytic A hA).meromorphicOn.inv.mul
  apply AnalyticOnNhd.meromorphicOn
  apply frame_det_analytic
  intro k l s hs
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hk]
    exact hA k l s hs

theorem analytic_function_frame
    {V Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : ℂ → V →ₗ[ℂ] (Y → ℂ)) (hJ : Function.Injective (J 0))
    {Ω : Set ℂ} (h0 : (0 : ℂ) ∈ Ω) (hΩ : IsPreconnected Ω)
    (ha : ∀ v y, AnalyticOnNhd ℂ (fun s => J s v y) Ω) :
    ∃ (n : ℕ) (p : Fin n → Y) (b : Fin n → ℂ → V),
      (∀ i, ∀ l : V →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun s => l (b i s)) 0) ∧
      (∀ i, ∀ l : V →ₗ[ℂ] ℂ, MeromorphicOn (fun s => l (b i s)) Ω) ∧
      (∀ᶠ s in 𝓝 (0 : ℂ), ∀ v,
        v = ∑ i, J s v (p i) • b i s) ∧
      (∀ z ∈ Ω, ∀ᶠ s in 𝓝[≠] z, s ∈ Ω → ∀ v,
        v = ∑ i, J s v (p i) • b i s) := by
  let T := (J 0).range
  letI : FiniteDimensional ℂ T := Module.Finite.range (J 0)
  obtain ⟨n,p,u,hu⟩ := finite_interpolation T
  choose b hb using fun i => (u i).property
  have hre : ∀ v : V, v = ∑ i, J 0 v (p i) • b i := by
    intro v
    apply hJ
    ext y
    have he := hu (⟨J 0 v, LinearMap.mem_range.mpr ⟨v,rfl⟩⟩ : T) y
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hb] using he
  let B := Module.finBasis ℂ V
  let A : ℂ → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun s k j => ∑ i, J s (B j) (p i) * B.repr (b i) k
  have hA : ∀ k j, AnalyticOnNhd ℂ (fun s => A s k j) Ω := by
    intro k j s hs
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (ha (B j) (p i) s hs).mul analyticAt_const
  have hAz : A 0 = 1 := by
    ext k j
    have he := congrArg (fun v => B.repr v k) (hre (B j))
    simpa only [A, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B.repr_self, Finsupp.single_apply,
      Matrix.one_apply, eq_comm] using he.symm
  let c := fun i s => B.repr.symm
    (Finsupp.equivFunOnFinite.symm ((A s)⁻¹.mulVec (fun k => B.repr (b i) k)))
  have hca (i) (l : V →ₗ[ℂ] ℂ) : AnalyticAt ℂ (fun s => l (c i s)) 0 := by
    have he : (fun s => l (c i s)) = fun s =>
        ∑ k, (∑ j, (A s)⁻¹ k j * B.repr (b i) j) * l (B k) := by
      funext s
      have hh := congrArg l (B.sum_repr (c i s))
      simpa only [map_sum, map_smul, smul_eq_mul, c, LinearEquiv.apply_symm_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Matrix.mulVec, dotProduct] using hh.symm
    rw [he]
    apply Finset.analyticAt_fun_sum
    intro k _
    apply AnalyticAt.mul _ analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro j _
    exact (frame_inv_analytic A (fun k j => hA k j 0 h0) hAz k j).mul analyticAt_const
  have hcm (i) (l : V →ₗ[ℂ] ℂ) : MeromorphicOn (fun s => l (c i s)) Ω := by
    have he : (fun s => l (c i s)) = fun s =>
        ∑ k, (∑ j, (A s)⁻¹ k j * B.repr (b i) j) * l (B k) := by
      funext s
      have hh := congrArg l (B.sum_repr (c i s))
      simpa only [map_sum, map_smul, smul_eq_mul, c, LinearEquiv.apply_symm_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Matrix.mulVec, dotProduct] using hh.symm
    rw [he]
    apply MeromorphicOn.fun_sum
    intro k _
    apply MeromorphicOn.mul _ analyticOnNhd_const.meromorphicOn
    apply MeromorphicOn.fun_sum
    intro j _
    exact (frame_inv_meromorphic A hA k j).mul analyticOnNhd_const.meromorphicOn
  have hn : ∀ᶠ s in 𝓝 (0 : ℂ), IsUnit (A s).det := by
    have he := (frame_det_analytic A hA 0 h0).continuousAt.eventually_ne
      (by rw [hAz, Matrix.det_one]; exact one_ne_zero)
    filter_upwards [he] with s hs
    exact isUnit_iff_ne_zero.mpr hs
  have hrec (s : ℂ) (hs : IsUnit (A s).det) (v : V) :
      v = ∑ i, J s v (p i) • c i s := by
    apply B.repr.injective
    apply Finsupp.ext
    intro k
    have hAv : (A s).mulVec (fun j => B.repr v j) =
        fun j => ∑ i, J s v (p i) * B.repr (b i) j := by
      funext j
      simp only [Matrix.mulVec, dotProduct, A, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have he := congrArg (fun v => J s v (p i)) (B.sum_repr v)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      rw [← he, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    have hInv : (A s)⁻¹.mulVec ((A s).mulVec (fun j => B.repr v j)) =
        (fun j => B.repr v j) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs, Matrix.one_mulVec]
    have hv := congrFun hInv k
    rw [hAv] at hv
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, LinearEquiv.apply_symm_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.mulVec, dotProduct] at hv ⊢
    rw [← hv]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨n,p,c,hca,hcm,?_,?_⟩
  · filter_upwards [hn] with s hs
    exact hrec s hs
  · have hne : ∀ᶠ s in codiscreteWithin Ω, (A s).det ≠ 0 := by
      rcases (frame_det_analytic A hA).eqOn_zero_or_eventually_ne_zero_of_preconnected hΩ with hz | hn
      · have hz0 := hz h0
        simp only [hAz, Matrix.det_one, Pi.zero_apply] at hz0
        exact (one_ne_zero hz0).elim
      · exact hn
    intro z hz
    have he := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hne z hz
    filter_upwards [he] with s hs
    intro hsΩ v
    exact hrec s (isUnit_iff_ne_zero.mpr (hs hsΩ)) v

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FiniteAnalyticSourceImage
section






noncomputable section
open scoped Classical Topology
namespace DedekindZetaZeroFree.SheetRescaling
open Filter
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem frame_observation_analytic
    {V Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : ℂ → V →ₗ[ℂ] (Y → ℂ)) (b : ℂ → V) {z : ℂ}
    (hJ : ∀ v y, AnalyticAt ℂ (fun s => J s v y) z)
    (hb : ∀ l : V →ₗ[ℂ] ℂ, AnalyticAt ℂ (fun s => l (b s)) z) (y : Y) :
    AnalyticAt ℂ (fun s => J s (b s) y) z := by
  let B := Module.finBasis ℂ V
  have he : (fun s => J s (b s) y) = fun s =>
      ∑ k, B.repr (b s) k * J s (B k) y := by
    funext s
    have h := congrArg (fun v => J s v y) (B.sum_repr (b s))
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (hb ((Finsupp.lapply k).comp B.repr.toLinearMap)).mul (hJ (B k) y)

private theorem frame_observation_meromorphic
    {V Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : ℂ → V →ₗ[ℂ] (Y → ℂ)) (b : ℂ → V) {Ω : Set ℂ}
    (hJ : ∀ v y, AnalyticOnNhd ℂ (fun s => J s v y) Ω)
    (hb : ∀ l : V →ₗ[ℂ] ℂ, MeromorphicOn (fun s => l (b s)) Ω) (y : Y) :
    MeromorphicOn (fun s => J s (b s) y) Ω := by
  let B := Module.finBasis ℂ V
  have he : (fun s => J s (b s) y) = fun s =>
      ∑ k, B.repr (b s) k * J s (B k) y := by
    funext s
    have h := congrArg (fun v => J s v y) (B.sum_repr (b s))
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  rw [he]
  apply MeromorphicOn.fun_sum
  intro k _
  exact (hb ((Finsupp.lapply k).comp B.repr.toLinearMap)).mul (hJ (B k) y).meromorphicOn

theorem residue_mem_analytic_function_image
    {V Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : ℂ → V →ₗ[ℂ] (Y → ℂ)) (hJ0 : Function.Injective (J 0))
    {Ω U : Set ℂ} (h0 : (0 : ℂ) ∈ Ω) (hΩ : IsPreconnected Ω)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) (q : ℂ) (hq : q ∈ U)
    (hJa : ∀ v y, AnalyticOnNhd ℂ (fun s => J s v y) Ω)
    (I H : ℂ → Y → ℂ)
    (hI : ∀ y, MeromorphicOn (fun s => I s y) Ω)
    (hH : ∀ y, AnalyticAt ℂ (fun s => H s y) 0)
    (hpin : ∀ y, (fun s => H s y) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => s * I s y))
    (hch : ∀ s ∈ U, I s ∈ (J s).range) :
    H 0 ∈ (J 0).range := by
  obtain ⟨n,p,b,hba,hbm,hnear,hgen⟩ := analytic_function_frame J hJ0 h0 hΩ hJa
  let K := fun s y => ∑ i, I s (p i) * J s (b i s) y
  have hK : ∀ y, MeromorphicOn (fun s => K s y) Ω := by
    intro y
    apply MeromorphicOn.fun_sum
    intro i _
    exact (hI (p i)).mul (frame_observation_meromorphic J (b i) hJa (hbm i) y)
  have heq : ∀ y, (fun s => I s y) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => K s y) := by
    intro y
    have heqQ : (fun s => I s y) =ᶠ[𝓝[≠] q] (fun s => K s y) := by
      filter_upwards [hgen q (hUΩ hq), nhdsWithin_le_nhds (hU.mem_nhds hq)] with s hs hsU
      obtain ⟨v,hv⟩ := hch s hsU
      have hv' := congrArg (fun v => J s v y) (hs (hUΩ hsU) v)
      simpa only [K, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv] using hv'
    have ht : meromorphicOrderAt (fun s => I s y - K s y) q = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [heqQ] with s hs
      exact sub_eq_zero.mpr hs
    have ht0 := ((hI y).sub (hK y)).meromorphicOrderAt_eq_top_of_isPreconnected
      hΩ (hUΩ hq) h0 ht
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht0] with s hs
    exact sub_eq_zero.mp hs
  let v : V := ∑ i, H 0 (p i) • b i 0
  refine ⟨v, ?_⟩
  funext y
  have ha : AnalyticAt ℂ (fun s => ∑ i, H s (p i) * J s (b i s) y) 0 := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact (hH (p i)).mul (frame_observation_analytic J (b i) (fun v y => hJa v y 0 h0) (hba i) y)
  have he : (fun s => H s y) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => ∑ i, H s (p i) * J s (b i s) y) := by
    have hp : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i : Fin n, H s (p i) = s * I s (p i) :=
      eventually_all.mpr (fun i => hpin (p i))
    filter_upwards [hpin y, heq y, hp] with s hs he hp
    rw [hs, he]
    simp only [K, Finset.mul_sum, hp, mul_assoc]
  have hz := ((hH y).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ha.continuousAt).mp he
  have hz0 := hz.eq_of_nhds
  simpa only [v, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hz0.symm

end DedekindZetaZeroFree.SheetRescaling

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.SmoothFunctions.MovingJetTaylorSeries
section









noncomputable section
open scoped Classical NumberField Topology ContDiff BigOperators
namespace DedekindZetaZeroFree.SharedSource
open KPGlobalResidualConstruction KPGlobalEisensteinData
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming finite_level_exists → finite_level_exists
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def nativeSmoothSpace : Submodule ℂ (KPLiteralRaw.Functions F ζ hζ) where
  carrier := {f | KPLiteralRaw.Smooth F ζ hζ f}
  zero_mem' := by
    obtain ⟨U⟩ := finite_level_exists F ζ hζ
    exact smooth_zero F ζ hζ U
  add_mem' := fun hf hg => smooth_add F ζ hζ _ _ hf hg
  smul_mem' := fun c _ hf => smooth_smul F ζ hζ c _ hf

def movingJetMap (j : G F ζ hζ × Jet F) :
    nativeSmoothSpace F ζ hζ →ₗ[ℂ] C(archDomain F, ℂ) where
  toFun f := ⟨fun x => iteratedFDeriv ℝ j.2.1
    (fun y => f.val (j.1 * archChart F ζ hζ y)) x.val j.2.2, by
      let u := fun y => f.val (j.1 * archChart F ζ hζ y)
      have hu : ContDiffOn ℝ (⊤ : ℕ∞) u (archDomain F) := f.property.2.1 j.1
      have hD := ActualDifferentialData.archDomain_isOpen F
      have hc := hu.continuousOn_iteratedFDerivWithin (m := j.2.1) (by simp) hD.uniqueDiffOn
      have he : ContinuousOn (fun x => iteratedFDeriv ℝ j.2.1 u x) (archDomain F) :=
        hc.congr (fun x hx => (iteratedFDerivWithin_of_isOpen j.2.1 hD hx).symm)
      exact (continuous_eval_const j.2.2).comp
        (continuousOn_iff_continuous_restrict.mp he)⟩
  map_add' f k := by
    ext x
    have hD := ActualDifferentialData.archDomain_isOpen F
    have hf : ContDiffAt ℝ j.2.1 (fun y => f.val (j.1 * archChart F ζ hζ y)) x.val :=
      ((f.property.2.1 j.1).contDiffAt (hD.mem_nhds x.property)).of_le (by simp)
    have hk : ContDiffAt ℝ j.2.1 (fun y => k.val (j.1 * archChart F ζ hζ y)) x.val :=
      ((k.property.2.1 j.1).contDiffAt (hD.mem_nhds x.property)).of_le (by simp)
    change iteratedFDeriv ℝ j.2.1
      ((fun y => f.val (j.1 * archChart F ζ hζ y)) +
        (fun y => k.val (j.1 * archChart F ζ hζ y))) x.val j.2.2 = _
    rw [iteratedFDeriv_add_apply hf hk, ContinuousMultilinearMap.add_apply]
    rfl
  map_smul' c f := by
    ext x
    have hD := ActualDifferentialData.archDomain_isOpen F
    have hf : ContDiffAt ℝ j.2.1 (fun y => f.val (j.1 * archChart F ζ hζ y)) x.val :=
      ((f.property.2.1 j.1).contDiffAt (hD.mem_nhds x.property)).of_le (by simp)
    change iteratedFDeriv ℝ j.2.1
      (c • (fun y => f.val (j.1 * archChart F ζ hζ y))) x.val j.2.2 = _
    rw [iteratedFDeriv_const_smul_apply (a := c) hf, ContinuousMultilinearMap.smul_apply]
    rfl

theorem movingJet_powerSeries_of_compact_taylor
    (b : ℕ → nativeSmoothSpace F ζ hζ) (N : ℂ → nativeSmoothSpace F ζ hζ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (ht : ∀ (g : G F ζ hζ) (m : ℕ) (K : Set (ArchCoordinates F)),
      IsCompact K → K ⊆ archDomain F → ∀ r : ℝ, 0 < r → r < ρ →
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ M ≥ k, ∀ s : ℂ, ‖s‖ ≤ r → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun y => (N s).val (g * archChart F ζ hζ y) -
          ∑ n ∈ Finset.range M, s ^ n * (b n).val (g * archChart F ζ hζ y)) x‖ < ε) :
    SmoothPowerSeriesOn (movingJetMap F ζ hζ) 0 ρ b N := by
  intro i r hr hrρ ε hε
  let K := Subtype.val '' i.compact
  have hK : IsCompact K := i.isCompact.image continuous_subtype_val
  have hKd : K ⊆ archDomain F := by rintro _ ⟨x, hx, rfl⟩; exact x.property
  let t := (r+ρ)/2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hrt : r < t := by dsimp [t]; linarith
  have htρ : t < ρ := by dsimp [t]; linarith
  let B : ℝ := ∏ j : Fin i.operator.2.1, ‖i.operator.2.2 j‖
  have hB : 0 ≤ B := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  let δ := ε / (2 * (B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨k, hk⟩ := ht i.operator.1 i.operator.2.1 K hK hKd t ht0 htρ δ hδ
  refine ⟨k, ?_⟩
  intro M hM s hs
  change ‖derivativeRestriction (movingJetMap F ζ hζ) i
    ((∑ n ∈ Finset.range M, (s-0)^n • b n) - N s)‖ < ε
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ ε/2)).mpr ?_)
    (half_lt_self hε)
  intro x
  let u := fun y => (N s).val (i.operator.1 * archChart F ζ hζ y) -
    ∑ n ∈ Finset.range M, s ^ n * (b n).val (i.operator.1 * archChart F ζ hζ y)
  have he : (fun y =>
      (((∑ n ∈ Finset.range M, (s-0)^n • b n) - N s) : nativeSmoothSpace F ζ hζ).val
        (i.operator.1 * archChart F ζ hζ y)) = -u := by
    funext y
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, sub_zero, smul_eq_mul, u, Pi.neg_apply]
    ring
  change ‖iteratedFDeriv ℝ i.operator.2.1 _ x.val.val i.operator.2.2‖ ≤ ε/2
  rw [he, iteratedFDeriv_neg]
  simp only [Pi.neg_apply, ContinuousMultilinearMap.neg_apply, norm_neg]
  have hu := hk M hM s ((by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hs : ‖s‖ ≤ r).trans hrt.le)
    x.val.val ⟨x.val, x.property, rfl⟩
  have hop := (iteratedFDeriv ℝ i.operator.2.1 u x.val.val).le_opNorm i.operator.2.2
  have hh : ‖iteratedFDeriv ℝ i.operator.2.1 u x.val.val‖ < δ := hu
  have hb : ‖iteratedFDeriv ℝ i.operator.2.1 u x.val.val‖ * B ≤ δ * B :=
    mul_le_mul_of_nonneg_right hh.le hB
  have hδε : δ * (2*(B+1)) = ε := by dsimp [δ]; field_simp
  exact hop.trans (by change _ ≤ ε/2; nlinarith)

open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalChamberSpatialInsertion renaming basis_jet_norm_bound → basis_jet_norm_bound

theorem compact_taylor_of_movingJet_powerSeries
    (b : ℕ → nativeSmoothSpace F ζ hζ) (N : ℂ → nativeSmoothSpace F ζ hζ)
    (ρ : ℝ) (ht : SmoothPowerSeriesOn (movingJetMap F ζ hζ) 0 ρ b N)
    (g : G F ζ hζ) (m : ℕ) (K : Set (ArchCoordinates F))
    (hK : IsCompact K) (hKd : K ⊆ archDomain F) (r : ℝ) (hr : 0 < r) (hrρ : r < ρ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ M ≥ k, ∀ s : ℂ, ‖s‖ ≤ r → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => (N s).val (g * archChart F ζ hζ y) -
        ∑ n ∈ Finset.range M, s ^ n * (b n).val (g * archChart F ζ hζ y)) x‖ < ε := by
  let e := Module.finBasis ℝ (ArchCoordinates F)
  let T := Fin m → Fin (Module.finrank ℝ (ArchCoordinates F))
  obtain ⟨A, hA, hbound⟩ := basis_jet_norm_bound m e
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p : K → archDomain F := fun x => ⟨x.val, hKd x.property⟩
  have hp : Continuous p := continuous_subtype_val.subtype_mk _
  let L := Set.range p
  have hL : IsCompact L := isCompact_range hp
  let i : T → DifferentialCompact (archDomain F) (G F ζ hζ × Jet F) :=
    fun t => ⟨L, hL, g, m, fun j => e (t j)⟩
  let δ := ε / (2 * (A+1) * (Fintype.card T + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  choose k hk using (fun t : T => ht (i t) r hr.le hrρ δ hδ)
  refine ⟨Finset.univ.sup k, ?_⟩
  intro M hM s hs x hx
  let u := fun y => (N s).val (g * archChart F ζ hζ y) -
    ∑ n ∈ Finset.range M, s ^ n * (b n).val (g * archChart F ζ hζ y)
  have he : (fun y =>
      (((∑ n ∈ Finset.range M, (s-0)^n • b n) - N s) : nativeSmoothSpace F ζ hζ).val
        (g * archChart F ζ hζ y)) = -u := by
    funext y
    simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, sub_zero, smul_eq_mul, u, Pi.neg_apply]
    ring
  have hb (t : T) : ‖iteratedFDeriv ℝ m u x (fun j => e (t j))‖ ≤ δ := by
    letI : CompactSpace (i t).compact := isCompact_iff_compactSpace.mp (i t).isCompact
    have h := hk t M ((Finset.le_sup (Finset.mem_univ t)).trans hM) s
      (by simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hs)
    have hpL : p ⟨x,hx⟩ ∈ L := ⟨⟨x,hx⟩, rfl⟩
    have hv := (derivativeRestriction (movingJetMap F ζ hζ) (i t)
      ((∑ n ∈ Finset.range M, (s-0)^n • b n) - N s)).norm_coe_le_norm
        ⟨p ⟨x,hx⟩, hpL⟩
    change ‖iteratedFDeriv ℝ m _ x (fun j => e (t j))‖ ≤ _ at hv
    rw [he, iteratedFDeriv_neg] at hv
    simp only [Pi.neg_apply, ContinuousMultilinearMap.neg_apply, norm_neg] at hv
    exact (hv.trans_lt h).le
  have hsum : (∑ t : T, ‖iteratedFDeriv ℝ m u x (fun j => e (t j))‖) ≤ Fintype.card T * δ := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun t : T =>
        ‖iteratedFDeriv ℝ m u x (fun j => e (t j))‖) (g := fun _ => δ) (fun t _ => hb t))
  have hδe : δ * (2*(A+1)*(Fintype.card T+1)) = ε := by dsimp [δ]; field_simp
  have hc : 0 ≤ (Fintype.card T : ℝ) := Nat.cast_nonneg _
  have hsmall : A * (Fintype.card T * δ) < ε := by nlinarith
  exact (hbound _).trans_lt ((mul_le_mul_of_nonneg_left hsum hA).trans_lt hsmall)

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.RightWordNumerators
section








noncomputable section
open scoped Classical NumberField Topology BigOperators
open Filter
namespace DedekindZetaZeroFree.RootDerivatives
open KPLiteralRaw KPContActualSphericalRightFieldIdentification SharedSource
open KPGlobalResidualConstruction KPContActualCutoffPlusClearedGerm
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_line_construction → scalar_line_construction
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming scalar_analytic_of_right_holomorphic → scalar_analytic_of_right_holomorphic
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.SphericalScalarProducer renaming word_smul → word_smul
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_compact_holomorphy → actualRightWord_compact_holomorphy
open _root_.DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy renaming actualRightWord_append → actualRightWord_append
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.ConstantTermCovariance.NativeCompactNumerator renaming scalar_eq_lift → scalar_eq_lift
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming literal_finite_word_chamber → literal_finite_word_chamber
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming finite_level_exists → finite_level_exists
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (μ : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ μ P)

include M μ P H in
theorem spherical_allWord_numerator (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U) (w : List (Fin (groupDimension F))) :
    ∃ A N : ℂ → KPLiteralRaw.Functions F ζ hζ,
      (∀ s, (1/3 : ℝ) < s.re → ∀ g, A s g = actualRightWord F ζ hζ w
        (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
          (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val (rationalLift F ζ hζ (Quotient.out c) * h)) g) ∧
      (∀ s, KPLiteralRaw.Smooth F ζ hζ (A s)) ∧
      (∀ a g, MeromorphicOn (fun s => actualRightWord F ζ hζ a (A s) g) KPContinuation.spectralDomain) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        (∀ s, KPLiteralRaw.Smooth F ζ hζ (N s)) ∧
        (∀ a g, AnalyticOnNhd ℂ (fun s => actualRightWord F ζ hζ a (N s) g) (Metric.ball (0 : ℂ) r)) ∧
        ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • A s := by
  by_cases hv : v = 0
  · subst v
    obtain ⟨V⟩ := finite_level_exists F ζ hζ
    refine ⟨fun _ => 0, fun _ => 0, ?_, fun _ => smooth_zero F ζ hζ V, ?_, 1/6,
      by norm_num, KPContinuation.exceptionalBall_subset_spectralDomain,
      fun _ => smooth_zero F ζ hζ V, ?_, ?_⟩
    · intro s hs g
      have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
          (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by ext h; simp
      rw [hz]; simp only [tsum_zero, word_zero]; rfl
    · intro a g; simp only [word_zero]; exact fun _ _ => analyticAt_const.meromorphicAt
    · intro a g; simp only [word_zero]; exact analyticOnNhd_const
    · intro s hs hn; ext g; simp
  · obtain ⟨Z,hch,hlocal⟩ := scalar_line_construction F ζ hζ M μ P H U v hv
    let A := fun s => actualRightWord F ζ hζ w (groupScalar F ζ hζ M μ P H U (Z s))
    have hs (s) : KPLiteralRaw.Smooth F ζ hζ (A s) := by
      dsimp [A]; rw [scalar_eq_lift]
      exact actualRightWord_smooth _ (sectionLift_smooth _ μ P H (Z s)) w
    have hloc (c : ℂ) (hc : c ∈ KPContinuation.spectralDomain) :
        ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ KPContinuation.spectralDomain ∧
          ∃ N : ℂ → KPLiteralRaw.Functions F ζ hζ,
            (∀ s, KPLiteralRaw.Smooth F ζ hζ (N s)) ∧
            (∀ a g, AnalyticOnNhd ℂ (fun s => actualRightWord F ζ hζ a (N s) g) (Metric.ball c r)) ∧
            ∀ s ∈ Metric.ball c r, s ≠ c → N s = (s-c) • A s := by
      obtain ⟨r,hr,hb,W,hW,he⟩ := hlocal c hc
      let N := fun s => actualRightWord F ζ hζ w (groupScalar F ζ hζ M μ P H U (W s))
      refine ⟨r,hr,hb,N,?_,?_,?_⟩
      · intro s; dsimp [N]; rw [scalar_eq_lift]
        exact actualRightWord_smooth _ (sectionLift_smooth _ μ P H (W s)) w
      · intro a g
        have ha := scalar_analytic_of_right_holomorphic F ζ hζ M μ P H U
          (fun s => actualRightWord F ζ hζ (a ++ w) (groupScalar F ζ hζ M μ P H U (W s)))
          _ Metric.isOpen_ball (fun D => actualRightWord_compact_holomorphy D _ _
            (hW.right_holomorphic D) (a ++ w)) g
        simpa only [N, actualRightWord_append] using ha
      · intro s hs hn; dsimp [N,A]; rw [he s hs hn, word_smul]
    have hm (a) (g) : MeromorphicOn (fun s => actualRightWord F ζ hζ a (A s) g)
        KPContinuation.spectralDomain := by
      intro c hc
      obtain ⟨r,hr,hb,N,hNs,hNa,he⟩ := hloc c hc
      have hq : MeromorphicAt (fun s => actualRightWord F ζ hζ a (N s) g / (s-c)) c :=
        ((hNa a g c (Metric.mem_ball_self hr)).meromorphicAt).div
          ((analyticAt_id.sub analyticAt_const).meromorphicAt)
      apply hq.congr
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds c hr), self_mem_nhdsWithin] with s hsr hn
      rw [he s hsr hn, actualRightWord_smul _ _ (hs s) a]
      change (s-c) * actualRightWord F ζ hζ a (A s) g / (s-c) = _
      exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)
    obtain ⟨r,hr,hb,N,hNs,hNa,he⟩ := hloc 0 (by norm_num [KPContinuation.spectralDomain])
    refine ⟨A,N,?_,hs,hm,r,hr,hb,hNs,hNa,?_⟩
    · intro s hs g; exact congrFun (congrArg (actualRightWord F ζ hζ w) (funext (hch s hs))) g
    · simpa only [sub_zero] using he

include M μ P H in
theorem literal_allWord_numerator (K : Subgroup (KPLiteralRaw.G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (q : ℂ → ℂ) (A N : ℂ → KPLiteralRaw.Functions F ζ hζ) (r : ℝ),
      AnalyticOnNhd ℂ q KPContinuation.spectralDomain ∧ q 0 = 1 ∧
      (∀ s, KPLiteralRaw.Smooth F ζ hζ (A s)) ∧
      (∀ a g, MeromorphicOn (fun s => actualRightWord F ζ hζ a (A s) g) KPContinuation.spectralDomain) ∧
      (∀ s, (1/3 : ℝ) < s.re → ∀ g, A s g = q s * eisenstein F ζ hζ K f s g) ∧
      0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      (∀ s, KPLiteralRaw.Smooth F ζ hζ (N s)) ∧
      (∀ a g, AnalyticOnNhd ℂ (fun s => actualRightWord F ζ hζ a (N s) g) (Metric.ball (0 : ℂ) r)) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → N s = s • A s := by
  obtain ⟨n,U,m,v,w,q,B,hq,hq0,hdisk,hB,hrec,hch⟩ := literal_finite_word_chamber F ζ hζ K hK f
  choose A N hAc hAs hAm r hr hb hNs hNa he using
    (fun (i : Fin n) (j : Fin (m i)) => spherical_allWord_numerator F ζ hζ M μ P H (U i) (v i j) (w i j))
  let AA := fun s => ∑ i, ∑ j, B i j s • A i j s
  let NN := fun s => ∑ i, ∑ j, B i j s • N i j s
  have hall : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ i j, s ∈ Metric.ball (0 : ℂ) (r i j) := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    exact Metric.ball_mem_nhds _ (hr i j)
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.mp
    (hall.and (KPContinuation.spectralDomain_isOpen.mem_nhds (by norm_num [KPContinuation.spectralDomain])))
  have hsm (s) : KPLiteralRaw.Smooth F ζ hζ (AA s) :=
    nativeSmooth_finset_sum _ _ (fun i _ => nativeSmooth_finset_sum _ _ (fun j _ =>
      (nativeSmoothSpace F ζ hζ).smul_mem (B i j s) (hAs i j s)))
  have hword (a) (s) : actualRightWord F ζ hζ a (AA s) =
      ∑ i, ∑ j, B i j s • actualRightWord F ζ hζ a (A i j s) := by
    dsimp [AA]
    rw [actualRightWord_finset_sum _ _ (fun i _ => nativeSmooth_finset_sum _ _
      (fun j _ => (nativeSmoothSpace F ζ hζ).smul_mem _ (hAs i j s))) a]
    simp_rw [actualRightWord_finset_sum _ _ (fun j _ =>
      (nativeSmoothSpace F ζ hζ).smul_mem _ (hAs _ j s)) a,
      actualRightWord_smul _ _ (hAs _ _ s) a]
  have hnsm (s) : KPLiteralRaw.Smooth F ζ hζ (NN s) :=
    nativeSmooth_finset_sum _ _ (fun i _ => nativeSmooth_finset_sum _ _ (fun j _ =>
      (nativeSmoothSpace F ζ hζ).smul_mem (B i j s) (hNs i j s)))
  have hnword (a) (s) : actualRightWord F ζ hζ a (NN s) =
      ∑ i, ∑ j, B i j s • actualRightWord F ζ hζ a (N i j s) := by
    dsimp [NN]
    rw [actualRightWord_finset_sum _ _ (fun i _ => nativeSmooth_finset_sum _ _
      (fun j _ => (nativeSmoothSpace F ζ hζ).smul_mem _ (hNs i j s))) a]
    simp_rw [actualRightWord_finset_sum _ _ (fun j _ =>
      (nativeSmoothSpace F ζ hζ).smul_mem _ (hNs _ j s)) a,
      actualRightWord_smul _ _ (hNs _ _ s) a]
  refine ⟨q,AA,NN,ρ,hq,hq0,hsm,?_,?_,hρ,(fun s hs => (hρsub hs).2),hnsm,?_,?_⟩
  · intro a g s hs
    simp only [hword, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact MeromorphicAt.fun_sum (fun i _ => MeromorphicAt.fun_sum (fun j _ =>
      ((hB i j) s hs).meromorphicAt.mul (hAm i j a g s hs)))
  · intro s hs g
    dsimp [AA]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hAc _ _ s hs]
    exact (hch s hs g).symm
  · intro a g s hs
    simp only [hnword, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.univ.analyticAt_fun_sum (fun i _ => Finset.univ.analyticAt_fun_sum (fun j _ =>
      ((hB i j) s (hρsub hs).2).mul (hNa i j a g s ((hρsub hs).1 i j))))
  · intro s hs hn
    dsimp [NN,AA]; simp_rw [he _ _ s ((hρsub hs).1 _ _) hn, smul_smul]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [smul_smul]
    congr 1
    ring

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Integration.UniformIntegralDetection
section






noncomputable section
open MeasureTheory
namespace DedekindZetaZeroFree.KPLiteralPeriod

theorem nonzero_integral_detected_by_uniform_approximation
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hfinite : μ Set.univ ≠ ⊤) (hmass : 0 < μ.real Set.univ)
    (u χ : X → ℂ) (hχ : ∀ x, ‖χ x‖ = 1)
    (hu : Integrable (fun x => u x * χ x) μ)
    (hne : (∫ x, u x * χ x ∂μ) ≠ 0)
    {ι : Type*} (v : ι → X → ℂ)
    (hv : ∀ i, Integrable (fun x => v i x * χ x) μ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x, ‖v i x - u x‖ < ε) :
    ∃ i, (∫ x, v i x * χ x ∂μ) ≠ 0 := by
  haveI : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfinite⟩
  set I : ℂ := ∫ x, u x * χ x ∂μ with hI
  have hIpos : 0 < ‖I‖ := norm_pos_iff.mpr hne
  set ε : ℝ := ‖I‖ / (2 * μ.real Set.univ) with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]
    exact div_pos hIpos (by positivity)
  obtain ⟨i, hi⟩ := happrox ε hεpos
  refine ⟨i, ?_⟩
  set J : ℂ := ∫ x, v i x * χ x ∂μ with hJ
  have hsub : J - I = ∫ x, (v i x - u x) * χ x ∂μ := by
    rw [hJ, hI, ← integral_sub (hv i) hu]
    refine integral_congr_ae ?_
    filter_upwards with x
    ring
  have hle : ∀ x, ‖(v i x - u x) * χ x‖ ≤ ε := by
    intro x
    rw [norm_mul, hχ x, mul_one]
    exact le_of_lt (hi x)
  have hbound : ‖J - I‖ ≤ ε * μ.real Set.univ := by
    rw [hsub]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hle)
  have hεm : ε * μ.real Set.univ = ‖I‖ / 2 := by
    rw [hεdef]
    field_simp
  rw [hεm] at hbound
  intro hzero
  have hEq : ‖J - I‖ = ‖I‖ := by rw [hzero, zero_sub, norm_neg]
  rw [hEq] at hbound
  linarith

end DedekindZetaZeroFree.KPLiteralPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Analytic.SmoothSeries.CoherentTaylorCalculus
section






noncomputable section
open scoped Classical Topology BigOperators NNReal ENNReal
open Filter MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.CoherentTaylorCalculus
open KPGlobalEisensteinData
variable {G V J : Type*} [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
variable (D : J → V →ₗ[ℂ] C(G,ℂ))

private theorem series_uniform {z₀ : ℂ} {ρ : ℝ} {a : ℕ → V} {f : ℂ → V}
    (ha : SmoothPowerSeriesOn D z₀ ρ a f)
    (i : DifferentialCompact G J) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) :
    TendstoUniformlyOn
      (fun M z => ∑ k ∈ Finset.range M, (z-z₀)^k • derivativeRestriction D i (a k))
      (fun z => derivativeRestriction D i (f z)) atTop (Metric.closedBall z₀ r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := ha i r hr hrρ ε hε
  filter_upwards [eventually_ge_atTop N] with M hM
  intro z hz
  have h := hN M hM z hz
  change ‖derivativeRestriction D i
    ((∑ k ∈ Finset.range M, (z-z₀)^k • a k) - f z)‖ < ε at h
  simpa only [map_sub, map_sum, map_smul, dist_eq_norm, norm_sub_rev] using h

private theorem series_terms_zero {z₀ : ℂ} {ρ : ℝ} {a : ℕ → V} {f : ℂ → V}
    (ha : SmoothPowerSeriesOn D z₀ ρ a f)
    (i : DifferentialCompact G J) {r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) :
    Tendsto (fun k => ‖derivativeRestriction D i (a k)‖ * r^k) atTop (𝓝 0) := by
  let z := z₀ + (r:ℂ)
  have hz : z ∈ Metric.closedBall z₀ r := by simp [z, dist_eq_norm, abs_of_nonneg hr]
  have ht := (series_uniform D ha i hr hrρ).tendsto_at hz
  have hs := ht.comp (tendsto_add_atTop_nat 1)
  have hd := hs.sub ht
  have he (k : ℕ) : (∑ j ∈ Finset.range (k+1), (z-z₀)^j • derivativeRestriction D i (a j)) -
      (∑ j ∈ Finset.range k, (z-z₀)^j • derivativeRestriction D i (a j)) =
      (z-z₀)^k • derivativeRestriction D i (a k) := by rw [Finset.sum_range_succ]; abel
  have heq : (fun k => (∑ j ∈ Finset.range (k+1), (z-z₀)^j • derivativeRestriction D i (a j)) -
      (∑ j ∈ Finset.range k, (z-z₀)^j • derivativeRestriction D i (a j))) =
      (fun k => (z-z₀)^k • derivativeRestriction D i (a k)) := funext he
  change Tendsto (fun k => (∑ j ∈ Finset.range (k+1), (z-z₀)^j • derivativeRestriction D i (a j)) -
      (∑ j ∈ Finset.range k, (z-z₀)^j • derivativeRestriction D i (a j))) atTop
      (𝓝 (derivativeRestriction D i (f z) - derivativeRestriction D i (f z))) at hd
  rw [heq, sub_self] at hd
  have hn := hd.norm
  simpa [z, norm_smul, norm_pow, abs_of_nonneg hr, mul_comm] using hn

 def compactSeries (i : DifferentialCompact G J) (a : ℕ → V) :
    FormalMultilinearSeries ℂ ℂ C(i.compact,ℂ) :=
  fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (derivativeRestriction D i (a k))

private theorem series_radius {z₀ : ℂ} {ρ : ℝ} {a : ℕ → V} {f : ℂ → V}
    (ha : SmoothPowerSeriesOn D z₀ ρ a f) (_hρ : 0 < ρ) (i : DifferentialCompact G J) :
    ENNReal.ofReal ρ ≤ (compactSeries D i a).radius := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  rw [ENNReal.coe_lt_ofReal] at hr
  have ht := series_terms_zero D ha i r.coe_nonneg hr
  apply (compactSeries D i a).le_radius_of_tendsto (l := 0)
  simpa only [compactSeries, ContinuousMultilinearMap.norm_mkPiRing] using ht

 theorem series_onBall {z₀ : ℂ} {ρ : ℝ} {a : ℕ → V} {f : ℂ → V}
    (ha : SmoothPowerSeriesOn D z₀ ρ a f) (hρ : 0 < ρ) (i : DifferentialCompact G J) :
    HasFPowerSeriesOnBall (fun z => derivativeRestriction D i (f z))
      (compactSeries D i a) z₀ (ENNReal.ofReal ρ) := by
  refine ⟨series_radius D ha hρ i, by positivity, ?_⟩
  intro y hy
  have hyr : ‖y‖ < ρ := by
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hy
    exact hy
  obtain ⟨r,hr,hrρ⟩ := exists_between hyr
  have hr0 : 0 ≤ r := norm_nonneg y |>.trans hr.le
  have hz : z₀+y ∈ Metric.closedBall z₀ r := by simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hr.le
  have ht := (series_uniform D ha i hr0 hrρ).tendsto_at hz
  have hy' : y ∈ Metric.eball 0 (compactSeries D i a).radius :=
    Metric.eball_subset_eball (series_radius D ha hρ i) hy
  have hs := FormalMultilinearSeries.summable_norm_apply (compactSeries D i a) hy'
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  simpa only [compactSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
    add_sub_cancel_left] using ht

end DedekindZetaZeroFree.KPGlobalResidualConstruction.CoherentTaylorCalculus

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.EntireDividedDifference
section






namespace DedekindZetaZeroFree.AbelianQuotient

noncomputable section

def entireDividedDifference (h : ℂ → ℂ) (a : ℂ) : ℂ → ℂ :=
  dslope h a

theorem entireDividedDifference_apply (h : ℂ → ℂ) (a s : ℂ) :
    entireDividedDifference h a s =
      if s = a then deriv h a else (h s - h a) / (s - a) := by
  classical
  by_cases hs : s = a
  · subst s
    simp [entireDividedDifference]
  · simp [entireDividedDifference, dslope_of_ne h hs, slope_def_field, hs]

@[simp] theorem entireDividedDifference_same (h : ℂ → ℂ) (a : ℂ) :
    entireDividedDifference h a a = deriv h a := by
  exact dslope_same h a

theorem entireDividedDifference_of_ne (h : ℂ → ℂ) (a s : ℂ) (hs : s ≠ a) :
    entireDividedDifference h a s = (h s - h a) / (s - a) := by
  rw [entireDividedDifference_apply, ite_eq_right hs]

theorem differentiable_entireDividedDifference (h : ℂ → ℂ)
    (hh : Differentiable ℂ h) (a : ℂ) :
    Differentiable ℂ (entireDividedDifference h a) := by
  rw [entireDividedDifference]
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (s := Set.univ) (c := a) (f := h)
    (by simp)).mpr (by rw [differentiableOn_univ]; exact hh)

theorem entireDividedDifference_of_zero (h : ℂ → ℂ) (a s : ℂ)
    (ha : h a = 0) (hs : s ≠ a) :
    entireDividedDifference h a s = h s / (s - a) := by
  rw [entireDividedDifference_of_ne h a s hs, ha, sub_zero]

end

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.RayGammaPoleRemoval
section







noncomputable section

namespace DedekindZetaZeroFree.AbelianQuotient.RayGammaPoleRemoval

def completedEntirePart (h E : ℂ → ℂ) (A B : ℂ) : ℂ → ℂ :=
  fun s ↦ h s * E s + A * entireDividedDifference h 1 s -
    B * entireDividedDifference h 0 s

theorem completed_pole_decomposition (h E : ℂ → ℂ) (h0 : h 0 = 0)
    (A B s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    h s * (E s + A / (s - 1) - B / s) =
      completedEntirePart h E A B s + (A * h 1) / (s - 1) := by
  rw [completedEntirePart, entireDividedDifference_of_ne h 1 s hs1,
    entireDividedDifference_of_zero h 0 s h0 hs0]
  field_simp
  ring

end DedekindZetaZeroFree.AbelianQuotient.RayGammaPoleRemoval

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.CompletedRayZetaRegularization
section







noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient.RayCompletedRegularization

variable (K : Type) [Field K] [NumberField K]

def amplitude (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ℝ :=
  RayCoset.rayUnitDomainVolume K m hm /
    ((RayCoset.rayUnitTorsionCard K m : ℝ) * RayCoset.modulusCovolume K m)

def residue (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ℂ :=
  ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹ *
    (amplitude K m hm : ℂ) * RayParity.hδ K ∅ 1

variable {K}

def Eδ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) : ℂ → ℂ :=
  (RayTheta.Pδ D δ).Λ₀

theorem differentiable_Eδ (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) :
    Differentiable ℂ (Eδ D δ) := by
  exact (RayTheta.Pδ D δ).differentiable_Λ₀

theorem uncompleted_eq (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    RayCoset.Zδ D δ s = RayParity.hδ K δ s *
      (Eδ D δ s + RayParity.εδ K δ * RayTheta.g0δ D δ / (s - 1) -
        RayTheta.f0δ D δ / s) := by
  rw [← RayParity.SeriesMellin.uncompleted_eq D δ s hs]
  congr 1
  simp only [WeakFEPair.Λ, Eδ, RayTheta.Pδ_f₀, RayTheta.Pδ_g₀,
    RayTheta.Pδ_k, RayTheta.Pδ_ε, smul_eq_mul, Complex.ofReal_one]
  have hn : (1 : ℂ) - s = -(s - 1) := by ring
  rw [hn, div_neg]
  ring

theorem g0δ_empty_eq_amplitude (D : RayCoset.Data K) :
    RayTheta.g0δ D ∅ = (amplitude K D.m D.modulus_ne_bot : ℂ) := by
  simp [RayTheta.g0δ, amplitude]

def entirePart (D : RayCoset.Data K) : ℂ → ℂ :=
  fun s ↦ ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹ *
    ((∑ δ ∈ (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset,
        RayParity.hδ K δ s * Eδ D δ s) +
      (amplitude K D.m D.modulus_ne_bot : ℂ) *
        entireDividedDifference (RayParity.hδ K ∅) 1 s -
      RayTheta.f0δ D ∅ * entireDividedDifference (RayParity.hδ K ∅) 0 s)

theorem differentiable_entirePart (D : RayCoset.Data K) :
    Differentiable ℂ (entirePart D) := by
  unfold entirePart
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.sub
  · apply Differentiable.add
    · convert (Differentiable.sum
        (u := (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset)
        (fun δ _ => (RayParity.differentiable_hδ K δ).mul (differentiable_Eδ D δ))) using 1
      ext s
      simp
    · exact (differentiable_const _).mul
        (differentiable_entireDividedDifference _ (RayParity.differentiable_hδ K ∅) 1)
  · exact (differentiable_const _).mul
      (differentiable_entireDividedDifference _ (RayParity.differentiable_hδ K ∅) 0)

theorem hasSum (D : RayCoset.Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some c⁻¹)
    (s : ℂ) (hs : 1 < s.re) :
    HasSum
      (fun I : Ideal (𝓞 K) =>
        if rayIdealClass K D.m D.modulus_ne_bot I = some c then
          (Ideal.absNorm I : ℂ) ^ (-s)
        else 0)
      (entirePart D s + residue K D.m D.modulus_ne_bot / (s - 1)) := by
  have hs0 : s ≠ 0 := by
    intro h
    norm_num [h] at hs
  have hs1 : s ≠ 1 := by
    intro h
    simp [h] at hs
  let A : ℂ := (amplitude K D.m D.modulus_ne_bot : ℂ)
  let B : ℂ := RayTheta.f0δ D ∅
  let T : ℂ := A * entireDividedDifference (RayParity.hδ K ∅) 1 s -
    B * entireDividedDifference (RayParity.hδ K ∅) 0 s +
    (A * RayParity.hδ K ∅ 1) / (s - 1)
  have hchannel (δ : Finset (RayCoset.RealPlaces K)) :
      RayCoset.Zδ D δ s = RayParity.hδ K δ s * Eδ D δ s +
        if δ = ∅ then T else 0 := by
    rw [uncompleted_eq D δ s hs]
    by_cases hd : δ = ∅
    · subst δ
      simp only [if_true, RayParity.εδ, Finset.card_empty, pow_zero, one_mul]
      rw [g0δ_empty_eq_amplitude]
      have h := RayGammaPoleRemoval.completed_pole_decomposition
        (RayParity.hδ K ∅) (Eδ D ∅) (RayParity.hδ_empty_zero K) A B s hs0 hs1
      convert h using 1 <;>
        dsimp [RayGammaPoleRemoval.completedEntirePart, T, A, B] <;> ring
    · have hne : δ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hd
      rw [RayTheta.g0δ_of_nonempty D δ hne, RayTheta.f0δ_of_nonempty D δ hne]
      simp [hd]
  have hsum :
      (∑ δ ∈ (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset,
        RayCoset.Zδ D δ s) =
      (∑ δ ∈ (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset,
        RayParity.hδ K δ s * Eδ D δ s) + T := by
    simp_rw [hchannel]
    rw [Finset.sum_add_distrib]
    simp
  have hp := DedekindZetaZeroFree.rayParityProjection D c hc s hs
  rw [hsum] at hp
  convert hp using 1
  dsimp [entirePart, residue, T, A, B]
  ring

end DedekindZetaZeroFree.AbelianQuotient.RayCompletedRegularization

namespace DedekindZetaZeroFree

open AbelianQuotient

theorem rayCompletedRegularization (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    ∀ (D : RayCoset.Data K) (_hDm : D.m = m)
      (c : RayIdealClass K D.m D.modulus_ne_bot),
      rayIdealClass K D.m D.modulus_ne_bot D.a = some c⁻¹ →
      Differentiable ℂ (RayCompletedRegularization.entirePart D) ∧
        ∀ (s : ℂ), 1 < s.re →
          HasSum
            (fun I : Ideal (𝓞 K) =>
              if rayIdealClass K D.m D.modulus_ne_bot I = some c then
                (Ideal.absNorm I : ℂ) ^ (-s)
              else 0)
            (RayCompletedRegularization.entirePart D s +
              RayCompletedRegularization.residue K m hm / (s - 1)) := by
  intro D hDm c hc
  refine ⟨RayCompletedRegularization.differentiable_entirePart D, ?_⟩
  intro s hs
  have hres : RayCompletedRegularization.residue K D.m D.modulus_ne_bot =
      RayCompletedRegularization.residue K m hm := by
    subst m
    rfl
  rw [← hres]
  exact RayCompletedRegularization.hasSum D c hc s hs

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PartialRayZetaRegularization
section






open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient

theorem partialRayZetaRegularization
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) :
    ∃ (ρ : ℂ) (F : RayIdealClass K m hm → ℂ → ℂ),
      (∀ c, Differentiable ℂ (F c)) ∧
      ∀ (c : RayIdealClass K m hm) (s : ℂ), 1 < s.re →
        HasSum
          (fun I : Ideal (𝓞 K) =>
            if rayIdealClass K m hm I = some c then
              (Ideal.absNorm I : ℂ) ^ (-s)
            else 0)
          (F c s + ρ / (s - 1)) := by
  classical

  choose a ha using fun c => exists_integral_inverse_rayIdealClass K m hm c
  choose b hb using fun c => exists_ray_congruence_basepoint K m (a c) (ha c).2.1

  let D : RayIdealClass K m hm → RayCoset.Data K := fun c =>
    { m := m
      modulus_ne_bot := hm
      a := a c
      ideal_ne_bot := (ha c).1
      coprime := (ha c).2.1
      b := b c
      basepoint_mem := (hb c).1
      basepoint_congruent_one := (hb c).2 }

  refine ⟨RayCompletedRegularization.residue K m hm,
    fun c => RayCompletedRegularization.entirePart (D c), ?_, ?_⟩
  · intro c
    exact (rayCompletedRegularization K m hm (D c) rfl c (ha c).2.2).1
  · intro c s hs
    exact (rayCompletedRegularization K m hm (D c) rfl c (ha c).2.2).2 s hs

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Analysis.EntireDivisionAtZero
section






namespace DedekindZetaZeroFree.AbelianQuotient

theorem entire_division_at_zero (q : ℂ → ℂ) (hq : Differentiable ℂ q) (hq0 : q 0 = 0) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ s : ℂ, q s = s * u s := by
  refine ⟨dslope q 0, ?_, ?_⟩
  · rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
      hq.differentiableOn
  · intro s
    have h := sub_smul_dslope_of_zero hq0 s
    simpa using h.symm

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Analysis.FiniteCharacterPoleCancellation
section






namespace DedekindZetaZeroFree.AbelianQuotient

open scoped Classical

private lemma hasSum_finset_sum {ι X M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (t : Finset ι) (f : ι → X → M) (g : ι → M)
    (h : ∀ i ∈ t, HasSum (f i) (g i)) :
    HasSum (fun x => ∑ i ∈ t, f i x) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using hasSum_zero (α := M) (β := X)
  | insert i t hi ih =>
      have h1 : HasSum (f i) (g i) := h i (Finset.mem_insert_self i t)
      have h2 : HasSum (fun x => ∑ j ∈ t, f j x) (∑ j ∈ t, g j) :=
        ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert hi] using h1.add h2

theorem finiteCharacterEntireAssembly
    {A G : Type*} [Group G] [Fintype G]
    (q : A → Option G) (w : A → ℂ → ℂ)
    (ψ : G →* ℂ) (hψ : ψ ≠ 1)
    (ρ : ℂ) (F : G → ℂ → ℂ)
    (hF : ∀ c, Differentiable ℂ (F c))
    (hpartial : ∀ c s, 1 < s.re →
      HasSum (fun a => if q a = some c then w a s else 0)
        (F c s + ρ / (s - 1))) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s, 1 < s.re →
        HasSum (fun a => (match q a with
          | none => 0
          | some c => ψ c) * w a s) (f s) := by
  classical
  refine ⟨fun s => ∑ c : G, ψ c * F c s, ?_, ?_⟩
  · convert Differentiable.sum (u := Finset.univ)
        (A := fun c : G => fun s : ℂ => ψ c * F c s)
        (fun c _ => (hF c).const_mul (ψ c)) using 1
    ext s
    simp only [Finset.sum_apply]
  · intro s hs

    have hpt : (fun a => (match q a with
          | none => 0
          | some c => ψ c) * w a s)
        = fun a => ∑ c : G, ψ c * (if q a = some c then w a s else 0) := by
      funext a
      rcases hq : q a with _ | c₀
      · simp [hq]
      · simp [hq]

    have hsum := hasSum_finset_sum Finset.univ
        (fun c a => ψ c * (if q a = some c then w a s else 0))
        (fun c => ψ c * (F c s + ρ / (s - 1)))
        (fun c _ => (hpartial c s hs).mul_left (ψ c))

    have hval : (∑ c : G, ψ c * (F c s + ρ / (s - 1))) = ∑ c : G, ψ c * F c s := by
      rw [show (∑ c : G, ψ c * (F c s + ρ / (s - 1)))
          = ∑ c : G, (ψ c * F c s + ψ c * (ρ / (s - 1))) from
            Finset.sum_congr rfl fun c _ => mul_add _ _ _]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_hom_units_eq_zero ψ hψ,
        zero_mul, add_zero]
    rw [hpt]
    change HasSum (fun a => ∑ c : G, ψ c * (if q a = some c then w a s else 0))
      (∑ c : G, ψ c * F c s)
    rw [← hval]
    exact hsum

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.RayCharacterEntireContinuation
section








namespace DedekindZetaZeroFree.AbelianQuotient

open scoped NumberField

theorem rayCharacterEntire
    (K : Type) [Field K] [NumberField K]
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter K m)
    (hχ : ¬ χ.IsPrincipal) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re →
        HasSum (fun I : Ideal (𝓞 K) =>
          χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s) := by
  classical

  obtain ⟨ψ, hψdesc, hψprinc⟩ := rayCharacterDescent K m hm χ
  have hψ : ψ ≠ 1 := fun h => hχ (hψprinc.mpr h)

  obtain ⟨ρ, F, hF, hpartial⟩ := partialRayZetaRegularization K m hm
  haveI : Fintype (RayIdealClass K m hm) := Fintype.ofFinite _

  obtain ⟨f, hfdiff, hfsum⟩ := finiteCharacterEntireAssembly (rayIdealClass K m hm)
    (fun I s => (Ideal.absNorm I : ℂ) ^ (-s)) ψ hψ ρ F hF (fun c s hs =>
      (hpartial c s hs).congr_fun fun a => by
        by_cases hp : rayIdealClass K m hm a = some c <;> simp [hp])
  refine ⟨f, hfdiff, fun s hs => ?_⟩

  refine (hfsum s hs).congr_fun fun I => ?_
  rw [hψdesc I]
  cases hq : rayIdealClass K m hm I with
  | none => rfl
  | some c => rfl

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarAndSmoothGerms
section






noncomputable section
namespace DedekindZetaZeroFree.EisensteinSmoothGerms
open MomentSources
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure ScalarContinuation (R : PrincipalMellin.ActualRecipe S η)
    (Q : AdmissibleFlatSources R) where
  E : R.A.UnitQuotient → ℂ → C(Group R, ℂ)
  meromorphic : ∀ v g, MeromorphicOn (fun s => E v s g) KPContinuation.spectralDomain
  chamber : ∀ v s, (1 / 3 : ℝ) < s.re → ∀ g,
    E v s g = KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12 Q.K (Q.flat v) s g

structure ScalarGerm {R : PrincipalMellin.ActualRecipe S η}
    {Q : AdmissibleFlatSources R} (C : ScalarContinuation R Q) (v : R.A.UnitQuotient) where
  radius : ℝ
  radius_pos : 0 < radius
  cleared : ℂ → C(Group R, ℂ)
  clears : ∀ s, s ∈ Metric.ball (0 : ℂ) radius → s ≠ 0 →
    (cleared s : Functions R) = s • (C.E v s : Functions R)
  analytic : ∀ g, AnalyticOnNhd ℂ (fun s => cleared s g) (Metric.ball (0 : ℂ) radius)

structure IndividualSmoothGerm {R : PrincipalMellin.ActualRecipe S η}
    {Q : AdmissibleFlatSources R} (C : ScalarContinuation R Q) (v : R.A.UnitQuotient) where
  radius : ℝ
  radius_pos : 0 < radius
  cleared : ℂ → Functions R
  clears : ∀ s, s ∈ Metric.ball (0 : ℂ) radius → s ≠ 0 →
    cleared s = s • (C.E v s : Functions R)
  smooth : ∀ s, s ∈ Metric.ball (0 : ℂ) radius →
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (cleared s)
  analytic : ∀ g, AnalyticOnNhd ℂ (fun s => cleared s g) (Metric.ball (0 : ℂ) radius)
  coefficients : ℕ → Functions R
  coefficients_smooth : ∀ n,
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (coefficients n)
  compact_smooth_taylor : ∀ g (m : ℕ) (K : Set (KPGlobalResidualConstruction.ArchCoordinates F)),
    IsCompact K → K ⊆ KPGlobalResidualConstruction.archDomain F →
    ∀ r : ℝ, 0 < r → r < radius → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ M : ℕ, N ≤ M → ∀ s : ℂ, ‖s‖ ≤ r → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun x =>
        cleared s (g * KPGlobalResidualConstruction.archChart F R.A.zeta12 R.A.primitive_zeta12 x) -
        ∑ n ∈ Finset.range M, s ^ n * coefficients n
          (g * KPGlobalResidualConstruction.archChart F R.A.zeta12 R.A.primitive_zeta12 x)) x‖ < ε

theorem finite_positive_lower_bound {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ r i := by
  classical
  letI := Fintype.ofFinite ι
  have h : ∀ I : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ I, ε ≤ r i := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a I ha ih =>
      obtain ⟨ε, hε, hb⟩ := ih
      refine ⟨min ε (r a), lt_min hε (hr a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hb i hi)
  obtain ⟨ε, hε, hb⟩ := h Finset.univ
  exact ⟨ε, hε, fun i => hb i (Finset.mem_univ i)⟩

theorem common_radius {R : PrincipalMellin.ActualRecipe S η}
    {Q : AdmissibleFlatSources R} {C : ScalarContinuation R Q}
    (G : ∀ v, IndividualSmoothGerm C v) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (0 : ℂ) ρ ⊆ KPContinuation.spectralDomain ∧
      ∀ v, ρ ≤ (G v).radius := by
  letI := Q.finite_companions
  obtain ⟨ε, hε, hb⟩ := finite_positive_lower_bound (fun v => (G v).radius)
    (fun v => (G v).radius_pos)
  refine ⟨min ε (1 / 6), lt_min hε (by norm_num), ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_right _ _)).trans
      KPContinuation.exceptionalBall_subset_spectralDomain
  · intro v
    exact (min_le_left _ _).trans (hb v)
end DedekindZetaZeroFree.EisensteinSmoothGerms

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarChamberSeries
section








noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure SelectedScalarBranch (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (B : JointRootAlignedSources R N) (v : R.A.UnitQuotient) where
  E : ℂ → Functions R
  normal : ∀ g, MeromorphicNFOn (fun s => E s g) KPContinuation.spectralDomain
  chamber : ∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
    E s g = KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
      B.sources.K (B.sources.flat v) s g

theorem selected_scalar_branch_exists
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N)
    (v : R.A.UnitQuotient) : Nonempty (SelectedScalarBranch R B v) := by
  obtain ⟨E, hnormal, hchamber⟩ :=
    EisensteinSmoothGerms.ScalarSource.selected_scalar_continuation R B v
  exact ⟨⟨E, hnormal, hchamber⟩⟩

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.NormalizedGermIdentification
section







noncomputable section
open scoped Topology Classical
open Filter
namespace DedekindZetaZeroFree.SharedSource
open MomentSources EisensteinSmoothGerms
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem scalar_residue_eq_literal_ancestor
    (E N : KPLiteralRaw.Flat F R.A.zeta12 R.A.primitive_zeta12 Q.K → ℂ → Functions R)
    (hE : KPLiteralRaw.ExceptionalGerm F R.A.zeta12 R.A.primitive_zeta12 Q.K E N)
    (hNF : ∀ f g, MeromorphicNFOn (fun s => E f s g) KPContinuation.spectralDomain)
    {C : ScalarContinuation R Q} {v : R.A.UnitQuotient} (H : ScalarGerm C v) :
    (H.cleared 0 : Functions R) = N (Q.flat v) 0 := by
  obtain ⟨U, r, hUo, hUc, hUch, hr, hb, hm, hclear, ha⟩ := hE.2 (Q.flat v)
  have hC0 : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have he (g : Group R) : (fun s => C.E v s g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => E (Q.flat v) s g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (C.meromorphic v g) ((hNF (Q.flat v) g).meromorphicOn)
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_ hC0
    intro s hs
    change C.E v s g = E (Q.flat v) s g
    rw [C.chamber v s hs g, hE.1 (Q.flat v) s hs g]
  funext g
  have hnear : (fun s => H.cleared s g) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => N (Q.flat v) s g) := by
    filter_upwards [he g,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) H.radius_pos),
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with s hs hsH hsr hs0
    rw [congrFun (H.clears s hsH hs0) g, congrFun (hclear s hsr hs0) g]
    change s * C.E v s g = s * E (Q.flat v) s g
    rw [hs]
  exact tendsto_nhds_unique
    (((H.analytic g 0 (Metric.mem_ball_self H.radius_pos)).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds).congr' hnear)
    ((ha g 0 (Metric.mem_ball_self hr)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

end DedekindZetaZeroFree.SharedSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ScalarGermUniqueness
section






noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.KPScalarContinuation
open MomentSources EisensteinSmoothGerms

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem scalar_continuation_germ_unique (C D : ScalarContinuation R Q)
    (v : R.A.UnitQuotient) (g : Group R) (z : ℂ)
    (hz : z ∈ KPContinuation.spectralDomain) :
    (fun s => C.E v s g) =ᶠ[𝓝[≠] z] (fun s => D.E v s g) := by
  apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
    (C.meromorphic v g) (D.meromorphic v g)
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (isOpen_lt continuous_const Complex.continuous_re)
    KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ ?_ hz
  intro s hs
  change C.E v s g = D.E v s g
  rw [C.chamber v s hs g, D.chamber v s hs g]

theorem cleared_family_unique (C D : ScalarContinuation R Q)
    (v : R.A.UnitQuotient) (f h : ℂ → Functions R)
    (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hf : ∀ g, AnalyticOnNhd ℂ (fun s => f s g) (Metric.ball (0 : ℂ) ρ))
    (hh : ∀ g, AnalyticOnNhd ℂ (fun s => h s g) (Metric.ball (0 : ℂ) τ))
    (hfc : ∀ s ∈ Metric.ball (0 : ℂ) ρ, s ≠ 0 → f s = s • (C.E v s : Functions R))
    (hhc : ∀ s ∈ Metric.ball (0 : ℂ) τ, s ≠ 0 → h s = s • (D.E v s : Functions R))
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) (min ρ τ)) : f s = h s := by
  have hp : 0 < min ρ τ := lt_min hρ hτ
  have hsubρ : Metric.ball (0 : ℂ) (min ρ τ) ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hsubτ : Metric.ball (0 : ℂ) (min ρ τ) ⊆ Metric.ball 0 τ :=
    Metric.ball_subset_ball (min_le_right _ _)
  funext g
  have he := scalar_continuation_germ_unique C D v g 0
    (by norm_num [KPContinuation.spectralDomain])
  have heN : (fun z => f z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => h z g) := by
    filter_upwards [he, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hp),
      self_mem_nhdsWithin] with z he hz hn
    have hleft := congrFun (hfc z (hsubρ hz) hn) g
    have hright := congrFun (hhc z (hsubτ hz) hn) g
    change f z g = z * C.E v z g at hleft
    change h z g = z * D.E v z g at hright
    rw [hleft, hright, he]
  exact ((hf g).mono hsubρ).eqOn_of_preconnected_of_frequently_eq
    ((hh g).mono hsubτ) (convex_ball (0 : ℂ) (min ρ τ)).isPreconnected
    (Metric.mem_ball_self hp) heN.frequently hs

theorem scalar_smooth_cleared_unique {C D : ScalarContinuation R Q}
    {v : R.A.UnitQuotient} (H : ScalarGerm C v) (G : IndividualSmoothGerm D v)
    (s : ℂ) (hs : s ∈ Metric.ball (0 : ℂ) (min H.radius G.radius)) :
    (H.cleared s : Functions R) = G.cleared s :=
  cleared_family_unique C D v (fun z => H.cleared z) G.cleared
    H.radius G.radius H.radius_pos G.radius_pos H.analytic G.analytic H.clears G.clears s hs

end DedekindZetaZeroFree.KPScalarContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SelectedPoleSets
section






noncomputable section
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure SelectedPoleSet {R : PrincipalMellin.ActualRecipe S η}
    {N : TraceHaarTransport R} {B : JointRootAlignedSources R N} {v : R.A.UnitQuotient} (D : SelectedScalarBranch R B v) where
  poles : Set ℂ
  subset : poles ⊆ KPContinuation.spectralDomain
  isolated : ∀ z ∈ KPContinuation.spectralDomain, ∃ r : ℝ, 0 < r ∧
    Metric.ball z r ⊆ KPContinuation.spectralDomain ∧
    ∀ s ∈ Metric.ball z r, s ∈ poles → s = z
  chamber_disjoint : ∀ s, (1 / 3 : ℝ) < s.re → s ∉ poles
  regular : ∀ s ∈ KPContinuation.spectralDomain, s ∉ poles →
    ∀ g, AnalyticAt ℂ (fun z => D.E z g) s

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ChamberComparisonAndPoleOrders
section







noncomputable section
open Filter
open scoped Topology
namespace DedekindZetaZeroFree.ResidueContinuity
open MomentSources ThetaExpansion
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
variable {v : R.A.UnitQuotient}

theorem selected_order_of_reconstruction_numerator (D : SelectedScalarBranch R B v)
    (Q : ℂ → ℂ) (A : ℂ → Functions R)
    (hQ : AnalyticOnNhd ℂ Q KPContinuation.spectralDomain) (hQ0 : Q 0 = 1)
    (hA : ∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain)
    (hch : ∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
      A s g = Q s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        B.sources.K (B.sources.flat v) s g)
    (hN : ∀ g, ∃ N : ℂ → ℂ, AnalyticAt ℂ N 0 ∧
      N =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => s * A s g)) :
    ∀ g, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => D.E s g) 0 := by
  have hc : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have hqne : Q 0 ≠ 0 := by rw [hQ0]; exact one_ne_zero
  intro g
  have he : (fun s => Q s * D.E s g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun s => A s g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (hQ.meromorphicOn.mul (D.normal g).meromorphicOn) (hA g)
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain ⟨1, by norm_num⟩ _ hc
    intro s hs
    change Q s * D.E s g = A s g
    rw [D.chamber s hs g, hch s hs g]
  obtain ⟨N, hNa, hNe⟩ := hN g
  have hdiv : AnalyticAt ℂ (fun s => N s / Q s) 0 := hNa.div (hQ 0 hc) hqne
  apply order_ge_neg_one_of_clearing (D.normal g hc).meromorphicAt hdiv
  have hnear : ∀ᶠ s in 𝓝 (0 : ℂ), Q s ≠ 0 :=
    (hQ 0 hc).continuousAt.eventually (isOpen_ne.mem_nhds hqne)
  filter_upwards [he, hNe, hnear.filter_mono nhdsWithin_le_nhds] with s hs hns hqs
  simp only [sub_zero, smul_eq_mul]
  rw [hns, ← hs]
  field_simp

end DedekindZetaZeroFree.ResidueContinuity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.TensorProducts.FiniteTranslationCovariance
section









noncomputable section
open scoped NumberField Classical Topology
open NumberField Filter
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open MomentSources KPLiteralRaw
variable {F : Type} [Field F] [NumberField F]
variable {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {K : Subgroup (G F ζ hζ)}

theorem literal_cleared_finite_transfer {ι : Type*} [Fintype ι]
    (E N : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hGerm : ExceptionalGerm F ζ hζ K E N)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain)
    (f : Flat F ζ hζ K) (v : ι → Flat F ζ hζ K)
    (b : ι → ℂ → ℂ) (hb : ∀ i, AnalyticOnNhd ℂ (b i) KPContinuation.spectralDomain)
    (a : G F ζ hζ)
    (hch : ∀ z, (1 / 3 : ℝ) < z.re → ∀ g,
      E f z (g * a) = ∑ i, b i z * E (v i) z g) (g : G F ζ hζ) :
    N f 0 (g * a) = ∑ i, b i 0 * N (v i) 0 g := by
  have hopen : IsOpen {z : ℂ | (1 / 3 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {z : ℂ | (1 / 3 : ℝ) < z.re} := by norm_num
  have hmer : MeromorphicOn
      (fun z => E f z (g * a) - ∑ i, b i z * E (v i) z g)
      KPContinuation.spectralDomain :=
    (hm f (g * a)).sub
      (MeromorphicOn.fun_sum (fun i _ => (hb i).meromorphicOn.mul (hm (v i) g)))
  have htop1 : meromorphicOrderAt
      (fun z => E f z (g * a) - ∑ i, b i z * E (v i) z g) 1 = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1)] with z hz
    exact sub_eq_zero.mpr (hch z hz g)
  have hz : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
    norm_num [KPContinuation.spectralDomain]
  have htop0 := hmer.meromorphicOrderAt_eq_top_of_isPreconnected
    KPContinuation.spectralDomain_isConnected.isPreconnected
    (KPContinuation.convergenceHalfPlane_subset_spectralDomain h1) hz htop1
  obtain ⟨U, r, _, _, _, hr, _, _, hclear, han⟩ := hGerm.2 f
  have hv : ∀ i, ContinuousAt (fun z => N (v i) z g) 0 ∧
      (fun z => N (v i) z g) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => z * E (v i) z g) := by
    intro i
    obtain ⟨V, t, _, _, _, ht, _, _, hc, ha⟩ := hGerm.2 (v i)
    refine ⟨(ha g 0 (Metric.mem_ball_self ht)).continuousAt, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) ht),
      self_mem_nhdsWithin] with z hzt hzne
    exact congrFun (hc z hzt hzne) g
  have he : (fun z => N f z (g * a)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun z => ∑ i, b i z * N (v i) z g) := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp htop0,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      Filter.eventually_all.mpr (fun i => (hv i).2), self_mem_nhdsWithin]
      with z he hzr hvi hn
    rw [show N f z (g * a) = z * E f z (g * a) from congrFun (hclear z hzr hn) (g * a),
      sub_eq_zero.mp he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hvi i]
    ring
  have hc := (han (g * a) 0 (Metric.mem_ball_self hr)).continuousAt
  have hd : ContinuousAt (fun z => ∑ i, b i z * N (v i) z g) 0 := by
    apply tendsto_finsetSum
    intro i _
    exact ((hb i) 0 hz).continuousAt.mul (hv i).1
  exact ((hc.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hd).mp he).eq_of_nhds

theorem literal_cleared_exponential_transfer
    (hK : IwasawaCompact F ζ hζ K)
    (E N : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hGerm : ExceptionalGerm F ζ hζ K E N)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain)
    (f : Flat F ζ hζ K) (n : ℕ) (v : Fin n → Flat F ζ hζ K)
    (c : Fin n → ℝ) (a : G F ζ hζ)
    (hexpansion : ∀ z g, f.val z (g * a) =
      ∑ i, Complex.exp (z * (c i : ℂ)) * (v i).val z g) (g : G F ζ hζ) :
    N f 0 (g * a) = ∑ i, N (v i) 0 g := by
  have h := literal_cleared_finite_transfer E N hGerm hm f v
    (fun i z => Complex.exp (z * (c i : ℂ)))
    (fun i => (analyticOnNhd_id.mul analyticOnNhd_const).cexp) a (by
      intro z hz g
      simp_rw [hGerm.1 _ z hz]
      unfold eisenstein
      simp only [← mul_assoc, hexpansion]
      rw [Summable.tsum_finsetSum (fun i _ =>
        (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK (v i) z hz g).mul_left
          (Complex.exp (z * (c i : ℂ))))]
      exact Finset.sum_congr rfl (fun i _ => tsum_mul_left)) g
  simpa only [zero_mul, Complex.exp_zero, one_mul] using h

theorem literal_finite_residue_covariance
    (hK : IwasawaCompact F ζ hζ K)
    (E N : Flat F ζ hζ K → ℂ → Functions F ζ hζ)
    (hGerm : ExceptionalGerm F ζ hζ K E N)
    (hm : ∀ f g, MeromorphicOn (fun z => E f z g) KPContinuation.spectralDomain)
    (f f' : Flat F ζ hζ K) (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (hzero : ∀ g, f'.val 0 g = f.val 0 (g *
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)))
    (g : G F ζ hζ) :
    N f' 0 g = N f 0 (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) := by
  obtain ⟨n, c, v, hv⟩ :=
    KPLiteralTensorEquivariance.FiniteClearedCovariance.finite_translate_exponential_expansion
      F ζ hζ K hK f q a
  have hflat := KPLiteralTensorEquivariance.FiniteClearedCovariance.flat_finite_combination_of_zero
    F ζ hζ K hK f' n (fun _ => (1 : ℂ)) v (by
      intro g
      rw [hzero g]
      simpa only [zero_mul, Complex.exp_zero] using hv 0 g)
  have hl := literal_cleared_finite_transfer E N hGerm hm f' v
    (fun _ _ => (1 : ℂ)) (fun _ => analyticOnNhd_const) 1 (by
      intro z hz g
      simp_rw [hGerm.1 _ z hz]
      unfold eisenstein
      simp only [mul_one, hflat]
      rw [Summable.tsum_finsetSum (fun i _ =>
        (KPLiteralExceptionalResidue.chamberConvergence F ζ hζ K hK (v i) z hz g).mul_left 1)]
      exact Finset.sum_congr rfl (fun i _ => tsum_mul_left)) g
  have hr := literal_cleared_exponential_transfer hK E N hGerm hm f n v c _ hv g
  simp only [mul_one, one_mul] at hl
  exact hl.trans hr.symm

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ScalarBranchUniquenessAndSingularSets
section







noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms
open ResidueContinuity.ScalarSourcePoleGeometry
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R} {B : JointRootAlignedSources R N}
variable {v : R.A.UnitQuotient}

theorem SelectedScalarBranch.analyticAt_chamber
    (D : SelectedScalarBranch R B v) {s : ℂ} (hs : (1 / 3 : ℝ) < s.re)
    (g : Group R) : AnalyticAt ℂ (fun z => D.E z g) s := by
  have hraw := KPLiteralExceptionalResidue.LiteralChamberAnalytic.raw_chamber_analytic
    F R.A.zeta12 R.A.primitive_zeta12 B.sources.K B.sources.iwasawa
    (B.sources.flat v) s hs g
  have heq : (fun z => D.E z g) =ᶠ[𝓝 s]
      (fun z => KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        B.sources.K (B.sources.flat v) z g) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
      with z hz
    exact D.chamber z hz g
  exact hraw.congr heq.symm

theorem SelectedScalarBranch.analyticAt_of_germ
    (D : SelectedScalarBranch R B v) (g : Group R) {s : ℂ}
    (hs : s ∈ KPContinuation.spectralDomain) {a : ℂ → ℂ}
    (ha : AnalyticAt ℂ a s)
    (he : (fun z => D.E z g) =ᶠ[𝓝[≠] s] a) :
    AnalyticAt ℂ (fun z => D.E z g) s := by
  have hn : (fun z => D.E z g) =ᶠ[𝓝 s] a :=
    ((D.normal g hs).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      ha.meromorphicNFAt).mp he
  exact ha.congr hn.symm

theorem selectedPoleSet_of_regular (D : SelectedScalarBranch R B v)
    (P : Set ℂ) (hP : P ⊆ KPContinuation.spectralDomain)
    (hiso : IsolatedPoles KPContinuation.spectralDomain P)
    (hreg : ∀ s ∈ KPContinuation.spectralDomain, s ∉ P →
      ∀ g, AnalyticAt ℂ (fun z => D.E z g) s) :
    Nonempty (SelectedPoleSet D) := by
  let Q : Set ℂ := P \ {s : ℂ | (1 / 3 : ℝ) < s.re}
  refine ⟨{
    poles := Q
    subset := fun s hs => hP hs.1
    isolated := hiso.mono (fun _ hs => hs.1)
    chamber_disjoint := ?_
    regular := ?_ }⟩
  · intro s hs hq
    exact hq.2 hs
  · intro s hs hq g
    by_cases hc : (1 / 3 : ℝ) < s.re
    · exact D.analyticAt_chamber hc g
    · exact hreg s hs (fun hp => hq ⟨hp, hc⟩) g

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.LocalPoleClearing
section






noncomputable section
open scoped Topology
open Filter
namespace DedekindZetaZeroFree.KPScalarContinuation
open MomentSources ThetaExpansion ResidueContinuity.ScalarSourcePoleGeometry

variable {X : Type*}

theorem meromorphicOn_of_local_clearing (A : ℂ → X → ℂ) (O : Set ℂ)
    (hlocal : ∀ z ∈ O, ∃ (r : ℝ) (m : ℕ) (w : ℂ → X → ℂ),
      0 < r ∧ Metric.ball z r ⊆ O ∧
      (∀ g, AnalyticOnNhd ℂ (fun s => w s g) (Metric.ball z r)) ∧
      ∀ s ∈ Metric.ball z r, s ≠ z → ∀ g, w s g = (s-z)^m * A s g) :
    ∀ g, MeromorphicOn (fun s => A s g) O := by
  intro g z hz
  obtain ⟨r, m, w, hr, _, ha, hc⟩ := hlocal z hz
  apply MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt.mpr
  refine ⟨-(m : ℤ), fun s => w s g, ha g z (Metric.mem_ball_self hr), ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr), self_mem_nhdsWithin]
    with s hs hsz
  have hne : s ≠ z := by simpa using hsz
  rw [hc s hs hne g, zpow_neg, zpow_natCast, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero m (sub_ne_zero.mpr hne))]

theorem scalar_singularities_isolated_of_local_clearing
    (A : ℂ → X → ℂ) (O : Set ℂ)
    (hlocal : ∀ z ∈ O, ∃ (r : ℝ) (m : ℕ) (w : ℂ → X → ℂ),
      0 < r ∧ Metric.ball z r ⊆ O ∧
      (∀ g, AnalyticOnNhd ℂ (fun s => w s g) (Metric.ball z r)) ∧
      ∀ s ∈ Metric.ball z r, s ≠ z → ∀ g, w s g = (s-z)^m * A s g) :
    IsolatedPoles O {s | s ∈ O ∧ ∃ g, ¬ AnalyticAt ℂ (fun z => A z g) s} := by
  intro z hz
  obtain ⟨r, m, w, hr, hb, ha, hc⟩ := hlocal z hz
  refine ⟨r, hr, hb, ?_⟩
  intro t ht hp
  by_contra htz
  obtain ⟨g, hg⟩ := hp.2
  have hn : (t-z)^m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr htz)
  have hq : AnalyticAt ℂ (fun s => w s g / (s-z)^m) t :=
    (ha g t ht).div ((analyticAt_id.sub analyticAt_const).pow m) hn
  have he : (fun s => A s g) =ᶠ[𝓝 t] (fun s => w s g / (s-z)^m) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht, isOpen_ne.mem_nhds htz]
      with s hs hsz
    rw [hc s hs hsz g, mul_div_cancel_left₀ _
      (pow_ne_zero m (sub_ne_zero.mpr hsz))]
  exact hg (hq.congr he.symm)

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
variable {B : JointRootAlignedSources R N} {v : R.A.UnitQuotient}

end DedekindZetaZeroFree.KPScalarContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.ReconstructionDenominatorPoleSet
section






noncomputable section
open Filter
open scoped Topology
namespace DedekindZetaZeroFree.ResidueContinuity.ScalarSourcePoleGeometry

theorem analytic_zeroSet_isolated {O : Set ℂ} (hO : IsOpen O)
    (hconn : IsPreconnected O) (q : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q O)
    {a : ℂ} (ha : a ∈ O) (hqa : q a ≠ 0) :
    IsolatedPoles O {s | s ∈ O ∧ q s = 0} := by
  have hne : ∀ᶠ s in codiscreteWithin O, q s ≠ 0 := by
    rcases hq.eqOn_zero_or_eventually_ne_zero_of_preconnected hconn with hz | hn
    · exact (hqa (hz ha)).elim
    · exact hn
  intro z hz
  have hlocal := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hne z hz
  have hall : ∀ᶠ s in 𝓝 z, s ≠ z → s ∈ O → q s ≠ 0 := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
      eventually_nhdsWithin_iff.mp hlocal
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨t, ht, htO⟩ := Metric.isOpen_iff.mp hO z hz
  refine ⟨min r t, lt_min hr ht,
    (Metric.ball_subset_ball (min_le_right _ _)).trans htO, ?_⟩
  intro s hs hp
  by_contra hsz
  exact hball ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _)) hsz hp.1 hp.2

end DedekindZetaZeroFree.ResidueContinuity.ScalarSourcePoleGeometry

namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms ResidueContinuity.ScalarSourcePoleGeometry
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}
variable {B : JointRootAlignedSources R N} {v : R.A.UnitQuotient}

theorem SelectedScalarBranch.germ_eq_of_weighted_chamber
    (D : SelectedScalarBranch R B v) (q : ℂ → ℂ) (A : ℂ → Functions R)
    (hq : AnalyticOnNhd ℂ q KPContinuation.spectralDomain)
    (hq0 : q 0 ≠ 0)
    (hA : ∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain)
    (hch : ∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
      A s g = q s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        B.sources.K (B.sources.flat v) s g)
    (g : Group R) {s : ℂ} (hs : s ∈ KPContinuation.spectralDomain) :
    (fun z => D.E z g) =ᶠ[𝓝[≠] s] (fun z => A z g / q z) := by
  have he : (fun z => q z * D.E z g) =ᶠ[𝓝[≠] s] (fun z => A z g) := by
    apply KPMsSameContinuationGreen.ContinuationUniqueness.meromorphic_germ_unique
      (hq.meromorphicOn.mul (D.normal g).meromorphicOn) (hA g)
      KPContinuation.spectralDomain_isConnected.isPreconnected
      (isOpen_lt continuous_const Complex.continuous_re)
      KPContinuation.convergenceHalfPlane_subset_spectralDomain
      ⟨1, by norm_num⟩ _ hs
    intro z hz
    change q z * D.E z g = A z g
    rw [D.chamber z hz g, hch z hz g]
  have hne : ∀ᶠ z in codiscreteWithin KPContinuation.spectralDomain, q z ≠ 0 := by
    rcases hq.eqOn_zero_or_eventually_ne_zero_of_preconnected
      KPContinuation.spectralDomain_isConnected.isPreconnected with hz | hn
    · exact (hq0 (hz (by norm_num [KPContinuation.spectralDomain]))).elim
    · exact hn
  have hlocal := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hne s hs
  filter_upwards [he, hlocal,
    nhdsWithin_le_nhds (KPContinuation.spectralDomain_isOpen.mem_nhds hs)] with z he hn hz
  rw [← he, mul_div_cancel_left₀ _ (hn hz)]

theorem selectedPoleSet_of_weighted_comparison
    (D : SelectedScalarBranch R B v) (P : Set ℂ)
    (hP : P ⊆ KPContinuation.spectralDomain)
    (hi : IsolatedPoles KPContinuation.spectralDomain P)
    (q : ℂ → ℂ) (A : ℂ → Functions R)
    (hq : AnalyticOnNhd ℂ q KPContinuation.spectralDomain) (hq0 : q 0 ≠ 0)
    (hA : ∀ g, MeromorphicOn (fun s => A s g) KPContinuation.spectralDomain)
    (hch : ∀ s, (1 / 3 : ℝ) < s.re → ∀ g,
      A s g = q s * KPLiteralRaw.eisenstein F R.A.zeta12 R.A.primitive_zeta12
        B.sources.K (B.sources.flat v) s g)
    (hreg : ∀ s ∈ KPContinuation.spectralDomain, s ∉ P →
      ∀ g, AnalyticAt ℂ (fun z => A z g) s) :
    Nonempty (SelectedPoleSet D) := by
  let Z : Set ℂ := {s | s ∈ KPContinuation.spectralDomain ∧ q s = 0}
  have hZi : IsolatedPoles KPContinuation.spectralDomain Z :=
    analytic_zeroSet_isolated KPContinuation.spectralDomain_isOpen
      KPContinuation.spectralDomain_isConnected.isPreconnected q hq
      (by norm_num [KPContinuation.spectralDomain]) hq0
  apply selectedPoleSet_of_regular D (P ∪ Z)
    (fun _ hs => hs.elim (fun hp => hP hp) (fun hz => hz.1)) (hi.union hZi)
  intro s hs hn g
  have hnp : s ∉ P := fun hp => hn (Or.inl hp)
  have hqne : q s ≠ 0 := fun hz => hn (Or.inr ⟨hs, hz⟩)
  exact D.analyticAt_of_germ g hs ((hreg s hs hnp g).div (hq s hs) hqne)
    (D.germ_eq_of_weighted_chamber q A hq hq0 hA hch g hs)

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.EvaluationSimplePoleBounds
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource
open MomentSources ThetaExpansion
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.FiniteWordNumerator renaming finite_word_numerator → finite_word_numerator

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_scalar_order_zero
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (B : JointRootAlignedSources R N) (v : R.A.UnitQuotient) (D : SelectedScalarBranch R B v) :
    ∀ g, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => D.E s g) 0 := by
  let ζ := R.A.zeta12
  let hζ := R.A.primitive_zeta12
  letI : T2Space (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : LocallyCompactSpace (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.1
  letI : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨L⟩ := KPGlobalProductPolarizationCharacter.exists_compatible_local_data F ζ hζ
  obtain ⟨C, _⟩ := KPGlobalTorusFiniteStages.compatibleModelData_exists F ζ hζ L
  obtain ⟨Haar, _, _, P, ⟨H⟩⟩ :=
    kp_ms_fixed_haar_disintegration F ζ hζ
      (Measure.haar : Measure (KPLiteralRaw.G F ζ hζ)) inferInstance
  obtain ⟨Q, A, T, r, hQ, hQ0, hA, hch, hr, _, _, hT, hclear⟩ :=
    finite_word_numerator F ζ hζ C Haar P H
      B.sources.K B.sources.iwasawa (B.sources.flat v)
  apply ResidueContinuity.selected_order_of_reconstruction_numerator D Q A hQ hQ0 hA hch
  intro g
  refine ⟨fun s => T s g, hT g 0 (Metric.mem_ball_self hr), ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
    self_mem_nhdsWithin] with s hs hne
  exact hclear s hs hne g

end DedekindZetaZeroFree.EisensteinSmoothGerms.ScalarSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ScalarPoleOrder
section






namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources EisensteinSmoothGerms
open scoped Topology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem selected_scalar_order_at_zero_ge_neg_one
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R} (B : JointRootAlignedSources R N)
    (v : R.A.UnitQuotient) (D : SelectedScalarBranch R B v) :
    ∀ g, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (fun s => D.E s g) 0 := by
  exact EisensteinSmoothGerms.ScalarSource.selected_scalar_order_zero R B v D

end DedekindZetaZeroFree.ThetaExpansion

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothGermRestrictionAndTransport
section






noncomputable section
namespace DedekindZetaZeroFree.KPScalarContinuation
open MomentSources EisensteinSmoothGerms

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}

theorem upgrade_of_independent_smooth_germ {C D : ScalarContinuation R Q}
    {v : R.A.UnitQuotient} (H : ScalarGerm C v) (G : IndividualSmoothGerm D v) :
    ∃ J : IndividualSmoothGerm C v,
      J.radius ≤ H.radius ∧ ∀ s, s ∈ Metric.ball (0 : ℂ) J.radius →
        J.cleared s = (H.cleared s : Functions R) := by
  let ρ := min H.radius G.radius
  have hp : 0 < ρ := lt_min H.radius_pos G.radius_pos
  have hH : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 H.radius :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hG : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 G.radius :=
    Metric.ball_subset_ball (min_le_right _ _)
  let J : IndividualSmoothGerm C v := {
    radius := ρ
    radius_pos := hp
    cleared := G.cleared
    clears := by
      intro s hs hn
      rw [← scalar_smooth_cleared_unique H G s hs]
      exact H.clears s (hH hs) hn
    smooth := fun s hs => G.smooth s (hG hs)
    analytic := fun g => (G.analytic g).mono hG
    coefficients := G.coefficients
    coefficients_smooth := G.coefficients_smooth
    compact_smooth_taylor := fun g m K hK hKd r hr hrρ =>
      G.compact_smooth_taylor g m K hK hKd r hr (hrρ.trans_le (min_le_right _ _)) }
  exact ⟨J, min_le_left _ _, fun s hs => (scalar_smooth_cleared_unique H G s hs).symm⟩

end DedekindZetaZeroFree.KPScalarContinuation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Convolution.NormalizedParameterSpan
section









noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource
open KPLiteralRaw
open KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.ConvolutionSpan.ActualSourceStage
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming half_ne_zero → half_ne_zero
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming half_one → half_one
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming half_mul → half_mul
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming cToBorel → cToBorel
open _root_.DedekindZetaZeroFree.KPSpatialSmoothing renaming actual_cover_of_torus_cosets → actual_cover_of_torus_cosets

open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.FiniteScalarEvaluation renaming finite_evaluation_reconstruction → finite_evaluation_reconstruction
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 theorem target_subgroup_eq :
    (KPSpatialSmoothing.P0 F ζ hζ).H = R F ζ hζ := by
  unfold KPSpatialSmoothing.P0 KPMsRationalCompactCrossPairing.targetPolarization
  rw [KPMsRationalCompactCrossPairing.actual_weyl_fibre]
  rfl

 def sourceH : KPSpatialSmoothing.actualC F ζ hζ →* R F ζ hζ :=
  (MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ)).toMonoidHom.comp
    (KPSpatialSmoothing.actualHCoordinate F ζ hζ)

 def sourceChi : KPSpatialSmoothing.actualC F ζ hζ →* ℂ where
  toFun c := KPGlobalTorusFunctionData.deltaHalf F ζ hζ (sourceH F ζ hζ c).val *
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (sourceH F ζ hζ c) : ℂ)
  map_one' := by simp only [map_one, Subgroup.coe_one, half_one, Units.val_one, mul_one]
  map_mul' c d := by
    simp only [map_mul, Subgroup.coe_mul, half_mul, Units.val_mul]
    ring

 theorem sourceChi_hN (h : (KPSpatialSmoothing.P0 F ζ hζ).H)
    (x : KPAdeles F) (c : KPSpatialSmoothing.actualC F ζ hζ)
    (hc : c.val = h.val.val * KPGlobalTorusFunctionData.N F ζ hζ x) :
    sourceChi F ζ hζ c = KPGlobalTorusFunctionData.deltaHalf F ζ hζ h.val *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
        ((MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ)) h) : ℂ) := by
  have hh : KPSpatialSmoothing.actualHCoordinate F ζ hζ c = h := by
    have he : cToBorel F ζ hζ c =
      ActualBorelRetraction.torusInBorel F ζ hζ h.val *
      ActualBorelRetraction.rootInBorel F ζ hζ (Multiplicative.ofAdd x) := Subtype.ext hc
    apply Subtype.ext
    change ActualBorelRetraction.retraction F ζ hζ _ = h.val
    rw [he, map_mul, ActualBorelRetraction.retraction_torus,
      ActualBorelRetraction.retraction_root, mul_one]
  change KPGlobalTorusFunctionData.deltaHalf F ζ hζ
      ((MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ))
        (KPSpatialSmoothing.actualHCoordinate F ζ hζ c)).val *
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ
      ((MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ))
        (KPSpatialSmoothing.actualHCoordinate F ζ hζ c)) : ℂ) = _
  rw [hh]
  rfl

private theorem half_power (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalExceptionalParameter.realLogPower
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) (1 / 2) =
        KPGlobalTorusFunctionData.deltaHalf F ζ hζ t := by
  have hp : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
  unfold KPGlobalTorusFunctionData.deltaHalf KPGlobalExceptionalParameter.realLogPower
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

 theorem source_covariant (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (μ : Measure K)
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (s : ℂ) (h : C(K, ℂ))
    (c : KPSpatialSmoothing.actualC F ζ hζ) (g : G F ζ hζ) :
    source F ζ hζ K hK μ f a s h (c.val * g) =
      sourceChi F ζ hζ c * source F ζ hζ K hK μ f a s h g := by
  obtain ⟨r, x, hc⟩ := (KPSpatialSmoothing.mem_actualC_iff F ζ hζ c.val).mp c.property
  have hh := source_covariance F ζ hζ K hK μ f a s h
    ((MulEquiv.subgroupCongr (target_subgroup_eq F ζ hζ)) r) x g
  rw [half_power] at hh
  rw [sourceChi_hN F ζ hζ r x c hc, hc]
  exact hh

private theorem normalized_parameter_span_finite
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (h : C(K, ℂ))
    (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    Module.Finite ℂ (Submodule.span ℂ
      (Set.range (fun s : ℂ => source F ζ hζ K hK μ f a s h))) := by
  obtain ⟨W, hW, hhW, hi⟩ := representative_kernelFinite F ζ hζ K h hh
  let := hW
  obtain ⟨J, hJ⟩ := CommonLevel.source_uniform_level F ζ hζ K hK f a
  let D := KPLiteralChamber.literalIwasawa F ζ hζ K hK
  obtain ⟨J0, n, r, hle, hnorm, htorus⟩ :=
    KPSpatialSmoothing.actual_normalized_torus_finite_cover F ζ hζ D J
  have hcover := actual_cover_of_torus_cosets F ζ hζ D J0 n r hnorm htorus
  let C := KPSpatialSmoothing.actualC F ζ hζ
  let χ := sourceChi F ζ hζ
  let JG := KPGlobalTorusFunctionData.globalLevel F ζ hζ J0
  let τ := kernelOn F ζ hζ K W hi
  let ρ := CovariantSampling.rho_J C K JG χ hnorm
  let A := τ.IntertwiningMap ρ
  have hcov : ∀ g : G F ζ hζ, ∃ (i : Fin n) (c : C) (k : K) (j : JG),
      g = c.val * (r i).val * k.val * j.val := by
    intro g
    obtain ⟨i, u, x, k, j, hg⟩ := hcover g
    let c : C := ⟨u.val.val * KPGlobalTorusFunctionData.N F ζ hζ x,
      (KPSpatialSmoothing.mem_actualC_iff F ζ hζ _).mpr ⟨u, x, rfl⟩⟩
    exact ⟨i, c, k, j, hg⟩
  let : Module.Finite ℂ A := by
    change Module.Finite ℂ (τ.IntertwiningMap (CovariantSampling.rho_J C K JG χ hnorm))
    exact CovariantSampling.intertwiningMap_finiteDimensional
      (W := W) C K JG χ n (fun i => (r i).val) hcov hnorm τ
  let T : ℂ → A := fun s =>
    { toLinearMap :=
        { toFun := fun w => ⟨source F ζ hζ K hK μ f a s w.val, by
            exact ⟨source_covariant F ζ hζ K hK μ f a s w.val,
              fun j g => hJ μ s w.val g j.val (hle j.property)⟩⟩
          map_add' := by intro u v; exact Subtype.ext ((sourceMap F ζ hζ K hK μ f a s).map_add u.val v.val)
          map_smul' := by intro c u; exact Subtype.ext ((sourceMap F ζ hζ K hK μ f a s).map_smul c u.val) }
      isIntertwining' := by
        intro k
        ext w g
        exact congrFun (source_intertwines F ζ hζ K hK μ f a s w.val k) g }
  let ev : A →ₗ[ℂ] Functions F ζ hζ :=
    { toFun := fun t => (t ⟨h, hhW⟩).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hsub : Submodule.span ℂ (Set.range (fun s : ℂ => source F ζ hζ K hK μ f a s h)) ≤ ev.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact ⟨T s, rfl⟩
  let : Module.Finite ℂ ev.range := Module.Finite.range ev
  exact Module.Finite.of_injective (Submodule.inclusion hsub)
    (Submodule.inclusion_injective hsub)

 theorem normalized_entire_finite_expansion
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (f : Flat F ζ hζ K) (a : G F ζ hζ) (h : C(K, ℂ))
    (hh : h ∈ TauCeti.representativeSubmodule ℂ K) :
    ∃ (n : ℕ) (v : Fin n → Functions F ζ hζ) (c : Fin n → ℂ → ℂ),
      (∀ j, v j ∈ Submodule.span ℂ
        (Set.range (fun s : ℂ => source F ζ hζ K hK μ f a s h))) ∧
      (∀ j, AnalyticOnNhd ℂ (c j) Set.univ) ∧
      ∀ s, source F ζ hζ K hK μ f a s h = ∑ j, c j s • v j := by
  let V := Submodule.span ℂ (Set.range (fun s : ℂ => source F ζ hζ K hK μ f a s h))
  let : Module.Finite ℂ V := normalized_parameter_span_finite F ζ hζ K hK μ f a h hh
  obtain ⟨n, m, x, A, b, hb⟩ :=
    finite_evaluation_reconstruction V
  let c : Fin n → ℂ → ℂ := fun j s => ∑ i, A j i * source F ζ hζ K hK μ f a s h (x i)
  refine ⟨n, fun j => (b j).val, c, fun j => (b j).property, ?_, ?_⟩
  · intro j s _
    apply Finset.analyticAt_fun_sum
    intro i _
    have hs : AnalyticAt ℂ (fun s => source F ζ hζ K hK μ f a s h (x i)) s :=
      (normalized_source_entire F ζ hζ K hK μ f a h (x i)).analyticAt s
    exact analyticAt_const.mul hs
  · intro s
    funext g
    have hv : source F ζ hζ K hK μ f a s h ∈ V := Submodule.subset_span ⟨s, rfl⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c] using hb ⟨_, hv⟩ g

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.NormalizedFiniteSource

end

end
