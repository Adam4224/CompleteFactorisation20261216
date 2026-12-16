-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0442
public import DZ436.P0455
public import DZ436.P0461
public import DZ436.P0274
public import DZ436.P0472
public import DZ436.P0488
public import DZ436.P0273
public import DZ436.P0489
public import DZ436.P0427
public import DZ436.P0468

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Probes.NormOneFrequencyShape
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

namespace ProbePoissonSheet
variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _

local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

def principalNorm (A : SArithmeticData F) (h : A.R) : ℝ :=
  (Nat.card (A.R ⧸ Ideal.span ({h} : Set A.R)) : ℝ)

def fieldUnit (A : SArithmeticData F) (h : A.R) (hh : h ≠ 0) : Fˣ :=
  Units.mk0 (h : F) (by exact_mod_cast hh)

def frequency (A : SArithmeticData F) (X : ℝ) (s a h : A.R) :
    SLocalProduct F A.Sf :=
  (ProbeSheet.ell A (principalNorm A s * X)).val *
    sLocalDiagonal F A.Sf ((h : F) / ((s : F) * (a : F)))

theorem principalNorm_eq_modulus (A : SArithmeticData F) (h : A.R) (hh : h ≠ 0) :
    principalNorm A h = A.norm (A.diagonal (fieldUnit A h hh)) ∧
    0 < principalNorm A h := by
  let J : {J : Ideal A.R // J ≠ ⊥} :=
    ⟨Ideal.span {h}, Ideal.span_singleton_eq_bot.not.mpr hh⟩
  let I : A.Exterior := A.exteriorIdealEquiv.symm J
  have hI : A.extendIdeal I = Ideal.span {h} := by
    rw [← A.exteriorIdealEquiv_apply I]
    exact congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply J)
  have hgen : A.Generates I h := ⟨hh, hI.symm⟩
  have hnorm : principalNorm A h = A.exteriorNorm I := by
    unfold principalNorm
    rw [← hI, A.exteriorResidue_card]
    rfl
  rw [hnorm]
  exact ⟨(A.generator_norm I h hgen (fieldUnit A h hh) (by rfl)).symm,
    A.exteriorNorm_pos I⟩

end ProbePoissonSheet

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.RadialFourierSheetTranslation
section







set_option synthInstance.maxHeartbeats 160000

namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

namespace ProbeSheetTranslation
variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _

local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

def fieldUnit (A : SArithmeticData F) (r : A.R) (hr : r ≠ 0) : Fˣ :=
  Units.mk0 (r : F) (by exact_mod_cast hr)

def q (A : SArithmeticData F) (r : A.R) (hr : r ≠ 0) : ℝ :=
  A.norm (A.diagonal (fieldUnit A r hr))

def translatedFourier (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : Measure (SLocalProduct F A.Sf))
    (W0 : SLocalProduct F A.Sf → ℂ)
    (x : (SLocalProduct F A.Sf)ˣ) (t : A.G1) : ℂ :=
  ProbeWeight.fourier F A.Sf e μ W0 ((ProbeSheet.localUnits A t.val * x).val)

def fractionPoint (A : SArithmeticData F) (X : ℝ) (hX : 0 < X)
    (s a h : A.R) (hs : s ≠ 0) (ha : a ≠ 0) (hh : h ≠ 0) :
    (SLocalProduct F A.Sf)ˣ :=
  ProbeSheet.ell A (q A s hs * X) *
    ProbeSheet.localUnits A (A.diagonal (fieldUnit A h hh)) /
    (ProbeSheet.localUnits A (A.diagonal (fieldUnit A s hs)) *
      ProbeSheet.localUnits A (A.diagonal (fieldUnit A a ha)))

private theorem norm_mul (A : SArithmeticData F) (x y : A.G) :
    A.norm (x * y) = A.norm x * A.norm y := by
  simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    Units.val_mul, _root_.norm_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_div (A : SArithmeticData F) (x y : A.G) :
    A.norm (x / y) = A.norm x / A.norm y := by
  simp [SArithmeticData.norm, norm_div, div_pow, Finset.prod_div_distrib,
    mul_div_mul_comm]

private theorem norm_pos (A : SArithmeticData F) (x : A.G) : 0 < A.norm x := by
  apply mul_pos
  · apply Finset.prod_pos
    intro w hw
    exact pow_pos (norm_pos_iff.mpr (x.1 w).ne_zero) _
  · apply Finset.prod_pos
    intro v hv
    exact norm_pos_iff.mpr (x.2 v).ne_zero

private theorem norm_ell (A : SArithmeticData F) (T : ℝ) (hT : 0 < T) :
    A.norm ((ProbeSheet.localUnits A).symm (ProbeSheet.ell A T)) = T := by
  simp only [ProbeSheet.ell, dif_pos hT, MulEquiv.symm_apply_apply]
  exact A.norm_radialSection T hT

end ProbeSheetTranslation

local instance instTranslationG1Measurable {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance instTranslationG1Borel {F : Type} [Field F] [NumberField F]
    (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

set_option maxHeartbeats 1000000

theorem probe_sheet_shape_translation (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (dt : @Measure A.G1 (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν)
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (hnormalized : ProbeSheet.HaarDisintegration A ν dt)
    (w : InfinitePlace F)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : (SLocalProduct F A.Sf)ˣ) (T : ℝ),
        0 < T → A.norm ((ProbeSheet.localUnits A).symm x) = T →
          Integrable (ProbeSheetTranslation.translatedFourier A e μ W0 x) dt ∧
          (∫ t, ProbeSheetTranslation.translatedFourier A e μ W0 x t ∂dt) =
            ProbeSheet.envelope A e μ dt W0 T ∧
          (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0 x t‖ ∂dt) =
            (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0
              (ProbeSheet.ell A T) t‖ ∂dt) ∧
          (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0 x t‖ ∂dt) ≤
            C * T ^ (-σ) := by
  letI := hdt
  have hm := probe_sheet_mellin_estimates_of_disintegration F A e he htrace hne
    μ ν dt hμ hν hdt hnormalized w W0 W1 hW0 hcompact hannular
  obtain ⟨C, hC, hbound⟩ := hm.2.1 σ 0 hσ
  refine ⟨C, hC, ?_⟩
  intro x T hT hx
  let k : A.G1 := ⟨(ProbeSheet.localUnits A).symm x /
      (ProbeSheet.localUnits A).symm (ProbeSheet.ell A T), by
    change A.norm _ = 1
    rw [ProbeSheetTranslation.norm_div, hx, ProbeSheetTranslation.norm_ell A T hT]
    exact div_self hT.ne'⟩
  have hshift (t : A.G1) :
      ProbeSheetTranslation.translatedFourier A e μ W0 x t =
      ProbeSheetTranslation.translatedFourier A e μ W0 (ProbeSheet.ell A T) (k * t) := by
    have hu : ProbeSheet.localUnits A k.val = x / ProbeSheet.ell A T := by
      simp [k]
    have hg : ProbeSheet.localUnits A t.val * x =
        ProbeSheet.localUnits A (k.val * t.val) * ProbeSheet.ell A T := by
      rw [map_mul, hu]
      calc
        _ = (ProbeSheet.localUnits A t.val * (x / ProbeSheet.ell A T)) *
            ProbeSheet.ell A T := by
          rw [mul_assoc, div_mul_cancel]
        _ = _ := by rw [mul_comm (ProbeSheet.localUnits A t.val)]
    exact congrArg (ProbeWeight.fourier F A.Sf e μ W0 ∘ Units.val) hg
  have hflow (y : SLocalProduct F A.Sf) : ProbeSheet.complexNormFlow A w 0 y = y := by
    dsimp [ProbeSheet.complexNormFlow, SLocalProduct, InfiniteAdeleRing] at y ⊢
    apply Prod.ext
    · apply funext
      intro v
      by_cases hv : v = w
      · subst v
        simp [ProbeSheet.complexNormFlow, Function.update_self]
      · simp [ProbeSheet.complexNormFlow, hv, Function.update_self]
    · rfl
  have hb := hbound T hT
  simp only [ProbeSheet.logDerivative, iteratedDeriv_zero, hflow] at hb
  have hi : Integrable
      (ProbeSheetTranslation.translatedFourier A e μ W0 (ProbeSheet.ell A T)) dt :=
    hb.1
  have hint : (∫ t, ProbeSheetTranslation.translatedFourier A e μ W0 x t ∂dt) =
      ProbeSheet.envelope A e μ dt W0 T := by
    simp_rw [hshift]
    exact integral_mul_left_eq_self _ k
  have hnorm : (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0 x t‖ ∂dt) =
      (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0
        (ProbeSheet.ell A T) t‖ ∂dt) := by
    simp_rw [hshift]
    exact integral_mul_left_eq_self (μ := dt)
      (fun t => ‖ProbeSheetTranslation.translatedFourier A e μ W0
        (ProbeSheet.ell A T) t‖) k
  refine ⟨?_, hint, hnorm, ?_⟩
  · have hf : ProbeSheetTranslation.translatedFourier A e μ W0 x =
        fun t => ProbeSheetTranslation.translatedFourier A e μ W0
          (ProbeSheet.ell A T) (k * t) := funext hshift
    rw [hf]
    exact hi.comp_mul_left k
  · rw [hnorm]
    exact hb.2

theorem probe_sheet_shape_translation_fraction (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (dt : @Measure A.G1 (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν)
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (hnormalized : ProbeSheet.HaarDisintegration A ν dt)
    (w : InfinitePlace F)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (X : ℝ) (hX : 0 < X) (s a h : A.R)
        (hs : s ≠ 0) (ha : a ≠ 0) (hh : h ≠ 0),
        let x := ProbeSheetTranslation.fractionPoint A X hX s a h hs ha hh
        let T := X * ProbeSheetTranslation.q A h hh /
          ProbeSheetTranslation.q A a ha
        0 < T ∧ A.norm ((ProbeSheet.localUnits A).symm x) = T ∧
          Integrable (ProbeSheetTranslation.translatedFourier A e μ W0 x) dt ∧
          (∫ t, ProbeSheetTranslation.translatedFourier A e μ W0 x t ∂dt) =
            ProbeSheet.envelope A e μ dt W0 T ∧
          (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0 x t‖ ∂dt) =
            (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0
              (ProbeSheet.ell A T) t‖ ∂dt) ∧
          (∫ t, ‖ProbeSheetTranslation.translatedFourier A e μ W0 x t‖ ∂dt) ≤
            C * T ^ (-σ) := by
  obtain ⟨C, hC, hbound⟩ := probe_sheet_shape_translation F A e he htrace hne
    μ ν dt hμ hν hdt hnormalized w W0 W1 hW0 hcompact hannular σ hσ
  refine ⟨C, hC, ?_⟩
  intro X hX s a h hs ha hh
  let x := ProbeSheetTranslation.fractionPoint A X hX s a h hs ha hh
  let T := X * ProbeSheetTranslation.q A h hh / ProbeSheetTranslation.q A a ha
  have hspos : 0 < ProbeSheetTranslation.q A s hs :=
    ProbeSheetTranslation.norm_pos A (A.diagonal (ProbeSheetTranslation.fieldUnit A s hs))
  have hapos : 0 < ProbeSheetTranslation.q A a ha :=
    ProbeSheetTranslation.norm_pos A (A.diagonal (ProbeSheetTranslation.fieldUnit A a ha))
  have hhpos : 0 < ProbeSheetTranslation.q A h hh :=
    ProbeSheetTranslation.norm_pos A (A.diagonal (ProbeSheetTranslation.fieldUnit A h hh))
  have hT : 0 < T := div_pos (mul_pos hX hhpos) hapos
  have hx : A.norm ((ProbeSheet.localUnits A).symm x) = T := by
    dsimp [x, ProbeSheetTranslation.fractionPoint]
    rw [map_div, map_mul, map_mul, ProbeSheetTranslation.norm_div,
      ProbeSheetTranslation.norm_mul, ProbeSheetTranslation.norm_mul]
    simp only [MulEquiv.symm_apply_apply]
    rw [ProbeSheetTranslation.norm_ell A _ (mul_pos hspos hX)]
    change (ProbeSheetTranslation.q A s hs * X * ProbeSheetTranslation.q A h hh) /
      (ProbeSheetTranslation.q A s hs * ProbeSheetTranslation.q A a ha) = T
    dsimp [T]
    field_simp
  exact ⟨hT, hx, hbound x T hT hx⟩

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.PoissonJointAbsoluteMass
section











set_option synthInstance.maxHeartbeats 160000

namespace DedekindZetaZeroFree
namespace ProbeJointAbsoluteMass
noncomputable section
open scoped NumberField Classical ENNReal
open MeasureTheory NumberField

variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

def modulusNorm (A : SArithmeticData F)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) : ℝ :=
  A.exteriorNorm c.val * A.exteriorNorm n ^ 3

def lambda (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) (Z : ℝ) : ℂ :=
  ThetaReflectionData.forwardArithmeticWeight A D c n *
    (thetaReflectionGaussian (modulusNorm A c n / Z) : ℂ) /
    ((Real.sqrt (A.exteriorNorm c.val) : ℂ) * (A.exteriorNorm n : ℂ))

abbrev Index (A : SArithmeticData F) :=
  A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior × ThetaReflectionData.Row A

def frequency (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (X : ℝ) (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS)
    (n : A.Exterior) (h : ThetaReflectionData.Row A) : SLocalProduct F A.Sf :=
  (ProbeSheet.ell A (A.exteriorNorm s * X)).val *
    sLocalDiagonal F A.Sf ((h.val : F) /
      ((D.generator s : F) * (ThetaReflectionData.forwardModulus A D c n : F)))

def kernel (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (X Y Z : ℝ) (i : Index A) (t : A.G1) : ℂ :=
  (Y⁻¹ : ℂ) * (P.W1 (A.exteriorNorm i.1 / Y) : ℂ) *
    lambda A P.coefficients i.2.1 i.2.2.1 Z *
    ((Real.sqrt X / modulusNorm A i.2.1 i.2.2.1 : ℝ) : ℂ) *
    comparisonPoissonFiniteCoefficient F A P.coefficients
      i.2.1 i.2.2.1 i.1 i.2.2.2.val *
    ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
      ((ProbeSheet.localUnits A t.val).val *
        frequency A P.coefficients X i.1 i.2.1 i.2.2.1 i.2.2.2)

def absoluteMass (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS) (X Y Z : ℝ) : ℝ≥0∞ :=
  ∑' i : Index A, ∫⁻ t in P.domain.domain,
    ENNReal.ofReal ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure

def outerMoment (A : SArithmeticData F) (W1 : ProbeRealAnnularWeight) (Y : ℝ) : ℝ :=
  ∑' s : A.Exterior, |W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s

def gaussianMomentTerm (A : SArithmeticData F) (σ Z : ℝ)
    (p : ExteriorSquarefreeIdeal A.cS × A.Exterior) : ℝ :=
  (A.exteriorNorm p.1.val) ^ (σ - 1 / 2) *
    (A.exteriorNorm p.2) ^ (3 * σ - 1) *
    thetaReflectionGaussian (modulusNorm A p.1 p.2 / Z)

def gaussianMoment (A : SArithmeticData F) (σ Z : ℝ) : ℝ :=
  ∑' p : ExteriorSquarefreeIdeal A.cS × A.Exterior, gaussianMomentTerm A σ Z p

abbrev OrbitIndex (A : SArithmeticData F) :=
  A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior × ProbeOrbitNormSum.Orbit A

def orbitIntegral (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS) (X Y Z : ℝ)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (i : OrbitIndex A) : ℂ :=
  ∫ t : A.G1, kernel A ι η hS P X Y Z (i.1, i.2.1, i.2.2.1, ρ i.2.2.2) t
    ∂P.domain.measure

theorem joint_series_exchanges {T I : Type*} [MeasurableSpace T] [Countable I]
    (μ : Measure T) (f : I → T → ℂ)
    (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ t, ‖f i t‖ ∂μ)) :
    (∀ᵐ t ∂μ, Summable (fun i => ‖f i t‖) ∧ Summable (fun i => f i t)) ∧
    Integrable (fun t => ∑' i, f i t) μ ∧
    Summable (fun i => ‖∫ t, f i t ∂μ‖) ∧
    (∫ t, ∑' i, f i t ∂μ) = ∑' i, ∫ t, f i t ∂μ ∧
    (∀ (J : Type) (e : J ≃ I), (∫ t, ∑' j, f (e j) t ∂μ) =
      ∑' i, ∫ t, f i t ∂μ) ∧
    (∀ (J : Type) (g : I → J),
      Summable (fun j => ‖∑' i : {i // g i = j}, ∫ t, f i.val t ∂μ‖) ∧
      (∑' j, ∑' i : {i // g i = j}, ∫ t, f i.val t ∂μ) =
        ∑' i, ∫ t, f i t ∂μ) := by
  have hmass : (∑' i, ∫⁻ t, ‖f i t‖ₑ ∂μ) ≠ ⊤ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf _)]
    exact hs.tsum_ofReal_ne_top
  have hfinite : (∫⁻ t, ∑' i, ‖f i t‖ₑ ∂μ) ≠ ⊤ := by
    rwa [lintegral_tsum (fun i => (hf i).aestronglyMeasurable.enorm)]
  have hae : ∀ᵐ t ∂μ, Summable (fun i => ‖f i t‖) ∧ Summable (fun i => f i t) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum
      (fun i => (hf i).aestronglyMeasurable.enorm)) hfinite] with t ht
    have h := tsum_enorm_ne_top_iff_summable_norm.mp ht.ne
    exact ⟨h, h.of_norm⟩
  have hi : Integrable (fun t => ∑' i, f i t) μ := by
    refine ⟨AEStronglyMeasurable.tsum (fun i => (hf i).aestronglyMeasurable), ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt (lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)) hfinite.lt_top
  have hn : Summable (fun i => ‖∫ t, f i t ∂μ‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
  have he : (∫ t, ∑' i, f i t ∂μ) = ∑' i, ∫ t, f i t ∂μ :=
    (integral_tsum_of_summable_integral_norm hf hs).symm
  refine ⟨hae, hi, hn, he, ?_, ?_⟩
  · intro J e
    rw [show (fun t => ∑' j, f (e j) t) = (fun t => ∑' i, f i t) from
      funext (fun t => e.tsum_eq (fun i => f i t))]
    exact he
  · intro J g
    have hg := hn.of_norm.hasSum.tsum_fiberwise g
    exact ⟨summable_norm_iff.mpr hg.summable, hg.tsum_eq⟩

theorem diagonal_injective (A : SArithmeticData F) : Function.Injective A.diagonal := by
  intro x y h
  apply Units.ext
  let w : InfinitePlace F := Classical.choice inferInstance
  have hw := congrArg (fun g : A.G => ((g.1 w : w.Completion))) h
  exact (algebraMap F w.Completion).injective hw

def gamma1Hom (A : SArithmeticData F) : ProbeOrbitNormSum.Gamma A →* A.Gamma1 where
  toFun γ := ⟨⟨A.diagonal γ.val.val, A.Gamma_le_G1 (by
    obtain ⟨u, hu⟩ := γ.property
    change A.diagonal γ.val.val ∈ (A.U.map (powMonoidHom 6)).map A.diagonal
    apply Subgroup.mem_map.mpr
    refine ⟨γ.val.val, ?_, rfl⟩
    apply Subgroup.mem_map.mpr
    exact ⟨u.val, u.property, congrArg Subtype.val hu⟩)⟩, by
    change A.diagonal γ.val.val ∈ (A.U.map (powMonoidHom 6)).map A.diagonal
    obtain ⟨u, hu⟩ := γ.property
    exact Subgroup.mem_map.mpr ⟨γ.val.val, Subgroup.mem_map.mpr
      ⟨u.val, u.property, congrArg Subtype.val hu⟩, rfl⟩⟩
  map_one' := by apply Subtype.ext; apply Subtype.ext; exact map_one _
  map_mul' x y := by apply Subtype.ext; apply Subtype.ext; exact map_mul _ _ _

def gamma1Equiv (A : SArithmeticData F) : ProbeOrbitNormSum.Gamma A ≃* A.Gamma1 :=
  MulEquiv.ofBijective (gamma1Hom A) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact diagonal_injective A (congrArg (fun γ : A.Gamma1 => γ.val.val) h)
    · intro γ
      have hγ : γ.val.val ∈ (A.U.map (powMonoidHom 6)).map A.diagonal := γ.property
      obtain ⟨v, hv, heq⟩ := Subgroup.mem_map.mp hγ
      obtain ⟨u, hu, huv⟩ := Subgroup.mem_map.mp hv
      let a : A.U := ⟨u, hu⟩
      let b : ProbeOrbitNormSum.Gamma A := ⟨a ^ 6, ⟨a, rfl⟩⟩
      refine ⟨b, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change A.diagonal (u ^ 6) = γ.val.val
      exact (congrArg A.diagonal huv).trans heq)

theorem orbit_regrouping {H G N O B : Type*}
    [MeasurableSpace H] [Group G] [MulAction G H] [MulAction G N]
    [Countable G] [Countable B] [Countable N] [Countable O]
    [MeasurableConstSMul G H]
    (μ : Measure H) [SMulInvariantMeasure G H μ]
    (D : Set H) (hD : IsFundamentalDomain G D μ)
    (ρ : O → N) (e : O × G ≃ N) (he : ∀ p, e p = p.2 • ρ p.1)
    (f : B → N → H → ℂ) (hm : ∀ b n, AEStronglyMeasurable (f b n) μ)
    (ht : ∀ b n (g : G) t, f b (g • n) t = f b n (g • t))
    (hi : ∀ p : B × N, IntegrableOn (f p.1 p.2) D μ)
    (hs : Summable (fun p : B × N => ∫ t in D, ‖f p.1 p.2 t‖ ∂μ)) :
    Summable (fun p : B × O => ‖∫ t, f p.1 (ρ p.2) t ∂μ‖) ∧
    Summable (fun p : B × O => ∫ t, f p.1 (ρ p.2) t ∂μ) ∧
    (∑' p : B × N, ∫ t in D, f p.1 p.2 t ∂μ) =
      ∑' p : B × O, ∫ t, f p.1 (ρ p.2) t ∂μ := by
  let E : (B × O) × G ≃ B × N :=
    (Equiv.prodAssoc B O G).trans (Equiv.prodCongr (Equiv.refl B) e)
  have hE (p : (B × O) × G) : E p = (p.1.1, p.2 • ρ p.1.2) := by
    simp [E, he]
  have hsE := hs.comp_injective E.injective
  have hInt (p : B × O) : Integrable (f p.1 (ρ p.2)) μ := by
    refine ⟨hm _ _, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    rw [hD.lintegral_eq_tsum'']
    have hsg : Summable (fun g : G => ∫ t in D, ‖f p.1 (g • ρ p.2) t‖ ∂μ) := by
      simpa only [Function.comp_def, hE] using hsE.prod_factor p
    have hn (g : G) : IntegrableOn (f p.1 (g • ρ p.2)) D μ := hi (p.1, g • ρ p.2)
    simp_rw [← ht p.1 (ρ p.2)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hn _)]
    exact hsg.tsum_ofReal_ne_top.lt_top
  have hn : Summable (fun p : B × N => ‖∫ t in D, f p.1 p.2 t ∂μ‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
  have hrow (p : B × O) :
      (∑' g : G, ∫ t in D, f p.1 (g • ρ p.2) t ∂μ) =
        ∫ t, f p.1 (ρ p.2) t ∂μ := by
    simp_rw [ht]
    exact (hD.integral_eq_tsum'' _ (hInt p)).symm
  have hf := hn.of_norm.comp_injective E.injective
  have hnorm : Summable (fun p : B × O => ‖∑' g : G,
      ∫ t in D, f p.1 (g • ρ p.2) t ∂μ‖) := by
    have hh := (hn.comp_injective E.injective).prod
    apply hh.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    simpa only [Function.comp_def, hE] using
      norm_tsum_le_tsum_norm ((hn.comp_injective E.injective).prod_factor p)
  simp_rw [hrow] at hnorm
  refine ⟨hnorm, hnorm.of_norm, ?_⟩
  rw [← E.tsum_eq]
  calc
    _ = ∑' p : B × O, ∑' g : G,
        ((fun p : B × N => ∫ t in D, f p.1 p.2 t ∂μ) ∘ E) (p, g) := hf.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro p
      simpa only [Function.comp_def, hE] using hrow p

set_option maxHeartbeats 1000000 in
def blockEquiv (A : SArithmeticData F) (N : Type*) :
    (A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior) × N ≃
      A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior × N :=
  (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _))

set_option maxHeartbeats 1000000 in
theorem arithmetic_orbit_regrouping (A : SArithmeticData F)
    (D : NormalizedProbe.DomainData A)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : ProbeOrbitNormSum.IsRepresentativeSection A ρ)
    (f : Index A → A.G1 → ℂ)
    (hm : ∀ i, AEStronglyMeasurable (f i) D.measure)
    (ht : ∀ s c n h (γ : ProbeOrbitNormSum.Gamma A) t,
      f (s,c,n,γ • h) t = f (s,c,n,h) ((gamma1Equiv A γ).val * t))
    (hi : ∀ i, IntegrableOn (f i) D.domain D.measure)
    (hs : Summable (fun i => ∫ t in D.domain, ‖f i t‖ ∂D.measure)) :
    Summable (fun i : OrbitIndex A => ‖∫ t, f (i.1,i.2.1,i.2.2.1,ρ i.2.2.2) t ∂D.measure‖) ∧
    Summable (fun i : OrbitIndex A => ∫ t, f (i.1,i.2.1,i.2.2.1,ρ i.2.2.2) t ∂D.measure) ∧
    (∑' i : Index A, ∫ t in D.domain, f i t ∂D.measure) =
      ∑' i : OrbitIndex A, ∫ t, f (i.1,i.2.1,i.2.2.1,ρ i.2.2.2) t ∂D.measure := by
  have hcount := ProbeOrbitNormSum.indices_countable A
  letI : Countable (ProbeOrbitNormSum.Nonzero A) := hcount.1
  letI : Countable (ProbeOrbitNormSum.Gamma A) := hcount.2.2.1
  letI : Countable (ProbeOrbitNormSum.Orbit A) := hcount.2.2.2.2.1
  letI : Countable A.Exterior := hcount.2.2.2.2.2.1
  letI : Countable (ExteriorSquarefreeIdeal A.cS) := inferInstanceAs (Countable {I : A.Exterior // Squarefree I.val})
  letI := D.haar
  letI : MulAction (ProbeOrbitNormSum.Gamma A) A.G1 :=
    MulAction.compHom A.G1 (gamma1Equiv A).toMonoidHom
  letI : MeasurableConstSMul (ProbeOrbitNormSum.Gamma A) A.G1 := ⟨fun γ =>
    measurable_const_mul ((gamma1Equiv A γ).val)⟩
  letI : SMulInvariantMeasure (ProbeOrbitNormSum.Gamma A) A.G1 D.measure := by
    constructor
    intro γ s hs
    exact measure_preimage_mul D.measure ((gamma1Equiv A γ).val) s
  have hFD : IsFundamentalDomain (ProbeOrbitNormSum.Gamma A) D.domain D.measure := by
    apply IsFundamentalDomain.mk' D.measurable.nullMeasurableSet
    intro t
    obtain ⟨γ,hγ,hu⟩ := D.fundamental t
    refine ⟨(gamma1Equiv A).symm γ, ?_, ?_⟩
    · change (gamma1Equiv A ((gamma1Equiv A).symm γ)).val * t ∈ D.domain
      simpa using hγ
    · intro δ hδ
      apply (gamma1Equiv A).injective
      exact (hu _ hδ).trans (by simp)
  let e : ProbeOrbitNormSum.Orbit A × ProbeOrbitNormSum.Gamma A ≃ ProbeOrbitNormSum.Nonzero A :=
    Equiv.ofBijective _ (ProbeOrbitNormSum.sectionMultiply_bijective A ρ hρ)
  let B := A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior
  let fn : B → ProbeOrbitNormSum.Nonzero A → A.G1 → ℂ :=
    fun b h => f (b.1,b.2.1,b.2.2,h)
  let hb := blockEquiv A (ProbeOrbitNormSum.Nonzero A)
  let ho := blockEquiv A (ProbeOrbitNormSum.Orbit A)
  have hsr := hs.comp_injective hb.injective
  have hr := orbit_regrouping D.measure D.domain hFD ρ e (fun _ => rfl) fn
    (fun b h => hm _) (fun b h γ t => ht _ _ _ _ _ _)
    (fun p => hi _) (by simpa [fn, hb, blockEquiv, Function.comp_def] using hsr)
  refine ⟨?_, ?_, ?_⟩
  · simpa [fn, ho, blockEquiv, Function.comp_def] using hr.1.comp_injective ho.symm.injective
  · simpa [fn, ho, blockEquiv, Function.comp_def] using hr.2.1.comp_injective ho.symm.injective
  · rw [← hb.tsum_eq]
    refine hr.2.2.trans ?_
    simpa [fn, ho, blockEquiv] using ho.tsum_eq
      (fun i : OrbitIndex A => ∫ t, f (i.1,i.2.1,i.2.2.1,ρ i.2.2.2) t ∂D.measure)

theorem orbit_norm_unfolding_raw {H G N O B : Type*}
    [MeasurableSpace H] [Group G] [MulAction G H] [MulAction G N]
    [Countable G] [Countable B] [Countable N] [Countable O]
    [MeasurableConstSMul G H]
    (μ : Measure H) [SMulInvariantMeasure G H μ]
    (D : Set H) (hD : IsFundamentalDomain G D μ)
    (ρ : O → N) (e : O × G ≃ N) (he : ∀ p, e p = p.2 • ρ p.1)
    (f : B → N → H → ℝ≥0∞)
    (ht : ∀ b n (g : G) t, f b (g • n) t = f b n (g • t)) :
    (∑' p : B × N, ∫⁻ t in D, f p.1 p.2 t ∂μ) =
      ∑' p : B × O, ∫⁻ t, f p.1 (ρ p.2) t ∂μ := by
  let E : (B × O) × G ≃ B × N :=
    (Equiv.prodAssoc B O G).trans (Equiv.prodCongr (Equiv.refl B) e)
  have hE (p : (B × O) × G) : E p = (p.1.1, p.2 • ρ p.1.2) := by
    simp [E, he]
  rw [← E.tsum_eq]
  calc
    _ = ∑' p : B × O, ∑' g : G,
        ((fun q : B × N => ∫⁻ t in D, f q.1 q.2 t ∂μ) ∘ E) (p, g) := ENNReal.tsum_prod'
    _ = _ := by
      apply tsum_congr
      intro p
      simp only [Function.comp_def, hE, ht]
      exact (hD.lintegral_eq_tsum'' (f p.1 (ρ p.2))).symm

set_option maxHeartbeats 1000000 in

theorem norm_unfolding_raw (A : SArithmeticData F)
    (D : NormalizedProbe.DomainData A)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : ProbeOrbitNormSum.IsRepresentativeSection A ρ)
    (f : Index A → A.G1 → ℝ≥0∞)
    (ht : ∀ s c n h (γ : ProbeOrbitNormSum.Gamma A) t,
      f (s,c,n,γ • h) t = f (s,c,n,h) ((gamma1Equiv A γ).val * t))
    : (∑' i : Index A, ∫⁻ t in D.domain, f i t ∂D.measure) =
      ∑' i : OrbitIndex A, ∫⁻ t, f (i.1,i.2.1,i.2.2.1,ρ i.2.2.2) t ∂D.measure := by
  have hcount := ProbeOrbitNormSum.indices_countable A
  letI : Countable (ProbeOrbitNormSum.Nonzero A) := hcount.1
  letI : Countable (ProbeOrbitNormSum.Gamma A) := hcount.2.2.1
  letI : Countable (ProbeOrbitNormSum.Orbit A) := hcount.2.2.2.2.1
  letI : Countable A.Exterior := hcount.2.2.2.2.2.1
  letI : Countable (ExteriorSquarefreeIdeal A.cS) := inferInstanceAs (Countable {I : A.Exterior // Squarefree I.val})
  letI := D.haar
  letI : MulAction (ProbeOrbitNormSum.Gamma A) A.G1 :=
    MulAction.compHom A.G1 (gamma1Equiv A).toMonoidHom
  letI : MeasurableConstSMul (ProbeOrbitNormSum.Gamma A) A.G1 := ⟨fun γ =>
    measurable_const_mul ((gamma1Equiv A γ).val)⟩
  letI : SMulInvariantMeasure (ProbeOrbitNormSum.Gamma A) A.G1 D.measure := by
    constructor
    intro γ s hs
    exact measure_preimage_mul D.measure ((gamma1Equiv A γ).val) s
  have hFD : IsFundamentalDomain (ProbeOrbitNormSum.Gamma A) D.domain D.measure := by
    apply IsFundamentalDomain.mk' D.measurable.nullMeasurableSet
    intro t
    obtain ⟨γ,hγ,hu⟩ := D.fundamental t
    refine ⟨(gamma1Equiv A).symm γ, ?_, ?_⟩
    · change (gamma1Equiv A ((gamma1Equiv A).symm γ)).val * t ∈ D.domain
      simpa using hγ
    · intro δ hδ
      apply (gamma1Equiv A).injective
      exact (hu _ hδ).trans (by simp)
  let e : ProbeOrbitNormSum.Orbit A × ProbeOrbitNormSum.Gamma A ≃ ProbeOrbitNormSum.Nonzero A :=
    Equiv.ofBijective _ (ProbeOrbitNormSum.sectionMultiply_bijective A ρ hρ)
  let B := A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior
  let fn : B → ProbeOrbitNormSum.Nonzero A → A.G1 → ℝ≥0∞ :=
    fun b h => f (b.1,b.2.1,b.2.2,h)
  let hb := blockEquiv A (ProbeOrbitNormSum.Nonzero A)
  let ho := blockEquiv A (ProbeOrbitNormSum.Orbit A)
  have hr := orbit_norm_unfolding_raw D.measure D.domain hFD ρ e (fun _ => rfl) fn
    (fun b h γ t => ht _ _ _ _ _ _)
  rw [← hb.tsum_eq]
  refine hr.trans ?_
  simpa [fn, ho, blockEquiv] using ho.tsum_eq
    (fun i : OrbitIndex A => ∫⁻ t, f (i.1,i.2.1,i.2.2.1,ρ i.2.2.2) t ∂D.measure)

theorem gaussianMomentTerm_eq_doubleMomentSummand (A : SArithmeticData F)
    (σ Z : ℝ) :
    gaussianMomentTerm A σ Z =
      NormalizedProbe.gaussianDoubleMomentSummand A σ Z := by
  funext p
  simp only [gaussianMomentTerm, NormalizedProbe.gaussianDoubleMomentSummand,
    modulusNorm, Real.rpow_eq_pow]

theorem summable_gaussianMomentTerm (A : SArithmeticData F) (σ Z : ℝ)
    (hZ : 0 < Z) : Summable (gaussianMomentTerm A σ Z) := by
  rw [gaussianMomentTerm_eq_doubleMomentSummand]
  exact NormalizedProbe.gaussian_double_moments_summable A σ Z hZ

theorem summable_outerMoment (A : SArithmeticData F) (W1 : ProbeRealAnnularWeight)
    (Y : ℝ) (hY : 0 < Y) :
    Summable (fun s : A.Exterior =>
      |W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s) := by
  have hfin : ({s : A.Exterior | W1 (A.exteriorNorm s / Y) ≠ 0}).Finite :=
    NormalizedProbe.exterior_weight_finite A W1 Y hY
  refine summable_of_hasFiniteSupport (hfin.subset ?_)
  intro s hs
  simp only [Function.mem_support] at hs ⊢
  intro hW
  exact hs (by rw [hW, abs_zero, zero_mul])

theorem absoluteMass_of_joint_norm_summability (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS) (X Y Z : ℝ)
    (hi : ∀ i : Index A, IntegrableOn (kernel A ι η hS P X Y Z i)
      P.domain.domain P.domain.measure)
    (hs : Summable (fun i : Index A => ∫ t in P.domain.domain,
      ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure)) :
    absoluteMass A ι η hS P X Y Z < ⊤ ∧
    absoluteMass A ι η hS P X Y Z = ENNReal.ofReal
      (∑' i : Index A, ∫ t in P.domain.domain,
        ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure) := by
  have heq : absoluteMass A ι η hS P X Y Z =
      ∑' i : Index A, ENNReal.ofReal (∫ t in P.domain.domain,
        ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure) := by
    unfold absoluteMass
    apply tsum_congr
    intro i
    simpa only [← ofReal_norm] using
      (ofReal_integral_norm_eq_lintegral_enorm (hi i)).symm
  constructor
  · rw [heq]
    exact hs.tsum_ofReal_lt_top
  · rw [heq]
    have hnonneg (i : Index A) : 0 ≤ (∫ t in P.domain.domain,
        ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure) :=
      integral_nonneg (fun _ => norm_nonneg _)
    exact (ENNReal.ofReal_tsum_of_nonneg hnonneg hs).symm

theorem q_generator (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (s : A.Exterior) :
    ProbeSheetTranslation.q A (D.generator s) (D.generates s).1 = A.exteriorNorm s := by
  exact A.generator_norm s (D.generator s) (D.generates s)
    (ProbeSheetTranslation.fieldUnit A (D.generator s) (D.generates s).1) rfl

theorem frequency_eq_fractionPoint (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (X : ℝ) (hX : 0 < X)
    (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior)
    (h : ThetaReflectionData.Row A) :
    frequency A D X s c n h =
      (ProbeSheetTranslation.fractionPoint A X hX (D.generator s)
        (ThetaReflectionData.forwardModulus A D c n) h.val
        (D.generates s).1
        (mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)) h.property).val := by
  simp only [frequency, ProbeSheetTranslation.fractionPoint, q_generator]
  rw [mul_div_assoc]
  simp only [← map_mul, ← map_div, Units.val_mul]
  congr 1
  apply Prod.ext
  · funext w
    change (algebraMap F w.Completion) _ = (algebraMap F w.Completion) _
    simp [ProbeSheetTranslation.fieldUnit]
  · funext v
    change (algebraMap F (v.val.adicCompletion F)) _ =
      (algebraMap F (v.val.adicCompletion F)) _
    simp [ProbeSheetTranslation.fieldUnit]

theorem kernel_integrable (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A P.multiplicativeMeasure P.domain.measure)
    (X Y Z : ℝ) (hX : 0 < X) (i : Index A) :
    Integrable (kernel A ι η hS P X Y Z i) P.domain.measure := by
  obtain ⟨C, hC, hb⟩ := probe_sheet_shape_translation_fraction F A
    P.finiteTrace P.continuousTrace P.traceCompatible hne
    P.additiveMeasure P.multiplicativeMeasure P.domain.measure
    P.additiveHaar P.multiplicativeHaar P.domain.haar hnormalized
    (Classical.arbitrary _) P.W0 P.W1 P.annular P.compactSupport P.supportUnits
    2 (by norm_num)
  have ha := mul_ne_zero (P.coefficients.generates i.2.1.val).1
    (pow_ne_zero 3 (P.coefficients.generates i.2.2.1).1)
  have hi := (hb X hX (P.coefficients.generator i.1)
    (ThetaReflectionData.forwardModulus A P.coefficients i.2.1 i.2.2.1)
    i.2.2.2.val (P.coefficients.generates i.1).1 ha i.2.2.2.property).2.2.1
  have heq : (fun t : A.G1 => ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
      ((ProbeSheet.localUnits A t.val).val * frequency A P.coefficients X i.1 i.2.1 i.2.2.1 i.2.2.2)) =
      ProbeSheetTranslation.translatedFourier A P.finiteTrace P.additiveMeasure P.W0
      (ProbeSheetTranslation.fractionPoint A X hX (P.coefficients.generator i.1)
        (ThetaReflectionData.forwardModulus A P.coefficients i.2.1 i.2.2.1) i.2.2.2.val
        (P.coefficients.generates i.1).1 ha i.2.2.2.property) := by
    funext t
    rw [frequency_eq_fractionPoint A P.coefficients X hX]
    rfl
  unfold kernel
  exact (heq ▸ hi).const_mul _

private theorem norm_mul_raw (A : SArithmeticData F) (x y : A.G) :
    A.norm (x * y) = A.norm x * A.norm y := by
  simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    Units.val_mul, _root_.norm_mul, mul_pow, Finset.prod_mul_distrib]
  ring
private theorem norm_pow_raw (A : SArithmeticData F) (x : A.G) (k : ℕ) :
    A.norm (x ^ k) = A.norm x ^ k := by
  induction k with
  | zero => simp [SArithmeticData.norm]
  | succ k hk => rw [pow_succ, norm_mul_raw, hk, pow_succ]
theorem q_forwardModulus (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    ProbeSheetTranslation.q A (ThetaReflectionData.forwardModulus A D c n)
      (mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)) = modulusNorm A c n := by
  let uc := ProbeSheetTranslation.fieldUnit A (D.generator c.val) (D.generates c.val).1
  let un := ProbeSheetTranslation.fieldUnit A (D.generator n) (D.generates n).1
  have hu : ProbeSheetTranslation.fieldUnit A (ThetaReflectionData.forwardModulus A D c n)
      (mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)) = uc * un ^ 3 := by
    apply Units.ext
    rfl
  unfold ProbeSheetTranslation.q
  rw [hu, map_mul, map_pow, norm_mul_raw, norm_pow_raw]
  exact congrArg₂ (fun x y : ℝ => x * y ^ 3) (q_generator A D c.val) (q_generator A D n)

theorem finiteCoefficient_norm_le (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (c : ExteriorSquarefreeIdeal A.cS) (n s : A.Exterior) (h : A.R) :
    ‖comparisonPoissonFiniteCoefficient F A P.coefficients c n s h‖ ≤
      A.exteriorNorm s * modulusNorm A c n := by
  let D := P.coefficients
  let a := ThetaReflectionData.forwardModulus A D c n
  have ha : a ≠ 0 := mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  letI := D.finiteResidue a ha
  have hsN : (FiniteTransform.exteriorNorm A.R.toSubring (D.generator s) : ℝ) = A.exteriorNorm s := by
    change (Nat.card (A.R ⧸ Ideal.span {D.generator s}) : ℝ) = _
    rw [(D.generates s).2, A.exteriorResidue_card]
    rfl
  have haN : (FiniteTransform.exteriorNorm A.R.toSubring a : ℝ) = modulusNorm A c n := by
    change ProbePoissonSheet.principalNorm A a = _
    rw [(ProbePoissonSheet.principalNorm_eq_modulus A a ha).1]
    exact q_forwardModulus A D c n
  have hp (x : F) : ‖D.additiveCharacter x‖ = 1 := by
    rw [P.sameTrace]
    simp [ProbeAdditive.phase, ProbeAdditive.archPhase, norm_mul, norm_prod, Complex.norm_exp]
  exact (FiniteTransform.finiteCoefficient_norm_le A.R.toSubring (D.generator s) a h
    (D.character (D.generator s)) (D.character a) D.additiveCharacter hp).trans_eq
    (congrArg₂ (fun x y : ℝ => x * y) hsN haN)

private theorem numeric_mass_bound (C X Y qc qn qs qh σ w g a : ℝ)
    (hC : 0 ≤ C) (hX : 0 < X) (hY : 0 < Y) (hc : 0 < qc) (hn : 0 < qn)
    (hs : 0 ≤ qs) (hh : 0 < qh) (hw : 0 ≤ w) (hg : 0 ≤ g) (ha : 0 ≤ a)
    (b d : ℝ) (hb : b ≤ qs * (qc * qn ^ 3))
    (hd : d ≤ C * (X * qh / (qc * qn ^ 3)) ^ (-σ)) (hd0 : 0 ≤ d) (hb0 : 0 ≤ b) :
    (Y⁻¹ * w * (a * g / (Real.sqrt qc * qn)) *
      (Real.sqrt X / (qc * qn ^ 3)) * b) * d ≤
      (C * Real.sqrt X * X ^ (-σ) / Y) * (w * qs) *
        (a / (Real.sqrt qc * qn) * (qc * qn ^ 3) ^ σ * g) * qh ^ (-σ) := by
  have hq : 0 < qc * qn ^ 3 := by positivity
  calc
    _ ≤ (Y⁻¹ * w * (a * g / (Real.sqrt qc * qn)) *
      (Real.sqrt X / (qc * qn ^ 3)) * (qs * (qc * qn ^ 3))) *
      (C * (X * qh / (qc * qn ^ 3)) ^ (-σ)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hb (by positivity)
      · exact hd
      · exact hd0
      · positivity
    _ = _ := by
      rw [Real.div_rpow (mul_pos hX hh).le hq.le, Real.mul_rpow hX.le hh.le,
        Real.rpow_neg hq.le]
      field_simp
      <;> ring

theorem integrated_orbit_mass_bound (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A P.multiplicativeMeasure P.domain.measure)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y Z : ℝ, 0 < X → 0 < Y →
      ∀ (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior)
        (h : ThetaReflectionData.Row A),
      (∫ t : A.G1, ‖kernel A ι η hS P X Y Z (s, c, n, h) t‖ ∂P.domain.measure) ≤
        (C * Real.sqrt X * X ^ (-σ) / Y) *
          (|P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s) *
          ProbePoissonGaussianRowBound.rowMass A P.coefficients σ Z c n *
          (ProbeSheetTranslation.q A h.val h.property) ^ (-σ) := by
  obtain ⟨C, hC, hb⟩ := probe_sheet_shape_translation_fraction F A
    P.finiteTrace P.continuousTrace P.traceCompatible hne
    P.additiveMeasure P.multiplicativeMeasure P.domain.measure
    P.additiveHaar P.multiplicativeHaar P.domain.haar hnormalized
    (Classical.arbitrary _) P.W0 P.W1 P.annular P.compactSupport P.supportUnits σ hσ
  refine ⟨C, hC, ?_⟩
  intro X Y Z hX hY s c n h
  let D := P.coefficients
  let a := ThetaReflectionData.forwardModulus A D c n
  have ha : a ≠ 0 := mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)
  have hb' := hb X hX (D.generator s) a h.val (D.generates s).1 ha h.property
  dsimp only at hb'
  have hqh : 0 < ProbeSheetTranslation.q A h.val h.property := by
    have hn := ProbePoissonSheet.principalNorm_eq_modulus A h.val h.property
    change 0 < A.norm (A.diagonal (ProbePoissonSheet.fieldUnit A h.val h.property))
    rw [← hn.1]
    exact hn.2
  have htranslate (t : A.G1) : ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
      ((ProbeSheet.localUnits A t.val).val * frequency A D X s c n h) =
      ProbeSheetTranslation.translatedFourier A P.finiteTrace P.additiveMeasure P.W0
        (ProbeSheetTranslation.fractionPoint A X hX (D.generator s) a h.val
          (D.generates s).1 ha h.property) t := by
    rw [frequency_eq_fractionPoint A D X hX]
    rfl
  have hnorm : (∫ t : A.G1, ‖kernel A ι η hS P X Y Z (s,c,n,h) t‖ ∂P.domain.measure) =
      (Y⁻¹ * |P.W1 (A.exteriorNorm s / Y)| *
        (‖ThetaReflectionData.forwardArithmeticWeight A D c n‖ *
          |thetaReflectionGaussian (modulusNorm A c n / Z)| /
          (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm n)) *
        (Real.sqrt X / modulusNorm A c n) *
        ‖comparisonPoissonFiniteCoefficient F A D c n s h.val‖) *
      (∫ t, ‖ProbeSheetTranslation.translatedFourier A P.finiteTrace P.additiveMeasure P.W0
        (ProbeSheetTranslation.fractionPoint A X hX (D.generator s) a h.val
          (D.generates s).1 ha h.property) t‖ ∂P.domain.measure) := by
    simp only [kernel, norm_mul, lambda, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_pos hY, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (A.exteriorNorm_pos n), abs_of_pos (mul_pos (A.exteriorNorm_pos c.val)
        (pow_pos (A.exteriorNorm_pos n) _)), abs_div,
      htranslate, modulusNorm]
    rw [integral_const_mul]
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      abs_of_pos (A.exteriorNorm_pos c.val), abs_of_pos (pow_pos (A.exteriorNorm_pos n) 3)]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [show P.coefficients = D from rfl, htranslate]
  rw [hnorm]
  have hbd := hb'.2.2.2.2.2
  rw [q_forwardModulus A D c n] at hbd
  exact numeric_mass_bound C X Y (A.exteriorNorm c.val) (A.exteriorNorm n)
    (A.exteriorNorm s) (ProbeSheetTranslation.q A h.val h.property) σ
    |P.W1 (A.exteriorNorm s / Y)| |thetaReflectionGaussian (modulusNorm A c n / Z)|
    ‖ThetaReflectionData.forwardArithmeticWeight A D c n‖ hC hX hY
    (A.exteriorNorm_pos c.val) (A.exteriorNorm_pos n) (A.exteriorNorm_pos s).le hqh
    (abs_nonneg _) (abs_nonneg _) (norm_nonneg _)
    _ _ (finiteCoefficient_norm_le A ι η hS P c n s h.val) hbd
    (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _)

set_option maxHeartbeats 1000000 in

theorem whole_group_orbit_mass_summable (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A P.multiplicativeMeasure P.domain.measure)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : ProbeOrbitNormSum.IsRepresentativeSection A ρ) :
    Summable (fun i : OrbitIndex A => ∫ t : A.G1,
      ‖kernel A ι η hS P X Y Z (i.1, i.2.1, i.2.2.1, ρ i.2.2.2) t‖ ∂P.domain.measure) := by
  obtain ⟨C, hC, hb⟩ := integrated_orbit_mass_bound A ι η hS P hne hnormalized 2 (by norm_num)
  obtain ⟨K, hK, hk⟩ := ProbePoissonGaussianRowBound.gaussian_row_domination A ι η hS 2 Z
    (by norm_num) hZ
  have hrow := (hk P).2.2.2.1
  have houter := summable_outerMoment A P.W1 Y hY
  have horbit := ProbeOrbitNormSum.orbit_norm_rpow_summable A 2 (by norm_num)
  have hr0 (p : ExteriorSquarefreeIdeal A.cS × A.Exterior) :
      0 ≤ ProbePoissonGaussianRowBound.rowMass A P.coefficients 2 Z p.1 p.2 := by
    unfold ProbePoissonGaussianRowBound.rowMass
    have hc := A.exteriorNorm_pos p.1.val
    have hn := A.exteriorNorm_pos p.2
    positivity
  have hf0 (s : A.Exterior) : 0 ≤ |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s :=
    mul_nonneg (abs_nonneg _) (A.exteriorNorm_pos s).le
  have ho0 (o : ProbeOrbitNormSum.Orbit A) : 0 ≤ (ProbeOrbitNormSum.orbitNorm A o) ^ (-(2:ℝ)) :=
    Real.rpow_nonneg (ProbeOrbitNormSum.orbitNorm_pos A o).le _
  have hproduct : Summable (fun i : A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
      (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
        ProbePoissonGaussianRowBound.rowMass A P.coefficients 2 Z i.2.1 i.2.2) :=
    summable_mul_of_summable_norm
      (f := fun s : A.Exterior => |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s)
      (g := fun p : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
        ProbePoissonGaussianRowBound.rowMass A P.coefficients 2 Z p.1 p.2)
      (by simpa only [Real.norm_of_nonneg (hf0 _)] using houter)
      (by simpa only [Real.norm_of_nonneg (hr0 _)] using hrow)
  have hproduct2 : Summable (fun i :
      (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) × ProbeOrbitNormSum.Orbit A =>
      ((|P.W1 (A.exteriorNorm i.1.1 / Y)| * A.exteriorNorm i.1.1) *
        ProbePoissonGaussianRowBound.rowMass A P.coefficients 2 Z i.1.2.1 i.1.2.2) *
        ProbeOrbitNormSum.orbitNorm A i.2 ^ (-(2:ℝ))) :=
    summable_mul_of_summable_norm
      (f := fun i : A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
        (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
          ProbePoissonGaussianRowBound.rowMass A P.coefficients 2 Z i.2.1 i.2.2)
      (g := fun o : ProbeOrbitNormSum.Orbit A => ProbeOrbitNormSum.orbitNorm A o ^ (-(2:ℝ)))
      (by simpa only [Real.norm_of_nonneg (mul_nonneg (hf0 _) (hr0 _))] using hproduct)
      (by simpa only [Real.norm_of_nonneg (ho0 _)] using horbit)
  let e : OrbitIndex A ≃ (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) ×
      ProbeOrbitNormSum.Orbit A :=
    { toFun := fun i => ((i.1, (i.2.1, i.2.2.1)), i.2.2.2)
      invFun := fun i => (i.1.1, i.1.2.1, i.1.2.2, i.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmajor : Summable (fun i : OrbitIndex A =>
      (C * Real.sqrt X * X ^ (-(2:ℝ)) / Y) *
        (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
        ProbePoissonGaussianRowBound.rowMass A P.coefficients 2 Z i.2.1 i.2.2.1 *
        ProbeOrbitNormSum.orbitNorm A i.2.2.2 ^ (-(2:ℝ))) := by
    have he := e.summable_iff.mpr hproduct2
    simpa only [e, Function.comp_apply, Equiv.coe_fn_mk, mul_assoc] using
      he.mul_left (C * Real.sqrt X * X ^ (-(2:ℝ)) / Y)
  apply hmajor.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
  intro i
  have hq : ProbeSheetTranslation.q A (ρ i.2.2.2).val (ρ i.2.2.2).property =
      ProbeOrbitNormSum.orbitNorm A i.2.2.2 := by
    unfold ProbeSheetTranslation.q
    rw [← ProbeOrbitNormSum.orbitNorm_eq_snorm A (ρ i.2.2.2)
      (ProbeSheetTranslation.fieldUnit A _ _) rfl]
    rw [hρ i.2.2.2]
  simpa only [hq] using hb X Y Z hX hY i.1 i.2.1 i.2.2.1 (ρ i.2.2.2)

theorem orbit_integrals_absolutely_summable (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A P.multiplicativeMeasure P.domain.measure)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : ProbeOrbitNormSum.IsRepresentativeSection A ρ) :
    Summable (fun i : OrbitIndex A => ‖orbitIntegral A ι η hS P X Y Z ρ i‖) ∧
      Summable (orbitIntegral A ι η hS P X Y Z ρ) := by
  have hm := whole_group_orbit_mass_summable A ι η hS P hne hnormalized
    X Y Z hX hY hZ ρ hρ
  have hn : Summable (fun i : OrbitIndex A => ‖orbitIntegral A ι η hS P X Y Z ρ i‖) :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)
  exact ⟨hn, hn.of_norm⟩

theorem frequency_gamma_translate (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (X : ℝ)
    (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior)
    (h : ThetaReflectionData.Row A) (γ : ProbeOrbitNormSum.Gamma A) :
    frequency A D X s c n (γ • h) =
      (ProbeSheet.localUnits A (gamma1Equiv A γ).val.val).val *
        frequency A D X s c n h := by
  have hval : ((gamma1Equiv A γ).val.val) = A.diagonal γ.val.val := rfl
  rw [hval]
  have hloc : (ProbeSheet.localUnits A (A.diagonal γ.val.val)).val =
      sLocalDiagonal F A.Sf (γ.val.val : F) := rfl
  rw [hloc]
  dsimp [frequency]
  rw [mul_left_comm]
  congr 1
  rw [← map_mul]
  congr 1
  change (((A.unitEquiv γ.val : A.R) * h.val : A.R) : F) / _ = _
  push_cast
  rw [mul_div_assoc]
  rfl

theorem fourier_gamma_translate (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (X : ℝ)
    (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior)
    (h : ThetaReflectionData.Row A) (γ : ProbeOrbitNormSum.Gamma A) (t : A.G1) :
    (ProbeSheet.localUnits A t.val).val * frequency A D X s c n (γ • h) =
      (ProbeSheet.localUnits A (((gamma1Equiv A γ).val * t).val)).val *
        frequency A D X s c n h := by
  rw [frequency_gamma_translate, ← mul_assoc]
  congr 1
  rw [Subgroup.coe_mul, map_mul, Units.val_mul, mul_comm]

theorem kernel_gamma_translate (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS) (X Y Z : ℝ)
    (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior)
    (h : ThetaReflectionData.Row A) (γ : ProbeOrbitNormSum.Gamma A) (t : A.G1) :
    kernel A ι η hS P X Y Z (s,c,n,γ • h) t =
      kernel A ι η hS P X Y Z (s,c,n,h) ((gamma1Equiv A γ).val * t) := by
  unfold kernel
  dsimp only
  rw [fourier_gamma_translate]
  congr 2
  exact ProbeJointNormMassTransfer.finiteCoefficient_gamma_invariant
    A ι η hS P c n s h.val γ

private theorem gaussian_nonneg (x : ℝ) : 0 ≤ thetaReflectionGaussian x := by
  unfold thetaReflectionGaussian
  split_ifs <;> positivity

theorem rowMass_le_gaussianMomentTerm (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS) (σ Z : ℝ)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    ProbePoissonGaussianRowBound.rowMass A P.coefficients σ Z c n ≤
      gaussianMomentTerm A σ Z (c,n) := by
  have htheta : ‖P.coefficients.theta (ThetaReflectionData.forwardModulus A P.coefficients c n)‖ = 1 := by
    let m : ThetaReflectionData.Row A :=
      ⟨ThetaReflectionData.forwardModulus A P.coefficients c n,
        mul_ne_zero (P.coefficients.generates c.val).1 (pow_ne_zero _ (P.coefficients.generates n).1)⟩
    exact (congrArg norm (P.theta_principal m)).trans (Circle.norm_coe _)
  have hw : ‖ThetaReflectionData.forwardArithmeticWeight A P.coefficients c n‖ ≤ 1 := by
    rw [ThetaReflectionData.forwardArithmeticWeight, norm_mul, htheta, mul_one]
    exact P.norm_gammaTwo_le_one A ι η hS c
  have hc := A.exteriorNorm_pos c.val
  have hn := A.exteriorNorm_pos n
  unfold ProbePoissonGaussianRowBound.rowMass gaussianMomentTerm modulusNorm
  rw [abs_of_nonneg (gaussian_nonneg _)]
  calc
    _ ≤ (1 / (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm n)) *
        (A.exteriorNorm c.val * A.exteriorNorm n ^ 3) ^ σ *
        thetaReflectionGaussian (A.exteriorNorm c.val * A.exteriorNorm n ^ 3 / Z) := by
      apply mul_le_mul_of_nonneg_right _ (gaussian_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right hw (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast (A.exteriorNorm n) 3,
        ← Real.rpow_mul hn.le, Real.sqrt_eq_rpow]
      norm_num only [Nat.cast_ofNat]
      rw [show (1 / (A.exteriorNorm c.val ^ (1/2:ℝ) * A.exteriorNorm n)) *
          (A.exteriorNorm c.val ^ σ * A.exteriorNorm n ^ ((3:ℝ)*σ)) =
        (A.exteriorNorm c.val ^ σ / A.exteriorNorm c.val ^ (1/2:ℝ)) *
          (A.exteriorNorm n ^ ((3:ℝ)*σ) / A.exteriorNorm n ^ (1:ℝ)) by
        rw [Real.rpow_one]; ring]
      rw [← Real.rpow_sub hc, ← Real.rpow_sub hn]

theorem orbit_mass_same_gaussian_majorant (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A P.multiplicativeMeasure P.domain.measure)
    (σ : ℝ) (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y Z : ℝ), 0 < X → 0 < Y → 0 < Z →
      ∀ (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A),
        ProbeOrbitNormSum.IsRepresentativeSection A ρ →
        (∑' i : OrbitIndex A, ∫ t : A.G1,
          ‖kernel A ι η hS P X Y Z (i.1, i.2.1, i.2.2.1, ρ i.2.2.2) t‖ ∂P.domain.measure) ≤
          C * ProbeOrbitNormSum.normPowerSum A σ * X ^ (1 / 2 - σ) / Y *
            outerMoment A P.W1 Y * gaussianMoment A σ Z := by
  obtain ⟨C, hC, hb⟩ := integrated_orbit_mass_bound A ι η hS P hne hnormalized σ (lt_trans zero_lt_one hσ)
  refine ⟨C, hC, ?_⟩
  intro X Y Z hX hY hZ ρ hρ
  have ho := ProbeOrbitNormSum.orbit_norm_rpow_summable A σ hσ
  have hr := summable_gaussianMomentTerm A σ Z hZ
  have hs := summable_outerMoment A P.W1 Y hY
  have ho0 (o : ProbeOrbitNormSum.Orbit A) : 0 ≤ ProbeOrbitNormSum.orbitNorm A o ^ (-σ) :=
    Real.rpow_nonneg (ProbeOrbitNormSum.orbitNorm_pos A o).le _
  have hgn (x : ℝ) : 0 ≤ thetaReflectionGaussian x := by
    unfold thetaReflectionGaussian
    split_ifs <;> positivity
  have hr0 (p : ExteriorSquarefreeIdeal A.cS × A.Exterior) :
      0 ≤ gaussianMomentTerm A σ Z p := by
    unfold gaussianMomentTerm
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (A.exteriorNorm_pos p.1.val).le _)
      (Real.rpow_nonneg (A.exteriorNorm_pos p.2).le _)) (hgn _)
  have hs0 (s : A.Exterior) : 0 ≤ |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s :=
    mul_nonneg (abs_nonneg _) (A.exteriorNorm_pos s).le
  let e : OrbitIndex A ≃ (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) ×
      ProbeOrbitNormSum.Orbit A :=
    { toFun := fun i => ((i.1, (i.2.1, i.2.2.1)), i.2.2.2)
      invFun := fun i => (i.1.1, i.1.2.1, i.1.2.2, i.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsr : Summable (fun i : A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
      (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
        gaussianMomentTerm A σ Z i.2) :=
    summable_mul_of_summable_norm
      (f := fun s : A.Exterior => |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s)
      (g := gaussianMomentTerm A σ Z)
      (by simpa only [Real.norm_of_nonneg (hs0 _)] using hs)
      (by simpa only [Real.norm_of_nonneg (hr0 _)] using hr)
  have hall : Summable (fun i : OrbitIndex A =>
      (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
        gaussianMomentTerm A σ Z (i.2.1, i.2.2.1) *
        ProbeOrbitNormSum.orbitNorm A i.2.2.2 ^ (-σ)) := by
    have hh : Summable (fun i :
        (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) × ProbeOrbitNormSum.Orbit A =>
        ((|P.W1 (A.exteriorNorm i.1.1 / Y)| * A.exteriorNorm i.1.1) *
          gaussianMomentTerm A σ Z i.1.2) *
          ProbeOrbitNormSum.orbitNorm A i.2 ^ (-σ)) :=
      summable_mul_of_summable_norm
        (f := fun i : A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
          (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
            gaussianMomentTerm A σ Z i.2)
        (g := fun o => ProbeOrbitNormSum.orbitNorm A o ^ (-σ))
        (by simpa only [Real.norm_of_nonneg (mul_nonneg (hs0 _) (hr0 _))] using hsr)
        (by simpa only [Real.norm_of_nonneg (ho0 _)] using ho)
    simpa only [Function.comp_def, e, Equiv.coe_fn_mk, mul_assoc] using
      e.summable_iff.mpr hh
  have hmajor : Summable (fun i : OrbitIndex A =>
      (C * Real.sqrt X * X ^ (-σ) / Y) *
        (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
          gaussianMomentTerm A σ Z (i.2.1, i.2.2.1) *
            ProbeOrbitNormSum.orbitNorm A i.2.2.2 ^ (-σ)) := by
    simpa only [mul_assoc] using hall.mul_left (C * Real.sqrt X * X ^ (-σ) / Y)
  have hm := whole_group_orbit_mass_summable A ι η hS P hne hnormalized X Y Z hX hY hZ ρ hρ
  calc
    _ ≤ ∑' i : OrbitIndex A, (C * Real.sqrt X * X ^ (-σ) / Y) *
        (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
          gaussianMomentTerm A σ Z (i.2.1, i.2.2.1) *
            ProbeOrbitNormSum.orbitNorm A i.2.2.2 ^ (-σ) := by
      apply hm.tsum_le_tsum _ hmajor
      intro i
      have hq : ProbeSheetTranslation.q A (ρ i.2.2.2).val (ρ i.2.2.2).property =
          ProbeOrbitNormSum.orbitNorm A i.2.2.2 := by
        unfold ProbeSheetTranslation.q
        rw [← ProbeOrbitNormSum.orbitNorm_eq_snorm A (ρ i.2.2.2)
          (ProbeSheetTranslation.fieldUnit A _ _) rfl, hρ i.2.2.2]
      have hrow := rowMass_le_gaussianMomentTerm A ι η hS P σ Z i.2.1 i.2.2.1
      exact (hb X Y Z hX hY i.1 i.2.1 i.2.2.1 (ρ i.2.2.2)).trans <| by
        simp only [hq]
        apply mul_le_mul_of_nonneg_right _ (ho0 _)
        apply mul_le_mul_of_nonneg_left hrow
        exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg X))
          (Real.rpow_nonneg hX.le _)) hY.le) (hs0 _)
    _ = _ := by
      simp_rw [show C * Real.sqrt X * X ^ (-σ) = C * (Real.sqrt X * X ^ (-σ)) by ring]
      rw [show Real.sqrt X * X ^ (-σ) = X ^ (1 / 2 - σ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX]
        congr 1]
      simp_rw [mul_assoc, tsum_mul_left]
      have heq : (∑' i : OrbitIndex A,
          (|P.W1 (A.exteriorNorm i.1 / Y)| * A.exteriorNorm i.1) *
            gaussianMomentTerm A σ Z (i.2.1, i.2.2.1) *
            ProbeOrbitNormSum.orbitNorm A i.2.2.2 ^ (-σ)) =
          outerMoment A P.W1 Y * gaussianMoment A σ Z * ProbeOrbitNormSum.normPowerSum A σ := by
        rw [← e.symm.tsum_eq]
        change (∑' i : (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) ×
          ProbeOrbitNormSum.Orbit A, (|P.W1 (A.exteriorNorm i.1.1 / Y)| * A.exteriorNorm i.1.1) *
            gaussianMomentTerm A σ Z i.1.2 * ProbeOrbitNormSum.orbitNorm A i.2 ^ (-σ)) = _
        have hprod := hsr.tsum_mul_tsum ho (e.summable_iff.mp hall)
        rw [← hprod]
        rw [← hs.tsum_mul_tsum hr hsr]
        rfl
      simp_rw [mul_assoc] at heq
      rw [heq]
      ring

theorem finite_absolute_mass (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A
      P.multiplicativeMeasure P.domain.measure)
    (σ : ℝ) (hσ : 1 < σ) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∀ (X Y Z : ℝ), 0 < X → 0 < Y → 0 < Z →
      (∀ i : Index A, IntegrableOn (kernel A ι η hS P X Y Z i)
        P.domain.domain P.domain.measure) ∧
      Summable (fun i : Index A => ∫ t in P.domain.domain,
        ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure) ∧
      absoluteMass A ι η hS P X Y Z < ⊤ ∧
      absoluteMass A ι η hS P X Y Z = ENNReal.ofReal
        (∑' i : Index A, ∫ t in P.domain.domain,
          ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure) ∧
      (∑' i : Index A, ∫ t in P.domain.domain,
        ‖kernel A ι η hS P X Y Z i t‖ ∂P.domain.measure) ≤
          Cσ * ProbeOrbitNormSum.normPowerSum A σ * X ^ (1 / 2 - σ) / Y *
            outerMoment A P.W1 Y * gaussianMoment A σ Z ∧
      {s : A.Exterior | P.W1 (A.exteriorNorm s / Y) ≠ 0}.Finite ∧
      Summable (fun s : A.Exterior =>
        |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s) ∧
      Summable (gaussianMomentTerm A σ Z) := by
  obtain ⟨C, hC, hb⟩ := orbit_mass_same_gaussian_majorant A ι η hS P hne hnormalized σ hσ
  refine ⟨C, hC, ?_⟩
  intro X Y Z hX hY hZ
  let ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A := Quotient.out
  have hρ : ProbeOrbitNormSum.IsRepresentativeSection A ρ := by
    intro o
    exact Quotient.out_eq o
  have hiG := kernel_integrable A ι η hS P hne hnormalized X Y Z hX
  have hi : ∀ i : Index A, IntegrableOn (kernel A ι η hS P X Y Z i)
      P.domain.domain P.domain.measure := fun i => (hiG i).integrableOn
  have ho := whole_group_orbit_mass_summable A ι η hS P hne hnormalized
    X Y Z hX hY hZ ρ hρ
  have he := norm_unfolding_raw A P.domain ρ hρ
    (fun i t => ENNReal.ofReal ‖kernel A ι η hS P X Y Z i t‖)
    (fun s c n h γ t => congrArg (fun z : ℂ => ENNReal.ofReal ‖z‖)
      (kernel_gamma_translate A ι η hS P X Y Z s c n h γ t))
  obtain ⟨hs, hsum⟩ := ProbeJointNormMassTransfer.norm_mass_transfer
    P.domain.measure P.domain.domain (kernel A ι η hS P X Y Z)
    (fun (i : OrbitIndex A) => kernel A ι η hS P X Y Z
      (i.1,i.2.1,i.2.2.1,ρ i.2.2.2)) hi (fun i => hiG _) ho he
  obtain ⟨hfinite, hmass⟩ := absoluteMass_of_joint_norm_summability A ι η hS P X Y Z hi hs
  refine ⟨hi, hs, hfinite, hmass, ?_,
    NormalizedProbe.exterior_weight_finite A P.W1 Y hY,
    summable_outerMoment A P.W1 Y hY, summable_gaussianMomentTerm A σ Z hZ⟩
  rw [hsum]
  exact hb X Y Z hX hY hZ ρ hρ

theorem exchanges_and_orbit_convergence (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A
      P.multiplicativeMeasure P.domain.measure)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    (∀ᵐ t ∂P.domain.measure.restrict P.domain.domain,
      Summable (fun i : Index A => ‖kernel A ι η hS P X Y Z i t‖) ∧
      Summable (fun i : Index A => kernel A ι η hS P X Y Z i t)) ∧
    IntegrableOn (fun t => ∑' i : Index A, kernel A ι η hS P X Y Z i t)
      P.domain.domain P.domain.measure ∧
    Summable (fun i : Index A =>
      ‖∫ t in P.domain.domain, kernel A ι η hS P X Y Z i t ∂P.domain.measure‖) ∧
    (∫ t in P.domain.domain, ∑' i : Index A, kernel A ι η hS P X Y Z i t
      ∂P.domain.measure) =
      ∑' i : Index A, ∫ t in P.domain.domain,
        kernel A ι η hS P X Y Z i t ∂P.domain.measure ∧
    (∀ (J : Type) (e : J ≃ Index A),
      (∫ t in P.domain.domain, ∑' j : J, kernel A ι η hS P X Y Z (e j) t
        ∂P.domain.measure) =
        ∑' i : Index A, ∫ t in P.domain.domain,
          kernel A ι η hS P X Y Z i t ∂P.domain.measure) ∧
    (∀ (J : Type) (g : Index A → J),
      Summable (fun j : J =>
        ‖∑' i : {i : Index A // g i = j}, ∫ t in P.domain.domain,
          kernel A ι η hS P X Y Z i.val t ∂P.domain.measure‖) ∧
      (∑' j : J, ∑' i : {i : Index A // g i = j}, ∫ t in P.domain.domain,
        kernel A ι η hS P X Y Z i.val t ∂P.domain.measure) =
        ∑' i : Index A, ∫ t in P.domain.domain,
          kernel A ι η hS P X Y Z i t ∂P.domain.measure) ∧
    (∀ (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A),
      ProbeOrbitNormSum.IsRepresentativeSection A ρ →
        Summable (fun i : OrbitIndex A => ‖orbitIntegral A ι η hS P X Y Z ρ i‖) ∧
        Summable (orbitIntegral A ι η hS P X Y Z ρ) ∧
        (∫ t in P.domain.domain, ∑' i : Index A, kernel A ι η hS P X Y Z i t
          ∂P.domain.measure) =
          ∑' i : OrbitIndex A, orbitIntegral A ι η hS P X Y Z ρ i) := by
  have hcount := ProbeOrbitNormSum.indices_countable A
  letI : Countable (ProbeOrbitNormSum.Nonzero A) := hcount.1
  letI : Countable A.Exterior := hcount.2.2.2.2.2.1
  letI : Countable (ExteriorSquarefreeIdeal A.cS) :=
    inferInstanceAs (Countable {I : A.Exterior // Squarefree I.val})
  obtain ⟨C, hC, hscales⟩ := finite_absolute_mass A ι η hS P hne hnormalized 2 (by norm_num)
  obtain ⟨hi, hs, _⟩ := hscales X Y Z hX hY hZ
  obtain ⟨hae, hint, hn, heq, hreindex, hfibers⟩ := joint_series_exchanges
    (P.domain.measure.restrict P.domain.domain) (kernel A ι η hS P X Y Z) hi hs
  refine ⟨hae, hint, hn, heq, hreindex, hfibers, ?_⟩
  intro ρ hρ
  have hr := arithmetic_orbit_regrouping A P.domain ρ hρ
    (kernel A ι η hS P X Y Z)
    (fun i => (kernel_integrable A ι η hS P hne hnormalized X Y Z hX i).aestronglyMeasurable)
    (fun s c n h γ t => kernel_gamma_translate A ι η hS P X Y Z s c n h γ t)
    hi hs
  exact ⟨hr.1, hr.2.1, heq.trans hr.2.2⟩

end
end ProbeJointAbsoluteMass
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.IntegratedSquarefreeCubeRowExpansion
section






namespace DedekindZetaZeroFree
namespace NormalizedProbe
noncomputable section
open scoped NumberField Classical ENNReal
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _

local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

def originalRow (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (W0 : SLocalProduct F A.Sf → ℂ) (X : ℝ)
    (s : A.Exterior) (a : A.R) (t : A.G1) : ℂ :=
  (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ * ∑' m : A.R,
    gaussRow A D s m *
      D.character a (FiniteTransform.residueMap A.R.toSubring a m) *
      W0 (sLocalDiagonal F A.Sf (m : F) *
        asLocalPoint A (((t : A.G) * radialSection A (A.exteriorNorm s * X))⁻¹))

theorem forwardSummand_eq_lambda_mul_character (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (m : ThetaReflectionData.Row A)
    (Z : ℝ) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    ThetaReflectionData.forwardSummand A D m Z c n =
      ProbeJointAbsoluteMass.lambda A D c n Z *
        ThetaReflectionData.forwardRowCharacter A D c n m.val := by
  simp only [ThetaReflectionData.forwardSummand, ProbeJointAbsoluteMass.lambda,
    ProbeJointAbsoluteMass.modulusNorm]
  ring

private theorem original_tsum_expanded (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (P : PrincipalData A σ η hS)
    (X Y Z : ℝ) (s : A.Exterior)
    (i : ExteriorSquarefreeIdeal A.cS × A.Exterior) (t : A.G1) :
    (∑' m : A.R, expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t s m i) =
      (Y⁻¹ : ℂ) * (P.W1 (A.exteriorNorm s / Y) : ℂ) *
        ProbeJointAbsoluteMass.lambda A P.coefficients i.1 i.2 Z *
        originalRow A P.coefficients P.W0 X s
          (ThetaReflectionData.forwardModulus A P.coefficients i.1 i.2) t := by
  unfold originalRow
  simp only [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro m
  by_cases hm : m = 0
  · subst m
    have hz := original_zero_row A P.W0 P.supportUnits t (A.exteriorNorm s * X)
    simp only [expandedProbeSummand, ZeroMemClass.coe_zero, dite_true, hz, mul_zero]
  · rw [expandedProbeSummand, dif_neg hm, forwardSummand_eq_lambda_mul_character]
    unfold ThetaReflectionData.forwardRowCharacter
    ring

theorem principal_original_integrated_row_expansion (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (P : PrincipalData A σ η hS)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    probe A P.coefficients P.domain P.W0 P.W1 X Y Z =
      (Y⁻¹ : ℂ) * ∑' s : A.Exterior,
        (P.W1 (A.exteriorNorm s / Y) : ℂ) *
        ∑' c : ExteriorSquarefreeIdeal A.cS, ∑' n : A.Exterior,
          ProbeJointAbsoluteMass.lambda A P.coefficients c n Z *
            ∫ t in P.domain.domain,
              originalRow A P.coefficients P.W0 X s
                (ThetaReflectionData.forwardModulus A P.coefficients c n) t
              ∂P.domain.measure := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let f := fun (j : A.Exterior × A.R × (ExteriorSquarefreeIdeal A.cS × A.Exterior))
    (t : A.G1) => expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t
      j.1 j.2.1 j.2.2
  have hf := (principal_expansion_valid A σ η hS P X Y Z hX hY hZ).1
  have hs : Summable (fun j => ∫ t in P.domain.domain, ‖f j t‖ ∂P.domain.measure) := by
    have he := ENNReal.summable_toReal
      (principal_integrated_absolutely_convergent A σ η hS P X Y Z hX hY hZ).ne
    simpa only [f, integral_norm_eq_lintegral_enorm (hf _).aestronglyMeasurable,
      ofReal_norm_eq_enorm] using he
  have hv : Summable (fun j => ∫ t in P.domain.domain, f j t ∂P.domain.measure) :=
    hs.of_norm_bounded (fun j => norm_integral_le_integral_norm _)
  rw [(principal_expansion_valid A σ η hS P X Y Z hX hY hZ).2.2]
  change (∑' j, ∫ t in P.domain.domain, f j t ∂P.domain.measure) = _
  rw [hv.tsum_prod]
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [(hv.prod_factor s).tsum_prod]
  rw [← (hv.prod_factor s).tsum_comm]
  have hp := ((hv.prod_factor s).prod_symm.prod).tsum_prod
  simp only [Prod.swap_prod_mk] at hp
  rw [hp]
  apply tsum_congr
  intro c
  apply tsum_congr
  intro n
  have hm := hasSum_integral_of_summable_integral_norm
    (fun m => hf (s, m, (c, n))) (((hs.prod_factor s).prod_symm).prod_factor (c, n))
  rw [hm.tsum_eq]
  change (∫ t in P.domain.domain,
    (∑' m, expandedProbeSummand A P.coefficients P.W0 P.W1 X Y Z t s m (c,n))
    ∂P.domain.measure) = _
  simp only [original_tsum_expanded A σ η hS P, integral_const_mul, mul_assoc]

end
end NormalizedProbe
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.PoissonDualAbsoluteConvergence
section






set_option synthInstance.maxHeartbeats 160000

namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

variable {F : Type} [Field F] [NumberField F]

local instance dualAbsoluteLocalMeasurable (A : SArithmeticData F) :
    MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance dualAbsoluteLocalBorel (A : SArithmeticData F) :
    BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

local instance dualAbsoluteG1Measurable (A : SArithmeticData F) :
    MeasurableSpace A.G1 := borel _
local instance dualAbsoluteG1Borel (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

namespace ProbePoissonDualAbsolute

abbrev Index (A : SArithmeticData F) :=
  A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior × ThetaReflectionData.Row A

def kernel (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : Measure (SLocalProduct F A.Sf))
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight)
    (X Y Z : ℝ) (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS)
    (n : A.Exterior) (h : A.R) (t : A.G1) : ℂ :=
  let qA := A.exteriorNorm c.val * A.exteriorNorm n ^ 3
  ((Real.sqrt X / Y : ℝ) : ℂ) * (W1 (A.exteriorNorm s / Y) : ℂ) *
    (D.gammaTwo c * D.theta (ThetaReflectionData.forwardModulus A D c n) /
      (((Real.sqrt (A.exteriorNorm c.val) : ℂ) * (A.exteriorNorm n : ℂ)) *
        (qA : ℂ))) *
    (thetaReflectionGaussian (qA / Z) : ℂ) *
    comparisonPoissonFiniteCoefficient F A D c n s h *
    ProbeWeight.fourier F A.Sf e μ W0
      ((ProbeSheet.localUnits A t.val).val *
        ProbePoissonSheet.frequency A X (D.generator s)
          (ThetaReflectionData.forwardModulus A D c n) h)

def term (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (X Y Z : ℝ) (i : Index A) (t : A.G1) : ℂ :=
  kernel A P.coefficients P.finiteTrace P.additiveMeasure P.W0 P.W1
    X Y Z i.1 i.2.1 i.2.2.1 i.2.2.2.val t

theorem principalNorm_generator (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (s : A.Exterior) :
    ProbePoissonSheet.principalNorm A (D.generator s) = A.exteriorNorm s := by
  rw [(ProbePoissonSheet.principalNorm_eq_modulus A _ (D.generates s).1).1]
  exact ProbeJointAbsoluteMass.q_generator A D s

theorem term_eq_kernel (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (X Y Z : ℝ) (i : Index A) (t : A.G1) :
    term A σ η hS P X Y Z i t =
      ProbeJointAbsoluteMass.kernel A σ η hS P X Y Z i t := by
  have hq := principalNorm_generator A P.coefficients i.1
  have hfreq : ProbePoissonSheet.frequency A X (P.coefficients.generator i.1)
        (ThetaReflectionData.forwardModulus A P.coefficients i.2.1 i.2.2.1) i.2.2.2.val =
      ProbeJointAbsoluteMass.frequency A P.coefficients X i.1 i.2.1 i.2.2.1 i.2.2.2 := by
    simp only [ProbePoissonSheet.frequency, ProbeJointAbsoluteMass.frequency, hq]
  unfold term kernel ProbeJointAbsoluteMass.kernel ProbeJointAbsoluteMass.lambda
    ProbeJointAbsoluteMass.modulusNorm ThetaReflectionData.forwardArithmeticWeight
  rw [hfreq]
  push_cast
  ring_nf

theorem summable_sumOrbit (A : SArithmeticData F) (ρ : ℝ) (hρ : 1 < ρ) :
    Summable (fun o : ProbeOrbitNormSum.Orbit A =>
      (ProbeOrbitNormSum.orbitNorm A o) ^ (-ρ)) :=
  ProbeOrbitNormSum.orbit_norm_rpow_summable A ρ hρ

theorem summable_sumS (A : SArithmeticData F) (W1 : ProbeRealAnnularWeight)
    (Y : ℝ) (hY : 0 < Y) :
    Summable (fun s : A.Exterior => |W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s) :=
  ProbeJointAbsoluteMass.summable_outerMoment A W1 Y hY

theorem summable_sumCN (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (ρ Z : ℝ) (hρ : 1 < ρ) (hZ : 0 < Z) :
    Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
      ‖P.coefficients.gammaTwo i.1 *
          P.coefficients.theta
            (ThetaReflectionData.forwardModulus A P.coefficients i.1 i.2)‖ *
        |thetaReflectionGaussian
          (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 / Z)| *
        (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3) ^ ρ /
        (Real.sqrt (A.exteriorNorm i.1.val) * A.exteriorNorm i.2)) := by
  obtain ⟨C, hC, hk⟩ :=
    ProbePoissonGaussianRowBound.gaussian_row_domination A ι η hS ρ Z hρ hZ
  have hrow : Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
      ProbePoissonGaussianRowBound.rowMass A P.coefficients ρ Z i.1 i.2) :=
    (hk P).2.2.2.1
  have heq : (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
        ProbePoissonGaussianRowBound.rowMass A P.coefficients ρ Z i.1 i.2) =
      (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
        ‖P.coefficients.gammaTwo i.1 *
            P.coefficients.theta
              (ThetaReflectionData.forwardModulus A P.coefficients i.1 i.2)‖ *
          |thetaReflectionGaussian
            (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3 / Z)| *
          (A.exteriorNorm i.1.val * A.exteriorNorm i.2 ^ 3) ^ ρ /
          (Real.sqrt (A.exteriorNorm i.1.val) * A.exteriorNorm i.2)) := by
    funext i
    simp only [ProbePoissonGaussianRowBound.rowMass,
      ThetaReflectionData.forwardArithmeticWeight, norm_mul]
    ring
  rwa [heq] at hrow

theorem term_continuous (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (X Y Z : ℝ) (i : Index A) : Continuous (term A ι η hS P X Y Z i) := by
  have hf := ProbeSheetFourierMellinBounds.raw_fourier_continuous A P.finiteTrace P.continuousTrace
    P.additiveMeasure P.additiveHaar P.W0 P.annular P.compactSupport
  have hl : Continuous (fun t : A.G1 => (ProbeSheet.localUnits A t.val).val) :=
    Units.continuous_val.comp ((ProbeSheet.continuous_localUnits A).comp continuous_subtype_val)
  have he : term A ι η hS P X Y Z i = ProbeJointAbsoluteMass.kernel A ι η hS P X Y Z i :=
    funext (term_eq_kernel A ι η hS P X Y Z i)
  rw [he]
  unfold ProbeJointAbsoluteMass.kernel
  exact continuous_const.mul (hf.comp (hl.mul continuous_const))

theorem rowMass_eq (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (ρ Z : ℝ) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    ProbePoissonGaussianRowBound.rowMass A D ρ Z c n =
      ‖D.gammaTwo c * D.theta (ThetaReflectionData.forwardModulus A D c n)‖ *
        |thetaReflectionGaussian (A.exteriorNorm c.val * A.exteriorNorm n ^ 3 / Z)| *
        (A.exteriorNorm c.val * A.exteriorNorm n ^ 3) ^ ρ /
        (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm n) := by
  simp only [ProbePoissonGaussianRowBound.rowMass,
    ThetaReflectionData.forwardArithmeticWeight, norm_mul]
  ring

set_option maxHeartbeats 1000000 in

theorem orbit_mass_row_majorant (A : SArithmeticData F) (ι : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A ι η hS)
    (hne : ∀ v, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A P.multiplicativeMeasure P.domain.measure)
    (ρ : ℝ) (hρ : 1 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y Z : ℝ, 0 < X → 0 < Y → 0 < Z →
      ∀ (r : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A),
      ProbeOrbitNormSum.IsRepresentativeSection A r →
      (∑' i : ProbeJointAbsoluteMass.OrbitIndex A, ∫ t : A.G1,
        ‖ProbeJointAbsoluteMass.kernel A ι η hS P X Y Z
          (i.1, i.2.1, i.2.2.1, r i.2.2.2) t‖ ∂P.domain.measure) ≤
      C * Real.sqrt X * X ^ (-ρ) / Y *
        (∑' s : A.Exterior, |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s) *
        (∑' p : ExteriorSquarefreeIdeal A.cS × A.Exterior,
          ProbePoissonGaussianRowBound.rowMass A P.coefficients ρ Z p.1 p.2) *
        (∑' o : ProbeOrbitNormSum.Orbit A, ProbeOrbitNormSum.orbitNorm A o ^ (-ρ)) := by
  obtain ⟨C, hC, hb⟩ := ProbeJointAbsoluteMass.integrated_orbit_mass_bound A ι η hS P
    hne hnormalized ρ (lt_trans zero_lt_one hρ)
  refine ⟨C, hC, ?_⟩
  intro X Y Z hX hY hZ r hr
  let f := fun s : A.Exterior => |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s
  let g := fun p : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
    ProbePoissonGaussianRowBound.rowMass A P.coefficients ρ Z p.1 p.2
  let o := fun o : ProbeOrbitNormSum.Orbit A => ProbeOrbitNormSum.orbitNorm A o ^ (-ρ)
  have hf : Summable f := summable_sumS A P.W1 Y hY
  have hg : Summable g := by
    simpa only [g, rowMass_eq] using summable_sumCN A ι η hS P ρ Z hρ hZ
  have ho : Summable o := summable_sumOrbit A ρ hρ
  have hf0 (s) : 0 ≤ f s := mul_nonneg (abs_nonneg _) (A.exteriorNorm_pos s).le
  have hg0 (p) : 0 ≤ g p := by
    dsimp [g]
    rw [rowMass_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (mul_pos (A.exteriorNorm_pos p.1.val)
        (pow_pos (A.exteriorNorm_pos p.2) 3)).le _))
      (mul_pos (Real.sqrt_pos.mpr (A.exteriorNorm_pos p.1.val))
        (A.exteriorNorm_pos p.2)).le
  have ho0 (a) : 0 ≤ o a := Real.rpow_nonneg (ProbeOrbitNormSum.orbitNorm_pos A a).le _
  have hfg : Summable (fun i : A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior) =>
      f i.1 * g i.2) := summable_mul_of_summable_norm (f := f) (g := g)
    (by simpa only [Real.norm_of_nonneg (hf0 _)] using hf)
    (by simpa only [Real.norm_of_nonneg (hg0 _)] using hg)
  have hall : Summable (fun i :
      (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) × ProbeOrbitNormSum.Orbit A =>
      (f i.1.1 * g i.1.2) * o i.2) := summable_mul_of_summable_norm
    (f := fun i : A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior) => f i.1 * g i.2)
    (g := o)
    (by simpa only [Real.norm_of_nonneg (mul_nonneg (hf0 _) (hg0 _))] using hfg)
    (by simpa only [Real.norm_of_nonneg (ho0 _)] using ho)
  let e : ProbeJointAbsoluteMass.OrbitIndex A ≃
      (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) × ProbeOrbitNormSum.Orbit A :=
    { toFun := fun i => ((i.1, (i.2.1, i.2.2.1)), i.2.2.2)
      invFun := fun i => (i.1.1, i.1.2.1, i.1.2.2, i.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmajor : Summable (fun i : ProbeJointAbsoluteMass.OrbitIndex A =>
      C * Real.sqrt X * X ^ (-ρ) / Y * f i.1 * g (i.2.1, i.2.2.1) * o i.2.2.2) := by
    have he := e.summable_iff.mpr hall
    simpa only [e, Function.comp_apply, Equiv.coe_fn_mk, mul_assoc] using
      he.mul_left (C * Real.sqrt X * X ^ (-ρ) / Y)
  have hm := ProbeJointAbsoluteMass.whole_group_orbit_mass_summable A ι η hS P hne
    hnormalized X Y Z hX hY hZ r hr
  calc
    _ ≤ ∑' i : ProbeJointAbsoluteMass.OrbitIndex A,
        C * Real.sqrt X * X ^ (-ρ) / Y * f i.1 * g (i.2.1, i.2.2.1) * o i.2.2.2 := by
      apply hm.tsum_le_tsum _ hmajor
      intro i
      have hq : ProbeSheetTranslation.q A (r i.2.2.2).val (r i.2.2.2).property =
          ProbeOrbitNormSum.orbitNorm A i.2.2.2 := by
        unfold ProbeSheetTranslation.q
        rw [← ProbeOrbitNormSum.orbitNorm_eq_snorm A (r i.2.2.2)
          (ProbeSheetTranslation.fieldUnit A _ _) rfl, hr i.2.2.2]
      simpa only [hq] using hb X Y Z hX hY i.1 i.2.1 i.2.2.1 (r i.2.2.2)
    _ = _ := by
      have heq : (∑' i : ProbeJointAbsoluteMass.OrbitIndex A,
          f i.1 * g (i.2.1, i.2.2.1) * o i.2.2.2) =
          (∑' s, f s) * (∑' p, g p) * (∑' a, o a) := by
        rw [← e.symm.tsum_eq]
        change (∑' i : (A.Exterior × (ExteriorSquarefreeIdeal A.cS × A.Exterior)) ×
          ProbeOrbitNormSum.Orbit A, (f i.1.1 * g i.1.2) * o i.2) = _
        rw [← hfg.tsum_mul_tsum ho hall, ← hf.tsum_mul_tsum hg hfg]
      simp_rw [mul_assoc, tsum_mul_left]
      simp_rw [mul_assoc] at heq
      rw [heq]

end ProbePoissonDualAbsolute

set_option maxHeartbeats 1000000 in

theorem probe_poisson_dual_absolute (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) (σ₀ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ₀ η hS)
    (hnontrivial : ∀ v : ↥A.Sf, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A
      P.multiplicativeMeasure P.domain.measure) :
    ∀ ρ : ℝ, 1 < ρ → ∃ Cρ : ℝ, 0 ≤ Cρ ∧
      ∀ (X Y Z : ℝ), 0 < X → 0 < Y → 0 < Z →
      let k := ProbePoissonDualAbsolute.term A σ₀ η hS P X Y Z
      let qA := fun (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) =>
        A.exteriorNorm c.val * A.exteriorNorm n ^ 3
      let sumS := fun s : A.Exterior =>
        |P.W1 (A.exteriorNorm s / Y)| * A.exteriorNorm s
      let sumCN := fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
        ‖P.coefficients.gammaTwo i.1 *
            P.coefficients.theta
              (ThetaReflectionData.forwardModulus A P.coefficients i.1 i.2)‖ *
          |thetaReflectionGaussian (qA i.1 i.2 / Z)| *
          (qA i.1 i.2 : ℝ) ^ ρ /
          (Real.sqrt (A.exteriorNorm i.1.val) * A.exteriorNorm i.2)
      let sumOrbit := fun o : ProbeOrbitNormSum.Orbit A =>
        (ProbeOrbitNormSum.orbitNorm A o) ^ (-ρ)
      Summable sumS ∧ Summable sumCN ∧ Summable sumOrbit ∧
      (∀ i : ProbePoissonDualAbsolute.Index A,
        Measurable (k i) ∧ IntegrableOn (k i) P.domain.domain P.domain.measure) ∧
      Summable (fun i : ProbePoissonDualAbsolute.Index A =>
        ∫ t in P.domain.domain, ‖k i t‖ ∂P.domain.measure) ∧
      (∫⁻ t in P.domain.domain,
        ∑' i : ProbePoissonDualAbsolute.Index A,
          ENNReal.ofReal ‖k i t‖ ∂P.domain.measure) < ⊤ ∧
      (∑' i : ProbePoissonDualAbsolute.Index A,
        ∫ t in P.domain.domain, ‖k i t‖ ∂P.domain.measure) ≤
        Cρ * Real.sqrt X * X ^ (-ρ) / Y *
          (∑' s : A.Exterior, sumS s) *
          (∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior, sumCN i) *
          (∑' o : ProbeOrbitNormSum.Orbit A, sumOrbit o) ∧
      (∀ᵐ t ∂P.domain.measure.restrict P.domain.domain,
        Summable (fun i : ProbePoissonDualAbsolute.Index A => ‖k i t‖) ∧
        Summable (fun i : ProbePoissonDualAbsolute.Index A => k i t)) ∧
      IntegrableOn (fun t => ∑' i : ProbePoissonDualAbsolute.Index A, k i t)
        P.domain.domain P.domain.measure ∧
      Summable (fun i : ProbePoissonDualAbsolute.Index A =>
        ∫ t in P.domain.domain, k i t ∂P.domain.measure) ∧
      (∫ t in P.domain.domain,
        ∑' i : ProbePoissonDualAbsolute.Index A, k i t ∂P.domain.measure) =
        (∑' i : ProbePoissonDualAbsolute.Index A,
          ∫ t in P.domain.domain, k i t ∂P.domain.measure) ∧
      (∀ (ι : Type) (e : ι ≃ ProbePoissonDualAbsolute.Index A),
        Summable (fun j : ι => ∫ t in P.domain.domain, ‖k (e j) t‖ ∂P.domain.measure) ∧
        (∫ t in P.domain.domain, ∑' j : ι, k (e j) t ∂P.domain.measure) =
          (∑' j : ι, ∫ t in P.domain.domain, k (e j) t ∂P.domain.measure) ∧
        (∑' j : ι, ∫ t in P.domain.domain, k (e j) t ∂P.domain.measure) =
          (∑' i : ProbePoissonDualAbsolute.Index A,
            ∫ t in P.domain.domain, k i t ∂P.domain.measure)) := by
  intro ρ hρ
  obtain ⟨C, hC, hb⟩ := ProbePoissonDualAbsolute.orbit_mass_row_majorant A σ₀ η hS P
    hnontrivial hnormalized ρ hρ
  refine ⟨C, hC, ?_⟩
  intro X Y Z hX hY hZ
  dsimp only
  let k := ProbePoissonDualAbsolute.term A σ₀ η hS P X Y Z
  have heq : k = ProbeJointAbsoluteMass.kernel A σ₀ η hS P X Y Z :=
    funext (fun i => funext (ProbePoissonDualAbsolute.term_eq_kernel A σ₀ η hS P X Y Z i))
  have hcount := ProbeOrbitNormSum.indices_countable A
  letI : Countable (ProbeOrbitNormSum.Nonzero A) := hcount.1
  letI : Countable A.Exterior := hcount.2.2.2.2.2.1
  letI : Countable (ExteriorSquarefreeIdeal A.cS) :=
    inferInstanceAs (Countable {I : A.Exterior // Squarefree I.val})
  have hiG := ProbeJointAbsoluteMass.kernel_integrable A σ₀ η hS P hnontrivial
    hnormalized X Y Z hX
  have hi : ∀ i : ProbePoissonDualAbsolute.Index A,
      IntegrableOn (k i) P.domain.domain P.domain.measure := by
    intro i
    rw [heq]
    exact (hiG i).integrableOn
  let r : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A := Quotient.out
  have hr : ProbeOrbitNormSum.IsRepresentativeSection A r := fun o => Quotient.out_eq o
  have ho := ProbeJointAbsoluteMass.whole_group_orbit_mass_summable A σ₀ η hS P
    hnontrivial hnormalized X Y Z hX hY hZ r hr
  have hunfold := ProbeJointAbsoluteMass.norm_unfolding_raw A P.domain r hr
    (fun i t => ENNReal.ofReal ‖k i t‖)
    (fun s c n h γ t => by
      rw [heq]
      exact congrArg (fun z : ℂ => ENNReal.ofReal ‖z‖)
        (ProbeJointAbsoluteMass.kernel_gamma_translate A σ₀ η hS P X Y Z s c n h γ t))
  obtain ⟨hs, hsum⟩ := ProbeJointNormMassTransfer.norm_mass_transfer
    P.domain.measure P.domain.domain k
    (fun i : ProbeJointAbsoluteMass.OrbitIndex A => k (i.1,i.2.1,i.2.2.1,r i.2.2.2))
    hi (fun i => by rw [heq]; exact hiG _) (by simpa only [heq] using ho) hunfold
  have hex := ProbeJointAbsoluteMass.joint_series_exchanges
    (P.domain.measure.restrict P.domain.domain) k hi hs
  have hfinite : (∫⁻ t in P.domain.domain,
      ∑' i : ProbePoissonDualAbsolute.Index A, ENNReal.ofReal ‖k i t‖
        ∂P.domain.measure) < ⊤ := by
    simp_rw [ofReal_norm]
    rw [lintegral_tsum (fun i => (hi i).aestronglyMeasurable.enorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hi _)]
    exact hs.tsum_ofReal_ne_top.lt_top
  have hbound := hb X Y Z hX hY hZ r hr
  rw [← heq, ← hsum] at hbound
  simp_rw [ProbePoissonDualAbsolute.rowMass_eq] at hbound
  refine ⟨ProbePoissonDualAbsolute.summable_sumS A P.W1 Y hY,
    ProbePoissonDualAbsolute.summable_sumCN A σ₀ η hS P ρ Z hρ hZ,
    ProbePoissonDualAbsolute.summable_sumOrbit A ρ hρ,
    (fun i => ⟨(ProbePoissonDualAbsolute.term_continuous A σ₀ η hS P X Y Z i).measurable,
      hi i⟩), hs, hfinite, hbound, hex.1, hex.2.1, hex.2.2.1.of_norm,
    hex.2.2.2.1, ?_⟩
  intro J e
  have hs' : Summable (fun j : J => ∫ t in P.domain.domain, ‖k (e j) t‖ ∂P.domain.measure) :=
    e.summable_iff.mpr hs
  have heint : (∑' j : J, ∫ t in P.domain.domain, k (e j) t ∂P.domain.measure) =
      ∑' i : ProbePoissonDualAbsolute.Index A, ∫ t in P.domain.domain, k i t ∂P.domain.measure :=
    e.tsum_eq (fun i => ∫ t in P.domain.domain, k i t ∂P.domain.measure)
  exact ⟨hs', (hex.2.2.2.2.1 J e).trans heint.symm, heint⟩

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.PoissonOrbitFormula
section









namespace DedekindZetaZeroFree.ProbePoissonOrbitFormula
noncomputable section
open scoped Classical NumberField
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _

local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

def qA (A : SArithmeticData F) (c : ExteriorSquarefreeIdeal A.cS)
    (n : A.Exterior) : ℝ :=
  A.exteriorNorm c.val * A.exteriorNorm n ^ 3

def arithmeticFactor (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (Z : ℝ) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) : ℂ :=
  (D.gammaTwo c * D.theta (ThetaReflectionData.forwardModulus A D c n) /
    (((Real.sqrt (A.exteriorNorm c.val) : ℂ) * (A.exteriorNorm n : ℂ)) *
      (qA A c n : ℂ))) * (thetaReflectionGaussian (qA A c n / Z) : ℂ)

def orbitRow (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (X : ℝ) (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS)
    (n : A.Exterior) (h : ProbeOrbitNormSum.Nonzero A) : ℂ :=
  comparisonPoissonFiniteCoefficient F A P.coefficients c n s h.val *
    ProbeSheet.envelope A P.finiteTrace P.additiveMeasure P.domain.measure P.W0
      (X * ProbeOrbitNormSum.orbitNorm A (ProbeOrbitNormSum.orbitMk A h) / qA A c n)

abbrev Index (A : SArithmeticData F) :=
  A.Exterior × ExteriorSquarefreeIdeal A.cS × A.Exterior × ProbeOrbitNormSum.Orbit A

def term (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (X Y Z : ℝ) (i : Index A) : ℂ :=
  ((Real.sqrt X / Y : ℝ) : ℂ) * (P.W1 (A.exteriorNorm i.1 / Y) : ℂ) *
    arithmeticFactor A P.coefficients Z i.2.1 i.2.2.1 *
    orbitRow A σ η hS P X i.1 i.2.1 i.2.2.1 (ρ i.2.2.2)

private theorem q_nonzero (A : SArithmeticData F)
    (h : ProbeOrbitNormSum.Nonzero A) :
    ProbeSheetTranslation.q A h.val h.property =
      ProbeOrbitNormSum.orbitNorm A (ProbeOrbitNormSum.orbitMk A h) :=
  (ProbeOrbitNormSum.orbitNorm_eq_snorm A h
    (ProbeSheetTranslation.fieldUnit A h.val h.property) rfl).symm

section Assembly
variable (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (hne : ∀ v : ↥A.Sf, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A
      P.multiplicativeMeasure P.domain.measure)

include hne hnormalized in
private theorem fourier_integral (X : ℝ) (hX : 0 < X)
    (s : A.Exterior) (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior)
    (h : ProbeOrbitNormSum.Nonzero A) :
    (∫ t : A.G1, ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
      ((ProbeSheet.localUnits A t.val).val *
        ProbeJointAbsoluteMass.frequency A P.coefficients X s c n h) ∂P.domain.measure) =
      ProbeSheet.envelope A P.finiteTrace P.additiveMeasure P.domain.measure P.W0
        (X * ProbeOrbitNormSum.orbitNorm A (ProbeOrbitNormSum.orbitMk A h) / qA A c n) := by
  obtain ⟨C, hC, hb⟩ := probe_sheet_shape_translation_fraction F A
    P.finiteTrace P.continuousTrace P.traceCompatible hne
    P.additiveMeasure P.multiplicativeMeasure P.domain.measure
    P.additiveHaar P.multiplicativeHaar P.domain.haar hnormalized
    (Classical.arbitrary _) P.W0 P.W1 P.annular P.compactSupport P.supportUnits
    2 (by norm_num)
  have ha := mul_ne_zero (P.coefficients.generates c.val).1
    (pow_ne_zero 3 (P.coefficients.generates n).1)
  have hb' := (hb X hX (P.coefficients.generator s)
    (ThetaReflectionData.forwardModulus A P.coefficients c n) h.val
    (P.coefficients.generates s).1 ha h.property).2.2.2.1
  simp_rw [ProbeJointAbsoluteMass.frequency_eq_fractionPoint A P.coefficients X hX]
  simpa only [ProbeSheetTranslation.translatedFourier, Units.val_mul, q_nonzero,
    ProbeJointAbsoluteMass.q_forwardModulus, ProbeJointAbsoluteMass.modulusNorm, qA] using hb'

include hne hnormalized in

theorem orbitIntegral_eq_term
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (X Y Z : ℝ) (hX : 0 < X) (i : Index A) :
    ProbeJointAbsoluteMass.orbitIntegral A σ η hS P X Y Z ρ i =
      term A σ η hS P ρ X Y Z i := by
  unfold ProbeJointAbsoluteMass.orbitIntegral ProbeJointAbsoluteMass.kernel
  rw [integral_const_mul, fourier_integral A σ η hS P hne hnormalized X hX]
  unfold term arithmeticFactor orbitRow ProbeJointAbsoluteMass.lambda
    ProbeJointAbsoluteMass.modulusNorm qA ThetaReflectionData.forwardArithmeticWeight
  push_cast
  ring
include hne hnormalized in

theorem summable_norm_term
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : Function.LeftInverse (ProbeOrbitNormSum.orbitMk A) ρ)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Summable (fun i : Index A => ‖term A σ η hS P ρ X Y Z i‖) := by
  have ht := (ProbeJointAbsoluteMass.orbit_integrals_absolutely_summable
    A σ η hS P hne hnormalized X Y Z hX hY hZ ρ hρ).1
  simpa only [orbitIntegral_eq_term A σ η hS P hne hnormalized ρ X Y Z hX] using ht
end Assembly

private theorem modulus_generator (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (s : A.Exterior) :
    PoissonNormalizedRow.modulus A (D.generator s) = A.exteriorNorm s :=
  ProbePoissonDualAbsolute.principalNorm_generator A D s

theorem originalRow_eq_dual (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : PoissonNormalizedRow.Normalization A σ η hS P)
    (X : ℝ) (hX : 0 < X) (s : A.Exterior)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) (t : A.G1) :
    NormalizedProbe.originalRow A P.coefficients P.W0 X s
      (ThetaReflectionData.forwardModulus A P.coefficients c n) t =
    ((Real.sqrt X / qA A c n : ℝ) : ℂ) *
      ∑' h : ProbeOrbitNormSum.Nonzero A,
        comparisonPoissonFiniteCoefficient F A P.coefficients c n s h.val *
          ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
            ((ProbeSheet.localUnits A t.val).val *
              ProbeJointAbsoluteMass.frequency A P.coefficients X s c n h) := by
  let D := P.coefficients
  have ha := mul_ne_zero (D.generates c.val).1 (pow_ne_zero 3 (D.generates n).1)
  have hqa : PoissonNormalizedRow.modulus A (ThetaReflectionData.forwardModulus A D c n) =
      qA A c n := by
    have ha' : ThetaReflectionData.forwardModulus A D c n ≠ 0 := ha
    rw [show PoissonNormalizedRow.modulus A _ = ProbePoissonSheet.principalNorm A _ from rfl,
      (ProbePoissonSheet.principalNorm_eq_modulus A _ ha').1]
    exact ProbeJointAbsoluteMass.q_forwardModulus A D c n
  have ht := (PoissonNormalizedRow.exact_normalized_poisson_row
    A σ η hS P N (D.generator s) (ThetaReflectionData.forwardModulus A D c n)
    (D.generates s).1 ha X hX t).2.2.2
  rw [modulus_generator, hqa] at ht
  have horig (m : A.R) : PoissonNormalizedRow.originalTerm A D P.W0 (D.generator s)
      (ThetaReflectionData.forwardModulus A D c n) (D.generates s).1 X t m =
      NormalizedProbe.gaussRow A D s m *
        D.character (ThetaReflectionData.forwardModulus A D c n)
          (FiniteTransform.residueMap A.R.toSubring (ThetaReflectionData.forwardModulus A D c n) m) *
        P.W0 (sLocalDiagonal F A.Sf (m : F) * NormalizedProbe.asLocalPoint A
          (((t : A.G) * NormalizedProbe.radialSection A (A.exteriorNorm s * X))⁻¹)) := by
    simp only [PoissonNormalizedRow.originalTerm, NormalizedProbe.gaussRow, modulus_generator]
  have hfreq (h : ProbeOrbitNormSum.Nonzero A) :
      PoissonNormalizedRow.frequencyTerm A D P.finiteTrace P.additiveMeasure P.W0
        (D.generator s) (ThetaReflectionData.forwardModulus A D c n)
        (D.generates s).1 ha X t h.val =
      comparisonPoissonFiniteCoefficient F A D c n s h.val *
        ProbeWeight.fourier F A.Sf P.finiteTrace P.additiveMeasure P.W0
          ((ProbeSheet.localUnits A t.val).val *
            ProbeJointAbsoluteMass.frequency A D X s c n h) := by
    unfold PoissonNormalizedRow.frequencyTerm comparisonPoissonFiniteCoefficient
    congr 2
    simp only [PoissonNormalizedRow.frequencyPoint, ProbeJointAbsoluteMass.frequency,
      modulus_generator]
    change NormalizedProbe.asLocalPoint A ((t : A.G) *
        NormalizedProbe.radialSection A (A.exteriorNorm s * X)) * _ = _
    have hlocal (g : A.G) : NormalizedProbe.asLocalPoint A g =
        (ProbeSheet.localUnits A g).val := rfl
    simp only [hlocal, map_mul, Units.val_mul]
    simp only [NormalizedProbe.radialSection, ProbeSheet.ell,
      dif_pos (mul_pos (A.exteriorNorm_pos s) hX), mul_assoc]
  change (Real.sqrt (A.exteriorNorm s * X) : ℂ)⁻¹ *
    (∑' m, PoissonNormalizedRow.originalTerm A D P.W0 (D.generator s)
      (ThetaReflectionData.forwardModulus A D c n) (D.generates s).1 X t m) =
    ((Real.sqrt X / qA A c n : ℝ) : ℂ) *
    (∑' h : ProbeOrbitNormSum.Nonzero A,
      PoissonNormalizedRow.frequencyTerm A D P.finiteTrace P.additiveMeasure P.W0
        (D.generator s) (ThetaReflectionData.forwardModulus A D c n)
        (D.generates s).1 ha X t h.val) at ht
  simp_rw [horig, hfreq] at ht
  exact ht

theorem exact_poisson_transformation (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : PoissonNormalizedRow.Normalization A σ η hS P)
    (hnontrivial : ∀ v : ↥A.Sf, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A
      P.multiplicativeMeasure P.domain.measure)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    NormalizedProbe.principalProbe A σ η hS P ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ =
      (∫ t in P.domain.domain, ∑' i : ProbePoissonDualAbsolute.Index A,
        ProbePoissonDualAbsolute.term A σ η hS P X Y Z i t ∂P.domain.measure) ∧
    (∫ t in P.domain.domain, ∑' i : ProbePoissonDualAbsolute.Index A,
      ProbePoissonDualAbsolute.term A σ η hS P X Y Z i t ∂P.domain.measure) =
      ∑' i : ProbePoissonDualAbsolute.Index A,
        ∫ t in P.domain.domain,
          ProbePoissonDualAbsolute.term A σ η hS P X Y Z i t ∂P.domain.measure := by
  obtain ⟨C, hC, hb⟩ := probe_poisson_dual_absolute F A σ η hS P
    hnontrivial hnormalized 2 (by norm_num)
  have hd := hb X Y Z hX hY hZ
  refine ⟨?_, hd.2.2.2.2.2.2.2.2.2.2.1⟩
  have hj := ProbeJointAbsoluteMass.exchanges_and_orbit_convergence A σ η hS P
    hnontrivial hnormalized X Y Z hX hY hZ
  simp_rw [ProbePoissonDualAbsolute.term_eq_kernel]
  rw [hj.2.2.2.1]
  have hs := hj.2.2.1.of_norm
  rw [hs.tsum_prod]
  rw [NormalizedProbe.principalProbe,
    NormalizedProbe.principal_original_integrated_row_expansion A σ η hS P X Y Z hX hY hZ,
    ← tsum_mul_left]
  apply tsum_congr
  intro s
  rw [(hs.prod_factor s).tsum_prod]
  simp only [← tsum_mul_left]
  apply tsum_congr
  intro c
  rw [((hs.prod_factor s).prod_factor c).tsum_prod]
  apply tsum_congr
  intro n
  obtain ⟨C', hC', hb'⟩ := ProbeJointAbsoluteMass.finite_absolute_mass A σ η hS P
    hnontrivial hnormalized 2 (by norm_num)
  have hi := (hb' X Y Z hX hY hZ).1
  have hn := (hb' X Y Z hX hY hZ).2.1
  have hsub : Summable (fun h : ProbeOrbitNormSum.Nonzero A =>
      ∫ t in P.domain.domain, ‖ProbeJointAbsoluteMass.kernel A σ η hS P X Y Z
        (s,c,n,h) t‖ ∂P.domain.measure) :=
    ((hn.prod_factor s).prod_factor c).prod_factor n
  rw [← integral_tsum (fun h => (hi (s,c,n,h)).aestronglyMeasurable)
    (by simpa only [ofReal_integral_norm_eq_lintegral_enorm (hi _)]
      using hsub.tsum_ofReal_ne_top)]
  simp_rw [originalRow_eq_dual A σ η hS P N X hX s c n]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ProbeJointAbsoluteMass.kernel, mul_assoc, tsum_mul_left]
  rfl

theorem exact_orbit_formula (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : NormalizedProbe.PrincipalData A σ η hS)
    (N : PoissonNormalizedRow.Normalization A σ η hS P)
    (hnontrivial : ∀ v : ↥A.Sf, P.finiteTrace v ≠ 1)
    (hnormalized : ProbeSheet.HaarDisintegration A
      P.multiplicativeMeasure P.domain.measure)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : Function.LeftInverse (ProbeOrbitNormSum.orbitMk A) ρ)
    (X Y Z : ℝ) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Summable (fun i : Index A => ‖term A σ η hS P ρ X Y Z i‖) ∧
    NormalizedProbe.principalProbe A σ η hS P ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ =
      ((Real.sqrt X / Y : ℝ) : ℂ) *
        ∑' s : A.Exterior, (P.W1 (A.exteriorNorm s / Y) : ℂ) *
          ∑' j : ExteriorSquarefreeIdeal A.cS × A.Exterior,
            arithmeticFactor A P.coefficients Z j.1 j.2 *
              ∑' o : ProbeOrbitNormSum.Orbit A,
                orbitRow A σ η hS P X s j.1 j.2 (ρ o) ∧
    NormalizedProbe.principalProbe A σ η hS P ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ =
      ∑' i : Index A, term A σ η hS P ρ X Y Z i := by
  have hn := summable_norm_term A σ η hS P hnontrivial hnormalized
    ρ hρ X Y Z hX hY hZ
  have hp := (exact_poisson_transformation A σ η hS P N
    hnontrivial hnormalized X Y Z hX hY hZ).1
  have hu := (ProbeJointAbsoluteMass.exchanges_and_orbit_convergence A σ η hS P
    hnontrivial hnormalized X Y Z hX hY hZ).2.2.2.2.2.2 ρ hρ
  simp_rw [ProbePoissonDualAbsolute.term_eq_kernel] at hp
  have he : NormalizedProbe.principalProbe A σ η hS P ⟨X,hX⟩ ⟨Y,hY⟩ ⟨Z,hZ⟩ =
      ∑' i : Index A, term A σ η hS P ρ X Y Z i := by
    rw [hp, hu.2.2]
    apply tsum_congr
    intro i
    exact orbitIntegral_eq_term A σ η hS P hnontrivial hnormalized ρ X Y Z hX i
  refine ⟨hn, ?_, he⟩
  rw [he, hn.of_norm.tsum_prod]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro s
  let e := Equiv.prodAssoc (ExteriorSquarefreeIdeal A.cS) A.Exterior (ProbeOrbitNormSum.Orbit A)
  have hs : Summable (fun i => term A σ η hS P ρ X Y Z (s,e i)) :=
    (hn.of_norm.prod_factor s).comp_injective e.injective
  rw [← e.tsum_eq (fun i => term A σ η hS P ρ X Y Z (s,i)), hs.tsum_prod]
  simp only [term, e, Equiv.prodAssoc_apply, mul_assoc, tsum_mul_left]
end
end DedekindZetaZeroFree.ProbePoissonOrbitFormula

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.PrincipalThetaContext
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.PrincipalProbeConstruction.Inputs
variable {F : Type} [Field F] [NumberField F]

 theorem exterior_coprime (A : SArithmeticData F) (I : A.Exterior) :
    I.val ⊔ A.modulus = ⊤ := by
  by_contra h
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal (I.val ⊔ A.modulus) h
  have hp0 : p ≠ ⊥ := by
    intro he
    apply I.property.1
    apply bot_unique
    have hh : I.val ≤ p := le_trans le_sup_left hle
    simpa only [he] using hh
  let v : HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp0⟩
  have hv : v ∈ A.Sf := A.modulus_support v (le_trans le_sup_right hle)
  have hi := (A.exterior_iff ⟨I.val, I.property.1⟩).mp I.property.2 v hv
  have : I.val ⊔ v.asIdeal ≤ p := sup_le (le_trans le_sup_left hle) le_rfl
  rw [hi] at this
  exact hp.ne_top (top_unique this)

def principalCorrection (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (D : A.GaussCorrectionOutput σ η hS) (hη : η.IsPrincipal) :
    A.GaussCorrectionOutput σ η hS := by
  have hc : Continuous (1 : A.ArithmeticIdeleClasses →* Circle) := continuous_const
  have hu : A.IdeleCharacterUnramifiedOutside (1 : A.ArithmeticIdeleClasses →* Circle) :=
    fun _ _ _ _ => rfl
  have hi : ∀ (w : InfinitePlace F) (z : w.Completionˣ),
      A.ideleInfiniteComponent (1 : A.ArithmeticIdeleClasses →* Circle) w z = 1 :=
    fun _ _ => rfl
  have ht := SArithmeticData.CorrectionAssembly.correctionTheta_continuous A
    D.Λ D.G 1 D.Λ_continuous D.G_continuous hc
  have hut := SArithmeticData.CorrectionAssembly.correctionTheta_unramified A
    D.Λ D.G 1 D.Λ_unramified D.G_unramified hu
  obtain ⟨hideal, hunit, hfinite⟩ := SArithmeticData.GaussCorrection.localArithmeticLaws
    A (A.correctionTheta D.Λ D.G 1) ht hut
  exact { D with
    η_id := 1
    eta_continuous := hc
    eta_finiteOrder := ⟨1, by norm_num, fun _ => by simp⟩
    eta_unramified := hu
    eta_ideal := fun I x hx => (hη I.val I.property.1 (exterior_coprime A I)).symm
    eta_infinity := hi
    theta_ideal_local := hideal
    theta_unit := hunit
    theta_continuous := ht
    theta_unramified := hut
    finite_locallyConstant := hfinite
    infinity_angular := SArithmeticData.CorrectionAssembly.correctionTheta_infinity_angular
      A σ D.Λ D.G 1 D.Λ_infinity D.G_infinity hi
    infinity_no_radial := SArithmeticData.CorrectionAssembly.correctionTheta_infinity_no_radial
      A σ D.Λ D.G 1 D.Λ_infinity D.G_infinity hi }

@[simp] theorem principalCorrection_target (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (D : A.GaussCorrectionOutput σ η hS) (hη : η.IsPrincipal) :
    (principalCorrection A σ η hS D hη).η_id = 1 := rfl

def principalContext (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (hη : η.IsPrincipal) :
    A.GeneralArithmeticContext σ η hS := by
  let D := principalCorrection A σ η hS C.correction hη
  exact { C with
    correction := D
    prime_target := fun I v hIv p hp a ha hap x hx =>
      D.prime_theta I v hIv p hp a ha hap x hx }

@[simp] theorem principalContext_target (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (hη : η.IsPrincipal) :
    (principalContext A σ η hS C hη).correction.η_id = 1 := rfl

end DedekindZetaZeroFree.PrincipalProbeConstruction.Inputs

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.PrincipalArithmeticEnlargement
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.PrincipalProbeConstruction
variable {F : Type} [Field F] [NumberField F]

structure ArithmeticBinding (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS)
    (G : ThetaBranch.AllowedRecipe A) (D : ComparisonPoissonCoefficientData F A) : Prop where
  sameComplement : G.B = C.correction.B
  sameGenerator : ∀ I, (G.generator I : F) = (D.generator I : F)
  exteriorCharacters : ∀ (I : A.Exterior) (a t : A.R), A.Generates I a →
    D.character a (FiniteTransform.residueMap A.R.toSubring a t) =
      NormalizedProbe.exteriorSexticRowCharacter A σ I t
  theta : ∀ m : ThetaReflectionData.Row A,
    D.theta m.val = (A.correctionLS C.correction.Λ C.correction.G 1
      (A.diagonal (ThetaReflectionData.rowUnit A m)) : ℂ)
  gammaTwo : ThetaReflectionData.GammaTwoCompatibility A D
  sixthUnits : ThetaReflectionData.SixthUnitCharacterCompatibility A D
  fieldTrace : ∀ x : F, D.additiveCharacter x = (A.fieldTraceCharacter x : ℂ)
  sameTrace : ∀ x : F, D.additiveCharacter x =
    ProbeAdditive.phase F A.Sf (fun v => ResidueTrace.localTraceCharacter v.val)
      (sLocalDiagonal F A.Sf x)

theorem exists_arithmetic_binding (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (hη : η.IsPrincipal)
    (principalIdele : C.correction.η_id = 1) :
    ∃ (G : ThetaBranch.AllowedRecipe A) (D : ComparisonPoissonCoefficientData F A),
      ArithmeticBinding A σ η hS C G D := by
  classical
  choose r a hr har ha using C.allowed_integral
  let G : ThetaBranch.AllowedRecipe A := {
    B := C.correction.B
    complement := C.correction.B_complement.1
    unit_kernel := Inputs.unit_kernel A C.classGroup_trivial
    generator := a
    generates := fun I => ⟨r I, hr I, har I⟩
    allowed := ha }
  let e : AddChar F ℂ := {
    toFun := fun x => (A.fieldTraceCharacter x : ℂ)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := by
      intro x y
      exact congrArg Circle.coeHom (A.fieldTraceCharacter.map_add_eq_mul x y) }
  let D0 : ComparisonPoissonCoefficientData F A := {
    generator := r
    generates := hr
    finiteResidue := Inputs.finiteResidue A
    character := Inputs.rowCharacter A σ
    additiveCharacter := e
    gammaTwo := fun _ => 0
    theta := fun m => if hm : m ≠ 0 then
      (A.correctionLS C.correction.Λ C.correction.G 1
        (A.diagonal (ThetaReflectionData.rowUnit A ⟨m, hm⟩)) : ℂ) else 0 }
  let D : ComparisonPoissonCoefficientData F A :=
    { D0 with gammaTwo := ThetaReflectionData.gammaTwoRecipe A D0 }
  refine ⟨G, D, rfl, har, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Inputs.rowCharacter_apply A σ
  · intro m
    exact dif_pos m.property
  · intro c
    rfl
  · intro c n u
    apply Inputs.rowCharacter_sixth
    exact mul_ne_zero (hr c.val).1 (pow_ne_zero 3 (hr n).1)
  · intro x
    rfl
  · exact Inputs.fieldTrace_phase A

theorem exists_enlarged_principal_context
    (S : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F S.modulus) (hη : η.IsPrincipal) :
    ∃ A : SArithmeticData F, S.Sf ⊆ A.Sf ∧ A.zeta12 = S.zeta12 ∧
      ∃ (hmod : A.modulus = S.modulus) (hS : A.ContainsTraceBadPlaces),
        PoissonS.ContainsDifferent F A.Sf ∧
        ∃ C : A.GeneralArithmeticContext σ (hmod.symm ▸ η) hS,
          C.correction.η_id = 1 := by
  classical
  let T := (Ideal.finite_factors ((differentIdeal_ne_bot : differentIdeal ℤ (𝓞 F) ≠ ⊥))).toFinset
  obtain ⟨A, hbad, hroot, hmod, hS, ⟨C⟩⟩ := exists_generalArithmeticContext
     F (S.Sf ∪ T) S.modulus S.modulus_ne_zero S.zeta12 S.primitive_zeta12 σ η
  have hηA : (hmod.symm ▸ η).IsPrincipal := by
    have transport : ∀ (m n : Ideal (𝓞 F)) (h : m = n)
        (η : RayClassCharacter F n), η.IsPrincipal → (h.symm ▸ η).IsPrincipal := by
      intro m n h
      subst n
      exact fun _ hη => hη
    exact transport _ _ hmod η hη
  refine ⟨A, ?_, hroot, hmod, hS, ?_, Inputs.principalContext A σ _ hS C hηA, rfl⟩
  · intro v hv
    exact A.bad_subset (hbad ▸ Finset.mem_union_left T hv)
  · intro v hv
    apply A.bad_subset
    rw [hbad]
    apply Finset.mem_union_right
    exact (Set.Finite.mem_toFinset _).mpr hv

end DedekindZetaZeroFree.PrincipalProbeConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.ForwardGaussianSeriesBounds
section








section

namespace DedekindZetaZeroFree.PoissonProbeDyadicMomentTransfer.ActualDyadicMomentSource
noncomputable section
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]

private theorem finite_mulChar_norm_le_one {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (r : R) : ‖χ r‖ ≤ 1 := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    exact (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)).le
  · simp [χ.map_nonunit hr]

private theorem gaussian_square_norm_bound (qc qn Z : ℝ)
    (hc : 0 < qc) (hn : 0 < qn) (hZ : 0 < Z) :
    |thetaReflectionGaussian (qc * qn ^ 3 / Z)| / (Real.sqrt qc * qn) ≤
      (Real.exp 4 / (2 * Real.sqrt Real.pi) * Z ^ 2) *
        qc ^ (-(5 / 2 : ℝ)) * qn ^ (-(7 : ℝ)) := by
  have hq : 0 < qc * qn ^ 3 := by positivity
  have hg := ProbePoissonGaussianRowBound.gaussian_power_bound 2
    (qc * qn ^ 3 / Z) (div_pos hq hZ)
  rw [Real.rpow_two] at hg
  have hb : |thetaReflectionGaussian (qc * qn ^ 3 / Z)| ≤
      (Real.exp 4 / (2 * Real.sqrt Real.pi) * Z ^ 2) / (qc ^ 2 * qn ^ 6) := by
    apply (le_div_iff₀ (by positivity : 0 < qc ^ 2 * qn ^ 6)).mpr
    have hh := mul_le_mul_of_nonneg_right hg (sq_nonneg Z)
    have he : (qc * qn ^ 3 / Z) ^ 2 *
        |thetaReflectionGaussian (qc * qn ^ 3 / Z)| * Z ^ 2 =
        |thetaReflectionGaussian (qc * qn ^ 3 / Z)| * (qc ^ 2 * qn ^ 6) := by
      field_simp
    rw [he] at hh
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ ((Real.exp 4 / (2 * Real.sqrt Real.pi) * Z ^ 2) /
        (qc ^ 2 * qn ^ 6)) / (Real.sqrt qc * qn) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by
      rw [show -(5 / 2 : ℝ) = -(2 + 1 / 2 : ℝ) by norm_num,
        Real.rpow_neg hc.le, Real.rpow_add hc, Real.rpow_two, ← Real.sqrt_eq_rpow,
        show -(7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le,
        Real.rpow_natCast]
      field_simp

theorem forwardSummand_norm_summable_of_weight
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (hw : ∀ c n, ‖ThetaReflectionData.forwardArithmeticWeight A D c n‖ ≤ 1)
    (m : ThetaReflectionData.Row A) (Z : ℝ) (hZ : 0 < Z) :
    Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
      ‖ThetaReflectionData.forwardSummand A D m Z i.1 i.2‖) := by
  have hb (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
      ‖ThetaReflectionData.forwardSummand A D m Z c n‖ ≤
        (Real.exp 4 / (2 * Real.sqrt Real.pi) * Z ^ 2) *
          (A.exteriorNorm c.val) ^ (-(5 / 2 : ℝ)) *
          (A.exteriorNorm n) ^ (-(7 : ℝ)) := by
    have hc := A.exteriorNorm_pos c.val
    have hn := A.exteriorNorm_pos n
    have hchar : ‖ThetaReflectionData.forwardRowCharacter A D c n m.val‖ ≤ 1 := by
      let a := ThetaReflectionData.forwardModulus A D c n
      have ha : a ≠ 0 := mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)
      letI := D.finiteResidue a ha
      exact finite_mulChar_norm_le_one _ _
    apply le_trans (b := |thetaReflectionGaussian
      (A.exteriorNorm c.val * A.exteriorNorm n ^ 3 / Z)| /
        (Real.sqrt (A.exteriorNorm c.val) * A.exteriorNorm n))
    · unfold ThetaReflectionData.forwardSummand
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hn.le, Real.norm_eq_abs]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((mul_le_mul (hw c n) hchar (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
        (abs_nonneg _)
    · exact gaussian_square_norm_bound _ _ _ hc hn hZ
  let f : ExteriorSquarefreeIdeal A.cS → ℝ := fun c =>
    (A.exteriorNorm c.val) ^ (-(5 / 2 : ℝ))
  let g : A.Exterior → ℝ := fun n => (A.exteriorNorm n) ^ (-(7 : ℝ))
  have hf : Summable f :=
    (ProbeExteriorIdealCount.ideal_norm_summable F A.cS (5 / 2) (by norm_num)).comp_injective
      Subtype.val_injective
  have hg : Summable g := ProbeExteriorIdealCount.ideal_norm_summable F A.cS 7 (by norm_num)
  have hf0 : ∀ c, 0 ≤ f c := fun c => Real.rpow_nonneg (A.exteriorNorm_pos c.val).le _
  have hg0 : ∀ n, 0 ≤ g n := fun n => Real.rpow_nonneg (A.exteriorNorm_pos n).le _
  have hfg : Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior => f i.1 * g i.2) :=
    summable_mul_of_summable_norm
      (by simpa only [Real.norm_of_nonneg (hf0 _)] using hf)
      (by simpa only [Real.norm_of_nonneg (hg0 _)] using hg)
  have hmajor : Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior =>
      (Real.exp 4 / (2 * Real.sqrt Real.pi) * Z ^ 2) * f i.1 * g i.2) := by
    convert hfg.mul_left (Real.exp 4 / (2 * Real.sqrt Real.pi) * Z ^ 2) using 1
    ext i
    ring
  exact hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i.1 i.2)

end
end DedekindZetaZeroFree.PoissonProbeDyadicMomentTransfer.ActualDyadicMomentSource

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.TraceConductor
section






open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.PrincipalProbeConstruction
variable {F : Type} [Field F] [NumberField F]
private theorem prime_eq (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.rationalPrimeBelow v = PlaceTraceAdapter.prime F v := by
  apply Subtype.ext
  change ringChar (𝓞 F ⧸ v.asIdeal) = Rat.HeightOneSpectrum.natGenerator _
  rw [Ideal.ringChar_quot]
  have h := Rat.HeightOneSpectrum.span_natGenerator (PlaceTraceAdapter.rationalPlace F v)
  have he : (v.asIdeal.under ℤ) =
      (PlaceTraceAdapter.rationalPlace F v).asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    ext x
    rw [← Ideal.comap_symm]
    rw [Ideal.mem_comap]
    change algebraMap ℤ (𝓞 F) x ∈ v.asIdeal ↔
      algebraMap (𝓞 ℚ) (𝓞 F) ((Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm x) ∈ v.asIdeal
    rw [DFunLike.congr_fun (RingHom.ext_int (algebraMap ℤ (𝓞 F))
      ((algebraMap (𝓞 ℚ) (𝓞 F)).comp (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom)) x]
    rfl
  rw [he, ← h, Ideal.absNorm_span_singleton]
  simp
private theorem continuous_cast_map {p q : Nat.Primes} {K : Type} [Field K]
    [TopologicalSpace K] (h : p = q) (j : ℚ_[q] →+* K) (hc : Continuous j) :
    Continuous ((cast (congrArg (fun p : Nat.Primes => ℚ_[p] →+* K) h.symm) j) :
      ℚ_[p] →+* K) := by
  subst q
  exact hc

private theorem traceChar_cast {p q : Nat.Primes} {K : Type} [Field K]
    (h : p = q) (j : ℚ_[q] →+* K) :
    (letI := (cast (congrArg (fun p : Nat.Primes => ℚ_[p] →+* K) h.symm) j).toAlgebra
     letI : Fact p.1.Prime := ⟨p.2⟩
     (rationalPadicCharacter p).compAddMonoidHom (Algebra.trace ℚ_[p] K).toAddMonoidHom) =
    (letI := j.toAlgebra
     letI : Fact q.1.Prime := ⟨q.2⟩
     (rationalPadicCharacter q).compAddMonoidHom (Algebra.trace ℚ_[q] K).toAddMonoidHom) := by
  subst q
  rfl

private theorem char_eq (v : HeightOneSpectrum (𝓞 F)) :
    ResidueTrace.localTraceCharacter v = localFiniteCharacter F v := by
  have hp := prime_eq v
  have hmap : Continuous (PlaceTraceAdapter.padicMap F v) := by
    letI : Algebra ℚ ((PlaceTraceAdapter.rationalPlace F v).adicCompletion ℚ) :=
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (PlaceTraceAdapter.rationalPlace F v)
    exact (finitePlaceAdicCompletionMap_continuous ℚ F
      (PlaceTraceAdapter.rationalPlace F v) ⟨v, rfl⟩).comp
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv
        (PlaceTraceAdapter.rationalPlace F v)).symm.continuous
  let j : ℚ_[ResidueTrace.rationalPrimeBelow v] →+* v.adicCompletion F :=
    cast (congrArg (fun p : Nat.Primes => ℚ_[p] →+* v.adicCompletion F) hp.symm)
      (PlaceTraceAdapter.padicMap F v)
  have hj (q : ℚ) : j (q : ℚ_[ResidueTrace.rationalPrimeBelow v]) =
      algebraMap F (v.adicCompletion F) (algebraMap ℚ F q) := by
    exact DFunLike.congr_fun (RingHom.ext_rat (j.comp (algebraMap ℚ _))
      ((algebraMap F _).comp (algebraMap ℚ F))) q
  have hc : Continuous j := continuous_cast_map hp _ hmap
  have hb : j = ResidueTrace.baseEmbedding v :=
    (Classical.choose_spec (ResidueTrace.existsUnique_baseEmbedding v)).2 j ⟨hc, hj⟩
  unfold ResidueTrace.localTraceCharacter localFiniteCharacter PlaceTraceAdapter.trace
  rw [← hb]
  exact traceChar_cast hp (PlaceTraceAdapter.padicMap F v)
private theorem phase_single (A : SArithmeticData F) (v : ↥A.Sf)
    (u : PoissonFinite.Space F A.Sf) (y : v.val.adicCompletion F) :
    PoissonS.finiteBallTraceCharacter F A.Sf
      (u * (Pi.single v y : PoissonFinite.Space F A.Sf)) =
      localFiniteCharacter F v.val (u v * y) := by
  rw [PoissonS.finiteBallTraceCharacter_apply, Finset.prod_eq_single v]
  · simp only [Pi.mul_apply, Pi.single_eq_same]
  · intro w hw hne
    have hs : (Pi.single v y : PoissonFinite.Space F A.Sf) w = 0 := by
      simp [Pi.single_eq_of_ne hne]
    simp only [Pi.mul_apply, hs, mul_zero]
    exact AddChar.map_zero_eq_one _
  · intro hn
    exact False.elim (hn (Finset.mem_univ v))

set_option backward.isDefEq.respectTransparency false in
private theorem conductor_localFinite (A : SArithmeticData F) :
    PoissonS.TraceConductor F A.Sf (fun v => localFiniteCharacter F v.val) := by
  intro v y
  have hball := congrArg (fun E : Set (PoissonFinite.Space F A.Sf) =>
      (Pi.single v y : PoissonFinite.Space F A.Sf) ∈ E)
    (PoissonS.finiteBallAnnihilator_eq F A.Sf (fun _ => 0))
  have hball' := Iff.of_eq hball
  simp only [PoissonS.finiteBallAnnihilator, PoissonS.finiteBall,
    Set.mem_setOf_eq, sub_zero, neg_neg, neg_zero, zpow_zero] at hball'
  constructor
  · intro h
    have ha := hball'.mp (fun u hu => by
      rw [phase_single A v]
      apply h
      simpa [PoissonS.finiteBall] using hu v)
    simpa only [Pi.single_eq_same] using ha v
  · intro h
    have ha := hball'.mpr (fun w => by
      by_cases hw : w = v
      · subst w
        simpa only [Pi.single_eq_same] using h
      · simp only [Pi.single_eq_of_ne hw, norm_zero]
        exact le_of_lt (zpow_pos (by exact_mod_cast
          (Nat.zero_lt_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm w.val))) _))
    intro x hx
    let u : PoissonFinite.Space F A.Sf := Pi.single v x
    have hu : u ∈ PoissonS.finiteBall F A.Sf (fun _ => 0) := by
      intro w
      by_cases hw : w = v
      · subst w
        simpa [u] using hx
      · simp [u, Pi.single_eq_of_ne hw]
    have hh := ha u hu
    simpa [phase_single A v, u] using hh

theorem canonical_trace_conductor (A : SArithmeticData F) :
    PoissonS.TraceConductor F A.Sf
      (fun v => ResidueTrace.localTraceCharacter v.val) := by
  have hc := conductor_localFinite A
  intro v y
  simpa only [char_eq] using hc v y

end DedekindZetaZeroFree.PrincipalProbeConstruction

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.PoissonOrbitEvaluation
section








namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin
open TripleMellinRaw
noncomputable section
open MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

def poissonNormalization (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P) :
    PoissonNormalizedRow.Normalization A σ η hS P where
  localMeasure := N.finiteMeasure
  localHaar := N.finiteHaar
  localNormalization := N.localNormalization
  traceConductor := by
    have hc := PrincipalProbeConstruction.canonical_trace_conductor A
    intro v y
    simpa only [N.sameFiniteTrace] using hc v y
  containsDifferent := N.containsDifferent
  sameMeasure := by
    rw [N.sameAdditiveMeasure]
    rfl

theorem finiteTrace_nontrivial (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P) : ∀ v, P.finiteTrace v ≠ 1 := by
  intro v h
  obtain ⟨x, hx⟩ := PoissonS.ScaleShift.traceConductor_nontrivial
    F A.Sf P.finiteTrace (poissonNormalization P N).traceConductor v
  exact hx (by rw [h]; rfl)

theorem probe_eq_orbit_sum (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : Function.LeftInverse (ProbeOrbitNormSum.orbitMk A) ρ)
    (X Y Z : {x : ℝ // 0 < x}) :
    Summable (fun i : ProbePoissonOrbitFormula.Index A =>
      ‖ProbePoissonOrbitFormula.term A σ η hS P ρ X.val Y.val Z.val i‖) ∧
    principalProbe A σ η hS P X Y Z =
      ∑' i : ProbePoissonOrbitFormula.Index A,
        ProbePoissonOrbitFormula.term A σ η hS P ρ X.val Y.val Z.val i := by
  have h := ProbePoissonOrbitFormula.exact_orbit_formula A σ η hS P
    (poissonNormalization P N) (finiteTrace_nontrivial P N) N.disintegration
    ρ hρ X.val Y.val Z.val X.property Y.property Z.property
  exact ⟨h.1, h.2.2⟩

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.WeightInversion
section






namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin
open TripleMellinRaw
noncomputable section
open MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem sheet_inversion (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P) (T : ℝ) (hT : 0 < T) :
    Integrable (fun τ : ℝ => (principalMellinWeights A σ η hS P).M
      (2 + (τ : ℂ) * Complex.I) * (T : ℂ) ^ (-2 - (τ : ℂ) * Complex.I)) ∧
    ProbeSheet.envelope A P.finiteTrace P.additiveMeasure P.domain.measure P.W0 T =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ τ : ℝ,
        (principalMellinWeights A σ η hS P).M (2 + (τ : ℂ) * Complex.I) *
          (T : ℂ) ^ (-2 - (τ : ℂ) * Complex.I) := by
  have h := probe_sheet_mellin_estimates_of_disintegration F A
    P.finiteTrace P.continuousTrace P.traceCompatible (finiteTrace_nontrivial P N)
    P.additiveMeasure P.multiplicativeMeasure P.domain.measure
    P.additiveHaar P.multiplicativeHaar P.domain.haar N.disintegration
    (Classical.arbitrary _) P.W0 P.W1 P.annular P.compactSupport P.supportUnits
  exact h.2.2.2.2.2.2.2 2 T (by norm_num) hT

theorem realWeight_inversion (P : PrincipalData A σ η hS) (T : ℝ) (hT : 0 < T) :
    Integrable (fun τ : ℝ => (principalMellinWeights A σ η hS P).W1Hat
      (4 + (τ : ℂ) * Complex.I) * (T : ℂ) ^ (-4 - (τ : ℂ) * Complex.I)) ∧
    (P.W1 T : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ τ : ℝ,
      (principalMellinWeights A σ η hS P).W1Hat (4 + (τ : ℂ) * Complex.I) *
        (T : ℂ) ^ (-4 - (τ : ℂ) * Complex.I) := by
  have hconv := ProbeSheet.MellinProof.realWeight_mellin_convergent P.W1 (4 : ℂ)
  have heq : probeRealWeightMellin P.W1 = mellin (fun x => (P.W1 x : ℂ)) := by
    funext z
    exact (ProbeSheet.MellinProof.mellin_eq_explicit (fun x => (P.W1 x : ℂ)) z).symm
  have hdiff := ProbeSheet.MellinProof.realWeight_mellin_differentiable P.W1
  obtain ⟨C, hC, hb⟩ := ProbeSheet.MellinProof.realWeight_mellin_rapid_on_strip
    P.W1 4 4 2 (by norm_num)
  have hM := ProbeSheet.MellinProof.vertical_integrable_of_quadratic_decay
    (probeRealWeightMellin P.W1) 4 C
    ((hdiff.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (fun τ => hb 4 (by simp) τ)
  apply ProbeSheet.MellinProof.mellin_inversion_explicit
    (fun x => (P.W1 x : ℂ)) (probeRealWeightMellin P.W1) 4 T hT hconv hM
    (fun τ => congrFun heq.symm _) (Complex.continuous_ofReal.comp P.W1.smooth.continuous).continuousAt

theorem gaussian_inversion (T : ℝ) (hT : 0 < T) :
    Integrable (fun τ : ℝ => Complex.exp ((5 + (τ : ℂ) * Complex.I) ^ 2) *
      (T : ℂ) ^ (-5 - (τ : ℂ) * Complex.I)) ∧
    (thetaReflectionGaussian T : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ τ : ℝ,
      Complex.exp ((5 + (τ : ℂ) * Complex.I) ^ 2) *
        (T : ℂ) ^ (-5 - (τ : ℂ) * Complex.I) := by
  let L : ℂ := Real.log T
  have hk (τ : ℝ) :
      Complex.exp ((5 + (τ : ℂ) * Complex.I) ^ 2) *
        (T : ℂ) ^ (-5 - (τ : ℂ) * Complex.I) =
      Complex.exp (- (τ : ℂ) ^ 2 + ((10 - L) * Complex.I) * τ + (25 - 5 * L)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hT)),
      ← Complex.ofReal_log hT.le, ← Complex.exp_add]
    congr 1
    dsimp [L]
    calc
      _ = (τ : ℂ) ^ 2 * Complex.I ^ 2 +
          ((10 - (Real.log T : ℂ)) * Complex.I) * τ + (25 - 5 * (Real.log T : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp_rw [hk]
  refine ⟨?_, ?_⟩
  · simpa using integrable_cexp_quadratic (b := (1 : ℂ)) (by norm_num)
      ((10 - L) * Complex.I) (25 - 5 * L)
  · have hi := integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num)
      ((10 - L) * Complex.I) (25 - 5 * L)
    simp only [neg_one_mul] at hi
    rw [hi]
    rw [thetaReflectionGaussian_of_pos T hT]
    have hexp : 25 - 5 * L - ((10 - L) * Complex.I) ^ 2 / (4 * (-1 : ℂ)) =
        -(L ^ 2) / 4 := by
      rw [mul_pow, Complex.I_sq]
      ring
    rw [hexp]
    have hsqrt : ((Real.pi : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      simp only [neg_neg, div_one]
      have hh := Complex.ofReal_cpow Real.pi_pos.le (1 / 2 : ℝ)
      norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at hh
      rw [← hh, Real.sqrt_eq_rpow]
    rw [hsqrt]
    have he : Complex.exp (-L ^ 2 / 4) =
        (Real.exp (-Real.log T ^ 2 / 4) : ℂ) := by
      dsimp [L]
      norm_cast
    rw [he]
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hs : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
    have hs2 : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
      exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    field_simp
    exact hs2.symm

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.AbsoluteIntegralExchanges
section







namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin
open TripleMellinRaw
noncomputable section
open MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem kernel_eq_summed (P : PrincipalData A σ η hS) (X Y Z : ℝ)
    (t : ℝ × ℝ × ℝ) :
    principalTripleMellinHeights A σ η hS P X Y Z (heightEquiv.symm t) =
      ∑' i : MellinSeriesIndex P, initialTripleMellinSummand P X Y Z i t := by
  rw [show (∑' i : MellinSeriesIndex P, initialTripleMellinSummand P X Y Z i t) =
      tripleMellinWeight P X Y Z (initialMellinPoint t).1
        (initialMellinPoint t).2.1 (initialMellinPoint t).2.2 *
        ∑' i : MellinSeriesIndex P, weightedSeparatedSummand P i
          (initialMellinPoint t).1 (initialMellinPoint t).2.1 (initialMellinPoint t).2.2
      by simp only [initialTripleMellinSummand, tsum_mul_left]]
  rw [separatedSeries_eq_grouped P _ _ _ (by norm_num [initialMellinPoint])
    (by norm_num [initialMellinPoint]) (by norm_num [initialMellinPoint])]
  rfl

theorem heights_integrable (P : PrincipalData A σ η hS) (X Y Z : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    Integrable (principalTripleMellinHeights A σ η hS P X Y Z) := by
  have h := (tripleMellin_sum_integral_interchange P X Y Z hX hY hZ).1
  apply ((heightEquiv_preserving.symm heightEquiv).integrable_comp_emb
    heightEquiv.symm.measurableEmbedding (g := principalTripleMellinHeights A σ η hS P X Y Z)).mp
  simpa only [Function.comp_def, kernel_eq_summed] using h

theorem integral_eq_sum (P : PrincipalData A σ η hS) (X Y Z : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    principalTripleMellinIntegral A σ η hS P X Y Z =
      tripleMellinNormalization * ∑' i : MellinSeriesIndex P,
        ∫ t : ℝ × ℝ × ℝ, initialTripleMellinSummand P X Y Z i t := by
  unfold principalTripleMellinIntegral
  rw [← (heightEquiv_preserving.symm heightEquiv).integral_comp'
    (principalTripleMellinHeights A σ η hS P X Y Z)]
  simp_rw [kernel_eq_summed]
  rw [(tripleMellin_sum_integral_interchange P X Y Z hX hY hZ).2]

theorem integral_eq_every_order (P : PrincipalData A σ η hS) (X Y Z : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (order : Equiv.Perm (Fin 3)) :
    principalTripleMellinIntegral A σ η hS P X Y Z =
      iteratedTripleMellinIntegral (principalTripleMellinHeights A σ η hS P X Y Z) order := by
  unfold principalTripleMellinIntegral iteratedTripleMellinIntegral
  rw [integral_eq_order _ (heights_integrable P X Y Z hX hY hZ) order]

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.OrbitReindexing
section







namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin
open TripleMellinRaw
noncomputable section
open MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

abbrev FrequencyIndex (P : PrincipalData A σ η hS) :=
  {u // u ∈ P.frequencies.reps} × A.Exterior

def frequencyRow (P : PrincipalData A σ η hS) (j : FrequencyIndex P) :
    ProbeOrbitNormSum.Nonzero A :=
  ⟨j.1.val.val * P.coefficients.generator j.2 ^ 6,
    mul_ne_zero j.1.val.property (pow_ne_zero _ (P.coefficients.generates j.2).1)⟩

def frequencyOrbit (P : PrincipalData A σ η hS) (j : FrequencyIndex P) :
    ProbeOrbitNormSum.Orbit A := ProbeOrbitNormSum.orbitMk A (frequencyRow P j)

private lemma rowUnit_frequencyRow (P : PrincipalData A σ η hS) (j : FrequencyIndex P) :
    ThetaReflectionData.rowUnit A (frequencyRow P j) =
      ThetaReflectionData.rowUnit A j.1.val * P.allowed.generator j.2 ^ 6 := by
  apply Units.ext
  simp only [frequencyRow, ThetaReflectionData.rowUnit, Units.val_mk0, Units.val_mul,
    Units.val_pow_eq_pow_val, Subalgebra.coe_mul, Subalgebra.coe_pow]
  rw [show ((P.coefficients.generator j.2 : A.R) : F) = (P.allowed.generator j.2 : F) from
    (P.sameGenerator j.2).symm]

private lemma gamma_val_eq_sixth (γ : ProbeOrbitNormSum.Gamma A) :
    ∃ δ : A.U, (γ.val : Fˣ) = (δ : Fˣ) ^ 6 := by
  obtain ⟨δ, hδ⟩ := γ.property
  refine ⟨δ, ?_⟩
  rw [← hδ, powMonoidHom_apply, Subgroup.coe_pow]

theorem frequencyOrbit_bijective (P : PrincipalData A σ η hS) :
    Function.Bijective (frequencyOrbit P) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, I⟩ ⟨u', I'⟩ heq
    obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact heq.symm)
    obtain ⟨δ, hδ⟩ := gamma_val_eq_sixth γ
    have hF : ((δ : Fˣ) : F) ^ 6 * ((frequencyRow P (u, I)).val : F) =
        ((frequencyRow P (u', I')).val : F) := by
      have h1 : ((γ • frequencyRow P (u, I)).val : F) =
          ((frequencyRow P (u', I')).val : F) :=
        congrArg (fun x : ProbeOrbitNormSum.Nonzero A => (x.val : F)) hγ
      have h2 : ((γ • frequencyRow P (u, I)).val : F) =
          ((δ : Fˣ) : F) ^ 6 * ((frequencyRow P (u, I)).val : F) := by
        change ((γ.val : Fˣ) : F) * ((frequencyRow P (u, I)).val : F) = _
        rw [hδ, Units.val_pow_eq_pow_val]
      rw [h2] at h1
      exact h1
    have hU : ThetaReflectionData.rowUnit A (frequencyRow P (u', I')) =
        (δ : Fˣ) ^ 6 * ThetaReflectionData.rowUnit A (frequencyRow P (u, I)) := by
      apply Units.ext
      simp only [ThetaReflectionData.rowUnit, Units.val_mk0, Units.val_mul,
        Units.val_pow_eq_pow_val]
      exact hF.symm
    have hkey : ThetaReflectionData.rowUnit A (frequencyRow P (u', I')) =
        ThetaReflectionData.rowUnit A u.val * P.allowed.generator I ^ 6 * (δ : Fˣ) ^ 6 := by
      rw [hU, rowUnit_frequencyRow P (u, I)]
      ac_rfl
    obtain ⟨x0, hx0, huniq⟩ := P.frequencies.factorization (frequencyRow P (u', I'))
    have hx1 : (u, I) = x0 := huniq (u, I) ⟨δ, hkey⟩
    have hx2 : (u', I') = x0 := by
      refine huniq (u', I') ⟨1, ?_⟩
      rw [rowUnit_frequencyRow P (u', I')]
      simp
    exact hx1.trans hx2.symm
  · intro o
    induction o using Quotient.inductionOn with | h h =>
      obtain ⟨x0, hx0, -⟩ := P.frequencies.factorization h
      obtain ⟨γ, hγ⟩ := hx0
      refine ⟨x0, ?_⟩
      refine (Quotient.sound ?_).symm
      refine MulAction.orbitRel_apply.mpr
        ⟨⟨γ ^ 6, ⟨γ, by rw [powMonoidHom_apply]⟩⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have hγF : (h.val : F) =
          (x0.1.val.val : F) * ((P.allowed.generator x0.2 : Fˣ) : F) ^ 6 *
            ((γ : Fˣ) : F) ^ 6 := by
        have := congrArg (fun y : Fˣ => (y : F)) hγ
        simpa [ThetaReflectionData.rowUnit, Units.val_mk0, Units.val_mul,
          Units.val_pow_eq_pow_val] using this
      have hrow : ((frequencyRow P x0).val : F) =
          (x0.1.val.val : F) * ((P.allowed.generator x0.2 : Fˣ) : F) ^ 6 := by
        simp only [frequencyRow, Subalgebra.coe_mul, Subalgebra.coe_pow]
        rw [show ((P.coefficients.generator x0.2 : A.R) : F) =
          (P.allowed.generator x0.2 : F) from (P.sameGenerator x0.2).symm]
      change ((A.unitEquiv (γ ^ 6) : A.R) * (frequencyRow P x0).val : F) = (h.val : F)
      rw [show ((A.unitEquiv (γ ^ 6) : A.R) : F) = ((γ : Fˣ) : F) ^ 6 from by
          rw [map_pow]; rfl,
        hrow, hγF]
      ring

def frequencyEquiv (P : PrincipalData A σ η hS) :
    FrequencyIndex P ≃ ProbeOrbitNormSum.Orbit A :=
  Equiv.ofBijective (frequencyOrbit P) (frequencyOrbit_bijective P)

private theorem orbitNorm_orbitMk_eq_exteriorNorm (A : SArithmeticData F)
    (h : ProbeOrbitNormSum.Nonzero A) :
    ProbeOrbitNormSum.orbitNorm A (ProbeOrbitNormSum.orbitMk A h) =
      (FiniteTransform.exteriorNorm A.R.toSubring h.val : ℝ) := by
  unfold FiniteTransform.exteriorNorm ProbeOrbitNormSum.orbitNorm
  rw [ProbeOrbitNormSum.orbitIdeal_mk]
  change A.exteriorNorm (ProbeOrbitNormSum.principalExterior A h) =
    (Nat.card (A.R ⧸ Ideal.span {h.val}) : ℝ)
  rw [(ProbeOrbitNormSum.principalExterior_generates A h).2, A.exteriorResidue_card]
  rfl

private theorem norm_diagonal_rowUnit_eq_orbitNorm (A : SArithmeticData F)
    (h : ProbeOrbitNormSum.Nonzero A) :
    A.norm (A.diagonal (ThetaReflectionData.rowUnit A h)) =
      ProbeOrbitNormSum.orbitNorm A (ProbeOrbitNormSum.orbitMk A h) :=
  (ProbeOrbitNormSum.orbitNorm_eq_snorm A h (ThetaReflectionData.rowUnit A h) rfl).symm

private theorem norm_diagonal_rowUnit (A : SArithmeticData F)
    (h : ProbeOrbitNormSum.Nonzero A) :
    A.norm (A.diagonal (ThetaReflectionData.rowUnit A h)) =
      (FiniteTransform.exteriorNorm A.R.toSubring h.val : ℝ) :=
  (norm_diagonal_rowUnit_eq_orbitNorm A h).trans (orbitNorm_orbitMk_eq_exteriorNorm A h)

private theorem normPow (A : SArithmeticData F) (x : A.G) (n : ℕ) :
    A.norm (x ^ n) = A.norm x ^ n := by
  induction n with
  | zero => simp [SArithmeticData.norm]
  | succ n ih => rw [pow_succ, ProbeSheet.norm_mul, ih, pow_succ]

theorem frequencyOrbit_norm (P : PrincipalData A σ η hS) (j : FrequencyIndex P) :
    ProbeOrbitNormSum.orbitNorm A (frequencyOrbit P j) =
      (FiniteTransform.exteriorNorm A.R.toSubring j.1.val.val : ℝ) *
        A.exteriorNorm j.2 ^ 6 := by
  have hg : (FiniteTransform.exteriorNorm A.R.toSubring (P.coefficients.generator j.2) : ℝ) =
      A.exteriorNorm j.2 := by
    change (Nat.card (A.R ⧸ Ideal.span {P.coefficients.generator j.2}) : ℝ) = _
    rw [(P.coefficients.generates j.2).2, A.exteriorResidue_card]
    rfl
  have hrow : ThetaReflectionData.rowUnit A (frequencyRow P j) =
      ThetaReflectionData.rowUnit A j.1.val *
        (ThetaReflectionData.rowUnit A
          ⟨P.coefficients.generator j.2, (P.coefficients.generates j.2).1⟩) ^ 6 := by
    apply Units.ext
    simp only [frequencyRow, ThetaReflectionData.rowUnit, Units.val_mk0, Units.val_mul,
      Units.val_pow_eq_pow_val]
    push_cast
    ring
  rw [frequencyOrbit,
    ProbeOrbitNormSum.orbitNorm_eq_snorm A (frequencyRow P j)
      (ThetaReflectionData.rowUnit A (frequencyRow P j)) rfl,
    hrow, map_mul, map_pow, ProbeSheet.norm_mul, normPow,
    norm_diagonal_rowUnit A j.1.val,
    norm_diagonal_rowUnit A ⟨P.coefficients.generator j.2, (P.coefficients.generates j.2).1⟩,
    hg]

def frequencySection (P : PrincipalData A σ η hS) (o : ProbeOrbitNormSum.Orbit A) :
    ProbeOrbitNormSum.Nonzero A := frequencyRow P ((frequencyEquiv P).symm o)

theorem frequencySection_leftInverse (P : PrincipalData A σ η hS) :
    Function.LeftInverse (ProbeOrbitNormSum.orbitMk A) (frequencySection P) := by
  intro o
  change frequencyEquiv P ((frequencyEquiv P).symm o) = o
  simp

def orbitIndexEquiv (P : PrincipalData A σ η hS) :
    MellinSeriesIndex P ≃ ProbePoissonOrbitFormula.Index A where
  toFun i := (i.2.2.2.1, i.2.1, i.2.2.1, frequencyEquiv P (i.1, i.2.2.2.2))
  invFun i := ((frequencyEquiv P).symm i.2.2.2 |>.1,
    i.2.1, i.2.2.1, i.1, (frequencyEquiv P).symm i.2.2.2 |>.2)
  left_inv i := by simp
  right_inv i := by simp

theorem probe_eq_reindexed_sum (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P)
    (ρ : ProbeOrbitNormSum.Orbit A → ProbeOrbitNormSum.Nonzero A)
    (hρ : Function.LeftInverse (ProbeOrbitNormSum.orbitMk A) ρ)
    (X Y Z : {x : ℝ // 0 < x}) :
    principalProbe A σ η hS P X Y Z =
      ∑' i : MellinSeriesIndex P, ProbePoissonOrbitFormula.term A σ η hS P ρ
        X.val Y.val Z.val (orbitIndexEquiv P i) := by
  rw [(probe_eq_orbit_sum P N ρ hρ X Y Z).2]
  exact ((orbitIndexEquiv P).tsum_eq _).symm

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.HeightShear
section






namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin
open TripleMellinRaw
noncomputable section
open MeasureTheory

def heightShear : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) where
  toFun t := ![t 0 + t 2, t 1, t 2]
  invFun t := ![t 0 - t 2, t 1, t 2]
  left_inv t := by ext i; fin_cases i <;> simp
  right_inv t := by ext i; fin_cases i <;> simp
  measurable_toFun := by
    change Measurable (fun t : Fin 3 → ℝ => ![t 0 + t 2, t 1, t 2])
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    all_goals fun_prop
  measurable_invFun := by
    change Measurable (fun t : Fin 3 → ℝ => ![t 0 - t 2, t 1, t 2])
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    all_goals fun_prop

theorem heightShear_preserving : MeasurePreserving heightShear volume volume := by
  let T : Matrix.TransvectionStruct (Fin 3) ℝ := ⟨0, 2, by decide, 1⟩
  convert Real.volume_preserving_transvectionStruct T using 1
  ext t i
  fin_cases i <;> simp [heightShear, T, Matrix.transvection, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem heightShear_line (t : Fin 3 → ℝ) :
    (5 + ((heightShear t) 0 : ℂ) * Complex.I) =
      (4 + (t 0 : ℂ) * Complex.I) + (2 + (t 2 : ℂ) * Complex.I) - 1 := by
  simp only [heightShear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero,
    Complex.ofReal_add]
  ring

theorem integral_heightShear (f : (Fin 3 → ℝ) → ℂ) :
    (∫ t, f (heightShear t)) = ∫ t, f t :=
  heightShear_preserving.integral_comp' f

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.ShearedKernelInversion
section








namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin.TermRace
noncomputable section
open MeasureTheory
open TripleMellinRaw
open scoped NumberField Classical

lemma cpow_positive (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ s = comparisonRealPower x s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)),
    ← Complex.ofReal_log hx.le]
  simp [comparisonRealPower, mul_comm]

lemma power_neg_one (x : ℝ) (hx : 0 < x) :
    comparisonRealPower x (-1) = (x : ℂ)⁻¹ := by
  rw [← cpow_positive x hx, Complex.cpow_neg_one]

lemma power_half (x : ℝ) (hx : 0 < x) :
    comparisonRealPower x (1 / 2) = (Real.sqrt x : ℂ) := by
  rw [← cpow_positive x hx]
  have h := Complex.ofReal_cpow hx.le (1 / 2 : ℝ)
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
  rw [← h, Real.sqrt_eq_rpow]

lemma power_neg_half (x : ℝ) (hx : 0 < x) :
    comparisonRealPower x (-1 / 2) = (Real.sqrt x : ℂ)⁻¹ := by
  rw [show (-1 / 2 : ℂ) = -(1 / 2) by ring]
  simp only [comparisonRealPower, neg_mul, Complex.exp_neg]
  exact congrArg Inv.inv (power_half x hx)

lemma power_balance (X Y Z c n s r u : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hc : 0 < c) (hn : 0 < n)
    (hs : 0 < s) (hr : 0 < r) (hu : 0 < u) (ξ w z : ℂ) :
    (((Real.sqrt X / Y : ℝ) : ℂ) / ((Real.sqrt c : ℂ) * n * (c * n ^ 3))) *
      ((c * n ^ 3 / Z : ℝ) : ℂ) ^ (-(ξ + z - 1)) *
      ((s / Y : ℝ) : ℂ) ^ (-w) *
      ((X * (u * r ^ 6) / (c * n ^ 3) : ℝ) : ℂ) ^ (-z) =
    comparisonRealPower X (1 / 2 - z) * comparisonRealPower Z (ξ + z - 1) *
      comparisonRealPower Y (w - 1) * comparisonRealPower u (-z) *
      comparisonRealPower c (-1 / 2 - ξ) * comparisonRealPower n (-1 - 3 * ξ) *
      comparisonRealPower s (-w) * comparisonRealPower r (-6 * z) := by
  have hq : 0 < c * n ^ 3 := by positivity
  rw [cpow_positive _ (div_pos hq hZ), cpow_positive _ (div_pos hs hY),
    cpow_positive _ (div_pos (mul_pos hX (mul_pos hu (pow_pos hr _))) hq)]
  push_cast
  rw [show (Real.sqrt X : ℂ) / Y / ((Real.sqrt c : ℂ) * n * (c * n ^ 3)) =
      comparisonRealPower X (1 / 2) * comparisonRealPower Y (-1) *
      comparisonRealPower c (-1 / 2) * comparisonRealPower n (-1) *
      comparisonRealPower (c * n ^ 3) (-1) by
    rw [power_half _ hX, power_neg_one _ hY, power_neg_half _ hc,
      power_neg_one _ hn, power_neg_one _ hq]
    push_cast
    ring]
  simp only [comparisonRealPower, ← Complex.exp_add]
  congr 1
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hZ),
    Real.log_div (ne_of_gt hs) (ne_of_gt hY),
    Real.log_div (by positivity : X * (u * r ^ 6) ≠ 0) (ne_of_gt hq),
    Real.log_mul (ne_of_gt hX) (by positivity : u * r ^ 6 ≠ 0),
    Real.log_mul (ne_of_gt hu) (by positivity : r ^ 6 ≠ 0),
    Real.log_mul (ne_of_gt hc) (by positivity : n ^ 3 ≠ 0), Real.log_pow, Real.log_pow]
  push_cast
  ring

lemma integral_three_product (g a b : ℝ → ℂ) :
    (∫ t : Fin 3 → ℝ, g (t 0) * a (t 1) * b (t 2)) =
      (∫ t, g t) * (∫ t, a t) * (∫ t, b t) := by
  have h := integral_fin_nat_prod_volume_eq_prod (n := 3)
    (![g, a, b] : Fin 3 → ℝ → ℂ)
  simpa [Fin.prod_univ_succ, mul_assoc] using h

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

lemma inversions_product (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P) (L S V : ℝ)
    (hL : 0 < L) (hS' : 0 < S) (hV : 0 < V) :
    (thetaReflectionGaussian L : ℂ) * (P.W1 S : ℂ) *
      ProbeSheet.envelope A P.finiteTrace P.additiveMeasure P.domain.measure P.W0 V =
      tripleMellinNormalization * ∫ t : Fin 3 → ℝ,
        (Complex.exp ((5 + (t 0 : ℂ) * Complex.I) ^ 2) *
          (L : ℂ) ^ (-5 - (t 0 : ℂ) * Complex.I)) *
        ((principalMellinWeights A σ η hS P).W1Hat (4 + (t 1 : ℂ) * Complex.I) *
          (S : ℂ) ^ (-4 - (t 1 : ℂ) * Complex.I)) *
        ((principalMellinWeights A σ η hS P).M (2 + (t 2 : ℂ) * Complex.I) *
          (V : ℂ) ^ (-2 - (t 2 : ℂ) * Complex.I)) := by
  rw [(gaussian_inversion L hL).2, (realWeight_inversion P S hS').2,
    (sheet_inversion P N V hV).2]
  rw [integral_three_product
    (fun τ : ℝ => Complex.exp ((5 + (τ : ℂ) * Complex.I) ^ 2) *
      (L : ℂ) ^ (-5 - (τ : ℂ) * Complex.I))
    (fun τ : ℝ => (principalMellinWeights A σ η hS P).W1Hat (4 + (τ : ℂ) * Complex.I) *
      (S : ℂ) ^ (-4 - (τ : ℂ) * Complex.I))
    (fun τ : ℝ => (principalMellinWeights A σ η hS P).M (2 + (τ : ℂ) * Complex.I) *
      (V : ℂ) ^ (-2 - (τ : ℂ) * Complex.I))]
  unfold tripleMellinNormalization
  ring

lemma inversions_sheared (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P) (L S V : ℝ)
    (hL : 0 < L) (hS' : 0 < S) (hV : 0 < V) :
    (thetaReflectionGaussian L : ℂ) * (P.W1 S : ℂ) *
      ProbeSheet.envelope A P.finiteTrace P.additiveMeasure P.domain.measure P.W0 V =
      tripleMellinNormalization * ∫ t : Fin 3 → ℝ,
        (Complex.exp (((4 + (t 0 : ℂ) * Complex.I) +
          (2 + (t 2 : ℂ) * Complex.I) - 1) ^ 2) *
          (L : ℂ) ^ (-((4 + (t 0 : ℂ) * Complex.I) +
            (2 + (t 2 : ℂ) * Complex.I) - 1))) *
        ((principalMellinWeights A σ η hS P).W1Hat (4 + (t 1 : ℂ) * Complex.I) *
          (S : ℂ) ^ (-(4 + (t 1 : ℂ) * Complex.I))) *
        ((principalMellinWeights A σ η hS P).M (2 + (t 2 : ℂ) * Complex.I) *
          (V : ℂ) ^ (-(2 + (t 2 : ℂ) * Complex.I))) := by
  rw [inversions_product P N L S V hL hS' hV]
  rw [← integral_heightShear]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show (-5 - ((heightShear t) 0 : ℂ) * Complex.I) =
      -(5 + ((heightShear t) 0 : ℂ) * Complex.I) by ring, heightShear_line]
  simp only [heightShear, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Fin.reduceFinMk]
  congr 3 <;> simp <;> ring

lemma frequencySection_frequency (P : PrincipalData A σ η hS) (j : FrequencyIndex P) :
    frequencySection P (frequencyEquiv P j) = frequencyRow P j := by
  simp [frequencySection]

lemma term_inversion_race (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P)
    (X Y Z : {x : ℝ // 0 < x}) (i : MellinSeriesIndex P) :
    ProbePoissonOrbitFormula.term A σ η hS P (frequencySection P)
      X.val Y.val Z.val (orbitIndexEquiv P i) =
      tripleMellinNormalization * ∫ t : ℝ × ℝ × ℝ,
        initialTripleMellinSummand P X.val Y.val Z.val i t := by
  let c := A.exteriorNorm i.2.1.val
  let n := A.exteriorNorm i.2.2.1
  let s := A.exteriorNorm i.2.2.2.1
  let r := A.exteriorNorm i.2.2.2.2
  let u := (FiniteTransform.exteriorNorm A.R.toSubring i.1.val.val : ℝ)
  have hc : 0 < c := A.exteriorNorm_pos _
  have hn : 0 < n := A.exteriorNorm_pos _
  have hs : 0 < s := A.exteriorNorm_pos _
  have hr : 0 < r := A.exteriorNorm_pos _
  have hu : 0 < u := by
    have hq := ProbeOrbitNormSum.orbitNorm_pos A (frequencyOrbit P (i.1, i.2.2.2.2))
    rw [frequencyOrbit_norm] at hq
    exact (mul_pos_iff.mp hq).elim (fun h => h.1) (fun h => False.elim (not_lt_of_ge (pow_nonneg hr.le _) h.2))
  let C : ℂ := P.coefficients.gammaTwo i.2.1 *
    P.coefficients.theta (ThetaReflectionData.forwardModulus A P.coefficients i.2.1 i.2.2.1) *
    comparisonPoissonFiniteCoefficient F A P.coefficients i.2.1 i.2.2.1 i.2.2.2.1
      (i.1.val.val * P.coefficients.generator i.2.2.2.2 ^ 6)
  let B : ℂ := ((Real.sqrt X.val / Y.val : ℝ) : ℂ) / ((Real.sqrt c : ℂ) * n * (c * n ^ 3))
  have hq : 0 < c * n ^ 3 := by positivity
  have he := inversions_sheared P N (c * n ^ 3 / Z.val) (s / Y.val)
    (X.val * (u * r ^ 6) / (c * n ^ 3))
    (div_pos hq Z.property) (div_pos hs Y.property)
    (div_pos (mul_pos X.property (mul_pos hu (pow_pos hr _))) hq)
  have ht : ProbePoissonOrbitFormula.term A σ η hS P (frequencySection P)
      X.val Y.val Z.val (orbitIndexEquiv P i) =
      (C * B) * ((thetaReflectionGaussian (c * n ^ 3 / Z.val) : ℂ) *
        (P.W1 (s / Y.val) : ℂ) * ProbeSheet.envelope A P.finiteTrace P.additiveMeasure
          P.domain.measure P.W0 (X.val * (u * r ^ 6) / (c * n ^ 3))) := by
    unfold ProbePoissonOrbitFormula.term ProbePoissonOrbitFormula.orbitRow
    simp only [orbitIndexEquiv, Equiv.coe_fn_mk, frequencySection_frequency]
    rw [show ProbeOrbitNormSum.orbitMk A (frequencyRow P (i.1, i.2.2.2.2)) =
        frequencyOrbit P (i.1, i.2.2.2.2) by rfl, frequencyOrbit_norm]
    unfold ProbePoissonOrbitFormula.arithmeticFactor ProbePoissonOrbitFormula.qA
    dsimp [C, B, c, n, s, r, u, frequencyRow]
    push_cast
    ring
  rw [ht, he]
  rw [mul_left_comm (C * B), ← integral_const_mul]
  congr 1
  rw [← heightEquiv_preserving.integral_comp'
    (initialTripleMellinSummand P X.val Y.val Z.val i)]
  apply integral_congr_ae
  filter_upwards [] with t
  have hb := power_balance X.val Y.val Z.val c n s r u X.property Y.property Z.property
    hc hn hs hr hu (4 + (t 0 : ℂ) * Complex.I)
    (4 + (t 1 : ℂ) * Complex.I) (2 + (t 2 : ℂ) * Complex.I)
  unfold initialTripleMellinSummand tripleMellinWeight weightedSeparatedSummand
    comparisonEulerPoissonSummand
  simp only [initialMellinPoint, heightEquiv_apply]
  change (C * B) * _ = _
  dsimp [C]
  dsimp [c, n, s, r, u] at hb
  have hh := congrArg (fun v : ℂ => v *
    (P.coefficients.gammaTwo i.2.1 * P.coefficients.theta
      (ThetaReflectionData.forwardModulus A P.coefficients i.2.1 i.2.2.1) *
      comparisonPoissonFiniteCoefficient F A P.coefficients i.2.1 i.2.2.1 i.2.2.2.1
        (i.1.val.val * P.coefficients.generator i.2.2.2.2 ^ 6)) *
    Complex.exp (((4 + (t 0 : ℂ) * Complex.I) + (2 + (t 2 : ℂ) * Complex.I) - 1) ^ 2) *
    (principalMellinWeights A σ η hS P).W1Hat (4 + (t 1 : ℂ) * Complex.I) *
    (principalMellinWeights A σ η hS P).M (2 + (t 2 : ℂ) * Complex.I)) hb
  convert hh using 1 <;> dsimp [B, c, n, s, r, u, principalMellinWeights,
    comparisonMellinWeightsFromProbe, ThetaReflectionData.forwardModulus] <;> ring

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin.TermRace

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.TripleMellin.TermEvaluation
section






namespace DedekindZetaZeroFree.NormalizedProbe.TripleMellin
open TripleMellinRaw
noncomputable section
open MeasureTheory
open scoped NumberField Classical
variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

theorem orbit_term_mellin (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P)
    (X Y Z : {x : ℝ // 0 < x}) (i : MellinSeriesIndex P) :
    ProbePoissonOrbitFormula.term A σ η hS P (frequencySection P)
      X.val Y.val Z.val (orbitIndexEquiv P i) =
      tripleMellinNormalization * ∫ t : ℝ × ℝ × ℝ,
        initialTripleMellinSummand P X.val Y.val Z.val i t := by
  exact TermRace.term_inversion_race P N X Y Z i

theorem probe_eq_mellin_integral (P : PrincipalData A σ η hS)
    (N : MellinNormalizationData A σ η hS P) (X Y Z : {x : ℝ // 0 < x}) :
    principalProbe A σ η hS P X Y Z =
      principalTripleMellinIntegral A σ η hS P X.val Y.val Z.val := by
  rw [probe_eq_reindexed_sum P N (frequencySection P)
    (frequencySection_leftInverse P) X Y Z]
  simp_rw [orbit_term_mellin P N X Y Z]
  rw [tsum_mul_left]
  exact (integral_eq_sum P X.val Y.val Z.val X.property Y.property Z.property).symm

end
end DedekindZetaZeroFree.NormalizedProbe.TripleMellin

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.TripleMellinIdentity
section






namespace DedekindZetaZeroFree
namespace NormalizedProbe
noncomputable section
open scoped NumberField Classical
open MeasureTheory

variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) :=
  borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

def poissonLocalEquiv (A : SArithmeticData F) :
    PoissonS.Space F A.Sf ≃+ SLocalProduct F A.Sf :=
  (((NumberField.mixedEmbedding.euclidean.toMixed F).toAddEquiv.trans
    (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toAddEquiv).prodCongr
      (AddEquiv.refl _))

def poissonAdditiveMeasure (A : SArithmeticData F)
    (μ : (v : ↥A.Sf) → @Measure (v.val.adicCompletion F) (borel _)) :
    @Measure (SLocalProduct F A.Sf) (borel _) :=
  Measure.map (poissonLocalEquiv A) (PoissonS.productMeasure F A.Sf μ)

structure MellinNormalizationData (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) where
  finiteMeasure : (v : ↥A.Sf) → @Measure (v.val.adicCompletion F) (borel _)
  finiteHaar : ∀ v, @Measure.IsAddHaarMeasure (v.val.adicCompletion F) _ _
    (borel _) (finiteMeasure v)
  localNormalization : PoissonS.LocalNormalization F A.Sf finiteMeasure
  containsDifferent : PoissonS.ContainsDifferent F A.Sf
  sameAdditiveMeasure : P.additiveMeasure = poissonAdditiveMeasure A finiteMeasure
  sameFiniteTrace : ∀ v, P.finiteTrace v = ResidueTrace.localTraceCharacter v.val

  disintegration : @ProbeSheet.HaarDisintegration F _ _ A
    P.multiplicativeMeasure P.domain.measure

def principalMellinWeights (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) : ComparisonMellinWeights :=
  comparisonMellinWeightsFromProbe F A P.finiteTrace P.additiveMeasure
    P.multiplicativeMeasure P.W0 P.W1

def principalMellinFrequencySum (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (ξ w z : ℂ) : ℂ :=
  ∑' u : {u // u ∈ P.frequencies.reps},
    comparisonRealPower
      (FiniteTransform.exteriorNorm A.R.toSubring u.val.val : ℝ) (-z) *
      principalSeparatedMellinSeries A σ η hS P u ξ w z

def principalTripleMellinKernel (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ) (ξ w z : ℂ) : ℂ :=
  comparisonRealPower X (1 / 2 - z) *
    comparisonRealPower Z (ξ + z - 1) * comparisonRealPower Y (w - 1) *
    Complex.exp ((ξ + z - 1) ^ 2) * (principalMellinWeights A σ η hS P).M z *
    (principalMellinWeights A σ η hS P).W1Hat w *
    principalMellinFrequencySum A σ η hS P ξ w z

def principalTripleMellinHeights (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ) (t : Fin 3 → ℝ) : ℂ :=
  principalTripleMellinKernel A σ η hS P X Y Z
    (4 + (t 0 : ℂ) * Complex.I) (4 + (t 1 : ℂ) * Complex.I)
    (2 + (t 2 : ℂ) * Complex.I)

def tripleMellinNormalization : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ 3

def principalTripleMellinIntegral (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (X Y Z : ℝ) : ℂ :=
  tripleMellinNormalization *
    ∫ t : Fin 3 → ℝ, principalTripleMellinHeights A σ η hS P X Y Z t

def iteratedTripleMellinIntegral (f : (Fin 3 → ℝ) → ℂ)
    (order : Equiv.Perm (Fin 3)) : ℂ :=
  tripleMellinNormalization *
    ∫ t0 : ℝ, ∫ t1 : ℝ, ∫ t2 : ℝ,
      f (fun i => (![t0, t1, t2] : Fin 3 → ℝ) (order.symm i))

def ExactTripleMellin (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) : Prop :=
  ∀ X Y Z : {x : ℝ // 0 < x},
    Integrable (principalTripleMellinHeights A σ η hS P X.val Y.val Z.val) ∧
    principalProbe A σ η hS P X Y Z =
      principalTripleMellinIntegral A σ η hS P X.val Y.val Z.val ∧
    ∀ order : Equiv.Perm (Fin 3),
      principalProbe A σ η hS P X Y Z =
        iteratedTripleMellinIntegral
          (principalTripleMellinHeights A σ η hS P X.val Y.val Z.val) order

theorem probe_exact_triple_mellin (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (N : MellinNormalizationData A σ η hS P) :
    ExactTripleMellin A σ η hS P := by
  intro X Y Z
  let Nraw : TripleMellinRaw.MellinNormalizationData A σ η hS P :=
    { finiteMeasure := N.finiteMeasure
      finiteHaar := N.finiteHaar
      localNormalization := N.localNormalization
      containsDifferent := N.containsDifferent
      sameAdditiveMeasure := N.sameAdditiveMeasure
      sameFiniteTrace := N.sameFiniteTrace
      disintegration := N.disintegration }
  have he : principalProbe A σ η hS P X Y Z =
      principalTripleMellinIntegral A σ η hS P X.val Y.val Z.val :=
    TripleMellin.probe_eq_mellin_integral P Nraw X Y Z
  refine ⟨TripleMellin.heights_integrable P X.val Y.val Z.val
    X.property Y.property Z.property, he, ?_⟩
  intro order
  exact he.trans (TripleMellin.integral_eq_every_order P X.val Y.val Z.val
    X.property Y.property Z.property order)

theorem ExactTripleMellin.initial_order (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (P : PrincipalData A σ η hS) (h : ExactTripleMellin A σ η hS P)
    (X Y Z : {x : ℝ // 0 < x}) :
    principalProbe A σ η hS P X Y Z =
      tripleMellinNormalization * ∫ τξ : ℝ, ∫ τw : ℝ, ∫ τz : ℝ,
        principalTripleMellinKernel A σ η hS P X.val Y.val Z.val
          (4 + (τξ : ℂ) * Complex.I) (4 + (τw : ℂ) * Complex.I)
          (2 + (τz : ℂ) * Complex.I) := by
  simpa [iteratedTripleMellinIntegral, principalTripleMellinHeights] using
    (h X Y Z).2.2 (Equiv.refl (Fin 3))

end
end NormalizedProbe
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.TraceHaarCoordinates
section







set_option synthInstance.maxHeartbeats 160000

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PrincipalProbeConstruction
variable {F : Type} [Field F] [NumberField F]
local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

theorem exists_domain_with_disintegration (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (C : A.GeneralArithmeticContext σ η hS) :
    ∃ (Q : NormalizedProbe.DomainData A)
      (ν : @Measure (SLocalProduct F A.Sf)ˣ
        (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _))),
      @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
        (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν ∧
      @ProbeSheet.HaarDisintegration F _ _ A ν Q.measure := by
  letI : CompactSpace (A.G1 ⧸ A.Gamma1) := C.normOne_compact
  letI : DiscreteTopology A.Gamma1 := A.discreteTopology_Gamma1
  obtain ⟨n, V, hV, hc⟩ := exists_finite_relativelyCompact_quotient_slices A.Gamma1
  obtain ⟨D, hD, hDc, hDf⟩ :=
    exists_measurable_relativelyCompact_exact_transversal_of_finite_slices A.G1
      A.Gamma1 n V (fun i => (hV i).1) (fun i => (hV i).2.1)
      (fun i => (hV i).2.2) hc
  letI : BorelSpace (SLocalProduct F A.Sf)ˣ := by
    constructor
    unfold Units.instMeasurableSpace
    have he : Topology.IsEmbedding (Units.val : (SLocalProduct F A.Sf)ˣ → SLocalProduct F A.Sf) := by
      let e := Homeomorph.prodUnits (α := InfiniteAdeleRing F) (β := (v : A.Sf) → v.val.adicCompletion F)
      have h1 := (Topology.IsEmbedding.piMap (fun w : InfinitePlace F =>
        Units.isEmbedding_val₀ (G₀ := w.Completion))).comp
        (ContinuousMulEquiv.piUnits (M := fun w : InfinitePlace F => w.Completion)).isEmbedding
      have h2 := (Topology.IsEmbedding.piMap (fun v : A.Sf =>
        Units.isEmbedding_val₀ (G₀ := v.val.adicCompletion F))).comp
        (ContinuousMulEquiv.piUnits (M := fun v : A.Sf => v.val.adicCompletion F)).isEmbedding
      exact (h1.prodMap h2).comp e.isEmbedding
    change MeasurableSpace.comap (Units.val : (SLocalProduct F A.Sf)ˣ → SLocalProduct F A.Sf)
      (borel (SLocalProduct F A.Sf)) = borel (SLocalProduct F A.Sf)ˣ
    rw [← borel_comap, ← he.isInducing.eq_induced]
  let ν : Measure (SLocalProduct F A.Sf)ˣ := Measure.haar
  have hν : ν.IsHaarMeasure := inferInstance
  obtain ⟨dt, hdt, hdis⟩ := probe_sheet_norm_one_haar_exists F A ν hν
  exact ⟨⟨D, hD, hDc, hDf, dt, hdt⟩, ν, hν, hdis⟩

 def freeReps (A : SArithmeticData F) : Detector.FrequencyRepresentatives F A.Sf := by
  let H := Detector.frequencyGamma F (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
  let P (q : Fˣ ⧸ H) := ∃ x : Fˣ, Detector.sixthPowerFreeFrequency F A.Sf x ∧ QuotientGroup.mk x = q
  have h1 : Detector.sixthPowerFreeFrequency F A.Sf 1 := by
    refine ⟨one_mem _, fun v hv => ⟨0, ?_⟩⟩
    simp
  let pick (q : Fˣ ⧸ H) : Fˣ := if q = 1 then 1 else if h : P q then h.choose else 1
  have hpick (q : Fˣ ⧸ H) (hq : P q) :
      Detector.sixthPowerFreeFrequency F A.Sf (pick q) ∧ QuotientGroup.mk (pick q) = q := by
    by_cases he : q = 1
    · subst q; simpa [pick] using h1
    · simpa [pick, he, hq] using hq.choose_spec
  refine ⟨{u | ∃ q, P q ∧ pick q = u}, ?_, ?_, ?_⟩
  · exact ⟨1, ⟨1, h1, by simp⟩, by simp [pick]⟩
  · rintro u ⟨q, hq, rfl⟩
    exact (hpick q hq).1
  · intro x hx
    let q : Fˣ ⧸ H := QuotientGroup.mk x
    have hq : P q := ⟨x, hx, rfl⟩
    refine ⟨⟨pick q, ⟨q, hq, rfl⟩⟩, ?_, ?_⟩
    · change x / pick q ∈ H
      apply (QuotientGroup.eq_one_iff _).mp
      simp only [QuotientGroup.mk_div, (hpick q hq).2]
      exact div_self' q
    · rintro ⟨u, q', hq', rfl⟩ hu
      apply Subtype.ext
      have he : q = q' := by
        have ht := (QuotientGroup.eq_one_iff _).mpr hu
        change QuotientGroup.mk (x / pick q') = 1 at ht
        rw [QuotientGroup.mk_div, (hpick q' hq').2] at ht
        exact (div_eq_one.mp ht)
      exact congrArg pick he.symm

 def rowOf (A : SArithmeticData F) (u : Fˣ)
    (hu : (u : F) ∈ A.R) : ThetaReflectionData.Row A :=
  ⟨⟨(u : F), hu⟩, by intro h; exact u.ne_zero (congrArg Subtype.val h)⟩
 theorem rowOf_unit (A : SArithmeticData F) (u : Fˣ) (hu : (u : F) ∈ A.R) :
    ThetaReflectionData.rowUnit A (rowOf A u hu) = u := by
  apply Units.ext; rfl

 def unitReps (A : SArithmeticData F) : ThetaBranch.UnitRepresentatives A :=
  ⟨fun q => Quotient.out q, fun q => Quotient.out_eq q⟩

private theorem presentation (A : SArithmeticData F) (G : ThetaBranch.AllowedRecipe A)
    (U : Detector.FrequencyRepresentatives F A.Sf) (h : ThetaReflectionData.Row A)
    [IsPrincipalIdealRing A.R] :
    ∃! x : U.carrier × A.Exterior,
      ∃ γ : A.U, ThetaReflectionData.rowUnit A h = x.1.val * G.generator x.2 ^ 6 * γ.val ^ 6 := by
  let hu := ThetaReflectionData.rowUnit A h
  have hint : (hu : F) ∈ A.R := h.val.property
  obtain ⟨p, hp, huniq⟩ := Detector.frequency_unique_presentation F A.Sf A.Sf.finite_toSet U hu hint
  let I := A.exteriorIdealEquiv.symm p.2
  have hI : A.extendIdeal I = p.2.val := by
    rw [← A.exteriorIdealEquiv_apply, Equiv.apply_symm_apply]
  have convert (q : U.carrier × {J : Ideal A.R // J ≠ ⊥})
      (hq : ∃ r : A.R, r ≠ 0 ∧ Ideal.span {r} = q.2.val ∧
        ∃ rF : Fˣ, (rF : F) = (r : F) ∧
        Detector.frequencyEquivalent F A.Sf hu (q.1.val * rF ^ 6)) :
      ∃ γ : A.U, hu = q.1.val * G.generator (A.exteriorIdealEquiv.symm q.2) ^ 6 * γ.val ^ 6 := by
    obtain ⟨r, hr0, hrJ, rF, hrF, a, haS, ha⟩ := hq
    obtain ⟨s, hs, hsF⟩ := G.generates (A.exteriorIdealEquiv.symm q.2)
    have hsJ : Ideal.span {s} = q.2.val := by
      rw [hs.2, ← A.exteriorIdealEquiv_apply, Equiv.apply_symm_apply]
    obtain ⟨b, hb⟩ := Ideal.span_singleton_eq_span_singleton.mp (hsJ.trans hrJ.symm)
    let bU := A.unitEquiv.symm b
    have hrU : rF = G.generator (A.exteriorIdealEquiv.symm q.2) * bU.val := by
      apply Units.ext
      have hh := congrArg (fun z : A.R => (z : F)) hb
      change (s : F) * (bU.val : F) = (r : F) at hh
      rw [Units.val_mul, hsF, hrF]
      exact hh.symm
    refine ⟨⟨a, haS⟩ * bU, ?_⟩
    have he : hu = q.1.val * rF ^ 6 * a ^ 6 := by
      change a ^ 6 = hu / (q.1.val * rF ^ 6) at ha
      rw [ha]
      simp only [div_eq_mul_inv]
      calc
        hu = hu * ((q.1.val * rF ^ 6) * (q.1.val * rF ^ 6)⁻¹) := by simp
        _ = _ := by ac_rfl
    change hu = q.1.val * G.generator (A.exteriorIdealEquiv.symm q.2) ^ 6 * (a * bU.val) ^ 6
    rw [he, hrU, mul_pow, mul_pow]
    simp only [← mul_assoc]
    exact mul_right_comm _ _ _
  refine ⟨(p.1, I), convert p hp, ?_⟩
  intro x hx
  have hx' : ∃ r : A.R, r ≠ 0 ∧ Ideal.span {r} = (A.exteriorIdealEquiv x.2).val ∧
      ∃ rF : Fˣ, (rF : F) = (r : F) ∧
      Detector.frequencyEquivalent F A.Sf hu (x.1.val * rF ^ 6) := by
    obtain ⟨γ, hγ⟩ := hx
    obtain ⟨r, hr, hrF⟩ := G.generates x.2
    refine ⟨r, hr.1, ?_, G.generator x.2, hrF, γ.val, γ.property, ?_⟩
    · rw [hr.2, A.exteriorIdealEquiv_apply]
    · change γ.val ^ 6 = hu / (x.1.val * G.generator x.2 ^ 6)
      dsimp [hu]
      rw [hγ]
      exact (mul_div_cancel_left _ _).symm
  have he := huniq (x.1, A.exteriorIdealEquiv x.2) hx'
  have hfst := congrArg Prod.fst he
  have hsnd := congrArg Prod.snd he
  refine Prod.ext (by exact hfst) ?_
  apply A.exteriorIdealEquiv.injective
  simpa [I] using hsnd
 def rowRepsEquiv (A : SArithmeticData F) (U : Detector.FrequencyRepresentatives F A.Sf) :
    {h : ThetaReflectionData.Row A // ThetaReflectionData.rowUnit A h ∈ U.carrier} ≃ U.carrier where
  toFun h := ⟨ThetaReflectionData.rowUnit A h.val, h.property⟩
  invFun u := ⟨rowOf A u.val (U.power_free u.val u.property).1, by
    rw [rowOf_unit]; exact u.property⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv u := by apply Subtype.ext; exact rowOf_unit _ _ _

set_option maxHeartbeats 800000 in

theorem exists_frequency_representatives (A : SArithmeticData F)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (C : A.GeneralArithmeticContext σ η hS)
    (G : ThetaBranch.AllowedRecipe A) (hG : G.B = C.correction.B) :
    ∃ U : ThetaBranch.UnitRepresentatives A,
      Nonempty (NormalizedProbe.FrequencyRepresentatives A G U) := by
  letI := C.principal
  let U := freeReps A
  let V := unitReps A
  refine ⟨V, ⟨{
    reps := {h | ThetaReflectionData.rowUnit A h ∈ U.carrier}
    containsOne := ?_
    sixthFree := ?_
    unitClasses := ?_
    factorization := ?_ }⟩⟩
  · change ThetaReflectionData.rowUnit A ⟨1, one_ne_zero⟩ ∈ U.carrier
    have he : ThetaReflectionData.rowUnit A ⟨1, one_ne_zero⟩ = 1 := by
      apply Units.ext; rfl
    rw [he]; exact U.one_mem
  · intro u hu p
    obtain ⟨e, he⟩ := (U.power_free _ hu).2 p.val p.property
    have ho : ThetaBranch.order p.val (ThetaReflectionData.rowUnit A u) = e.val := by
      rw [ThetaBranch.order, he, WithZero.log_exp, neg_neg]
    rw [ho]
    exact ⟨by omega, by exact_mod_cast e.isLt⟩
  · intro ε
    let u := V.representative ε
    have hf : Detector.sixthPowerFreeFrequency F A.Sf u.val := by
      refine ⟨(A.unitEquiv u).val.property, fun p hp => ⟨0, ?_⟩⟩
      change p.valuation F (u.val : F) = 1
      exact u.property p hp
    obtain ⟨v, hv, hvuniq⟩ := U.represents u.val hf
    obtain ⟨γ, hγ, he⟩ := hv
    refine ⟨rowOf A v.val (U.power_free v.val v.property).1, ?_, ⟨γ, hγ⟩⁻¹, ?_⟩
    · change ThetaReflectionData.rowUnit A (rowOf A v.val _) ∈ U.carrier
      rw [rowOf_unit]; exact v.property
    · rw [rowOf_unit]
      change v.val = u.val * (γ⁻¹) ^ 6
      change γ ^ 6 = u.val / v.val at he
      rw [inv_pow, he]
      simp
  · intro h
    let e := (rowRepsEquiv A U).prodCongr (Equiv.refl A.Exterior)
    obtain ⟨x, hx, huniq⟩ := presentation A G U h
    refine ⟨e.symm x, ?_, ?_⟩
    · change ∃ γ : A.U, ThetaReflectionData.rowUnit A h = (e (e.symm x)).1.val *
        G.generator (e (e.symm x)).2 ^ 6 * γ.val ^ 6
      rw [e.apply_symm_apply]
      exact hx
    · intro y hy
      have hy' : ∃ γ : A.U, ThetaReflectionData.rowUnit A h = (e y).1.val *
          G.generator (e y).2 ^ 6 * γ.val ^ 6 := hy
      have he : e y = x := huniq (e y) hy'
      exact e.injective (he.trans (e.apply_symm_apply x).symm)

set_option backward.isDefEq.respectTransparency false in

theorem canonical_trace_compatible (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) :
    ProbeAdditive.TraceCompatible F A.Sf
      (fun v => ResidueTrace.localTraceCharacter v.val) := by
  have harch (x : InfiniteAdeleRing F) :
      ProbeAdditive.archPhase F x = ∏ w, (archTraceCharacter w (x w) : ℂ) := by
    simp only [archTraceCharacter_of_isComplex _ (A.complex_place _), Circle.coe_exp,
      InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
    rw [ProbeAdditive.archPhase, ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat]
    apply Finset.sum_congr rfl
    intro w hw
    ring
  intro r
  have hr := congrArg (fun z : Circle => (z : ℂ)) (A.eS_integer hS r)
  change Circle.coeHom ((∏ w, archTraceCharacter w
    ((sLocalDiagonal F A.Sf (r : F)).1 w)) *
    ∏ v : ↥A.Sf, ResidueTrace.localTraceCharacter v.val
      ((sLocalDiagonal F A.Sf (r : F)).2 v)) = 1 at hr
  rw [map_mul, map_prod, map_prod] at hr
  simpa only [ProbeAdditive.phase, harch, sIntegerDiagonal_apply, Circle.coeHom_apply] using hr

theorem canonical_trace_contract (A : SArithmeticData F)
    (hS : A.ContainsTraceBadPlaces) :
    (∀ v : ↥A.Sf, Continuous (ResidueTrace.localTraceCharacter v.val)) ∧
    ProbeAdditive.TraceCompatible F A.Sf (fun v => ResidueTrace.localTraceCharacter v.val) ∧
    PoissonS.TraceConductor F A.Sf (fun v => ResidueTrace.localTraceCharacter v.val) := by
  refine ⟨fun v => ResidueTrace.continuous_localTraceCharacter v.val,
    canonical_trace_compatible A hS, ?_⟩
  exact canonical_trace_conductor A

theorem exists_trace_normalized_haar (A : SArithmeticData F) :
    ∃ μ : (v : ↥A.Sf) → @Measure (v.val.adicCompletion F) (borel _),
      (∀ v, @Measure.IsAddHaarMeasure (v.val.adicCompletion F) _ _ (borel _) (μ v)) ∧
      PoissonS.LocalNormalization F A.Sf μ ∧
      @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _)
        (NormalizedProbe.poissonAdditiveMeasure A μ) := by
  letI (v : ↥A.Sf) : MeasurableSpace (v.val.adicCompletion F) := borel _
  letI (v : ↥A.Sf) : BorelSpace (v.val.adicCompletion F) := ⟨rfl⟩
  letI (v : ↥A.Sf) : LocallyCompactSpace (v.val.adicCompletion F) :=
    (PoissonS.finite_components_locallyCompact F A.Sf).1 v
  let μ₀ (v : ↥A.Sf) : Measure (v.val.adicCompletion F) := Measure.addHaar
  have hp (v : ↥A.Sf) : 0 < μ₀ v {x | ‖x‖ ≤ (1 : ℝ)} := by
    apply IsOpen.measure_pos
    · simpa [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : v.val.adicCompletion F) one_ne_zero
    · exact ⟨0, by simp⟩
  have hf (v : ↥A.Sf) : μ₀ v {x | ‖x‖ ≤ (1 : ℝ)} ≠ ⊤ := by
    have hc : IsCompact {x : v.val.adicCompletion F | ‖x‖ ≤ (1 : ℝ)} := by
      simpa [Metric.closedBall, dist_zero_right] using
        isCompact_closedBall (0 : v.val.adicCompletion F) (1 : ℝ)
    exact hc.measure_lt_top.ne
  let μ (v : ↥A.Sf) : Measure (v.val.adicCompletion F) :=
    (ENNReal.ofReal (PoissonS.integerVolume F v.val) / μ₀ v {x | ‖x‖ ≤ (1 : ℝ)}) • μ₀ v
  have hμ (v : ↥A.Sf) : (μ v).IsAddHaarMeasure := by
    apply Measure.IsAddHaarMeasure.smul (μ₀ v)
    · exact ENNReal.div_ne_zero.mpr
        ⟨(ENNReal.ofReal_pos.mpr (PoissonS.integerVolume_pos F v.val)).ne', hf v⟩
    · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (hp v).ne'
  letI := hμ
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro v
    change (ENNReal.ofReal (PoissonS.integerVolume F v.val) /
      μ₀ v {x | ‖x‖ ≤ (1 : ℝ)}) * μ₀ v {x | ‖x‖ ≤ (1 : ℝ)} = _
    exact ENNReal.div_mul_cancel (hp v).ne' (hf v)
  · haveI : (PoissonArch.traceMeasure F).IsAddHaarMeasure :=
      Measure.IsAddHaarMeasure.smul volume
        (ENNReal.ofReal_pos.mpr (PoissonArch.haarScalar_pos F)).ne' ENNReal.ofReal_ne_top
    haveI : (PoissonS.productMeasure F A.Sf μ).IsAddHaarMeasure := by
      unfold PoissonS.productMeasure
      exact Measure.prod.instIsAddHaarMeasure _ _
    letI : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩
    apply AddEquiv.isAddHaarMeasure_map
    · exact (PoissonArch.infiniteAdeleToSpace F).symm.continuous.prodMap continuous_id
    · exact (PoissonArch.infiniteAdeleToSpace F).continuous.prodMap continuous_id

theorem poisson_measure_coordinate_coherence (A : SArithmeticData F)
    (μ : (v : ↥A.Sf) → @Measure (v.val.adicCompletion F) (borel _)) :
    NormalizedProbe.poissonAdditiveMeasure A μ =
      Measure.map (PoissonS.localProductToSpace F A.Sf).symm
        (PoissonS.productMeasure F A.Sf μ) := by
  rfl

end DedekindZetaZeroFree.PrincipalProbeConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.NormalizedPrincipalProbeExistence
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PrincipalProbeConstruction
variable {F : Type} [Field F] [NumberField F]

theorem exists_shared_principal_probe (A : SArithmeticData F) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (C : A.GeneralArithmeticContext σ η hS) (hη : η.IsPrincipal)
    (principalIdele : C.correction.η_id = 1)
    (containsDifferent : PoissonS.ContainsDifferent F A.Sf) :
    ∃ P : NormalizedProbe.PrincipalData A σ η hS,
      P.correction = C.correction ∧
      ArithmeticBinding A σ η hS C P.allowed P.coefficients ∧
      ∃ N : NormalizedProbe.MellinNormalizationData A σ η hS P,
        ∃ R : PoissonNormalizedRow.Normalization A σ η hS P,
          R.localMeasure = N.finiteMeasure := by
  obtain ⟨G, D, B⟩ := exists_arithmetic_binding A σ η hS C hη principalIdele
  obtain ⟨Q, ν, hν, hdis⟩ := exists_domain_with_disintegration A σ η hS C
  obtain ⟨U, ⟨frequencies⟩⟩ := exists_frequency_representatives A σ η hS C G B.sameComplement
  obtain ⟨μ, hμ, hlocal, hprod⟩ := exists_trace_normalized_haar A
  obtain ⟨hcontinuous, htrace, hconductor⟩ := canonical_trace_contract A hS
  obtain ⟨W1, W0, hannular, hcompact, hunits, hnonzero, hzero, hmellin, hW1⟩ :=
    probe_fixed_weight_construction F A (fun v => ResidueTrace.localTraceCharacter v.val)
      hcontinuous htrace (NormalizedProbe.poissonAdditiveMeasure A μ) ν hprod hν
  let P : NormalizedProbe.PrincipalData A σ η hS := {
    principal := hη
    correction := C.correction
    principalIdele := principalIdele
    coefficients := D
    allowed := G
    sameComplement := B.sameComplement
    sameGenerator := B.sameGenerator
    exteriorCharacters := B.exteriorCharacters
    theta_principal := B.theta
    gammaTwo_recipe := B.gammaTwo
    sixthUnitCharacters := B.sixthUnits
    unitReps := U
    frequencies := frequencies
    domain := Q
    finiteTrace := fun v => ResidueTrace.localTraceCharacter v.val
    continuousTrace := hcontinuous
    traceCompatible := htrace
    sameTrace := B.sameTrace
    additiveMeasure := NormalizedProbe.poissonAdditiveMeasure A μ
    additiveHaar := hprod
    multiplicativeMeasure := ν
    multiplicativeHaar := hν
    W0 := W0
    W1 := W1
    annular := hannular
    compactSupport := hcompact
    supportUnits := hunits
    nonzero := hnonzero
    zeroFrequency := hzero
    nonzeroMellin := hmellin }
  refine ⟨P, rfl, B, ?_⟩
  refine ⟨{
    finiteMeasure := μ
    finiteHaar := hμ
    localNormalization := hlocal
    containsDifferent := containsDifferent
    sameAdditiveMeasure := rfl
    sameFiniteTrace := fun _ => rfl
    disintegration := hdis }, ?_⟩
  refine ⟨{
    localMeasure := μ
    localHaar := hμ
    localNormalization := hlocal
    traceConductor := hconductor
    containsDifferent := containsDifferent
    sameMeasure := poisson_measure_coordinate_coherence A μ }, rfl⟩

end DedekindZetaZeroFree.PrincipalProbeConstruction

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.EquivariantSections.CompactTestDescent
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactEquivariantDescent

open KPContCotangentActualOverlap KPContCotangentActualGenuineTwistIsotropy
open KPContActualCotangentCountableShrinking KPContCotangentOverlapRationalBranches
open KPContActualCotangentChartRestriction KPContActualSectorChartEquivariantInputs
open KPContActualSectorSmoothTestModules KPContActualCotangentMeasurableFamilies
open KPContCotangentRealOrthogonalComplexification

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem mem_omega_iff (C : ShrunkChart F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F) :
    x ∈ omega C ↔ baseReindex (F := F) x ∈ chart C := by
  simp only [KPContActualSectorChartEquivariantInputs.chart,
    KPContCotangentOverlapRationalBranches.omega,
    KPContActualSectorChartEquivariantInputs.toActual, Set.mem_preimage,
    LinearIsometryEquiv.symm_apply_apply]

private theorem continuous_labeledA_self :
    Continuous (labeledA (placeEquiv F ζ hζ) :
      KPContCotangentActualOverlap.M F → KPCuspGenuineMonodromy.SymmetricSpace F) := by
  apply continuous_pi
  intro k
  exact (continuous_apply (placeEquiv F ζ hζ |>.symm k)).comp
    (CotangentLogCoframe.A (d F)).continuous

private theorem continuous_proj_self (C : ShrunkChart F ζ hζ U R P H) :
    Continuous (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H C.component)) := by
  show Continuous (Quotient.mk _)
  exact continuous_quotient_mk'

private theorem continuous_componentMap_self (C : ShrunkChart F ζ hζ U R P H) :
    Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative C.component)) := by
  have hh := (H.atlas U).components.continuous.comp (continuous_sigmaMk (i := C.component))
  simpa only [Function.comp_def, (H.atlas U).components_formula] using hh

private theorem continuous_q (C : ShrunkChart F ζ hζ U R P H) :
    Continuous (KPContCotangentOverlapRationalBranches.q C) :=
  (continuous_componentMap_self C).comp ((continuous_proj_self C).comp continuous_labeledA_self)

private theorem isotropyArrow_phase (C : ShrunkChart F ζ hζ U R P H) (γ : Gamma C)
    (x : KPContCotangentActualOverlap.M F) :
    (isotropyArrow C γ).phase x =
      (KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) := by
  simp [KPContCotangentActualOverlap.Arrow.phase, isotropyArrow, isotropyChart]

private theorem scalarCocycle_apply (C : ShrunkChart F ζ hζ U R P H) (γ : Gamma C)
    (x : EuclideanSpace ℝ (Fin (3 * d F))) (v : EuclideanSpace ℂ (Fin 1)) :
    (scalarCocycle C γ x) v =
      scalarReindex ((KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) *
        (scalarReindex.symm v)) := by
  simp [scalarCocycle, scalarPhase]

private theorem action_eq (C : ShrunkChart F ζ hζ U R P H) (γ : Gamma C) (x : KPContCotangentActualOverlap.M F) :
    action C γ (baseReindex (F := F) x) =
      baseReindex (F := F) ((isotropyArrow C γ).psi x) := by
  simp [KPContActualSectorChartEquivariantInputs.action,
    LinearIsometryEquiv.symm_apply_apply]

private theorem scalarData_act (C : ShrunkChart F ζ hζ U R P H) :
    (scalarData C).act = action C := rfl

private theorem scalarData_cocycle (C : ShrunkChart F ζ hζ U R P H) :
    (scalarData C).cocycle = scalarCocycle C := rfl

private theorem cotangentData_act (C : ShrunkChart F ζ hζ U R P H) :
    (cotangentData C).act = action C := rfl

private theorem cotangentData_cocycle (C : ShrunkChart F ζ hζ U R P H) :
    (cotangentData C).cocycle = cotangentCocycle C := rfl

private theorem T_apply' {i : Fin (H.atlas U).componentCount}
    {a b : LiftedChart (F := F) (ζ := ζ) (hζ := hζ) (U := U) (R := R) (P := P) (H := H) i}
    (ψ : Arrow a b) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ ψ.domain) (v : E F) :
    T ψ x hx v = ψ.phase x •
      operatorComplexification (Fin (d F) × Fin 3) (Q ψ x) v := by
  have hQ : operatorComplexification (Fin (d F) × Fin 3) (Q ψ x) v =
      orthogonalComplexification (Fin (d F) × Fin 3) (q ψ x hx) v := by
    rw [← q_toContinuousLinearMap ψ x hx,
      ← orthogonalComplexification_toContinuousLinearMap]
    rfl
  rw [T_apply, ← hQ]

theorem scalar (C : ShrunkChart F ζ hζ U R P H)
    (h : EuclideanSpace ℝ (Fin (3 * d F)) → EuclideanSpace ℂ (Fin 1))
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) h (chart C))
    (hcompact : HasCompactSupport h)
    (hsupport : tsupport h ⊆ chart C)
    (hequiv : ∀ (γ : Gamma C) (x : EuclideanSpace ℝ (Fin (3 * d F))),
      x ∈ chart C → h ((scalarData C).act γ x) = (scalarData C).cocycle γ x (h x)) :
    ∃ f : localScalarTests C,
      ∀ x : omega C, scalarReindex (f.val x) = h (baseReindex x.val) := by
  let f : omega C → ℂ := fun x => scalarReindex.symm (h (baseReindex x.val))
  have hKcompact : IsCompact ((baseReindex (F := F)).symm '' tsupport h) :=
    hcompact.isCompact.image (baseReindex (F := F)).symm.continuous
  have hSK : {x : KPContCotangentActualOverlap.M F | ∃ hx : x ∈ omega C, f ⟨x, hx⟩ ≠ 0} ⊆
      (baseReindex (F := F)).symm '' tsupport h := by
    rintro x ⟨hx, hne⟩
    refine ⟨baseReindex (F := F) x, ?_, ?_⟩
    · by_contra hmem
      have hz : h (baseReindex (F := F) x) = 0 := by
        by_contra hc
        exact hmem (subset_tsupport h hc)
      exact hne (by simp [f, hz])
    · rw [LinearIsometryEquiv.symm_apply_apply]
  have hsub : localSupport C f ⊆
      KPContCotangentOverlapRationalBranches.q C '' ((baseReindex (F := F)).symm '' tsupport h) := by
    rw [localSupport]
    calc closure (KPContCotangentOverlapRationalBranches.q C ''
            {x : KPContCotangentActualOverlap.M F | ∃ hx : x ∈ omega C, f ⟨x, hx⟩ ≠ 0})
        ⊆ closure (KPContCotangentOverlapRationalBranches.q C ''
            ((baseReindex (F := F)).symm '' tsupport h)) :=
          closure_mono (Set.image_mono hSK)
      _ = KPContCotangentOverlapRationalBranches.q C ''
            ((baseReindex (F := F)).symm '' tsupport h) :=
          (hKcompact.image (continuous_q C)).isClosed.closure_eq
  have himage : KPContCotangentOverlapRationalBranches.q C ''
      ((baseReindex (F := F)).symm '' tsupport h) ⊆ C.baseDomain := by
    rintro z ⟨x, ⟨y, hy, hyx⟩, hqz⟩
    rw [← hqz, ← hyx]
    have hyc : baseReindex (F := F) ((baseReindex (F := F)).symm y) ∈ chart C := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hsupport hy
    have hxω : (baseReindex (F := F)).symm y ∈ omega C := (mem_omega_iff C _).mpr hyc
    rw [show KPContCotangentOverlapRationalBranches.q C ((baseReindex (F := F)).symm y) =
      C.toBase ⟨labeledA (placeEquiv F ζ hζ) ((baseReindex (F := F)).symm y), hxω⟩ from rfl]
    exact Set.mem_range_self _
  have hfmem : f ∈ localScalarTests C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun y => scalarReindex.symm (h (baseReindex y)), ?_, fun x => rfl⟩
      have hL : ContDiff ℝ (⊤ : ℕ∞)
          (fun v : EuclideanSpace ℂ (Fin 1) => scalarReindex.symm v) :=
        (LinearIsometryEquiv.contDiff scalarReindex.symm).restrict_scalars ℝ
      exact hL.contDiffOn.comp
        (hsmooth.comp ((baseReindex (F := F)).contDiff.contDiffOn)
          (fun x hx => (mem_omega_iff C x).mp hx))
        (Set.mapsTo_univ _ _)
    · intro γ x hx
      have hX : baseReindex (F := F) x ∈ chart C := (mem_omega_iff C x).mp hx
      have he' : h (baseReindex (F := F) ((isotropyArrow C γ).psi x)) =
          scalarCocycle C γ (baseReindex (F := F) x) (h (baseReindex (F := F) x)) := by
        have h1 := hequiv γ (baseReindex (F := F) x) hX
        rw [scalarData_act, scalarData_cocycle, action_eq C γ x] at h1
        exact h1
      show f ⟨(isotropyArrow C γ).psi x, isotropy_mem C γ x hx⟩ =
        (isotropyArrow C γ).phase x * f ⟨x, hx⟩
      rw [isotropyArrow_phase C γ x]
      show scalarReindex.symm (h (baseReindex (F := F) ((isotropyArrow C γ).psi x))) =
        (KPCuspGenuineMonodromy.chi F ζ hζ γ.val.2 : ℂ) *
          scalarReindex.symm (h (baseReindex (F := F) x))
      rw [he', scalarCocycle_apply, LinearIsometryEquiv.symm_apply_apply]
    · exact IsCompact.of_isClosed_subset (hKcompact.image (continuous_q C))
        isClosed_closure hsub
    · exact hsub.trans himage
  exact ⟨⟨f, hfmem⟩, fun x => by
    show scalarReindex (scalarReindex.symm (h (baseReindex x.val))) = h (baseReindex x.val)
    rw [LinearIsometryEquiv.apply_symm_apply]⟩

theorem cotangent (C : ShrunkChart F ζ hζ U R P H)
    (h : EuclideanSpace ℝ (Fin (3 * d F)) →
      EuclideanSpace ℂ (Fin (3 * d F)))
    (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) h (chart C))
    (hcompact : HasCompactSupport h)
    (hsupport : tsupport h ⊆ chart C)
    (hequiv : ∀ (γ : Gamma C) (x : EuclideanSpace ℝ (Fin (3 * d F))),
      x ∈ chart C → h ((cotangentData C).act γ x) = (cotangentData C).cocycle γ x (h x)) :
    ∃ f : localCotangentTests C,
      ∀ x : omega C, coefficientReindex (f.val x) = h (baseReindex x.val) := by
  let f : omega C → E F := fun x => coefficientReindex.symm (h (baseReindex x.val))
  have hKcompact : IsCompact ((baseReindex (F := F)).symm '' tsupport h) :=
    hcompact.isCompact.image (baseReindex (F := F)).symm.continuous
  have hSK : {x : KPContCotangentActualOverlap.M F | ∃ hx : x ∈ omega C, f ⟨x, hx⟩ ≠ 0} ⊆
      (baseReindex (F := F)).symm '' tsupport h := by
    rintro x ⟨hx, hne⟩
    refine ⟨baseReindex (F := F) x, ?_, ?_⟩
    · by_contra hmem
      have hz : h (baseReindex (F := F) x) = 0 := by
        by_contra hc
        exact hmem (subset_tsupport h hc)
      exact hne (by simp [f, hz])
    · rw [LinearIsometryEquiv.symm_apply_apply]
  have hsub : localSupport C f ⊆
      KPContCotangentOverlapRationalBranches.q C '' ((baseReindex (F := F)).symm '' tsupport h) := by
    rw [localSupport]
    calc closure (KPContCotangentOverlapRationalBranches.q C ''
            {x : KPContCotangentActualOverlap.M F | ∃ hx : x ∈ omega C, f ⟨x, hx⟩ ≠ 0})
        ⊆ closure (KPContCotangentOverlapRationalBranches.q C ''
            ((baseReindex (F := F)).symm '' tsupport h)) :=
          closure_mono (Set.image_mono hSK)
      _ = KPContCotangentOverlapRationalBranches.q C ''
            ((baseReindex (F := F)).symm '' tsupport h) :=
          (hKcompact.image (continuous_q C)).isClosed.closure_eq
  have himage : KPContCotangentOverlapRationalBranches.q C ''
      ((baseReindex (F := F)).symm '' tsupport h) ⊆ C.baseDomain := by
    rintro z ⟨x, ⟨y, hy, hyx⟩, hqz⟩
    rw [← hqz, ← hyx]
    have hyc : baseReindex (F := F) ((baseReindex (F := F)).symm y) ∈ chart C := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hsupport hy
    have hxω : (baseReindex (F := F)).symm y ∈ omega C := (mem_omega_iff C _).mpr hyc
    rw [show KPContCotangentOverlapRationalBranches.q C ((baseReindex (F := F)).symm y) =
      C.toBase ⟨labeledA (placeEquiv F ζ hζ) ((baseReindex (F := F)).symm y), hxω⟩ from rfl]
    exact Set.mem_range_self _
  have hcoc (γ : Gamma C) (x : KPContCotangentActualOverlap.M F) (hx : x ∈ omega C)
      (v : EuclideanSpace ℂ (Fin (3 * d F))) :
      (cotangentCocycle C γ (baseReindex (F := F) x)) v =
        coefficientReindex
          (T (isotropyArrow C γ) x (omega_subset_larger C hx) (coefficientReindex.symm v)) := by
    have hsymm : (baseReindex (F := F)).symm (baseReindex (F := F) x) = x :=
      LinearIsometryEquiv.symm_apply_apply _ _
    have hmem : (baseReindex (F := F)).symm (baseReindex (F := F) x) ∈
        (isotropyChart C).omega := by
      rw [hsymm]
      exact omega_subset_larger C hx
    rw [KPContActualSectorChartEquivariantInputs.cotangentCocycle, dif_pos hmem]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    congr 1
    rw [T_apply' (isotropyArrow C γ) ((baseReindex (F := F)).symm (baseReindex (F := F) x)) hmem,
      T_apply' (isotropyArrow C γ) x (omega_subset_larger C hx), hsymm]
  have hfmem : f ∈ localCotangentTests C := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun y => coefficientReindex.symm (h (baseReindex y)), ?_, fun x => rfl⟩
      have hL : ContDiff ℝ (⊤ : ℕ∞)
          (fun v : EuclideanSpace ℂ (Fin (3 * d F)) => coefficientReindex.symm v) :=
        (LinearIsometryEquiv.contDiff coefficientReindex.symm).restrict_scalars ℝ
      exact hL.contDiffOn.comp
        (hsmooth.comp ((baseReindex (F := F)).contDiff.contDiffOn)
          (fun x hx => (mem_omega_iff C x).mp hx))
        (Set.mapsTo_univ _ _)
    · intro γ x hx
      have hX : baseReindex (F := F) x ∈ chart C := (mem_omega_iff C x).mp hx
      have he' : h (baseReindex (F := F) ((isotropyArrow C γ).psi x)) =
          cotangentCocycle C γ (baseReindex (F := F) x) (h (baseReindex (F := F) x)) := by
        have h1 := hequiv γ (baseReindex (F := F) x) hX
        rw [cotangentData_act, cotangentData_cocycle, action_eq C γ x] at h1
        exact h1
      show f ⟨(isotropyArrow C γ).psi x, isotropy_mem C γ x hx⟩ =
        T (isotropyArrow C γ) x (omega_subset_larger C hx) (f ⟨x, hx⟩)
      show coefficientReindex.symm (h (baseReindex (F := F) ((isotropyArrow C γ).psi x))) =
        T (isotropyArrow C γ) x (omega_subset_larger C hx)
          (coefficientReindex.symm (h (baseReindex (F := F) x)))
      rw [he', hcoc γ x hx, LinearIsometryEquiv.symm_apply_apply]
    · exact IsCompact.of_isClosed_subset (hKcompact.image (continuous_q C))
        isClosed_closure hsub
    · exact hsub.trans himage
  exact ⟨⟨f, hfmem⟩, fun x => by
    show coefficientReindex (coefficientReindex.symm (h (baseReindex x.val))) = h (baseReindex x.val)
    rw [LinearIsometryEquiv.apply_symm_apply]⟩

end DedekindZetaZeroFree.KPContActualCompactEquivariantDescent

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.EquivariantSections.FinitePartitionError
section







noncomputable section
open scoped Classical NumberField ENNReal BigOperators NNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualFinitePartitionError

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies KPContActualCotangentChartRestriction
open KPContActualCotangentPieceHilbertSum
open KPContActualSectorFiniteSupportPartition
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings

open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

section Helpers
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

private theorem continuous_labeledA_placeEquiv :
    Continuous (labeledA (placeEquiv F ζ hζ)) := by
  apply continuous_pi
  intro k
  exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous

 theorem measurable_q (a : Chart (U := U) (H := H)) :
    Measurable (KPContCotangentOverlapRationalBranches.q a) := by
  have hcm : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
        (H.atlas U).components ∘ Sigma.mk a.component := by
      funext x; exact ((H.atlas U).components_formula a.component x).symm
    rw [he]
    exact ((H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk).continuous
  have hproj : Measurable (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) :=
    measurable_quotient_mk''
  have hcomp : KPContCotangentOverlapRationalBranches.q a =
      KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      ∘ KPCuspSiegel.projection F
          (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
      ∘ labeledA (placeEquiv F ζ hζ) := rfl
  rw [hcomp]
  exact hcm.measurable.comp (hproj.comp continuous_labeledA_placeEquiv.measurable)

 theorem q_isotropyArrow (a : Chart (U := U) (H := H)) (γ : Gamma a) (x : KPContCotangentActualOverlap.M F)
    (hx : x ∈ omega a) :
    KPContCotangentOverlapRationalBranches.q a ((isotropyArrow a γ).psi x) =
      KPContCotangentOverlapRationalBranches.q a x := by
  simp only [KPContCotangentOverlapRationalBranches.q]
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U
    ((H.atlas U).representative a.component))
  simp only [Arrow.psi, coordinateMap, isotropyArrow, isotropyChart,
    ChartKind.representative, inv_one, one_mul, mul_one]
  have hh (z : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    funext k; simp [labeledA, labeledAInv]
  rw [hh]
  apply Quotient.sound
  apply MulAction.orbitRel_apply.mpr
  exact MulAction.mem_orbit_iff.mpr ⟨γ.val.1.val, rfl⟩

 theorem q_actualBranch {a b : Chart (U := U) (H := H)} (e : ActualBranch a b)
    (x : KPContCotangentActualOverlap.M F) :
    KPContCotangentOverlapRationalBranches.q b (e.arrow.psi x) =
      KPContCotangentOverlapRationalBranches.q a x := by
  rcases a with ⟨i, ca, oa, da, dao, dac, das, dai⟩
  rcases b with ⟨j, cb, ob, db, dbo, dbc, dbs, dbi⟩
  rcases e with ⟨h, e, hs, ht, hl⟩
  dsimp at h
  subst j
  simp only [KPContCotangentOverlapRationalBranches.q]
  apply congrArg (KPFiniteCuspAtlas.componentMap F ζ hζ U
    ((H.atlas U).representative i))
  simp only [Arrow.psi, coordinateMap, targetChart, isotropyChart,
    ChartKind.representative, inv_one, one_mul, mul_one]
  have ha (v : KPCuspGenuineMonodromy.SymmetricSpace F) :
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) v) = v := by
    funext k; simp [labeledA, labeledAInv]
  rw [ha]
  apply Quotient.sound
  exact ⟨e.gamma, rfl⟩

private theorem q_coordinates (a : Chart (U := U) (H := H)) (y : a.domain) :
    KPContCotangentOverlapRationalBranches.q a (coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  simp only [ShrunkChart.toBase, KPContCotangentOverlapRationalBranches.q, coordinates]
  rw [hi]

 def tensorMultiply (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (r : Family (U := U) (H := H)) : Family (U := U) (H := H) :=
  ⟨fun a x => (η (KPContCotangentOverlapRationalBranches.q a x.val) : ℂ) • coefficient r a x, by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ((Complex.measurable_ofReal.comp hη).comp
        ((measurable_q a).comp measurable_subtype_coe)).smul (r.property.1 a)
    · intro a γ x hx
      simp only [q_isotropyArrow a γ x hx, coefficient]
      rw [r.property.2.1 a γ x hx, map_smul]
    · intro a b e x hx
      simp only [q_actualBranch e x, coefficient]
      rw [r.property.2.2 a b e x hx, map_smul]⟩

 theorem tensorMultiply_norm (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (r : Family (U := U) (H := H)) :
    ∀ b, (normSquare (tensorMultiply η hη r) b : ℝ) = η b ^ 2 * (normSquare r b : ℝ) := by
  have huniq := (Classical.choose_spec (normSquare_descends (tensorMultiply η hη r))).2
  let v : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ≥0 := fun b =>
    ⟨η b ^ 2 * (normSquare r b : ℝ), by positivity⟩
  have hv : normSquare (tensorMultiply η hη r) = v := (huniq v (by
    refine ⟨?_, ?_⟩
    · exact ((hη.pow_const 2).mul ((measurable_normSquare r).coe_nnreal_real)).subtype_mk
    · intro a x
      apply NNReal.eq
      change η (KPContCotangentOverlapRationalBranches.q a x.val) ^ 2 *
        (normSquare r (KPContCotangentOverlapRationalBranches.q a x.val) : ℝ) =
        (‖coefficient (tensorMultiply η hη r) a x‖₊ ^ 2 : ℝ)
      rw [normSquare_chart]
      simp only [NNReal.coe_pow, coe_nnnorm]
      change _ = ‖(η _ : ℂ) • coefficient r a x‖ ^ 2
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs])).symm
  intro b
  rw [hv]
  rfl

 def tensorMultiplySquare (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (hη0 : ∀ b, 0 ≤ η b) (hη1 : ∀ b, η b ≤ 1)
    (r : SquareFiniteFamily (U := U) (H := H)) : SquareFiniteFamily (U := U) (H := H) :=
  ⟨tensorMultiply η hη r.val, by
    refine lt_of_le_of_lt (lintegral_mono (fun b => ?_)) r.property
    apply ENNReal.ofReal_le_ofReal
    rw [tensorMultiply_norm]
    have hsq : η b ^ 2 ≤ 1 := by nlinarith [hη0 b, hη1 b]
    nlinarith [show (0 : ℝ) ≤ normSquare r.val b from NNReal.coe_nonneg _]⟩

private theorem lp_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {g : α → E} (hg : MemLp g 2 μ) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hi := L2.inner_def (𝕜 := ℝ) (hg.toLp g) (hg.toLp g)
  rw [inner_self_eq_norm_sq_to_K] at hi
  refine hi.trans (integral_congr_ae ?_)
  filter_upwards [hg.coeFn_toLp] with x hx
  simp [hx, inner_self_eq_norm_sq_to_K]

private theorem tensor_enorm (r : SquareFiniteFamily (U := U) (H := H)) :
    ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r‖ₑ =
      eLpNorm (fun b => Real.sqrt (normSquare r.val b : ℝ)) 2
        (baseMeasure (U := U) (R := R) (P := P)) := by
  have hm : Measurable (fun b => Real.sqrt (normSquare r.val b : ℝ)) :=
    (measurable_normSquare r.val).coe_nnreal_real.sqrt
  have hsq : (fun b => ‖Real.sqrt (normSquare r.val b : ℝ)‖ ^ 2) =
      (fun b => (normSquare r.val b : ℝ)) := by
    funext b
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (NNReal.coe_nonneg _)]
  have hlp : MemLp (fun b => Real.sqrt (normSquare r.val b : ℝ)) 2
      (baseMeasure (U := U) (R := R) (P := P)) := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable, hsq]
    exact KPContActualCotangentIntrinsicHilbertIntegral.integrable_normSquare r
  have hn := KPContActualCotangentIntrinsicHilbertIntegral.norm_sq_eq_integral
    (KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H)
    (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r) r rfl
  have he : ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r‖ =
      ‖hlp.toLp (fun b => Real.sqrt (normSquare r.val b : ℝ))‖ := by
    have hs := lp_norm_sq hlp
    rw [hsq] at hs
    nlinarith [norm_nonneg (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r),
      norm_nonneg (hlp.toLp (fun b => Real.sqrt (normSquare r.val b : ℝ)))]
  rw [← ofReal_norm_eq_enorm, he, ofReal_norm_eq_enorm, Lp.enorm_toLp]

private theorem exists_chart_point (b : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : Chart (U := U) (H := H)) (x : omega a),
      KPContCotangentOverlapRationalBranches.q a x.val = b := by
  let cover := KPContActualSectorCotangentL2.chosenCover F ζ hζ U R P H
  have hb : b ∈ ⋃ n, (cover.chart n).baseDomain := by rw [cover.covers]; trivial
  obtain ⟨n, y, hy⟩ := Set.mem_iUnion.mp hb
  exact ⟨cover.chart n, coordinates (cover.chart n) y, (q_coordinates _ _).trans hy⟩

private theorem tensor_local_enorm (a : Chart (U := U) (H := H))
    (r : SquareFiniteFamily (U := U) (H := H))
    (hz : ∀ b, b ∉ a.baseDomain → normSquare r.val b = 0) :
    ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r‖ₑ =
      eLpNorm (localCoefficient a r.val) 2 a.liftedMeasure := by
  rw [tensor_enorm]
  have ha := every_shrunkChart_properties F ζ hζ U R P H a
  let v := fun b => Real.sqrt (normSquare r.val b : ℝ)
  have hv : Measurable v := (measurable_normSquare r.val).coe_nnreal_real.sqrt
  have he : v = a.baseDomain.indicator v := by
    funext b
    by_cases hb : b ∈ a.baseDomain
    · exact (Set.indicator_of_mem hb _).symm
    · simp [v, hz b hb, Set.indicator_of_notMem hb]
  rw [show eLpNorm v 2 baseMeasure = eLpNorm v 2 (baseMeasure.restrict a.baseDomain) from by
    conv_lhs => rw [he]
    exact eLpNorm_indicator_eq_eLpNorm_restrict ha.base_measurable.nullMeasurableSet]
  rw [← ha.exact_pushforward, eLpNorm_map_measure
    (by rw [ha.exact_pushforward]; exact hv.aestronglyMeasurable)
    ha.measurable.aemeasurable]
  apply eLpNorm_congr_norm_ae
  · exact (hv.comp ha.measurable).aestronglyMeasurable
  · exact (localCoefficient_memLp a r).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro y
    change ‖Real.sqrt (normSquare r.val (a.toBase y) : ℝ)‖ = ‖localCoefficient a r.val y‖
    rw [← q_coordinates a y, normSquare_chart, NNReal.coe_pow, coe_nnnorm,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _)]
    rfl

private theorem scalar_chart_norm (a : Chart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (y : a.domain) :
    sectionNorm F ζ hζ U R P H s (a.toBase y) = ‖(a.coefficient s y : ℂ)‖ := by
  change sectionNorm F ζ hζ U R P H s
    (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)
      (Quotient.mk _ y.val)) = ‖(s a.component).val y.val‖
  rw [← (H.atlas U).components_formula]
  exact sectionNorm_component F ζ hζ U R P H s a.component y.val

private theorem scalar_section_memLp (s : BorelL2Sections F ζ hζ U R P H) :
    MemLp (sectionNorm F ζ hζ U R P H s.val) 2
      (baseMeasure (R := R) (P := P) (U := U)) := by
  have hme : Measurable (sectionNorm F ζ hζ U R P H s.val) := by
    let f := scalarRepresentative F ζ hζ U R P H s.val
    have hnorm := (kp_cont_sector_fixed_line_norm_integrals F ζ hζ U R P H f
      ((borel_iff F ζ hζ U R P H s.val).mp s.property.1)).borel
    have hh : sectionNorm F ζ hζ U R P H s.val =
        fun b => Real.sqrt (KPContSectorFixedLineNormIntegrals.lineNorm F ζ hζ U R P H f b).toReal := by
      funext b
      change _ = Real.sqrt (ENNReal.ofReal
        (sectionNorm F ζ hζ U R P H (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H f) b ^ 2)).toReal
      rw [show KPContSectorScalarLineAlgebra.S F ζ hζ U R P H f = s.val from
        (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply s.val]
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs]
      exact (abs_of_nonneg (by
        obtain ⟨⟨i,q⟩,rfl⟩ := (H.atlas U).components.surjective b
        obtain ⟨x,rfl⟩ := Quotient.exists_rep q
        rw [sectionNorm_component]; exact norm_nonneg _)).symm
    rw [hh]
    exact hnorm.ennreal_toReal.sqrt
  have hn : ∀ b, 0 ≤ sectionNorm F ζ hζ U R P H s.val b := by
    intro b
    obtain ⟨⟨i,q⟩,rfl⟩ := (H.atlas U).components.surjective b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    rw [sectionNorm_component]; exact norm_nonneg _
  rw [memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable]
  refine ⟨hme.norm.pow_const 2 |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [Real.norm_eq_abs, sq_abs, Real.enorm_eq_ofReal_abs, abs_pow,
    sq_abs, normIntegral, squaredNorm] using s.property.2

private theorem scalar_enorm (s : BorelL2Sections F ζ hζ U R P H) :
    ‖toSector F ζ hζ U R P H s‖ₑ =
      eLpNorm (sectionNorm F ζ hζ U R P H s.val) 2
      (baseMeasure (R := R) (P := P) (U := U)) := by
  have hm := scalar_section_memLp s
  have hh := lp_norm_sq hm
  have hreal : ∫ b, ‖sectionNorm F ζ hζ U R P H s.val b‖ ^ 2
      ∂(baseMeasure (R := R) (P := P) (U := U)) =
      (normIntegral F ζ hζ U R P H s.val).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun b => sq_nonneg _))
      ((hm.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable)]
    congr 1
    apply lintegral_congr
    intro b
    simp only [Real.norm_eq_abs, sq_abs, squaredNorm, normIntegral]
  have hn : ‖toSector F ζ hζ U R P H s‖ ^ 2 =
      (normIntegral F ζ hζ U R P H s.val).toReal := by
    rw [← KPContSectorLineL2Isometry.norm_sq F ζ hζ U R P H s]
    rfl
  have he : ‖toSector F ζ hζ U R P H s‖ =
      ‖hm.toLp (sectionNorm F ζ hζ U R P H s.val)‖ := by
    nlinarith [norm_nonneg (toSector F ζ hζ U R P H s),
      norm_nonneg (hm.toLp (sectionNorm F ζ hζ U R P H s.val))]
  rw [← ofReal_norm_eq_enorm, he, ofReal_norm_eq_enorm, Lp.enorm_toLp]

 def scalarMultiplyBorel (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (hη0 : ∀ b, 0 ≤ η b) (hη1 : ∀ b, η b ≤ 1)
    (s : BorelL2Sections F ζ hζ U R P H) : BorelL2Sections F ζ hζ U R P H := by
  let v := scalarRepresentative F ζ hζ U R P H s.val
  let f : KPContSectorScalarLineAlgebra.GenuineCoveredScalars F ζ hζ U :=
    ⟨fun x => (η (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x) : ℂ) * v.val x, by
      intro ε x
      simp only [KPContSectorCoveredQuotientVocabulary.q_z, v.property ε x]
      ring⟩
  have hq : Measurable (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U) :=
    (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
  have hf : Measurable f.val :=
    ((Complex.measurable_ofReal.comp hη).comp hq).mul
      ((borel_iff F ζ hζ U R P H s.val).mp s.property.1)
  have hlp : MemLp f.val 2 (KPContSectorFixedPushforwardSupport.coveredMeasure F ζ hζ R U) := by
    apply (representative_memLp F ζ hζ U R P H s).of_le hf.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    change ‖(η _ : ℂ) * v.val x‖ ≤ ‖v.val x‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη0 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη1 _)
  exact KPContSectorLineL2Isometry.borelS F ζ hζ U R P H ⟨f, hf, hlp⟩

private theorem scalarMultiplyBorel_coefficient
    (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : Measurable η) (hη0 : ∀ b, 0 ≤ η b) (hη1 : ∀ b, η b ≤ 1)
    (s : BorelL2Sections F ζ hζ U R P H) (a : Chart (U := U) (H := H)) (y : a.domain) :
    (a.coefficient (scalarMultiplyBorel η hη hη0 hη1 s).val y : ℂ) =
      (η (a.toBase y) : ℂ) * (a.coefficient s.val y : ℂ) := by
  change (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
    ⟨_,_⟩ a.component).val y.val = _
  rw [KPContSectorScalarLineAlgebra.S_apply]
  change (η (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U
    (Quotient.mk _ (y.val, (H.atlas U).representative a.component))) : ℂ) *
    (scalarRepresentative F ζ hζ U R P H s.val).val
      (Quotient.mk _ (y.val, (H.atlas U).representative a.component)) = _
  rw [KPContSectorCoveredQuotientVocabulary.q_mk]
  have he := congrArg (fun t : Sections F ζ hζ U R P H => (t a.component).val y.val)
    ((KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply s.val)
  rw [KPContSectorScalarLineAlgebra.S_apply] at he
  change (scalarRepresentative F ζ hζ U R P H s.val).val
    (Quotient.mk _ (y.val, (H.atlas U).representative a.component)) = _ at he
  rw [he]
  congr 2

private theorem scalar_local_enorm (a : Chart (U := U) (H := H))
    (s : BorelL2Sections F ζ hζ U R P H)
    (hz : ∀ b, b ∉ a.baseDomain → sectionNorm F ζ hζ U R P H s.val b = 0) :
    ‖toSector F ζ hζ U R P H s‖ₑ =
      eLpNorm (fun y : a.domain => (a.coefficient s.val y : ℂ)) 2 a.liftedMeasure := by
  rw [scalar_enorm]
  have ha := every_shrunkChart_properties F ζ hζ U R P H a
  have hm := scalar_section_memLp s
  have he : sectionNorm F ζ hζ U R P H s.val =
      a.baseDomain.indicator (sectionNorm F ζ hζ U R P H s.val) := by
    funext b
    by_cases hb : b ∈ a.baseDomain
    · exact (Set.indicator_of_mem hb _).symm
    · rw [Set.indicator_of_notMem hb, hz b hb]
  rw [show eLpNorm (sectionNorm F ζ hζ U R P H s.val) 2 baseMeasure =
      eLpNorm (sectionNorm F ζ hζ U R P H s.val) 2 (baseMeasure.restrict a.baseDomain) from by
    conv_lhs => rw [he]
    exact eLpNorm_indicator_eq_eLpNorm_restrict ha.base_measurable.nullMeasurableSet]
  rw [← ha.exact_pushforward, eLpNorm_map_measure
    (by rw [ha.exact_pushforward]; exact hm.aestronglyMeasurable.restrict)
    ha.measurable.aemeasurable]
  have hc : Measurable (fun y : a.domain => (a.coefficient s.val y : ℂ)) :=
    (s.property.1 a.component).comp measurable_subtype_coe
  apply eLpNorm_congr_norm_ae
  · have hp : MeasurePreserving a.toBase a.liftedMeasure
        (baseMeasure.restrict a.baseDomain) := ⟨ha.measurable, ha.exact_pushforward⟩
    exact (hm.aestronglyMeasurable.restrict.comp_measurePreserving hp)
  · exact hc.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro y
    change ‖sectionNorm F ζ hζ U R P H s.val (a.toBase y)‖ = _
    rw [scalar_chart_norm, Real.norm_of_nonneg (norm_nonneg _)]

private theorem scalar_field_coefficient (a : Chart (U := U) (H := H))
    (s : Sections F ζ hζ U R P H) (y : a.domain) :
    sectionFields s a (coordinates a y) = (a.coefficient s y : ℂ) := by
  have hi : ∀ v : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) v) = v := by
    intro v; funext k; simp [labeledA, labeledAInv]
  simp only [sectionFields, KPContCotangentActualOverlap.LiftedChart.coefficient,
    isotropyChart, coordinates]
  simp [hi, ChartKind.representative, ShrunkChart.coefficient, liftCoefficient]

end Helpers

set_option maxHeartbeats 800000 in

theorem scalar
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (n : ℕ) (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (partition : FinitePartition F ζ hζ U R P H C K O)
    (s : BorelL2Sections F ζ hζ U R P H)
    (hs : ∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
      b ∉ K → sectionNorm F ζ hζ U R P H s.val b = 0)
    (f : ∀ i : Fin n, localScalarTests (C i)) :
    ‖toSector F ζ hζ U R P H s -
      iota (∑ i, scalarZeroExtension (C i) (f i))‖ₑ ≤
      ∑ i, eLpNorm (fun y : (C i).domain =>
        (partition.multiplier i ((C i).toBase y) : ℂ) *
          ((C i).coefficient s.val y : ℂ) -
            (f i).val (coordinates (C i) y)) 2 (C i).liftedMeasure := by
  let realization := actual_levelRealization_of_recipe F ζ hζ U R P H
  let S := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar R.adelic_isHaar
    U R rfl P H realization
  let z : Fin n → BorelL2Sections F ζ hζ U R P H := fun i =>
    scalarMultiplyBorel (partition.multiplier i) (partition.continuous i).measurable
      (partition.nonnegative i) (partition.at_most_one i) s
  let t : Fin n → BorelL2Sections F ζ hζ U R P H := fun i =>
    KPContSectorLineL2Isometry.borelS F ζ hζ U R P H
      ⟨scalarCovered (scalarZeroExtension (C i) (f i)),
        ((borel_iff F ζ hζ U R P H _).mp (by
          intro k
          exact (S.scalar_smooth (scalarZeroExtension (C i) (f i)) k).continuous.measurable)),
        scalar_memLp (scalarZeroExtension (C i) (f i))⟩
  have ht : ∀ i, (t i).val = scalarSections (scalarZeroExtension (C i) (f i)) := by
    intro i
    exact S.covered_realization _
  have hcoef : ∀ i y, ((C i).coefficient (t i).val y : ℂ) =
      (f i).val (coordinates (C i) y) := by
    intro i y
    rw [ht, ← scalar_field_coefficient, S.scalar_represented]
    exact congrFun (S.scalar_restriction_extension (C i) (f i)) (coordinates (C i) y)
  have hemb : ∀ i, toSector F ζ hζ U R P H (t i) = iota (scalarZeroExtension (C i) (f i)) := by
    intro i
    apply Subtype.ext
    exact scalarEmbedding_coe F ζ hζ U R P H _
  let d := fun i => z i - t i
  have hrec : toSector F ζ hζ U R P H s = toSector F ζ hζ U R P H (∑ i, z i) := by
    change lineToSector F ζ hζ U R P H (mk F ζ hζ U R P H s) =
      lineToSector F ζ hζ U R P H (mk F ζ hζ U R P H (∑ i,z i))
    apply congrArg (lineToSector F ζ hζ U R P H)
    apply ((kp_cont_sector_line_l2_isometry F ζ hζ U R P H).null_relation s (∑ i,z i)).mpr
    filter_upwards [hs] with b hb
    obtain ⟨a,x,hx⟩ := exists_chart_point (R := R) (P := P) (H := H) b
    let y := KPContActualCotangentPieceReconstruction.originalPoint a x
    have hy : a.toBase y = b := hx
    rw [← hy]
    change ENNReal.ofReal (sectionNorm F ζ hζ U R P H (s.val - (∑ i,z i).val) (a.toBase y) ^ 2) = 0
    rw [scalar_chart_norm]
    have he : (a.coefficient (s.val - (∑ i,z i).val) y : ℂ) = 0 := by
      change (s.val a.component).val y.val - ((∑ i,z i).val a.component).val y.val = 0
      simp only [Submodule.coe_sum, Finset.sum_apply]
      change (a.coefficient s.val y : ℂ) - ∑ i, (a.coefficient (z i).val y : ℂ) = 0
      simp only [z, scalarMultiplyBorel_coefficient]
      rw [← Finset.sum_mul]
      by_cases hk : b ∈ K
      · have hp := partition.partition b (partition.contains_compact hk)
        have hp' : ∑ i, (partition.multiplier i (a.toBase y) : ℂ) = 1 := by rw [hy]; norm_cast
        rw [hp', one_mul, sub_self]
      · have hz : (a.coefficient s.val y : ℂ) = 0 := by
          have hh := hb hk
          rw [← hy, scalar_chart_norm, norm_eq_zero] at hh
          exact hh
        rw [hz, mul_zero, sub_self]
    simp only [he, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), ENNReal.ofReal_zero]
  have hlocal : ∀ i, ‖toSector F ζ hζ U R P H (d i)‖ₑ =
      eLpNorm (fun y : (C i).domain => (partition.multiplier i ((C i).toBase y):ℂ) *
        ((C i).coefficient s.val y:ℂ) - (f i).val (coordinates (C i) y)) 2 (C i).liftedMeasure := by
    intro i
    rw [scalar_local_enorm (C i) (d i) (by
      intro b hb
      obtain ⟨a,x,hx⟩ := exists_chart_point (R := R) (P := P) (H := H) b
      let y := KPContActualCotangentPieceReconstruction.originalPoint a x
      have hy : a.toBase y = b := hx
      rw [← hy, scalar_chart_norm]
      have hm : partition.multiplier i b = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hb (partition.support_subset i h).1)
      change ‖(a.coefficient (z i).val y:ℂ) - (a.coefficient (t i).val y:ℂ)‖ = 0
      dsimp only [z]
      rw [scalarMultiplyBorel_coefficient, hy, hm, Complex.ofReal_zero, zero_mul, ht,
        ← scalar_field_coefficient, S.scalar_represented]
      have hzero := S.scalar_extension_zero (C i) (f i) a (coordinates a y)
        (by rw [q_coordinates, hy]; exact hb)
      rw [hzero, sub_self, norm_zero])]
    apply eLpNorm_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    change ( (C i).coefficient (z i).val y : ℂ) - ((C i).coefficient (t i).val y : ℂ) = _
    dsimp only [z]
    rw [scalarMultiplyBorel_coefficient, hcoef]
  have he : toSector F ζ hζ U R P H s - iota (∑ i,scalarZeroExtension (C i) (f i)) =
      ∑ i, toSector F ζ hζ U R P H (d i) := by
    rw [hrec, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hemb]
    exact (map_sub (toSector F ζ hζ U R P H) (z i) (t i)).symm
  rw [he]
  calc ‖∑ i, toSector F ζ hζ U R P H (d i)‖ₑ
      ≤ ∑ i, ‖toSector F ζ hζ U R P H (d i)‖ₑ := by
        simpa only [← ofReal_norm_eq_enorm,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg (toSector F ζ hζ U R P H (d i)))]
          using ENNReal.ofReal_le_ofReal (norm_sum_le Finset.univ
            (fun i => toSector F ζ hζ U R P H (d i)))
    _ = _ := Finset.sum_congr rfl (fun i _ => hlocal i)

theorem cotangent
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (n : ℕ) (C : Fin n → ShrunkChart F ζ hζ U R P H)
    (partition : FinitePartition F ζ hζ U R P H C K O)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hr : ∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
      b ∉ K → normSquare r.val b = 0)
    (w : ∀ i : Fin n, localCotangentTests (C i)) :
    ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
      j (∑ i, cotangentZeroExtension (C i) (w i))‖ₑ ≤
      ∑ i, eLpNorm (fun y : (C i).domain =>
        (partition.multiplier i ((C i).toBase y) : ℂ) •
          localCoefficient (C i) r.val y -
            (w i).val (coordinates (C i) y)) 2 (C i).liftedMeasure := by
  let realization := actual_levelRealization_of_recipe F ζ hζ U R P H
  let S := kp_cont_actual_sector_smooth_test_modules F ζ hζ R.adelicHaar R.adelic_isHaar
    U R rfl P H realization
  let z : Fin n → SquareFiniteFamily (U := U) (H := H) := fun i =>
    tensorMultiplySquare (partition.multiplier i) (partition.continuous i).measurable
      (partition.nonnegative i) (partition.at_most_one i) r
  let d : Fin n → SquareFiniteFamily (U := U) (H := H) := fun i =>
    z i - cotangentSquareFamily (cotangentZeroExtension (C i) (w i))
  have hrec : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r =
      KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (∑ i, z i) := by
    apply (KPContActualSectorCotangentL2.ofFamily_eq_iff _ _ _ _ _ _ _ _ _).mpr
    filter_upwards [hr] with b hb
    obtain ⟨a, x, hx⟩ := exists_chart_point (R := R) (P := P) (H := H) b
    rw [← hx, normSquare_chart]
    have he : coefficient (r.val - (∑ i, z i).val) a x = 0 := by
      simp only [coefficient, Submodule.coe_sub, Submodule.coe_sum, Finset.sum_apply,
        Pi.sub_apply]
      change coefficient r.val a x - (∑ i, (partition.multiplier i
        (KPContCotangentOverlapRationalBranches.q a x.val) : ℂ) • coefficient r.val a x) = 0
      by_cases hbk : b ∈ K
      · have hp := partition.partition b (partition.contains_compact hbk)
        rw [hx, ← Finset.sum_smul]
        have hp' : (∑ i, (partition.multiplier i b : ℂ)) = 1 := by
          norm_cast
        rw [hp', one_smul, sub_self]
      · have hzero : coefficient r.val a x = 0 := by
          have hh := hb hbk
          rw [← hx, normSquare_chart, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),
            nnnorm_eq_zero] at hh
          exact hh
        simp only [hzero, smul_zero, Finset.sum_const_zero, sub_self]
    simp only [he, nnnorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hlocal : ∀ i, ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (d i)‖ₑ =
      eLpNorm (fun y : (C i).domain =>
        (partition.multiplier i ((C i).toBase y) : ℂ) • localCoefficient (C i) r.val y -
          (w i).val (coordinates (C i) y)) 2 (C i).liftedMeasure := by
    intro i
    rw [tensor_local_enorm (C i) (d i) (by
      intro b hb
      obtain ⟨a, x, hx⟩ := exists_chart_point (R := R) (P := P) (H := H) b
      rw [← hx, normSquare_chart]
      have hm : partition.multiplier i b = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
        hb (partition.support_subset i h).1)
      have hz := S.cotangent_extension_zero (C i) (w i) a x (hx ▸ hb)
      change ‖(partition.multiplier i (KPContCotangentOverlapRationalBranches.q a x.val) : ℂ) •
        coefficient r.val a x - coefficient (cotangentZeroExtension (C i) (w i)).val a x‖₊ ^ 2 = 0
      simp only [hx, hm, Complex.ofReal_zero, zero_smul, hz, sub_zero, nnnorm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0)])]
    apply eLpNorm_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    have he := congrFun (S.cotangent_restriction_extension (C i) (w i)) (coordinates (C i) y)
    change (partition.multiplier i (KPContCotangentOverlapRationalBranches.q (C i)
      (coordinates (C i) y).val) : ℂ) • localCoefficient (C i) r.val y -
      coefficient (cotangentZeroExtension (C i) (w i)).val (C i) (coordinates (C i) y) = _
    change coefficient (cotangentZeroExtension (C i) (w i)).val (C i)
      (coordinates (C i) y) = _ at he
    rw [q_coordinates, he]
  have he : KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
      j (∑ i, cotangentZeroExtension (C i) (w i)) =
      ∑ i, KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (d i) := by
    rw [hrec, map_sum, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H)
      (z i - cotangentSquareFamily (cotangentZeroExtension (C i) (w i)))
    have hsub : z i - cotangentSquareFamily (cotangentZeroExtension (C i) (w i)) =
        z i + (-1 : ℂ) • cotangentSquareFamily (cotangentZeroExtension (C i) (w i)) := by
      apply Subtype.ext
      apply Subtype.ext
      funext a x
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
    rw [hsub, map_add, map_smul]
    simp only [neg_one_smul, sub_eq_add_neg]
    rfl
  rw [he]
  calc ‖∑ i, KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (d i)‖ₑ
      ≤ ∑ i, ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H (d i)‖ₑ := enorm_sum_le _ _
    _ = _ := Finset.sum_congr rfl (fun i _ => hlocal i)

end DedekindZetaZeroFree.KPContActualFinitePartitionError

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.ArithmeticQuotients.SectionSpaces.FiniteChartApproximation
section







noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContSectorLineL2Isometry KPContSectorSmoothFramesSupport
open KPContActualCotangentMeasurableFamilies
open KPContActualSectorSmoothTestModules KPContActualSectorTestEmbeddings

private theorem lifted_error_eq
    {α β E V : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {μ : Measure α} {ν : Measure β} (e : E ≃ₗᵢ[ℂ] V)
    {q : α → β} (hq : MeasurePreserving q μ ν)
    (f : Lp V 2 ν) (g : β → V) (hg : MemLp g 2 ν)
    (c : α → E)
    (hc : (fun x => e (c x)) =ᵐ[μ] (fun x => f (q x) - g (q x))) :
    eLpNorm c 2 μ = ‖f - hg.toLp g‖ₑ := by
  have hm := ((Lp.memLp f).sub hg).comp_measurePreserving hq
  have he : c =ᵐ[μ] (fun x => e.symm (f (q x) - g (q x))) := by
    filter_upwards [hc] with x hx
    simpa only [LinearIsometryEquiv.symm_apply_apply] using congrArg e.symm hx
  rw [eLpNorm_congr_ae he]
  have hn := eLpNorm_congr_norm_ae (p := 2)
    (e.symm.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => e.symm.norm_map _))
  change eLpNorm (fun x => e.symm ((((f : β → V) - g) ∘ q) x)) 2 μ = _
  rw [hn, eLpNorm_comp_measurePreserving
    ((Lp.memLp f).sub hg).aestronglyMeasurable hq, Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub f (hg.toLp g), hg.coeFn_toLp] with x hx hy
  simpa only [Pi.sub_apply, hy] using hx.symm

theorem finite_chart_approximation
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (K O : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hK : IsCompact K) (hKm : MeasurableSet K) (hO : IsOpen O)
    (n : ℕ)
    (C : Fin n → KPContActualCotangentCountableShrinking.ShrunkChart F ζ hζ U R P H)
    (partition : KPContActualSectorFiniteSupportPartition.FinitePartition F ζ hζ U R P H C K O)
    (s : BorelL2Sections F ζ hζ U R P H)
    (r : SquareFiniteFamily (U := U) (H := H))
    (hs : ∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
      b ∉ K → sectionNorm F ζ hζ U R P H s.val b = 0)
    (hr : ∀ᵐ b ∂KPMsFixedHaarDisintegration.sphericalMeasure F ζ hζ R P U,
      b ∉ K → normSquare r.val b = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (f : ∀ i : Fin n, localScalarTests (C i))
      (w : ∀ i : Fin n, localCotangentTests (C i)),
      ‖toSector F ζ hζ U R P H s - iota (∑ i, scalarZeroExtension (C i) (f i))‖ < ε ∧
      ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
        j (∑ i, cotangentZeroExtension (C i) (w i))‖ < ε := by
  let A := kp_cont_actual_sector_chart_equivariant_inputs
    F ζ hζ μG hμG U R hR P H realization C K O partition
  let δ := ε / (n + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hn : 1 ≤ 3 * KPContCotangentActualOverlap.d F := by
    have := A.dimension_positive
    omega
  have hscalar : ∀ i : Fin n, ∃ f : localScalarTests (C i),
      eLpNorm (fun y : (C i).domain =>
        (partition.multiplier i ((C i).toBase y) : ℂ) *
          ((C i).coefficient s.val y : ℂ) -
          f.val (KPContActualCotangentPieceHilbertSum.coordinates (C i) y))
        2 (C i).liftedMeasure < ENNReal.ofReal δ := by
    intro i
    letI : Fintype (KPContCotangentActualGenuineTwistIsotropy.Gamma (C i)) :=
      Fintype.ofFinite _
    obtain ⟨l, hl, hrep⟩ := A.scalar_localization i (toSector F ζ hζ U R P H s)
    have he : mk F ζ hζ U R P H s =
        sectorLineIsometry F ζ hζ U R P H (toSector F ζ hζ U R P H s) := by
      change mk F ζ hζ U R P H s =
        (lineToSector F ζ hζ U R P H).symm
          ((lineToSector F ζ hζ U R P H) (mk F ζ hζ U R P H s))
      exact ((lineToSector F ζ hζ U R P H).symm_apply_apply _).symm
    obtain ⟨g, hg, hsm, hcomp, hsupp, heq, herr⟩ :=
      kp_cont_chart_equivariant_l2_density _ 1 hn (by omega) _
        (KPContActualSectorChartEquivariantInputs.scalarData (C i)) l hl δ hδ
    obtain ⟨f, hf⟩ := KPContActualCompactEquivariantDescent.scalar (C i) g hsm hcomp hsupp heq
    refine ⟨f, ?_⟩
    have hq : MeasurePreserving
        (fun y : (C i).domain => KPContActualSectorChartEquivariantInputs.fromActual
          (ζ := ζ) (hζ := hζ) y.val)
        (C i).liftedMeasure (KPContActualSectorChartEquivariantInputs.measure (C i)) :=
      ⟨(KPContActualSectorChartEquivariantInputs.baseReindex (F := F)).continuous.comp
        (continuous_subtype_val.comp
          (KPContActualCotangentPieceHilbertSum.coordinates_continuous (C i))) |>.measurable,
        A.exact_measure i⟩
    have hx := lifted_error_eq KPContActualSectorChartEquivariantInputs.scalarReindex hq l g hg
      (fun y : (C i).domain =>
        (partition.multiplier i ((C i).toBase y) : ℂ) *
          ((C i).coefficient s.val y : ℂ) -
          f.val (KPContActualCotangentPieceHilbertSum.coordinates (C i) y)) (by
        filter_upwards [hrep s he] with y hy
        rw [map_sub, hf]
        exact congrArg (fun z => z - g (KPContActualSectorChartEquivariantInputs.fromActual
          (ζ := ζ) (hζ := hζ) y.val)) hy.symm)
    rw [hx, ← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr herr
  have htensor : ∀ i : Fin n, ∃ w : localCotangentTests (C i),
      eLpNorm (fun y : (C i).domain =>
        (partition.multiplier i ((C i).toBase y) : ℂ) •
          KPContActualCotangentChartRestriction.localCoefficient (C i) r.val y -
          w.val (KPContActualCotangentPieceHilbertSum.coordinates (C i) y))
        2 (C i).liftedMeasure < ENNReal.ofReal δ := by
    intro i
    letI : Fintype (KPContCotangentActualGenuineTwistIsotropy.Gamma (C i)) :=
      Fintype.ofFinite _
    obtain ⟨l, hl, hrep⟩ := A.cotangent_localization i
      (KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r)
    obtain ⟨g, hg, hsm, hcomp, hsupp, heq, herr⟩ :=
      kp_cont_chart_equivariant_l2_density _ _ hn hn _
        (KPContActualSectorChartEquivariantInputs.cotangentData (C i)) l hl δ hδ
    obtain ⟨w, hw⟩ := KPContActualCompactEquivariantDescent.cotangent (C i) g hsm hcomp hsupp heq
    refine ⟨w, ?_⟩
    have hq : MeasurePreserving
        (fun y : (C i).domain => KPContActualSectorChartEquivariantInputs.fromActual
          (ζ := ζ) (hζ := hζ) y.val)
        (C i).liftedMeasure (KPContActualSectorChartEquivariantInputs.measure (C i)) :=
      ⟨(KPContActualSectorChartEquivariantInputs.baseReindex (F := F)).continuous.comp
        (continuous_subtype_val.comp
          (KPContActualCotangentPieceHilbertSum.coordinates_continuous (C i))) |>.measurable,
        A.exact_measure i⟩
    have hx := lifted_error_eq KPContActualCotangentChartRestriction.coefficientReindex hq l g hg
      (fun y : (C i).domain =>
        (partition.multiplier i ((C i).toBase y) : ℂ) •
          KPContActualCotangentChartRestriction.localCoefficient (C i) r.val y -
          w.val (KPContActualCotangentPieceHilbertSum.coordinates (C i) y)) (by
        filter_upwards [hrep r rfl] with y hy
        rw [map_sub, map_smul, hw]
        exact congrArg (fun z => z - g (KPContActualSectorChartEquivariantInputs.fromActual
          (ζ := ζ) (hζ := hζ) y.val)) hy.symm)
    rw [hx, ← ofReal_norm_eq_enorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr herr
  choose f hf using hscalar
  choose w hw using htensor
  refine ⟨f, w, ?_, ?_⟩
  · have hb := KPContActualFinitePartitionError.scalar F ζ hζ U R P H K O hK n C partition s hs f
    have he : ENNReal.ofReal ((n : ℝ) * δ) < ENNReal.ofReal ε := by
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by nlinarith)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hf i).le)
    have : ENNReal.ofReal ‖toSector F ζ hζ U R P H s -
        iota (∑ i, scalarZeroExtension (C i) (f i))‖ < ENNReal.ofReal ε := by
      rw [ofReal_norm_eq_enorm]
      apply lt_of_le_of_lt (hb.trans hsum)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ENNReal.ofReal_natCast] using he
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp this
  · have hb := KPContActualFinitePartitionError.cotangent F ζ hζ U R P H K O hK n C partition r hr w
    have he : ENNReal.ofReal ((n : ℝ) * δ) < ENNReal.ofReal ε := by
      apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
      dsimp [δ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (by nlinarith)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hw i).le)
    have : ENNReal.ofReal ‖KPContActualSectorCotangentL2.ofFamily F ζ hζ U R P H r -
        j (∑ i, cotangentZeroExtension (C i) (w i))‖ < ENNReal.ofReal ε := by
      rw [ofReal_norm_eq_enorm]
      apply lt_of_le_of_lt (hb.trans hsum)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ENNReal.ofReal_natCast] using he
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp this

end DedekindZetaZeroFree.RepresentationTheory.ActualSectorTestDensity

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.GreenIdentities.CotangentCutoffSupport
section






noncomputable section
open scoped Classical NumberField ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualGlobalGreen

open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies
open KPContActualSectorTestDifferentialDescent
open KPContActualSectorFiniteSupportPartition
open KPContActualSectorSmoothTestModules
open KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem contDiff_labeledA :
    ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ)) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : KPContCotangentActualOverlap.M F => (CotangentLogCoframe.A (d F)) x) :=
    (CotangentLogCoframe.A (d F)).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : KPArch.Space (d F) => fun k : Fin (KPCuspLogShape.dimension F) =>
        z ((placeEquiv F ζ hζ).symm k)) := by
    apply contDiff_pi.mpr
    intro k
    exact contDiff_apply ℝ (fun _ => KPArch.H3) ((placeEquiv F ζ hζ).symm k)
  exact h2.comp h1

theorem q_eq_mk (a : ShrunkChart F ζ hζ U R P H) (x : KPContCotangentActualOverlap.M F) :
    q a x = Quotient.mk _
      (labeledA (placeEquiv F ζ hζ) x, (H.atlas U).representative a.component) :=
  rfl

def multiplierCutoff (η : KPFiniteCuspAtlas.rawXU F ζ hζ U → ℝ)
    (hη : IsSmoothMultiplier F ζ hζ U η) :
    RealSmoothCutoff F ζ hζ U R P H where
  val := η
  smooth := fun a =>
    ⟨fun x : KPContCotangentActualOverlap.M F =>
        η (Quotient.mk _
          (labeledA (placeEquiv F ζ hζ) x, (H.atlas U).representative a.component)),
      ((hη ((H.atlas U).representative a.component)).comp contDiff_labeledA).contDiffOn,
      fun _ => rfl⟩

theorem cotangentMultiply_support (η : RealSmoothCutoff F ζ hζ U R P H)
    (W : T_U F ζ hζ U R P H) :
    cotangentSupport ((cotangentMultiply η W).val) ⊆ tsupport η.val := by
  refine closure_minimal ?_ (isClosed_tsupport η.val)
  rintro x ⟨a, y, rfl, hy⟩
  have hlift : cutoffLift η a y ≠ 0 := by
    intro h
    exact hy (by rw [show coefficient (cotangentMultiply η W).val a y =
      cutoffLift η a y • coefficient W.val a y from rfl, h, zero_smul])
  have hval : η.val (q a y.val) ≠ 0 := by
    simpa [cutoffLift] using hlift
  exact subset_tsupport η.val hval

end DedekindZetaZeroFree.KPContActualGlobalGreen

namespace DedekindZetaZeroFree.KPContActualGlobalGreen

open KPContActualCotangentCountableShrinking
open KPContActualCotangentMeasurableFamilies
open KPContActualCotangentChartRestriction
open KPContActualCotangentPieceHilbertSum
open KPContCotangentActualOverlap
open KPContCotangentOverlapRationalBranches

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem q_coordinates (a : ShrunkChart F ζ hζ U R P H) (y : a.domain) :
    q a (coordinates a y).val = a.toBase y := by
  have hi : ∀ z : KPCuspGenuineMonodromy.SymmetricSpace F,
      labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) z) = z := by
    intro z; funext k; simp [labeledA, labeledAInv]
  simp only [ShrunkChart.toBase, q, coordinates]
  rw [hi]

theorem base_covered (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    ∃ (a : ShrunkChart F ζ hζ U R P H) (y : omega a), q a y.val = x := by
  obtain ⟨A⟩ := (kp_cont_actual_cotangent_countable_shrinking F ζ hζ U R P H).2
  have hx : x ∈ ⋃ n, (A.chart n).baseDomain := by rw [A.covers]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y, hy⟩ := hn
  exact ⟨A.chart n, coordinates (A.chart n) y, by rw [q_coordinates]; exact hy⟩

open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent

theorem pair_cotangentMultiply (η : RealSmoothCutoff F ζ hζ U R P H)
    (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H)
    (x : KPFiniteCuspAtlas.rawXU F ζ hζ U) :
    pair (D_U φ).val (cotangentMultiply η W).val x
      = (η.val x : ℂ) * pair (D_U φ).val W.val x := by
  obtain ⟨a, y, hy⟩ := base_covered x
  rw [← hy, pair_chart, pair_chart]
  rw [show coefficient (cotangentMultiply η W).val a y
      = cutoffLift η a y • coefficient W.val a y from rfl]
  rw [show cutoffLift η a y = (η.val (q a y.val) : ℂ) from rfl]
  rw [inner_smul_right]

open KPContActualSectorTestEmbeddings

theorem cotangentSupport_subset_normSquare (v : Family (U := U) (H := H)) :
    cotangentSupport v ⊆ tsupport (normSquare v) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  rintro x ⟨a, y, rfl, hy⟩
  exact subset_tsupport (normSquare v) (Function.mem_support.mpr (by
    rw [normSquare_chart]
    exact pow_ne_zero 2 (nnnorm_ne_zero_iff.mpr hy)))

theorem liftExtension_cutoff_tsupport (a : ShrunkChart F ζ hζ U R P H)
    (η : RealSmoothCutoff F ζ hζ U R P H)
    (L : KPCuspGenuineMonodromy.SymmetricSpace F → ℝ)
    (hL : tsupport L ⊆ a.domain)
    (hLq : ∀ x : omega a, L (labeledA (placeEquiv F ζ hζ) x.val) = η.val (q a x.val))
    (T : T_U F ζ hζ U R P H) :
    tsupport (liftExtension a (coefficient (cotangentMultiply η T).val a)) ⊆ omega a := by
  have hsub : Function.support (liftExtension a (coefficient (cotangentMultiply η T).val a))
      ⊆ labeledA (placeEquiv F ζ hζ) ⁻¹' tsupport L := by
    intro y hy
    have hyomega : y ∈ omega a := by
      by_contra h
      exact hy (by rw [liftExtension, dif_neg h])
    have hcoeff : coefficient (cotangentMultiply η T).val a ⟨y, hyomega⟩ ≠ 0 := by
      simpa [liftExtension, dif_pos hyomega] using hy
    have hη : η.val (q a y) ≠ 0 := by
      intro h
      apply hcoeff
      rw [show coefficient (cotangentMultiply η T).val a ⟨y, hyomega⟩
        = cutoffLift η a ⟨y, hyomega⟩ • coefficient T.val a ⟨y, hyomega⟩ from rfl]
      rw [show cutoffLift η a ⟨y, hyomega⟩ = ((η.val (q a y) : ℝ) : ℂ) from rfl, h]
      simp
    have hLq' := hLq ⟨y, hyomega⟩
    simp only [Subtype.coe_mk] at hLq'
    exact subset_tsupport L (Function.mem_support.mpr (by rw [hLq']; exact hη))
  refine (closure_minimal hsub ?_).trans ?_
  · exact (isClosed_tsupport L).preimage continuous_labeledA_actual
  · intro x hx
    exact hL hx

theorem isCompact_cotangentSupport (W : T_U F ζ hζ U R P H) :
    IsCompact (cotangentSupport W.val) :=
  (W.property.2).of_isClosed_subset isClosed_closure (cotangentSupport_subset_normSquare W.val)

theorem tsupport_pair_subset (v w : Family (U := U) (H := H)) :
    tsupport (pair v w) ⊆ cotangentSupport w := by
  refine closure_mono (fun x hx => ?_)
  obtain ⟨a, y, hy⟩ := base_covered x
  refine ⟨a, y, hy, ?_⟩
  have hpx : pair v w (q a y.val) ≠ 0 := by rw [hy]; exact hx
  rw [pair_chart] at hpx
  intro hw
  exact hpx (by rw [hw, inner_zero_right])

theorem tsupport_scalarPair_subset (f g : S_U F ζ hζ U R P H) :
    tsupport (scalarPair f g) ⊆ scalarSupport g.val := by
  refine closure_mono (fun x hx => ?_)
  obtain ⟨a, y, hy⟩ := base_covered x
  refine ⟨a, y, hy, ?_⟩
  have hpx : scalarPair f g (q a y.val) ≠ 0 := by rw [hy]; exact hx
  have hchart : scalarPair f g (q a y.val) = inner ℂ (f.val a y) (g.val a y) :=
    (Classical.choose_spec (KPContActualSectorTestEmbeddings.scalarPair_descends f g)).1.2 a y
  rw [hchart] at hpx
  intro hw
  exact hpx (by rw [hw, inner_zero_right])

end DedekindZetaZeroFree.KPContActualGlobalGreen

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSector.GlobalGreenIdentity
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualSectorGlobalGreen

attribute [local instance 2000]
  KPContSectorQuotientRelationsComparison.instMeasurableSpaceRawXU

open KPContActualSectorSmoothTestModules
open KPContActualSectorTestDifferentialDescent KPContActualSectorTestEmbeddings
open KPContActualCotangentMeasurableFamilies KPContActualCotangentChartRestriction

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

structure Properties : Prop where
  cotangent_pair_integrable : ∀ (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
    Integrable (pair (D_U φ).val W.val) (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
  scalar_pair_integrable : ∀ (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
    Integrable (scalarPair φ (δ_U W)) (KPContActualSectorCotangentL2.muU F ζ hζ U R P)
  local_cotangent_pair_integrable : ∀ (a : ActualChart (U := U) (H := H))
      (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
    Integrable (fun y => inner ℂ (localCoefficient a (D_U φ).val y)
      (localCoefficient a W.val y)) a.liftedMeasure
  local_scalar_pair_integrable : ∀ (a : ActualChart (U := U) (H := H))
      (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
    Integrable (fun y => inner ℂ (localScalarCoefficient a φ y)
      (localScalarCoefficient a (δ_U W) y)) a.liftedMeasure
  green_integral : ∀ (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
    (∫ x, pair (D_U φ).val W.val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∫ x, scalarPair φ (δ_U W) x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P
  green : ∀ (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
    inner ℂ (j (D_U φ)) (j W) = inner ℂ (iota φ) (iota (δ_U W))
  iota_injective : Function.Injective (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
  j_injective : Function.Injective (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
  formal_adjoint : (KPTestOperator.descend (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
      (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) iota_injective
      (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) D_U).IsFormalAdjoint
    (KPTestOperator.descend (S := T_U F ζ hζ U R P H) (T := S_U F ζ hζ U R P H)
      (j (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)) j_injective
      (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H))
      (δ_U (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)))
  laplacian_pairing : ∀ φ ψ : S_U F ζ hζ U R P H,
    inner ℂ (j (D_U φ)) (j (D_U ψ)) = inner ℂ (iota φ) (iota (δ_U (D_U ψ)))
  descended_laplacian_pairing : ∀ φ ψ : KPTestOperator.testDomain
      (iota (F := F) (ζ := ζ) (hζ := hζ) (U := U) (H := H)),
    inner ℂ (KPTestOperator.descend (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
        iota iota_injective j D_U φ)
        (KPTestOperator.descend (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
          iota iota_injective j D_U ψ) =
      inner ℂ (φ : KPContSectorClosedLpSubspace.H F ζ hζ R U)
        (KPTestOperator.laplacian (S := S_U F ζ hζ U R P H) (T := T_U F ζ hζ U R P H)
          iota iota_injective D_U δ_U ψ)

end DedekindZetaZeroFree.KPContActualSectorGlobalGreen

namespace DedekindZetaZeroFree.KPContActualGlobalGreen
open KPContActualCotangentCountableShrinking KPContActualCotangentMeasurableFamilies
open KPContActualSectorTestDifferentialDescent KPContActualSectorSmoothTestModules
open KPContActualSectorTestEmbeddings KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContActualCotangentPieceHilbertSum
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
set_option maxHeartbeats 1000000 in
private theorem localized_green
    (emb : KPContActualSectorTestEmbeddings.Properties (U := U) (H := H))
    (dif : KPContActualSectorTestDifferentialDescent.Properties (U := U) (H := H))
    (a : ShrunkChart F ζ hζ U R P H) (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H)
    (η : RealSmoothCutoff F ζ hζ U R P H) (hηc : HasCompactSupport η.val)
    (hηs : tsupport η.val ⊆ a.baseDomain)
    (L : KPCuspGenuineMonodromy.SymmetricSpace F → ℝ) (hLs : tsupport L ⊆ a.domain)
    (hLq : ∀ x : omega a, L (labeledA (placeEquiv F ζ hζ) x.val) = η.val (q a x.val)) :
    (∫ x, pair (D_U φ).val (cotangentMultiply η W).val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
      ∫ x, scalarPair φ (δ_U (cotangentMultiply η W)) x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  let Z := cotangentMultiply η W
  have hZs : cotangentSupport Z.val ⊆ tsupport η.val := cotangentMultiply_support η W
  have hcover : tsupport η.val ⊆ ⋃ _i : Fin 1, a.baseDomain := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0, hηs hx⟩
  obtain ⟨Q⟩ := kp_cont_actual_sector_finite_support_partition_in_charts F ζ hζ U R P H 1 (fun _ => a)
    (tsupport η.val) a.baseDomain hηc (every_shrunkChart_properties F ζ hζ U R P H a).base_open hηs hcover
  let θ : RealSmoothCutoff F ζ hζ U R P H := multiplierCutoff (Q.multiplier 0) (Q.smooth 0)
  let ψ := scalarMultiply θ φ
  have hθone : ∀ x ∈ Q.neighborhood, θ.val x = 1 := by
    intro x hx
    simpa [θ, multiplierCutoff, Fin.sum_univ_one] using Q.partition x hx
  have hθφ : tsupport (liftExtension a (ψ.val a)) ⊆ omega a := by
    have hs : Function.support (liftExtension a (ψ.val a)) ⊆
        labeledA (placeEquiv F ζ hζ) ⁻¹' tsupport (Q.lift 0) := by
      intro y hy
      have hym : y ∈ omega a := by
        by_contra hn
        exact hy (by simp [liftExtension, hn])
      have hc : θ.val (q a y) ≠ 0 := by
        intro hn
        apply hy
        simp [ψ, scalarMultiply, liftExtension, hym, cutoffLift, hn]
      apply subset_tsupport
      have hr := Q.lift_restriction 0 ⟨labeledA (placeEquiv F ζ hζ) y, hym⟩
      change Q.lift 0 (labeledA (placeEquiv F ζ hζ) y) = Q.multiplier 0 (q a y) at hr
      simpa [θ, multiplierCutoff, hr] using hc
    exact (closure_minimal hs ((isClosed_tsupport _).preimage continuous_labeledA_actual)).trans
      (fun y hy => Q.lift_support_subset 0 hy)
  have hZlift := liftExtension_cutoff_tsupport a η L hLs hLq W
  have hcompact (V : Type) [Zero V] (f : omega a → V) : HasCompactSupport (liftExtension a f) := by
    have hc : Continuous (labeledAInv (placeEquiv F ζ hζ)) := by
      apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
      exact continuous_pi fun k => continuous_apply _
    have hK := a.closure_compact.image hc
    refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
    apply closure_minimal _ hK.isClosed
    intro y hy
    have hym : y ∈ omega a := by
      by_contra hn
      exact hy (by simp [liftExtension, hn])
    refine ⟨labeledA (placeEquiv F ζ hζ) y, subset_closure hym, ?_⟩
    simp [labeledA, labeledAInv]
  have hjSupport : tsupport (fun p : KPContCotangentActualOverlap.M F => (CotangentLogCoframe.j (d F)).symm
      (liftExtension a (coefficient Z.val a) p)) ⊆ omega a := by
    apply Set.Subset.trans _ hZlift
    apply closure_mono
    intro x hx hn
    apply hx
    change (CotangentLogCoframe.j (d F)).symm (liftExtension a (coefficient (cotangentMultiply η W).val a) x) = 0
    rw [hn, map_zero]
  have hgreen := local_chart_green a ψ Z (hcompact _ _) hθφ
    ((hcompact _ _).comp_left (g := (CotangentLogCoframe.j (d F)).symm) (map_zero _)) hjSupport
  have hqcont (b : ShrunkChart F ζ hζ U R P H) : Continuous (q b) := by
    exact continuous_quot_mk.comp (continuous_labeledA_actual.prodMk continuous_const)
  have hD (b : ShrunkChart F ζ hζ U R P H) (y : omega b)
      (hy : q b y.val ∈ tsupport η.val) : coefficient (D_U ψ).val b y = coefficient (D_U φ).val b y := by
    have he : liftExtension b (ψ.val b) =ᶠ[𝓝 y.val] liftExtension b (φ.val b) := by
      have hn : q b y.val ∈ Q.neighborhood := Q.contains_compact hy
      filter_upwards [(isOpen_omega_actual b).mem_nhds y.property,
        (hqcont b).continuousAt.preimage_mem_nhds (Q.neighborhood_open.mem_nhds hn)] with z hz hm
      simp [ψ, scalarMultiply, liftExtension, hz, cutoffLift, hθone (q b z) hm]
    rw [dif.differential_chart, dif.differential_chart]
    unfold chartDifferential HyperbolicChart.differential HyperbolicChart.coordinateDerivative
    simp only [he.fderiv_eq]
  have hleft : pair (D_U φ).val Z.val = pair (D_U ψ).val Z.val := by
    funext x
    obtain ⟨b,y,rfl⟩ := base_covered (R := R) (P := P) (H := H) x
    rw [pair_chart, pair_chart]
    by_cases hz : coefficient Z.val b y = 0
    · simp [hz]
    · have hs : q b y.val ∈ cotangentSupport Z.val := subset_closure ⟨b,y,rfl,hz⟩
      rw [hD b y (hZs hs)]
  have hright : scalarPair φ (δ_U Z) = scalarPair ψ (δ_U Z) := by
    funext x
    obtain ⟨b,y,rfl⟩ := base_covered (R := R) (P := P) (H := H) x
    rw [emb.scalar_pair_chart, emb.scalar_pair_chart]
    by_cases hz : (δ_U Z).val b y = 0
    · simp [hz]
    · have hs : q b y.val ∈ scalarSupport (δ_U Z).val := subset_closure ⟨b,y,rfl,hz⟩
      have hn := Q.contains_compact (hZs (dif.codifferential_support Z hs))
      have hψ : ψ.val b y = φ.val b y := by
        simp [ψ, scalarMultiply, cutoffLift, hθone _ hn]
      rw [hψ]
  have hpairzero : ∀ x, x ∉ a.baseDomain → pair (D_U ψ).val Z.val x = 0 := by
    intro x hx
    obtain ⟨b,y,rfl⟩ := base_covered (R := R) (P := P) (H := H) x
    rw [pair_chart]
    have hz : coefficient Z.val b y = 0 := by
      by_contra hn
      exact hx (hηs (hZs (subset_closure ⟨b,y,rfl,hn⟩)))
    simp [hz]
  have hscalarzero : ∀ x, x ∉ a.baseDomain → scalarPair ψ (δ_U Z) x = 0 := by
    intro x hx
    obtain ⟨b,y,rfl⟩ := base_covered (R := R) (P := P) (H := H) x
    rw [emb.scalar_pair_chart]
    have hz : (δ_U Z).val b y = 0 := by
      by_contra hn
      exact hx (hηs (hZs (dif.codifferential_support Z (subset_closure ⟨b,y,rfl,hn⟩))))
    simp [hz]
  rw [hleft, hright, ← setIntegral_eq_integral_of_forall_compl_eq_zero hpairzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hscalarzero,
    emb.cotangent_chart_integral, emb.scalar_chart_integral]
  exact hgreen
end DedekindZetaZeroFree.KPContActualGlobalGreen

namespace DedekindZetaZeroFree

open KPContActualGlobalGreen KPContActualCotangentCountableShrinking
open KPContCotangentOverlapRationalBranches KPContCotangentActualOverlap
open scoped BigOperators

open KPContActualSectorSmoothTestModules
open KPContActualSectorTestDifferentialDescent KPContActualSectorTestEmbeddings
open KPContActualCotangentMeasurableFamilies KPContActualCotangentChartRestriction

set_option maxHeartbeats 1000000 in

theorem kp_cont_actual_sector_global_green_equation
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    ∀ (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
      (∫ x, pair (D_U φ).val W.val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
        ∫ x, scalarPair φ (δ_U W) x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
  intro φ W
  have emb := kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
  have dif := kp_cont_actual_sector_test_differential_descent F ζ hζ μG hμG U R hR P H realization
  let K := scalarSupport φ.val ∪ tsupport (normSquare W.val)
  have hK : IsCompact K := φ.property.2.2.union W.property.2
  obtain ⟨n,C,_,_,⟨Q⟩⟩ := kp_cont_actual_sector_finite_support_partition F ζ hζ U R P H K Set.univ
    hK isOpen_univ (Set.subset_univ _)
  let η : Fin n → RealSmoothCutoff F ζ hζ U R P H := fun i => multiplierCutoff (Q.multiplier i) (Q.smooth i)
  let Z : Fin n → T_U F ζ hζ U R P H := fun i => cotangentMultiply (η i) W
  have hsum : ∑ i, Z i = W := by
    apply Subtype.ext
    apply Subtype.ext
    funext a y
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (∑ i, (cutoffLift (η i) a y) • coefficient W.val a y) = coefficient W.val a y
    rw [← Finset.sum_smul]
    by_cases hw : coefficient W.val a y = 0
    · simp [hw]
    · have hx : q a y.val ∈ K := Or.inr (subset_tsupport _ (by
        change normSquare W.val (q a y.val) ≠ 0
        rw [normSquare_chart]
        exact pow_ne_zero 2 (nnnorm_ne_zero_iff.mpr hw)))
      have hpart := Q.partition _ (Q.contains_compact hx)
      have he : (∑ i, cutoffLift (η i) a y) = 1 := by
        simp only [cutoffLift, η, multiplierCutoff, ← Complex.ofReal_sum]
        rw [hpart, Complex.ofReal_one]
      rw [he, one_smul]
  have hloc (i : Fin n) :
      (∫ x, pair (D_U φ).val (Z i).val x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P) =
        ∫ x, scalarPair φ (δ_U (Z i)) x ∂KPContActualSectorCotangentL2.muU F ζ hζ U R P := by
    apply localized_green emb dif (C i) φ W (η i) (Q.compact_support i)
      (fun x hx => (Q.support_subset i hx).1) (Q.lift i) (Q.lift_support_subset i)
    intro x
    have hr := Q.lift_restriction i ⟨labeledA (placeEquiv F ζ hζ) x.val,x.property⟩
    exact hr
  have hleft : (fun x => ∑ i, pair (D_U φ).val (Z i).val x) = pair (D_U φ).val W.val := by
    funext x
    obtain ⟨a,y,rfl⟩ := base_covered (R := R) (P := P) (H := H) x
    simp only [pair_chart]
    rw [← inner_sum]
    have hc : (∑ i, coefficient (Z i).val a y) = coefficient W.val a y := by
      have he := congrArg (fun Z : T_U F ζ hζ U R P H => coefficient Z.val a y) hsum
      simpa only [map_sum, Submodule.coe_sum, Finset.sum_apply, coefficient] using he
    rw [hc]
  have hright : (fun x => ∑ i, scalarPair φ (δ_U (Z i)) x) = scalarPair φ (δ_U W) := by
    funext x
    obtain ⟨a,y,rfl⟩ := base_covered (R := R) (P := P) (H := H) x
    simp only [emb.scalar_pair_chart]
    rw [← inner_sum]
    have he := congrArg (fun f : S_U F ζ hζ U R P H => f.val a y) (congrArg δ_U hsum)
    simp only [map_sum, Submodule.coe_sum, Finset.sum_apply] at he
    rw [he]
  rw [← hleft, ← hright, integral_finsetSum _ (fun i _ => emb.cotangent_pair_integrable _ _),
    integral_finsetSum _ (fun i _ => emb.scalar_pair_integrable _ _)]
  exact Finset.sum_congr rfl (fun i _ => hloc i)

theorem kp_cont_actual_sector_global_green
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (μG : Measure (KPMsFixedHaarDisintegration.Cover F ζ hζ)) (hμG : μG.IsHaarMeasure)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (hR : R.adelicHaar = μG)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H) :
    KPContActualSectorGlobalGreen.Properties (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H) := by
  have emb := kp_cont_actual_sector_test_embeddings F ζ hζ μG hμG U R hR P H realization
  have hgi := kp_cont_actual_sector_global_green_equation
    F ζ hζ μG hμG U R hR P H realization
  have hgreen : ∀ (φ : S_U F ζ hζ U R P H) (W : T_U F ζ hζ U R P H),
      inner ℂ (j (D_U φ)) (j W) = inner ℂ (iota φ) (iota (δ_U W)) := by
    intro φ W
    rw [emb.cotangent_inner (D_U φ) W, emb.scalar_inner φ (δ_U W)]
    exact hgi φ W
  refine
    { cotangent_pair_integrable := fun φ W => emb.cotangent_pair_integrable (D_U φ) W
      scalar_pair_integrable := fun φ W => emb.scalar_pair_integrable φ (δ_U W)
      local_cotangent_pair_integrable := fun a φ W =>
        KPTestL2.integrable_pairing a.liftedMeasure
          (localCoefficient a (D_U φ).val) (localCoefficient a W.val)
          (emb.cotangent_local_memLp a (D_U φ)) (emb.cotangent_local_memLp a W)
      local_scalar_pair_integrable := fun a φ W =>
        KPTestL2.integrable_pairing a.liftedMeasure
          (localScalarCoefficient a φ) (localScalarCoefficient a (δ_U W))
          (emb.scalar_local_memLp a φ) (emb.scalar_local_memLp a (δ_U W))
      green_integral := fun φ W => hgi φ W
      green := fun φ W => hgreen φ W
      iota_injective := emb.iota_injective
      j_injective := emb.j_injective
      formal_adjoint :=
        KPTestOperator.descend_formalAdjoint _ emb.iota_injective _ emb.j_injective
          _ _ hgreen
      laplacian_pairing := fun φ ψ => hgreen φ (D_U ψ)
      descended_laplacian_pairing := fun φ ψ =>
        KPTestGreenTransfer.laplacian_pairing _ emb.iota_injective _ emb.j_injective
          _ _ hgreen φ ψ }

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.Definitions
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)

abbrev rationalLift (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (σ : KPCuspArithmetic.PGL2 F) : Cover F ζ hζ :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ
      (Classical.choose (Matrix.ProjGenLinGroup.mk_surjective σ)))

def cuspEnd (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (j : Cusps A) (Y : ℝ) : Set (X F ζ hζ) :=
  P.projection U ⁻¹' endSet A j Y

def AdmissibleFrame (j : Cusps A) (Y : ℝ) (x : X F ζ hζ) (g : Cover F ζ hζ) : Prop :=
  KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g = x ∧
    ∃ (a : KPSmoothActualFlowData.GInfinity F) (p : KPCuspCharts.Cross F)
      (t : ℝ) (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup),
      KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
      KPMsFixedHaarDisintegration.archBasepoint F a =
        KPCuspSiegel.action F ((A.cuspAtlas j.1).representative j.2)
          (KPCuspCharts.toArch F (p,t)) ∧
      g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a *
        (A.representative j.1).val * KPSmoothLocalQuotientCharts.centreMap F ζ hζ ε * u.val.val

end DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspFrames.CoveredLifts
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames
open KPAdelicCoverRestrictedProduct
open KPMsGreenFlux
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
private theorem projection_compare (g : Cover F ζ hζ) (w : NumberField.InfinitePlace F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w =
      Matrix.ProjGenLinGroup.map
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom
        (KPCuspGenuineMonodromy.archProjection F ζ hζ g w) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (splitScalarSubgroup F ζ hζ) g
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _ (projection F ζ hζ g)) =
    Matrix.ProjGenLinGroup.map _ (Matrix.ProjGenLinGroup.mk (matrixEval F (Sum.inl w) (projection F ζ hζ g)))
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.GeneralLinearGroup.map_comp]
  rfl

theorem arch_finite_factorization (g : Cover F ζ hζ) :
    ∃ (a : KPSmoothActualFlowData.GInfinity F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ),
      g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e, he, _, _, hker, _, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  let p := e.symm g
  have hp : g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ p.1 * p.2.val := by
    exact (e.apply_symm_apply g).symm.trans (he p.1 p.2)
  have hc : p.2.val ∈ KPFiniteCuspAtlas.FiniteCover F ζ hζ := by
    have h : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ p.2.val = 1 :=
      MonoidHom.mem_ker.mp (hker.symm ▸ p.2.property)
    change KPCuspGenuineMonodromy.archProjection F ζ hζ p.2.val = 1
    funext w
    have hw := congrFun h w
    rw [projection_compare] at hw
    let eqv := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have hh := congrArg (Matrix.ProjGenLinGroup.map eqv.symm.toRingHom) hw
    dsimp only [eqv] at hh
    simpa only [← MonoidHom.comp_apply, ← Matrix.ProjGenLinGroup.map_comp,
      RingEquiv.symm_toRingHom_comp_toRingHom, Matrix.ProjGenLinGroup.map_id,
      MonoidHom.id_apply, map_one, Pi.one_apply] using hh
  exact ⟨p.1, ⟨p.2.val, hc⟩, hp⟩

def archRational (σ : KPCuspArithmetic.PGL2 F) : KPSmoothActualFlowData.GInfinity F :=
  fun v => Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map v.embedding σ.out)

private theorem rationalLift_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk m) =
      scalarQuotient F ζ hζ (rationalHom F ζ hζ m) := by
  let n := Classical.choose (Matrix.ProjGenLinGroup.mk_surjective (Matrix.ProjGenLinGroup.mk m))
  have hn : Matrix.ProjGenLinGroup.mk n = Matrix.ProjGenLinGroup.mk m :=
    Classical.choose_spec (Matrix.ProjGenLinGroup.mk_surjective (Matrix.ProjGenLinGroup.mk m))
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hn
  let φ := (scalarQuotient F ζ hζ).comp (rationalHom F ζ hζ)
  have hscalar : φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 :=
    KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ ⟨z, rfl⟩
  change φ n = φ m
  rw [← hz, map_mul, hscalar, mul_one]

private theorem rationalLift_archProjection (σ : KPCuspArithmetic.PGL2 F) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ (rationalLift F ζ hζ σ) = archRational F σ := by
  have hs : σ = Matrix.ProjGenLinGroup.mk σ.out := (Quotient.out_eq σ).symm
  rw [hs, rationalLift_mk]
  funext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (projection F ζ hζ (rationalSection F ζ hζ σ.out))) = _
  rw [projection_rationalSection]
  have hmap : (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
      ((adeleEval F (Sum.inl w)).comp (algebraMap F (Adeles F))) = w.embedding := by
    ext x
    change NumberField.InfinitePlace.Completion.extensionEmbedding w
      (algebraMap F (NumberField.InfiniteAdeleRing F) x w) = _
    rw [NumberField.InfiniteAdeleRing.algebraMap_apply]
    simp
  change Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ σ.out)) = _
  simp only [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
  rw [RingHom.comp_assoc, hmap]
  unfold archRational
  simp only [MonoidHom.comp_apply]
  rw [← Matrix.ProjGenLinGroup.map_mk, ← Matrix.ProjGenLinGroup.map_mk]
  exact congrArg (Matrix.ProjGenLinGroup.map w.embedding)
    (Quotient.out_eq (Matrix.ProjGenLinGroup.mk σ.out)).symm

private theorem finiteProjection_local_infinite (v : NumberField.InfinitePlace F)
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl v)) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (scalarQuotient F ζ hζ (localInjection F ζ hζ (Sum.inl v) g)) = 1 := by
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g))) = 1
  have he : Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
      (restrictedProjection F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g)) = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    apply Subtype.ext
    funext q
    have h := restrictedProjection_eval F ζ hζ (localToRestricted F ζ hζ (Sum.inl v) g) (Sum.inr q)
    have hn : localToRestricted F ζ hζ (Sum.inl v) g (Sum.inr q) = 1 := by
      exact RestrictedProduct.mulSingle_eq_of_ne' _ _ (by simp)
    rw [hn, map_one] at h
    convert congrArg (fun m => m i j) h using 1
    · rfl
    · by_cases hij : i = j <;> subst_vars <;> simp [*] <;> rfl
  rw [he, map_one]

private theorem finiteProjection_insertion (a : KPSmoothActualFlowData.GInfinity F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) = 1 := by
  unfold KPSmoothActualFlowData.archimedeanInsertion
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def, finiteProjection_local_infinite]
  simp

private theorem finiteProjection_rationalLift (σ : KPCuspArithmetic.PGL2 F) :
    KPCuspGenuineMonodromy.finiteProjection F ζ hζ
      (rationalLift F ζ hζ σ) = KPFiniteComponents.diagonal F σ := by
  obtain ⟨m, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective σ
  rw [rationalLift_mk]
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (RingHom.snd _ _)
    (projection F ζ hζ (rationalHom F ζ hζ m))) = _
  exact congrArg (fun k => Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) k))
      (projection_rationalSection F ζ hζ m)

theorem rationalLift_finite_factor (γ : KPCuspArithmetic.PGL2 F) :
    ∃ ε : rootsOfUnity 3 F,
      rationalLift F ζ hζ γ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ) *
        ((KPCuspGenuineMonodromy.central F ζ hζ ε *
          KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) : KPFiniteCuspAtlas.FiniteCover F ζ hζ) := by
  obtain ⟨a, s, hs⟩ := arch_finite_factorization F ζ hζ (rationalLift F ζ hζ γ)
  have ha : a = archRational F γ := by
    have h := congrArg (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ) hs
    have hf : PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ s.val = 1 := by
      funext w
      rw [projection_compare]
      have hh := MonoidHom.mem_ker.mp s.property
      rw [hh]
      exact map_one _
    rw [map_mul, hf, mul_one, rationalLift_archProjection] at h
    change archRational F γ = PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a) at h
    rw [PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion] at h
    exact h.symm
  subst a
  have hp := congrArg (KPCuspGenuineMonodromy.finiteProjection F ζ hζ) hs
  simp only [finiteProjection_rationalLift, map_mul, finiteProjection_insertion, one_mul] at hp
  have hf : KPCuspGenuineMonodromy.finiteBase F ζ hζ s =
      KPCuspGenuineMonodromy.finiteBase F ζ hζ (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) := by
    rw [← MonoidHom.comp_apply, (KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.2.2.1]
    exact hp.symm
  have hm : s * (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)⁻¹ ∈
      (KPCuspGenuineMonodromy.central F ζ hζ).range := by
    rw [(KPCuspGenuineMonodromy.finite_cover_exact F ζ hζ).2.1, MonoidHom.mem_ker,
      map_mul, map_inv, hf, mul_inv_cancel]
  obtain ⟨ε, hε⟩ := hm
  refine ⟨ε, ?_⟩
  have he : s = KPCuspGenuineMonodromy.central F ζ hζ ε *
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ := by
    rw [hε]
    group
  exact hs.trans (congrArg (fun c : KPFiniteCuspAtlas.FiniteCover F ζ hζ =>
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ) * c.val) he)

 theorem insertion_commutes (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  obtain ⟨e, he, _, _, hker, _, _⟩ := PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  have hc : c.val ∈ PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ := by
    rw [← hker, MonoidHom.mem_ker]
    funext w
    rw [projection_compare]
    have h := MonoidHom.mem_ker.mp c.property
    rw [h]
    exact map_one _
  exact RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ a ⟨c.val, hc⟩

private theorem central_comm (ε : rootsOfUnity 3 F) (c : KPFiniteCuspAtlas.FiniteCover F ζ hζ) :
    KPCuspGenuineMonodromy.central F ζ hζ ε * c = c * KPCuspGenuineMonodromy.central F ζ hζ ε := by
  apply Subtype.ext
  exact (Subgroup.mem_center_iff.mp
    (pglCentralInjection_central F ζ hζ ⟨ε, rfl⟩) c).symm

private theorem projective_action_mk (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (q : KPArch.H3) :
    KPArch.action (Matrix.ProjGenLinGroup.mk g).out q = KPArch.action g q := by
  have he : Matrix.ProjGenLinGroup.mk (Matrix.ProjGenLinGroup.mk g).out =
      Matrix.ProjGenLinGroup.mk g := Quotient.out_eq _
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  calc
    _ = KPArch.action ((Matrix.ProjGenLinGroup.mk g).out *
        Matrix.GeneralLinearGroup.scalar (Fin 2) u) q := by
      rw [(KPArch.action_laws _ _ _).2, KPArch.scalar_action]
    _ = KPArch.action g q := congrArg (fun k => KPArch.action k q) hu

 theorem archBasepoint_rational_mul (γ : KPCuspArithmetic.PGL2 F)
    (a : KPSmoothActualFlowData.GInfinity F) :
    KPMsFixedHaarDisintegration.archBasepoint F (archRational F γ * a) =
      KPCuspSiegel.action F γ (KPMsFixedHaarDisintegration.archBasepoint F a) := by
  have he : γ = Matrix.ProjGenLinGroup.mk γ.out := (Quotient.out_eq γ).symm
  conv_rhs => rw [he, KPCuspSiegel.action_mk]
  funext i
  change KPArch.action ((archRational F γ * a) (KPCusp.complexPlace F i)).out (0,0) = _
  have hm : ∀ g h : Matrix.ProjGenLinGroup (Fin 2) ℂ,
      KPArch.action (g * h).out (0,0) = KPArch.action g.out (KPArch.action h.out (0,0)) := by
    intro g h
    have he : g * h = Matrix.ProjGenLinGroup.mk (g.out * h.out) := by
      rw [map_mul]
      exact congrArg₂ (· * ·) (Quotient.out_eq g).symm (Quotient.out_eq h).symm
    rw [he, projective_action_mk, (KPArch.action_laws _ _ _).2]
  change KPArch.action (archRational F γ (KPCusp.complexPlace F i) *
    a (KPCusp.complexPlace F i)).out (0,0) = _
  rw [hm]
  exact congrArg (fun k => k (KPArch.action (a (KPCusp.complexPlace F i)).out (0,0)))
    (funext (fun q => projective_action_mk _ q))

variable {F ζ hζ}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable (A : KPFiniteCuspAtlas.Atlas F ζ hζ hF U)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)

theorem spherical_cusp_representative (j : Cusps A) (Y : ℝ)
    (x : X F ζ hζ) (hx : x ∈ cuspEnd A P j Y) :
    ∃ (p : KPCuspCharts.Cross F) (t : ℝ),
      KPMsFixedHaarDisintegration.logHeight (F := F) Y < t ∧
      P.projection (U) x = Quotient.mk _
        (KPCuspSiegel.action F
          ((A.cuspAtlas j.1).representative j.2)
          (KPCuspCharts.toArch F (p,t)),
          A.representative j.1) := by
  obtain ⟨z, hz, he⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hz
  obtain ⟨v, hv, rfl⟩ := hq
  let hd := KPCuspCharts.positive_dimension F hF
  let c := (KPCuspCharts.toArchHomeomorph F hd).symm v
  have hc : KPCuspCharts.toArch F c = v :=
    (KPCuspCharts.toArchHomeomorph F hd).apply_symm_apply v
  refine ⟨c.1, c.2, ?_, ?_⟩
  · change KPMsFixedHaarDisintegration.logHeight (F := F) Y <
      KPCuspLogShape.meanHeight _ v at hv
    rw [← hc, KPCuspCharts.toArch_meanHeight F hd] at hv
    exact hv
  · rw [← he, ← hc]
    rfl

theorem cuspLift_exists (j : Cusps A) (Y : ℝ)
    (x : X F ζ hζ) (hx : x ∈ cuspEnd A P j Y) :
    ∃ g : Cover F ζ hζ,
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g = x ∧
      AdmissibleFrame A j Y x g := by
  obtain ⟨p, t, ht, hx'⟩ := spherical_cusp_representative A P j Y x hx
  obtain ⟨a, c, hc⟩ := arch_finite_factorization F ζ hζ (Quotient.out x)
  have hqx : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val) = x := by
    rw [← hc]
    exact Quotient.out_eq x
  have he := (P.formula (U) a c).symm.trans
    ((congrArg (P.projection (U)) hqx).trans hx')
  obtain ⟨γ, ε, u, ha, hf⟩ := Quotient.exact he
  change A.representative j.1 =
    KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
      KPCuspGenuineMonodromy.central F ζ hζ ε * c * u.val at hf
  obtain ⟨η, hγ⟩ := rationalLift_finite_factor F ζ hζ γ
  let a' := archRational F γ * a
  let ε' := η * ε⁻¹
  let u' : U.toOpenSubgroup := u⁻¹
  let g' := rationalLift F ζ hζ γ * Quotient.out x
  have hgx : KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g' = x := by
    change Quotient.mk (QuotientGroup.rightRel
      (KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ)) _ = _
    rw [← Quotient.out_eq x]
    apply Quotient.sound
    have hrat : rationalLift F ζ hζ γ ∈ KPSmoothLocalQuotientCharts.rationalSubgroup F ζ hζ := by
      let m := Classical.choose (Matrix.ProjGenLinGroup.mk_surjective γ)
      exact ⟨KPRationalAdelicSplitting.rationalPGLQuotient F m,
        KPRationalAdelicSplitting.rationalPGLHom_mk F ζ hζ m⟩
    exact ⟨⟨rationalLift F ζ hζ γ, hrat⟩, rfl⟩
  refine ⟨g', hgx, hgx, a', p, t, ε', u', ht, ?_, ?_⟩
  · rw [archBasepoint_rational_mul]
    exact ha.symm
  · change rationalLift F ζ hζ γ * Quotient.out x = _
    rw [hc, hγ]
    have hm := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
    change _ = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ * a) * _ * _ * _
    rw [hm]
    rw [mul_assoc, ← mul_assoc
      ((KPCuspGenuineMonodromy.central F ζ hζ η * KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ) :
        KPFiniteCuspAtlas.FiniteCover F ζ hζ).val,
      (insertion_commutes F ζ hζ a _).symm.eq]
    have hfin : KPCuspGenuineMonodromy.central F ζ hζ η *
        KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c =
        A.representative j.1 *
          KPCuspGenuineMonodromy.central F ζ hζ ε' * (u⁻¹).val := by
      calc
        _ = KPCuspGenuineMonodromy.central F ζ hζ η *
          KPCuspGenuineMonodromy.central F ζ hζ ε⁻¹ *
          A.representative j.1 * (u⁻¹).val := by
            rw [hf, map_inv]
            rw [← central_comm F ζ hζ ε (KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ)]
            change _ = _ * _ * _ * (u.val)⁻¹
            group
        _ = _ := by
          rw [← map_mul, central_comm]
    have hfin' := congrArg Subtype.val hfin
    dsimp only [a', ε', u'] at *
    simp only [Subgroup.coe_mul] at hfin'
    change _ = _ at hfin'
    simpa only [mul_assoc, Subgroup.coe_mul, KPCuspGenuineMonodromy.central,
      MonoidHom.codRestrict_apply, KPSmoothLocalQuotientCharts.centreMap] using congrArg
      (fun k : Cover F ζ hζ => KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (archRational F γ) *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * k) hfin'
end DedekindZetaZeroFree.KPMsGreenFlux.ActualFrames

end

end
