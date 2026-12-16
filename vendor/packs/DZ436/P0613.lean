-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0523
public import DZ436.P0567
public import DZ436.P0597
public import DZ436.P0586
public import DZ436.P0609
public import DZ436.P0558
public import DZ436.P0595
public import DZ436.P0599
public import DZ436.P0607
public import DZ436.P0507
public import DZ436.P0583
public import DZ436.P0395
public import DZ436.P0460
public import DZ436.P0535
public import DZ436.P0600

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.DifferentialWords
section








noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageWord
open KPLiteralRaw KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
open KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_word_chart_jets → native_word_chart_jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

theorem translated_word_continuous
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact (K : Set (KPLiteralRaw.G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (u : KPLiteralRaw.G F ζ hζ → ℂ)
    (hu : Smooth F ζ hζ u) (w : List (Fin (groupDimension F))) (g : KPLiteralRaw.G F ζ hζ) :
    Continuous (fun k : K => actualRightWord F ζ hζ w (fun a => u (a*k.val)) g) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : IsFiniteMeasureOnCompacts μ := ⟨fun _ _ => measure_lt_top μ _⟩
  obtain ⟨m,c,j,hword⟩ := native_word_chart_jets F ζ hζ w
  let D := archDomain F
  have hD : IsOpen D := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  have hb : archBase F ∈ D := by simp [D, archBase, archDomain]
  have hs (k : K) : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u ((a*archChart F ζ hζ x)*k.val)) D :=
    fun a => ArchRegularity.right_translate_arch_slice_smooth F ζ hζ u hu a k.val
  let J (i : Fin m) (k : K) := iteratedFDeriv ℝ (j i).1
    (fun x => u ((g*archChart F ζ hζ x)*k.val)) (archBase F) (j i).2
  have hc (i : Fin m) : Continuous (J i) := by
    have hj := ArchRegularity.continuous_parameter_arch_spatial_jets
      F ζ hζ u hu g (fun k : K => k.val) continuous_subtype_val (j i).1
    have hh : Continuous (fun k : K => iteratedFDeriv ℝ (j i).1
        (fun x => u ((g*archChart F ζ hζ x)*k.val)) (archBase F)) := by
      rw [← continuousOn_univ]
      exact hj.comp (continuous_const.prodMk continuous_id).continuousOn
        (by intro k hk; exact ⟨hb,hk⟩)
    have hv := hh.eval_const (j i).2
    simpa only [J,iteratedFDerivWithin_of_isOpen _ hD hb] using hv
  have hfun : (fun k : K => actualRightWord F ζ hζ w (fun a => u (a*k.val)) g) =
      fun k => ∑ i, c i * J i k := by
    funext k
    exact hword (fun a => u (a*k.val)) (hs k) g
  rw [hfun]
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hc i))

theorem word_average
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact (K : Set (KPLiteralRaw.G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (u : KPLiteralRaw.G F ζ hζ → ℂ)
    (hu : Smooth F ζ hζ u) (w : List (Fin (groupDimension F))) (g : KPLiteralRaw.G F ζ hζ) :
    actualRightWord F ζ hζ w (ResidualRawAverage.average F ζ hζ K μ u) g =
      ∫ k : K, actualRightWord F ζ hζ w (fun a => u (a*k.val)) g ∂μ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : IsFiniteMeasureOnCompacts μ := ⟨fun _ _ => measure_lt_top μ _⟩
  obtain ⟨m,c,j,hword⟩ := native_word_chart_jets F ζ hζ w
  let D := archDomain F
  have hD : IsOpen D := KPGlobalTorusBorelTwistCompatibility.groupArchDomain_open F
  have hb : archBase F ∈ D := by simp [D, archBase, archDomain]
  have hav := (ResidualRawAverage.average_smooth F ζ hζ K hK μ u hu).2.1
  rw [hword _ hav]
  have hs (k : K) : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => u ((a*archChart F ζ hζ x)*k.val)) D :=
    fun a => ArchRegularity.right_translate_arch_slice_smooth F ζ hζ u hu a k.val
  let J (i : Fin m) (k : K) := iteratedFDeriv ℝ (j i).1
    (fun x => u ((g*archChart F ζ hζ x)*k.val)) (archBase F) (j i).2
  have hc (i : Fin m) : Continuous (J i) := by
    have hj := ArchRegularity.continuous_parameter_arch_spatial_jets
      F ζ hζ u hu g (fun k : K => k.val) continuous_subtype_val (j i).1
    have hh : Continuous (fun k : K => iteratedFDeriv ℝ (j i).1
        (fun x => u ((g*archChart F ζ hζ x)*k.val)) (archBase F)) := by
      rw [← continuousOn_univ]
      exact hj.comp (continuous_const.prodMk continuous_id).continuousOn
        (by intro k hk; exact ⟨hb,hk⟩)
    have hv := hh.eval_const (j i).2
    simpa only [J,iteratedFDerivWithin_of_isOpen _ hD hb] using hv
  have hi (i : Fin m) : Integrable (J i) μ :=
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (i : Fin m) : iteratedFDeriv ℝ (j i).1
      (fun x => ResidualRawAverage.average F ζ hζ K μ u (g*archChart F ζ hζ x))
      (archBase F) (j i).2 = ∫ k : K, J i k ∂μ := by
    have hh := ResidualConvolutionJets.compact_convolution_arch_jets F ζ hζ K hK μ (1 : C(K,ℂ)) u hu g (j i).1 (archBase F) hb
    simp only [compactConvolution,ContinuousMap.one_apply,one_mul] at hh
    rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (s := archDomain F) (j i).1 hD hb] at hh
    simp_rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (s := archDomain F) (j i).1 hD hb] at hh
    change iteratedFDeriv ℝ (j i).1 (fun x => ∫ k:K,u ((g*archChart F ζ hζ x)*k.val) ∂μ) (archBase F) (j i).2 = _
    rw [hh,ContinuousMultilinearMap.integral_apply]
    · have hj := ArchRegularity.continuous_parameter_arch_spatial_jets F ζ hζ u hu g (fun k:K => k.val) continuous_subtype_val (j i).1
      have ht : Continuous (fun k:K => iteratedFDeriv ℝ (j i).1 (fun x => u ((g*archChart F ζ hζ x)*k.val)) (archBase F)) := by
        rw [← continuousOn_univ]
        exact hj.comp (continuous_const.prodMk continuous_id).continuousOn (by intro k hk; exact ⟨hb,hk⟩)
      simpa only [iteratedFDerivWithin_of_isOpen _ hD hb] using ht.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_mul (c i))]
  apply integral_congr_ae
  filter_upwards with k
  exact (hword (fun a => u (a*k.val)) (hs k) g).symm

end DedekindZetaZeroFree.FourierContinuation.ResidualAverageWord

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.Casimir
section






noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageCasimir
open KPLiteralRaw KPGlobalResidualConstruction KPContActualSphericalRightFieldIdentification
open ResidualAverageWord
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming nativeIndex → nativeIndex
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming native_second_word → native_second_word
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩
theorem casimir_average
    (K : Subgroup (KPLiteralRaw.G F ζ hζ)) (hK : IsCompact (K : Set (KPLiteralRaw.G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (u : KPLiteralRaw.G F ζ hζ → ℂ)
    (hu : Smooth F ζ hζ u) (g : KPLiteralRaw.G F ζ hζ) :
    KPMsGreenFlux.casimir F ζ hζ (ResidualRawAverage.average F ζ hζ K μ u) g =
      ∫ k : K, KPMsGreenFlux.casimir F ζ hζ (fun a => u (a*k.val)) g ∂μ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D (v : NumberField.InfinitePlace F) (i j : Fin 6) (k : K) :=
    KPMsGreenFlux.rightDerivative F ζ hζ v i
      (KPMsGreenFlux.rightDerivative F ζ hζ v j (fun a => u (a*k.val))) g
  have hi (v) (i j : Fin 6) : Integrable (D v i j) μ := by
    have hc := translated_word_continuous F ζ hζ K hK μ u hu
      [nativeIndex F (v,i),nativeIndex F (v,j)] g
    simp_rw [native_second_word] at hc
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (v) (i j : Fin 6) : KPMsGreenFlux.rightDerivative F ζ hζ v i
      (KPMsGreenFlux.rightDerivative F ζ hζ v j (ResidualRawAverage.average F ζ hζ K μ u)) g =
      ∫ k, D v i j k ∂μ := by
    simpa only [native_second_word,D] using word_average F ζ hζ K hK μ u hu
      [nativeIndex F (v,i),nativeIndex F (v,j)] g
  have hslot (v) : Integrable (fun k => -((1:ℂ)/4) * (D v 0 0 k-D v 1 1 k+
      2*(D v 2 4 k+D v 4 2 k-D v 3 5 k-D v 5 3 k))) μ :=
    (((hi v 0 0).sub (hi v 1 1)).add
      (((((hi v 2 4).add (hi v 4 2)).sub (hi v 3 5)).sub (hi v 5 3)).const_mul 2)).const_mul _
  unfold KPMsGreenFlux.casimir
  simp_rw [he]
  change (∑ v, -((1:ℂ)/4)*((∫k,D v 0 0 k ∂μ)-(∫k,D v 1 1 k ∂μ)+
    2*((∫k,D v 2 4 k ∂μ)+(∫k,D v 4 2 k ∂μ)-(∫k,D v 3 5 k ∂μ)-(∫k,D v 5 3 k ∂μ)))) =
    ∫k,∑v,-((1:ℂ)/4)*(D v 0 0 k-D v 1 1 k+2*(D v 2 4 k+D v 4 2 k-D v 3 5 k-D v 5 3 k)) ∂μ
  rw [integral_finsetSum _ (fun v _ => hslot v)]
  apply Finset.sum_congr rfl
  intro v _
  have ia := integral_add ((hi v 0 0).sub (hi v 1 1))
    (((((hi v 2 4).add (hi v 4 2)).sub (hi v 3 5)).sub (hi v 5 3)).const_mul 2)
  have is0 := integral_sub (hi v 0 0) (hi v 1 1)
  have is1 := integral_sub (((hi v 2 4).add (hi v 4 2)).sub (hi v 3 5)) (hi v 5 3)
  have is2 := integral_sub ((hi v 2 4).add (hi v 4 2)) (hi v 3 5)
  have ia2 := integral_add (hi v 2 4) (hi v 4 2)
  simp only [Pi.sub_apply,Pi.add_apply] at ia is0 is1 is2 ia2
  rw [integral_const_mul,ia,is0,integral_const_mul,is1,is2,ia2]

end DedekindZetaZeroFree.FourierContinuation.ResidualAverageCasimir

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.SelfPairingVanishing
section






noncomputable section
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem integral_pairing_finite_left {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (f : ι → X → ℂ) (g : X → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, star (∑ i ∈ s, a i * f i x) * g x ∂μ) =
      ∑ i ∈ s, star (a i) * ∫ x, star (f i x) * g x ∂μ := by
  simp_rw [star_sum, star_mul, Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = ∫ x, star (a i) * (star (f i x) * g x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = _ := integral_const_mul _ _
  · intro i hi
    have hh := ((hf i hi).star.integrable_mul hg).const_mul (star (a i))
    convert hh using 1
    funext x
    simp only [Pi.mul_apply, Pi.star_apply]
    ring

theorem continuous_zero_of_pairing_self_zero [TopologicalSpace X]
    [μ.IsOpenPosMeasure] (f : X → ℂ) (hc : Continuous f) (hf : MemLp f 2 μ)
    (hz : (∫ x, star (f x) * f x ∂μ) = 0) : f = 0 := by
  have hi : inner ℂ (hf.toLp f) (hf.toLp f) = 0 := by
    calc
      inner ℂ (hf.toLp f) (hf.toLp f) = ∫ x, star (f x) * f x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]
        rw [RCLike.inner_apply]
        exact mul_comm _ _
      _ = 0 := hz
  have he : hf.toLp f = 0 := inner_self_eq_zero.mp hi
  have hae : f =ᵐ[μ] (0 : X → ℂ) := by
    apply (hf.toLp_eq_toLp_iff (MemLp.zero : MemLp (0 : X → ℂ) 2 μ)).mp
    simpa using he
  exact MeasureTheory.Measure.eq_of_ae_eq hae hc continuous_const

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
theorem original_zero_of_pairing_self_zero
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ) (f : smoothAllWordL2 R)
    (hz : (∫ x, star (f.val x) * f.val x ∂ R.quotientHaar) = 0) : f.val = 0 := by
  letI := (KPSmoothLocalQuotientCharts.quotient_full_support F ζ hζ R).1
  exact continuous_zero_of_pairing_self_zero R.quotientHaar f.val
    (f.property []).1.1 (f.property []).2 hz

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.WordPairing
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 abbrev leftPairingWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem finite_word_pairing
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f : ι → smoothAllWordL2 R) (g : smoothAllWordL2 R)
    (w : ι → List (KPSmoothActualFlowData.B F)) :
    (∫ x, star (∑ i ∈ s, a i * leftPairingWordDerivative (w i) (f i).val x) * g.val x ∂ R.quotientHaar) =
      ∑ i ∈ s, star (a i) * (-1 : ℂ)^(w i).length *
        ∫ x, star ((f i).val x) * leftPairingWordDerivative (w i).reverse g.val x ∂ R.quotientHaar := by
  rw [integral_pairing_finite_left R.quotientHaar s a _ g.val
    (fun i hi => ((f i).property (w i)).2) (g.property []).2]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := smooth_ordered_word_adjoint R (f i) g (w i) []
  simp only [List.append_nil, leftPairingWordDerivative, KPSmoothActualFlowData.wordDerivative] at hh
  rw [hh]
  ring

theorem finite_word_sum_zero_of_adjoint_pairings
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f : ι → smoothAllWordL2 R) (g : smoothAllWordL2 R)
    (w : ι → List (KPSmoothActualFlowData.B F))
    (hrep : ∀ x, g.val x = ∑ i ∈ s, a i * leftPairingWordDerivative (w i) (f i).val x)
    (horth : ∀ i ∈ s,
      (∫ x, star ((f i).val x) * leftPairingWordDerivative (w i).reverse g.val x ∂ R.quotientHaar) = 0) :
    g.val = 0 := by
  apply original_zero_of_pairing_self_zero R g
  have he := finite_word_pairing R s a f g w
  have hp : (∫ x, star (g.val x) * g.val x ∂ R.quotientHaar) =
      ∫ x, star (∑ i ∈ s, a i * leftPairingWordDerivative (w i) (f i).val x) * g.val x ∂ R.quotientHaar := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hrep x]
  apply hp.trans (he.trans ?_)
  apply Finset.sum_eq_zero
  intro i hi
  rw [horth i hi, mul_zero]

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.PairingKernel
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy KPGlobalResidualConstruction
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable {n : ℕ} (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (m : Fin n → ℕ)
variable (w : ∀ i, Fin (m i) → List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
variable (a : ∀ i, Fin (m i) → ℂ)
variable (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M R P H (U i))
 abbrev pairingKernelWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem finiteCenterSum_eq_zero_of_pairings
    (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ M R P H (U i))
    (hz : ∀ i j, KPContActualSmoothLineGluing.Represents F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j).val (z i j))
    (eig : ℂ)
    (he : ∀ i j g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) g =
      eig * KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j) g)
    (horth : ∀ i j, (∫ x,
      star (originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j) x) *
      pairingKernelWordDerivative F ζ hζ ((w i j).map (wordIndexEquiv F)).reverse
        (finiteCenterSum F ζ hζ M R P H U m w a Z) x ∂ R.quotientHaar) = 0) :
    finiteCenterSum F ζ hζ M R P H U m w a Z = 0 := by
  let total : smoothAllWordL2 R := ⟨finiteCenterSum F ζ hζ M R P H U m w a Z,
    finiteCenterSum_mem F ζ hζ M R P H U m w a Z z hz eig he⟩
  let fs : (Σ i, Fin (m i)) → smoothAllWordL2 R := fun ij =>
    ⟨originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U ij.1)) R P H (Z ij.1 ij.2), by
      let ff : KPMsClearedTruncationL2.smoothSpace F ζ hζ
          (ActualSectionLift.nativeLevel F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U ij.1))) :=
        ⟨originalScalar F ζ hζ _ R P H (Z ij.1 ij.2),
          originalScalar_mem_smoothSpace F ζ hζ _ R P H (Z ij.1 ij.2)⟩
      exact word_mem_smoothAllWordL2 R ff
        (represented_native_eigencenter_all_derivatives F ζ hζ M R P H (U ij.1)
          (Z ij.1 ij.2) (z ij.1 ij.2) (hz ij.1 ij.2) eig (he ij.1 ij.2)) []⟩
  exact finite_word_sum_zero_of_adjoint_pairings R Finset.univ
    (fun ij => a ij.1 ij.2) fs total
    (fun ij => (w ij.1 ij.2).map (wordIndexEquiv F))
    (by
      intro x
      simp only [total, fs, finiteCenterSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_sigma])
    (fun ij hij => horth ij.1 ij.2)

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.ConjugateWordPairing
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
 abbrev rightPairingWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem conjugate_pairing (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (f g : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ) :
    star (∫ q, star (f q) * g q ∂ R.quotientHaar) =
      ∫ q, star (g q) * f q ∂ R.quotientHaar := by
  rw [Complex.star_def, ←integral_conj]
  apply integral_congr_ae
  filter_upwards with q
  simp only [map_mul, starRingEnd_self_apply, mul_comm]

theorem finite_word_pairing_right
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (f : ι → smoothAllWordL2 R) (g : smoothAllWordL2 R)
    (w : ι → List (KPSmoothActualFlowData.B F)) :
    (∫ q, star (g.val q) * (∑ i ∈ s, a i * rightPairingWordDerivative (w i) (f i).val q) ∂ R.quotientHaar) =
      ∑ i ∈ s, a i * (-1 : ℂ)^(w i).length *
        ∫ q, star (rightPairingWordDerivative (w i).reverse g.val q) * (f i).val q ∂ R.quotientHaar := by
  have he := congrArg star (finite_word_pairing R s a f g w)
  rw [conjugate_pairing] at he
  simp only [star_sum, star_mul, star_star, star_pow, star_neg, star_one] at he
  simp only [conjugate_pairing] at he
  simpa only [mul_comm, mul_left_comm, mul_assoc] using he

end DedekindZetaZeroFree.FourierContinuation.ResidualWeakEnergy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.RightPairing
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped Classical NumberField BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy KPGlobalResidualConstruction
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable {n : ℕ} (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (m : Fin n → ℕ)
variable (w : ∀ i, Fin (m i) → List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
variable (a : ∀ i, Fin (m i) → ℂ)
variable (Z : ∀ i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M R P H (U i))
 abbrev rightCenterPairingWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem finiteCenterSum_pairing_right
    (z : ∀ i, Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ M R P H (U i))
    (hz : ∀ i j, KPContActualSmoothLineGluing.Represents F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j).val (z i j))
    (eig : ℂ)
    (he : ∀ i j g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) g =
      eig * KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j) g)
    (f : smoothAllWordL2 R) :
    (∫ q, star (f.val q) * finiteCenterSum F ζ hζ M R P H U m w a Z q ∂ R.quotientHaar) =
      ∑ i, ∑ j, a i j * (-1 : ℂ) ^ (w i j).length *
        ∫ q, star (rightCenterPairingWordDerivative F ζ hζ ((w i j).map (wordIndexEquiv F)).reverse f.val q) *
          originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U i))
            R P H (Z i j) q ∂ R.quotientHaar := by
  let centers (ij : Σ i, Fin (m i)) : smoothAllWordL2 R :=
    ⟨originalScalar F ζ hζ (KPContActualAllCuspSource.level F ζ hζ M R P H (U ij.1))
        R P H (Z ij.1 ij.2), by
      let c : KPMsClearedTruncationL2.smoothSpace F ζ hζ
          (ActualSectionLift.nativeLevel F ζ hζ
            (KPContActualAllCuspSource.level F ζ hζ M R P H (U ij.1))) :=
        ⟨_, originalScalar_mem_smoothSpace F ζ hζ _ R P H (Z ij.1 ij.2)⟩
      exact word_mem_smoothAllWordL2 R c
        (represented_native_eigencenter_all_derivatives F ζ hζ M R P H (U ij.1)
          (Z ij.1 ij.2) (z ij.1 ij.2) (hz ij.1 ij.2) eig (he ij.1 ij.2)) []⟩
  have hp := finite_word_pairing_right R Finset.univ
    (fun ij : Σ i, Fin (m i) => a ij.1 ij.2) centers f
    (fun ij => (w ij.1 ij.2).map (wordIndexEquiv F))
  simpa only [centers, Fintype.sum_sigma, finiteCenterSum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, List.length_map] using hp

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SectionGradientAndEnergy
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSectionGradient
open KPContSectorSmoothFramesSupport KPContActualSectorCutoffGraphLimit
open _root_.DedekindZetaZeroFree.KPContThreeL2CotangentHelpers renaming smoothGradient → KPContThreeL2CotangentHelpers.smoothGradient
open _root_.DedekindZetaZeroFree.KPContThreeL2CotangentHelpers renaming arch_coframe_norm → KPContThreeL2CotangentHelpers.arch_coframe_norm
open _root_.DedekindZetaZeroFree.KPContThreeL2CotangentHelpers renaming coframe_reindex → KPContThreeL2CotangentHelpers.coframe_reindex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem gradient_norm_component (Z : smoothSections F ζ hζ U R P H)
    (i : Fin (H.atlas U).componentCount) (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    (KPContActualCotangentMeasurableFamilies.normSquare (gradient Z)
      ((H.atlas U).components ⟨i,Quotient.mk _ x⟩) : ℝ) =
      KPContActualChamberOutgoingAdapter.covariantNorm (KPCuspLogShape.dimension F) 1
        (Z.val i).val x ^ 2 := by
  have hh := KPContThreeL2CotangentHelpers.smoothGradient_at_arch Z.val Z.property i x
  change (KPContActualCotangentMeasurableFamilies.normSquare (gradient Z)
    ((H.atlas U).components ⟨i,Quotient.mk _ x⟩) : ℝ) = _ at hh
  rw [hh]
  have hr := KPContThreeL2CotangentHelpers.coframe_reindex
    (KPContCotangentActualOverlap.d F) (KPCuspLogShape.dimension F)
    (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1.symm (Z.val i).val x
  exact hr.trans (KPContThreeL2CotangentHelpers.arch_coframe_norm _ _ (Z.property i) _)
theorem finite_component_eq
    (x : KPCuspGenuineMonodromy.SymmetricSpace F)
    (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)
    (i : Fin (H.atlas U).componentCount) (γ : KPCuspArithmetic.PGL2 F)
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hc : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c =
      KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i * u) :
    (Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U) (x,c)) =
      (H.atlas U).components ⟨i,Quotient.mk _ (γ • x)⟩ := by
  rw [(H.atlas U).components_formula]
  apply Quotient.sound
  refine ⟨γ,ε⁻¹,u⁻¹,rfl,?_⟩
  have he := KPAdelicCoverRestrictedProduct.pglCentralInjection_central F ζ hζ ⟨ε,rfl⟩
  have hcomm : KPCuspGenuineMonodromy.central F ζ hζ ε *
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ =
      KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
        KPCuspGenuineMonodromy.central F ζ hζ ε := by
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.mp he _).symm
  change (H.atlas U).representative i = _
  rw [map_inv]
  have ht : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ *
      (KPCuspGenuineMonodromy.central F ζ hζ ε)⁻¹ =
      (KPCuspGenuineMonodromy.central F ζ hζ ε)⁻¹ *
        KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ := by
    exact (Commute.symm hcomm).inv_right.eq
  rw [ht, mul_assoc _ _ c, hc]
  change (H.atlas U).representative i =
    (KPCuspGenuineMonodromy.central F ζ hζ ε)⁻¹ *
      (KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i * u.val) * u.val⁻¹
  group
theorem covariantNorm_unit_mul (n : ℕ) (f : KPArch.Space n → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ) (hc : ‖c‖ = 1) (x : KPArch.Space n) :
    KPContActualChamberOutgoingAdapter.covariantNorm n 1 (fun y => c * f y) x =
      KPContActualChamberOutgoingAdapter.covariantNorm n 1 f x := by
  unfold KPContActualChamberOutgoingAdapter.covariantNorm
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  have hd : KPContActualChamberOutgoingAdapter.frameDerivative n v (fun y => c*f y) x =
      c * KPContActualChamberOutgoingAdapter.frameDerivative n v f x := by
    unfold KPContActualChamberOutgoingAdapter.frameDerivative
    rw [fderiv_const_mul (hf.differentiable (by simp) x)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hd,norm_mul,hc,one_mul]
theorem finite_slice (Z : smoothSections F ζ hζ U R P H)
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ)
    (i : Fin (H.atlas U).componentCount) (γ : KPCuspArithmetic.PGL2 F)
    (ε : rootsOfUnity 3 F) (u : U.toOpenSubgroup)
    (hc : KPCuspGenuineMonodromy.finiteRationalLift F ζ hζ γ * c =
      KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative i * u) :
    ResidualSphericalGeometry.originalScalar F ζ hζ U R P H Z
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        (Z.val i).val (γ • KPMsFixedHaarDisintegration.archBasepoint F a) := by
  let f := (smoothS F ζ hζ U R P H).symm Z
  have hz : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H f.val = Z.val :=
    congrArg Subtype.val ((smoothS F ζ hζ U R P H).apply_symm_apply Z)
  change f.val.val _ = _
  rw [KPContSectorScalarLineAlgebra.group_lift_formula,
    ← (KPContSectorScalarLineAlgebra.J F ζ hζ U f.val).property.1 _ _ γ,
    hc, (KPContSectorScalarLineAlgebra.J F ζ hζ U f.val).property.2.2,
    KPContSectorScalarLineAlgebra.J_apply,
    phase_lift_formula F ζ hζ U R P H, hz]
  rfl
theorem covariantNorm_rational (f : KPCuspGenuineMonodromy.SymmetricSpace F → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (γ : KPCuspArithmetic.PGL2 F)
    (x : KPCuspGenuineMonodromy.SymmetricSpace F) :
    KPContActualChamberOutgoingAdapter.covariantNorm (KPCuspLogShape.dimension F) 1
      (fun y => f (γ • y)) x ^ 2 =
      KPContActualChamberOutgoingAdapter.covariantNorm (KPCuspLogShape.dimension F) 1 f (γ • x)^2 := by
  obtain ⟨A,hA⟩ := Matrix.ProjGenLinGroup.mk_surjective γ
  let g := fun j => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F j).embedding A
  have ha (y : KPCuspGenuineMonodromy.SymmetricSpace F) :
      KPArch.productAction (KPCuspLogShape.dimension F) g y = γ • y := by
    change _ = KPCuspSiegel.action F _ y
    rw [←hA,KPCuspSiegel.action_mk]
    rfl
  simpa only [ha] using ResidualSphericalMetric.covariantNorm_pullback
    (KPCuspLogShape.dimension F) f hf g x
def groupEnergy (f : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) : ℝ :=
  ∑ w : NumberField.InfinitePlace F,
    ((‖KPMsGreenFlux.rightDerivative F ζ hζ w 0 f g‖^2 +
      ‖KPMsGreenFlux.rightDerivative F ζ hζ w 1 f g‖^2)/4 +
    (‖KPMsGreenFlux.rightDerivative F ζ hζ w 2 f g‖^2 +
      ‖KPMsGreenFlux.rightDerivative F ζ hζ w 3 f g‖^2 +
      ‖KPMsGreenFlux.rightDerivative F ζ hζ w 4 f g‖^2 +
      ‖KPMsGreenFlux.rightDerivative F ζ hζ w 5 f g‖^2)/2)

theorem gradient_norm_original (Z : smoothSections F ζ hζ U R P H)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    (KPContActualCotangentMeasurableFamilies.normSquare (gradient Z)
      (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))) : ℝ) =
    groupEnergy F ζ hζ (ResidualSphericalGeometry.originalScalar F ζ hζ U R P H Z ∘
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) g := by
  obtain ⟨e,he⟩ := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting F ζ hζ
  obtain ⟨⟨a,c⟩,rfl⟩ := e.surjective g
  obtain ⟨i,γ,ε,u,hc⟩ := KPContActualSphericalRightFieldIdentification.finite_comparison_exists
    F ζ hζ U R P H c
  let f := fun x => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * (Z.val i).val (γ • x)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x => (Z.val i).val (γ • x)) :=
    (Z.property i).comp (CoreChartLocalizers.CutoffConstruction.StabilizerLinearization.rational_action_contDiff F γ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.mul hs
  have hslice (b : KPSmoothActualFlowData.GInfinity F) :
      (ResidualSphericalGeometry.originalScalar F ζ hζ U R P H Z ∘
        KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) (e (b,c)) =
        f (KPMsFixedHaarDisintegration.archBasepoint F b) := by
    rw [he]
    exact finite_slice F ζ hζ U R P H Z b c i γ ε u hc
  have henergy := ResidualSphericalMetric.original_slice_energy F ζ hζ
    (ResidualSphericalGeometry.originalScalar F ζ hζ U R P H Z ∘
      KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) e he c f hf hslice a
  change groupEnergy F ζ hζ _ _ = _ at henergy
  rw [henergy]
  dsimp only [f]
  rw [covariantNorm_unit_mul _ _ hs _ (KPContSectorCoveredQuotientVocabulary.chi_norm F ζ hζ ε),
    covariantNorm_rational F _ (Z.property i) γ]
  rw [he, KPContSectorQuotientRelationsComparison.piTilde_quotientMap,
    KPContSectorCoveredQuotientVocabulary.q_mk,
    finite_component_eq F ζ hζ U R P H _ c i γ ε u hc]
  exact gradient_norm_component F ζ hζ U R P H Z i _
end DedekindZetaZeroFree.FourierContinuation.ResidualSectionGradient

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.GradientL2
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualGradientL2
open KPContSectorSmoothFramesSupport KPContActualSectorCutoffGraphLimit
open ResidualSphericalGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

theorem squareFinite_of_first_derivatives (Z : smoothSections F ζ hζ U R P H)
    (h2 : ∀ b : KPSmoothActualFlowData.B F,
      MemLp (KPSmoothActualFlowData.flowDerivative F ζ hζ b
        (originalScalar F ζ hζ U R P H Z)) 2 R.quotientHaar) :
    KPContActualCotangentMeasurableFamilies.squareFinite (R := R) (P := P) (gradient Z) := by
  let f := originalScalar F ζ hζ U R P H Z
  let E := fun x => ∑ w : NumberField.InfinitePlace F,
    ((‖KPSmoothActualFlowData.flowDerivative F ζ hζ (w,0) f x‖^2 +
      ‖KPSmoothActualFlowData.flowDerivative F ζ hζ (w,1) f x‖^2)/4 +
    (‖KPSmoothActualFlowData.flowDerivative F ζ hζ (w,2) f x‖^2 +
      ‖KPSmoothActualFlowData.flowDerivative F ζ hζ (w,3) f x‖^2 +
      ‖KPSmoothActualFlowData.flowDerivative F ζ hζ (w,4) f x‖^2 +
      ‖KPSmoothActualFlowData.flowDerivative F ζ hζ (w,5) f x‖^2)/2)
  have hi (b) : Integrable (fun x => ‖KPSmoothActualFlowData.flowDerivative F ζ hζ b f x‖^2)
      R.quotientHaar := (memLp_two_iff_integrable_sq_norm (h2 b).aestronglyMeasurable).mp (h2 b)
  have hE : Integrable E R.quotientHaar := by
    apply integrable_finsetSum
    intro w _
    exact (((hi (w,0)).add (hi (w,1))).div_const 4).add
      (((((hi (w,2)).add (hi (w,3))).add (hi (w,4))).add (hi (w,5))).div_const 2)
  apply ResidualGradientMeasure.squareFinite_of_original_integrable F ζ hζ U R P H
  apply hE.congr
  filter_upwards [] with x
  induction x using Quotient.inductionOn with
  | h g =>
    exact (ResidualSectionGradient.gradient_norm_original F ζ hζ U R P H Z g).symm
end DedekindZetaZeroFree.FourierContinuation.ResidualGradientL2

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.SmoothSphericalAveraging
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualSphericalAverage
open KPContSectorCoveredQuotientVocabulary KPContSectorScalarLineAlgebra KPContSectorSmoothFramesSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
local notation "G" => ActualCover F ζ hζ
local instance : MeasurableSpace (K_U F ζ hζ U) := borel (K_U F ζ hζ U)
local instance : BorelSpace (K_U F ζ hζ U) := ⟨rfl⟩

theorem exists_smooth_average (ν : Measure (K_U F ζ hζ U))
    [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (f : G → ℂ) (hf : KPLiteralRaw.Smooth F ζ hζ f)
    (hr : ∀ γ : Gamma F ζ hζ, ∀ g, f (γ.val*g)=f g)
    (hc : ∀ ε g, f (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (chi F ζ hζ ε : ℂ) * f g) :
    ∃ Z : smoothSections F ζ hζ U R P H, ∀ g,
      ((S F ζ hζ U R P H).symm Z.val).val
        (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)) =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ U) ν f g := by
  let a := ResidualRawAverage.average F ζ hζ (K_U F ζ hζ U) ν f
  have ha := ResidualRawAverage.average_smooth F ζ hζ (K_U F ζ hζ U)
    (K_U_compact F ζ hζ U) ν f hf
  have har (γ : Gamma F ζ hζ) (g : G) : a (γ.val*g)=a g := by
    apply integral_congr_ae
    filter_upwards with k
    simpa only [mul_assoc] using hr γ (g*k.val)
  have hak (k : K_U F ζ hζ U) (g : G) : a (g*k.val)=a g :=
    ResidualRawAverage.average_fixed F ζ hζ _ ν f g k
  have hac (ε) (g : G) : a (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g) =
      (chi F ζ hζ ε : ℂ) * a g := by
    dsimp [a, ResidualRawAverage.average]
    simp_rw [mul_assoc, hc]
    exact integral_const_mul _ _
  let d := ResidualAverageDescent.smoothDescent F ζ hζ U a ha.2.1 har hak hac
  refine ⟨smoothS F ζ hζ U R P H d, ?_⟩
  intro g
  rw [smoothS_apply, LinearEquiv.symm_apply_apply]
  exact ResidualAverageDescent.descend_pin F ζ hζ U a har hak g
end DedekindZetaZeroFree.FourierContinuation.ResidualSphericalAverage

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ScalarSections.ReflattenedWordCompatibility
section







noncomputable section
open scoped Classical NumberField Topology
open Filter
namespace DedekindZetaZeroFree.FourierContinuation.TensorActionSource
open KPLiteralRaw RootDerivatives KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem flatScalarResidue_eq_of_zero
    {K L : Subgroup (G F ζ hζ)}
    (hK : IwasawaCompact F ζ hζ K) (hL : IwasawaCompact F ζ hζ L)
    (f : Flat F ζ hζ K) (g : Flat F ζ hζ L)
    (A : _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F ζ hζ f) (B : _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F ζ hζ g)
    (hzero : f.val 0 = g.val 0) : A.numerator 0 = B.numerator 0 := by
  obtain ⟨u, Au, hu, hAu⟩ := canonical_flat_residue F ζ hζ hK f A
  obtain ⟨v, Bv, hv, hBv⟩ := canonical_flat_residue F ζ hζ hL g B
  have he : u = v := by
    apply Subtype.ext
    funext s x
    rw [hu, hv, hzero]
  subst v
  funext x
  exact (hAu x).symm.trans ((Au.value_unique Bv x).trans (hBv x))

def LiteralResidueFamily.scalarCertificate
    {K : Subgroup (G F ζ hζ)} {hK : IwasawaCompact F ζ hζ K}
    (A : LiteralResidueFamily hK) (f : Flat F ζ hζ K) :
    _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F ζ hζ f where
  E := A.E f
  meromorphic := fun x => (A.normal f x).meromorphicOn
  chamber := A.germ.1 f
  radius := (A.germ.2 f).choose_spec.choose
  radius_pos := by
    have H := (A.germ.2 f).choose_spec.choose_spec
    exact H.2.2.2.1
  numerator := A.cleared f
  analytic := by
    have H := (A.germ.2 f).choose_spec.choose_spec
    exact H.2.2.2.2.2.2.2
  clears := fun x => by
    have H := (A.germ.2 f).choose_spec.choose_spec
    have hr := H.2.2.2.1
    have hc := H.2.2.2.2.2.2.1
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
      self_mem_nhdsWithin] with z hz hn
    exact congrFun (hc z hz hn) x

theorem LiteralResidueFamily.residue_eq_certificate
    {K L : Subgroup (G F ζ hζ)} {hK : IwasawaCompact F ζ hζ K}
    (A : LiteralResidueFamily hK) (hL : IwasawaCompact F ζ hζ L)
    (p : literalZeroProfiles K) (f : Flat F ζ hζ L)
    (B : _root_.DedekindZetaZeroFree.RootDerivatives.FlatScalarResidue F ζ hζ f) (hzero : p.val = f.val 0) :
    A.residue p = B.numerator 0 := by
  let g := (literalZeroProfileEquiv hK).symm p
  have hp : literalZeroProfileEquiv hK g = p :=
    (literalZeroProfileEquiv hK).apply_symm_apply p
  rw [← hp, A.residue_flat]
  exact flatScalarResidue_eq_of_zero hK hL (asLiteralFlat g) f
    (A.scalarCertificate (asLiteralFlat g)) B
    ((congrArg Subtype.val hp).trans hzero)

theorem LiteralResidueFamily.residue_word_of_zero
    {K : Subgroup (G F ζ hζ)} {hK : IwasawaCompact F ζ hζ K}
    (A : LiteralResidueFamily hK)
    (w : List (Fin (groupDimension F))) (p q : literalZeroProfiles K)
    (hzero : q.val = actualRightWord F ζ hζ w p.val) :
    A.residue q = actualRightWord F ζ hζ w (A.residue p) := by
  let f := (literalZeroProfileEquiv hK).symm p
  have hp : literalZeroProfileEquiv hK f = p :=
    (literalZeroProfileEquiv hK).apply_symm_apply p
  have hf0 : (asLiteralFlat f).val 0 = p.val := congrArg Subtype.val hp
  obtain ⟨v, Cv, hv0, _, hCv⟩ := native_word_flat_residue F ζ hζ hK
    (asLiteralFlat f) (A.scalarCertificate (asLiteralFlat f)) w
  have hq0 : q.val = v.val 0 := by rw [hv0, hf0]; exact hzero
  rw [A.residue_eq_certificate
    (PrincipalOfKP.iwasawaCompactSubgroupMax_isIwasawa F ζ hζ) q v Cv hq0, hCv]
  have he : A.residue p = A.cleared (asLiteralFlat f) 0 := by
    rw [← hp, A.residue_flat]
  rw [he]
  rfl

end DedekindZetaZeroFree.FourierContinuation.TensorActionSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.FullBoundaryPairing
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

theorem spherical_boundary_full_pairing (hU : cofinalLevel F ζ hζ U = U)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (z : KPContActualAllCuspSource.Sector F ζ hζ D HR HP H U)
    (hb : SphericalBoundaryProperty R P C D HR HP H U v z)
    (ν : Measure (K_U F ζ hζ V)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (x : Core)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      coreResidue R P C x (g*u)=coreResidue R P C x g)
    (u : KPContActualAllCuspSource.SmoothSections F ζ hζ D HR HP H U)
    (uH : KPContActualAllCuspSource.Sector F ζ hζ D HR HP H U)
    (huH : ((uH.val : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ HR V) :
      KPContActualAllCuspSource.Covered F ζ hζ D HR HP H U → ℂ)
      =ᵐ[KPContActualAllCuspSource.measure F ζ hζ D HR HP H U]
        KPContActualCutoffSmoothDescent.scalar F ζ hζ D HR HP H U u)
    (heigen : (uH, KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ):ℤ) 0 • uH) ∈
      (KPContActualSectorFriedrichsSynthesis.Δ_U F ζ hζ V HR HP H
        HR.adelicHaar HR.adelic_isHaar rfl canonicalRealization).graph)
    (hpin : KPContActualCommonDiskRightHolomorphy.lift F ζ hζ V HR HP H u.val =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (coreResidue R P C x)) :
    inner ℂ uH z = ((fullMass M).toReal : ℂ) *
      (∫ω, boundaryFullAverage R P C (nativeDatum F ζ hζ) dk v.val x ω ∂fullNu M) := by
  have havg (j : Cusps F ζ hζ D HR HP H U) (g : KPLiteralRaw.G F ζ hζ) :
      upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F)
        (ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (coreResidue R P C x)) g =
      ∫k, upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F)
        (coreResidue R P C x) (g*KPMsGreenFlux.compactInsertion F ζ hζ k) ∂dk := by
    rw [ResidualAverageCusp.original_upper_average ((H).atlas V) j
      (K_U F ζ hζ V) (K_U_compact F ζ hζ V) ν (coreResidue R P C x)
      (coreResidue_raw_automorphic R P C x).1.1 (coreResidue_rational_subgroup R P C x)]
    apply ResidualCompactAverageProjection.probability_average_eq_arch F ζ hζ V ν dk
    · exact ResidualBoundaryInvariance.upper_continuous _
        (coreResidue_raw_automorphic R P C x).1.1 (coreResidue_rational_subgroup R P C x)
    · intro a c hc
      apply integral_congr_ae
      filter_upwards with q
      rw [←mul_assoc]
      exact hx _ c.val (atlasLevel_mem_globalLevel F ζ hζ D HR HP H U ⟨c,hc⟩)
  rw [hb (K_U F ζ hζ V) (K_U_compact F ζ hζ V) ν x u uH huH heigen hpin]
  refine (ResidualSphericalBoundaryBeta.projected_boundary_eq_beta F ζ hζ D HR HP H U v
    (fun j => upperConstantTerm F ζ hζ (KPWildKernelUpperBound.quotientHaar F)
      (ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (coreResidue R P C x))
      (finiteRepresentative F ζ hζ D HR HP H U j 1).val)).trans ?_
  rw [spherical_boundary_full_law R P C D M U dk hU v x hx]
  apply integral_congr_ae
  filter_upwards with ω
  rw [havg ω.1]
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.CompatibleLevels
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryRelevel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local notation "Level" => KPGlobalTorusFunctionData.FiniteLevel F ζ hζ

theorem exists_common_level (J : Level) (n : ℕ) (U : Fin n → Level) :
    ∃ V : Level, V.toOpenSubgroup.toSubgroup ≤ J.toOpenSubgroup.toSubgroup ∧
      ∀ i, V.toOpenSubgroup.toSubgroup ≤ (U i).toOpenSubgroup.toSubgroup := by
  induction n with
  | zero => exact ⟨J, le_rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨V,hJ,hV⟩ := ih (fun i => U i.castSucc)
    refine ⟨meetLevel F ζ hζ V (U (Fin.last n)), ?_, ?_⟩
    · exact le_trans inf_le_left hJ
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact inf_le_right
      · exact le_trans inf_le_left (hV j)

theorem globalLevel_mono {U V : Level}
    (h : U.toOpenSubgroup.toSubgroup ≤ V.toOpenSubgroup.toSubgroup) :
    KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ V :=
  Subgroup.map_mono h
end DedekindZetaZeroFree.FourierContinuation.ResidualBoundaryRelevel

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteAverages.SliceIntegrability
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (V : Level F ζ hζ)

theorem anchorAverage_integrable_of_slices (φ : G F ζ hζ → ℂ) (hφ : ∀j, Continuous (fun k : KPMsGreenFlux.K F =>
      φ (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) j).val)))
    (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk] :
    Integrable (anchorAverage (R:=R) (P:=P) V dk φ)
      (nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).beta := by
  let A := nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V
  let J := KPMsFixedHaarDisintegration.CuspIndex A
  letI : TopologicalSpace J := ⊥
  letI : DiscreteTopology J := ⟨rfl⟩
  letI : CompactSpace KPCplxPrincipalSeriesCharts.compactSubgroup :=
    isCompact_iff_compactSpace.mp KPCplxPrincipalSeriesCharts.compactSubgroup_isCompact
  letI := (nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).finite_beta
  let H : J × KPMsGreenFlux.K F → ℂ := fun z =>
    φ (KPMsGreenFlux.compactInsertion F ζ hζ z.2 *
      (KPBoundedCuspFrames.actualFiniteRepresentative A z.1).val)
  have hc : Continuous H := by
    apply continuous_prod_of_discrete_left.mpr
    intro j
    exact hφ j
  obtain ⟨b,hb⟩ := (isCompact_univ : IsCompact (Set.univ : Set (J × KPMsGreenFlux.K F))).bddAbove_image hc.norm.continuousOn
  have hp : Continuous (fun ω : KPMsFixedHaarDisintegration.Omega A => (ω.1 : J)) :=
    continuous_sigma (fun _ => continuous_const)
  have hi : Integrable (fun z : KPMsFixedHaarDisintegration.Omega A × KPMsGreenFlux.K F => H (z.1.1,z.2))
      ((nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).beta.prod dk) := by
    apply Integrable.of_bound (hc.comp ((hp.comp continuous_fst).prodMk continuous_snd)).aestronglyMeasurable b
    exact Filter.Eventually.of_forall (fun z => hb ⟨(z.1.1,z.2),Set.mem_univ _,rfl⟩)
  exact hi.integral_prod_left

end DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandra.ScalarWordTranslations
section







noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {Q : AdmissibleFlatSources R}
local notation "W" => KPContActualSphericalRightFieldIdentification.actualRightWord
  F R.A.zeta12 R.A.primitive_zeta12
local notation "A" => KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12

theorem hcHeckeSpan_right (T : Realization R Q) {f : Functions R}
    (hf : f ∈ hcHeckeSpan T) (a : Group R) : A a f ∈ hcHeckeSpan T := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, b, w, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨v, a * b, w, ?_⟩
    funext g
    simp [KPLiteralRaw.rightAction, mul_assoc]
  | zero => simpa only [map_zero] using (hcHeckeSpan T).zero_mem
  | add f g hf hg ihf ihg =>
    simpa only [map_add] using (hcHeckeSpan T).add_mem ihf ihg
  | smul c f hf ihf => simpa only [map_smul] using (hcHeckeSpan T).smul_mem c ihf

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandraHeckeLieCovariance
section








noncomputable section
open scoped Classical NumberField Topology Manifold ContDiff BigOperators
open Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources SharedSource KPContActualSphericalRightFieldIdentification
open KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation renaming exists_archFiniteSplit → exists_archFiniteSplit
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η}
local notation "ins" => KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
local notation "expA" => KPSmoothActualFlowData.exponential F
local notation "W" => actualRightWord F R.A.zeta12 R.A.primitive_zeta12

def actualLieIndexEquiv : Fin (groupDimension F) ≃ KPSmoothActualFlowData.B F :=
  (lieEnumeration F).trans (actualBasisReindex F)

private theorem actual_ray (b : Fin (groupDimension F)) (t : ℝ) :
    KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F b) 1) =
      expA (t • Pi.single (actualLieIndexEquiv (F := F) b) 1) := by
  rw [actual_frame_ray_eq_flow]
  unfold KPSmoothActualFlowData.flow
  congr 1
  funext c
  simp [actualLieIndexEquiv, Pi.single_apply, eq_comm, smul_eq_mul]

theorem actualRight_right_covariance
    (f : Functions R) (hf : KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f)
    (a : Group R) :
    ∃ x : KPSmoothActualFlowData.GInfinity F, ∀ (b : Fin (groupDimension F)) g,
      actualRight F R.A.zeta12 R.A.primitive_zeta12 b
        (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a f) g =
      ∑ j : Fin (groupDimension F),
        (KPSmoothActualFlowData.adjointMatrix F x⁻¹
          (actualLieIndexEquiv (F := F) j) (actualLieIndexEquiv (F := F) b) : ℂ) *
        actualRight F R.A.zeta12 R.A.primitive_zeta12 j f (g * a) := by
  obtain ⟨e, he⟩ := exists_archFiniteSplit F R.A.zeta12 R.A.primitive_zeta12
  let x := (e.symm a).1
  let c := (e.symm a).2
  have ha : a = ins x * c.val := (e.apply_symm_apply a).symm.trans (he x c)
  have he1 (y : KPSmoothActualFlowData.GInfinity F) : e (y, 1) = ins y := by
    simp only [he, OneMemClass.coe_one, mul_one]
  have hcomm (y : KPSmoothActualFlowData.GInfinity F) : ins y * c.val = c.val * ins y := by
    have hc : e (1, c) = c.val := by
      rw [he, (KPSmoothActualFlowData.archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).1,
        one_mul]
    rw [← he1, ← hc, ← map_mul, ← map_mul]
    congr 1
    ext <;> simp
  obtain ⟨C, L, D, hD, hb, hAd⟩ := KPSmoothActualFlowData.actual_archimedean_lie_data F
  letI := C
  letI := L
  refine ⟨x, ?_⟩
  intro b g
  let q : KPSmoothActualFlowData.LieCoordinates F → ℂ := fun X => f ((g * a) * ins (D.exponential X))
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    simpa only [q, hD] using
      KPSpatialNativeExponentialOrbit.native_exponential_contDiff F R.A.zeta12
        R.A.primitive_zeta12 f hf.2.1 (g * a)
  have hd : HasFDerivAt q (fderiv ℝ q 0) 0 := (hq.differentiable (by simp) 0).hasFDerivAt
  have hdir (X : KPSmoothActualFlowData.LieCoordinates F) :
      HasDerivAt (fun t : ℝ => q (t • X)) (fderiv ℝ q 0 X) 0 := by
    have hd' : HasFDerivAt q (fderiv ℝ q 0) ((0 : ℝ) • X) := by simpa using hd
    convert hd'.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const X) using 1 <;>
      simp only [Function.comp_def, id_eq, one_smul]
  have hbas (j : Fin (groupDimension F)) :
      D.basis (actualLieIndexEquiv (F := F) j) = Pi.single (actualLieIndexEquiv (F := F) j) 1 := by
    funext k
    simp [hb, Pi.single_apply]
  have hval (j : Fin (groupDimension F)) :
      fderiv ℝ q 0 (D.basis (actualLieIndexEquiv (F := F) j)) =
        actualRight F R.A.zeta12 R.A.primitive_zeta12 j f (g * a) := by
    rw [← (hdir _).deriv, hbas]
    unfold actualRight
    simp only [actual_ray, q, hD]
  have hcurve (t : ℝ) :
      (g * ins (expA (t • Pi.single (actualLieIndexEquiv (F := F) b) 1))) * a =
        (g * a) * ins (D.exponential
          (t • D.adjoint x⁻¹ (D.basis (actualLieIndexEquiv (F := F) b)))) := by
    have hconj := D.exponential_conjugation x⁻¹
      (t • D.basis (actualLieIndexEquiv (F := F) b))
    rw [map_smul, inv_inv] at hconj
    rw [← hconj, hD, hbas, ha]
    simp only [(KPSmoothActualFlowData.archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).2.1,
      map_inv]
    have hinv : ins x⁻¹ = (ins x)⁻¹ := by
      have hh := (KPSmoothActualFlowData.archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).2.1 x x⁻¹
      rw [mul_inv_cancel, (KPSmoothActualFlowData.archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).1] at hh
      exact eq_inv_of_mul_eq_one_right hh.symm
    rw [hinv]
    calc
      _ = g * ((ins (expA (t • Pi.single (actualLieIndexEquiv (F := F) b) 1)) * ins x) * c.val) := by group
      _ = g * (c.val * (ins (expA (t • Pi.single (actualLieIndexEquiv (F := F) b) 1)) * ins x)) := by
        rw [← (KPSmoothActualFlowData.archimedean_insertion_properties F R.A.zeta12 R.A.primitive_zeta12).2.1, hcomm]
      _ = _ := by rw [hcomm x]; group
  unfold actualRight
  simp only [actual_ray]
  have heq : (fun t : ℝ => f ((g * ins (expA (t • Pi.single (actualLieIndexEquiv (F := F) b) 1))) * a)) =
      (fun t : ℝ => q (t • D.adjoint x⁻¹ (D.basis (actualLieIndexEquiv (F := F) b)))) :=
    funext fun t => congrArg f (hcurve t)
  change deriv (fun t : ℝ => f ((g * _) * a)) 0 = _
  rw [heq, (hdir _).deriv]
  conv_lhs => rw [← D.basis.sum_equivFun (D.adjoint x⁻¹ (D.basis (actualLieIndexEquiv (F := F) b)))]
  simp only [map_sum, map_smul]
  rw [← (actualLieIndexEquiv (F := F)).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [hAd, hval, Complex.real_smul]
  simp only [actualRight, actual_ray]

variable {Q : AdmissibleFlatSources R}
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_zero → smooth_zero
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_add → smooth_add
open _root_.DedekindZetaZeroFree.KPLiteralPeriod.SpanAutomorphy renaming smooth_smul → smooth_smul
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber renaming word_zero → word_zero

private theorem actualRightWord_eq_adelic (w : List (Fin (groupDimension F)))
    (f : Functions R) :
    W w f = AdelicRightLieWords.actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [KPContActualSphericalRightFieldIdentification.actualRightWord,
      AdelicRightLieWords.actualRightWord]
    rw [ih]
    rfl

theorem hcHeckeSpan_smooth (T : Realization R Q) {f : Functions R}
    (hf : f ∈ hcHeckeSpan T) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, a, w, rfl⟩ := hf
    simpa only [actualRightWord_eq_adelic] using
      KPLiteralPeriod.NonzeroResidue.smooth_right_translate F R.A.zeta12
        R.A.primitive_zeta12 _ (realization_word_smooth T v w) a
  | zero => exact smooth_zero F R.A.zeta12 R.A.primitive_zeta12 Q.level
  | add f g _ _ ih ihg => exact smooth_add F R.A.zeta12 R.A.primitive_zeta12 _ _ ih ihg
  | smul c f _ ih => exact smooth_smul F R.A.zeta12 R.A.primitive_zeta12 c f ih

theorem hcHeckeSpan_actualRight (T : Realization R Q) {f : Functions R}
    (hf : f ∈ hcHeckeSpan T) (b : Fin (groupDimension F)) :
    actualRight F R.A.zeta12 R.A.primitive_zeta12 b f ∈ hcHeckeSpan T := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, a, w, rfl⟩ := hf
    obtain ⟨x, hx⟩ := actualRight_right_covariance (W w (T.theta v))
      (realization_word_smooth T v w) a
    have he : actualRight F R.A.zeta12 R.A.primitive_zeta12 b
        (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a (W w (T.theta v))) =
        ∑ j : Fin (groupDimension F),
          (KPSmoothActualFlowData.adjointMatrix F x⁻¹ (actualLieIndexEquiv (F := F) j)
            (actualLieIndexEquiv (F := F) b) : ℂ) •
            KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a
              (W (j :: w) (T.theta v)) := by
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change actualRight F R.A.zeta12 R.A.primitive_zeta12 b
        (KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a (W w (T.theta v))) g =
          ∑ j, (KPSmoothActualFlowData.adjointMatrix F x⁻¹ (actualLieIndexEquiv (F := F) j)
            (actualLieIndexEquiv (F := F) b) : ℂ) *
            actualRight F R.A.zeta12 R.A.primitive_zeta12 j (W w (T.theta v)) (g * a)
      exact hx b g
    simp only [actualRightWord_eq_adelic] at he
    rw [he]
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, a, j :: w, rfl⟩)
  | zero =>
    have he : actualRight F R.A.zeta12 R.A.primitive_zeta12 b (0 : Functions R) = 0 := by
      funext g
      exact deriv_const _ _
    rw [he]
    exact Submodule.zero_mem _
  | add f g hf hg ih ihg =>
    have he := actualRightWord_add f g (hcHeckeSpan_smooth T hf) (hcHeckeSpan_smooth T hg) [b]
    change W [b] (f + g) ∈ _
    rw [he]
    exact Submodule.add_mem _ ih ihg
  | smul c f hf ih =>
    have he := actualRightWord_smul c f (hcHeckeSpan_smooth T hf) [b]
    change W [b] (c • f) ∈ _
    rw [he]
    exact Submodule.smul_mem _ c ih

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.TensorWords.CyclicSlotDescent
section








noncomputable section
open scoped Classical NumberField TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources NonDegenerate

section Algebraic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable {A : ι → Type*} (op : ∀ i, A i → Module.End ℂ (V i))

def tensorSlot (i : ι) (T : Module.End ℂ (V i)) : Module.End ℂ (PiTensorProduct ℂ V) :=
  PiTensorProduct.map (Function.update (fun j => LinearMap.id : ∀ j, Module.End ℂ (V j)) i T)

theorem tensorSlot_tprod (i : ι) (T : Module.End ℂ (V i)) (v : ∀ i, V i) :
    tensorSlot i T (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (Function.update v i (T (v i))) := by
  rw [tensorSlot, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem tupleOperator_mem_of_slot_stable
    (M : Submodule ℂ (PiTensorProduct ℂ V))
    (hM : ∀ i a x, x ∈ M → tensorSlot i (op i a) x ∈ M)
    (a : ∀ i, A i) (x : PiTensorProduct ℂ V) (hx : x ∈ M) :
    tupleOperator op a x ∈ M := by
  let f (I : Finset ι) : ∀ i, Module.End ℂ (V i) :=
    fun i => if i ∈ I then op i (a i) else LinearMap.id
  have h : ∀ I : Finset ι, PiTensorProduct.map (f I) x ∈ M := by
    intro I
    induction I using Finset.induction_on with
    | empty => simpa [f, PiTensorProduct.map_id] using hx
    | @insert i I hi ih =>
      have he : PiTensorProduct.map (f (insert i I)) =
          (tensorSlot i (op i (a i))).comp (PiTensorProduct.map (f I)) := by
        rw [tensorSlot, ← PiTensorProduct.map_comp]
        congr 1
        funext j
        by_cases hji : j = i
        · subst j
          simp [f, hi]
        · simp [f, hji]
      rw [he]
      exact hM i (a i) _ ih
  simpa only [f, Finset.mem_univ, if_true, tupleOperator] using h Finset.univ

theorem stage_le_of_cyclic_slot_stability
    (v : ∀ i, V i) (hv : tupleOrbitSpan op v = ⊤)
    (M : Submodule ℂ (PiTensorProduct ℂ V))
    (hM : ∀ i a x, x ∈ M → tensorSlot i (op i a) x ∈ M)
    (hseed : PiTensorProduct.tprod ℂ v ∈ M) : M = ⊤ := by
  apply top_unique
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro y ⟨a, rfl⟩
  exact tupleOperator_mem_of_slot_stable op M hM a _ hseed
end Algebraic

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable {R : PrincipalMellin.ActualRecipe S η} {N : TraceHaarTransport R}

def NativeSlotComparisons (D : Faithful R N) : Prop :=
  ∀ t : RestrictedTensorSimple.Level D.bad,
    let L := D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad t)
    (∀ (w : NumberField.InfinitePlace F) (hw : Sum.inl w ∈ t.val)
      (k : KPCplxCharacterHaar.ComplexSU2),
      ∃ a : Group R, ∀ x,
        L (tensorSlot ⟨Sum.inl w, hw⟩ (complexGenerator (Sum.inl k)) x) =
          KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a (L x)) ∧
    (∀ (w : NumberField.InfinitePlace F) (hw : Sum.inl w ∈ t.val) (b : Fin 6),
      ∃ j : Fin (KPContActualSphericalRightFieldIdentification.groupDimension F), ∀ x,
        L (tensorSlot ⟨Sum.inl w, hw⟩ (complexGenerator (Sum.inr b)) x) =
          KPContActualSphericalRightFieldIdentification.actualRight
            F R.A.zeta12 R.A.primitive_zeta12 j (L x)) ∧
    (∀ (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val) (b : LocalOperation R (Sum.inr q)),
      ∃ a : Group R, ∀ x,
        L (tensorSlot ⟨Sum.inr q, hq⟩ (localOperation R D.finiteData (Sum.inr q) b) x) =
          KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a (L x))

theorem tensorSlot_id
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) : tensorSlot i (LinearMap.id : Module.End ℂ (V i)) = LinearMap.id := by
  unfold tensorSlot
  rw [Function.update_eq_self, PiTensorProduct.map_id]

theorem tensorSlot_comp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (i : ι) (A B : Module.End ℂ (V i)) :
    tensorSlot i (A.comp B) = (tensorSlot i A).comp (tensorSlot i B) := by
  rw [tensorSlot, tensorSlot, tensorSlot, ← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

theorem complex_word_slot_stable (D : Faithful R N) (hD : NativeSlotComparisons D)
    (t : RestrictedTensorSimple.Level D.bad)
    (w : NumberField.InfinitePlace F) (hw : Sum.inl w ∈ t.val)
    (a : List ComplexGenerator)
    (x : RestrictedTensorSimple.Stage (actualLocal R D.finiteData) t.val)
    (hx : D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad t x) ∈
      hcHeckeSpan D.realization) :
    D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad t
      (tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
        ⟨Sum.inl w, hw⟩ (complexWord a) x)) ∈ hcHeckeSpan D.realization := by
  let L := D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad t)
  change L (tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
    ⟨Sum.inl w, hw⟩ (complexWord a) x) ∈ hcHeckeSpan D.realization
  induction a with
  | nil =>
    change L (tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
      ⟨Sum.inl w, hw⟩ LinearMap.id x) ∈ hcHeckeSpan D.realization
    rw [tensorSlot_id]
    exact hx
  | cons b a ih =>
    let y := tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
      ⟨Sum.inl w, hw⟩ (complexWord a) x
    have he : tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
        ⟨Sum.inl w, hw⟩ (complexWord (b :: a)) x =
        tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
          ⟨Sum.inl w, hw⟩ (complexGenerator b) y := by
      rw [complexWord, tensorSlot_comp]
      rfl
    exact (congrArg (fun z => z ∈ hcHeckeSpan D.realization) (congrArg L he)).mpr (by
      cases b with
      | inl k =>
        obtain ⟨g, hg⟩ := (hD t).1 w hw k
        exact (congrArg (fun z => z ∈ hcHeckeSpan D.realization) (hg y)).mpr
          (hcHeckeSpan_right D.realization ih g)
      | inr b =>
        obtain ⟨j, hj⟩ := (hD t).2.1 w hw b
        exact (congrArg (fun z => z ∈ hcHeckeSpan D.realization) (hj y)).mpr
          (hcHeckeSpan_actualRight D.realization ih j))

theorem generated_of_native_slot_comparisons (D : Faithful R N)
    (hD : NativeSlotComparisons D) : ∀ x, D.coreMap x ∈ hcHeckeSpan D.realization := by
  obtain ⟨s, v, hs, hseed, _, hv⟩ := D.initial_pure_nonzero
  apply generated_of_detected_seed_orbits D.toDictionary s v hs hv
  intro t a
  let L := D.coreMap.comp (RestrictedTensorSimple.stageInclusion _ D.references D.bad t)
  let M := (hcHeckeSpan D.realization).comap L
  have hM : ∀ (i : t.val) (a : LocalOperation R i)
      (x : RestrictedTensorSimple.Stage (actualLocal R D.finiteData) t.val), x ∈ M →
      tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
        i (localOperation R D.finiteData i a) x ∈ M := by
    rintro ⟨i, hi⟩ a x hx
    cases i with
    | inl w =>
      change D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad t
        (tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
          ⟨Sum.inl w, hi⟩ (complexWord a) x)) ∈ hcHeckeSpan D.realization
      exact complex_word_slot_stable D hD t w hi a x hx
    | inr q =>
      obtain ⟨g, hg⟩ := (hD t).2.2 q hi a
      change L (tensorSlot (V := fun i : t.val => actualLocal R D.finiteData i.val)
        ⟨Sum.inr q, hi⟩ (localOperation R D.finiteData (Sum.inr q) a) x) ∈ hcHeckeSpan D.realization
      exact (congrArg (fun z => z ∈ hcHeckeSpan D.realization) (hg x)).mpr
        (hcHeckeSpan_right D.realization hx g)
  apply tupleOperator_mem_of_slot_stable (fun i : t.val => localOperation R D.finiteData i) M hM
  change L (PiTensorProduct.tprod ℂ (insertedSeed D.toDictionary s t v)) ∈ hcHeckeSpan D.realization
  change D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad t
    (PiTensorProduct.tprod ℂ (insertedSeed D.toDictionary s t v))) ∈ _
  rw [insertedSeed_pin D.toDictionary s t hs v hseed, D.selected_eq]
  exact scalarWordSpan_le_hcHeckeSpan D.realization
    (Submodule.subset_span ⟨(D.probe, []), rfl⟩)

def faithfulGeneratedOfNativeSlots (D : Faithful R N) (hD : NativeSlotComparisons D) :
    Generated R N where
  toFaithful := D
  generated := generated_of_native_slot_comparisons D hD

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.TensorEvaluation.MatrixExponentialDerivatives
section







noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3200000
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources KPCplxCharacterHaar
open KPAdelicCoverRestrictedProduct
open KPContActualSphericalRightFieldIdentification
open KPActualReflectionData.LiteralProductEvaluator
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

def rawBasisExponential (w : InfinitePlace F) (b : Fin 6) (t : ℝ) :
    KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inl w) :=
  KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (.inl w)
    (Matrix.GeneralLinearGroup.map
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).symm.toRingHom
      (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b)))

theorem rawBasisExponential_matrix (w : InfinitePlace F) (b : Fin 6) (t : ℝ) :
    complexMatrix R.A w (rawBasisExponential R w b t) =
      KPSmoothActualFlowData.matrixExponential ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b) := by
  apply Units.ext
  ext i j
  simp [complexMatrix, rawBasisExponential, KPLocalCover.sectionMap,
    Matrix.GeneralLinearGroup.map]

theorem rawBasisExponential_local (w : InfinitePlace F) (b : Fin 6) (t : ℝ)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (.inl w)) :
    (g * rawBasisExponential R w b t).epsilon = g.epsilon ∧
    complexMatrix R.A w (g * rawBasisExponential R w b t) =
      complexMatrix R.A w g * KPSmoothActualFlowData.matrixExponential
        ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b) := by
  constructor
  · change g.epsilon * 1 * KPLocalCover.sigmaTwo F R.A.zeta12
      R.A.primitive_zeta12 (.inl w) _ _ = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one, mul_one]
  · unfold complexMatrix
    change Matrix.GeneralLinearGroup.map _ (g.g * (rawBasisExponential R w b t).g) = _
    rw [map_mul]
    exact congrArg (_ * ·) (rawBasisExponential_matrix R w b t)

theorem rawBasisExponential_flow (w : InfinitePlace F) (b : Fin 6) (t : ℝ) :
    KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
      (KPSmoothActualFlowData.flow F (w, b) t) =
    scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (localInjection F R.A.zeta12 R.A.primitive_zeta12 (.inl w)
        (rawBasisExponential R w b t)) := by
  have hM (v : InfinitePlace F) :
      KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = (w,b) then t else 0) =
        if v = w then (t : ℂ) • KPSmoothActualFlowData.basisMatrix b else 0 := by
    by_cases hv : v = w
    · subst v
      rw [if_pos rfl]
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [KPSmoothActualFlowData.sl2Matrix, KPSmoothActualFlowData.basisMatrix,
          Matrix.smul_apply] <;> split_ifs <;> simp <;> ring
    · have hj (j : Fin 6) : (v,j) ≠ (w,b) := fun h => hv (congrArg Prod.fst h)
      simp only [if_neg hv, hj, if_false, KPSmoothActualFlowData.sl2Matrix]
      ext i k
      fin_cases i <;> fin_cases k <;> simp
  change KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
    (fun v => Matrix.ProjGenLinGroup.mk (KPSmoothActualFlowData.matrixExponential
      (KPSmoothActualFlowData.sl2Matrix (fun j => if (v,j) = (w,b) then t else 0)))) = _
  rw [(KPSmoothActualFlowData.archimedean_insertion_properties F R.A.zeta12
    R.A.primitive_zeta12).2.2.2.2]
  rw [List.prod_map_eq_pow_single w]
  · rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
    have hw : KPSmoothActualFlowData.sl2Matrix (fun j => if j = b then t else 0) =
        (t : ℂ) • KPSmoothActualFlowData.basisMatrix b := by
      simpa using hM w
    simp [rawBasisExponential, hw]
  · intro v hv
    have hz : KPSmoothActualFlowData.matrixExponential (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      apply Units.ext
      exact NormedSpace.exp_zero
    simp only [hM, if_neg hv, hz, map_one]
    have hs : KPLocalCover.sectionMap F R.A.zeta12 R.A.primitive_zeta12 (.inl v) 1 = 1 := rfl
    rw [hs, map_one, map_one]
    simp

theorem rawBasisExponential_actual_path (i : Fin (groupDimension F)) (t : ℝ) :
    KPSmoothActualFlowData.archimedeanInsertion F R.A.zeta12 R.A.primitive_zeta12
      (KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (lieEnumeration F i) 1)) =
    scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (localInjection F R.A.zeta12 R.A.primitive_zeta12
        (.inl (actualLieIndexEquiv (F := F) i).1)
        (rawBasisExponential R (actualLieIndexEquiv (F := F) i).1
          (actualLieIndexEquiv (F := F) i).2 t)) := by
  rw [KPSmoothAutomorphicEvaluation.AmbientApproximation.OrbitSmoothing.Reconstruction.LocalSobolev.Scalar.CoordinateSource.actual_frame_ray_eq_flow]
  exact rawBasisExponential_flow R _ _ t

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.HarishChandra.TensorImageWords
section






noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6400000
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open MomentSources KPCplxCharacterHaar
open KPContActualSphericalRightFieldIdentification
 theorem map_tensorSlot
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (Q : ∀ i, V i →ₗ[ℂ] W i) (i : ι)
    (A : Module.End ℂ (V i)) (B : Module.End ℂ (W i))
    (h : ∀ x, Q i (A x) = B (Q i x)) :
    (PiTensorProduct.map Q).comp (tensorSlot i A) =
      (tensorSlot i B).comp (PiTensorProduct.map Q) := by
  rw [tensorSlot, tensorSlot, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
    exact LinearMap.ext h
  · simp only [Function.update_of_ne hj, LinearMap.comp_id, LinearMap.id_comp]

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.HarmonicQuotient.LieEquivariance
section







noncomputable section
open scoped Classical Topology Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.HCGeneration
open KPCplxPrincipalSeriesCharts KPCplxCharacterHaar KPCplxIntertwinerEigenvalues
open KPGlobalResidualConstruction NativeComplexHCOperators KPLiteralTensor
local notation "J" => KPCplxIntertwinerEigenvalues.standardIntertwiner
local notation "rt" => KPCplxPrincipalSeriesCharts.rightTranslate

def harmonicPlusDerivative (i : Fin 6) : Module.End ℂ harmonicPlus :=
  (derivative positiveParameter (KPSmoothActualFlowData.basisMatrix i)).restrict
    (fun f hf => by
      exact derivative_preserves_harmonic_core positiveParameter _
        (basisMatrix_trace_zero i) f hf)

theorem standardIntertwiner_native_orbit_derivative (β : ℂˣ)
    (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)))
    (hzero : γ 0 = 1)
    (f df : PrincipalSeries positiveParameter) (dh : PrincipalSeries negativeParameter)
    (hdf : ∀ g : ComplexGL2, HasDerivAt (fun t : ℝ => f (g * γ t)) (df g) 0)
    (hdh : ∀ g : ComplexGL2,
      HasDerivAt (fun t : ℝ => (standardIntertwiner β f) (g * γ t)) (dh g) 0) :
    standardIntertwiner β df = dh := by
  obtain ⟨D, hD, hscalar⟩ := KPCplxLoweringOrbitDifferentiation.smooth_matrix_orbit_derivative
    positiveParameter γ hγ hzero f
  have hDdf : D = df := by
    apply Subtype.ext
    funext g
    exact (hscalar g).unique (hdf g)
  subst D
  have heq (t : ℝ) :
      J β ((t : ℂ)⁻¹ • (rt positiveParameter (γ t) f - f)) =
      (t : ℂ)⁻¹ • (rt negativeParameter (γ t) (J β f) - J β f) := by
    rw [map_smul, map_sub, ← pi_mk, standardIntertwiner_equivariant, pi_mk]
  have hlimit := ((J β).continuous.tendsto df).comp hD
  simp only [Function.comp_def, heq] at hlimit
  apply KPCplxHarmonicPropagation.orbit_limit_eq_of_pointwise_derivative
    negativeParameter (fun t => Matrix.ProjGenLinGroup.mk (γ t))
    (by rw [hzero]; exact map_one _) (J β f)
  · simpa only [pi_mk] using hlimit
  · intro g
    simpa only [pi_mk, KPCplxPrincipalSeriesCharts.rightTranslate] using hdh g

theorem harmonicQuotient_native_orbit_derivative
    (γ : ℝ → ComplexGL2)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) (fun t => (γ t : Matrix (Fin 2) (Fin 2) ℂ)))
    (hzero : γ 0 = 1)
    (f df : harmonicPlus) (dh : complexCore)
    (hdf : ∀ g : ComplexGL2, HasDerivAt (fun t : ℝ => f.val (g * γ t)) (df.val g) 0)
    (hdh : ∀ g : ComplexGL2, HasDerivAt
      (fun t : ℝ => (harmonicQuotient f).val (g * γ t)) (dh.val g) 0) :
    harmonicQuotient df = dh := by
  apply Subtype.ext
  exact standardIntertwiner_native_orbit_derivative (1 : ℂˣ) γ hγ hzero f.val df.val dh.val hdf hdh

open scoped Matrix.Norms.Operator in

theorem native_exponential_curve_smooth (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ =>
      (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • X) : Matrix (Fin 2) (Fin 2) ℂ)) := by
  letI : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  have h : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℂ → _) Set.univ from
      fun _ _ => NormedSpace.exp_analytic _).contDiff
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t : ℂ) • X) :=
    Complex.ofRealCLM.contDiff.smul contDiff_const
  have hc := h.comp hs
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  let ev : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun m => m i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ev.toContinuousLinearMap.contDiff.comp hc

theorem harmonicPlusDerivative_intertwines (i : Fin 6) (f : harmonicPlus) :
    harmonicQuotient (harmonicPlusDerivative i f) =
      operators i (harmonicQuotient f) := by
  apply harmonicQuotient_native_orbit_derivative
    (fun t => KPSmoothActualFlowData.matrixExponential
      ((t : ℂ) • KPSmoothActualFlowData.basisMatrix i))
    (native_exponential_curve_smooth _) (by
      apply Units.ext
      change NormedSpace.exp ((↑(0 : ℝ) : ℂ) • KPSmoothActualFlowData.basisMatrix i) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ)
      simp)
  · exact hasDerivAt_flow _ _ _
  · exact operators_hasDerivAt i (harmonicQuotient f)

def harmonicPlusGenerator : ComplexGenerator → Module.End ℂ harmonicPlus
  | Sum.inl k => FourierContinuation.TensorActionSource.harmonicSourceAction k
  | Sum.inr i => harmonicPlusDerivative i

theorem harmonicPlusGenerator_intertwines (a : ComplexGenerator) (f : harmonicPlus) :
    harmonicQuotient (harmonicPlusGenerator a f) = complexGenerator a (harmonicQuotient f) := by
  cases a with
  | inl k => exact FourierContinuation.TensorActionSource.harmonicSourceQuotient_intertwines k f
  | inr i => exact harmonicPlusDerivative_intertwines i f

end DedekindZetaZeroFree.FourierContinuation.HCGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.LieDerivatives
section









noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
open HCGeneration
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12

def stageLieSlot (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (b : Fin 6) :
    Module.End ℂ (RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :=
  tensorSlot ⟨Sum.inl w, hw⟩ (harmonicPlusDerivative b)

theorem localValue_basis_hasDerivAt (w : InfinitePlace F) (b : Fin 6)
    (f : Plus R.A P C (.inl w))
    (g : KPLocalCover.CubicGL2Raw F ζ hζ (.inl w)) :
    HasDerivAt (fun t : ℝ => localValue R.A P C (.inl w)
      (g * rawBasisExponential R w b t) f)
      (localValue R.A P C (.inl w) g (harmonicPlusDerivative b f)) 0 := by
  have he (t : ℝ) : localValue R.A P C (.inl w) (g * rawBasisExponential R w b t) f =
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ g.epsilon : ℂ) *
      f.val (complexMatrix R.A w g * KPSmoothActualFlowData.matrixExponential
        ((t : ℂ) • KPSmoothActualFlowData.basisMatrix b)) := by
    have h := rawBasisExponential_local R w b t g
    change (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ _ : ℂ) * f.val _ = _
    rw [h.1]
    exact congrArg (_ * ·) (congrArg f.val h.2)
  simp_rw [he]
  exact (KPGlobalResidualConstruction.NativeComplexHCOperators.hasDerivAt_flow
    KPCplxPrincipalSeriesCharts.positiveParameter _ f.val _).const_mul _

theorem rawStageValue_basis_hasDerivAt
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (b : Fin 6)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) (g : Raw R.A) :
    HasDerivAt (fun t : ℝ => rawStageValue R.A P C s
      (g * localToRestricted F ζ hζ (.inl w) (rawBasisExponential R w b t)) x)
      (rawStageValue R.A P C s g (stageLieSlot R P C s w hw b x)) 0 := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    let i : s.val := ⟨Sum.inl w, hw⟩
    let y : ∀ j : s.val, Fiber R.A P C j.val := fun j => localValue R.A P C j.val (g j.val) (x j)
    let L : PiTensorProduct ℂ (fun j : s.val => Fiber R.A P C j.val) →ₗ[ℂ] ℂ :=
      (rationalEvaluation R.A).comp ((comparison R.A P C).comp
        (RestrictedTensorSimple.stageInclusion (Fiber R.A P C) (reference R.A P C) (bad R.A P C) s))
    let E : ℂ →ₗ[ℂ] ℂ := L.comp ((PiTensorProduct.tprod ℂ).toLinearMap y i)
    have hd := (E.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (localValue_basis_hasDerivAt R P C w b (x i) (g (.inl w)))
    have he (t : ℝ) : rawStageValue R.A P C s
        (g * localToRestricted F ζ hζ (.inl w) (rawBasisExponential R w b t))
        (PiTensorProduct.tprod ℂ x) =
        E (localValue R.A P C (.inl w) (g (.inl w) * rawBasisExponential R w b t) (x i)) := by
      change L (PiTensorProduct.map _ (PiTensorProduct.tprod ℂ x)) = _
      rw [PiTensorProduct.map_tprod]
      apply congrArg L
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext j
      by_cases hj : j = i
      · subst j
        simp [localValueMap, y, i, localToRestricted, RestrictedProduct.mulSingleMonoidHom,
          RestrictedProduct.coe_mulSingle_apply]
      · have hj' : j.val ≠ Sum.inl w := fun h => hj (Subtype.ext h)
        simp [localValueMap, y, Function.update_of_ne hj, localToRestricted, RestrictedProduct.mulSingleMonoidHom,
          RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_of_ne hj']
    have hv : rawStageValue R.A P C s g
        (stageLieSlot R P C s w hw b (PiTensorProduct.tprod ℂ x)) =
        E (localValue R.A P C (.inl w) (g (.inl w)) (harmonicPlusDerivative b (x i))) := by
      rw [stageLieSlot, tensorSlot_tprod]
      change L (PiTensorProduct.map _ (PiTensorProduct.tprod ℂ _)) = _
      rw [PiTensorProduct.map_tprod]
      apply congrArg L
      apply congrArg (PiTensorProduct.tprod ℂ)
      funext j
      by_cases hj : j = i
      · subst j; simp [localValueMap, y, i]
      · change (localValueMap R.A P C j.val (g j.val))
          (Function.update x i (harmonicPlusDerivative b (x i)) j) =
          Function.update y i _ j
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
        rfl
    have hd' : HasDerivAt (fun t : ℝ => E (localValue R.A P C (.inl w)
        (g (.inl w) * rawBasisExponential R w b t) (x i)))
        (E (localValue R.A P C (.inl w) (g (.inl w)) (harmonicPlusDerivative b (x i)))) 0 := hd
    simpa only [map_smul, he, hv, Pi.smul_apply, Pi.smul_def] using hd'.const_smul c
  | add x y hx hy =>
    simpa only [map_add, Pi.add_apply, Pi.add_def] using hx.add hy

theorem stageLieSlot_transition
    (s t : RestrictedTensorSimple.Level (bad R.A P C)) (hst : s ≤ t)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (b : Fin 6)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C)
      (bad R.A P C) s t hst (stageLieSlot R P C s w hw b x) =
    stageLieSlot R P C t w (hst hw) b
      (RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C)
        (bad R.A P C) s t hst x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul]
    congr 1
    rw [stageLieSlot, tensorSlot_tprod, RestrictedTensorSimple.transition,
      RestrictedTensorSimple.insert_pure, RestrictedTensorSimple.insert_pure,
      stageLieSlot, tensorSlot_tprod]
    congr 1
    funext j
    by_cases hj : j.val = Sum.inl w
    · have he : j = (⟨Sum.inl w, hst hw⟩ : t.val) := Subtype.ext hj
      subst j
      simp only [Function.update_self, dite_eq_left hw]
    · have hji : j ≠ (⟨Sum.inl w, hst hw⟩ : t.val) := fun h => hj (congrArg Subtype.val h)
      rw [Function.update_of_ne hji]
      split_ifs with hs
      · rw [Function.update_of_ne (show (⟨j.val, hs⟩ : s.val) ≠ ⟨Sum.inl w, hw⟩ from
          fun h => hj (congrArg Subtype.val h))]
      · rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem rawCoreInsertion_stage_basis_hasDerivAt
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (b : Fin 6)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) (g : Raw R.A) :
    HasDerivAt (fun τ : ℝ => rawCoreInsertion R.A P C
      (RestrictedTensorSimple.stageInclusion _ _ _ s x)
      (g * localToRestricted F ζ hζ (.inl w) (rawBasisExponential R w b τ)))
      (rawCoreInsertion R.A P C
        (RestrictedTensorSimple.stageInclusion _ _ _ s (stageLieSlot R P C s w hw b x)) g) 0 := by
  obtain ⟨u, hu⟩ := exists_reference_stage R.A P C g
  let t : RestrictedTensorSimple.Level (bad R.A P C) :=
    ⟨s.val ∪ u.val, s.property.trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left
  have ht : ∀ v, v ∉ t.val → localValue R.A P C v (g v) (plusReference R.A P C v) = reference R.A P C v :=
    fun v hv => hu v (fun h => hv (Finset.mem_union_right _ h))
  have hcurve (τ : ℝ) : ∀ v, v ∉ t.val → localValue R.A P C v
      ((g * localToRestricted F ζ hζ (.inl w) (rawBasisExponential R w b τ)) v)
      (plusReference R.A P C v) = reference R.A P C v := by
    intro v hv
    have hvw : v ≠ Sum.inl w := fun h => hv (h ▸ hst hw)
    change localValue R.A P C v (g v *
      localToRestricted F ζ hζ (.inl w) (rawBasisExponential R w b τ) v)
      (plusReference R.A P C v) = _
    rw [show localToRestricted F ζ hζ (.inl w) (rawBasisExponential R w b τ) v = 1 from
      RestrictedProduct.mulSingle_eq_of_ne _ _ hvw, mul_one]
    exact ht v hv
  have hi (y : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s y =
      RestrictedTensorSimple.stageInclusion (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) t
        (RestrictedTensorSimple.transition (Plus R.A P C) (plusReference R.A P C) (bad R.A P C) s t hst y) :=
    Module.DirectLimit.of_f.symm
  simp_rw [hi, rawCoreInsertion_stage R.A P C t _ _ (hcurve _),
    rawCoreInsertion_stage R.A P C t _ g ht, stageLieSlot_transition R P C s t hst w hw b]
  exact rawStageValue_basis_hasDerivAt R P C t w (hst hw) b _ g

theorem quotientCoreEvaluator_stage_actualRight
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (i : Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    KPContActualSphericalRightFieldIdentification.actualRight F ζ hζ i
      (quotientCoreEvaluator R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) =
    quotientCoreEvaluator R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageLieSlot R P C s (actualLieIndexEquiv (F := F) i).1
        (s.property (by
          simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad]))
        (actualLieIndexEquiv (F := F) i).2 x)) := by
  funext g
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      unfold KPContActualSphericalRightFieldIdentification.actualRight
      simp_rw [rawBasisExponential_actual_path R i]
      have he (τ : ℝ) :
          scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
            scalarQuotient F ζ hζ (localInjection F ζ hζ
              (.inl (actualLieIndexEquiv (F := F) i).1)
              (rawBasisExponential R (actualLieIndexEquiv (F := F) i).1
                (actualLieIndexEquiv (F := F) i).2 τ)) =
          scalarQuotient F ζ hζ (amalgamation F ζ hζ
            (g * localToRestricted F ζ hζ (.inl (actualLieIndexEquiv (F := F) i).1)
              (rawBasisExponential R (actualLieIndexEquiv (F := F) i).1
                (actualLieIndexEquiv (F := F) i).2 τ))) := by
        change _ * scalarQuotient F ζ hζ (amalgamation F ζ hζ _) = _
        rw [map_mul, map_mul]
      have hefun : (fun τ : ℝ => quotientCoreEvaluator R.A P C
          (RestrictedTensorSimple.stageInclusion _ _ _ s x)
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
            scalarQuotient F ζ hζ (localInjection F ζ hζ
              (.inl (actualLieIndexEquiv (F := F) i).1)
              (rawBasisExponential R (actualLieIndexEquiv (F := F) i).1
                (actualLieIndexEquiv (F := F) i).2 τ)))) =
          (fun τ : ℝ => rawCoreInsertion R.A P C
            (RestrictedTensorSimple.stageInclusion _ _ _ s x)
            (g * localToRestricted F ζ hζ (.inl (actualLieIndexEquiv (F := F) i).1)
              (rawBasisExponential R (actualLieIndexEquiv (F := F) i).1
                (actualLieIndexEquiv (F := F) i).2 τ))) := by
        funext τ
        rw [he τ]
        rfl
      have hd := (rawCoreInsertion_stage_basis_hasDerivAt R P C s
        (actualLieIndexEquiv (F := F) i).1
        (s.property (by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad]))
        (actualLieIndexEquiv (F := F) i).2 x g).deriv
      exact (congrArg (fun f : ℝ → ℂ => deriv f 0) hefun).trans hd

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RestrictedTensorDifferentialWords
section






noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages HCGeneration
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def stageBasisWord (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    List (Fin (groupDimension F)) →
      Module.End ℂ (RestrictedTensorSimple.Stage (Plus R.A P C) s.val)
  | [] => LinearMap.id
  | i :: w => (stageLieSlot R P C s (actualLieIndexEquiv (F := F) i).1
      (s.property (by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad]))
      (actualLieIndexEquiv (F := F) i).2).comp (stageBasisWord s w)

theorem quotientCoreEvaluator_stage_actualRightWord
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (Fin (groupDimension F)))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    actualRightWord F ζ hζ w
      (quotientCoreEvaluator R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) =
    quotientCoreEvaluator R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageBasisWord R P C s w x)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [actualRightWord, ih]
    exact quotientCoreEvaluator_stage_actualRight R P C s i _

def evaluatedStageBasisWord (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (Fin (groupDimension F))) :
    RestrictedTensorSimple.Stage (Plus R.A P C) s.val →ₗ[ℂ] MomentSources.Functions R :=
  (quotientCoreEvaluator R.A P C).comp
    ((RestrictedTensorSimple.stageInclusion _ _ _ s).comp (stageBasisWord R P C s w))

@[simp] theorem evaluatedStageBasisWord_apply
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (Fin (groupDimension F)))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    evaluatedStageBasisWord R P C s w x = actualRightWord F ζ hζ w
      (quotientCoreEvaluator R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) :=
  (quotientCoreEvaluator_stage_actualRightWord R P C s w x).symm

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ScalarSections.LieOperatorWords
section








noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages HCGeneration TensorActionSource
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem coreZeroProfile_stage_word
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (Fin (groupDimension F)))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    (coreZeroProfile R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageBasisWord R P C s w x))).val =
    actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w
      (coreZeroProfile R P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)).val := by
  simp only [coreZeroProfile_val]
  exact (quotientCoreEvaluator_stage_actualRightWord R P C s w x).symm

theorem coreResidue_stage_word
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (Fin (groupDimension F)))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageBasisWord R P C s w x)) =
    actualRightWord F R.A.zeta12 R.A.primitive_zeta12 w
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) := by
  exact (ownedLiteralResidueFamily (ThetaExpansion.full_product_compact_iwasawa R)).residue_word_of_zero
    w _ _ (coreZeroProfile_stage_word R P C s w x)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ResidualRepresentations.WordDerivativeRange
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped BigOperators

theorem coreResidue_word_range (x : V) (w : List (Fin (groupDimension F))) :
    ∃ y : V, coreResidue R P C y = actualRightWord F ζ hζ w (coreResidue R P C x) := by
  obtain ⟨s,u,rfl⟩ := Module.DirectLimit.exists_of x
  exact ⟨RestrictedTensorSimple.stageInclusion _ _ _ s (stageBasisWord R P C s w u),
    coreResidue_stage_word R P C s w u⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ScalarSections.MixedOperatorWords
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages HCGeneration TensorActionSource MomentSources
open KPContActualSphericalRightFieldIdentification
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6400000

inductive StageGenerator (s : RestrictedTensorSimple.Level (bad R.A P C)) where
  | compact (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2)
  | lie (i : Fin (groupDimension F))
  | finite (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
      (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))

def stageFiniteSlot (s : RestrictedTensorSimple.Level (bad R.A P C))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)) :
    Module.End ℂ (RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :=
  tensorSlot ⟨Sum.inr q, hq⟩ (localFiniteAction R P C q a)

theorem coreResidue_stage_finite
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (q : KPFinitePlace F) (hq : Sum.inr q ∈ s.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageFiniteSlot R P C s q hq a x)) =
    KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
          (Sum.inr q) a))
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) := by
  funext g
  change coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
    (stageFiniteSlot R P C s q hq a x)) g =
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
          (Sum.inr q) a))
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, Pi.smul_apply]
    apply congrArg (c • ·)
    change coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (tensorSlot ⟨Sum.inr q, hq⟩ (localFiniteAction R P C q a) (PiTensorProduct.tprod ℂ x))) g = _
    rw [tensorSlot_tprod]
    exact coreResidue_update_finite R P C q a s hq x g
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

def stageGenerator (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    StageGenerator R P C s → Module.End ℂ (RestrictedTensorSimple.Stage (Plus R.A P C) s.val)
  | .compact w k => compactSlot R.A P C s.val w
      (s.property (by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad])) k
  | .lie i => stageBasisWord R P C s [i]
  | .finite q hq a => stageFiniteSlot R P C s q hq a

def stageScalarGenerator (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    StageGenerator R P C s → (Functions R → Functions R)
  | .compact w k => KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
      (KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k)
  | .lie i => actualRight F R.A.zeta12 R.A.primitive_zeta12 i
  | .finite q _ a => KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
          (Sum.inr q) a))

theorem coreResidue_stage_generator
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (b : StageGenerator R P C s)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageGenerator R P C s b x)) =
    stageScalarGenerator R P C s b
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) := by
  cases b with
  | compact w k =>
    funext g
    exact coreResidue_stage_compact R P C w k s _ x g
  | lie i => exact coreResidue_stage_word R P C s [i] x
  | finite q hq a => exact coreResidue_stage_finite R P C s q hq a x

def stageWord (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    List (StageGenerator R P C s) → Module.End ℂ (RestrictedTensorSimple.Stage (Plus R.A P C) s.val)
  | [] => LinearMap.id
  | b :: w => (stageGenerator R P C s b).comp (stageWord s w)

def stageScalarWord (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    List (StageGenerator R P C s) → (Functions R → Functions R)
  | [], f => f
  | b :: w, f => stageScalarGenerator R P C s b (stageScalarWord s w f)

theorem coreResidue_stage_mixed_word
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (StageGenerator R P C s))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageWord R P C s w x)) =
    stageScalarWord R P C s w
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (stageGenerator R P C s b (stageWord R P C s w x))) = _
    rw [coreResidue_stage_generator, ih]
    rfl

def evaluatedResidueStageWord (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (StageGenerator R P C s)) :
    RestrictedTensorSimple.Stage (Plus R.A P C) s.val →ₗ[ℂ] Functions R :=
  (coreResidue R P C).comp ((RestrictedTensorSimple.stageInclusion _ _ _ s).comp
    (stageWord R P C s w))

@[simp] theorem evaluatedResidueStageWord_apply
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : List (StageGenerator R P C s))
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    evaluatedResidueStageWord R P C s w x = stageScalarWord R P C s w
      (coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ s x)) :=
  coreResidue_stage_mixed_word R P C s w x

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ImageQuotients.OperatorWordSpan
section







noncomputable section
open scoped Classical NumberField TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open NumberField KPGlobalTorusFiniteStages HCGeneration TensorActionSource MomentSources
open KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.FourierContinuation.HCGeneration renaming map_tensorSlot → map_tensorSlot
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (H : ∀ q, LocalImageData R q)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000

def imageData (q : KPFinitePlace F) : LocalImageData R q where
  inducing := { C.canonical q with polarization := C.polarization q }
  haar := (H q).haar
  haar_add := (H q).haar_add
  haar_integer := (H q).haar_integer

def localImageQuotient (v : KPHilbert.Place F) :
    Plus R.A P C v →ₗ[ℂ] actualLocal R (imageData R P C H) v := by
  cases v with
  | inl w => exact KPLiteralTensor.harmonicQuotient
  | inr q => exact (KPRankOneShellRepair.actualCanonicalForwardMap F R.A.zeta12
      R.A.primitive_zeta12 q (imageData R P C H q).inducing
      (imageData R P C H q).inducing.polarization
      (imageData R P C H q).haar (imageData R P C H q).haar_integer).toLinearMap.rangeRestrict

theorem localImageQuotient_surjective (v : KPHilbert.Place F) :
    Function.Surjective (localImageQuotient R P C H v) := by
  cases v with
  | inl w => exact KPLiteralTensor.harmonicQuotient_surjective
  | inr q =>
    rintro ⟨f, x, rfl⟩
    exact ⟨x, rfl⟩

def stageImageQuotient (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    RestrictedTensorSimple.Stage (Plus R.A P C) s.val →ₗ[ℂ]
    RestrictedTensorSimple.Stage (actualLocal R (imageData R P C H)) s.val :=
  PiTensorProduct.map (fun j => localImageQuotient R P C H j.val)

def stageImageGenerator (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    StageGenerator R P C s →
    Module.End ℂ (RestrictedTensorSimple.Stage (actualLocal R (imageData R P C H)) s.val)
  | .compact w k => tensorSlot (V := fun j : s.val => actualLocal R (imageData R P C H) j.val) ⟨Sum.inl w,
      s.property (by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad])⟩
      (localOperation R (imageData R P C H) (Sum.inl w) [.inl k])
  | .lie i => tensorSlot (V := fun j : s.val => actualLocal R (imageData R P C H) j.val) ⟨Sum.inl (actualLieIndexEquiv (F := F) i).1,
      s.property (by simp [bad, KPGlobalResidualConstruction.ScalarAbsorption.fullBad])⟩
      (localOperation R (imageData R P C H) (Sum.inl (actualLieIndexEquiv (F := F) i).1)
        [.inr (actualLieIndexEquiv (F := F) i).2])
  | .finite q hq a => tensorSlot (V := fun j : s.val => actualLocal R (imageData R P C H) j.val) ⟨Sum.inr q, hq⟩
      (localOperation R (imageData R P C H) (Sum.inr q)
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a))

theorem stageImageQuotient_generator
    (s : RestrictedTensorSimple.Level (bad R.A P C)) (b : StageGenerator R P C s)
    (x : RestrictedTensorSimple.Stage (Plus R.A P C) s.val) :
    stageImageQuotient R P C H s (stageGenerator R P C s b x) =
    stageImageGenerator R P C H s b (stageImageQuotient R P C H s x) := by
  cases b with
  | compact w k =>
    let hw : Sum.inl w ∈ s.val := s.property (by simp [bad,
      KPGlobalResidualConstruction.ScalarAbsorption.fullBad])
    exact congrArg (fun L => L x) (map_tensorSlot
      (fun j : s.val => localImageQuotient R P C H j.val) ⟨Sum.inl w, hw⟩
      (harmonicSourceAction k)
      (localOperation R (imageData R P C H) (Sum.inl w) [.inl k])
      (fun f => harmonicPlusGenerator_intertwines (.inl k) f))
  | lie i =>
    exact congrArg (fun L => L x) (map_tensorSlot
      (fun j : s.val => localImageQuotient R P C H j.val)
      ⟨Sum.inl (actualLieIndexEquiv (F := F) i).1, _⟩ _ _
      (harmonicPlusDerivative_intertwines (actualLieIndexEquiv (F := F) i).2))
  | finite q hq a =>
    apply congrArg (fun L => L x) (map_tensorSlot
      (fun j : s.val => localImageQuotient R P C H j.val) ⟨Sum.inr q, hq⟩ _ _ ?_)
    intro f
    apply Subtype.ext
    exact KPRankOneShellRepair.actualCanonicalForwardLinear_intertwines F R.A.zeta12
      R.A.primitive_zeta12 q (imageData R P C H q).inducing
      (imageData R P C H q).inducing.polarization
      (imageData R P C H q).haar (imageData R P C H q).haar_integer _ f

def stageImageWord (s : RestrictedTensorSimple.Level (bad R.A P C)) :
    List (StageGenerator R P C s) →
    Module.End ℂ (RestrictedTensorSimple.Stage (actualLocal R (imageData R P C H)) s.val)
  | [] => LinearMap.id
  | b :: w => (stageImageGenerator R P C H s b).comp (stageImageWord s w)

def stageComplexIndex (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : InfinitePlace F) : ComplexGenerator → StageGenerator R P C s
  | .inl k => .compact w k
  | .inr b => .lie ((actualLieIndexEquiv (F := F)).symm (w, b))

theorem stageComplexIndex_word
    (s : RestrictedTensorSimple.Level (bad R.A P C))
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) (a : List ComplexGenerator) :
    stageImageWord R P C H s (a.map (stageComplexIndex R P C s w)) =
    tensorSlot (V := fun j : s.val => actualLocal R (imageData R P C H) j.val)
      ⟨Sum.inl w, hw⟩ (localOperation R (imageData R P C H) (Sum.inl w) a) := by
  induction a with
  | nil => exact (tensorSlot_id (V := fun j : s.val => actualLocal R (imageData R P C H) j.val) _).symm
  | cons b a ih =>
    have hb : stageImageGenerator R P C H s (stageComplexIndex R P C s w b) =
        tensorSlot (V := fun j : s.val => actualLocal R (imageData R P C H) j.val)
          ⟨Sum.inl w, hw⟩ (localOperation R (imageData R P C H) (Sum.inl w) [b]) := by
      cases b with
      | inl k => rfl
      | inr b =>
        let slot (wb : InfinitePlace F × Fin 6) :
            Module.End ℂ (RestrictedTensorSimple.Stage (actualLocal R (imageData R P C H)) s.val) :=
          tensorSlot (V := fun j : s.val => actualLocal R (imageData R P C H) j.val)
            ⟨Sum.inl wb.1, s.property (by simp [bad,
              KPGlobalResidualConstruction.ScalarAbsorption.fullBad])⟩
            (localOperation R (imageData R P C H) (Sum.inl wb.1) [.inr wb.2])
        change slot (actualLieIndexEquiv (F := F) ((actualLieIndexEquiv (F := F)).symm (w, b))) = slot (w, b)
        exact congrArg slot ((actualLieIndexEquiv (F := F)).apply_symm_apply (w, b))
    change (stageImageGenerator R P C H s (stageComplexIndex R P C s w b)).comp
      (stageImageWord R P C H s (a.map (stageComplexIndex R P C s w))) = _
    rw [hb, ih, ← tensorSlot_comp]
    rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Regularity.WordDerivativeLevel
section






noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open scoped BigOperators

theorem actual_word_global_level
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ)
    (f : KPLiteralRaw.G F ζ hζ → ℂ)
    (hf : ∀g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U → f (g*u)=f g)
    (w : List (Fin (groupDimension F))) :
    ∀g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      actualRightWord F ζ hζ w f (g*u) = actualRightWord F ζ hζ w f g := by
  intro g u hu
  rw [EisensteinSmoothGerms.ScalarSource.level_matching F ζ hζ U] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  apply ResidueContinuity.ScalarSourceJointContinuity.actual_word_right_level f _ w g ⟨v,hv⟩
  intro a j
  apply hf a j.val.val
  rw [EisensteinSmoothGerms.ScalarSource.level_matching F ζ hζ U]
  exact Subgroup.mem_map.mpr ⟨j.val,j.property,rfl⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightTranslation.CasimirCovariance
section







noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FourierContinuation.ResidualFullGroupTranslation
open KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming slice_smooth → slice_smooth
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming slice_slot_omega → slice_slot_omega
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming slotCasimir → slotCasimir
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming productCasimir → productCasimir
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming productWord_congr → productWord_congr
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming matrixPullback_casimir_units → matrixPullback_casimir_units
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming invertibleProducts_open → invertibleProducts_open
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.CanonicalWholeCoreNative.SourceInverse.IncomingMatrixSmooth renaming matrixPullback_at_units → matrixPullback_at_units
open _root_.DedekindZetaZeroFree.KPMsSameContinuationGreen.CanonicalNativeChamberCasimir renaming rightOmega → rightOmega
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
local notation "MP" => MatrixProduct F
local notation "O" => invertibleProducts (F := F)
local notation "G" => KPGlobalTorusFunctionData.G F ζ hζ

 def rightProduct (k : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (m : MP) : MP := fun v => m v * (k v).val

private theorem rightProduct_mem (k : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (m : MP) (hm : m ∈ O) : rightProduct k m ∈ O := by
  intro v
  simp only [rightProduct, Matrix.det_mul]
  exact mul_ne_zero (hm v) (Matrix.GeneralLinearGroup.det_ne_zero (k v))

private theorem rightProduct_smooth (k : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    ContDiff ℝ (⊤ : ℕ∞) (rightProduct k) := by
  apply contDiff_pi.mpr; intro v
  apply contDiff_pi.mpr; intro i
  apply contDiff_pi.mpr; intro j
  simp only [rightProduct, Matrix.mul_apply]
  fun_prop

private theorem product_translate (f : MP → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    (k : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (m : MP) (hm : m ∈ O) :
    productCasimir (fun a => f (rightProduct k a)) m = productCasimir f (rightProduct k m) := by
  have hm' := rightProduct_mem k m hm
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun a => f (rightProduct k a)) O :=
    hf.comp (rightProduct_smooth k).contDiffOn (fun a ha => rightProduct_mem k a ha)
  unfold productCasimir
  apply Finset.sum_congr rfl
  intro v _
  have hleft := slice_slot_omega v (fun a => f (rightProduct k a)) m hm hs (m v) (hm v)
  have hright := slice_slot_omega v f (rightProduct k m) hm' hf (rightProduct k m v) (hm' v)
  simp only [Function.update_eq_self] at hleft hright
  rw [hleft, hright]
  have he : (fun a => f (rightProduct k (Function.update m v a))) =
      fun a => f (Function.update (rightProduct k m) v (a * (k v).val)) := by
    funext a
    apply congrArg f
    funext w
    by_cases hw : w = v <;> simp [rightProduct, hw]
  rw [he]
  apply congrArg (fun z : ℂ => -((1 : ℂ)/2) * z)
  exact ResidualMatrixTranslation.matrix_casimir_right_translate
    (fun a => f (Function.update (rightProduct k m) v a))
    {a | a.det ≠ 0} (isOpen_ne.preimage (by fun_prop))
    (slice_smooth v (rightProduct k m) hm' f hf)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (m v) (hm v)) (k v) (hm' v)

private theorem product_congr {f h : MP → ℂ} (he : Set.EqOn f h O)
    (m : MP) (hm : m ∈ O) : productCasimir f m = productCasimir h m := by
  unfold productCasimir slotCasimir
  apply Finset.sum_congr rfl
  intro v _
  have h2 (i j : Fin 6) := productWord_congr [(v,i),(v,j)] he hm
  simp only [productRightWord] at h2
  simp_rw [h2]

 theorem casimir_right_translate_of_product
    (e : (KPSmoothActualFlowData.GInfinity F × KPContSectorCoveredQuotientVocabulary.FiniteCover F ζ hζ) ≃ₜ* G)
    (he : ∀ a c, e (a,c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val)
    (f : G → ℂ) (hf : RawWordKFinite.NativeSmooth f) (g k : G) :
    KPMsGreenFlux.casimir F ζ hζ (fun a => f (a*k)) g =
      KPMsGreenFlux.casimir F ζ hζ f (g*k) := by
  let b := (e.symm k).1
  let c := (e.symm k).2
  let κ : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun v => (b v).out
  let ins := KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
  have hb : (fun v => Matrix.ProjGenLinGroup.mk (κ v)) = b := by
    funext v
    exact Quotient.out_eq _
  have hin1 : ins 1 = 1 := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1
  have hinmul (x y : KPSmoothActualFlowData.GInfinity F) : ins (x*y) = ins x * ins y :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1 x y
  have hearch (a : KPSmoothActualFlowData.GInfinity F) : e (a,1) = ins a := by
    rw [he]; simp [ins]
  have hefinite : e (1,c) = c.val := by
    rw [he]; change ins 1 * c.val = c.val
    rw [hin1, one_mul]
  have hcomm (a : KPSmoothActualFlowData.GInfinity F) : ins a * c.val = c.val * ins a := by
    rw [← hearch, ← hefinite, ← map_mul, ← map_mul]
    congr 1
    ext <;> simp
  have hk : k = ins b * c.val := by
    have hh := e.apply_symm_apply k
    change e (b,c) = k at hh
    rw [he] at hh
    exact hh.symm
  have heq : Set.EqOn (matrixPullback (fun a => f (a*k)) g)
      (fun m => matrixPullback f (g*c.val) (rightProduct κ m)) O := by
    intro m hm
    let A : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 :=
      fun v => Matrix.GeneralLinearGroup.mkOfDetNeZero (m v) (hm v)
    change matrixPullback (fun a => f (a*k)) g (fun v => (A v).val) =
      matrixPullback f (g*c.val) (fun v => (A v * κ v).val)
    rw [matrixPullback_at_units, matrixPullback_at_units]
    have hprod : (fun v => Matrix.ProjGenLinGroup.mk (A v * κ v)) =
        (fun v => Matrix.ProjGenLinGroup.mk (A v)) * b := by
      funext v
      rw [map_mul]
      change _ * Matrix.ProjGenLinGroup.mk (κ v) = _ * b v
      rw [congrFun hb v]
    rw [hprod]
    change f ((g * ins (fun v => Matrix.ProjGenLinGroup.mk (A v))) * k) =
      f ((g*c.val) * ins ((fun v => Matrix.ProjGenLinGroup.mk (A v)) * b))
    rw [hk]
    apply congrArg f
    calc
      _ = g * ((ins (fun v => Matrix.ProjGenLinGroup.mk (A v)) * ins b) * c.val) := by
        simp only [mul_assoc]
      _ = g * (ins ((fun v => Matrix.ProjGenLinGroup.mk (A v)) * b) * c.val) := by
        rw [hinmul]
      _ = g * (c.val * ins ((fun v => Matrix.ProjGenLinGroup.mk (A v)) * b)) := by
        rw [hcomm]
      _ = _ := by simp only [mul_assoc]
  let oneProducts : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 := fun _ => 1
  have h1 (q : G → ℂ) : matrixPullback q g (fun v => (oneProducts v).val) = q g := by
    rw [matrixPullback_at_units]
    have hmap : (fun v => Matrix.ProjGenLinGroup.mk (oneProducts v)) = 1 := by
      funext v; simp [oneProducts]
    rw [hmap]
    change q (g * ins 1) = q g
    rw [hin1, mul_one]
  have hone : (fun v => (oneProducts v).val) ∈ O := fun v => Matrix.GeneralLinearGroup.det_ne_zero _
  rw [← h1 (KPMsGreenFlux.casimir F ζ hζ (fun a => f (a*k))), matrixPullback_casimir_units]
  rw [product_congr heq _ hone, product_translate _ (matrixPullback_smooth f hf (g*c.val)) κ _ hone]
  have ht : rightProduct κ (fun v => (oneProducts v).val) = fun v => (κ v).val := by
    funext v; simp [rightProduct, oneProducts]
  rw [ht, ← matrixPullback_casimir_units, matrixPullback_at_units, hb]
  change KPMsGreenFlux.casimir F ζ hζ f ((g*c.val) * ins b) = _
  rw [mul_assoc, ← hcomm, ← hk]

theorem casimir_right_translate (f : G → ℂ) (hf : RawWordKFinite.NativeSmooth f) (g k : G) :
    KPMsGreenFlux.casimir F ζ hζ (fun a => f (a*k)) g =
      KPMsGreenFlux.casimir F ζ hζ f (g*k) := by
  obtain ⟨e,he⟩ := KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_product_splitting F ζ hζ
  exact casimir_right_translate_of_product e he f hf g k

end DedekindZetaZeroFree.FourierContinuation.ResidualFullGroupTranslation

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.Eigenfunctions
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAverageEigen
open KPLiteralRaw
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩
theorem average_native_eigen
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [IsFiniteMeasure μ] (f : G F ζ hζ → ℂ)
    (hf : Smooth F ζ hζ f) (a : ℂ)
    (he : ∀g, KPMsGreenFlux.casimir F ζ hζ f g = a*f g) (g : G F ζ hζ) :
    KPMsGreenFlux.casimir F ζ hζ (ResidualRawAverage.average F ζ hζ K μ f) g =
      a * ResidualRawAverage.average F ζ hζ K μ f g := by
  rw [ResidualAverageCasimir.casimir_average F ζ hζ K hK μ f hf g]
  simp_rw [ResidualFullGroupTranslation.casimir_right_translate f hf.2.1,he]
  exact integral_const_mul _ _

end DedekindZetaZeroFree.FourierContinuation.ResidualAverageEigen

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CompactAveraging.EigenfunctionTests
section














noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAveragedEigentest
open KPContSectorCoveredQuotientVocabulary KPContSectorSmoothFramesSupport
open ResidualSphericalGeometry ResidualHilbertCenters
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "V" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "Q" => KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
local instance averagedEigentestMeasurableSpace : MeasurableSpace (K_U F ζ hζ V) := borel (K_U F ζ hζ V)
local instance averagedEigentestBorelSpace : BorelSpace (K_U F ζ hζ V) := ⟨rfl⟩

theorem exists_averaged_eigentest (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : KPLiteralRaw.Smooth F ζ hζ (f ∘ Q))
    (hc : ∀ ε g, f (Q (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε*g)) =
      (chi F ζ hζ ε : ℂ)*f (Q g))
    (h2 : MemLp f 2 R.quotientHaar)
    (hz : ResidualCuspBoundary.UpperZero F ζ hζ (f ∘ Q)) (a : ℂ)
    (he : ∀g, KPMsGreenFlux.casimir F ζ hζ (f ∘ Q) g = a*f (Q g)) :
    ∃ ν : Measure (K_U F ζ hζ V), IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧
      ∃ Z : Smooth, ∃ z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U,
        KPContActualSmoothLineGluing.Represents F ζ hζ V R P H Z.val z ∧
        (∀g, originalScalar F ζ hζ V R P H Z (Q g) =
          ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (f ∘ Q) g) ∧
        KPGlobalResidualConstruction.IncomingFiberOrthogonality.AllCuspMeanZero
          F ζ hζ C R P H U Z ∧
        (z,a • z) ∈ (sourceLaplacian F ζ hζ C R P H U).graph := by
  obtain ⟨ν,hν,hleft⟩ := ResidualCompactProbability.exists_probability F ζ hζ V
  letI := hν
  letI := hleft
  have hr (γ : Gamma F ζ hζ) (g) : (f ∘ Q) (γ.val*g) = (f ∘ Q) g :=
    KPMsGreenFlux.IntrinsicAveraging.pullback_rational f γ g
  obtain ⟨Z,hZ⟩ := ResidualSphericalAverage.exists_smooth_average F ζ hζ V ν R P H
    (f ∘ Q) hf hr hc
  have hp (g) : originalScalar F ζ hζ V R P H Z (Q g) =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (f ∘ Q) g := hZ g
  have hcont : Continuous f := continuous_coinduced_dom.mpr hf.1
  have hscalar : originalScalar F ζ hζ V R P H Z =
      ResidualQuotientAverage.average F ζ hζ (K_U F ζ hζ V) ν f := by
    funext x
    induction x using Quotient.inductionOn with
    | h g => exact hp g
  have hZ2 : MemLp (originalScalar F ζ hζ V R P H Z) 2 R.quotientHaar := by
    rw [hscalar]
    exact ResidualQuotientAverage.average_memLp F ζ hζ (K_U F ζ hζ V)
      (K_U_compact F ζ hζ V) ν R f hcont h2
  have hlift : originalScalar F ζ hζ V R P H Z ∘ Q =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (f ∘ Q) := funext hp
  have hZe (g) : KPMsGreenFlux.casimir F ζ hζ
      (originalScalar F ζ hζ V R P H Z ∘ Q) g = a*originalScalar F ζ hζ V R P H Z (Q g) := by
    rw [hlift,hp]
    exact ResidualAverageEigen.average_native_eigen F ζ hζ (K_U F ζ hζ V)
      (K_U_compact F ζ hζ V) ν (f ∘ Q) hf a he g
  have hall := spherical_native_eigen_all_derivatives F ζ hζ C R P H U Z hZ2 a hZe
  have hg := ResidualGradientL2.squareFinite_of_first_derivatives F ζ hζ V R P H Z
    (fun b => hall [b])
  have h3 := ResidualSphericalThreeL2.threeL2_of_native F ζ hζ V R P H Z a hZ2 hg hZe
  obtain ⟨z,hrep,hgraph⟩ := ResidualAverageDomain.graph_eigen_of_threeL2
    F ζ hζ V R P H canonicalRealization Z a h3
    (ResidualSectionMetric.section_eigen_of_native F ζ hζ V R P H Z a hZe)
  refine ⟨ν,hν,hleft,Z,z,hrep,hp,?_,hgraph⟩
  apply ResidualCuspBoundary.allCuspMeanZero_of_original_upper_zero
  let A := H.atlas V
  let i : Fin A.componentCount := ⟨0,A.positive_componentCount⟩
  let j : KPMsGreenFlux.Cusps A := ⟨i,⟨0,(A.cuspAtlas i).positive_cuspCount⟩⟩
  have havg := ResidualAverageCusp.upperZero_average A j (K_U F ζ hζ V)
    (K_U_compact F ζ hζ V) ν (f ∘ Q) hf.1 hr hz
  intro g
  change (∫ q : KPAdditiveQuotient F, (originalScalar F ζ hζ V R P H Z ∘ Q)
    (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q)*g)
    ∂(KPWildKernelUpperBound.quotientHaar F)) = 0
  rw [hlift]
  exact havg g
end DedekindZetaZeroFree.FourierContinuation.ResidualAveragedEigentest

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Residual.NoncuspidalEigentests
section














noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualAveragedEigentest
open KPContSectorCoveredQuotientVocabulary KPContSectorSmoothFramesSupport
open ResidualSphericalGeometry ResidualHilbertCenters
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
local notation "V" => KPContActualAllCuspSource.level F ζ hζ C R P H U
local notation "Smooth" => KPContActualAllCuspSource.SmoothSections F ζ hζ C R P H U
local notation "Q" => KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
local instance : MeasurableSpace (K_U F ζ hζ V) := borel (K_U F ζ hζ V)
local instance : BorelSpace (K_U F ζ hζ V) := ⟨rfl⟩

theorem exists_averaged_graph_eigentest (f : KPSmoothActualFlowData.X F ζ hζ → ℂ)
    (hf : KPLiteralRaw.Smooth F ζ hζ (f ∘ Q))
    (hc : ∀ ε g, f (Q (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε*g)) =
      (chi F ζ hζ ε : ℂ)*f (Q g))
    (h2 : MemLp f 2 R.quotientHaar)
    (a : ℂ)
    (he : ∀g, KPMsGreenFlux.casimir F ζ hζ (f ∘ Q) g = a*f (Q g)) :
    ∃ ν : Measure (K_U F ζ hζ V), IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧
      ∃ Z : Smooth, ∃ z : KPContActualAllCuspSource.Sector F ζ hζ C R P H U,
        KPContActualSmoothLineGluing.Represents F ζ hζ V R P H Z.val z ∧
        (∀g, originalScalar F ζ hζ V R P H Z (Q g) =
          ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (f ∘ Q) g) ∧
        (z,a • z) ∈ (sourceLaplacian F ζ hζ C R P H U).graph := by
  obtain ⟨ν,hν,hleft⟩ := ResidualCompactProbability.exists_probability F ζ hζ V
  let := hν
  let := hleft
  have hr (γ : Gamma F ζ hζ) (g) : (f ∘ Q) (γ.val*g) = (f ∘ Q) g :=
    KPMsGreenFlux.IntrinsicAveraging.pullback_rational f γ g
  obtain ⟨Z,hZ⟩ := ResidualSphericalAverage.exists_smooth_average F ζ hζ V ν R P H
    (f ∘ Q) hf hr hc
  have hp (g) : originalScalar F ζ hζ V R P H Z (Q g) =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (f ∘ Q) g := hZ g
  have hcont : Continuous f := continuous_coinduced_dom.mpr hf.1
  have hscalar : originalScalar F ζ hζ V R P H Z =
      ResidualQuotientAverage.average F ζ hζ (K_U F ζ hζ V) ν f := by
    funext x
    induction x using Quotient.inductionOn with
    | h g => exact hp g
  have hZ2 : MemLp (originalScalar F ζ hζ V R P H Z) 2 R.quotientHaar := by
    rw [hscalar]
    exact ResidualQuotientAverage.average_memLp F ζ hζ (K_U F ζ hζ V)
      (K_U_compact F ζ hζ V) ν R f hcont h2
  have hlift : originalScalar F ζ hζ V R P H Z ∘ Q =
      ResidualRawAverage.average F ζ hζ (K_U F ζ hζ V) ν (f ∘ Q) := funext hp
  have hZe (g) : KPMsGreenFlux.casimir F ζ hζ
      (originalScalar F ζ hζ V R P H Z ∘ Q) g = a*originalScalar F ζ hζ V R P H Z (Q g) := by
    rw [hlift,hp]
    exact ResidualAverageEigen.average_native_eigen F ζ hζ (K_U F ζ hζ V)
      (K_U_compact F ζ hζ V) ν (f ∘ Q) hf a he g
  have hall := spherical_native_eigen_all_derivatives F ζ hζ C R P H U Z hZ2 a hZe
  have hg := ResidualGradientL2.squareFinite_of_first_derivatives F ζ hζ V R P H Z
    (fun b => hall [b])
  have h3 := ResidualSphericalThreeL2.threeL2_of_native F ζ hζ V R P H Z a hZ2 hg hZe
  obtain ⟨z,hrep,hgraph⟩ := ResidualAverageDomain.graph_eigen_of_threeL2
    F ζ hζ V R P H canonicalRealization Z a h3
    (ResidualSectionMetric.section_eigen_of_native F ζ hζ V R P H Z a hZe)
  exact ⟨ν,hν,hleft,Z,z,hrep,hp,hgraph⟩
end DedekindZetaZeroFree.FourierContinuation.ResidualAveragedEigentest

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteCenterSums.CuspKernel
section













noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped Classical NumberField Topology BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters
open ResidualSphericalGeometry ResidualWeakEnergy KPGlobalResidualConstruction
open KPMsClearedTruncationL2.NativeWordBridge
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable {n : ℕ} (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
variable (m : Fin n → ℕ)
variable (w : ∀i,Fin (m i) → List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
variable (a : ∀i,Fin (m i) → ℂ)
variable (Z : ∀i,Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ M R P H (U i))
 abbrev cuspKernelWordDerivative := KPSmoothActualFlowData.wordDerivative F ζ hζ

theorem finiteCenterSum_eq_zero_of_upper_zero
    (z : ∀i,Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ M R P H (U i))
    (hz : ∀i j,KPContActualSmoothLineGluing.Represents F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) R P H (Z i j).val (z i j))
    (horth : ∀i j,CuspEigentestOrthogonal F ζ hζ M R P H (U i) 0 (z i j))
    (he : ∀i j g,KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j)) g =
      KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
        KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ M R P H (U i) (Z i j) g)
    (hzero : ResidualCuspBoundary.UpperZero F ζ hζ
      (fun g => finiteCenterSum F ζ hζ M R P H U m w a Z
        (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))) :
    finiteCenterSum F ζ hζ M R P H U m w a Z = 0 := by
  let eig := KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0
  let total : smoothAllWordL2 R := ⟨finiteCenterSum F ζ hζ M R P H U m w a Z,
    finiteCenterSum_mem F ζ hζ M R P H U m w a Z z hz eig he⟩
  apply finiteCenterSum_eq_zero_of_pairings F ζ hζ M R P H U m w a Z z hz eig he
  intro i j
  let v := ((w i j).map (wordIndexEquiv F)).reverse
  let f := cuspKernelWordDerivative F ζ hζ v total.val
  have hf : KPLiteralRaw.Smooth F ζ hζ
      (f ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) :=
    finiteCenterSum_word_raw_smooth F ζ hζ M R P H U m w a Z v
  have hc : ∀ ε g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε * g)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) :=
    original_word_genuine_left F ζ hζ total.val (total.property []).1
      (finiteCenterSum_genuine F ζ hζ M R P H U m w a Z) v
  have h2 : MemLp f 2 R.quotientHaar := (total.property v).2
  have hct : ResidualCuspBoundary.UpperZero F ζ hζ
      (f ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) := by
    intro g
    exact ResidualAllWordCusp.upper_word_zero
      (H.atlas (KPContActualAllCuspSource.level F ζ hζ M R P H (U i))) R total
      (KPWildKernelUpperBound.quotientHaar F) hzero v g
  have hfe : ∀g,KPMsGreenFlux.casimir F ζ hζ
      (f ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) g =
      eig * f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) :=
    finiteCenterSum_word_eigen F ζ hζ M R P H U m w a Z eig he v
  obtain ⟨ν,hν,hleft,T,t,ht,hpin,hcus,hgraph⟩ :=
    ResidualAveragedEigentest.exists_averaged_eigentest F ζ hζ M R P H (U i)
      f hf hc h2 hct eig hfe
  letI := hν
  letI := hleft
  have hdim : KPCuspLogShape.dimension F = Module.finrank ℚ F / 2 :=
    (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1
  have hinner : inner ℂ t (z i j) = 0 := by
    apply horth i j T t ht hcus
    simpa only [eig,hdim] using hgraph
  exact original_pairing_zero_of_average_orthogonal F ζ hζ
    (KPContActualAllCuspSource.level F ζ hζ M R P H (U i)) ν R P H
    (Z i j) T (z i j) t (hz i j) ht f h2 hpin hinner

end DedekindZetaZeroFree.FourierContinuation.ResidualHilbertCenters

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ConstantTerms.UpperCoefficientKernel
section







noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory NumberField
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem coreResidue_eq_zero_of_upper_zero (x : V)
    (hzero : ∀g,(∫u:KPAdditiveQuotient F,coreResidue R P C x
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u)*g)
      ∂ KPWildKernelUpperBound.quotientHaar F)=0) :
    coreResidue R P C x = 0 := by
  obtain ⟨M,HR,HP,HH,n,U,m,w,B,Z,z,hz,heig,horth,hnative,hcus,he⟩ :=
    core_residue_hilbert_orthogonal_centers R P C x
  let a := fun i j => B i j 0
  let f := ResidualHilbertCenters.finiteCenterSum F ζ hζ M HR HP HH U m w a Z
  have hpin (g) : coreResidue R P C x g =
      f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) :=
    (he g).trans (ResidualHilbertCenters.finiteCenterSum_lift
      F ζ hζ M HR HP HH U m w a Z g).symm
  have hf : f = 0 := by
    apply ResidualHilbertCenters.finiteCenterSum_eq_zero_of_upper_zero
      F ζ hζ M HR HP HH U m w a Z z hz horth hnative
    intro g
    change (∫ u : KPAdditiveQuotient F, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out u) * g))
      ∂ KPWildKernelUpperBound.quotientHaar F) = 0
    simpa only [← hpin] using hzero g
  funext g
  rw [hpin,hf]
  rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.ScalarBoundaryPairing
section








noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

theorem spherical_original_boundary_pairing (hU : cofinalLevel F ζ hζ U = U)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (Z : KPContActualAllCuspSource.SmoothSections F ζ hζ D HR HP H U)
    (z : KPContActualAllCuspSource.Sector F ζ hζ D HR HP H U)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V HR HP H Z.val z)
    (hb : SphericalBoundaryProperty R P C D HR HP H U v z)
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (x : Core)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      coreResidue R P C x (g*u)=coreResidue R P C x g)
    (f : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ)
    (hf : MemLp f 2 HR.quotientHaar)
    (hfx : ∀g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) = coreResidue R P C x g) :
    (∫q, star (f q) * ResidualSphericalGeometry.originalScalar F ζ hζ V HR HP H Z q
      ∂ HR.quotientHaar) = ((fullMass M).toReal : ℂ) *
      (∫ω, boundaryFullAverage R P C (nativeDatum F ζ hζ) dk v.val x ω ∂fullNu M) := by
  have heq : f ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ = coreResidue R P C x := funext hfx
  have hsm : KPLiteralRaw.Smooth F ζ hζ
      (f ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) := by
    rw [heq]
    exact (coreResidue_raw_automorphic R P C x).1
  have hc : ∀ ε g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ
      (KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ ε*g)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ)*
        f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    intro ε g
    rw [hfx,hfx]
    exact (coreResidue_regular R P C x).2.2 ε g
  let eig := KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0
  have he (g) : KPMsGreenFlux.casimir F ζ hζ
      (f ∘ KPSmoothLocalQuotientCharts.quotientMap F ζ hζ) g =
      eig*f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
    rw [heq,hfx]
    exact coreResidue_native_eigen R P C x g
  obtain ⟨ν,hν,hleft,T,t,ht,hpin,hgraph⟩ :=
    ResidualAveragedEigentest.exists_averaged_graph_eigentest F ζ hζ D HR HP H U f hsm hc hf eig he
  let := hν
  let := hleft
  rw [ResidualHilbertCenters.original_pairing_eq_average_inner F ζ hζ V ν HR HP H
    Z T z t hz ht f hf hpin]
  apply spherical_boundary_full_pairing R P C D HR HP M U hU v z hb ν dk x hx T t
  · obtain ⟨htm,hte⟩ := ht
    rw [←hte]
    have hs : (KPContSectorLineL2Isometry.scalarRepresentative F ζ hζ V HR HP H T.val).val =
        KPContActualCutoffSmoothDescent.scalar F ζ hζ D HR HP H U T := by
      rw [KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
      rfl
    exact htm.coeFn_toLp.trans (Filter.Eventually.of_forall (congrFun hs))
  · have hdim := (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.1
    simpa only [eig,hdim,ResidualHilbertCenters.sourceLaplacian] using hgraph
  · funext g
    have hl : KPContActualCommonDiskRightHolomorphy.lift F ζ hζ V HR HP H T.val g =
        ResidualSphericalGeometry.originalScalar F ζ hζ V HR HP H T
          (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
      rw [KPContActualCommonDiskRightHolomorphy.lift,
        KPContSectorLineL2Isometry.scalarRepresentative_eq_symm]
      rfl
    exact hl.trans (by simpa only [heq] using hpin g)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.FiniteImageQuotients.DescentAndCovariance
section







noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Q" => FiniteQuotientFiber R P C μ hμ
local notation "e" => plusReference R.A P C
local notation "E" => bad R.A P C
local notation "V" => Plus R.A P C
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem coreResidueUpperLinear_kernel :
    (coreResidueUpperLinear R P C).ker ≤ (coreResidue R P C).ker := by
  intro x hx
  apply coreResidue_eq_zero_of_upper_zero R P C x
  intro g
  exact congrFun hx g

theorem residueStage_finiteQuotient_kernel (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level E) :
    (finiteStageQuotient R P C μ hμ t).ker ≤
      ((coreResidue R P C).comp (RestrictedTensorSimple.stageInclusion V e E t)).ker := by
  intro x hx
  apply coreResidueUpperLinear_kernel R P C
  exact upperStage_finiteQuotient_kernel R P C μ hμ N t hx

def finiteStageResidue (N : MomentSources.TraceHaarTransport R) (t : RestrictedTensorSimple.Level E) :
    RestrictedTensorSimple.Stage Q t.val →ₗ[ℂ] Functions F ζ hζ :=
  ((finiteStageQuotient R P C μ hμ t).ker.liftQ
    ((coreResidue R P C).comp (RestrictedTensorSimple.stageInclusion V e E t))
    (residueStage_finiteQuotient_kernel R P C μ hμ N t)).comp
    ((finiteStageQuotient R P C μ hμ t).quotKerEquivOfSurjective
      (finiteStageQuotient_surjective R P C μ hμ t)).symm.toLinearMap

theorem finiteStageResidue_quotient (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level E) (x : RestrictedTensorSimple.Stage V t.val) :
    finiteStageResidue R P C μ hμ N t (finiteStageQuotient R P C μ hμ t x) =
      coreResidue R P C (RestrictedTensorSimple.stageInclusion V e E t x) := by
  simp only [finiteStageResidue, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

theorem finiteStageResidue_transition (N : MomentSources.TraceHaarTransport R)
    (s t : RestrictedTensorSimple.Level E) (hst : s ≤ t)
    (x : RestrictedTensorSimple.Stage Q s.val) :
    finiteStageResidue R P C μ hμ N t
      (RestrictedTensorSimple.transition Q (finiteQuotientReference R P C μ hμ) E s t hst x) =
      finiteStageResidue R P C μ hμ N s x := by
  obtain ⟨x,rfl⟩ := finiteStageQuotient_surjective R P C μ hμ s x
  rw [← finiteStageQuotient_transition, finiteStageResidue_quotient, finiteStageResidue_quotient]
  exact congrArg (coreResidue R P C) Module.DirectLimit.of_f

def finiteCoreResidue (N : MomentSources.TraceHaarTransport R) :
    RestrictedTensorSimple.Core Q (finiteQuotientReference R P C μ hμ) E →ₗ[ℂ]
      Functions F ζ hζ :=
  Module.DirectLimit.lift ℂ _ _ _ (finiteStageResidue R P C μ hμ N)
    (by intro s t hst x; exact finiteStageResidue_transition R P C μ hμ N s t hst x)

theorem finiteCoreResidue_quotient (N : MomentSources.TraceHaarTransport R)
    (x : RestrictedTensorSimple.Core V e E) :
    finiteCoreResidue R P C μ hμ N (finiteCoreQuotient R P C μ hμ x) = coreResidue R P C x := by
  letI : Nonempty (RestrictedTensorSimple.Level E) := ⟨⟨E,le_rfl⟩⟩
  obtain ⟨t,x,rfl⟩ := Module.DirectLimit.exists_of x
  change finiteCoreResidue R P C μ hμ N
    (finiteCoreQuotient R P C μ hμ (RestrictedTensorSimple.stageInclusion V e E t x)) = _
  rw [finiteCoreQuotient_stage]
  unfold finiteCoreResidue RestrictedTensorSimple.stageInclusion
  rw [Module.DirectLimit.lift_of]
  exact finiteStageResidue_quotient R P C μ hμ N t x

theorem finiteCoreResidue_update_finite (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level E) (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (a : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)) (x : ∀ j : t.val, Q j.val)
    (g : G F ζ hζ) :
    finiteCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion Q
      (finiteQuotientReference R P C μ hμ) E t
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
        (finiteQuotientAction R P C μ hμ q a (x ⟨Sum.inr q,hq⟩))))) g =
    finiteCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion Q
      (finiteQuotientReference R P C μ hμ) E t (PiTensorProduct.tprod ℂ x))
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inr q) a)) := by
  choose y hy using fun j : t.val => finiteQuotientMap_surjective R P C μ hμ j.val (x j)
  have he : (fun j : t.val => finiteQuotientMap R P C μ hμ j.val (y j)) = x := funext hy
  rw [← he, ← finiteStageQuotient_update_finite]
  change finiteCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion Q
    (finiteQuotientReference R P C μ hμ) E t (finiteStageQuotient R P C μ hμ t _)) g = _
  rw [← finiteCoreQuotient_stage, finiteCoreResidue_quotient]
  have hx : PiTensorProduct.tprod ℂ (fun j : t.val => finiteQuotientMap R P C μ hμ j.val (y j)) =
      finiteStageQuotient R P C μ hμ t (PiTensorProduct.tprod ℂ y) :=
    (PiTensorProduct.map_tprod _ _).symm
  rw [hx, ← finiteCoreQuotient_stage, finiteCoreResidue_quotient]
  exact coreResidue_update_finite R P C q a t hq y g

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.RefinedBoundaryPairing
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

include M in
theorem spherical_refined_boundary_pairing (Vnew : Level F ζ hζ)
    (hVU : Vnew.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (hU : cofinalLevel F ζ hζ U = U)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (Z : KPContActualAllCuspSource.SmoothSections F ζ hζ D HR HP H U)
    (z : KPContActualAllCuspSource.Sector F ζ hζ D HR HP H U)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V HR HP H Z.val z)
    (hb : SphericalBoundaryProperty R P C D HR HP H U v z)
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (x : Core)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      coreResidue R P C x (g*u)=coreResidue R P C x g)
    (f : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ)
    (hf : MemLp f 2 HR.quotientHaar)
    (hfx : ∀g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) = coreResidue R P C x g) :
    (∫q, star (f q) * ResidualSphericalGeometry.originalScalar F ζ hζ V HR HP H Z q
      ∂ HR.quotientHaar) = ∫ω, ∫k, boundaryProduct R P C v.val x
      (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) ω.1).val) ∂dk
      ∂(nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew).beta := by
  rw [spherical_original_boundary_pairing R P C D HR HP M U hU v Z z hz hb dk x hx f hf hfx]
  apply boundary_full_mass_eq_beta R P C M Vnew dk v.val x
  · intro g u hu
    exact (v.property.1 g ⟨u, ResidualBoundaryRelevel.globalLevel_mono F ζ hζ hVU hu⟩).1
  · intro g u hu
    exact hx g u (ResidualBoundaryRelevel.globalLevel_mono F ζ hζ hVU hu)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.Spherical.DifferentialWordBoundaryPairing
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge
 abbrev WD := KPSmoothActualFlowData.wordDerivative F ζ hζ

def finiteBoundaryPair (Vnew : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F))
    (f g : KPLiteralRaw.G F ζ hζ → ℂ) : ℂ :=
  ∫ω, ∫k, f (KPMsGreenFlux.compactInsertion F ζ hζ k *
      (KPBoundedCuspFrames.actualFiniteRepresentative
        (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) ω.1).val) *
    star (∫q : KPAdditiveQuotient F, g (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out q) *
      (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) ω.1).val))
      ∂KPWildKernelUpperBound.quotientHaar F) ∂dk
    ∂(nativeDisintegration F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew).beta

include M in
theorem spherical_word_boundary_pairing (Vnew : Level F ζ hζ)
    (hVU : Vnew.toOpenSubgroup.toSubgroup ≤ U.toOpenSubgroup.toSubgroup)
    (hU : cofinalLevel F ζ hζ U = U)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (Z : KPContActualAllCuspSource.SmoothSections F ζ hζ D HR HP H U)
    (z : KPContActualAllCuspSource.Sector F ζ hζ D HR HP H U)
    (hz : KPContActualSmoothLineGluing.Represents F ζ hζ V HR HP H Z.val z)
    (hb : SphericalBoundaryProperty R P C D HR HP H U v z)
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (x : Core)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      coreResidue R P C x (g*u)=coreResidue R P C x g)
    (f : smoothAllWordL2 HR)
    (w : List (Fin (groupDimension F)))
    (hfx : ∀g, f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) = coreResidue R P C x g) :
    (∫q, star (WD R ((w.map (wordIndexEquiv F)).reverse) f.val q) *
      ResidualSphericalGeometry.originalScalar F ζ hζ V HR HP H Z q ∂ HR.quotientHaar) =
      finiteBoundaryPair R HR HP Vnew dk (KPContFlatSourceRecipe.flatR F ζ hζ 0 v.val).val
        (actualRightWord F ζ hζ w.reverse (coreResidue R P C x)) := by
  obtain ⟨y,hy⟩ := coreResidue_word_range R P C x w.reverse
  have hyU : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      coreResidue R P C y (g*u)=coreResidue R P C y g := by
    rw [hy]
    exact actual_word_global_level R U (coreResidue R P C x) hx w.reverse
  have hfy : ∀g, WD R ((w.map (wordIndexEquiv F)).reverse) f.val
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) = coreResidue R P C y g := by
    intro g
    have h := actualRightWord_eq_wordDerivative F ζ hζ w.reverse f.val g
    rw [funext hfx] at h
    rw [hy]
    simpa only [List.map_reverse] using h.symm
  have hp := spherical_refined_boundary_pairing R P C D HR HP M U Vnew hVU hU
    v Z z hz hb dk y hyU (WD R ((w.map (wordIndexEquiv F)).reverse) f.val)
    (f.property ((w.map (wordIndexEquiv F)).reverse)).2 hfy
  simpa only [finiteBoundaryPair, boundaryProduct,hy] using hp

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Regularity.FiniteQuotient
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPLiteralRaw KPGlobalTorusFiniteStages ThetaExpansion TensorActionSource
open KPContActualSphericalRightFieldIdentification KPContActualCutoffPlusClearedGerm
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "V" => RestrictedTensorSimple.Core (Plus R.A P C)
  (plusReference R.A P C) (bad R.A P C)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)

theorem finiteCoreResidue_regular (N : MomentSources.TraceHaarTransport R)
    (x : RestrictedTensorSimple.Core (FiniteQuotientFiber R P C μ hμ)
      (finiteQuotientReference R P C μ hμ) (bad R.A P C)) :
    finiteCoreResidue R P C μ hμ N x ∈ MomentSources.regularResidualFunctions R := by
  obtain ⟨y, rfl⟩ := finiteCoreQuotient_surjective R P C μ hμ x
  rw [finiteCoreResidue_quotient]
  exact coreResidue_regular R P C y

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ImageQuotientFactors
section







noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def matchedInducing (q : KPFinitePlace F) :
    KPLocalExceptionalConstruction.CanonicalFiniteInducingData F R.A.zeta12 R.A.primitive_zeta12 q :=
  { C.canonical q with polarization := C.polarization q }

def actualImageData (q : KPFinitePlace F) : MomentSources.LocalImageData R q where
  inducing := matchedInducing R P C q
  haar := μ q
  haar_integer := hμ q

theorem harmonicQuotient_injective : Function.Injective KPLiteralTensor.harmonicQuotient := by
  intro x y h
  apply Subtype.ext
  apply KPCplxActualImageProof.standardIntertwiner_injective (1 : ℂˣ)
  exact congrArg Subtype.val h

def harmonicQuotientEquiv : KPLiteralTensor.harmonicPlus ≃ₗ[ℂ]
    KPGlobalResidualConstruction.complexCore :=
  LinearEquiv.ofBijective KPLiteralTensor.harmonicQuotient
    ⟨harmonicQuotient_injective, KPLiteralTensor.harmonicQuotient_surjective⟩

def actualFactorEquiv (v : KPHilbert.Place F) :
    FiniteQuotientFiber R P C μ hμ v ≃ₗ[ℂ]
      MomentSources.actualLocal R (actualImageData R P C μ hμ) v := by
  cases v with
  | inl w => exact harmonicQuotientEquiv
  | inr q => exact LinearEquiv.refl ℂ _

theorem actualFactorEquiv_quotient (v : KPHilbert.Place F) (f : Plus R.A P C v) :
    actualFactorEquiv R P C μ hμ v (finiteQuotientMap R P C μ hμ v f) =
      TensorActionSource.sourceQuotient R (actualImageData R P C μ hμ) v f := by
  cases v with
  | inl w => rfl
  | inr q => rfl

theorem actualFactorEquiv_finite (q : KPFinitePlace F)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (f : FiniteQuotientFiber R P C μ hμ (Sum.inr q)) :
    actualFactorEquiv R P C μ hμ (Sum.inr q) (finiteQuotientAction R P C μ hμ q a f) =
      actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12 q
        (actualImageData R P C μ hμ q).inducing
        (actualImageData R P C μ hμ q).inducing.polarization
        (actualImageData R P C μ hμ q).haar
        (actualImageData R P C μ hμ q).haar_integer
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
        (actualFactorEquiv R P C μ hμ (Sum.inr q) f) := rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.LocalFactorCovariance
section






noncomputable section
open scoped Classical NumberField Topology TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPLiteralRaw KPRankOneShellRepair
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "Q" => FiniteQuotientFiber R P C μ hμ
local notation "W" => MomentSources.actualLocal R (actualImageData R P C μ hμ)
local notation "e" => finiteQuotientReference R P C μ hμ
local notation "E" => bad R.A P C
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

def actualReference (v : KPHilbert.Place F) : W v := actualFactorEquiv R P C μ hμ v (e v)

def actualStageEquiv (t : RestrictedTensorSimple.Level E) :
    RestrictedTensorSimple.Stage Q t.val ≃ₗ[ℂ] RestrictedTensorSimple.Stage W t.val :=
  PiTensorProduct.congr (fun j => actualFactorEquiv R P C μ hμ j.val)

theorem actualStageEquiv_transition (s t : RestrictedTensorSimple.Level E) (hst : s ≤ t) :
    (actualStageEquiv R P C μ hμ t).toLinearMap.comp
      (RestrictedTensorSimple.transition Q e E s t hst) =
    (RestrictedTensorSimple.transition W (actualReference R P C μ hμ) E s t hst).comp
      (actualStageEquiv R P C μ hμ s).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    actualStageEquiv, LinearEquiv.coe_coe, RestrictedTensorSimple.transition,
    RestrictedTensorSimple.insert_pure, PiTensorProduct.congr_tprod]
  congr 1
  funext j
  split_ifs <;> rfl

def actualCoreEquiv : RestrictedTensorSimple.Core Q e E ≃ₗ[ℂ]
    RestrictedTensorSimple.Core W (actualReference R P C μ hμ) E :=
  Module.DirectLimit.congr (fun t => actualStageEquiv R P C μ hμ t)
    (actualStageEquiv_transition R P C μ hμ)

theorem actualCoreEquiv_stage (t : RestrictedTensorSimple.Level E)
    (x : RestrictedTensorSimple.Stage Q t.val) :
    actualCoreEquiv R P C μ hμ (RestrictedTensorSimple.stageInclusion Q e E t x) =
      RestrictedTensorSimple.stageInclusion W (actualReference R P C μ hμ) E t
        (actualStageEquiv R P C μ hμ t x) := by
  unfold actualCoreEquiv
  exact Module.DirectLimit.congr_apply_of
    (fun t : RestrictedTensorSimple.Level E => actualStageEquiv R P C μ hμ t)
    (actualStageEquiv_transition R P C μ hμ) x

def actualCoreResidue (N : MomentSources.TraceHaarTransport R) :
    RestrictedTensorSimple.Core W (actualReference R P C μ hμ) E →ₗ[ℂ]
      MomentSources.Functions R :=
  (finiteCoreResidue R P C μ hμ N).comp (actualCoreEquiv R P C μ hμ).symm.toLinearMap

theorem actualCoreResidue_stage (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level E) (x : RestrictedTensorSimple.Stage Q t.val) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W
      (actualReference R P C μ hμ) E t (actualStageEquiv R P C μ hμ t x)) =
      finiteCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion Q e E t x) := by
  rw [← actualCoreEquiv_stage]
  change finiteCoreResidue R P C μ hμ N
    ((actualCoreEquiv R P C μ hμ).symm ((actualCoreEquiv R P C μ hμ)
      (RestrictedTensorSimple.stageInclusion Q e E t x))) = _
  exact congrArg (finiteCoreResidue R P C μ hμ N)
    ((actualCoreEquiv R P C μ hμ).symm_apply_apply _)

theorem actualCoreResidue_source_stage (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level E) (x : RestrictedTensorSimple.Stage (Plus R.A P C) t.val) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W
      (actualReference R P C μ hμ) E t
      (TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ) t.val x)) =
      coreResidue R P C (RestrictedTensorSimple.stageInclusion _ _ _ t x) := by
  have he : TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ) t.val x =
      actualStageEquiv R P C μ hμ t (finiteStageQuotient R P C μ hμ t x) := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [map_smul]
      congr 1
      have hs : TensorActionSource.sourceStageQuotient R (actualImageData R P C μ hμ) t.val
          (PiTensorProduct.tprod ℂ x) = PiTensorProduct.tprod ℂ
          (fun j : t.val => TensorActionSource.sourceQuotient R (actualImageData R P C μ hμ) j.val (x j)) :=
        PiTensorProduct.map_tprod _ x
      have hf : finiteStageQuotient R P C μ hμ t (PiTensorProduct.tprod ℂ x) =
          PiTensorProduct.tprod ℂ (fun j : t.val => finiteQuotientMap R P C μ hμ j.val (x j)) :=
        PiTensorProduct.map_tprod _ x
      have hg : actualStageEquiv R P C μ hμ t
          (PiTensorProduct.tprod ℂ (fun j : t.val => finiteQuotientMap R P C μ hμ j.val (x j))) =
          PiTensorProduct.tprod ℂ (fun j : t.val => actualFactorEquiv R P C μ hμ j.val
            (finiteQuotientMap R P C μ hμ j.val (x j))) :=
        PiTensorProduct.congr_tprod _ _
      have hj : (fun j : t.val => TensorActionSource.sourceQuotient R (actualImageData R P C μ hμ) j.val (x j)) =
          (fun j : t.val => actualFactorEquiv R P C μ hμ j.val (finiteQuotientMap R P C μ hμ j.val (x j))) := by
        funext j
        exact (actualFactorEquiv_quotient R P C μ hμ j.val (x j)).symm
      exact hs.trans ((congrArg (PiTensorProduct.tprod ℂ) hj).trans
        (hg.symm.trans (congrArg (actualStageEquiv R P C μ hμ t) hf.symm)))
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [he, actualCoreResidue_stage, ← finiteCoreQuotient_stage, finiteCoreResidue_quotient]

theorem actualCoreResidue_update_finite (N : MomentSources.TraceHaarTransport R)
    (t : RestrictedTensorSimple.Level E) (q : KPFinitePlace F) (hq : Sum.inr q ∈ t.val)
    (a : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    (x : ∀ j : t.val, W j.val) (g : MomentSources.Group R) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W
      (actualReference R P C μ hμ) E t
      (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
        (actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12 q
          (actualImageData R P C μ hμ q).inducing
          (actualImageData R P C μ hμ q).inducing.polarization
          (μ q) (hμ q)
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q,hq⟩))))) g =
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W
      (actualReference R P C μ hμ) E t (PiTensorProduct.tprod ℂ x))
      (g * KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
        (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)) := by
  let y : ∀ j : t.val, Q j.val := fun j => (actualFactorEquiv R P C μ hμ j.val).symm (x j)
  have he : (fun j : t.val => actualFactorEquiv R P C μ hμ j.val (y j)) = x := by
    funext j
    exact (actualFactorEquiv R P C μ hμ j.val).apply_symm_apply _
  have hp : actualStageEquiv R P C μ hμ t (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ x := by rw [actualStageEquiv, PiTensorProduct.congr_tprod, he]
  have ho : actualStageEquiv R P C μ hμ t (PiTensorProduct.tprod ℂ
      (Function.update y ⟨Sum.inr q,hq⟩ (finiteQuotientAction R P C μ hμ q a (y ⟨Sum.inr q,hq⟩)))) =
      PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inr q,hq⟩
        (actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12 q
          (actualImageData R P C μ hμ q).inducing
          (actualImageData R P C μ hμ q).inducing.polarization (μ q) (hμ q)
          (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) a)
          (x ⟨Sum.inr q,hq⟩))) := by
    rw [actualStageEquiv, PiTensorProduct.congr_tprod]
    congr 1
    funext j
    by_cases hj : j = ⟨Sum.inr q,hq⟩
    · subst j
      simp only [Function.update_self]
      rw [actualFactorEquiv_finite, congrFun he ⟨Sum.inr q,hq⟩]
      rfl
    · simp only [Function.update_of_ne hj]
      exact congrFun he j
  rw [← hp, ← ho, actualCoreResidue_stage, actualCoreResidue_stage]
  exact finiteCoreResidue_update_finite R P C μ hμ N t q hq a y g

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.Regularity
section







noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
set_option backward.isDefEq.respectTransparency false

theorem actualCoreResidue_regular (N : MomentSources.TraceHaarTransport R)
    (x : RestrictedTensorSimple.Core
      (MomentSources.actualLocal R (actualImageData R P C μ hμ))
      (actualReference R P C μ hμ) (bad R.A P C)) :
    actualCoreResidue R P C μ hμ N x ∈ MomentSources.regularResidualFunctions R := by
  exact finiteCoreResidue_regular R P C μ hμ N
    ((actualCoreEquiv R P C μ hμ).symm x)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.QuotientRange
section






noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem actualCoreResidue_quotient (N : MomentSources.TraceHaarTransport R)
    (x : RestrictedTensorSimple.Core (Plus R.A P C)
      (plusReference R.A P C) (bad R.A P C)) :
    actualCoreResidue R P C μ hμ N
      (actualCoreEquiv R P C μ hμ (finiteCoreQuotient R P C μ hμ x)) =
        coreResidue R P C x := by
  change finiteCoreResidue R P C μ hμ N
    ((actualCoreEquiv R P C μ hμ).symm
      (actualCoreEquiv R P C μ hμ (finiteCoreQuotient R P C μ hμ x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact finiteCoreResidue_quotient R P C μ hμ N x

theorem actualCoreResidue_range_eq (N : MomentSources.TraceHaarTransport R) :
    (actualCoreResidue R P C μ hμ N).range = (coreResidue R P C).range := by
  ext f
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := finiteCoreQuotient_surjective R P C μ hμ
      ((actualCoreEquiv R P C μ hμ).symm y)
    refine ⟨x, ?_⟩
    rw [← actualCoreResidue_quotient R P C μ hμ N x, hx,
      LinearEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    exact ⟨actualCoreEquiv R P C μ hμ (finiteCoreQuotient R P C μ hμ x),
      actualCoreResidue_quotient R P C μ hμ N x⟩

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.FiniteAverages.SliceLinearity
section






noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open scoped Classical NumberField Topology ENNReal NNReal BigOperators
open MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable (V : Level F ζ hζ)

theorem anchorAverage_sum_of_slices (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk]
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (φ : ι → G F ζ hζ → ℂ)
    (hφ : ∀i j, Continuous (fun k : KPMsGreenFlux.K F =>
      φ i (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) j).val))) (ω) :
    anchorAverage (R:=R) (P:=P) V dk (fun g => ∑i, a i * φ i g) ω =
      ∑i, a i * anchorAverage (R:=R) (P:=P) V dk (φ i) ω := by
  let : CompactSpace KPCplxPrincipalSeriesCharts.compactSubgroup :=
    isCompact_iff_compactSpace.mp KPCplxPrincipalSeriesCharts.compactSubgroup_isCompact
  unfold anchorAverage
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i hi
    exact ((hφ i ω.1).const_mul (a i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem anchorIntegral_sum_of_slices (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk]
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (φ : ι → G F ζ hζ → ℂ)
    (hφ : ∀i j, Continuous (fun k : KPMsGreenFlux.K F =>
      φ i (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ R P (nativeRecipe F ζ hζ R P) V) j).val))) :
    (∫ω, anchorAverage (R:=R) (P:=P) V dk (fun g => ∑i, a i * φ i g) ω
      ∂(nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).beta) =
      ∑i, a i * ∫ω, anchorAverage (R:=R) (P:=P) V dk (φ i) ω
        ∂(nativeDisintegration F ζ hζ R P (nativeRecipe F ζ hζ R P) V).beta := by
  simp_rw [anchorAverage_sum_of_slices V dk a φ hφ]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro i hi
    exact (anchorAverage_integrable_of_slices V (φ i) (hφ i) dk).const_mul (a i)

end DedekindZetaZeroFree.FourierContinuation.ResidualFiniteAnchor

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.BoundaryPairings.SliceLinearity
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualFiniteBoundarySliceLinearityMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualFiniteBoundarySliceLinearityBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

theorem finiteBoundaryPair_source_sum_of_slices
    (Vnew : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk]
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (φ : ι → KPLiteralRaw.G F ζ hζ → ℂ)
    (hφ : ∀i j, Continuous (fun k : KPMsGreenFlux.K F =>
      φ i (KPMsGreenFlux.compactInsertion F ζ hζ k *
        (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) j).val))) (x : Core) :
    finiteBoundaryPair R HR HP Vnew dk (fun g => ∑i, a i * φ i g) (coreResidue R P C x) =
      ∑i, a i * finiteBoundaryPair R HR HP Vnew dk (φ i) (coreResidue R P C x) := by
  let ct := KPGlobalResidualConstruction.upperConstantTerm F ζ hζ
    (KPWildKernelUpperBound.quotientHaar F) (coreResidue R P C x)
  have hct : Continuous ct := ResidualBoundaryInvariance.upper_continuous _
    (coreResidue_raw_automorphic R P C x).1.1 (coreResidue_rational_subgroup R P C x)
  have he := ResidualFiniteAnchor.anchorIntegral_sum_of_slices (R:=HR) (P:=HP) Vnew dk a
    (fun i g => φ i g * star (ct g)) (by
      intro i j
      have hk : Continuous (KPMsGreenFlux.compactInsertion F ζ hζ) :=
        (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp
          (continuous_pi (fun a => continuous_subtype_val.comp (continuous_apply a)))
      let : IsTopologicalGroup (KPLiteralRaw.G F ζ hζ) :=
        (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
      exact (hφ i j).mul (hct.comp (hk.mul continuous_const)).star)
  simpa only [finiteBoundaryPair, ResidualFiniteAnchor.anchorAverage, ct,
    KPGlobalResidualConstruction.upperConstantTerm, Finset.sum_mul, mul_assoc] using he

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.SourceDifferentialWordSum
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualSourceWordSumMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualSourceWordSumBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

open _root_.DedekindZetaZeroFree.KPMsAngularSourceRecipe renaming finitePart_eq_finiteCover → finitePart_eq_finiteCover

theorem finiteBoundaryPair_source_words_sum
    (Vnew : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk]
    {ι : Type} [Fintype ι] (a : ι → ℂ)
    (v : ι → KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (w : ι → List (Fin (groupDimension F))) (x : Core) :
    finiteBoundaryPair R HR HP Vnew dk
      (fun g => ∑i, a i * actualRightWord F ζ hζ (w i) (v i).val.val g) (coreResidue R P C x) =
      ∑i, a i * finiteBoundaryPair R HR HP Vnew dk
        (actualRightWord F ζ hζ (w i) (v i).val.val) (coreResidue R P C x) := by
  apply finiteBoundaryPair_source_sum_of_slices
  intro i j
  exact ResidualPrincipalSlices.source_word_compact_continuous F ζ hζ (v i)
    ⟨(KPBoundedCuspFrames.actualFiniteRepresentative
      (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) j).val, by
        rw [finitePart_eq_finiteCover F ζ hζ]
        exact (KPBoundedCuspFrames.actualFiniteRepresentative
          (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) j).property⟩ (w i)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.ConstantTerms.RestrictedEvaluationCompactBounds
section






noncomputable section
open scoped Classical NumberField Topology NNReal
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open MomentSources KPGlobalTorusFiniteStages KPGlobalResidualConstruction KPCplxPrincipalSeriesCharts
open CurrentRepairedLocalBinding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

include N in
theorem restrictedSlot_upper_compact_bound
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀ j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (K : Set (LiteralSource.Raw R.A)) (hK : IsCompact K) :
    ∃ orders : Finset ℕ, ∃ B : ℝ≥0, B ≠ 0 ∧
      ∀ (v : complexCore) (a : LiteralSource.Raw R.A), a ∈ K →
        ‖∫ u : KPAdditiveQuotient F,
          LiteralSource.coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v)
            (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out u) *
              KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
                (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 a))
          ∂KPWildKernelUpperBound.quotientHaar F‖ ≤
        B * (orders.sup coreSeminorm) v := by
  let sr : RestrictedTensorSimple.Level (FaithfulSource.RepairedInducing.bad R P C) :=
    ⟨s.val, by
      rw [show FaithfulSource.RepairedInducing.bad R P C = LiteralSource.bad R.A P C from
        PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.badSet_eq_fullBad
          F R.A.zeta12 R.A.primitive_zeta12 P C]
      exact s.property⟩
  have hs : sourceLevel R P C sr = s := Subtype.ext rfl
  have hpin (v : complexCore) :
      coreEquiv R N P C (sourceSlot R N P C sr x w hw v) =
        restrictedSlotTensor R.A P C s x w hw v := by
    unfold sourceSlot
    rw [coreEquiv_stage]
    change RestrictedTensorSimple.stageInclusion _ _ _ (sourceLevel R P C sr) _ =
      RestrictedTensorSimple.stageInclusion _ _ _ s _
    congr 1
  obtain ⟨orders,B,hB,hb⟩ := current_upper_residue_slot_bound R N P C sr x  w hw K hK
  refine ⟨orders,B,hB,?_⟩
  intro v a ha
  have hh := hb v a ha
  rw [hpin] at hh
  have he : (orders.sup coreSeminorm) v =
      (orders.sup (chartSeminorm negativeParameter)) v.val := by
    change (orders.sup (SeminormFamily.comp (chartSeminorm negativeParameter) complexCore.subtype)) v = _
    rw [← SeminormFamily.finset_sup_comp, Seminorm.comp_apply]
    rfl
  simpa only [he] using hh
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.UniformInvariantLevel
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open NumberField IsDedekindDomain MomentSources KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
open KPGlobalResidualConstruction LiteralSource TensorActionSource ThetaExpansion KPLiteralRaw
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming pureComponent → pureComponent
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming exists_pure_product_level → exists_pure_product_level
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming pure_raw_fixed → pure_raw_fixed
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000

 theorem source_slot_uniform_level
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀ j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (v : complexCore) g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        quotientCoreEvaluator R.A P C (restrictedSlotTensor R.A P C s x w hw v) (g*u) =
          quotientCoreEvaluator R.A P C (restrictedSlotTensor R.A P C s x w hw v) g := by
  obtain ⟨D,hD⟩ := exists_pure_product_level R.A P C s x
  have hc := ActualFiniteFactor.productSubgroup_compact_open F ζ hζ D
  rw [EisensteinReferenceSections.SourceLevels.finite_eq F ζ hζ] at hc
  let J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨⟨(ActualFiniteFactor.productSubgroup F ζ hζ D).comap
      (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype,hc.2⟩,hc.1⟩
  refine ⟨J,?_⟩
  intro v g j hj
  obtain ⟨u,hu,heu⟩ := hj
  obtain ⟨raw,hr,he⟩ := hu
  have hj' : scalarQuotient F ζ hζ (amalgamation F ζ hζ raw) = j := he.trans heu
  rw [← hj']
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreValue R.A P C (restrictedSlotTensor R.A P C s x w hw v)
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
          scalarQuotient F ζ hζ (amalgamation F ζ hζ raw)) = _
      rw [← map_mul, ← map_mul, quotientCoreValue_raw]
      change rawCoreInsertion R.A P C (RestrictedTensorSimple.stageInclusion _ _ _ s
        (PiTensorProduct.tprod ℂ (Function.update x ⟨Sum.inl w,hw⟩ (harmonicInverse v)))) (g*raw) = _
      apply pure_raw_fixed R.A P C s _ g raw hr.1
      intro q
      have hp : pureComponent R.A P C s
          (Function.update x ⟨Sum.inl w,hw⟩ (harmonicInverse v)) (.inr q) =
            pureComponent R.A P C s x (.inr q) := by
        unfold pureComponent
        split_ifs
        · exact Function.update_of_ne (by intro h; cases congrArg Subtype.val h) _ _
        · rfl
      rw [hp,map_mul]
      exact hD q ⟨_,Subgroup.mem_iInf.mp hr.2 q⟩ _

private theorem core_residue_right_fixed
    (x : RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C))
    (u : Group R)
    (hf : ∀ z g, (coreFlatInsertion R P C x).val z (g*u) = (coreFlatInsertion R P C x).val z g)
    (g : Group R) : coreResidue R P C x (g*u) = coreResidue R P C x g := by
  let A := ownedLiteralResidueFamily (full_product_compact_iwasawa R)
  have ht := literal_cleared_finite_transfer A.E A.cleared A.germ
    (fun f g => (A.normal f g).meromorphicOn) (coreFlatInsertion R P C x)
    (fun _ : Fin 1 => coreFlatInsertion R P C x)
    (fun _ _ => (1 : ℂ)) (fun _ => analyticOnNhd_const) u
    (by
      intro z hz a
      simp only [Fin.sum_univ_one,one_mul]
      exact (A.germ.1 _ z hz (a*u)).trans ((show
        KPLiteralRaw.eisenstein F ζ hζ (fullProductCompact R) (coreFlatInsertion R P C x) z (a*u) =
          KPLiteralRaw.eisenstein F ζ hζ (fullProductCompact R) (coreFlatInsertion R P C x) z a from by
            unfold KPLiteralRaw.eisenstein
            simp only [← mul_assoc,hf]).trans (A.germ.1 _ z hz a).symm)) g
  rw [coreResidue_eq_owned_cleared]
  simpa only [Fin.sum_univ_one,one_mul] using ht

theorem restrictedSlot_uniform_residue_level
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀ j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val) :
    ∃ J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ (v : complexCore) g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) (g*u) =
          coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g := by
  obtain ⟨J,hJ⟩ := source_slot_uniform_level R P C s x w hw
  let L := EisensteinReferenceSections.SourceLevels.level F ζ hζ P C
  let U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ :=
    ⟨J.toOpenSubgroup ⊓ L.toOpenSubgroup,J.isCompact.inter_right L.toOpenSubgroup.isClosed⟩
  refine ⟨U,?_⟩
  intro v g u hu
  have huJ : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ J :=
    Subgroup.map_mono inf_le_left hu
  have huL : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ L :=
    Subgroup.map_mono inf_le_right hu
  have huK : u ∈ fullProductCompact R := by
    rw [EisensteinReferenceSections.SourceLevels.globalLevel_eq] at huL
    exact EisensteinReferenceSections.SourceLevels.refined_compact_le R P C huL
  apply core_residue_right_fixed R P C _ u _ g
  intro z a
  change Complex.exp _ * quotientCoreEvaluator R.A P C _ (a*u) =
    Complex.exp _ * quotientCoreEvaluator R.A P C _ a
  rw [hJ v a u huJ, DedekindZetaZeroFree.FourierContinuation.LiteralSource.height_compact R a ⟨u,huK⟩]
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.UniformBoundaryLevel
section







noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.ComplexLines
open NumberField IsDedekindDomain MomentSources KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
open KPGlobalResidualConstruction LiteralSource TensorActionSource ThetaExpansion KPLiteralRaw
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming pureComponent → pureComponent
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming exists_pure_product_level → exists_pure_product_level
open _root_.DedekindZetaZeroFree.FourierContinuation.LiteralSource renaming pure_raw_fixed → pure_raw_fixed
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000

open _root_.DedekindZetaZeroFree.FourierContinuation.ComplexLines renaming source_slot_uniform_level → source_slot_uniform_level

theorem restrictedSlot_uniform_source_residue_level
    (s : RestrictedTensorSimple.Level (LiteralSource.bad R.A P C))
    (x : ∀j : s.val, LiteralSource.Plus R.A P C j.val)
    (w : InfinitePlace F) (hw : Sum.inl w∈s.val) :
    ∃J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      (∀(v : complexCore) g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        quotientCoreEvaluator R.A P C (restrictedSlotTensor R.A P C s x w hw v) (g*u) =
          quotientCoreEvaluator R.A P C (restrictedSlotTensor R.A P C s x w hw v) g) ∧
      (∀(v : complexCore) g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
        coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) (g*u) =
          coreResidue R P C (restrictedSlotTensor R.A P C s x w hw v) g) := by
  obtain ⟨Us,hs⟩ := source_slot_uniform_level R P C s x w hw
  obtain ⟨Ur,hr⟩ := restrictedSlot_uniform_residue_level R P C s x w hw
  refine ⟨ResidualBoundaryRelevel.meetLevel F ζ hζ Us Ur, ?_, ?_⟩
  · intro v g u hu
    exact hs v g u (Subgroup.map_mono inf_le_left hu)
  · intro v g u hu
    exact hr v g u (Subgroup.map_mono inf_le_right hu)
end DedekindZetaZeroFree.FourierContinuation.ComplexLines

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.BoundaryPairings.FiniteCenterPairing
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable {n : ℕ} (U : Fin n → Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP

local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

variable (m : Fin n → ℕ)
variable (w : ∀i, Fin (m i) → List (Fin (groupDimension F)))
variable (a : ∀i, Fin (m i) → ℂ)

include M in
theorem finite_center_boundary_pairing
    (v : ∀i, Fin (m i) → KPContActualSphericalFlatStage.Stage F ζ hζ (U i))
    (Z : ∀i, Fin (m i) → KPContActualAllCuspSource.SmoothSections F ζ hζ D HR HP H (U i))
    (z : ∀i, Fin (m i) → KPContActualAllCuspSource.Sector F ζ hζ D HR HP H (U i))
    (Vnew : Level F ζ hζ)
    (hVU : ∀i, Vnew.toOpenSubgroup.toSubgroup ≤ (U i).toOpenSubgroup.toSubgroup)
    (hU : ∀i, cofinalLevel F ζ hζ (U i) = U i)
    (hz : ∀i j, KPContActualSmoothLineGluing.Represents F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ D HR HP H (U i)) HR HP H
      (Z i j).val (z i j))
    (hb : ∀i j, SphericalBoundaryProperty R P C D HR HP H (U i) (v i j) (z i j))
    (he : ∀i j g, KPMsGreenFlux.casimir F ζ hζ
      (KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ D HR HP H (U i) (Z i j)) g =
      KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0 *
        KPContActualCutoffPlusClearedGerm.groupScalar F ζ hζ D HR HP H (U i) (Z i j) g)
    (dk : Measure (KPMsGreenFlux.K F)) [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (x : Core)
    (hx : ∀i g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ (U i) →
      coreResidue R P C x (g*u)=coreResidue R P C x g)
    (f : smoothAllWordL2 HR)
    (hfx : ∀g, f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C x g) :
    (∫q, star (f.val q) * ResidualHilbertCenters.finiteCenterSum F ζ hζ D HR HP H
      U m w a Z q ∂ HR.quotientHaar) =
      ∑i, ∑j, a i j * (-1 : ℂ)^(w i j).length *
        finiteBoundaryPair R HR HP Vnew dk
          (KPContFlatSourceRecipe.flatR F ζ hζ 0 (v i j).val).val
          (actualRightWord F ζ hζ (w i j).reverse (coreResidue R P C x)) := by
  rw [ResidualHilbertCenters.finiteCenterSum_pairing_right F ζ hζ D HR HP H U m w a Z z hz
    (KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0) he f]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact spherical_word_boundary_pairing R P C D HR HP M (U i) Vnew (hVU i) (hU i)
    (v i j) (Z i j) (z i j) (hz i j) (hb i j) dk x (hx i) f (w i j) hfx

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Pairings.SourceReconstruction
section









noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualSourceReconstructionPairingMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualSourceReconstructionPairingBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

theorem finiteBoundaryPair_source_reconstruction
    (n : ℕ) (Us : Fin n → Level F ζ hζ) (m : Fin n → ℕ)
    (v : ∀i, Fin (m i) → KPContActualSphericalFlatStage.Stage F ζ hζ (Us i))
    (w : ∀i, Fin (m i) → List (Fin (groupDimension F)))
    (a : ∀i, Fin (m i) → ℂ)
    (Vnew : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F)) [IsFiniteMeasure dk]
    (x : Core)
    (hs : ∀g, quotientCoreEvaluator R.A P C x g =
      ∑i, ∑j, a i j * actualRightWord F ζ hζ (w i j)
        (KPContFlatSourceRecipe.flatR F ζ hζ 0 (v i j).val).val g) :
    finiteBoundaryPair R HR HP Vnew dk (quotientCoreEvaluator R.A P C x) (coreResidue R P C x) =
      ∑i, ∑j, a i j * finiteBoundaryPair R HR HP Vnew dk
        (actualRightWord F ζ hζ (w i j) (KPContFlatSourceRecipe.flatR F ζ hζ 0 (v i j).val).val)
        (coreResidue R P C x) := by
  have hzero (i : Fin n) (j : Fin (m i)) :
      (KPContFlatSourceRecipe.flatR F ζ hζ 0 (v i j).val).val = (v i j).val.val.val := by
    funext g
    simp only [KPContFlatSourceRecipe.flatR_formula,zero_mul,Complex.exp_zero,one_mul]
  simp_rw [hzero] at hs ⊢
  have hfun : quotientCoreEvaluator R.A P C x =
      fun g => ∑ij : Σi, Fin (m i), a ij.1 ij.2 *
        actualRightWord F ζ hζ (w ij.1 ij.2) (v ij.1 ij.2).val.val.val g := by
    funext g
    simpa only [Fintype.sum_sigma] using hs g
  rw [hfun]
  have he := finiteBoundaryPair_source_words_sum R P C HR HP Vnew dk
    (fun ij : Σi, Fin (m i) => a ij.1 ij.2)
    (fun ij => (v ij.1 ij.2).val) (fun ij => w ij.1 ij.2) x
  simpa only [Fintype.sum_sigma] using he

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Boundary.DifferentialWordAdjoints
section









noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualBoundaryWordAdjointMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualBoundaryWordAdjointBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

open _root_.DedekindZetaZeroFree.KPMsAngularSourceRecipe renaming finitePart_eq_finiteCover → finitePart_eq_finiteCover

theorem finiteBoundaryPair_word_adjoint (N : MomentSources.TraceHaarTransport R)

    (Vnew : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F))
    [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (x : Core) (f : smoothAllWordL2 HR)
    (hfx : ∀g, f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C x g)
    (w : List (Fin (groupDimension F))) :
    finiteBoundaryPair R HR HP Vnew dk t.val.val
      (actualRightWord F ζ hζ w.reverse (coreResidue R P C x)) =
    (-1 : ℂ)^w.length * finiteBoundaryPair R HR HP Vnew dk
      (actualRightWord F ζ hζ w t.val.val) (coreResidue R P C x) := by
  unfold finiteBoundaryPair
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ω
  let c := KPBoundedCuspFrames.actualFiniteRepresentative
    (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) ω.1
  let cfin : KPGlobalTorusFunctionData.finitePart F ζ hζ := ⟨c.val, by
    rw [finitePart_eq_finiteCover F ζ hζ]; exact c.property⟩
  exact ResidualPrincipalSlices.compact_source_upper_word_adjoint_haar R N P C  dk
    t x cfin _ (nativeAtlas F ζ hζ HR HP (nativeRecipe F ζ hζ HR HP) Vnew) ω.1
    f.val (fun v => (f.property v).1) hfx w

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.BoundaryPairings.NormExpansion
section








noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualCoreNormExpansionMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualCoreNormExpansionBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

include M D in
theorem exists_core_norm_boundary_expansion
    (J : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F))
    [IsProbabilityMeasure dk] [dk.IsHaarMeasure]
    (x : Core)
    (hx : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
      coreResidue R P C x (g*u)=coreResidue R P C x g) :
    ∃(n : ℕ) (Us : Fin n → Level F ζ hζ) (m : Fin n → ℕ)
      (v : ∀i, Fin (m i) → KPContActualSphericalFlatStage.Stage F ζ hζ (Us i))
      (w : ∀i, Fin (m i) → List (Fin (groupDimension F)))
      (a : ∀i, Fin (m i) → ℂ) (f : smoothAllWordL2 HR) (Vnew : Level F ζ hζ),
      Vnew.toOpenSubgroup.toSubgroup ≤ J.toOpenSubgroup.toSubgroup ∧
      (∀i, Vnew.toOpenSubgroup.toSubgroup ≤ (Us i).toOpenSubgroup.toSubgroup) ∧
      (∀g, f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C x g) ∧
      (∀g, quotientCoreEvaluator R.A P C x g =
        ∑i, ∑j, a i j * actualRightWord F ζ hζ (w i j)
          (KPContFlatSourceRecipe.flatR F ζ hζ 0 (v i j).val).val g) ∧
      (∫q, star (f.val q)*f.val q ∂ HR.quotientHaar) =
        ∑i, ∑j, a i j * (-1 : ℂ)^(w i j).length *
          finiteBoundaryPair R HR HP Vnew dk
            (KPContFlatSourceRecipe.flatR F ζ hζ 0 (v i j).val).val
            (actualRightWord F ζ hζ (w i j).reverse (coreResidue R P C x)) := by
  let A := TensorActionSource.ownedLiteralResidueFamily (ThetaExpansion.full_product_compact_iwasawa R)
  obtain ⟨n,Us,m,v,w,B,Z,z,hfix,haux,hz,hgraph,hb,hnative,hcus,hsource,hres⟩ :=
    ResidualHilbertCenters.finite_owned_refined_boundary_centers R P C D HR HP H J
      (ThetaExpansion.fullProductCompact R) (ThetaExpansion.full_product_compact_iwasawa R)
      (TensorActionSource.asLiteralFlat (coreFlatInsertion R P C x)) A
  let a := fun i j => B i j 0
  let f : smoothAllWordL2 HR :=
    ⟨ResidualHilbertCenters.finiteCenterSum F ζ hζ D HR HP H Us m w a Z,
      ResidualHilbertCenters.finiteCenterSum_mem F ζ hζ D HR HP H Us m w a Z z hz
        (KPContinuation.spectralCoordinate (KPCuspLogShape.dimension F : ℤ) 0) hnative⟩
  have hfx (g) : f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C x g := by
    rw [coreResidue_eq_owned_cleared]
    exact (ResidualHilbertCenters.finiteCenterSum_lift F ζ hζ D HR HP H Us m w a Z g).trans
      (hres g).symm
  obtain ⟨Vnew,hVJ,hVU⟩ := ResidualBoundaryRelevel.exists_common_level F ζ hζ J n Us
  refine ⟨n,Us,m,v,w,a,f,Vnew,hVJ,hVU,hfx,?_,?_⟩
  · intro g
    have hh := hsource g
    change (coreFlatInsertion R P C x).val 0 g = _ at hh
    rw [coreFlatInsertion_zero] at hh
    exact hh
  · exact finite_center_boundary_pairing R P C D HR HP M Us m w a v Z z Vnew hVU hfix
      hz hb hnative dk x
      (fun i g u hu => hx g u (Subgroup.map_mono (haux i) hu)) f hfx

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.ResidualRepresentations.QuotientRealization
section








noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualCoreQuotientMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualCoreQuotientBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

def coreResidueQuotient : Core →ₗ[ℂ] (KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ) where
  toFun x q := coreResidue R P C x (Quotient.out q)
  map_add' := by
    intro x y
    funext q
    exact congrFun (map_add (coreResidue R P C) x y) (Quotient.out q)
  map_smul' := by
    intro a x
    funext q
    exact congrFun (map_smul (coreResidue R P C) a x) (Quotient.out q)

theorem coreResidueQuotient_eq_of_lift (x : Core)
    (f : KPSmoothLocalQuotientCharts.X F ζ hζ → ℂ)
    (hf : ∀g, f (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C x g) :
    coreResidueQuotient R P C x = f := by
  funext q
  change coreResidue R P C x (Quotient.out q)=f q
  rw [←hf]
  exact congrArg f (Quotient.out_eq q)

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.BoundaryPairings.LevelChange
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualCoreBoundaryRelevelMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualCoreBoundaryRelevelBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

include M in
theorem finiteBoundaryPair_core_relevel
    (U₁ U₂ : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F))
    [IsFiniteMeasure dk] [dk.IsHaarMeasure] (x : Core)
    (hs₁ : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U₁ →
      quotientCoreEvaluator R.A P C x (g*u)=quotientCoreEvaluator R.A P C x g)
    (hs₂ : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U₂ →
      quotientCoreEvaluator R.A P C x (g*u)=quotientCoreEvaluator R.A P C x g)
    (hx₁ : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U₁ →
      coreResidue R P C x (g*u)=coreResidue R P C x g)
    (hx₂ : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ U₂ →
      coreResidue R P C x (g*u)=coreResidue R P C x g) :
    finiteBoundaryPair R HR HP U₁ dk (quotientCoreEvaluator R.A P C x) (coreResidue R P C x) =
    finiteBoundaryPair R HR HP U₂ dk (quotientCoreEvaluator R.A P C x) (coreResidue R P C x) := by
  obtain ⟨t,ht⟩ := core_source_zero_exists R P C x
  have ht₀ (g) : t.val.val g = quotientCoreEvaluator R.A P C x g := by
    simpa only [KPContFlatSourceRecipe.flatR_formula, zero_mul, Complex.exp_zero, one_mul] using ht g
  have h₁ := boundary_full_mass_eq_beta R P C M U₁ dk t x
    (fun g u hu => by rw [ht₀, ht₀]; exact hs₁ g u hu) hx₁
  have h₂ := boundary_full_mass_eq_beta R P C M U₂ dk t x
    (fun g u hu => by rw [ht₀, ht₀]; exact hs₂ g u hu) hx₂
  have he := h₁.symm.trans h₂
  simpa only [finiteBoundaryPair, boundaryProduct, ht, KPGlobalResidualConstruction.upperConstantTerm] using he

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.BoundaryPairings.NormIdentity
section









noncomputable section
open scoped Classical NumberField Topology BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPMsActualAngularSource KPMsNativeOffsetMass KPMsNativeOffsetComparison
open KPContSectorCoveredQuotientVocabulary KPContFlatCuspIncomingEvaluation
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPContSectorQuotientRelationsComparison renaming K_U_compact → K_U_compact
open _root_.DedekindZetaZeroFree renaming canonicalRealization → canonicalRealization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : KPGlobalTorusFiniteStages.CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : KPGlobalTorusFiniteStages.LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "Core" => RestrictedTensorSimple.Core (Plus R.A P C) (plusReference R.A P C) (bad R.A P C)
variable (D : KPGlobalTorusInducingPlan.ModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (HR : KPSmoothLocalQuotientCharts.HaarRecipe F R.A.zeta12 R.A.primitive_zeta12)
variable (HP : KPMsFixedHaarDisintegration.SphericalTransport F R.A.zeta12 R.A.primitive_zeta12)
variable (M : NativeMeasuredSource F R.A.zeta12 R.A.primitive_zeta12 HR HP)
variable (U : Level F R.A.zeta12 R.A.primitive_zeta12)
local notation "H" => nativeFamily F ζ hζ HR HP
local notation "V" => EisensteinSmoothGerms.ScalarSource.atlasLevel F ζ hζ U
local instance ResidualCoreNormIdentityMeasurable (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : MeasurableSpace K := borel K
local instance ResidualCoreNormIdentityBorel (K : Subgroup (KPLiteralRaw.G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

open ResidualWeakEnergy KPContActualSphericalRightFieldIdentification
open KPMsClearedTruncationL2.NativeWordBridge

include M D in
theorem exists_core_norm_boundary_identity
    (N : MomentSources.TraceHaarTransport R)
    (J : Level F ζ hζ) (dk : Measure (KPMsGreenFlux.K F))
    [IsProbabilityMeasure dk] [dk.IsHaarMeasure] (x : Core)
    (hsJ : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
      quotientCoreEvaluator R.A P C x (g*u)=quotientCoreEvaluator R.A P C x g)
    (hxJ : ∀g u, u∈KPGlobalTorusFunctionData.globalLevel F ζ hζ J →
      coreResidue R P C x (g*u)=coreResidue R P C x g) :
    ∃ f : smoothAllWordL2 HR,
      (∀g, f.val (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g)=coreResidue R P C x g) ∧
      (∫q, star (f.val q)*f.val q ∂ HR.quotientHaar) =
        finiteBoundaryPair R HR HP J dk (quotientCoreEvaluator R.A P C x) (coreResidue R P C x) := by
  obtain ⟨n,Us,m,v,w,a,f,Vnew,hVJ,hVU,hfx,hs,hpair⟩ :=
    exists_core_norm_boundary_expansion R P C D HR HP M J dk x hxJ
  refine ⟨f,hfx,?_⟩
  have hzero (i : Fin n) (j : Fin (m i)) :
      (KPContFlatSourceRecipe.flatR F ζ hζ 0 (v i j).val).val = (v i j).val.val.val := by
    funext g
    simp only [KPContFlatSourceRecipe.flatR_formula,zero_mul,Complex.exp_zero,one_mul]
  calc
    _ = ∑i, ∑j, a i j * (-1 : ℂ)^(w i j).length *
        finiteBoundaryPair R HR HP Vnew dk (v i j).val.val.val
          (actualRightWord F ζ hζ (w i j).reverse (coreResidue R P C x)) := by
            simpa only [hzero] using hpair
    _ = ∑i, ∑j, a i j * finiteBoundaryPair R HR HP Vnew dk
        (actualRightWord F ζ hζ (w i j) (v i j).val.val.val) (coreResidue R P C x) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [finiteBoundaryPair_word_adjoint R P C HR HP N  Vnew dk (v i j).val x f hfx]
      have he : (-1 : ℂ)^(w i j).length * (-1 : ℂ)^(w i j).length = 1 := by
        rw [←mul_pow]; norm_num
      rw [mul_assoc, ←mul_assoc ((-1 : ℂ)^(w i j).length) ((-1 : ℂ)^(w i j).length), he, one_mul]
    _ = finiteBoundaryPair R HR HP Vnew dk (quotientCoreEvaluator R.A P C x) (coreResidue R P C x) := by
      symm
      simpa only [hzero] using finiteBoundaryPair_source_reconstruction R P C HR HP
        n Us m v w a Vnew dk x hs
    _ = _ := finiteBoundaryPair_core_relevel R P C HR HP M Vnew J dk x
      (fun g u hu => hsJ g u (Subgroup.map_mono hVJ hu)) hsJ
      (fun g u hu => hxJ g u (Subgroup.map_mono hVJ hu)) hxJ

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.RestrictedTensors.OperatorWords
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages MomentSources HCGeneration
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
variable (μ : ∀ q : KPFinitePlace F, Measure (q.adicCompletion F))
variable [hhaar : ∀ q, (μ q).IsAddHaarMeasure]
variable (hμ : ∀ q, μ q ((ValuativeRel.valuation (q.adicCompletion F)).integer : Set _) = 1)
local notation "H" => actualImageData R P C μ hμ
local notation "W" => actualLocal R H
local notation "E" => bad R.A P C
local notation "e" => actualReference R P C μ hμ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem actual_stageImageQuotient (s : RestrictedTensorSimple.Level E) :
    stageImageQuotient R P C H s = TensorActionSource.sourceStageQuotient R H s.val := rfl

def actualStageGenerator (s : RestrictedTensorSimple.Level E) :
    StageGenerator R P C s → Module.End ℂ (RestrictedTensorSimple.Stage W s.val) :=
  stageImageGenerator R P C H s

theorem actualCoreResidue_stage_generator (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level E) (b : StageGenerator R P C s)
    (x : RestrictedTensorSimple.Stage W s.val) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s
      (actualStageGenerator R P C μ hμ s b x)) =
    stageScalarGenerator R P C s b
      (actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s x)) := by
  obtain ⟨u, rfl⟩ := TensorActionSource.sourceStageQuotient_surjective R H s.val x
  have hq := stageImageQuotient_generator R P C H s b u
  rw [actual_stageImageQuotient] at hq
  change actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s
    (stageImageGenerator R P C H s b (TensorActionSource.sourceStageQuotient R H s.val u))) = _
  apply Eq.trans (congrArg (fun y : RestrictedTensorSimple.Stage W s.val =>
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s y)) hq.symm)
  apply Eq.trans (actualCoreResidue_source_stage R P C μ hμ N s
    (stageGenerator R P C s b u))
  apply Eq.trans (coreResidue_stage_generator R P C s b u)
  exact congrArg (stageScalarGenerator R P C s b)
    (actualCoreResidue_source_stage R P C μ hμ N s u).symm

def actualStageWord (s : RestrictedTensorSimple.Level E) :
    List (StageGenerator R P C s) → Module.End ℂ (RestrictedTensorSimple.Stage W s.val)
  | [] => LinearMap.id
  | b :: w => (actualStageGenerator R P C μ hμ s b).comp (actualStageWord s w)

theorem actualCoreResidue_stage_word (N : TraceHaarTransport R)
    (s : RestrictedTensorSimple.Level E) (w : List (StageGenerator R P C s))
    (x : RestrictedTensorSimple.Stage W s.val) :
    actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s
      (actualStageWord R P C μ hμ s w x)) =
    stageScalarWord R P C s w
      (actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s x)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change actualCoreResidue R P C μ hμ N (RestrictedTensorSimple.stageInclusion W e E s
      (actualStageGenerator R P C μ hμ s b (actualStageWord R P C μ hμ s w x))) = _
    rw [actualCoreResidue_stage_generator, ih]
    rfl

end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end
