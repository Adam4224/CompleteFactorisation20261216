-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0543
public import DZ436.P0537
public import DZ436.P0519
public import DZ436.P0545
public import DZ436.P0571
public import DZ436.P0526
public import DZ436.P0549
public import DZ436.P0294
public import DZ436.P0523
public import DZ436.P0260
public import DZ436.P0484
public import DZ436.P0534
public import DZ436.P0394
public import DZ436.P0395
public import DZ436.P0481
public import DZ436.P0460

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.Chamber.MeanZeroEnergyTails
section









noncomputable section
open scoped Classical NumberField BigOperators ContDiff ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualChamberMeanZeroAdapter

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
variable (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)

variable (a : Cusps F ζ hζ C R P H U)

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
variable (f : ℂ → S)

def jetScalar (k : ℕ) (s : ℂ) (p : KPCuspCharts.Coordinates F) : ℂ :=
  parameterScalar F ζ hζ C R P H U a ι f k s (KPCuspCharts.toArch F p)

def gradientSq (k : ℕ) (s : ℂ) (p : KPCuspCharts.Coordinates F) : ℝ :=
  let w := HyperbolicChart.differential (d F)
    (parameterScalar F ζ hζ C R P H U a ι f k s ∘ KPMeanZeroWeightedEnergy.archCoordinates (d F))
    (KPMeanZeroWeightedEnergy.realCoordinates (d F) (KPCuspCharts.toArch F p))
  ∑ i, ∑ j, ‖w i j‖ ^ 2

def energyDensity (k : ℕ) (s : ℂ) (A : ℝ) (p : KPCuspCharts.Coordinates F) : ℝ :=
  Real.exp (2 * A * p.2) *
    (‖jetScalar F ζ hζ C R P H U a ι f k s p‖ ^ 2 +
      gradientSq F ζ hζ C R P H U a ι f k s p)

def energy (k : ℕ) (s : ℂ) (A T : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in tail F T, ENNReal.ofReal (energyDensity F ζ hζ C R P H U a ι f k s A p)
    ∂endMeasure F ζ hζ C R P H U a

variable {T₀ : ℝ}
variable (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (level F ζ hζ C R P H U) R P H T₀)
variable (χ : Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T₀)
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

def correctionMeanZeroSheet (s : ℂ) (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) : ℂ :=
  KPContActualChamberOutgoingAdapter.correctionSheet F ζ hζ C R P H U a ι buffer f χ source
    s t x b ε - (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      (KPContActualChamberOutgoingAdapter.zeroMode F ζ hζ C R P H U a ι buffer f χ source
        s t b).val (QuotientAddGroup.mk x)

structure Properties : Prop where
  fiber_probability : ∀ a, @IsProbabilityMeasure
    (KPContFlatCuspIncomingEvaluation.KernelTorus F ζ hζ C R P H U a) _
    (fiberMeasure F ζ hζ C R P H U a)

  fiber_integrable : ∀ a k s, s ∈ V → ∀ t b ε,
    Integrable (fun z : KernelTorus F ζ hζ C R P H U a =>
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out z) b ε)
      (fiberMeasure F ζ hζ C R P H U a)

  representative_independent : ∀ a k s, s ∈ V → ∀ t b ε,
    ∀ x y : KPCuspCharts.Horizontal F,
      (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y →
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε =
        meanZeroJetSheet F ζ hζ C R P H U a ι f k s t y b ε

  mean_zero : ∀ a k s, s ∈ V → ∀ t b,
    KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
      (fun ε => ∫ z : KernelTorus F ζ hζ C R P H U a,
        meanZeroJetSheet F ζ hζ C R P H U a ι f k s t (Quotient.out z) b ε
        ∂fiberMeasure F ζ hζ C R P H U a) = 0

  smooth : ∀ a k s, s ∈ V →
    ContDiffOn ℝ (⊤ : ℕ∞) (parameterScalar F ζ hζ C R P H U a ι f k s)
      {z | buffer.τ < KPCuspLogShape.meanHeight (d F) z}

  jet_formula : ∀ a k s, s ∈ V → ∀ t x b ε,
    iteratedDerivWithin k
      (fun w => meanZeroJetSheet F ζ hζ C R P H U a ι f 0 w t x b ε) V s =
        meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε
  coordinate_jet : ∀ a k s, s ∈ V → ∀ p,
    jetScalar F ζ hζ C R P H U a ι f k s p =
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s p.2 p.1.1 p.1.2 1

  sheets : ∀ a k s, s ∈ V → ∀ t x b ε,
    meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b 1

  above_collars : ∀ a k s, s ∈ V → ∀ t x b ε,
    buffer.τ < t → T₀ + 1 ≤ t →
    meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε =
      iteratedDerivWithin k
        (fun w => correctionMeanZeroSheet F ζ hζ C R P H U a ι f buffer χ source w t x b ε) V s

  weighted_tails : ∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ k : ℕ,
    ∀ A : ℝ, 0 ≤ A → ∃ T B : ℝ,
      0 ≤ T ∧ (H.atlas (level F ζ hζ C R P H U)).threshold < T ∧
      buffer.τ < T ∧ T₀ + 1 < T ∧ 0 ≤ B ∧
      (∀ a s, s ∈ K →
        IntegrableOn (energyDensity F ζ hζ C R P H U a ι f k s A) (tail F T)
          (endMeasure F ζ hζ C R P H U a) ∧
        energy F ζ hζ C R P H U a ι f k s A T ≤ ENNReal.ofReal B ∧
        (∫ p in tail F T, energyDensity F ζ hζ C R P H U a ι f k s A p
          ∂endMeasure F ζ hζ C R P H U a) ≤ B) ∧
      ∀ R' : ℝ, T ≤ R' → ∀ a s, s ∈ K →
        IntegrableOn (energyDensity F ζ hζ C R P H U a ι f k s 0) (tail F R')
          (endMeasure F ζ hζ C R P H U a) ∧
        energy F ζ hζ C R P H U a ι f k s 0 R' ≤ ENNReal.ofReal (B * Real.exp (-2 * A * R')) ∧
        (∫ p in tail F R', energyDensity F ζ hζ C R P H U a ι f k s 0 p
          ∂endMeasure F ζ hζ C R P H U a) ≤ B * Real.exp (-2 * A * R')

section Growth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem cauchy_bound (W : Set ℂ) (hW : IsOpen W)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g W)
    (k : ℕ) (s : ℂ) (r C : ℝ) (hr : 0 < r)
    (hball : Metric.closedBall s r ⊆ W)
    (hb : ∀ z ∈ Metric.sphere s r, ‖g z‖ ≤ C) :
    ‖iteratedDerivWithin k g W s‖ ≤ (k.factorial : ℝ) * C / r ^ k := by
  have hs : s ∈ W := hball (Metric.mem_closedBall_self hr.le)
  rw [iteratedDerivWithin_eq_iteratedDeriv hW.uniqueDiffOn
    (((hg.contDiffOn hW) s hs).contDiffAt (hW.mem_nhds hs)) hs]
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr _ hb
  exact hg.diffContOnCl_ball hball
private theorem cuspSheet_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (a : Cusps F ζ hζ C R P H U) (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    DifferentiableOn ℂ
      (fun s => KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t x b ε) V := by
  let g := KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε
  let A : Set (KPContActualChamberNormalSeries.G F ζ hζ) := {g}
  letI : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_singleton
  have hh := KPContActualChamberNormalSeries.compactMixedJet_holomorphic
    F ζ hζ U ι f hι hf 0 [] A isCompact_singleton
  have hd := (ContinuousMap.evalCLM ℂ (⟨g,Set.mem_singleton g⟩ : A)).differentiable.comp_differentiableOn hh
  apply hd.congr
  intro s hs
  simp [KPContActualChamberNormalSeries.compactMixedJet, hs,
    KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord,
    KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet, g]

theorem cuspJet_exponential_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ C₀ M : ℝ, 0 ≤ C₀ ∧ 0 ≤ M ∧
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K,
        ∀ xb : KPCuspCharts.Cross F, ∀ ε : rootsOfUnity 3 F, ∀ t : ℝ, 0 ≤ t →
          ‖KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s
            t xb.1 xb.2 ε‖ ≤ C₀ * Real.exp (M*t) := by
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open KPChamberL2Defect.chamber_isOpen hKV
  obtain ⟨C₀, M, hC₀, hM, hb⟩ := KPContinuation.ChamberModerateGrowth.actualCuspSheet_global_exponential_bound
    F ζ hζ C R P H U ι hι f hf (Metric.cthickening r K) hK.cthickening hrV
  refine ⟨(k.factorial : ℝ) * C₀ / r^k, M,
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀) (pow_nonneg hr.le _), hM, ?_⟩
  intro a s hs xb ε t ht
  have hball := (Metric.closedBall_subset_cthickening hs r).trans hrV
  have hh := cauchy_bound V KPChamberL2Defect.chamber_isOpen
    (fun z => KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 z t xb.1 xb.2 ε)
    (cuspSheet_holomorphic F ζ hζ C R P H U ι f hι hf a t xb.1 xb.2 ε)
    k s r (C₀ * Real.exp (M*t)) hr hball (fun z hz =>
      hb a z (Metric.closedBall_subset_cthickening hs r (Metric.sphere_subset_closedBall hz)) xb ε t ht)
  rw [KPContActualChamberCasimirJets.cusp_restriction_commute
    F ζ hζ C R P H U ι f hι hf a k s (hKV hs)] at hh
  convert hh using 1 <;> ring

theorem meanZeroJet_exponential_bound (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ C₀ M : ℝ, 0 ≤ C₀ ∧ 0 ≤ M ∧
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K,
        ∀ xb : KPCuspCharts.Cross F, ∀ ε : rootsOfUnity 3 F, ∀ t : ℝ, 0 ≤ t →
          ‖meanZeroJetSheet F ζ hζ C R P H U a ι f k s
            t xb.1 xb.2 ε‖ ≤ C₀ * Real.exp (M*t) := by
  obtain ⟨C₀, M, hC₀, hM, hb⟩ := cuspJet_exponential_bound
    F ζ hζ C R P H U ι f hι hf K hK hKV k
  refine ⟨2*C₀, M, mul_nonneg (by norm_num) hC₀, hM, ?_⟩
  intro a s hs xb ε t ht
  let μ := KPContActualChamberOutgoingAdapter.fiberMeasure F ζ hζ C R P H U a
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  have hi : ∀ η : rootsOfUnity 3 F, ‖∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t
        (Quotient.out z) xb.2 η ∂μ‖ ≤ C₀ * Real.exp (M*t) := by
    intro η
    have hh := norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall (fun z : KernelTorus F ζ hζ C R P H U a =>
        hb a s hs ((Quotient.out z),xb.2) η t ht))
    letI : IsProbabilityMeasure μ := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
    simpa [Measure.real] using hh
  have hp := KPContinuation.ChamberModerateGrowth.zeroProjection_norm_le F ζ hζ C R P H U a _ (C₀ * Real.exp (M*t))
    (mul_nonneg hC₀ (Real.exp_nonneg _)) hi (QuotientAddGroup.mk xb.1)
  change ‖(KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a μ k s t xb.2).val
    (QuotientAddGroup.mk xb.1)‖ ≤ C₀ * Real.exp (M*t) at hp
  unfold KPContActualChamberMeanZeroAdapter.meanZeroJetSheet
  calc
    _ ≤ ‖KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t xb.1 xb.2 ε‖ +
        ‖(KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
          (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a μ k s t xb.2).val
            (QuotientAddGroup.mk xb.1)‖ := norm_sub_le _ _
    _ ≤ (C₀ * Real.exp (M*t)) + (C₀ * Real.exp (M*t)) := by
      rw [norm_mul, KPContSectorCoveredQuotientVocabulary.chi_norm, one_mul]
      exact add_le_add (hb a s hs xb ε t ht) hp
    _ = _ := by ring

theorem meanZeroJet_negative_weighted_mass (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ) :
    ∃ b₀ B : ℝ, b₀ < 0 ∧ 0 ≤ B ∧
      ∀ a : Cusps F ζ hζ C R P H U, ∀ s ∈ K, ∀ ε : rootsOfUnity 3 F,
        (∫⁻ p in {p : KPCuspCharts.Coordinates F | 0 < p.2},
          ENNReal.ofReal (Real.exp (2*b₀*p.2) *
            ‖meanZeroJetSheet F ζ hζ C R P H U a ι f k s p.2 p.1.1 p.1.2 ε‖ ^ 2)
          ∂endMeasure F ζ hζ C R P H U a) ≤ ENNReal.ofReal B := by
  obtain ⟨C₀, M, hC₀, hM, hb⟩ := meanZeroJet_exponential_bound
    F ζ hζ C R P H U ι f hι hf K hK hKV k
  let b₀ := -M-1
  let I := fun a : KPContFlatCuspIncomingEvaluation.Cusps F ζ hζ C R P H U =>
    ∫⁻ p in {p : KPCuspCharts.Coordinates F | 0 < p.2}, ENNReal.ofReal (Real.exp (-2*p.2))
      ∂KPContActualChamberMeanZeroAdapter.endMeasure F ζ hζ C R P H U a
  have hI : ∀ a, I a < (∞ : ℝ≥0∞) := by
    intro a
    exact KPContinuation.ChamberModerateGrowth.end_exponential_mass_finite F ζ hζ C R P H U a (-2)
      (by have hd : 0 ≤ (KPCuspLogShape.dimension F : ℝ) := Nat.cast_nonneg _; linarith) 0
  let A : ℝ≥0∞ := ENNReal.ofReal (C₀^2) * ∑ a, I a
  have hA : A < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.mpr (fun a _ => hI a))
  refine ⟨b₀, A.toReal, by dsimp [b₀]; linarith, ENNReal.toReal_nonneg, ?_⟩
  intro a s hs ε
  rw [ENNReal.ofReal_toReal hA.ne]
  have hbound : ∀ p : KPCuspCharts.Coordinates F, 0 < p.2 →
      Real.exp (2*b₀*p.2) *
        ‖KPContActualChamberMeanZeroAdapter.meanZeroJetSheet F ζ hζ C R P H U a ι f k s
          p.2 p.1.1 p.1.2 ε‖ ^ 2 ≤ C₀^2 * Real.exp (-2*p.2) := by
    intro p hp
    have hh := hb a s hs p.1 ε p.2 hp.le
    have hsq := mul_self_le_mul_self (norm_nonneg _) hh
    have he : Real.exp (2*b₀*p.2) * (C₀ * Real.exp (M*p.2)) ^ 2 =
        C₀^2 * Real.exp (-2*p.2) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp _) (C₀^2), mul_assoc,
        ← Real.exp_add]
      congr 2
      dsimp [b₀]
      ring
    exact (mul_le_mul_of_nonneg_left (by simpa only [pow_two] using hsq) (Real.exp_nonneg _)).trans_eq he
  calc
    _ ≤ ∫⁻ p in {p : KPCuspCharts.Coordinates F | 0 < p.2},
        ENNReal.ofReal (C₀^2) * ENNReal.ofReal (Real.exp (-2*p.2))
        ∂KPContActualChamberMeanZeroAdapter.endMeasure F ζ hζ C R P H U a := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurable_snd measurableSet_Ioi)] with p hp
      rw [← ENNReal.ofReal_mul (sq_nonneg C₀)]
      exact ENNReal.ofReal_le_ofReal (hbound p hp)
    _ = ENNReal.ofReal (C₀^2) * I a := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ A := mul_le_mul_right (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)) _

end Growth

section Algebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
private theorem integral_extension {B T : Type*}
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace T] [BorelSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ]
    (π : C(B,T)) (hπ : Function.Surjective π) :
    ∃ I : C(B,ℂ) →L[ℂ] ℂ, ∀ u : C(T,ℂ), I (u.comp π) = ∫ q, u q ∂μ := by
  let J : C(T,ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun u => ∫ q, u q ∂μ
      map_add' := fun u v => integral_add
        (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c u => integral_smul c u }
    1 (by
      intro u
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (Filter.Eventually.of_forall (u.norm_coe_le_norm)))
  let j : C(T,ℂ) →ₗᵢ[ℂ] C(B,ℂ) :=
    { toLinearMap := (ContinuousMap.compCLM ℂ ℂ π).toLinearMap
      norm_map' := by
        intro u
        apply le_antisymm
        · exact (ContinuousMap.norm_le _ (norm_nonneg u)).mpr (fun x => u.norm_coe_le_norm (π x))
        · exact (ContinuousMap.norm_le _ (norm_nonneg (u.comp π))).mpr (fun q => by
            obtain ⟨x, rfl⟩ := hπ q
            exact (u.comp π).norm_coe_le_norm x) }
  obtain ⟨I,hI,_⟩ := exists_extension_norm_eq j.toLinearMap.range
    (J.comp j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨I, fun u => ?_⟩
  have h := hI (j.equivRange u)
  have hi : (j.equivRange u).val = u.comp π := by
    rw [LinearIsometry.equivRange_apply_coe]; rfl
  have hj : (J.comp j.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap) (j.equivRange u) = J u := by
    change J (j.equivRange.symm (j.equivRange u)) = J u
    rw [LinearIsometryEquiv.symm_apply_apply]
  rw [hi, hj] at h
  exact h

private theorem kernel_integral_holomorphic (hι : Function.Injective ι)
    (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    (t : ℝ) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    DifferentiableOn ℂ (fun s => ∫ z : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f s
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out z) b ε)
      ∂fiberMeasure F ζ hζ C R P H U a) V := by
  letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
  letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  obtain ⟨B,hB,hrep⟩ := KPContinuation.ChamberModerateGrowth.compact_kernel_representatives F ζ hζ C R P H U a
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let π : C(B,KernelTorus F ζ hζ C R P H U a) :=
    ⟨fun x => QuotientAddGroup.mk x.val, QuotientAddGroup.continuous_mk.comp continuous_subtype_val⟩
  have hπ : Function.Surjective π := fun q => by
    obtain ⟨x,hx,he⟩ := hrep q
    exact ⟨⟨x,hx⟩,he⟩
  obtain ⟨I,hI⟩ := integral_extension (fiberMeasure F ζ hζ C R P H U a) π hπ
  let c : KPCuspCharts.Horizontal F → KPContActualChamberNormalSeries.G F ζ hζ :=
    fun x => KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε
  have hc : Continuous c := by
    have harch : Continuous (fun x : KPCuspCharts.Horizontal F => KPCuspCharts.toArch F ((x,b),t)) :=
      (KPCuspCharts.toArch_contDiff F).continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    have hsec := (KPContSectorArchSphericalFibers.section_continuous F ζ hζ).comp harch
    have hins := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.1.comp hsec
    exact continuous_const.mul (hins.mul continuous_const)
  let A := c '' B
  have hA : IsCompact A := hB.image hc
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let cB : C(B,A) := ⟨fun x => ⟨c x.val, ⟨x.val,x.property,rfl⟩⟩,
    (hc.comp continuous_subtype_val).subtype_mk _⟩
  let g : ℂ → C(B,ℂ) := fun s =>
    (KPContActualChamberNormalSeries.compactMixedJet F ζ hζ U ι f hι hf 0 [] A s).comp cB
  have hg : DifferentiableOn ℂ g V :=
    (ContinuousMap.compCLM ℂ ℂ cB).differentiable.comp_differentiableOn
      (KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf 0 [] A hA)
  apply (I.differentiable.comp_differentiableOn hg).congr
  intro s hs
  let u : C(KernelTorus F ζ hζ C R P H U a,ℂ) :=
    ⟨fun q => KPContActualChamberNormalSeries.E F ζ hζ U ι f s
      (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out q) b ε), by
      simpa only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet,
        iteratedDerivWithin_zero] using
        KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_continuous F ζ hζ C R P H U ι hι f hf a s hs t b ε⟩
  have he : g s = u.comp π := by
    ext x
    have hp := KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative F ζ hζ C R P H U
      ι hι f hf a s hs t x.val (Quotient.out (π x)) b ε (Quotient.out_eq (π x)).symm
    simpa [g, KPContActualChamberNormalSeries.compactMixedJet, hs, cB, c,
      KPContActualChamberNormalSeries.mixedJet, KPContActualChamberNormalSeries.rightWord,
      KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet, u] using hp
  change (∫ z, u z ∂fiberMeasure F ζ hζ C R P H U a) = I (g s)
  rw [he]
  exact (hI u).symm

include hι hf in
private theorem projection_holomorphic (t : ℝ) (b : KPCuspCharts.Shape F)
    (q : KernelTorus F ζ hζ C R P H U a) :
    DifferentiableOn ℂ (fun z => (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U
      ι f a (fiberMeasure F ζ hζ C R P H U a) 0 z t b).val q) V := by
  letI := Fintype.ofFinite (rootsOfUnity 3 F)
  let J : (rootsOfUnity 3 F → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun e => (KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a e).val q
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
  have he : DifferentiableOn ℂ (fun z ε => ∫ q : KernelTorus F ζ hζ C R P H U a,
      KPContActualChamberNormalSeries.E F ζ hζ U ι f z
        (KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t (Quotient.out q) b ε)
      ∂fiberMeasure F ζ hζ C R P H U a) V :=
    differentiableOn_pi.mpr (fun ε => kernel_integral_holomorphic F ζ hζ C R P H U a ι f hι hf t b ε)
  exact J.toContinuousLinearMap.differentiable.comp_differentiableOn he

include hι hf in
private theorem sheet_holomorphic (t : ℝ) (x : KPCuspCharts.Horizontal F)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    DifferentiableOn ℂ (fun z => KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U
      ι f a 0 z t x b ε) V := by
  let g := KPContFlatCuspIncomingEvaluation.cuspGroup F ζ hζ C R P H U a t x b ε
  let A : Set (KPContActualChamberNormalSeries.G F ζ hζ) := {g}
  letI : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_singleton
  have hg := KPContActualChamberNormalSeries.compactMixedJet_holomorphic F ζ hζ U ι f hι hf 0 [] A isCompact_singleton
  exact ((ContinuousMap.evalCLM ℂ (⟨g,Set.mem_singleton g⟩ : A)).differentiable.comp_differentiableOn hg).congr
    (fun z hz => by simp [KPContActualChamberNormalSeries.compactMixedJet,hz,
      KPContActualChamberNormalSeries.mixedJet,KPContActualChamberNormalSeries.rightWord,
      KPContActualChamberCasimirJets.cuspSheet,KPContActualChamberCasimirJets.jet,g])

include hι hf in
private theorem complement_jet (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    iteratedDerivWithin k (fun z => meanZeroJetSheet F ζ hζ C R P H U a ι f 0 z t x b ε) V s =
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε := by
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  unfold meanZeroJetSheet
  change iteratedDerivWithin k
    ((fun z => KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 z t x b ε) -
      (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        (KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
          (fiberMeasure F ζ hζ C R P H U a) 0 z t b).val (QuotientAddGroup.mk x))) V s = _
  rw [iteratedDerivWithin_sub hs KPChamberL2Defect.chamber_isOpen.uniqueDiffOn
    (((sheet_holomorphic F ζ hζ C R P H U a ι f hι hf t x b ε).contDiffOn KPChamberL2Defect.chamber_isOpen).contDiffWithinAt hs)
    ((((projection_holomorphic F ζ hζ C R P H U a ι f hι hf t b (QuotientAddGroup.mk x)).const_mul _).contDiffOn
      KPChamberL2Defect.chamber_isOpen).contDiffWithinAt hs),iteratedDerivWithin_const_mul_field,
    KPContActualChamberCasimirJets.cusp_projection_commute F ζ hζ C R P H U ι f hι hf,
    KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf] <;> exact hs

include hι hf in
private theorem parameterScalar_coordinates (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (p : KPCuspCharts.Coordinates F) :
    parameterScalar F ζ hζ C R P H U a ι f k s (KPCuspCharts.toArch F p) =
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s p.2 p.1.1 p.1.2 1 := by
  unfold parameterScalar meanZero
  have he := (KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension).symm_apply_apply p
  change (KPCuspCharts.toArchHomeomorph F (geometry F ζ hζ C R P H U a).positive_dimension).symm
    (KPCuspCharts.toArch F p) = p at he
  rw [he]
  exact complement_jet F ζ hζ C R P H U a ι f hι hf k s hs p.2 p.1.1 p.1.2 1

include hι hf in
private theorem representative_law (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ)
    (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) (x y : KPCuspCharts.Horizontal F)
    (hxy : (QuotientAddGroup.mk x : KernelTorus F ζ hζ C R P H U a) = QuotientAddGroup.mk y) :
    meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε =
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s t y b ε := by
  unfold meanZeroJetSheet
  rw [hxy]
  apply congrArg (fun c : ℂ => c - _)
  rw [← KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs,
    ← KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs]
  exact iteratedDerivWithin_congr (fun w hw =>
    KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_representative
      F ζ hζ C R P H U ι hι f hf a w hw t x y b ε hxy) hs

include hι hf in
private theorem sheet_law (k : ℕ) (s : ℂ) (hs : s ∈ V) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F) :
    meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b ε =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s t x b 1 := by
  have he : KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t x b ε =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) *
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t x b 1 := by
    rw [← KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs,
      ← KPContActualChamberCasimirJets.cusp_restriction_commute F ζ hζ C R P H U ι f hι hf a k s hs,
      ← iteratedDerivWithin_const_mul_field]
    exact iteratedDerivWithin_congr (fun w hw =>
      KPGlobalResidualConstruction.ActualMeanZeroSection.actualCuspSheet_sheet_identity
        F ζ hζ C R P H U a ι hι f hf w hw t b x ε) hs
  unfold meanZeroJetSheet
  rw [he]
  simp only [map_one, Units.val_one, one_mul]
  exact (mul_sub _ _ _).symm

include hι hf in
private theorem projected_complement_zero (k : ℕ) (s : ℂ) (hs : s ∈ V)
    (t : ℝ) (b : KPCuspCharts.Shape F) :
    KPContFlatCuspIncomingEvaluation.zeroProjection F ζ hζ C R P H U a
      (fun ε => ∫ q : KernelTorus F ζ hζ C R P H U a,
        meanZeroJetSheet F ζ hζ C R P H U a ι f k s t (Quotient.out q) b ε
        ∂fiberMeasure F ζ hζ C R P H U a) = 0 := by
  letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
  letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
  let v := KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
    (fiberMeasure F ζ hζ C R P H U a) k s t b
  have he : (fun ε => ∫ q : KernelTorus F ζ hζ C R P H U a,
      meanZeroJetSheet F ζ hζ C R P H U a ι f k s t (Quotient.out q) b ε
      ∂fiberMeasure F ζ hζ C R P H U a) =
      (fun ε => ∫ q : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a k s t (Quotient.out q) b ε
        ∂fiberMeasure F ζ hζ C R P H U a) -
      (fun ε => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * v.val 0) := by
    funext ε
    unfold meanZeroJetSheet
    simp_rw [(KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
      (fiberMeasure F ζ hζ C R P H U a) k s t b).property.2]
    rw [integral_sub (KPContActualChamberCasimirJets.cusp_fiber_integrable
      F ζ hζ C R P H U ι f hι hf a (fiberMeasure F ζ hζ C R P H U a) k s hs t b ε)
      (integrable_const _), integral_const]
    simp only [Pi.sub_apply, probReal_univ, one_smul]
    rfl
  rw [he, map_sub, KPContActualChamberOutgoingAdapter.zeroProjection_reconstruct]
  exact sub_self v

include hι hf in
private theorem correction_complement_eq (s : ℂ) (hs : s ∈ V) (t : ℝ)
    (x : KPCuspCharts.Horizontal F) (b : KPCuspCharts.Shape F) (ε : rootsOfUnity 3 F)
    (ht : buffer.τ < t) :
    correctionMeanZeroSheet F ζ hζ C R P H U a ι f buffer χ source s t x b ε =
      meanZeroJetSheet F ζ hζ C R P H U a ι f 0 s t x b ε := by
  have hsΩ : s ∈ KPContinuation.spectralDomain := by
    change -(1 : ℝ)/6 < s.re
    change (1 : ℝ)/3 < s.re at hs
    linarith
  let W := ((χ a).toFun t : ℂ) •
    (KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s (f s) t b)
  have hcut (y : KPCuspCharts.Horizontal F) (δ : rootsOfUnity 3 F) :
      KPContActualCutoffSmoothDescent.scalar F ζ hζ C R P H U (source.descent.cutoff s)
        (KPContActualCutoffSmoothDescent.coveredPoint F ζ hζ C R P H U a δ ((y,b),t)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ) * W.val 0 := by
    rw [KPContActualCutoffSmoothDescent.scalar_coveredPoint,
      source.descent.cutoff_frame s hsΩ a ((y,b),t) ht]
    simp only [KPContActualCutoffSmoothDescent.incomingValue]
    change (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ) * (((χ a).toFun t : ℂ) * _) = _
    rw [(KPContFlatCuspIncomingEvaluation.W F ζ hζ C R P H U a ι s (f s) t b).property.2 (QuotientAddGroup.mk y)]
    change _ = (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ) * (((χ a).toFun t : ℂ) * _)
    ring
  have hmode : KPContActualChamberOutgoingAdapter.zeroMode F ζ hζ C R P H U a ι buffer f χ source s t b =
      KPContActualChamberCasimirJets.cuspProjection F ζ hζ C R P H U ι f a
        (fiberMeasure F ζ hζ C R P H U a) 0 s t b - W := by
    letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
    letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
    unfold KPContActualChamberOutgoingAdapter.zeroMode
    have he : (fun δ => ∫ q : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberOutgoingAdapter.correctionSheet F ζ hζ C R P H U a ι buffer f χ source
          s t (Quotient.out q) b δ ∂fiberMeasure F ζ hζ C R P H U a) =
      (fun δ => ∫ q : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out q) b δ
          ∂fiberMeasure F ζ hζ C R P H U a) -
      (fun δ => (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ) * W.val 0) := by
      funext δ
      unfold KPContActualChamberOutgoingAdapter.correctionSheet
      simp_rw [hcut]
      change (∫ q : KernelTorus F ζ hζ C R P H U a,
        KPContActualChamberCasimirJets.cuspSheet F ζ hζ C R P H U ι f a 0 s t (Quotient.out q) b δ -
        (KPCuspGenuineMonodromy.chi F ζ hζ δ : ℂ) * W.val 0 ∂fiberMeasure F ζ hζ C R P H U a) = _
      rw [integral_sub
        (KPContinuation.ChamberModerateGrowth.actualCuspSheet_kernel_integrable F ζ hζ C R P H U ι hι f hf a s hs t b δ)
        (integrable_const _), integral_const]
      simp only [Pi.sub_apply, probReal_univ, one_smul]
    rw [he, map_sub, KPContActualChamberOutgoingAdapter.zeroProjection_reconstruct]
    rfl
  unfold correctionMeanZeroSheet KPContActualChamberOutgoingAdapter.correctionSheet meanZeroJetSheet
  rw [hcut, hmode]
  simp only [Submodule.coe_sub, Pi.sub_apply]
  rw [W.property.2 (QuotientAddGroup.mk x)]
  change _ = _ - _
  simp only [KPContActualChamberCasimirJets.cuspSheet, KPContActualChamberCasimirJets.jet, iteratedDerivWithin_zero]
  ring

end Algebra
section Bootstrap
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
variable {U : CompactOpenLevel (KPFiniteCuspAtlas.FiniteCover F ζ hζ)}
variable (E : KPMeanZeroWeightedEnergy.End F ζ hζ hF U)

 def restrictSection (v : KPMeanZeroWeightedEnergy.Section E 0) (T : ℝ) (hT : 0 ≤ T) :
    KPMeanZeroWeightedEnergy.Section E T where
  val := v.val
  smooth := v.smooth.mono (fun x hx => lt_of_le_of_lt hT hx)
  fiber := fun x hx => v.fiber x (lt_of_le_of_lt hT hx)
  equivariant := fun h x hx => v.equivariant h x (lt_of_le_of_lt hT hx)

 def forcingSection {T : ℝ} (v : ℕ → KPMeanZeroWeightedEnergy.Section E T)
    (c : ℕ → ℂ) (k : ℕ) : KPMeanZeroWeightedEnergy.Section E T where
  val := fun z => ∑ j ∈ Finset.Icc 1 (min k 2), c j * (v (k-j)).val z
  smooth := ContDiffOn.sum (fun j _ => contDiffOn_const.mul (v (k-j)).smooth)
  fiber := fun z hz => Submodule.sum_mem _ (fun j _ =>
    (KPCuspGenuineMonodromy.scalarFiber F ζ hζ U).smul_mem (c j) ((v (k-j)).fiber z hz))
  equivariant := by
    intro h z hz
    simp_rw [(v _).equivariant h z hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

private theorem forcingMass_le_energy {T : ℝ} (v : KPMeanZeroWeightedEnergy.Section E T) (A R : ℝ) :
    KPMeanZeroWeightedEnergy.forcingMass E v A R ≤ KPMeanZeroWeightedEnergy.energy E v A R := by
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (v.gradientSq_nonneg E p)) (Real.exp_nonneg _)

private theorem forcing_bound {T : ℝ} (v : ℕ → KPMeanZeroWeightedEnergy.Section E T)
    (c : ℕ → ℂ) (k : ℕ) (C A R : ℝ) (hTR : T ≤ R) (hC : 0 ≤ C)
    (hc : ∀ j ∈ Finset.Icc 1 (min k 2), ‖c j‖ ≤ C) :
    KPMeanZeroWeightedEnergy.forcingMass E (forcingSection E v c k) A R ≤
      ENNReal.ofReal ((Finset.Icc 1 (min k 2)).card * C^2) *
        ∑ j ∈ Finset.Icc 1 (min k 2), KPMeanZeroWeightedEnergy.energy E (v (k-j)) A R := by
  let J := Finset.Icc 1 (min k 2)
  have hp (p : KPCuspCharts.Coordinates F) :
      ‖∑ j ∈ J, c j * (v (k-j)).scalar p‖^2 ≤
        (J.card : ℝ) * C^2 * ∑ j ∈ J, ‖(v (k-j)).scalar p‖^2 := by
    calc
      _ ≤ (∑ j ∈ J, ‖c j * (v (k-j)).scalar p‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ (J.card : ℝ) * ∑ j ∈ J, ‖c j * (v (k-j)).scalar p‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (J.card : ℝ) * ∑ j ∈ J, C^2 * ‖(v (k-j)).scalar p‖^2 := by
        gcongr with j hj
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc j hj) _) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  calc
    _ ≤ ∫⁻ p in {p : KPCuspCharts.Coordinates F | R < p.2},
        ENNReal.ofReal ((J.card : ℝ) * C^2) *
          ∑ j ∈ J, ENNReal.ofReal (Real.exp (2*A*p.2) * ‖(v (k-j)).scalar p‖^2) ∂E.measure := by
      apply lintegral_mono
      intro p
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change Real.exp (2*A*p.2) * ‖∑ j ∈ J, c j * (v (k-j)).scalar p‖^2 ≤ _
      have hh := mul_le_mul_of_nonneg_left (hp p) (Real.exp_nonneg (2*A*p.2))
      convert hh using 1 <;> rw [← Finset.mul_sum] <;> ring
    _ ≤ ENNReal.ofReal ((J.card : ℝ) * C^2) *
        ∑ j ∈ J, KPMeanZeroWeightedEnergy.forcingMass E (v (k-j)) A R := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      apply le_of_eq
      apply lintegral_finsetSum'
      intro j hj
      apply AEMeasurable.ennreal_ofReal
      apply AEMeasurable.mul (by fun_prop)
      apply AEMeasurable.pow_const
      apply AEMeasurable.norm
      apply ContinuousOn.aemeasurable _ (measurableSet_Ioi.preimage measurable_snd)
      have ht : ∀ p : KPCuspCharts.Coordinates F, R < p.2 →
          KPCuspCharts.toArch F p ∈ {x | T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) x} := by
        intro p hp
        change T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)
        rw [KPCuspCharts.toArch_meanHeight F E.geometry.positive_dimension]
        exact lt_of_le_of_lt hTR hp
      exact (v (k-j)).smooth.continuousOn.comp (KPCuspCharts.toArch_contDiff F).continuous.continuousOn ht
    _ ≤ _ := by gcongr with j hj; exact forcingMass_le_energy E (v (k-j)) A R

private theorem all_jets_energy {I : Type*}
    (D : KPMeanZeroWeightedEnergy.AnalyticAdapter E)
    (v : ℕ → I → KPMeanZeroWeightedEnergy.Section E 0)
    (z : I → ℂ) (c : ℕ → I → ℕ → ℂ)
    (Z : ℝ) (hZ : 0 ≤ Z) (hz : ∀ i, ‖z i‖ ≤ Z)
    (hv0 : ∀ k i, KPMeanZeroWeightedEnergy.MeanZero E D.fiberMeasure (v k i))
    (heq : ∀ k i p, 0 < p.2 → (v k i).laplacian p = z i * (v k i).scalar p +
      ∑ j ∈ Finset.Icc 1 (min k 2), c k i j * (v (k-j) i).scalar p)
    (hseed : ∀ k, ∃ b B : ℝ, 0 ≤ B ∧ ∀ i,
      KPMeanZeroWeightedEnergy.forcingMass E (v k i) b 0 ≤ ENNReal.ofReal B)
    (hc : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, j ∈ Finset.Icc 1 (min k 2) → ‖c k i j‖ ≤ C) :
    ∀ k : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ R : ℝ, 0 < R →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ i, KPMeanZeroWeightedEnergy.energy E (v k i) A R ≤ ENNReal.ofReal B := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A hA R hR
    let T := R/2
    have hT : 0 < T := half_pos hR
    have hTR : T < R := half_lt_self hR
    let w (n : ℕ) (i : I) := restrictSection E (v n i) T hT.le
    let g (i : I) := forcingSection E (fun n => w n i) (c k i) k
    obtain ⟨b,V,hV,hmass⟩ := hseed k
    have hseed' : ∀ S : ℝ, T < S → ∃ V : ℝ, 0 ≤ V ∧ ∀ i,
        KPMeanZeroWeightedEnergy.forcingMass E (w k i) b S ≤ ENNReal.ofReal V := by
      intro S hS
      refine ⟨V,hV,fun i => le_trans ?_ (hmass i)⟩
      apply lintegral_mono_set
      exact fun p hp => lt_trans hT (lt_trans hS hp)
    have hforcing : ∀ a : ℝ, 0 ≤ a → ∃ G : ℝ, 0 ≤ G ∧ ∀ i,
        KPMeanZeroWeightedEnergy.forcingMass E (g i) a T ≤ ENNReal.ofReal G := by
      intro a ha
      let J := Finset.Icc 1 (min k 2)
      have hex : ∀ j ∈ J, ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
          KPMeanZeroWeightedEnergy.energy E (v (k-j) i) a T ≤ ENNReal.ofReal B := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjk : j ≤ k := le_trans (Finset.mem_Icc.mp hj).2 (min_le_left _ _)
        exact ih (k-j) (by omega) a ha T hT
      choose B hB hb using hex
      obtain ⟨C,hC,hc'⟩ := hc k
      let Bs := ∑ j : J, B j.val j.property
      have hBs : 0 ≤ Bs := Finset.sum_nonneg (fun j _ => hB j.val j.property)
      refine ⟨(J.card : ℝ)*C^2*Bs, by positivity, ?_⟩
      intro i
      have hf := forcing_bound E (fun n => w n i) (c k i) k C a T le_rfl hC (hc' i)
      apply hf.trans
      have hsum : (∑ j ∈ J, KPMeanZeroWeightedEnergy.energy E (w (k-j) i) a T) ≤ ENNReal.ofReal Bs := by
        rw [← Finset.sum_coe_sort J (fun j => KPMeanZeroWeightedEnergy.energy E (w (k-j) i) a T)]
        calc
          _ ≤ ∑ j : J, ENNReal.ofReal (B j.val j.property) := by
            apply Finset.sum_le_sum
            intro j hj
            exact hb j.val j.property i
          _ = ENNReal.ofReal Bs := (ENNReal.ofReal_sum_of_nonneg (fun j _ => hB j.val j.property)).symm
      have hh := mul_le_mul_right hsum (ENNReal.ofReal ((J.card : ℝ)*C^2))
      simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (J.card : ℝ)*C^2)] using hh
    obtain ⟨B,hB,hbound,_⟩ := KPMeanZeroWeightedEnergy.weighted_energy_from_mass_seed E D
      (w k) g z Z b hZ hz (fun i b t => hv0 k i b ⟨t.val, lt_trans hT t.property⟩)
      (fun i p hp => by
        have hh := heq k i p (lt_trans hT hp)
        change (v k i).laplacian p - z i * (v k i).scalar p = _
        rw [hh, add_sub_cancel_left]
        rfl) hseed' hforcing A hA R hTR
    exact ⟨B,hB,hbound⟩

end Bootstrap

section Application
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (hι : Function.Injective ι) (hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)

include hι hf in
private theorem parameterScalar_global_smooth (k : ℕ) (s : ℂ) (hs : s ∈ V) :
    ContDiff ℝ (⊤ : ℕ∞) (parameterScalar F ζ hζ C R P H U a ι f k s) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨v,hv,_,_⟩ := actual_meanZero_jet_sections F ζ hζ C R P H U ι f hι hf a s hs
    (KPCuspLogShape.meanHeight (d F) z - 1)
  rw [← hv k]
  exact ((v k).smooth.contDiffAt (IsOpen.mem_nhds (isOpen_lt continuous_const (by unfold KPCuspLogShape.meanHeight; fun_prop)) (by dsimp; linarith)))

private theorem energyDensity_nonneg (k : ℕ) (s : ℂ) (A : ℝ) (p : KPCuspCharts.Coordinates F) :
    0 ≤ energyDensity F ζ hζ C R P H U a ι f k s A p := by
  unfold energyDensity gradientSq
  positivity

include hι hf in
private theorem energyDensity_continuous (k : ℕ) (s : ℂ) (hs : s ∈ V) (A : ℝ) :
    Continuous (energyDensity F ζ hζ C R P H U a ι f k s A) := by
  have hh := parameterScalar_global_smooth F ζ hζ C R P H U a ι f hι hf k s hs
  let L : HyperbolicChart.Space (d F) →L[ℝ] KPArch.Space (d F) :=
    LinearMap.toContinuousLinearMap {
      toFun := KPMeanZeroWeightedEnergy.archCoordinates (d F)
      map_add' := by intro x y; ext i <;> simp [KPMeanZeroWeightedEnergy.archCoordinates]; rfl
      map_smul' := by
        intro c x
        ext i : 1
        apply Prod.ext <;> simp [KPMeanZeroWeightedEnergy.archCoordinates, Complex.real_smul]
        apply Complex.ext <;> simp }
  have hac : ContDiff ℝ (⊤ : ℕ∞) (KPMeanZeroWeightedEnergy.archCoordinates (d F)) := L.contDiff
  have hreal : Continuous (KPMeanZeroWeightedEnergy.realCoordinates (d F)) := by
    unfold KPMeanZeroWeightedEnergy.realCoordinates
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (d F) × Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    rcases j with ⟨i,j⟩
    fin_cases j <;> fun_prop
  let g := parameterScalar F ζ hζ C R P H U a ι f k s ∘ KPMeanZeroWeightedEnergy.archCoordinates (d F)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := hh.comp hac
  have hfd : Continuous (fderiv ℝ g) := (hg.fderiv_right (m := 1) (by simp)).continuous
  have hcoord (i : Fin (d F)) (j : Fin 3) :
      Continuous (fun p => fderiv ℝ g p (HyperbolicChart.coordinateVector (d F) i j)) :=
    hfd.clm_apply continuous_const
  have hd : Continuous (HyperbolicChart.differential (d F) g) := by
    unfold HyperbolicChart.differential
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases j
    · simpa [HyperbolicChart.coordinateDerivative] using hcoord i 2
    · change Continuous (fun p : HyperbolicChart.Space (d F) => (Real.exp (p (i,2)) : ℂ) *
        fderiv ℝ g p (HyperbolicChart.coordinateVector (d F) i 0))
      exact
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop : Continuous (fun p : HyperbolicChart.Space (d F) => p (i,2))))).mul (hcoord i 0)
    · change Continuous (fun p : HyperbolicChart.Space (d F) => (Real.exp (p (i,2)) : ℂ) *
        fderiv ℝ g p (HyperbolicChart.coordinateVector (d F) i 1))
      exact
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop : Continuous (fun p : HyperbolicChart.Space (d F) => p (i,2))))).mul (hcoord i 1)
  unfold energyDensity jetScalar gradientSq
  apply Continuous.mul (by fun_prop)
  apply Continuous.add ((hh.continuous.comp (KPCuspCharts.toArch_contDiff F).continuous).norm.pow 2)
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  exact ((((continuous_apply j).comp ((continuous_apply i).comp hd)).comp
    (hreal.comp (KPCuspCharts.toArch_contDiff F).continuous)).norm.pow 2)

private theorem energy_integrable_of_bound (k : ℕ) (s : ℂ) (A T B : ℝ)
    (hB : 0 ≤ B) (hcont : Continuous (energyDensity F ζ hζ C R P H U a ι f k s A))
    (hb : energy F ζ hζ C R P H U a ι f k s A T ≤ ENNReal.ofReal B) :
    IntegrableOn (energyDensity F ζ hζ C R P H U a ι f k s A) (tail F T)
      (endMeasure F ζ hζ C R P H U a) ∧
      (∫ p in tail F T, energyDensity F ζ hζ C R P H U a ι f k s A p
        ∂endMeasure F ζ hζ C R P H U a) ≤ B := by
  have hn : 0 ≤ᵐ[(endMeasure F ζ hζ C R P H U a).restrict (tail F T)]
      energyDensity F ζ hζ C R P H U a ι f k s A := Filter.Eventually.of_forall
    (energyDensity_nonneg F ζ hζ C R P H U a ι f k s A)
  have hi : IntegrableOn (energyDensity F ζ hζ C R P H U a ι f k s A) (tail F T)
      (endMeasure F ζ hζ C R P H U a) :=
    ⟨hcont.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt hb ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp (he.symm ▸ hb)
include hι hf in
private theorem actual_energy_bound (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V)
    (k : ℕ) (A T : ℝ) (hA : 0 ≤ A) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ K,
      energy F ζ hζ C R P H U a ι f k s A T ≤ ENNReal.ofReal B := by
  let E := KPGlobalResidualConstruction.ActualMeanZeroSection.actualEnd F ζ hζ C R P H U a
  have hv : ∀ s : K, ∃ v : ℕ → KPMeanZeroWeightedEnergy.Section E 0,
      (∀ n, (v n).val = parameterScalar F ζ hζ C R P H U a ι f n s.val) ∧
      (∀ n, KPMeanZeroWeightedEnergy.MeanZero E (fiberMeasure F ζ hζ C R P H U a) (v n)) ∧
      ∀ n p, 0 < p.2 → (v n).laplacian p = KPContActualChamberCasimirJets.lambda F s.val * (v n).scalar p +
        ∑ j ∈ Finset.Icc 1 (min n 2), (Nat.choose n j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s.val *
          (v (n-j)).scalar p := by
    intro s
    exact actual_meanZero_jet_sections F ζ hζ C R P H U ι f hι hf a s.val (hKV s.property) 0
  choose v hval hmean heq using hv
  let w := (H.disintegration (level F ζ hζ C R P H U)).componentWeight a.1
  have hw : w ≠ 0 := ne_of_gt ((H.disintegration _).positive_componentWeight a.1)
  have hwt : w ≠ (∞ : ℝ≥0∞) := (H.disintegration _).finite_componentWeight a.1 |>.ne
  have hem : endMeasure F ζ hζ C R P H U a = w • E.measure := rfl
  have hen (n : ℕ) (s : K) (A R₁ : ℝ) :
      energy F ζ hζ C R P H U a ι f n s.val A R₁ =
        w * KPMeanZeroWeightedEnergy.energy E (v s n) A R₁ := by
    unfold energy
    rw [hem, Measure.restrict_smul, lintegral_smul_measure]
    congr 1
    unfold KPMeanZeroWeightedEnergy.energy energyDensity jetScalar gradientSq
      KPMeanZeroWeightedEnergy.Section.scalar KPMeanZeroWeightedEnergy.Section.gradientSq
    rw [hval s n]
    rfl
  obtain ⟨D⟩ := kp_cont_mean_zero_weighted_energy_adapter E
  have hD : D.fiberMeasure = fiberMeasure F ζ hζ C R P H U a := by
    letI := (KPContFlatCuspIncomingEvaluation.monodromy F ζ hζ C R P H U a).compact
    letI := KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
    letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
    letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
    letI := D.fiberProbability
    letI := D.fiberHaar
    letI : BorelSpace E.KernelTorus :=
      KPContActualChamberOutgoingAdapter.kernelTorus_borelSpace F ζ hζ C R P H U a
    exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  obtain ⟨Z,hZ⟩ := hK.exists_bound_of_continuousOn (f := KPContActualChamberCasimirJets.lambda F)
    ((by unfold KPContActualChamberCasimirJets.lambda KPContinuation.spectralCoordinate; fun_prop : Continuous (KPContActualChamberCasimirJets.lambda F)).continuousOn)
  have hcoef : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : K, ∀ j ∈ Finset.Icc 1 (min n 2),
      ‖(Nat.choose n j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s.val‖ ≤ C := by
    intro n
    obtain ⟨C1,h1⟩ := hK.exists_bound_of_continuousOn (f := fun s : ℂ => -4*(d F : ℂ)*(1/3+2*s)) (by fun_prop)
    let C := (n.choose 1 : ℝ) * max C1 0 + (n.choose 2 : ℝ) * ‖-8*(d F : ℂ)‖
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    intro s j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hj2 := le_trans (Finset.mem_Icc.mp hj).2 (min_le_right _ _)
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl
    · rw [norm_mul, Complex.norm_natCast, (KPContActualChamberCasimirJets.spectral_jets F s.val (hKV s.property)).2.2.1]
      have hh := mul_le_mul_of_nonneg_left ((h1 s.val s.property).trans (le_max_left C1 0)) (Nat.cast_nonneg (n.choose 1))
      dsimp [C]
      rw [show KPContActualChamberCasimirJets.d F = d F from
        (KPContFlatCuspCasimirSpecialization.dimension F ζ hζ).1.symm]
      exact hh.trans (le_add_of_nonneg_right (show 0 ≤ (n.choose 2 : ℝ) * ‖-8*(d F : ℂ)‖ by positivity))
    · rw [norm_mul, Complex.norm_natCast, (KPContActualChamberCasimirJets.spectral_jets F s.val (hKV s.property)).2.2.2.1]
      dsimp [C]
      rw [show KPContActualChamberCasimirJets.d F = d F from
        (KPContFlatCuspCasimirSpecialization.dimension F ζ hζ).1.symm]
      exact le_add_of_nonneg_left (show 0 ≤ (n.choose 1 : ℝ) * max C1 0 by positivity)
  have hseed : ∀ n, ∃ b B : ℝ, 0 ≤ B ∧ ∀ s : K,
      KPMeanZeroWeightedEnergy.forcingMass E (v s n) b 0 ≤ ENNReal.ofReal B := by
    intro n
    obtain ⟨b,B,hb,hB,hs⟩ := meanZeroJet_negative_weighted_mass F ζ hζ C R P H U ι f hι hf K hK hKV n
    let M := w⁻¹ * ENNReal.ofReal B
    have hMt : M < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hw |>.lt_top) ENNReal.ofReal_lt_top
    refine ⟨b,M.toReal,ENNReal.toReal_nonneg,fun s => ?_⟩
    rw [ENNReal.ofReal_toReal hMt.ne]
    have hh := hs a s.val s.property 1
    have hm : w * KPMeanZeroWeightedEnergy.forcingMass E (v s n) b 0 ≤ ENNReal.ofReal B := by
      unfold KPMeanZeroWeightedEnergy.forcingMass
      change w • (∫⁻ p in {p : KPCuspCharts.Coordinates F | 0 < p.2},
        ENNReal.ofReal (Real.exp (2*b*p.2) * ‖(v s n).scalar p‖^2) ∂E.measure) ≤ _
      rw [← setLIntegral_smul_measure, ← hem]
      convert hh using 1
      congr 1
      funext p
      unfold KPMeanZeroWeightedEnergy.Section.scalar
      rw [hval s n, parameterScalar_coordinates F ζ hζ C R P H U a ι f hι hf n s.val (hKV s.property)]
    have hc := mul_le_mul_right hm w⁻¹
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hw hwt, one_mul] at hc
  obtain ⟨B,hB,hbound⟩ := all_jets_energy E D (fun n s => v s n)
    (fun s => KPContActualChamberCasimirJets.lambda F s.val)
    (fun n s j => (n.choose j : ℂ) * KPContActualChamberCasimirJets.lambdaJet F j s.val)
    (max Z 0) (le_max_right _ _) (fun s => (hZ s.val s.property).trans (le_max_left _ _))
    (fun n s => by rw [hD]; exact hmean s n) (fun n s => heq s n) hseed hcoef k A hA T hT
  let B' := w * ENNReal.ofReal B
  have hBt : B' < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top hwt.lt_top ENNReal.ofReal_lt_top
  refine ⟨B'.toReal,ENNReal.toReal_nonneg,?_⟩
  intro s hs
  rw [hen k ⟨s,hs⟩, ENNReal.ofReal_toReal hBt.ne]
  exact mul_le_mul_right (hbound ⟨s,hs⟩) w

private theorem actual_energy_tail_bound (k : ℕ) (s : ℂ) (A T R' B : ℝ)
    (hA : 0 ≤ A) (hR : T ≤ R')
    (hb : energy F ζ hζ C R P H U a ι f k s A T ≤ ENNReal.ofReal B) :
    energy F ζ hζ C R P H U a ι f k s 0 R' ≤ ENNReal.ofReal (B*Real.exp (-2*A*R')) := by
  have hgrad (p : KPCuspCharts.Coordinates F) : 0 ≤ gradientSq F ζ hζ C R P H U a ι f k s p := by
    unfold gradientSq
    positivity
  have hp (p : KPCuspCharts.Coordinates F) (hp : R' < p.2) :
      ENNReal.ofReal (energyDensity F ζ hζ C R P H U a ι f k s 0 p) ≤
      ENNReal.ofReal (Real.exp (-2*A*R')) * ENNReal.ofReal (energyDensity F ζ hζ C R P H U a ι f k s A p) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold energyDensity
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
    rw [← mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (hgrad p))
    apply Real.one_le_exp
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hp.le)]
  calc
    _ ≤ ∫⁻ p in tail F R', ENNReal.ofReal (Real.exp (-2*A*R')) *
        ENNReal.ofReal (energyDensity F ζ hζ C R P H U a ι f k s A p)
        ∂endMeasure F ζ hζ C R P H U a := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.preimage measurable_snd)] with p hp'
      exact hp p hp'
    _ = ENNReal.ofReal (Real.exp (-2*A*R')) * energy F ζ hζ C R P H U a ι f k s A R' :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-2*A*R')) * energy F ζ hζ C R P H U a ι f k s A T := by
      gcongr
      exact lintegral_mono_set (fun p hp => lt_of_le_of_lt hR hp)
    _ ≤ ENNReal.ofReal (Real.exp (-2*A*R')) * ENNReal.ofReal B := mul_le_mul_right hb _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

include hι hf in
private theorem actual_weighted_tails (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) (k : ℕ)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ T B : ℝ,
      0 ≤ T ∧ (H.atlas (level F ζ hζ C R P H U)).threshold < T ∧
      buffer.τ < T ∧ T₀ + 1 < T ∧ 0 ≤ B ∧
      (∀ a s, s ∈ K →
        IntegrableOn (energyDensity F ζ hζ C R P H U a ι f k s A) (tail F T)
          (endMeasure F ζ hζ C R P H U a) ∧
        energy F ζ hζ C R P H U a ι f k s A T ≤ ENNReal.ofReal B ∧
        (∫ p in tail F T, energyDensity F ζ hζ C R P H U a ι f k s A p
          ∂endMeasure F ζ hζ C R P H U a) ≤ B) ∧
      ∀ R' : ℝ, T ≤ R' → ∀ a s, s ∈ K →
        IntegrableOn (energyDensity F ζ hζ C R P H U a ι f k s 0) (tail F R')
          (endMeasure F ζ hζ C R P H U a) ∧
        energy F ζ hζ C R P H U a ι f k s 0 R' ≤ ENNReal.ofReal (B*Real.exp (-2*A*R')) ∧
        (∫ p in tail F R', energyDensity F ζ hζ C R P H U a ι f k s 0 p
          ∂endMeasure F ζ hζ C R P H U a) ≤ B*Real.exp (-2*A*R') := by
  let t₁ := (H.atlas (level F ζ hζ C R P H U)).threshold
  let m := max (max 0 t₁) (max buffer.τ (T₀+1))
  let T := m+1
  have hm0 : 0 ≤ m := (le_max_left 0 t₁).trans (le_max_left _ _)
  have hm1 : t₁ ≤ m := (le_max_right 0 t₁).trans (le_max_left _ _)
  have hm2 : buffer.τ ≤ m := (le_max_left buffer.τ (T₀+1)).trans (le_max_right _ _)
  have hm3 : T₀+1 ≤ m := (le_max_right buffer.τ (T₀+1)).trans (le_max_right _ _)
  have hT : 0 < T := by dsimp [T]; linarith
  have ht1 : (H.atlas (level F ζ hζ C R P H U)).threshold < T := by change t₁ < m+1; linarith
  have ht2 : buffer.τ < T := by dsimp [T]; linarith
  have ht3 : T₀+1 < T := by dsimp [T]; linarith
  have hex : ∀ a : Cusps F ζ hζ C R P H U, ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ K,
      energy F ζ hζ C R P H U a ι f k s A T ≤ ENNReal.ofReal B := by
    intro a
    exact actual_energy_bound F ζ hζ C R P H U a ι f hι hf K hK hKV k A T hA hT
  choose B hB hb using hex
  let B' := ∑ a : Cusps F ζ hζ C R P H U, B a
  have hB' : 0 ≤ B' := Finset.sum_nonneg (fun a _ => hB a)
  have hb' (a : Cusps F ζ hζ C R P H U) (s : ℂ) (hs : s ∈ K) :
      energy F ζ hζ C R P H U a ι f k s A T ≤ ENNReal.ofReal B' :=
    (hb a s hs).trans (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ a)))
  refine ⟨T,B',hT.le,ht1,ht2,ht3,hB',?_,?_⟩
  · intro a s hs
    obtain ⟨hi,hint⟩ := energy_integrable_of_bound F ζ hζ C R P H U a ι f k s A T B' hB'
      (energyDensity_continuous F ζ hζ C R P H U a ι f hι hf k s (hKV hs) A) (hb' a s hs)
    exact ⟨hi,hb' a s hs,hint⟩
  · intro R' hR a s hs
    have htail := actual_energy_tail_bound F ζ hζ C R P H U a ι f k s A T R' B' hA hR (hb' a s hs)
    obtain ⟨hi,hint⟩ := energy_integrable_of_bound F ζ hζ C R P H U a ι f k s 0 R' (B'*Real.exp (-2*A*R'))
      (mul_nonneg hB' (Real.exp_nonneg _))
      (energyDensity_continuous F ζ hζ C R P H U a ι f hι hf k s (hKV hs) 0) htail
    exact ⟨hi,htail,hint⟩

end Application

end DedekindZetaZeroFree.KPContActualChamberMeanZeroAdapter

namespace DedekindZetaZeroFree

theorem kp_cont_actual_chamber_mean_zero_adapter
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (_realization : KPContActualFixedSectorRealization.LevelRealization F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (_hι : Function.Injective ι) (f : ℂ → S)
    (_hf : DifferentiableOn ℂ f KPContinuation.spectralDomain)
    {T₀ : ℝ} (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T₀)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T₀)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
      KPContinuation.spectralDomain f χ) :
    KPContActualChamberMeanZeroAdapter.Properties F ζ hζ C R P H U ι f buffer χ source := by
  classical
  letI := Fintype.ofFinite (rootsOfUnity 3 F)
  refine
    { fiber_probability := fun a => KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
      fiber_integrable := ?_
      representative_independent := ?_
      mean_zero := ?_
      smooth := ?_
      jet_formula := ?_
      coordinate_jet := ?_
      sheets := ?_
      above_collars := ?_
      weighted_tails := ?_ }
  · intro a k s hs t b ε
    letI := KPContActualChamberOutgoingAdapter.fiber_probability F ζ hζ C R P H U a
    letI := KPContinuation.ChamberOutgoingSource.actual_fiberMeasure_isAddHaarMeasure F ζ hζ C R P H U a
    exact KPContActualChamberCasimirJets.cusp_fiber_integrable F ζ hζ C R P H U ι f _hι _hf a
      (KPContActualChamberMeanZeroAdapter.fiberMeasure F ζ hζ C R P H U a) k s hs t b ε
  · exact fun a k s hs t b ε x y hxy =>
      KPContActualChamberMeanZeroAdapter.representative_law F ζ hζ C R P H U a ι f _hι _hf k s hs t b ε x y hxy
  · exact fun a k s hs t b =>
      KPContActualChamberMeanZeroAdapter.projected_complement_zero F ζ hζ C R P H U a ι f _hι _hf k s hs t b
  · intro a k s hs
    obtain ⟨v,hv,_,_⟩ := KPContActualChamberMeanZeroAdapter.actual_meanZero_jet_sections
      F ζ hζ C R P H U ι f _hι _hf a s hs buffer.τ
    rw [← hv k]
    exact (v k).smooth
  · exact fun a k s hs t x b ε =>
      KPContActualChamberMeanZeroAdapter.complement_jet F ζ hζ C R P H U a ι f _hι _hf k s hs t x b ε
  · intro a k s hs p
    exact KPContActualChamberMeanZeroAdapter.parameterScalar_coordinates F ζ hζ C R P H U a ι f _hι _hf k s hs p
  · exact fun a k s hs t x b ε =>
      KPContActualChamberMeanZeroAdapter.sheet_law F ζ hζ C R P H U a ι f _hι _hf k s hs t x b ε
  · intro a k s hs t x b ε ht _
    rw [← KPContActualChamberMeanZeroAdapter.complement_jet F ζ hζ C R P H U a ι f _hι _hf k s hs]
    apply iteratedDerivWithin_congr _ hs
    intro w hw
    exact (KPContActualChamberMeanZeroAdapter.correction_complement_eq F ζ hζ C R P H U a ι f
      buffer χ source _hι _hf w hw t x b ε ht).symm
  · exact KPContActualChamberMeanZeroAdapter.actual_weighted_tails F ζ hζ C R P H U ι f buffer _hι _hf

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CuspCutoffs.LaplacianJets
section









noncomputable section
open scoped Classical NumberField ContDiff BigOperators
open Topology

namespace DedekindZetaZeroFree.KPContActualAllCuspSourceLaplacianJets

open Filter
set_option maxHeartbeats 2400000
open KPContSectorSmoothFramesSupport KPContCotangentActualOverlap

section CoordinateConversion
open KPContLocalNorm
private theorem list_index {n : ℕ} (l : List (Fin n)) :
    ∃ m, ∃ α : MultiIndex n m, l.Perm α.directions := by
  classical
  let m := ∑ i : Fin n, l.count i
  let α : MultiIndex n m := ⟨fun i => ⟨l.count i, by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (l.count j)) (Finset.mem_univ i)
    dsimp [m]; omega⟩, by simp [m]⟩
  refine ⟨m, α, List.perm_iff_count.mpr ?_⟩
  intro i
  rw [MultiIndex.directions, List.count_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n)]
  simp [α, Function.comp_def, List.count_replicate]

private theorem flat_word (n : ℕ) (w : List (Fin n)) (u : Space n → ℂ) :
    RightFrame.PullbackWords.directionalWord (fun i _ => EuclideanSpace.single i (1:ℝ)) w u =
      coordinateDerivativeList w u := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [RightFrame.PullbackWords.directionalWord, coordinateDerivativeList, ih]

private theorem compact_coordinate_jets_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (B : LocalBall d) (O : Set ℂ)
    (g : ℂ → Space d → ℂ) (hg : KPCutoffSource.ChartSmoothHolomorphicOn B g O)
    (D : Set E) (hD : IsOpen D) (ψ : E → Space d)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ D) (hψB : Set.MapsTo ψ D B.carrier)
    (K : Set E) (hK : IsCompact K) (hKD : K ⊆ D) (n : ℕ) (v : Fin n → E) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ x : K,
      j z x = iteratedFDerivWithin ℝ n (g z ∘ ψ) D x.val v := by
  apply KPContActualChamberCasimirJets.normalSeries_transported_compact_jet
    B.carrier Metric.isOpen_ball D hD
    (fun i _ => EuclideanSpace.single i (1:ℝ)) (fun _ => contDiffOn_const)
    (fun x _ => ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
      fun i => EuclideanSpace.basisFun_apply (Fin d) ℝ i⟩)
    ψ hψ hψB O g hg.1 ?_ K hK hKD n v
  intro w C hC hCB
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨m,α,hperm⟩ := list_index w
  obtain ⟨j,hj,hjval⟩ := hg.2 C hC hCB m
  let L : CompactJets C m →L[ℂ] C(C,ℂ) := ContinuousLinearMap.proj α
  refine ⟨fun z => L (j z), L.differentiable.comp_differentiableOn hj, ?_⟩
  intro z hz x
  rw [flat_word, WeakJets.Raw.coordinateDerivativeList_perm_on hperm (hg.1 z hz) (hCB x.property)]
  exact hjval z hz α x
end CoordinateConversion

section SourceCalculus
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {C : KPGlobalTorusInducingPlan.ModelData F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}
variable {U : KPMsRationalCompactCrossPairing.Level F ζ hζ}
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
variable {ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U}
variable {f : ℂ → S} {T : ℝ}
variable {buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
  (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T}
variable {χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T}
variable (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
  KPContinuation.spectralDomain f χ)

 def original (b : Bool) (z : ℂ) :=
  if b then source.descent.commutator z else source.descent.cutoff z

private theorem component_holomorphy (b : Bool) (O : Set ℂ) (hO : IsOpen O)
    (hOΩ : O ⊆ KPContinuation.spectralDomain)
    (i : Fin (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).componentCount) :
    ∀ (K : Set (KPContCotangentActualOverlap.M F)) (hK : IsCompact K), K ⊆ Set.univ →
      ∀ (n : ℕ) (v : Fin n → KPContCotangentActualOverlap.M F),
        letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
        ∃ j : ℂ → C(K,ℂ), DifferentiableOn ℂ j O ∧ ∀ z ∈ O, ∀ x : K,
          j z x = iteratedFDerivWithin ℝ n
            (fun y => ((original source b z).val i).val (labeledA (placeEquiv F ζ hζ) y))
            Set.univ x.val v := by
  let ψ : KPContCotangentActualOverlap.M F → KPContLocalNorm.Space (KPCuspLogShape.dimension F * 3) :=
    fun x => WithLp.toLp 2 (fun k =>
      x (finProdFinEquiv.symm k |>.1 |> (placeEquiv F ζ hζ).symm,
        (finProdFinEquiv.symm k).2))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro k
    exact (EuclideanSpace.proj (𝕜 := ℝ)
      ((placeEquiv F ζ hζ).symm (finProdFinEquiv.symm k).1,
        (finProdFinEquiv.symm k).2)).contDiff
  have hcoords : ∀ x, KPContActualChartRestrictionDensity.coordinates F (ψ x) =
      labeledA (placeEquiv F ζ hζ) x := by
    intro x
    have hp : ∀ i j, (finProdFinEquiv.symm (finProdFinEquiv (i,j)) :
        Fin (KPCuspLogShape.dimension F) × Fin 3) = (i,j) := fun _ _ => Equiv.symm_apply_apply _ _
    funext i
    apply Prod.ext
    · apply Complex.ext <;> change x ((placeEquiv F ζ hζ).symm
        (finProdFinEquiv.symm (finProdFinEquiv (i,_))).1,
        (finProdFinEquiv.symm (finProdFinEquiv (i,_))).2) = _
      all_goals rw [hp]; simp [labeledA, CotangentLogCoframe.A]
    · change x ((placeEquiv F ζ hζ).symm
        (finProdFinEquiv.symm (finProdFinEquiv (i,2))).1,
        (finProdFinEquiv.symm (finProdFinEquiv (i,2))).2) = _
      rw [hp]
      rfl
  let g := fun t => KPContActualAllCuspSource.chartCoefficient F ζ hζ C R P H U
    (original source b t) i
    (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) 1)
  have hvalue : ∀ t x, g t (ψ x) =
      ((original source b t).val i).val (labeledA (placeEquiv F ζ hζ) x) := by
    intro t x
    unfold g KPContActualAllCuspSource.chartCoefficient
    rw [KPContActualChartRestrictionDensity.frameCoefficient_class]
    simp only [map_one, Circle.coe_one, one_mul]
    rw [show KPContSectorScalarLineAlgebra.S F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H
      (((KPContSectorSmoothFramesSupport.smoothS F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).symm
        (original source b t)).val) = (original source b t).val from
        congrArg Subtype.val ((KPContSectorSmoothFramesSupport.smoothS F ζ hζ
          (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H).apply_symm_apply _)]
    rw [hcoords]
  intro K hK hKω n v
  apply KPContActualChamberCasimirJets.normalSeries_compact_family_of_local O hO Set.univ
    (fun t x => iteratedFDerivWithin ℝ n
      (fun y => ((original source b t).val i).val (labeledA (placeEquiv F ζ hζ) y))
      Set.univ x v) ?_ K hK hKω
  intro x hx
  let p := labeledA (placeEquiv F ζ hζ) x
  let a := Classical.choice (KPContSectorPhaseComponentCharts.orbifoldChart_exists F ζ hζ
    (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H i p)
  have hd : IsOpen (KPContActualChartRestrictionDensity.chartDomain F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H i p a) :=
    a.isOpen.preimage (KPContActualChartRestrictionDensity.coordinates F).continuous
  have hxD : ψ x ∈ KPContActualChartRestrictionDensity.chartDomain F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H i p a := by
    change KPContActualChartRestrictionDensity.coordinates F (ψ x) ∈ a.neighborhood
    rw [hcoords]
    exact a.center_mem
  obtain ⟨r,hr,hrD⟩ := Metric.mem_nhds_iff.mp (hd.mem_nhds hxD)
  let B : KPContLocalNorm.LocalBall (KPCuspLogShape.dimension F * 3) :=
    ⟨by simpa [KPCuspLogShape.dimension] using
      mul_pos (KPArch.complex_places_of_primitive_twelfth_root F ζ hζ).2.2 (by norm_num : (0:ℕ)<3),
      ψ x, r/2, by positivity⟩
  have hBD : KPContLocalCubeEmbedding.closedCarrier B ⊆
      KPContActualChartRestrictionDensity.chartDomain F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H i p a :=
    (Metric.closedBall_subset_ball (by dsimp [B]; linarith)).trans hrD
  have hg : KPCutoffSource.ChartSmoothHolomorphicOn B g O := by
    have hh := source.local_holomorphy i p a
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ (KPContActualAllCuspSource.level F ζ hζ C R P H U) 1) B hBD
    have hh' : KPCutoffSource.ChartSmoothHolomorphicOn B g KPContinuation.spectralDomain := by
      cases b <;> simp only [g, original, Bool.false_eq_true, if_false, if_true]
      · exact hh.1
      · exact hh.2.1
    exact ⟨fun t hz => hh'.1 t (hOΩ hz),
      fun C hC hCB m => by
        obtain ⟨j,hj,hjval⟩ := hh'.2 C hC hCB m
        exact ⟨j,hj.mono hOΩ, fun t hz => hjval t (hOΩ hz)⟩⟩
  let D := ψ ⁻¹' B.carrier
  have hD : IsOpen D := Metric.isOpen_ball.preimage hψ.continuous
  have hxD' : x ∈ D := Metric.mem_ball_self B.radius_pos
  obtain ⟨C,hC,hxC,hCD⟩ := exists_compact_subset (hD) hxD'
  refine ⟨C,hC,hxC,fun _ _ => Set.mem_univ _,?_⟩
  obtain ⟨j,hj,hjval⟩ := compact_coordinate_jets_transport B O g hg D hD ψ hψ.contDiffOn
    (fun y hy => hy) C hC hCD n v
  refine ⟨j,hj,?_⟩
  intro t hz y
  rw [hjval t hz y]
  have he : (g t ∘ ψ) = fun y => ((original source b t).val i).val (labeledA (placeEquiv F ζ hζ) y) :=
    funext (fun x => hvalue t x)
  rw [he, iteratedFDerivWithin_of_isOpen n hD (hCD y.property), iteratedFDerivWithin_univ]

private theorem labeled_smooth (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F)) :
    ContDiff ℝ (⊤ : ℕ∞) (labeledA p) := by
  apply contDiff_pi.mpr
  intro k
  exact ((contDiff_apply ℝ (fun _ => (ℂ × ℝ)) (p.symm k)).comp (CotangentLogCoframe.A (d F)).contDiff)

private theorem inverse_smooth (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F)) :
    ContDiff ℝ (⊤ : ℕ∞) (labeledAInv p) := by
  apply (CotangentLogCoframe.A (d F)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro k
  exact contDiff_apply ℝ (fun _ => (ℂ × ℝ)) (p k)

private theorem inverse_pin (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (y : KPFiniteCuspAtlas.SymmetricSpace F) : labeledA p (labeledAInv p y) = y := by
  funext k
  simp [labeledA, labeledAInv]

private theorem component_calculus (b : Bool) (O : Set ℂ) (hO : IsOpen O)
    (hOΩ : O ⊆ KPContinuation.spectralDomain) (k : ℕ) (s : ℂ) (hs : s ∈ O)
    (i : Fin (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).componentCount) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun y => iteratedDerivWithin k (fun z => ((original source b z).val i).val y) O s) ∧
    ∀ y, KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
        (fun y => iteratedDerivWithin k (fun z => ((original source b z).val i).val y) O s) y =
      iteratedDerivWithin k (fun z => KPContActualSphericalFlatStage.localLaplacian
        (KPCuspLogShape.dimension F) ((original source b z).val i).val y) O s := by
  let p := placeEquiv F ζ hζ
  let u := fun z x => ((original source b z).val i).val (labeledA p x)
  have hu : ∀ z ∈ O, ContDiff ℝ (⊤ : ℕ∞) (u z) :=
    fun z _ => ((original source b z).property i).comp (labeled_smooth p)
  have h := KPContSpatialParameterPositiveLaplacian.parameter_jets_positive_laplacian
    (d F) Set.univ isOpen_univ O hO u (fun z hz => (hu z hz).contDiffOn)
    (component_holomorphy source b O hO hOΩ i) k s hs
  let jet := fun y => iteratedDerivWithin k (fun z => ((original source b z).val i).val y) O s
  have hj : ContDiff ℝ (⊤ : ℕ∞) jet := by
    have hc := contDiffOn_univ.mp h.1
    have he : jet = (fun x => iteratedDerivWithin k (fun z => u z x) O s) ∘ labeledAInv p := by
      funext y
      simp only [Function.comp_def, u, inverse_pin, jet]
    rw [he]
    exact hc.comp (inverse_smooth p)
  refine ⟨hj, ?_⟩
  intro y
  have hcomm := h.2 (labeledAInv p y) (Set.mem_univ _)
  have heq : (fun x => iteratedDerivWithin k (fun z => u z x) O s) = jet ∘ labeledA p := rfl
  rw [heq] at hcomm
  have hbjet := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F)
    (KPCuspLogShape.dimension F) p jet hj (labeledAInv p y)
  change KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) jet
    (labeledA p (labeledAInv p y)) = HyperbolicChart.laplacian (d F)
      (jet ∘ labeledA p) (labeledAInv p y) at hbjet
  rw [← hbjet] at hcomm
  change KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) jet
    (labeledA p (labeledAInv p y)) = _ at hcomm
  rw [inverse_pin] at hcomm
  rw [hcomm]
  apply iteratedDerivWithin_congr ?_ hs
  intro z hz
  have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F)
    (KPCuspLogShape.dimension F) p ((original source b z).val i).val
    ((original source b z).property i) (labeledAInv p y)
  change KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
    ((original source b z).val i).val (labeledA p (labeledAInv p y)) =
    HyperbolicChart.laplacian (d F) (u z) (labeledAInv p y) at hb
  rw [inverse_pin] at hb
  exact hb.symm

private theorem component_point_holo (b : Bool) (O : Set ℂ) (hO : IsOpen O)
    (hOΩ : O ⊆ KPContinuation.spectralDomain)
    (i : Fin (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).componentCount)
    (y : KPFiniteCuspAtlas.SymmetricSpace F) :
    DifferentiableOn ℂ (fun z => ((original source b z).val i).val y) O := by
  let x := labeledAInv (placeEquiv F ζ hζ) y
  have hK : IsCompact ({x} : Set (KPContCotangentActualOverlap.M F)) := isCompact_singleton
  letI : CompactSpace ({x} : Set (KPContCotangentActualOverlap.M F)) := isCompact_iff_compactSpace.mp hK
  obtain ⟨j,hj,he⟩ := component_holomorphy source b O hO hOΩ i {x} hK (Set.subset_univ _) 0 Fin.elim0
  have hd := (ContinuousMap.evalCLM ℂ (⟨x,rfl⟩ : ({x} : Set (KPContCotangentActualOverlap.M F)))).differentiable.comp_differentiableOn hj
  apply hd.congr
  intro z hz
  simpa [iteratedFDerivWithin_zero_apply, x, inverse_pin] using (he z hz ⟨x,rfl⟩).symm

private theorem cd_congr (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g)
    (i : Fin (d F)) (k : Fin 3) :
    HyperbolicChart.coordinateDerivative (d F) i k f x =
      HyperbolicChart.coordinateDerivative (d F) i k g x := by
  simp only [HyperbolicChart.coordinateDerivative]
  rw [he.fderiv_eq]

private theorem cd_eventuallyEq (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g)
    (i : Fin (d F)) (k : Fin 3) :
    (fun y => HyperbolicChart.coordinateDerivative (d F) i k f y) =ᶠ[𝓝 x]
      (fun y => HyperbolicChart.coordinateDerivative (d F) i k g y) := by
  filter_upwards [he.eventuallyEq_nhds] with y hy using cd_congr f g y hy i k

private theorem laplacian_congr (f g : KPContCotangentActualOverlap.M F → ℂ) (x : KPContCotangentActualOverlap.M F) (he : f =ᶠ[𝓝 x] g) :
    HyperbolicChart.laplacian (d F) f x = HyperbolicChart.laplacian (d F) g x := by
  unfold HyperbolicChart.laplacian
  apply Finset.sum_congr rfl
  intro i _
  have h22 := cd_eventuallyEq f g x he i 2
  have h00 := cd_eventuallyEq f g x he i 0
  have h11 := cd_eventuallyEq f g x he i 1
  rw [cd_congr _ _ x h22 i 2, cd_congr f g x he i 2,
    cd_congr _ _ x h00 i 0, cd_congr _ _ x h11 i 1]

private theorem action_smooth (g : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : KPFiniteCuspAtlas.SymmetricSpace F => g • x) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  rw [← hG]
  have he : (fun x : KPFiniteCuspAtlas.SymmetricSpace F =>
      (Matrix.ProjGenLinGroup.mk G : KPCuspArithmetic.PGL2 F) • x) = KPCuspSiegel.glAction F G := by
    funext x; exact KPCuspSiegel.action_mk F G x
  rw [he]
  exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
    (fun k => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F k).embedding G)).of_le le_top

private theorem action_laplacian (g : KPCuspArithmetic.PGL2 F)
    (f : KPFiniteCuspAtlas.SymmetricSpace F → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (y : KPFiniteCuspAtlas.SymmetricSpace F) :
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (fun y => f (g • y)) y =
    KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F) f (g • y) := by
  obtain ⟨G,hG⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  subst g
  have he : (fun y : KPFiniteCuspAtlas.SymmetricSpace F =>
      (Matrix.ProjGenLinGroup.mk G : KPCuspArithmetic.PGL2 F) • y) =
      KPArch.productAction (KPCuspLogShape.dimension F)
        (fun k => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F k).embedding G) := by
    funext y
    exact KPCuspSiegel.action_mk F G y
  simp_rw [congrFun he]
  exact KPContArchLaplacianNaturality.pullback _ _ f hf y

private theorem chart_laplacian
    (w : KPContSectorSmoothFramesSupport.Sections F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H)
    (hw : KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H w)
    (i) (a : LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
      (U := KPContActualAllCuspSource.level F ζ hζ C R P H U) (R := R) (P := P) (H := H) i)
    (x : KPContCotangentActualOverlap.M F) (hx : x ∈ a.omega) :
    HyperbolicChart.laplacian (d F) (a.coefficient w) x =
      (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ) *
        KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
          (w i).val (a.kind.representative • labeledA a.places x) := by
  let c : ℂ := (KPCuspGenuineMonodromy.chi F ζ hζ (a.splitting x) : ℂ)
  let f := fun y : KPFiniteCuspAtlas.SymmetricSpace F => (w i).val (a.kind.representative • y)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (hw i).comp (action_smooth a.kind.representative)
  have hphase := a.splitting_locallyConstant.eventually_eq (⟨x,hx⟩ : a.omega)
  have hm := map_nhds_subtype_val (⟨x,hx⟩ : a.omega)
  rw [a.isOpen_omega.nhdsWithin_eq hx] at hm
  have hspl : ∀ᶠ y in 𝓝 x, a.splitting y = a.splitting x := by
    rw [← hm]
    exact hphase
  have he : a.coefficient w =ᶠ[𝓝 x] (fun y => c * f (labeledA a.places y)) := by
    filter_upwards [hspl] with y hy
    simp only [LiftedChart.coefficient, hy, c, f]
  rw [laplacian_congr _ _ x he]
  have hb := KPContArchLaplacianCoordinateBridge.bridge_equiv (d F)
    (KPCuspLogShape.dimension F) a.places (fun y => c * f y) (contDiff_const.mul hf) x
  change KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
    (fun y => c * f y) (labeledA a.places x) =
    HyperbolicChart.laplacian (d F) (fun y => c * f (labeledA a.places y)) x at hb
  rw [← hb, KPContArchLaplacianNaturality.localLaplacian_const_mul _ f hf]
  rw [action_laplacian a.kind.representative (w i).val (hw i)]

end SourceCalculus

private theorem spectral_high (D : ℤ) (O : Set ℂ) (hO : IsOpen O) (s : ℂ) (hs : s ∈ O)
    (j : ℕ) (hj : 2 < j) :
    iteratedDerivWithin j (KPContinuation.spectralCoordinate D) O s = 0 := by
  have hderiv1 : deriv (KPContinuation.spectralCoordinate D) = fun z => -4 * (D : ℂ) * (1 / 3 + 2 * z) := by
    funext z
    change deriv (KPContinuation.spectralCoordinate D) z =
      -4 * (D : ℂ) * (1 / 3 + 2 * z)
    rw [(KPContinuation.spectralCoordinate_hasDerivAt D z).deriv]
  have hderiv2 : deriv (fun z : ℂ => -4 * (D : ℂ) * (1 / 3 + 2 * z)) =
      fun _ => -8 * (D : ℂ) := by
    funext z
    have h1 : HasDerivAt (fun z : ℂ => (1 : ℂ) / 3 + 2 * z) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_add ((1 : ℂ) / 3)
    have h2 : HasDerivAt (fun z : ℂ => -4 * (D : ℂ) * (1 / 3 + 2 * z))
        (-8 * (D : ℂ)) z := by
      have hh := h1.const_mul (-4 * (D : ℂ))
      rw [show (-4 * (D : ℂ)) * 2 = -8 * (D : ℂ) by ring_nf] at hh
      exact hh
    exact h2.deriv
  have h1 : iteratedDeriv 1 (KPContinuation.spectralCoordinate D) = fun z => -4 * (D : ℂ) * (1 / 3 + 2 * z) := by
    rw [iteratedDeriv_one]; exact hderiv1
  have h2 : iteratedDeriv 2 (KPContinuation.spectralCoordinate D) = fun _ => -8 * (D : ℂ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, h1]; exact hderiv2
  have h3 : iteratedDeriv 3 (KPContinuation.spectralCoordinate D) = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]
    funext z; simp
  have hk : ∀ j : ℕ, 3 ≤ j → iteratedDeriv j (KPContinuation.spectralCoordinate D) = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact h3
    | succ n hn ih =>
        rw [iteratedDeriv_succ, ih]
        funext z; simp
  rw [iteratedDerivWithin_of_isOpen hO hs, hk j (by omega)]
  rfl

private theorem spectral_product (D : ℤ) (O : Set ℂ) (hO : IsOpen O)
    (c : ℂ → ℂ) (hc : DifferentiableOn ℂ c O) (k : ℕ) (s : ℂ) (hs : s ∈ O) :
    iteratedDerivWithin k (fun z => KPContinuation.spectralCoordinate D z * c z) O s =
      KPContinuation.spectralCoordinate D s * iteratedDerivWithin k c O s +
      ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) *
        iteratedDerivWithin j (KPContinuation.spectralCoordinate D) O s *
        iteratedDerivWithin (k-j) c O s := by
  rw [show iteratedDerivWithin k (fun z => KPContinuation.spectralCoordinate D z * c z) O s =
      ∑ j ∈ Finset.range (k+1), (Nat.choose k j : ℂ) *
        iteratedDerivWithin j (KPContinuation.spectralCoordinate D) O s *
        iteratedDerivWithin (k-j) c O s by
    exact iteratedDerivWithin_mul hs hO.uniqueDiffOn
      (by unfold KPContinuation.spectralCoordinate; fun_prop)
      ((hc.contDiffOn hO).contDiffWithinAt hs)]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, iteratedDerivWithin_zero, Nat.cast_one, one_mul]
  rw [add_comm]
  apply congrArg (fun z => KPContinuation.spectralCoordinate D s * iteratedDerivWithin k c O s + z)
  let T := fun j => (Nat.choose k j : ℂ) *
    iteratedDerivWithin j (KPContinuation.spectralCoordinate D) O s * iteratedDerivWithin (k-j) c O s
  change (∑ j ∈ Finset.range k, T (j+1)) = ∑ j ∈ Finset.Icc 1 (min k 2), T j
  have hshift : (∑ j ∈ Finset.range k, T (j+1)) = ∑ j ∈ Finset.Icc 1 k, T j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hshift]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (min_le_left _ _)⟩
  · intro j hj hn
    have hlarge : 2 < j := by
      simp only [Finset.mem_Icc] at hj hn
      omega
    dsimp [T]
    rw [spectral_high D O hO s hs j hlarge]
    simp

theorem actual_source_laplacian_jets
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (C : KPGlobalTorusInducingPlan.ModelData F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (f : ℂ → S) {T : ℝ}
    (buffer : KPContActualCollarBuffer.CollarBuffer F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H T)
    (χ : KPContActualAllCuspSource.Cusps F ζ hζ C R P H U → KPCutoffSource.SmoothCuspCutoff T)
    (source : KPContActualAllCuspSource.Source F ζ hζ C R P H U ι buffer
      KPContinuation.spectralDomain f χ)
    (O : Set ℂ) (hO : IsOpen O) (hOΩ : O ⊆ KPContinuation.spectralDomain) :
    let cjet := KPContActualCompactSectionL2Jets.pointwiseJets
      (fun z => (source.descent.cutoff z).val) O
    let hjet := KPContActualCompactSectionL2Jets.pointwiseJets
      (fun z => (source.descent.commutator z).val) O
    let lam := KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)
    (∀ k s, s ∈ O → ∀ i (y : KPFiniteCuspAtlas.SymmetricSpace F),
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
        (cjet k s i).val y = lam s * (cjet k s i).val y + (hjet k s i).val y +
          ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) *
            iteratedDerivWithin j lam O s * (cjet (k-j) s i).val y) ∧
    (∀ k s, s ∈ O →
      ∀ (i : Fin (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).componentCount)
        (a : KPContCotangentActualOverlap.LiftedChart (F := F) (ζ := ζ) (hζ := hζ)
          (U := KPContActualAllCuspSource.level F ζ hζ C R P H U)
          (R := R) (P := P) (H := H) i)
        (x : HyperbolicChart.Space (KPContCotangentActualOverlap.d F)), x ∈ a.omega →
      HyperbolicChart.laplacian (KPContCotangentActualOverlap.d F)
        (a.coefficient (cjet k s)) x =
        lam s * a.coefficient (cjet k s) x + a.coefficient (hjet k s) x +
          ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) *
            iteratedDerivWithin j lam O s * a.coefficient (cjet (k-j) s) x) := by
  dsimp only
  let cjet := KPContActualCompactSectionL2Jets.pointwiseJets
    (fun z => (source.descent.cutoff z).val) O
  let hjet := KPContActualCompactSectionL2Jets.pointwiseJets
    (fun z => (source.descent.commutator z).val) O
  let lam := KPContinuation.spectralCoordinate ((Module.finrank ℚ F / 2 : ℕ) : ℤ)
  have component (k : ℕ) (s : ℂ) (hs : s ∈ O)
      (i : Fin (H.atlas (KPContActualAllCuspSource.level F ζ hζ C R P H U)).componentCount)
      (y : KPFiniteCuspAtlas.SymmetricSpace F) :
      KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
        (cjet k s i).val y = lam s * (cjet k s i).val y + (hjet k s i).val y +
        ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) *
          iteratedDerivWithin j lam O s * (cjet (k-j) s i).val y := by
    have hc := component_point_holo source false O hO hOΩ i y
    have hh := component_point_holo source true O hO hOΩ i y
    simp only [original, Bool.false_eq_true, ite_false, ite_true] at hc hh
    have hcomm := (component_calculus source false O hO hOΩ k s hs i).2 y
    simp only [original, Bool.false_eq_true, ite_false] at hcomm
    change KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
      (cjet k s i).val y = _ at hcomm
    rw [hcomm]
    have he : Set.EqOn
        (fun z => KPContActualSphericalFlatStage.localLaplacian (KPCuspLogShape.dimension F)
          ((source.descent.cutoff z).val i).val y)
        (fun z => lam z * ((source.descent.cutoff z).val i).val y +
          ((source.descent.commutator z).val i).val y) O := by
      intro z hz
      exact sub_eq_iff_eq_add'.mp (source.local_equation z (hOΩ hz) i y)
    rw [iteratedDerivWithin_congr he hs]
    rw [iteratedDerivWithin_fun_add hs hO.uniqueDiffOn
      (((by unfold lam KPContinuation.spectralCoordinate; fun_prop : ContDiffOn ℂ k lam O).mul
        (hc.contDiffOn hO)).contDiffWithinAt hs)
      ((hh.contDiffOn hO).contDiffWithinAt hs)]
    rw [spectral_product _ O hO _ hc k s hs]
    change (lam s * (cjet k s i).val y +
      ∑ j ∈ Finset.Icc 1 (min k 2), (Nat.choose k j : ℂ) *
        iteratedDerivWithin j lam O s * (cjet (k-j) s i).val y) + (hjet k s i).val y = _
    ring
  refine ⟨component, ?_⟩
  intro k s hs i a x hx
  have hsm : KPContSectorSmoothFramesSupport.IsSmoothSections F ζ hζ
      (KPContActualAllCuspSource.level F ζ hζ C R P H U) R P H (cjet k s) := by
    intro i
    exact (component_calculus source false O hO hOΩ k s hs i).1
  rw [chart_laplacian (cjet k s) hsm i a x hx, component k s hs i]
  simp only [LiftedChart.coefficient]
  rw [mul_add, mul_add, Finset.mul_sum]
  dsimp only [cjet, hjet, lam]
  ring_nf

end DedekindZetaZeroFree.KPContActualAllCuspSourceLaplacianJets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.UnitaryModelEvaluation
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
open PrincipalOfKP.ResidueCoreBridge.CanonicalBinding
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

private theorem absorption_cast (B : Finset (KPHilbert.Place F))
    (hB : B = KPGlobalResidualConstruction.ScalarAbsorption.fullBad
      (A := InfinitePlace F) C.exceptional)
    (s : RestrictedTensorSimple.Level B) (y : ∀ j : s.val, Fiber R P C j)
    (L : RestrictedTensorSimple.Core (Fiber R P C) (reference R P C)
      (KPGlobalResidualConstruction.ScalarAbsorption.fullBad (A := InfinitePlace F) C.exceptional) ≃ₗ[ℂ]
      RestrictedTensorSimple.Core (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
        (localReference F R.A.zeta12 R.A.primitive_zeta12 P C) C.exceptional)
    (hL : ∀ s y, L (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ y)) =
      (∏ w : s.val.toLeft, y ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩) •
        RestrictedTensorSimple.stageInclusion _ _ C.exceptional
          ⟨s.val.toRight, by
            intro q hq
            exact Finset.mem_toRight.mpr
              (s.property (by simp [KPGlobalResidualConstruction.ScalarAbsorption.fullBad, hq]))⟩
          (PiTensorProduct.tprod ℂ (fun q : s.val.toRight =>
            y ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩))) :
    (Eq.mpr (congrArg (fun B => RestrictedTensorSimple.Core (Fiber R P C) (reference R P C) B ≃ₗ[ℂ]
      RestrictedTensorSimple.Core (LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C)
        (localReference F R.A.zeta12 R.A.primitive_zeta12 P C) C.exceptional) hB) L)
      (RestrictedTensorSimple.stageInclusion _ _ B s (PiTensorProduct.tprod ℂ y)) =
      (∏ w : s.val.toLeft, y ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩) •
        RestrictedTensorSimple.stageInclusion _ _ C.exceptional
          ⟨s.val.toRight, by
            intro q hq
            apply Finset.mem_toRight.mpr
            apply s.property
            rw [hB]
            simp [KPGlobalResidualConstruction.ScalarAbsorption.fullBad, hq]⟩
          (PiTensorProduct.tprod ℂ (fun q : s.val.toRight =>
            y ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩)) := by
  subst B
  exact hL s y

theorem finiteCoreEquiv_stage_pure (s : RestrictedTensorSimple.Level (bad R P C))
    (y : ∀ j : s.val, Fiber R P C j) :
    finiteCoreEquiv R P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ y)) =
      (∏ w : s.val.toLeft, y ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩) •
        RestrictedTensorSimple.stageInclusion _ _ C.exceptional
          ⟨s.val.toRight, by
            intro q hq
            exact Finset.mem_toRight.mpr
              (s.property (finite_mem_badSet F R.A.zeta12 R.A.primitive_zeta12 P C q hq))⟩
          (PiTensorProduct.tprod ℂ (fun q : s.val.toRight =>
            y ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩)) := by
  unfold finiteCoreEquiv
  apply absorption_cast R P C
  · exact badSet_eq_fullBad F R.A.zeta12 R.A.primitive_zeta12 P C
  intro s y
  exact (KPGlobalResidualConstruction.ScalarAbsorption.absorb_stage _ _ C.exceptional s
    (PiTensorProduct.tprod ℂ y)).trans (by
      rw [KPGlobalResidualConstruction.ScalarAbsorption.stageEquiv_pure, map_smul]
      rfl)

def unitaryComparison : FiberCore R P C →ₗ[ℂ]
    KPGlobalTorusPeriodizationInverse.ProductUnitary F R.A.zeta12 R.A.primitive_zeta12 P :=
  (finiteTensorMap R P C).comp (finiteCoreEquiv R P C).toLinearMap

theorem unitaryComparison_full_raw (s : RestrictedTensorSimple.Level (bad R P C))
    (y : ∀ j : s.val, Fiber R P C j) (raw : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) (raw (Sum.inr q)))
    (he : KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 raw) = e.val) :
    (unitaryComparison R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ y))).val.val e =
      (∏ w : s.val.toLeft, y ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩) *
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 (raw (Sum.inl w)).epsilon : ℂ)) *
      ∏ᶠ q, localUntwistedEvaluation F R.A.zeta12 R.A.primitive_zeta12 P C q
        (if h : q ∈ s.val.toRight then y ⟨Sum.inr q, Finset.mem_toRight.mp h⟩
         else localReference F R.A.zeta12 R.A.primitive_zeta12 P C q) (t q) := by
  unfold unitaryComparison
  rw [LinearMap.comp_apply]
  change (finiteTensorMap R P C (finiteCoreEquiv R P C
    (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ y)))).val.val e = _
  rw [finiteCoreEquiv_stage_pure, map_smul, finiteTensorMap_stage]
  change _ * (finiteTensorRealization F R.A.zeta12 R.A.primitive_zeta12 P C s.val.toRight _
    (PiTensorProduct.tprod ℂ _)).val.val e = _
  rw [EisensteinReferenceSections.FullTorusFormula.finiteTensorRealization_full_raw_formula F R.A.zeta12
    R.A.primitive_zeta12 P C _ _ _ raw t e ht he]
  ring

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.RationalPeriodization.TensorCovariance
section







noncomputable section
open scoped Classical NumberField TensorProduct BigOperators NNReal
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
attribute [local instance] KPGlobalTorusPeriodizationInverse.modelTopology
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

def torusSlot (u : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (a d : InfinitePlace F → ℂˣ) : ∀ p, Fiber R P C p →ₗ[ℂ] Fiber R P C p
  | Sum.inl w =>
    ((KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
      (u (Sum.inl w)).epsilon : ℂ) *
      (Real.rpow (KPCplxPrincipalSeriesCharts.complexAbs ((a w : ℂ)/(d w : ℂ))) (1/6 : ℝ) : ℂ)) •
      LinearMap.id
  | Sum.inr q => localTau F R.A.zeta12 R.A.primitive_zeta12 P C q (t q)

abbrev localNorm := EisensteinReferenceSections.TorusNorms.localNorm F R.A.zeta12 R.A.primitive_zeta12 P C

theorem stage_toLeft (s : RestrictedTensorSimple.Level (bad R P C)) : s.val.toLeft = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro w
  exact Finset.mem_toLeft.mpr (s.property (arch_bad R P C w))

private theorem arch_action (u : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (a d : InfinitePlace F → ℂˣ) (s : RestrictedTensorSimple.Level (bad R P C))
    (y : ∀ j : s.val, Fiber R P C j) :
    (∏ w : s.val.toLeft, torusSlot R P C u t a d (Sum.inl w.val)
      (y ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩)) =
      (∏ w, (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
        R.A.primitive_zeta12 (u (Sum.inl w)).epsilon : ℂ)) *
      (∏ w, (Real.rpow (localNorm R P C t a d (Sum.inl w)) (1/6 : ℝ) : ℂ)) *
      (∏ w : s.val.toLeft, y ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩) := by
  change (∏ w : s.val.toLeft,
    ((KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
      (u (Sum.inl w.val)).epsilon : ℂ) *
      (Real.rpow (localNorm R P C t a d (Sum.inl w.val)) (1/6 : ℝ) : ℂ)) * _) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hp (f : InfinitePlace F → ℂ) : (∏ w : s.val.toLeft, f w.val) = ∏ w, f w := by
    rw [Finset.prod_coe_sort, stage_toLeft R P C s]
  rw [hp (fun w => (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12
    R.A.primitive_zeta12 (u (Sum.inl w)).epsilon : ℂ)),
    hp (fun w => (Real.rpow (localNorm R P C t a d (Sum.inl w)) (1/6 : ℝ) : ℂ))]
  rfl

theorem unitaryComparison_torus_stage
    (u : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix R w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 u) = e.val)
    (s : RestrictedTensorSimple.Level (bad R P C)) (y : ∀ j : s.val, Fiber R P C j)
    (htail : ∀ p, p ∉ s.val → torusSlot R P C u t a d p (reference R P C p) = reference R P C p) :
    unitaryComparison R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ (fun j => torusSlot R P C u t a d j (y j)))) =
      ((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℂ) •
        KPGlobalTorusPeriodizationInverse.rightAction F R.A.zeta12 R.A.primitive_zeta12
          (productModel F R.A.zeta12 R.A.primitive_zeta12 P) e
          (unitaryComparison R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
            (PiTensorProduct.tprod ℂ y))) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨raw, tg, ag, dg, htg, hpg, heg⟩ := EisensteinReferenceSections.TorusNorms.raw_lifts F
    R.A.zeta12 R.A.primitive_zeta12 g
  rw [unitaryComparison_full_raw R P C s _ raw tg g htg heg]
  change _ = ((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℂ) *
    (unitaryComparison R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ y))).val.val (g * e)
  have hm q : (tg q * t q).val = KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) ((raw * u) (Sum.inr q)) := by
    change (tg q).val * (t q).val = _
    rw [htg, ht, ← map_mul]
    rfl
  have hme : KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 (raw * u)) = (g * e).val := by
    rw [map_mul, map_mul, heg, he]
    rfl
  rw [unitaryComparison_full_raw R P C s y (raw * u) (fun q => tg q * t q) (g * e) hm hme,
    arch_action R P C u t a d s y, EisensteinReferenceSections.SourceTorusEvaluation.phase_mul]
  let v q : LocalFiber F R.A.zeta12 R.A.primitive_zeta12 P C q :=
    if h : q ∈ s.val.toRight then y ⟨Sum.inr q, Finset.mem_toRight.mp h⟩
    else localReference F R.A.zeta12 R.A.primitive_zeta12 P C q
  let n q : ℂ := (Real.rpow (localNorm R P C t a d (Sum.inr q)) (1/6 : ℝ) : ℂ)
  have hl q : localUntwistedEvaluation F R.A.zeta12 R.A.primitive_zeta12 P C q
      (if h : q ∈ s.val.toRight then torusSlot R P C u t a d (Sum.inr q)
        (y ⟨Sum.inr q, Finset.mem_toRight.mp h⟩)
       else localReference F R.A.zeta12 R.A.primitive_zeta12 P C q) (tg q) =
      localUntwistedEvaluation F R.A.zeta12 R.A.primitive_zeta12 P C q (v q) (tg q * t q) * n q := by
    have hτ : (if h : q ∈ s.val.toRight then torusSlot R P C u t a d (Sum.inr q)
        (y ⟨Sum.inr q, Finset.mem_toRight.mp h⟩)
       else localReference F R.A.zeta12 R.A.primitive_zeta12 P C q) =
        localTau F R.A.zeta12 R.A.primitive_zeta12 P C q (t q) (v q) := by
      dsimp only [v]
      split_ifs with h
      · rfl
      · exact (htail (Sum.inr q) (fun hh => h (Finset.mem_toRight.mpr hh))).symm
    rw [hτ, EisensteinReferenceSections.SourceTorusEvaluation.untwisted_tau]
    rfl
  simp_rw [hl]
  obtain ⟨hns, hnorm⟩ := EisensteinReferenceSections.TorusNorms.given_raw_norm F R.A.zeta12
    R.A.primitive_zeta12 P C u t a d b e ht hp he
  have hroot : Function.HasFiniteMulSupport (fun p => (Real.rpow (localNorm R P C t a d p) (1/6 : ℝ) : ℂ)) :=
    hns.comp (g := fun x : ℝ => (Real.rpow x (1/6 : ℝ) : ℂ)) (by norm_num)
  have hnf : Function.HasFiniteMulSupport n := hroot.comp_of_injective Sum.inr_injective
  have hvs := local_evaluation_finiteSupport F R.A.zeta12 R.A.primitive_zeta12 P C s.val.toRight
    (by intro q hq; exact Finset.mem_toRight.mpr
          (s.property (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.finite_mem_badSet
            F R.A.zeta12 R.A.primitive_zeta12 P C q hq)))
    (fun q => y ⟨Sum.inr q.val, Finset.mem_toRight.mp q.property⟩)
    (raw * u) (fun q => tg q * t q) hm
  rw [finprod_mul_distrib hvs hnf]
  have hn : ((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℂ) =
      (∏ w, (Real.rpow (localNorm R P C t a d (Sum.inl w)) (1/6 : ℝ) : ℂ)) * ∏ᶠ q, n q := by
    have hcoe := MonoidHom.map_finprod Complex.ofRealHom.toMonoidHom
      (hns.comp (g := fun x : ℝ => Real.rpow x (1/6 : ℝ)) (by norm_num))
    rw [hnorm]
    exact hcoe.trans (EisensteinReferenceSections.RawSource.finprod_places F hroot)
  rw [hn]
  ring

theorem periodization_torus
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (f : KPGlobalTorusPeriodizationInverse.ProductUnitary F R.A.zeta12 R.A.primitive_zeta12 P)
    (g : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) :
    ((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℂ) *
      (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F R.A.zeta12
        R.A.primitive_zeta12 P (KPGlobalTorusPeriodizationInverse.rightAction F R.A.zeta12
          R.A.primitive_zeta12 (productModel F R.A.zeta12 R.A.primitive_zeta12 P) e f)).val.val g =
      (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F R.A.zeta12
        R.A.primitive_zeta12 P f).val.val (g * e) := by
  change ((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℂ) *
    ((KPGlobalTorusPeriodizationInverse.untwistRational F R.A.zeta12 R.A.primitive_zeta12).symm
      (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F R.A.zeta12 R.A.primitive_zeta12 P
        (KPGlobalTorusPeriodizationInverse.rightAction F R.A.zeta12 R.A.primitive_zeta12
          (productModel F R.A.zeta12 R.A.primitive_zeta12 P) e f))).val.val g =
    ((KPGlobalTorusPeriodizationInverse.untwistRational F R.A.zeta12 R.A.primitive_zeta12).symm
      (KPGlobalTorusPeriodizationInverse.unitaryPeriodization F R.A.zeta12 R.A.primitive_zeta12 P f)).val.val (g * e)
  rw [KPGlobalTorusPeriodizationInverse.unitaryPeriodization_intertwines]
  rw [KPGlobalTorusPeriodizationInverse.retwistRational_formula,
    KPGlobalTorusPeriodizationInverse.rightAction_formula,
    KPGlobalTorusPeriodizationInverse.retwistRational_formula, map_mul, Units.val_mul]
  simp only [NNReal.coe_mul, Complex.ofReal_mul]
  ring

theorem comparisonSmooth_torus_stage
    (u : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix R w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 u) = e.val)
    (s : RestrictedTensorSimple.Level (bad R P C)) (y : ∀ j : s.val, Fiber R P C j)
    (htail : ∀ p, p ∉ s.val → torusSlot R P C u t a d p (reference R P C p) = reference R P C p)
    (g : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) :
    (comparisonSmooth R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
      (PiTensorProduct.tprod ℂ (fun j => torusSlot R P C u t a d j (y j))))).val.val g =
      (comparisonSmooth R P C (RestrictedTensorSimple.stageInclusion _ _ _ s
        (PiTensorProduct.tprod ℂ y))).val.val (g * e) := by
  change (PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational F R.A.zeta12
    R.A.primitive_zeta12 P (unitaryComparison R P C _)).val.val g = _
  rw [unitaryComparison_torus_stage R P C u t a d b e ht hp he s y htail, map_smul]
  exact periodization_torus R P e _ g

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.Borel.TorusEvaluationAndFiberRecovery
section






noncomputable section
open scoped Classical NumberField TensorProduct BigOperators NNReal
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem localValue_torus_factor
    (u : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix R w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (p : KPHilbert.Place F) (f : Plus R N P C p)
    (g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 p) :
    localValue R N P C p (u p * g) f =
      (Real.rpow (localNorm R P C t a d p) (1/2 : ℝ) : ℂ) •
        torusSlot R P C u t a d p (localValue R N P C p g f) := by
  cases p with
  | inr q =>
    rw [localValue_finite_torus R N P C q f _ g (t q) (ht q),
      EisensteinReferenceSections.LocalTorus.finite_deltaHalf]
    rfl
  | inl w =>
    rw [localValue_arch_torus R N P C w f _ g _ _ _ (hp w)]
    change _ = (Real.rpow _ (1/2 : ℝ) : ℂ) *
      ((KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
        (u (Sum.inl w)).epsilon : ℂ) * (Real.rpow _ (1/6 : ℝ) : ℂ) * _)
    rw [KPCplxPrincipalSeriesCharts.inductionWeight, KPCplxPrincipalSeriesCharts.positiveParameter]
    have hpos : 0 < localNorm R P C t a d (Sum.inl w) :=
      EisensteinReferenceSections.SourceTorusCovariance.localNorm_pos F R.A.zeta12 R.A.primitive_zeta12 P C t a d _
    have hm := EisensteinReferenceSections.SourceTorusCovariance.rpow_factor (localNorm R P C t a d (Sum.inl w)) hpos
    norm_num only [show (1/2 + 1/6 : ℝ) = 2/3 by norm_num, LinearMap.id_apply]
    change (Real.rpow (localNorm R P C t a d (Sum.inl w)) (2/3 : ℝ) : ℂ) * _ * _ =
      (Real.rpow (localNorm R P C t a d (Sum.inl w)) (1/2 : ℝ) : ℂ) * _
    rw [show ((Real.rpow (localNorm R P C t a d (Sum.inl w)) (2/3 : ℝ)) : ℂ) =
      (Real.rpow (localNorm R P C t a d (Sum.inl w)) (1/2 : ℝ) : ℂ) *
      (Real.rpow (localNorm R P C t a d (Sum.inl w)) (1/6 : ℝ) : ℂ) from hm.symm]
    dsimp only [localNorm, EisensteinReferenceSections.TorusNorms.localNorm]
    ring

theorem deltaHalf_eq_nu_cube
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) :
    KPGlobalTorusFunctionData.deltaHalf F R.A.zeta12 R.A.primitive_zeta12 e =
      ((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℂ) ^ (3 : ℕ) := by
  unfold KPGlobalTorusFunctionData.deltaHalf
  rw [Real.sqrt_eq_rpow]
  have hd : (((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℝ)) =
      (((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℝ)) ^ (6 : ℕ) := by
    simp only [KPGlobalCenterRationalCharacter.nu, MonoidHom.comp_apply,
      KPGlobalCenterRationalCharacter.sixthPower, Units.coe_map,
      NNReal.rpowMonoidHom_apply, NNReal.coe_rpow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem normHalf_product
    (u : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix R w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 u) = e.val)
    (U : Finset (KPHilbert.Place F)) (hU : ∀ p, p ∉ U → localNorm R P C t a d p = 1) :
    (∏ p : U, (Real.rpow (localNorm R P C t a d p) (1/2 : ℝ) : ℂ)) =
      KPGlobalTorusFunctionData.deltaHalf F R.A.zeta12 R.A.primitive_zeta12 e := by
  have hn := (EisensteinReferenceSections.TorusNorms.given_raw_norm F R.A.zeta12 R.A.primitive_zeta12
    P C u t a d b e ht hp he).2
  have hs : Function.mulSupport (fun p => Real.rpow (localNorm R P C t a d p) (1/6 : ℝ)) ⊆ U := by
    intro p h
    by_contra hnot
    exact h (by dsimp only; rw [hU p hnot]; norm_num)
  rw [finprod_eq_prod_of_mulSupport_subset _ hs] at hn
  have hr (p : KPHilbert.Place F) :
      (Real.rpow (localNorm R P C t a d p) (1/2 : ℝ) : ℂ) =
      (Real.rpow (localNorm R P C t a d p) (1/6 : ℝ) : ℂ) ^ (3 : ℕ) := by
    simp only [Real.rpow_eq_pow]
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul
      (EisensteinReferenceSections.SourceTorusCovariance.localNorm_pos F R.A.zeta12 R.A.primitive_zeta12 P C t a d p).le]
    norm_num
  simp_rw [hr]
  rw [Finset.prod_pow]
  have hc : (∏ p : U, (Real.rpow (localNorm R P C t a d p) (1/6 : ℝ) : ℂ)) =
      ((KPGlobalCenterRationalCharacter.nu F R.A.zeta12 R.A.primitive_zeta12 e : ℝ≥0) : ℂ) := by
    rw [Finset.prod_coe_sort U (fun p => (Real.rpow (localNorm R P C t a d p) (1/6 : ℝ) : ℂ)),
      ← Complex.ofReal_prod, ← hn]
  rw [hc, deltaHalf_eq_nu_cube R]

theorem rawRationalEvaluator_torus
    (u : Raw R)
    (t : ∀ q, KPLocalExceptionalConstruction.actualTorus F R.A.zeta12 R.A.primitive_zeta12 q)
    (a d : InfinitePlace F → ℂˣ) (b : InfinitePlace F → ℂ)
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (ht : ∀ q, (t q).val = KPPGLLocalCover.coverQuotient F R.A.zeta12
      R.A.primitive_zeta12 (Sum.inr q) (u (Sum.inr q)))
    (hp : ∀ w, complexMatrix R w (u (Sum.inl w)) =
      KPCplxPrincipalSeriesCharts.upperTriangular (a w) (d w) (b w))
    (he : KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 u) = e.val)
    (g : Raw R) (x : PlusCore R N P C)
    (r : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) :
    (comparisonSmooth R P C (rawCoreVector R N P C (u * g) x)).val.val r =
      KPGlobalTorusFunctionData.deltaHalf F R.A.zeta12 R.A.primitive_zeta12 e *
        (comparisonSmooth R P C (rawCoreVector R N P C g x)).val.val (r * e) := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, z, rfl⟩ := Module.DirectLimit.exists_of x
  obtain ⟨G, hG⟩ := exists_reference_stage R N P C g
  obtain ⟨UG, hUG⟩ := exists_reference_stage R N P C (u * g)
  obtain ⟨U0, hU0⟩ := exists_reference_stage R N P C u
  have hn := (EisensteinReferenceSections.TorusNorms.given_raw_norm F R.A.zeta12 R.A.primitive_zeta12
    P C u t a d b e ht hp he).1
  let U : RestrictedTensorSimple.Level (bad R P C) :=
    ⟨s.val ∪ G.val ∪ UG.val ∪ U0.val ∪ hn.toFinset,
      s.property.trans (Finset.subset_union_left.trans
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))⟩
  have hsU : s ≤ U := Finset.subset_union_left.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hgU : ∀ p, p ∉ U.val → localValue R N P C p (g p) (plusReference R N P C p) = reference R P C p := by
    intro p hp
    exact hG p (fun h => hp (by simp [U, h]))
  have hugU : ∀ p, p ∉ U.val → localValue R N P C p ((u * g) p) (plusReference R N P C p) = reference R P C p := by
    intro p hp
    exact hUG p (fun h => hp (by simp [U, h]))
  have huU : ∀ p, p ∉ U.val → localValue R N P C p (u p) (plusReference R N P C p) = reference R P C p := by
    intro p hp
    exact hU0 p (fun h => hp (by simp [U, h]))
  have hnU : ∀ p, p ∉ U.val → localNorm R P C t a d p = 1 := by
    intro p hp
    by_contra h
    exact hp (Finset.mem_union_right _ (hn.mem_toFinset.mpr h))
  have hslot : ∀ p, p ∉ U.val → torusSlot R P C u t a d p (reference R P C p) = reference R P C p := by
    intro p hpU
    have hpbad : p ∉ bad R P C := fun h => hpU (U.property h)
    have h := localValue_torus_factor R N P C u t a d b ht hp p (plusReference R N P C p) 1
    rw [mul_one, huU p hpU, localValue_reference_one R N P C p hpbad, hnU p hpU] at h
    norm_num at h
    exact h.symm
  let y := RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C)
    (bad R P C) s U hsU z
  have hins : RestrictedTensorSimple.stageInclusion _ _ _ U y =
      RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C) (bad R P C) s z :=
    Module.DirectLimit.of_f
  change (comparisonSmooth R P C (rawCoreVector R N P C (u * g)
    (RestrictedTensorSimple.stageInclusion _ _ _ s z))).val.val r = _
  change (comparisonSmooth R P C (rawCoreVector R N P C (u * g)
    (RestrictedTensorSimple.stageInclusion _ _ _ s z))).val.val r =
    KPGlobalTorusFunctionData.deltaHalf F R.A.zeta12 R.A.primitive_zeta12 e *
      (comparisonSmooth R P C (rawCoreVector R N P C g
        (RestrictedTensorSimple.stageInclusion _ _ _ s z))).val.val (r * e)
  rw [← hins]
  change (comparisonSmooth R P C (rawCoreVector R N P C (u * g)
    (RestrictedTensorSimple.stageInclusion _ _ _ U y))).val.val r =
    KPGlobalTorusFunctionData.deltaHalf F R.A.zeta12 R.A.primitive_zeta12 e *
      (comparisonSmooth R P C (rawCoreVector R N P C g
        (RestrictedTensorSimple.stageInclusion _ _ _ U y))).val.val (r * e)
  rw [rawCoreVector_stage R N P C U (u * g) hugU,
    rawCoreVector_stage R N P C U g hgU]
  change (comparisonSmooth R P C (stageVector R N P C U (u * g) y)).val.val r = _
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c y =>
    simp only [map_smul]
    change c * _ = _ * (c * _)
    rw [stageVector_pure, stageVector_pure]
    have hv : (fun p : U.val => localValue R N P C p ((u * g) p) (y p)) =
        (fun p : U.val => (Real.rpow (localNorm R P C t a d p) (1/2 : ℝ) : ℂ) •
          torusSlot R P C u t a d p (localValue R N P C p (g p) (y p))) := by
      funext p
      exact localValue_torus_factor R N P C u t a d b ht hp p (y p) (g p)
    rw [hv, MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [map_smul, map_smul,
      normHalf_product R P C u t a d b e ht hp he U.val hnU]
    change c * (_ * _) = _ * (c * _)
    rw [comparisonSmooth_torus_stage R P C u t a d b e ht hp he U _ hslot r]
    ring
  | add x y hx hy =>
    simp only [map_add]
    change (_ : ℂ) + _ = _ * (_ + _)
    rw [hx, hy, mul_add]

theorem quotientRationalEvaluator_torus (x : PlusCore R N P C)
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12)
    (g : Group R) (r : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) :
    (quotientRationalEvaluator R N P C x (e.val * g)).val.val r =
      KPGlobalTorusFunctionData.deltaHalf F R.A.zeta12 R.A.primitive_zeta12 e *
        (quotientRationalEvaluator R N P C x g).val.val (r * e) := by
  obtain ⟨u, t, a, d, ht, hp, he⟩ := EisensteinReferenceSections.TorusNorms.raw_lifts F
    R.A.zeta12 R.A.primitive_zeta12 e
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      rw [← he]
      change (comparisonSmooth R P C (quotientCoreVector R N P C x
        (KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 u) *
        KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
          (KPAdelicCoverRestrictedProduct.amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)))).val.val r = _
      rw [← map_mul, ← map_mul, quotientCoreVector_raw]
      exact rawRationalEvaluator_torus R N P C u t a d (fun _ => 0) e ht hp he g x r

def scalarSourceEvaluator : PlusCore R N P C →ₗ[ℂ] Functions R where
  toFun x g := (quotientRationalEvaluator R N P C x g).val.val 1
  map_add' x y := by
    funext g
    have h := congrFun ((quotientRationalEvaluator R N P C).map_add x y) g
    exact congrArg (fun f => f.val.val 1) h
  map_smul' c x := by
    funext g
    have h := congrFun ((quotientRationalEvaluator R N P C).map_smul c x) g
    exact congrArg (fun f => f.val.val 1) h

theorem scalarSource_fibre_recovery (x : PlusCore R N P C)
    (e : KPGlobalTorusFunctionData.E F R.A.zeta12 R.A.primitive_zeta12) (g : Group R) :
    (quotientRationalEvaluator R N P C x g).val.val e =
      (KPGlobalTorusFunctionData.deltaHalf F R.A.zeta12 R.A.primitive_zeta12 e)⁻¹ *
        scalarSourceEvaluator R N P C x (e.val * g) := by
  have h := quotientRationalEvaluator_torus R N P C x e g 1
  simp only [one_mul] at h
  change _ = _⁻¹ * (quotientRationalEvaluator R N P C x (e.val * g)).val.val 1
  rw [h, ← mul_assoc, inv_mul_cancel₀, one_mul]
  unfold KPGlobalTorusFunctionData.deltaHalf
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.sqrt_pos.mpr (by
    exact_mod_cast (pos_iff_ne_zero.mpr (KPGlobalTorusFunctionData.delta F R.A.zeta12
      R.A.primitive_zeta12 e).ne_zero))).ne'

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.FiniteLevels
section







noncomputable section
open scoped Classical NumberField TensorProduct
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem finitePlus_has_level (q : KPFinitePlace F) (f : Plus R N P C (Sum.inr q)) :
    ∃ J : CompactOpenLevel (KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q),
      J.toOpenSubgroup.toSubgroup ≤ (C.canonical q).iwasawa.compact.toOpenSubgroup.toSubgroup ∧
      ∀ (k : J.toOpenSubgroup) g, f.val (g * k.val) = f.val g := by
  obtain ⟨U, hU⟩ := f.property.2
  let J : CompactOpenLevel (KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :=
    ⟨(C.canonical q).iwasawa.compact.toOpenSubgroup ⊓ U,
      (C.canonical q).iwasawa.compact.isCompact.inter_right U.isClosed⟩
  exact ⟨J, inf_le_left, fun k g => congrFun (hU k.val k.property.2) g⟩

def extendedPlus (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (p : KPHilbert.Place F) : Plus R N P C p :=
  if h : p ∈ s.val then f ⟨p, h⟩ else plusReference R N P C p

def pureProductLevel (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) : ActualFiniteFactor.ProductLevelData F R.A.zeta12 R.A.primitive_zeta12 where
  localLevel q := if h : Sum.inr q ∈ s.val then
    (finitePlus_has_level R N P C q (f ⟨Sum.inr q, h⟩)).choose
    else (C.canonical q).iwasawa.compact
  cofinally_standard := by
    filter_upwards [s.val.toRight.eventually_cofinite_notMem,
      (bad_finite F).eventually_cofinite_notMem] with q hq hb
    have hqs : Sum.inr q ∉ s.val := fun h => hq (Finset.mem_toRight.mpr h)
    have hqc : q ∉ C.exceptional := finite_not_bad R P C q (fun h => hqs (s.property h))
    rw [dif_neg hqs, (C.actual_compact q hqc).choose_spec]
    change (KPLocalExceptionalConstruction.actualGoodCompactSplit F R.A.zeta12 R.A.primitive_zeta12 q _).range = _
    change (KPLocalExceptionalConstruction.actualGoodCompactSplit F R.A.zeta12 R.A.primitive_zeta12 q _).range =
      (finiteCompact F R.A.zeta12 R.A.primitive_zeta12 q).map
        (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q))
    simp only [finiteCompact, dif_neg hb]
    rw [KPLocalExceptionalConstruction.actualGoodCompactSplit, MonoidHom.range_comp]

theorem extendedPlus_right_level (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (q : KPFinitePlace F)
    (k : (pureProductLevel R N P C s f).localLevel q |>.toOpenSubgroup)
    (g : KPLocalExceptionalConstruction.ActualCover F R.A.zeta12 R.A.primitive_zeta12 q) :
    (extendedPlus R N P C s f (Sum.inr q)).val (g * k.val) =
      (extendedPlus R N P C s f (Sum.inr q)).val g := by
  by_cases h : Sum.inr q ∈ s.val
  · simp only [extendedPlus, dif_pos h]
    exact (finitePlus_has_level R N P C q (f ⟨Sum.inr q, h⟩)).choose_spec.2
      ⟨k.val, by simpa only [pureProductLevel, dif_pos h] using k.property⟩ g
  · have hqc : q ∉ C.exceptional := finite_not_bad R P C q (fun hp => h (s.property hp))
    have hk : k.val ∈ (C.canonical q).iwasawa.compact.toOpenSubgroup := by
      simpa only [pureProductLevel, dif_neg h] using k.property
    simp only [extendedPlus, dif_neg h, plusReference, dif_pos hqc]
    exact congrArg (fun u : Plus R N P C (Sum.inr q) => u.val g)
      ((normalized_section R N P C q hqc).choose_spec.1 ⟨k.val, hk⟩)

theorem rawCoreVector_pure_congr (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (g h : Raw R)
    (he : ∀ p, localValue R N P C p (g p) (extendedPlus R N P C s f p) =
      localValue R N P C p (h p) (extendedPlus R N P C s f p)) :
    rawCoreVector R N P C g (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) =
      rawCoreVector R N P C h (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) := by
  obtain ⟨G, hG⟩ := exists_reference_stage R N P C g
  obtain ⟨H, hH⟩ := exists_reference_stage R N P C h
  let t : RestrictedTensorSimple.Level (bad R P C) :=
    ⟨s.val ∪ G.val ∪ H.val, s.property.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  have hst : s ≤ t := Finset.subset_union_left.trans Finset.subset_union_left
  have htG : ∀ p, p ∉ t.val → localValue R N P C p (g p) (plusReference R N P C p) = reference R P C p :=
    fun p hp => hG p (fun h => hp (by simp [t, h]))
  have htH : ∀ p, p ∉ t.val → localValue R N P C p (h p) (plusReference R N P C p) = reference R P C p :=
    fun p hp => hH p (fun h => hp (by simp [t, h]))
  have hins : RestrictedTensorSimple.stageInclusion _ _ _ t
      (RestrictedTensorSimple.transition (Plus R N P C) (plusReference R N P C) (bad R P C) s t hst
        (PiTensorProduct.tprod ℂ f)) =
      RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f) := Module.DirectLimit.of_f
  rw [← hins, rawCoreVector_stage R N P C t g htG, rawCoreVector_stage R N P C t h htH]
  rw [RestrictedTensorSimple.transition, RestrictedTensorSimple.insert_pure,
    stageVector_pure, stageVector_pure]
  congr 2
  funext p
  exact he p

theorem rawCoreVector_pure_right_level (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (g u : Raw R)
    (hu : u ∈ ActualFiniteFactor.productTuples F R.A.zeta12 R.A.primitive_zeta12
      (pureProductLevel R N P C s f)) :
    rawCoreVector R N P C (g * u) (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) =
      rawCoreVector R N P C g (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) := by
  apply rawCoreVector_pure_congr R N P C s f
  intro p
  cases p with
  | inl w =>
    have hgu : (g * u) (Sum.inl w) = g (Sum.inl w) := by
      change g (Sum.inl w) * u (Sum.inl w) = _
      rw [hu.1 w, mul_one]
    rw [hgu]
  | inr q =>
    change (extendedPlus R N P C s f (Sum.inr q)).val
      (KPPGLLocalCover.coverQuotient F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q) ((g * u) (Sum.inr q))) = _
    rw [show (g * u) (Sum.inr q) = g (Sum.inr q) * u (Sum.inr q) from rfl, map_mul]
    exact extendedPlus_right_level R N P C s f q
      ⟨_, Subgroup.mem_iInf.mp hu.2 q⟩ _

theorem quotientCoreVector_pure_right_level (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (g u : Group R)
    (hu : u ∈ ActualFiniteFactor.productSubgroup F R.A.zeta12 R.A.primitive_zeta12
      (pureProductLevel R N P C s f)) :
    quotientCoreVector R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) (g * u) =
      quotientCoreVector R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) g := by
  obtain ⟨v, hv, rfl⟩ := hu
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreVector R N P C _
        (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g) *
          scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 v)) = _
      rw [← map_mul, ← map_mul, quotientCoreVector_raw]
      change rawCoreVector R N P C (g * v) _ = quotientCoreVector R N P C _
        (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g))
      rw [quotientCoreVector_raw]
      exact rawCoreVector_pure_right_level R N P C s f g v hv

theorem scalarSource_pure_right_level (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (g u : Group R)
    (hu : u ∈ ActualFiniteFactor.productSubgroup F R.A.zeta12 R.A.primitive_zeta12
      (pureProductLevel R N P C s f)) :
    scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) (g * u) =
      scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) g := by
  change (comparisonSmooth R P C (quotientCoreVector R N P C _ (g * u))).val.val 1 = _
  rw [quotientCoreVector_pure_right_level R N P C s f g u hu]
  rfl

def productFiniteLevel (J : ActualFiniteFactor.ProductLevelData F R.A.zeta12 R.A.primitive_zeta12) :
    KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12 := by
  have hc := ActualFiniteFactor.productSubgroup_compact_open F R.A.zeta12 R.A.primitive_zeta12 J
  rw [EisensteinReferenceSections.SourceLevels.finite_eq F R.A.zeta12 R.A.primitive_zeta12] at hc
  exact ⟨⟨(ActualFiniteFactor.productSubgroup F R.A.zeta12 R.A.primitive_zeta12 J).comap
    (KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12).subtype, hc.2⟩, hc.1⟩

theorem productFiniteLevel_global (J : ActualFiniteFactor.ProductLevelData F R.A.zeta12 R.A.primitive_zeta12) :
    KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 (productFiniteLevel R J) =
      ActualFiniteFactor.productSubgroup F R.A.zeta12 R.A.primitive_zeta12 J := by
  change ((ActualFiniteFactor.productSubgroup F R.A.zeta12 R.A.primitive_zeta12 J).comap
    (KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12).subtype).map
      (KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12).subtype = _
  rw [Subgroup.map_comap_eq]
  apply inf_eq_right.mpr
  rw [Subgroup.range_subtype, ← EisensteinReferenceSections.SourceLevels.finite_eq F R.A.zeta12 R.A.primitive_zeta12]
  exact ActualFiniteFactor.productSubgroup_le_finite F R.A.zeta12 R.A.primitive_zeta12 J

theorem scalarSource_has_level (x : PlusCore R N P C) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12,
      ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U →
        scalarSourceEvaluator R N P C x (g * u) = scalarSourceEvaluator R N P C x g := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, z, rfl⟩ := Module.DirectLimit.exists_of x
  change ∃ U, ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U →
    scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s z) (g * u) =
      scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s z) g
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    refine ⟨productFiniteLevel R (pureProductLevel R N P C s f), ?_⟩
    intro g u hu
    rw [productFiniteLevel_global] at hu
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [scalarSource_pure_right_level R N P C s f g u hu]
  | add x y hx hy =>
    obtain ⟨U, hU⟩ := hx
    obtain ⟨V, hV⟩ := hy
    let W : KPGlobalTorusFunctionData.FiniteLevel F R.A.zeta12 R.A.primitive_zeta12 :=
      ⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup, U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩
    refine ⟨W, ?_⟩
    intro g u hu
    obtain ⟨v, hv, rfl⟩ := hu
    have huU : v.val ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U :=
      Subgroup.mem_map.mpr ⟨v, hv.1, rfl⟩
    have huV : v.val ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 V :=
      Subgroup.mem_map.mpr ⟨v, hv.2, rfl⟩
    simp only [map_add, Pi.add_apply]
    exact congrArg₂ (· + ·) (hU g v.val huU) (hV g v.val huV)

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ScalarEvaluationContinuity
section







noncomputable section
open scoped Classical NumberField TensorProduct Topology
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

def finitePure (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (p : s.val) : Plus R N P C p :=
  if p.val.isLeft then plusReference R N P C p else f p

def pureArchProduct (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (g : Raw R) : ℂ :=
  ∏ w, localValue R N P C (Sum.inl w) (g (Sum.inl w)) (f ⟨Sum.inl w, s.property (arch_bad R P C w)⟩)

theorem archValue_continuous (w : InfinitePlace F) (f : Plus R N P C (Sum.inl w)) :
    Continuous (fun g => localValue R N P C (Sum.inl w) g f) := by
  letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
  letI : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
  have hc : Continuous (KPLocalChartTopology.complexCoordinates F R.A.zeta12 R.A.primitive_zeta12 w) := continuous_induced_dom
  have hm : Continuous (complexMatrix R w) := by
    have hg : Continuous (fun g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) => g.g) :=
      continuous_fst.comp hc
    have he := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F R.A.zeta12 R.A.primitive_zeta12 w)).continuous
    apply Units.continuous_iff.mpr
    constructor
    · have hv := Units.continuous_val.comp hg
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      exact he.comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
    · have hv := Units.continuous_coe_inv.comp hg
      apply continuous_pi; intro i
      apply continuous_pi; intro j
      exact he.comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
  have hp : Continuous (fun g : KPLocalCover.CubicGL2Raw F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) =>
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 g.epsilon : ℂ)) :=
    (continuous_of_discreteTopology : Continuous (fun e : rootsOfUnity 3 F =>
      (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12 e : ℂ))).comp (continuous_snd.comp hc)
  exact hp.mul ((EisensteinReferenceSections.SourceContinuity.principal_continuous _ f.val).comp hm)

theorem pureArchProduct_continuous (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) : Continuous (pureArchProduct R N P C s f) := by
  apply continuous_finsetProd
  intro w _
  exact (archValue_continuous R N P C w _).comp (RestrictedProduct.continuous_eval _)

theorem scalarSource_finite_locallyConstant (x : PlusCore R N P C) :
    IsLocallyConstant (fun g : KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 =>
      scalarSourceEvaluator R N P C x g.val) := by
  obtain ⟨U, hU⟩ := scalarSource_has_level R N P C x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous (fun y : KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 => g⁻¹ * y) :=
    continuous_const.mul continuous_id
  have he : ∀ᶠ y in nhds g, g⁻¹ * y ∈ U.toOpenSubgroup :=
    hc.continuousAt.preimage_mem_nhds (by simpa using U.toOpenSubgroup.isOpen.mem_nhds U.toOpenSubgroup.one_mem)
  filter_upwards [he] with y hy
  have hm : (g⁻¹ * y).val ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U :=
    Subgroup.mem_map.mpr ⟨g⁻¹ * y, hy, rfl⟩
  simpa using hU g.val (g⁻¹ * y).val hm

theorem scalarSource_pure_raw_factor (s : RestrictedTensorSimple.Level (bad R P C))
    (f : ∀ p : s.val, Plus R N P C p) (g : Raw R) :
    scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f))
        (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)) =
      pureArchProduct R N P C s f g *
        scalarSourceEvaluator R N P C
          (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ (finitePure R N P C s f)))
          (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 g).val := by
  obtain ⟨G, hG⟩ := exists_reference_stage R N P C g
  let t : RestrictedTensorSimple.Level (bad R P C) :=
    ⟨s.val ∪ G.val, s.property.trans Finset.subset_union_left⟩
  have hst : s ≤ t := Finset.subset_union_left
  let h := EisensteinReferenceSections.FiniteSourceTopology.finiteProjection F R.A.zeta12 R.A.primitive_zeta12 g
  have htailg : ∀ p, p ∉ t.val → localValue R N P C p (g p) (plusReference R N P C p) = reference R P C p :=
    fun p hp => hG p (fun hg => hp (Finset.mem_union_right _ hg))
  have htailh : ∀ p, p ∉ t.val → localValue R N P C p (h p) (plusReference R N P C p) = reference R P C p := by
    intro p hp
    cases p with
    | inl w => exact False.elim (hp (t.property (arch_bad R P C w)))
    | inr q => exact htailg (Sum.inr q) hp
  let fg := fun p : t.val => extendedPlus R N P C s f p
  let fh := fun p : t.val => extendedPlus R N P C s (finitePure R N P C s f) p
  have hgins : RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C) (bad R P C) t (PiTensorProduct.tprod ℂ fg) =
      RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C) (bad R P C) s (PiTensorProduct.tprod ℂ f) := by
    dsimp only [fg, extendedPlus]
    rw [← RestrictedTensorSimple.insert_pure (Plus R N P C) (plusReference R N P C) s.val t.val hst f]
    exact Module.DirectLimit.of_f
  have hhins : RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C) (bad R P C) t (PiTensorProduct.tprod ℂ fh) =
      RestrictedTensorSimple.stageInclusion (Plus R N P C) (plusReference R N P C) (bad R P C) s (PiTensorProduct.tprod ℂ (finitePure R N P C s f)) := by
    dsimp only [fh, extendedPlus]
    rw [← RestrictedTensorSimple.insert_pure (Plus R N P C) (plusReference R N P C) s.val t.val hst (finitePure R N P C s f)]
    exact Module.DirectLimit.of_f
  have hv : finiteCoreEquiv R P C (rawCoreVector R N P C g
      (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f))) =
      pureArchProduct R N P C s f g • finiteCoreEquiv R P C (rawCoreVector R N P C h
        (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ (finitePure R N P C s f)))) := by
    rw [← hgins, ← hhins, rawCoreVector_stage R N P C t g htailg,
      rawCoreVector_stage R N P C t h htailh, stageVector_pure, stageVector_pure,
      finiteCoreEquiv_stage_pure, finiteCoreEquiv_stage_pure]
    have harch : (∏ w : t.val.toLeft, localValue R N P C (Sum.inl w.val) (g (Sum.inl w.val))
        (fg ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩)) = pureArchProduct R N P C s f g := by
      have he (w : t.val.toLeft) : localValue R N P C (Sum.inl w.val) (g (Sum.inl w.val))
          (fg ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩) =
          localValue R N P C (Sum.inl w.val) (g (Sum.inl w.val))
            (f ⟨Sum.inl w.val, s.property (arch_bad R P C w.val)⟩) := by
        simp only [fg, extendedPlus, dif_pos (s.property (arch_bad R P C w.val))]
      simp_rw [he]
      rw [Finset.prod_coe_sort t.val.toLeft (fun w =>
        localValue R N P C (Sum.inl w) (g (Sum.inl w)) (f ⟨Sum.inl w, s.property (arch_bad R P C w)⟩))]
      rw [stage_toLeft R P C t]
      rfl
    have harchh : (∏ w : t.val.toLeft, localValue R N P C (Sum.inl w.val) (h (Sum.inl w.val))
        (fh ⟨Sum.inl w.val, Finset.mem_toLeft.mp w.property⟩)) = 1 := by
      apply Finset.prod_eq_one
      intro w _
      simp [fh, extendedPlus, finitePure, s.property (arch_bad R P C w), h,
        EisensteinReferenceSections.FiniteSourceTopology.finiteProjection, localValue, complexMatrix,
        plusReference, KPCplxPrincipalSeriesCharts.sphericalSection_one]
    rw [harch, harchh, one_smul]
    congr 2
  have hc := congrArg (fun z =>
    ((PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational
      F R.A.zeta12 R.A.primitive_zeta12 P) (finiteTensorMap R P C z)).val.val 1) hv
  simp only [map_smul] at hc
  change _ = pureArchProduct R N P C s f g *
    ((PrincipalOfKP.ResidueCoreBridge.CanonicalBinding.productUnitaryToRational
      F R.A.zeta12 R.A.primitive_zeta12 P) (finiteTensorMap R P C
        (finiteCoreEquiv R P C (rawCoreVector R N P C h
          (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ (finitePure R N P C s f))))))).val.val 1 at hc
  change (comparisonSmooth R P C (quotientCoreVector R N P C _
    (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)))).val.val 1 =
      pureArchProduct R N P C s f g * (comparisonSmooth R P C (quotientCoreVector R N P C _
        (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 h)))).val.val 1
  rw [quotientCoreVector_raw, quotientCoreVector_raw]
  exact hc

theorem scalarSource_continuous (x : PlusCore R N P C) :
    Continuous (scalarSourceEvaluator R N P C x) := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, z, rfl⟩ := Module.DirectLimit.exists_of x
  change Continuous (scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s z))
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    have hp : Continuous (scalarSourceEvaluator R N P C
        (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f))) := by
      apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      change Continuous (fun g : Raw R => scalarSourceEvaluator R N P C
        (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f))
          (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g)))
      simp_rw [scalarSource_pure_raw_factor]
      exact (pureArchProduct_continuous R N P C s f).mul
        ((scalarSource_finite_locallyConstant R N P C _).continuous.comp
          (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient_continuous F R.A.zeta12 R.A.primitive_zeta12))
    simp only [map_smul]
    change Continuous (fun g => c * scalarSourceEvaluator R N P C
      (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f)) g)
    exact continuous_const.mul hp
  | add x y hx hy => simpa only [map_add] using hx.add hy

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ChamberIntegrals.FiniteVectorFubini
section






noncomputable section
open scoped Classical BigOperators NumberField
open MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor

private theorem finite_coordinate_multilinear_integral
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (e : ∀ i, V i ≃ₗ[ℂ] (J i → ℂ)) (L : MultilinearMap (RingHom.id ℂ) V ℂ)
    (f : ∀ i, X i → V i) (v : ∀ i, V i)
    (hf : ∀ i j, Integrable (fun x => e i (f i x) j) (μ i))
    (hv : ∀ i j, e i (v i) j = ∫ x, e i (f i x) j ∂μ i) :
    Integrable (fun x : ∀ i, X i => L (fun i => f i (x i))) (Measure.pi μ) ∧
      (∫ x : ∀ i, X i, L (fun i => f i (x i)) ∂(Measure.pi μ)) = L v := by
  let w (i : ι) (j : J i) := (e i).symm (Pi.single j 1)
  have he (y : ∀ i, V i) : L y =
      ∑ r : ∀ i, J i, (∏ i, e i (y i) (r i)) * L (fun i => w i (r i)) := by
    have hex (i : ι) : y i = ∑ j, e i (y i) j • w i j := by
      apply (e i).injective
      simp only [map_sum, map_smul, w, LinearEquiv.apply_symm_apply]
      rw [← Finset.univ_sum_single (e i (y i))]
      apply Finset.sum_congr rfl
      intro j _
      funext k
      simp [Pi.single_apply]
    calc
      L y = L (fun i => ∑ j, e i (y i) j • w i j) := congrArg L (funext hex)
      _ = ∑ r : ∀ i, J i, (∏ i, e i (y i) (r i)) * L (fun i => w i (r i)) := by
        rw [L.map_sum_finset]
        apply Finset.sum_congr rfl
        intro r _
        simpa only [smul_eq_mul, RingHom.id_apply] using
          L.map_smul_univ (fun i => e i (y i) (r i)) (fun i => w i (r i))
  have hi (r : ∀ i, J i) : Integrable
      (fun x : ∀ i, X i => (∏ i, e i (f i (x i)) (r i)) * L (fun i => w i (r i)))
      (Measure.pi μ) := (Integrable.fintype_prod_dep (fun i => hf i (r i))).mul_const _
  have hef : (fun x : ∀ i, X i => L (fun i => f i (x i))) =
      (fun x => ∑ r : ∀ i, J i, (∏ i, e i (f i (x i)) (r i)) * L (fun i => w i (r i))) :=
    funext (fun x => he (fun i => f i (x i)))
  constructor
  · rw [hef]
    exact integrable_finsetSum _ (fun r _ => hi r)
  · rw [hef, he v]
    rw [integral_finsetSum _ (fun r _ => hi r)]
    apply Finset.sum_congr rfl
    intro r _
    rw [integral_mul_const]
    have hp := integral_fintype_prod_eq_prod (fun i (x : X i) => e i (f i x) (r i)) (μ := μ)
    rw [hp]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact (hv i (r i)).symm

open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPRankOneShellRepair
open KPRankOneShellContinuation
open _root_.DedekindZetaZeroFree.KPLocalStoneVonNeumann renaming inducedCosetEquiv → inducedCosetEquiv

 theorem compact_forward_eq_integral
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (φ : compactPicture S.borel P S.iwasawa .plus)
    (k : S.iwasawa.compact.toOpenSubgroup) (t : actualTorus F ζ hζ q)
    (s : ℂ) (hs : convergenceHalfPlane .plus s) :
    ((actualCanonicalContinued F q ζ hζ S P μ hμ .plus s φ).val k).val t =
      ∫ x : LocalField F q,
        ((compactTrivialization S.borel P S.iwasawa .plus s φ).val
          (S.borel.liftedW⁻¹ * S.borel.upperRoot (Multiplicative.ofAdd x) * k)).val t ∂μ := by
  have h := actualCanonicalContinued_chamber F q ζ hζ S P μ hμ .plus s hs φ k t
  have hr (v : compactPicture S.borel P S.iwasawa .minus) :
      ((compactTrivialization S.borel P S.iwasawa .minus (-s) v).val k).val t = (v.val k).val t := by
    have he := (compactTrivialization S.borel P S.iwasawa .minus (-s)).symm_apply_apply v
    exact congrArg (fun v : compactPicture S.borel P S.iwasawa .minus => (v.val k).val t) he
  simp only [transportToSections, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  change ((compactTrivialization S.borel P S.iwasawa .minus (-s)
    (actualCanonicalContinued F q ζ hζ S P μ hμ .plus s φ)).val k).val t = _ at h
  rw [hr] at h
  exact h

 def actualFiberCoordinates
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg) :
    InducedModule P ≃ₗ[ℂ] ((actualTorus F ζ hζ q ⧸ P.L.comap S.heisenberg.π) → ℂ) :=
  inducedCosetEquiv (P.L.comap S.heisenberg.π) P.ωL.toMonoidHom

 theorem actual_fiber_coordinates_apply
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (v : InducedModule P) (j : actualTorus F ζ hζ q ⧸ P.L.comap S.heisenberg.π) :
    actualFiberCoordinates F ζ hζ q S P v j = v.val
      (Function.surjInv (QuotientGroup.mk'_surjective (P.L.comap S.heisenberg.π)) j) := rfl

theorem rational_finite_chamber_integral
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C₀.exceptional ⊆ E)
    (φ : ∀ q : E, compactPicture (C₀.canonical q.val).borel (C₀.polarization q.val)
      (C₀.canonical q.val).iwasawa .plus)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (s : ℂ) (hs : convergenceHalfPlane .plus s) :
    let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
      Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
    Integrable (fun x : ∀ q : E, LocalField F q.val => rationalStageEval F ζ hζ P₀ C₀ E hE t
      (fun q => ((compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val)
        (C₀.canonical q.val).iwasawa .plus s (φ q)).val
        ((C₀.canonical q.val).borel.liftedW⁻¹ * (C₀.canonical q.val).borel.upperRoot
          (Multiplicative.ofAdd (x q)) * 1))))
      (Measure.pi (fun q : E => localNormalizedHaar F q.val)) ∧
    (∫ x : ∀ q : E, LocalField F q.val, rationalStageEval F ζ hζ P₀ C₀ E hE t
      (fun q => ((compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val)
        (C₀.canonical q.val).iwasawa .plus s (φ q)).val
        ((C₀.canonical q.val).borel.liftedW⁻¹ * (C₀.canonical q.val).borel.upperRoot
          (Multiplicative.ofAdd (x q)) * 1)))
      ∂(Measure.pi (fun q : E => localNormalizedHaar F q.val))) =
        rationalStageEval F ζ hζ P₀ C₀ E hE t
          (fun q => (localHalfDifferentFactor F q.val : ℂ) •
            (actualCanonicalContinued F q.val ζ hζ (C₀.canonical q.val) (C₀.polarization q.val)
              (μ q) (unit_mass F q.val) .plus s (φ q)).val 1) := by
  dsimp only
  let μ : ∀ q : E, Measure (LocalField F q.val) := fun q =>
    Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F q.val)
  let : ∀ q : E, (μ q).IsAddHaarMeasure := fun _ => inferInstance
  let : ∀ q : E, (localNormalizedHaar F q.val).IsAddHaarMeasure :=
    fun q => localNormalizedHaar_isAddHaarMeasure F q.val
  let J (q : E) := actualTorus F ζ hζ q.val ⧸ (C₀.polarization q.val).L.comap (C₀.canonical q.val).heisenberg.π
  let : ∀ q : E, Fintype (J q) := fun q => Fintype.ofFinite _
  let : ∀ q : E, DecidableEq (J q) := fun _ => Classical.decEq _
  let f (q : E) (x : LocalField F q.val) : KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P₀ C₀ q.val :=
    ((compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val)
      (C₀.canonical q.val).iwasawa .plus s (φ q)).val
      ((C₀.canonical q.val).borel.liftedW⁻¹ * (C₀.canonical q.val).borel.upperRoot
        (Multiplicative.ofAdd x) * 1))
  let v (q : E) : KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P₀ C₀ q.val :=
    (localHalfDifferentFactor F q.val : ℂ) •
      (actualCanonicalContinued F q.val ζ hζ (C₀.canonical q.val) (C₀.polarization q.val)
        (μ q) (unit_mass F q.val) .plus s (φ q)).val 1
  refine finite_coordinate_multilinear_integral (ι := E) (J := J)
    (V := fun q => KPGlobalTorusFiniteStages.LocalFiber F ζ hζ P₀ C₀ q.val)
    (X := fun q => LocalField F q.val)
    (fun q : E => localNormalizedHaar F q.val)
    (fun q => actualFiberCoordinates F ζ hζ q.val (C₀.canonical q.val) (C₀.polarization q.val))
    (rationalStageEval F ζ hζ P₀ C₀ E hE t) f v ?_ ?_
  · intro q j
    rw [show (fun x => actualFiberCoordinates F ζ hζ q.val (C₀.canonical q.val) (C₀.polarization q.val)
      (((compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val)
        (C₀.canonical q.val).iwasawa .plus s (φ q)).val
        ((C₀.canonical q.val).borel.liftedW⁻¹ * (C₀.canonical q.val).borel.upperRoot
          (Multiplicative.ofAdd x) * 1))) j) = _ from rfl]
    have hi := actualCanonicalContinued_integrable F q.val ζ hζ (C₀.canonical q.val)
      (C₀.polarization q.val) (μ q) (unit_mass F q.val) .plus s hs
      (compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val)
        (C₀.canonical q.val).iwasawa .plus s (φ q)) 1
      (Function.surjInv (QuotientGroup.mk'_surjective ((C₀.polarization q.val).L.comap (C₀.canonical q.val).heisenberg.π)) j)
    exact hi.smul_measure ENNReal.ofReal_ne_top
  · intro q j
    rw [actual_fiber_coordinates_apply]
    change (localHalfDifferentFactor F q.val : ℂ) * _ = _
    rw [compact_forward_eq_integral F ζ hζ q.val (C₀.canonical q.val) (C₀.polarization q.val)
      (μ q) (unit_mass F q.val) (φ q) 1 _ s hs]
    change _ = ∫ x, _ ∂(ENNReal.ofReal (localHalfDifferentFactor F q.val) • μ q)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (localHalfDifferentFactor_pos F q.val).le]
    rfl

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Residues.ArchimedeanTraceCofactor
section






noncomputable section
open scoped NumberField Classical Topology BigOperators ENNReal
open MeasureTheory Filter ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor

open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming planarEnvelope_volume_integral → planarEnvelope_volume_integral
open _root_.DedekindZetaZeroFree.KPComplexIntertwinerParameterMajorant renaming ratio_wn → ratio_wn

private theorem actual_arch_trace_spherical_real_integral (t : ℝ)
    (ht : -(1 / 6 : ℝ) < t) :
    (∫ x : ℂ, KPComplexIntertwinerParameterMajorant.forwardSection (t : ℂ)
      KPComplexStandardIntertwinerGerm.compactSpherical
        (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * 1)
      ∂((2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea)) =
        2 * (Real.pi : ℂ) / ((1 / 3 : ℂ) + 2 * (t : ℂ)) := by
  have he (x : ℂ) : KPComplexIntertwinerParameterMajorant.forwardSection (t : ℂ)
      KPComplexStandardIntertwinerGerm.compactSpherical
        (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * 1) =
      (KPComplexIntertwinerParameterMajorant.planarEnvelope ((4 / 3 : ℝ) + 2*t) x : ℂ) := by
    simp only [mul_one, KPComplexIntertwinerParameterMajorant.forwardSection,
      KPComplexStandardIntertwinerGerm.compactSpherical, mul_one, ratio_wn,
      KPComplexIntertwinerParameterMajorant.planarEnvelope, Real.log_inv,
      Complex.ofReal_neg]
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos (by positivity), Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_smul_measure]
  change (2 : ℝ) • (∫ x : ℂ,
    (KPComplexIntertwinerParameterMajorant.planarEnvelope ((4 / 3 : ℝ) + 2*t) x : ℂ)) = _
  rw [integral_complex_ofReal, planarEnvelope_volume_integral _ (by linarith)]
  push_cast
  simp only [Complex.real_smul]
  rw [show (4 / 3 : ℂ) + 2 * (t : ℂ) - 1 = (1 / 3 : ℂ) + 2 * (t : ℂ) by ring]
  push_cast
  ring

private theorem actual_arch_trace_integral_eq_character (s : ℂ) :
    (∫ x : ℂ, KPComplexIntertwinerParameterMajorant.forwardSection s
      KPComplexStandardIntertwinerGerm.compactSpherical
        (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * 1)
      ∂((2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea)) =
      (4 * Real.pi : ℂ) * KPComplexStandardIntertwinerGerm.haarIntegral 1 s
        KPComplexStandardIntertwinerGerm.compactSpherical 1 := by
  unfold KPComplexStandardIntertwinerGerm.haarIntegral KPCplxCharacterHaar.characterHaar
  rw [integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (div_pos (KPCplxCharacterHaar.characterScale_pos 1) (by positivity)).le]
  have hscale : KPCplxCharacterHaar.characterScale (1 : ℂˣ) = 1 := by
    simp [KPCplxCharacterHaar.characterScale]
  rw [hscale]
  norm_num only [ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring

 theorem actual_arch_trace_spherical_parameter_integral (s : ℂ)
    (hs : s ∈ KPComplexStandardIntertwinerGerm.halfPlane) :
    (∫ x : ℂ, KPComplexIntertwinerParameterMajorant.forwardSection s
      KPComplexStandardIntertwinerGerm.compactSpherical
        (KPCplxCharacterHaar.weyl * KPCplxCharacterHaar.upperUnipotent x * 1)
      ∂((2 : ℝ≥0∞) • KPCplxCharacterHaar.euclideanArea)) =
        2 * (Real.pi : ℂ) / ((1 / 3 : ℂ) + 2 * s) := by
  let f : ℂ → ℂ := fun z => (4 * Real.pi : ℂ) *
    KPComplexStandardIntertwinerGerm.haarIntegral 1 z KPComplexStandardIntertwinerGerm.compactSpherical 1
  let g : ℂ → ℂ := fun z => 2 * (Real.pi : ℂ) / ((1 / 3 : ℂ) + 2 * z)
  have hf : AnalyticOnNhd ℂ f KPComplexStandardIntertwinerGerm.halfPlane :=
    ((differentiableOn_const _).mul
      (KPComplexStandardIntertwinerGerm.haarIntegral_holomorphic 1
        KPComplexStandardIntertwinerGerm.compactSpherical 1)).analyticOnNhd
      KPComplexStandardIntertwinerGerm.halfPlane_open_connected.1
  have hg : AnalyticOnNhd ℂ g KPComplexStandardIntertwinerGerm.halfPlane := by
    intro z hz
    have hn : (1 / 3 : ℂ) + 2 * z ≠ 0 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [Complex.add_re, Complex.mul_re, Complex.zero_re] at hr
      change -(1 / 6 : ℝ) < z.re at hz
      norm_num at hr
      linarith
    exact analyticAt_const.div (by fun_prop) hn
  let u : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1)
  have hu : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall ?_⟩
    intro n
    exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  have he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    apply hu.frequently
    apply (Filter.Eventually.of_forall ?_).frequently
    intro n
    have ht : -(1 / 6 : ℝ) < 1 / ((n : ℝ) + 1) :=
      lt_trans (by norm_num) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    have hr := actual_arch_trace_spherical_real_integral (1 / ((n : ℝ) + 1)) ht
    rw [actual_arch_trace_integral_eq_character] at hr
    simpa [f,g,u] using hr
  rw [actual_arch_trace_integral_eq_character]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg
    KPComplexStandardIntertwinerGerm.halfPlane_open_connected.2.isPreconnected
    (by norm_num [KPComplexStandardIntertwinerGerm.halfPlane]) he hs

open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPRankOneShellRepair KPRankOneShellContinuation

def rationalChamberIntegrand
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
    (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
    (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C₀.exceptional ⊆ E)
    (φ : ∀ q : E, compactPicture (C₀.canonical q.val).borel (C₀.polarization q.val)
      (C₀.canonical q.val).iwasawa .plus)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (s : ℂ)
    (x : ∀ q : E, LocalField F q.val) : ℂ :=
  rationalStageEval F ζ hζ P₀ C₀ E hE t
    (fun q => ((compactTrivialization (C₀.canonical q.val).borel (C₀.polarization q.val)
      (C₀.canonical q.val).iwasawa .plus s (φ q)).val
      ((C₀.canonical q.val).borel.liftedW⁻¹ * (C₀.canonical q.val).borel.upperRoot
        (Multiplicative.ofAdd (x q)) * 1)))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.LocalProducts.IntegralAnalyticity
section








noncomputable section
open scoped Classical NumberField Topology
open MeasureTheory ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.ActualOutputAnalytic
open KPLocalPrincipalSeries KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open KPRankOneShellRepair KPRankOneShellContinuation
open KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor renaming actualFiberCoordinates → actualFiberCoordinates
open _root_.DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.ActualCofactor renaming actual_fiber_coordinates_apply → actual_fiber_coordinates_apply
open _root_.DedekindZetaZeroFree.KPRankOneTranslatedMeromorphy renaming section_coordinate_formula → section_coordinate_formula
open _root_.DedekindZetaZeroFree.KPRankOneTranslatedMeromorphy renaming target_scalar_diff → target_scalar_diff

 theorem multilinear_coordinate_analytic
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {J : ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (e : ∀ i, V i ≃ₗ[ℂ] (J i → ℂ)) (L : MultilinearMap (RingHom.id ℂ) V ℂ)
    (v : ℂ → ∀ i, V i) (Ω : Set ℂ)
    (hv : ∀ i j, AnalyticOnNhd ℂ (fun s => e i (v s i) j) Ω) :
    AnalyticOnNhd ℂ (fun s => L (v s)) Ω := by
  let w (i : ι) (j : J i) := (e i).symm (Pi.single j 1)
  have he (y : ∀ i, V i) : L y =
      ∑ r : ∀ i, J i, (∏ i, e i (y i) (r i)) * L (fun i => w i (r i)) := by
    have hex (i : ι) : y i = ∑ j, e i (y i) j • w i j := by
      apply (e i).injective
      simp only [map_sum, map_smul, w, LinearEquiv.apply_symm_apply]
      rw [← Finset.univ_sum_single (e i (y i))]
      apply Finset.sum_congr rfl
      intro j _
      funext k
      simp [Pi.single_apply]
    calc
      L y = L (fun i => ∑ j, e i (y i) j • w i j) := congrArg L (funext hex)
      _ = _ := by
        rw [L.map_sum_finset]
        apply Finset.sum_congr rfl
        intro r _
        simpa only [smul_eq_mul, RingHom.id_apply] using
          L.map_smul_univ (fun i => e i (y i) (r i)) (fun i => w i (r i))
  have hf : (fun s => L (v s)) =
      (fun s => ∑ r : ∀ i, J i, (∏ i, e i (v s i) (r i)) * L (fun i => w i (r i))) :=
    funext (fun s => he (v s))
  rw [hf]
  intro s hs
  apply Finset.analyticAt_fun_sum
  intro r _
  exact (Finset.analyticAt_fun_prod Finset.univ (fun i _ => hv i (r i) s hs)).mul
    analyticAt_const

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem finite_full_right_coordinate_analytic
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (φ : compactPicture S.borel P S.iwasawa .plus)
    (g : ActualCover F ζ hζ q) (t : actualTorus F ζ hζ q) :
    AnalyticOnNhd ℂ (fun s =>
      ((transportToSections (LocalField F q) S.borel P S.iwasawa .plus s
        (actualCanonicalContinued F q ζ hζ S P μ hμ .plus s)
        (compactTrivialization S.borel P S.iwasawa .plus s φ)).val g).val t)
      KPContinuation.spectralDomain := by
  have he (s : ℂ) :
      ((transportToSections (LocalField F q) S.borel P S.iwasawa .plus s
        (actualCanonicalContinued F q ζ hζ S P μ hμ .plus s)
        (compactTrivialization S.borel P S.iwasawa .plus s φ)).val g).val t =
      inducingScalar S.borel (-s) (S.iwasawa.borelPart g) *
        ((actualCanonicalContinued F q ζ hζ S P μ hμ .plus s φ).val
          (S.iwasawa.compactPart g)).val
            (t * S.borel.weyl (S.borel.retract (S.iwasawa.borelPart g))) := by
    unfold transportToSections
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change ((compactTrivialization S.borel P S.iwasawa .minus (-s)
      (actualCanonicalContinued F q ζ hζ S P μ hμ .plus s
        ((compactTrivialization S.borel P S.iwasawa .plus s).symm
          (compactTrivialization S.borel P S.iwasawa .plus s φ)))).val g).val t = _
    rw [LinearEquiv.symm_apply_apply]
    exact section_coordinate_formula F ζ hζ q S P .plus s _ g t
  simp_rw [he]
  have hc := ActualLocalProduct.finite_coordinate_analytic F ζ hζ q S P μ hμ φ
    (S.iwasawa.compactPart g)
    (t * S.borel.weyl (S.borel.retract (S.iwasawa.borelPart g)))
  have hd := target_scalar_diff F ζ hζ q S .plus (S.iwasawa.borelPart g)
  intro s hs
  exact (hd.analyticAt s).mul (hc s hs)

variable (P₀ : KPGlobalTorusFiniteStages.CompatibleModelData F ζ hζ)
variable (C₀ : KPGlobalTorusFiniteStages.LocalFiberData F ζ hζ P₀)
variable (E : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hE : C₀.exceptional ⊆ E)
variable (φfin : ∀ q : E, compactPicture (C₀.canonical q.val).borel (C₀.polarization q.val)
  (C₀.canonical q.val).iwasawa .plus)
variable (gfin : ∀ q : E, ActualCover F ζ hζ q.val)
variable (t : KPGlobalTorusFunctionData.E F ζ hζ)

variable (φarch : {w : NumberField.InfinitePlace F // w.IsComplex} →
  KPComplexIntertwinerParameterMajorant.CompactPicture)
variable (garch : {w : NumberField.InfinitePlace F // w.IsComplex} → KPCplxCharacterHaar.ComplexGL2)

end DedekindZetaZeroFree.KPGlobalResidualKernel.IntertwinerRegularization.FactorizationSources.NormalizedCoordinateAnalyticity.ActualOutputAnalytic

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.SignedWeylCellSections
section







noncomputable section
open scoped NumberField Classical BigOperators
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.LocalSignedChamber
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalExceptionalConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
set_option backward.isDefEq.respectTransparency false
open _root_.DedekindZetaZeroFree.KPStandardLocalRootLifts renaming B_one_left → B_one_left

theorem signedW_eq_diagonal_unsigned :
    KPStandardLocalRootLifts.signedW F ζ hζ (Sum.inr q) =
      KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) *
        KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q) := by
  have he : KubotaRankTwo.d (LocalField F q) (-1) 1 *
      KPStandardLocalRootLifts.weylSwap (LocalField F q) = KubotaRankTwo.w (LocalField F q) := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.d, KubotaRankTwo.w,
      KPStandardLocalRootLifts.weylSwap, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [KPStandardLocalRootLifts.signedW, KPStandardLocalRootLifts.A,
    KPStandardLocalRootLifts.W, KPLocalCover.sectionMap_mul, he]
  have hs : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (KubotaRankTwo.d (LocalField F q) (-1) 1)
      (KPStandardLocalRootLifts.weylSwap (LocalField F q)) = 1 := by
    simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau,
      KubotaRankTwo.X, KubotaRankTwo.x, KubotaRankTwo.d,
      KPStandardLocalRootLifts.weylSwap, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [KubotaRankTwo.det, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two,
      B_one_left]
    change KPHilbert.B3 F ζ hζ (Sum.inr q) (-1) (-1) ^ 2 = 1
    rw [KubotaDefectSymbolAlgebra.neg_one_left _ _ _
      (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1
      (fun a b => by
        apply Subtype.ext
        exact (KPHilbert.B3 F ζ hζ (Sum.inr q) a b).property) (-1)]
    simp
  rw [hs, map_one, one_mul]

private theorem localAbs_neg_one : localAbs (LocalField F q) (-1) = 1 := by
  have hm := localAbs_mul (LocalField F q) (-1) (-1)
  have hp := localAbs_pos (LocalField F q) (-1)
  simp only [neg_mul_neg, one_mul, localAbs_one] at hm
  nlinarith

theorem cube_diagonal_trivial (S : CanonicalFiniteInducingData F ζ hζ q)
    (P : Polarization S.heisenberg) (s : ℂ) (v : InducedModule P) :
    inducingAction S.borel P .plus s (S.borel.torus (S.borel.cubeLift (-1))) v = v := by
  change (inducingScalar S.borel s (S.borel.torus (S.borel.cubeLift (-1)))) •
    (borelAction S.borel P .plus (S.borel.torus (S.borel.cubeLift (-1)))) v = v
  have hpow : (-1 : (LocalField F q)ˣ)^3 = -1 := by norm_num
  have hn : ∀ s : ℂ, normPower (LocalField F q) ((-1 : (LocalField F q)ˣ)^3) s = 1 := by
    intro s
    rw [hpow]
    simp [normPower, localAbs_neg_one F q]
  simp only [inducingScalar, deltaHalf, S.borel.retract_torus, S.borel.cube_coordinate]
  rw [hn, hn, one_mul, one_smul]
  simp only [borelAction, MonoidHom.comp_apply, S.borel.retract_torus]
  change (tau P) ((S.borel.cubeLift (-1) : S.heisenberg.C) : actualTorus F ζ hζ q) v = v
  rw [tau_hasCentralCharacter S.heisenberg P]
  change (S.heisenberg.ω (S.borel.cubeLift (-1)) : ℂ) • v = v
  rw [S.borel.exceptional_cube, hn, one_smul]

theorem section_unsigned_eq_signed (S : CanonicalFiniteInducingData F ζ hζ q)
    (P : Polarization S.heisenberg) (s : ℂ) (f : sectionSpace S.borel P .plus s)
    (g : ActualCover F ζ hζ q) :
    f.val (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * g) =
      f.val (S.borel.liftedW⁻¹ * g) := by
  have hw : S.borel.liftedW⁻¹ = KPPGLLocalCover.signedW F ζ hζ (Sum.inr q) := by
    rw [KPForwardHomRepair.canonicalSignedWeyl_eq F ζ hζ q S P,
      KPRankOneShellRepair.actualSignedWeyl_inv]
    exact congrArg (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q))
      (KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed F ζ hζ q)
  have hd : (S.borel.torus (S.borel.cubeLift (-1)) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1) := by
    rw [S.torus_full, S.cube_actual]
    congr 1
    norm_num
  have hws : KPPGLLocalCover.signedW F ζ hζ (Sum.inr q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (-1) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) := by
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) _ = _
    rw [signedW_eq_diagonal_unsigned, map_mul]
    rfl
  rw [hw, hws, ← hd, mul_assoc]
  exact (f.property.1 _ _).trans (cube_diagonal_trivial F ζ hζ q S P s _ ) |>.symm
end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.LocalSignedChamber

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ChamberIntegrals.FiniteIwasawaDisplacement
section






noncomputable section
open scoped NumberField Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.FiniteDisplacement
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalExceptionalConstruction

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem compact_extension_displacement
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (φ : compactPicture S.borel P S.iwasawa .plus) (s : ℂ)
    (g : ActualCover F ζ hζ q) :
    (compactTrivialization S.borel P S.iwasawa .plus s φ).val g =
      normPower (LocalField F q) (S.borel.coordinate
        (S.borel.retract (S.iwasawa.borelPart g))) s •
        (compactTrivialization S.borel P S.iwasawa .plus 0 φ).val g := by
  change (inducingScalar S.borel s (S.iwasawa.borelPart g)) •
      (borelAction S.borel P .plus (S.iwasawa.borelPart g)) (φ.val (S.iwasawa.compactPart g)) = _
  change _ = normPower (LocalField F q) _ s •
    ((inducingScalar S.borel 0 (S.iwasawa.borelPart g)) •
      (borelAction S.borel P .plus (S.iwasawa.borelPart g)) (φ.val (S.iwasawa.compactPart g)))
  simp only [inducingScalar, normPower, zero_mul, Complex.exp_zero, mul_one, smul_smul]
  rw [mul_comm]

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.FiniteDisplacement

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.CompactModels.ExponentialPolynomialCorrection
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField ValuativeRel
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.LocalCompactChange
open KPLocalPrincipalSeries KPLocalExceptionalConstruction
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
variable (S : CanonicalFiniteInducingData F ζ hζ q)

def forwardAbs (J : IwasawaData S.borel) (g : ActualCover F ζ hζ q) : ℝ :=
  localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract (J.borelPart g)))

theorem forwardAbs_pos (J : IwasawaData S.borel) (g : ActualCover F ζ hζ q) :
    0 < forwardAbs F ζ hζ q S J g := localAbs_pos _ _

theorem forwardAbs_factorization (J : IwasawaData S.borel)
    (b : S.borel.B) (k : J.compact.toOpenSubgroup) :
    forwardAbs F ζ hζ q S J ((b : ActualCover F ζ hζ q) * k.val) =
      localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) := by
  let g : ActualCover F ζ hζ q := (b : ActualCover F ζ hζ q) * k.val
  let d : S.borel.B := (J.borelPart g)⁻¹ * b
  have hd : (d : ActualCover F ζ hζ q) = (J.compactPart g).val * k.val⁻¹ := by
    have hg := J.decomposition g
    change (J.borelPart g).val⁻¹ * b.val = _
    apply (mul_right_cancel_iff).mp
    change (J.borelPart g).val⁻¹ * b.val * k.val =
      ((J.compactPart g).val * k.val⁻¹) * k.val
    rw [mul_assoc, show b.val * k.val = g from rfl]
    calc
      (J.borelPart g).val⁻¹ * g =
          (J.borelPart g).val⁻¹ * ((J.borelPart g).val * (J.compactPart g).val) :=
        congrArg (fun z => (J.borelPart g).val⁻¹ * z) hg
      _ = ((J.compactPart g).val * k.val⁻¹) * k.val := by simp
  have hmem : (d : ActualCover F ζ hζ q) ∈ J.compact.toOpenSubgroup := by
    rw [hd]
    exact J.compact.toOpenSubgroup.mul_mem (J.compactPart g).property
      (J.compact.toOpenSubgroup.inv_mem k.property)
  have hnorm := J.intersection_norm d hmem
  have hb : b = J.borelPart g * d := by simp [d]
  change forwardAbs F ζ hζ q S J g = _
  conv_rhs => rw [hb, map_mul, map_mul, localAbs_mul, hnorm, mul_one]
  rfl

theorem forwardAbs_compact (J : IwasawaData S.borel) (k : J.compact.toOpenSubgroup) :
    forwardAbs F ζ hζ q S J k.val = 1 := by
  simp [forwardAbs, J.borelPart_compact, localAbs_one]

theorem forwardAbs_mul_compact (J : IwasawaData S.borel)
    (g : ActualCover F ζ hζ q) (k : J.compact.toOpenSubgroup) :
    forwardAbs F ζ hζ q S J (g * k.val) = forwardAbs F ζ hζ q S J g := by
  have hg : g * k.val = (J.borelPart g).val * (J.compactPart g * k).val := by
    conv_lhs => rw [J.decomposition g]
    exact mul_assoc _ _ _
  rw [hg]
  exact forwardAbs_factorization F ζ hζ q S J (J.borelPart g) (J.compactPart g * k)

theorem forwardAbs_borel_mul (J : IwasawaData S.borel)
    (b : S.borel.B) (g : ActualCover F ζ hζ q) :
    forwardAbs F ζ hζ q S J (b.val * g) =
      localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) *
        forwardAbs F ζ hζ q S J g := by
  have hg : b.val * g = (b * J.borelPart g).val * (J.compactPart g).val := by
    conv_lhs => rw [J.decomposition g]
    exact (mul_assoc _ _ _).symm
  rw [hg, forwardAbs_factorization, map_mul, map_mul, localAbs_mul]
  rfl

theorem forwardAbs_locallyConstant (J : IwasawaData S.borel) :
    IsLocallyConstant (forwardAbs F ζ hζ q S J) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro g
  let U : Set (ActualCover F ζ hζ q) :=
    (fun x => g⁻¹ * x) ⁻¹' (J.compact.toOpenSubgroup : Set (ActualCover F ζ hζ q))
  refine ⟨U, J.compact.toOpenSubgroup.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · change g⁻¹ * g ∈ J.compact.toOpenSubgroup
    simpa using J.compact.toOpenSubgroup.one_mem
  · intro x hx
    let k : J.compact.toOpenSubgroup := ⟨g⁻¹ * x, hx⟩
    have hxg : x = g * k.val := by simp [k]
    rw [hxg]
    exact forwardAbs_mul_compact F ζ hζ q S J g k

def logCorrection (J J' : IwasawaData S.borel) (g : ActualCover F ζ hζ q) : ℝ :=
  Real.log (forwardAbs F ζ hζ q S J' g) - Real.log (forwardAbs F ζ hζ q S J g)

theorem logCorrection_locallyConstant (J J' : IwasawaData S.borel) :
    IsLocallyConstant (logCorrection F ζ hζ q S J J') := by
  exact ((forwardAbs_locallyConstant F ζ hζ q S J').comp Real.log).sub
    ((forwardAbs_locallyConstant F ζ hζ q S J).comp Real.log)

theorem logCorrection_compact_range_finite (J J' : IwasawaData S.borel) :
    (Set.range (fun k : J.compact.toOpenSubgroup =>
      logCorrection F ζ hζ q S J J' k.val)).Finite := by
  letI : CompactSpace J.compact.toOpenSubgroup :=
    isCompact_iff_compactSpace.mp J.compact.isCompact
  exact ((logCorrection_locallyConstant F ζ hζ q S J J').comp_continuous
    continuous_subtype_val).range_finite

theorem logCorrection_borel_mul (J J' : IwasawaData S.borel)
    (b : S.borel.B) (g : ActualCover F ζ hζ q) :
    logCorrection F ζ hζ q S J J' (b.val * g) =
      logCorrection F ζ hζ q S J J' g := by
  unfold logCorrection
  rw [forwardAbs_borel_mul, forwardAbs_borel_mul,
    Real.log_mul (localAbs_pos _ _).ne' (forwardAbs_pos F ζ hζ q S J' g).ne',
    Real.log_mul (localAbs_pos _ _).ne' (forwardAbs_pos F ζ hζ q S J g).ne']
  ring

theorem logCorrection_mul_common_compact (J J' : IwasawaData S.borel)
    (g : ActualCover F ζ hζ q) (k : J.compact.toOpenSubgroup)
    (hk : k.val ∈ J'.compact.toOpenSubgroup) :
    logCorrection F ζ hζ q S J J' (g * k.val) =
      logCorrection F ζ hζ q S J J' g := by
  unfold logCorrection
  rw [forwardAbs_mul_compact F ζ hζ q S J g k,
    forwardAbs_mul_compact F ζ hζ q S J' g ⟨k.val,hk⟩]

open KPLocalStoneVonNeumann

def correctedCompact (J J' : IwasawaData S.borel)
    (P : Polarization S.heisenberg) (s : ℂ) :
    compactPicture S.borel P J .plus →ₗ[ℂ] compactPicture S.borel P J .plus where
  toFun φ := ⟨fun k => Complex.exp (s * (logCorrection F ζ hζ q S J J' k.val : ℂ)) • φ.val k, by
    constructor
    · intro b k k' hk
      have he : logCorrection F ζ hζ q S J J' k'.val =
          logCorrection F ζ hζ q S J J' k.val := by
        rw [hk]
        exact logCorrection_borel_mul F ζ hζ q S J J' b k.val
      change Complex.exp (s * (logCorrection F ζ hζ q S J J' k'.val : ℂ)) • φ.val k' =
        inducingAction S.borel P .plus 0 b
          (Complex.exp (s * (logCorrection F ζ hζ q S J J' k.val : ℂ)) • φ.val k)
      rw [he, φ.property.1 b k k' hk, map_smul]
    · obtain ⟨U,hU⟩ := φ.property.2
      let V := J'.compact.toOpenSubgroup.comap J.compact.toOpenSubgroup.subtype
        continuous_subtype_val
      refine ⟨U ⊓ V, ?_⟩
      intro k hk
      apply funext
      intro x
      have hφ := congrFun (hU k hk.1) x
      change φ.val (x * k) = φ.val x at hφ
      change Complex.exp (s * (logCorrection F ζ hζ q S J J' (x * k).val : ℂ)) • φ.val (x * k) = _
      rw [hφ]
      change Complex.exp (s * (logCorrection F ζ hζ q S J J' (x.val * k.val) : ℂ)) • φ.val x = _
      rw [logCorrection_mul_common_compact F ζ hζ q S J J' x.val k hk.2]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext k
    exact smul_add _ _ _
  map_smul' c φ := by
    apply Subtype.ext
    funext k
    change Complex.exp (s * (logCorrection F ζ hζ q S J J' k.val : ℂ)) • (c • φ.val k) =
      c • (Complex.exp (s * (logCorrection F ζ hζ q S J J' k.val : ℂ)) • φ.val k)
    exact smul_comm _ _ _

@[simp] theorem correctedCompact_zero (J J' : IwasawaData S.borel)
    (P : Polarization S.heisenberg) (φ : compactPicture S.borel P J .plus) :
    correctedCompact F ζ hζ q S J J' P 0 φ = φ := by
  apply Subtype.ext
  funext k
  simp [correctedCompact]

theorem correctedCompact_displacement (J J' : IwasawaData S.borel)
    (P : Polarization S.heisenberg) (φ : compactPicture S.borel P J .plus)
    (s : ℂ) (g : ActualCover F ζ hζ q) :
    (compactTrivialization S.borel P J .plus s
      (correctedCompact F ζ hζ q S J J' P s φ)).val g =
      Complex.exp (s * (Real.log (forwardAbs F ζ hζ q S J' g) : ℂ)) •
        (compactTrivialization S.borel P J .plus 0 φ).val g := by
  have hcorr : logCorrection F ζ hζ q S J J' g =
      logCorrection F ζ hζ q S J J' (J.compactPart g).val := by
    conv_lhs => rw [J.decomposition g]
    exact logCorrection_borel_mul F ζ hζ q S J J' (J.borelPart g) (J.compactPart g).val
  change inducingAction S.borel P .plus s (J.borelPart g)
    (Complex.exp (s * (logCorrection F ζ hζ q S J J' (J.compactPart g).val : ℂ)) • φ.val (J.compactPart g)) = _
  rw [map_smul, ← hcorr]
  change _ = Complex.exp (s * (Real.log (forwardAbs F ζ hζ q S J' g) : ℂ)) •
    (inducingAction S.borel P .plus 0 (J.borelPart g) (φ.val (J.compactPart g)))
  change Complex.exp (s * (logCorrection F ζ hζ q S J J' g : ℂ)) •
      ((inducingScalar S.borel s (J.borelPart g)) •
        borelAction S.borel P .plus (J.borelPart g) (φ.val (J.compactPart g))) =
    Complex.exp (s * (Real.log (forwardAbs F ζ hζ q S J' g) : ℂ)) •
      ((inducingScalar S.borel 0 (J.borelPart g)) •
        borelAction S.borel P .plus (J.borelPart g) (φ.val (J.compactPart g)))
  simp only [inducingScalar, normPower, zero_mul, Complex.exp_zero, mul_one, smul_smul]
  congr 1
  unfold logCorrection forwardAbs
  push_cast
  rw [mul_sub, Complex.exp_sub]
  have hn : Complex.exp (s * (Real.log (localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (J.borelPart g)))) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp

def correctionComponent (J J' : IwasawaData S.borel)
    (P : Polarization S.heisenberg) (r : ℝ) :
    compactPicture S.borel P J .plus →ₗ[ℂ] compactPicture S.borel P J .plus where
  toFun φ := ⟨fun k => if logCorrection F ζ hζ q S J J' k.val = r then φ.val k else 0, by
    constructor
    · intro b k k' hk
      change (if logCorrection F ζ hζ q S J J' k'.val = r then φ.val k' else 0) =
        inducingAction S.borel P .plus 0 b
          (if logCorrection F ζ hζ q S J J' k.val = r then φ.val k else 0)
      have he : logCorrection F ζ hζ q S J J' k'.val =
          logCorrection F ζ hζ q S J J' k.val := by
        rw [hk]
        exact logCorrection_borel_mul F ζ hζ q S J J' b k.val
      rw [he]
      split_ifs <;> simp [φ.property.1 b k k' hk]
    · obtain ⟨U,hU⟩ := φ.property.2
      let V := J'.compact.toOpenSubgroup.comap J.compact.toOpenSubgroup.subtype continuous_subtype_val
      refine ⟨U ⊓ V, ?_⟩
      intro k hk
      funext x
      have hφ := congrFun (hU k hk.1) x
      change φ.val (x * k) = φ.val x at hφ
      change (if logCorrection F ζ hζ q S J J' (x.val * k.val) = r then φ.val (x * k) else 0) =
        (if logCorrection F ζ hζ q S J J' x.val = r then φ.val x else 0)
      rw [hφ, logCorrection_mul_common_compact F ζ hζ q S J J' x.val k hk.2]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext k
    change (if _ then φ.val k + ψ.val k else 0) = _
    split_ifs with h <;> simp [h]
  map_smul' c φ := by
    apply Subtype.ext
    funext k
    change (if _ then c • φ.val k else 0) = _
    split_ifs with h <;> simp [h]

def correctionSpectrum (J J' : IwasawaData S.borel) : Finset ℝ :=
  (logCorrection_compact_range_finite F ζ hζ q S J J').toFinset

theorem correctedCompact_expansion (J J' : IwasawaData S.borel)
    (P : Polarization S.heisenberg) (φ : compactPicture S.borel P J .plus) (s : ℂ) :
    correctedCompact F ζ hζ q S J J' P s φ =
      ∑ r ∈ correctionSpectrum F ζ hζ q S J J', Complex.exp (s * (r : ℂ)) •
        correctionComponent F ζ hζ q S J J' P r φ := by
  apply Subtype.ext
  funext k
  change Complex.exp (s * (logCorrection F ζ hζ q S J J' k.val : ℂ)) • φ.val k = _
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    correctionComponent, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single (logCorrection F ζ hζ q S J J' k.val)]
  · simp
  · intro r hr hne
    rw [if_neg (Ne.symm hne), smul_zero]
  · intro h
    exact False.elim (h ((Set.Finite.mem_toFinset _).mpr ⟨k,rfl⟩))

end DedekindZetaZeroFree.KPGlobalResidualConstruction.StandardIntertwinerProducers.NonzeroResidue.LocalCompactChange

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Exceptional.EntireCoreCoordinates
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalParameterStage
open KPLiteralRaw
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming canonicalCutCore → canonicalCutCore
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer renaming reweight_expansion_in_canonical_core → reweight_expansion_in_canonical_core

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 abbrev Core := KPMsRationalCompactCrossPairing.Vplus F ζ hζ
  (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ)

 local instance sourceAddCommGroup :
    AddCommGroup (KPMsRationalCompactCrossPairing.Source F ζ hζ 0) :=
  Submodule.addCommGroup _
 local instance coreAddCommGroup : AddCommGroup (Core F ζ hζ) :=
  Submodule.addCommGroup _

 abbrev stage (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    Submodule ℂ (Core F ζ hζ) :=
  Submodule.span ℂ (Set.range (fun a : C => canonicalCutCore F ζ hζ K hK a.val f))

 instance stageAddCommGroup (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    AddCommGroup (stage F ζ hζ K hK f C) :=
  Submodule.addCommGroup (stage F ζ hζ K hK f C)

 instance stageFiniteDimensional (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    FiniteDimensional ℂ (stage F ζ hζ K hK f C) :=
  Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))

 instance stageFree (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    Module.Free ℂ (stage F ζ hζ K hK f C) :=
  Module.Free.of_divisionRing ℂ (stage F ζ hζ K hK f C)

 abbrev Coordinates (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :=
  Fin (Module.finrank ℂ (stage F ζ hζ K hK f C)) → ℂ

 def coordinates (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    stage F ζ hζ K hK f C ≃ₗ[ℂ] Coordinates F ζ hζ K hK f C :=
  (Module.finBasis ℂ (stage F ζ hζ K hK f C)).equivFun

 def inclusion (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    Coordinates F ζ hζ K hK f C →ₗ[ℂ] Core F ζ hζ :=
  (stage F ζ hζ K hK f C).subtype.comp (coordinates F ζ hζ K hK f C).symm.toLinearMap

private theorem inclusion_injective (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    Function.Injective (inclusion F ζ hζ K hK f C) :=
  (stage F ζ hζ K hK f C).subtype_injective.comp (coordinates F ζ hζ K hK f C).symm.injective

 def coefficient (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) (a : C) :
    stage F ζ hζ K hK f C :=
  ⟨canonicalCutCore F ζ hζ K hK a.val f, Submodule.subset_span ⟨a, rfl⟩⟩

 def family (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ)
    (s : ℂ) : Coordinates F ζ hζ K hK f C :=
  ∑ a : C, Complex.exp (s * (a.val : ℂ)) •
    coordinates F ζ hζ K hK f C (coefficient F ζ hζ K hK f C a)

private theorem family_entire (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) :
    Differentiable ℂ (family F ζ hζ K hK f C) := by
  classical
  have hd := Differentiable.sum (u := (Finset.univ : Finset C))
    (A := fun a s => Complex.exp (s * (a.val : ℂ)) •
      coordinates F ζ hζ K hK f C (coefficient F ζ hζ K hK f C a))
    (fun a _ => (Complex.differentiable_exp.comp
      (differentiable_id.mul_const (a.val : ℂ))).smul (differentiable_const (𝕜 := ℂ) _))
  convert hd using 1
  funext s
  change (∑ a : C, Complex.exp (s * (a.val : ℂ)) •
    coordinates F ζ hζ K hK f C (coefficient F ζ hζ K hK f C a)) = _
  simp only [Finset.sum_apply]

private theorem inclusion_family_formula (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ) (s : ℂ) :
    inclusion F ζ hζ K hK f C (family F ζ hζ K hK f C s) =
      ∑ a : C, Complex.exp (s * (a.val : ℂ)) • canonicalCutCore F ζ hζ K hK a.val f := by
  simp [family, inclusion, coefficient]

private theorem literal_parameter_stage (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ C : Finset ℝ, ∀ (s : ℂ) (g : G F ζ hζ),
      KPContFlatStageJetHolomorphy.parameterSection F ζ hζ
        (inclusion F ζ hζ K hK f C) 0 s (family F ζ hζ K hK f C s) g = f.val s g := by
  obtain ⟨C, hC⟩ := reweight_expansion_in_canonical_core F ζ hζ K hK f
  refine ⟨C, ?_⟩
  intro s g
  have he : (inclusion F ζ hζ K hK f C (family F ζ hζ K hK f C s)).val.val g =
      ∑ a ∈ C, Complex.exp (s * (a : ℂ)) * (canonicalCutCore F ζ hζ K hK a f).val.val g := by
    rw [inclusion_family_formula]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_coe_sort C (fun a : ℝ => Complex.exp (s * (a : ℂ)) *
      (canonicalCutCore F ζ hζ K hK a f).val.val g)
  simp only [KPContFlatStageJetHolomorphy.parameterSection, pow_zero, one_mul,
    KPContFlatStageJetHolomorphy.L, KPContFlatSourceRecipe.flatR_formula]
  rw [he, ← hC s g]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

private theorem inclusion_smooth (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) (C : Finset ℝ)
    (v : Coordinates F ζ hζ K hK f C) :
    (inclusion F ζ hζ K hK f C v).val ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
  have h := (inclusion F ζ hζ K hK f C v).property
  change (inclusion F ζ hζ K hK f C v).val ∈
    KPGlobalEisensteinData.hcHeckeCore _ _ _ at h
  apply (show KPGlobalEisensteinData.hcHeckeCore _ _ _ ≤
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) from ?_) h
  unfold KPGlobalEisensteinData.hcHeckeCore
  exact iSup_le fun _ => iSup_le fun _ => inf_le_left.trans inf_le_left

 theorem literal_entire_coordinate_stage (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (ι : (Fin n → ℂ) →ₗ[ℂ] Core F ζ hζ) (p : ℂ → (Fin n → ℂ)),
      Function.Injective ι ∧ Differentiable ℂ p ∧
      (∀ v, (ι v).val ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)) ∧
      ∀ s g, KPContFlatStageJetHolomorphy.parameterSection F ζ hζ ι 0 s (p s) g =
        f.val s g := by
  obtain ⟨C, hC⟩ := literal_parameter_stage F ζ hζ K hK f
  exact ⟨Module.finrank ℂ (stage F ζ hζ K hK f C), inclusion F ζ hζ K hK f C,
    family F ζ hζ K hK f C, inclusion_injective F ζ hζ K hK f C,
    family_entire F ζ hζ K hK f C, inclusion_smooth F ζ hζ K hK f C, hC⟩

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalParameterStage

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Exceptional.FiniteDimensionalCoreBounds
section






noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalStageBounds
open KPLiteralRaw
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalParameterStage renaming literal_entire_coordinate_stage → literal_entire_coordinate_stage

 def compactSup {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ K V} (T U : KPGlobalEisensteinData.CompactTypeStage ρ) :
    KPGlobalEisensteinData.CompactTypeStage ρ where
  space := T.space ⊔ U.space
  finiteDimensional := by
    letI := T.finiteDimensional
    letI := U.finiteDimensional
    infer_instance
  invariant := by
    intro k v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.add_mem_sup (T.invariant k x hx) (U.invariant k y hy)

 def compactBot {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) : KPGlobalEisensteinData.CompactTypeStage ρ where
  space := ⊥
  finiteDimensional := inferInstance
  invariant := by
    intro k v hv
    simp only [Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]

private theorem core_mem_compact_type {K Gfin V : Type*} [Group K] [Group Gfin]
    [TopologicalSpace Gfin] [AddCommGroup V] [Module ℂ V]
    (ρK : Representation ℂ K V) (ρfin : Representation ℂ Gfin V)
    (smooth : Submodule ℂ V) {v : V}
    (hv : v ∈ KPGlobalEisensteinData.hcHeckeCore ρK ρfin smooth) :
    ∃ T : KPGlobalEisensteinData.CompactTypeStage ρK, v ∈ T.space := by
  unfold KPGlobalEisensteinData.hcHeckeCore at hv
  apply Submodule.iSup_induction
    (motive := fun v => ∃ T : KPGlobalEisensteinData.CompactTypeStage ρK,
      v ∈ T.space) _ hv
  · intro U v hv
    apply Submodule.iSup_induction
      (motive := fun v => ∃ T : KPGlobalEisensteinData.CompactTypeStage ρK,
        v ∈ T.space) _ hv
    · intro T v hv
      exact ⟨T, hv.2⟩
    · exact ⟨compactBot ρK, Submodule.zero_mem _⟩
    · intro x y hx hy
      obtain ⟨T, hT⟩ := hx
      obtain ⟨U, hU⟩ := hy
      exact ⟨compactSup T U, Submodule.add_mem_sup hT hU⟩
  · exact ⟨compactBot ρK, Submodule.zero_mem _⟩
  · intro x y hx hy
    obtain ⟨T, hT⟩ := hx
    obtain ⟨U, hU⟩ := hy
    exact ⟨compactSup T U, Submodule.add_mem_sup hT hU⟩

private theorem finite_image_compact_type {K Gfin V S : Type*}
    [Group K] [Group Gfin] [TopologicalSpace Gfin] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    (ρK : Representation ℂ K V) (ρfin : Representation ℂ Gfin V)
    (smooth : Submodule ℂ V)
    (ι : S →ₗ[ℂ] KPGlobalEisensteinData.hcHeckeCore ρK ρfin smooth) :
    ∃ T : KPGlobalEisensteinData.CompactTypeStage ρK,
      ∀ v, (ι v).val ∈ T.space := by
  let e := Module.finBasis ℂ S
  have hfinite (A : Finset (Fin (Module.finrank ℂ S))) :
      ∃ T : KPGlobalEisensteinData.CompactTypeStage ρK,
        ∀ i ∈ A, (ι (e i)).val ∈ T.space := by
    induction A using Finset.induction_on with
    | empty => exact ⟨compactBot ρK, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨T, hT⟩ := core_mem_compact_type ρK ρfin smooth (ι (e i)).property
      obtain ⟨U, hU⟩ := ih
      refine ⟨compactSup T U, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (show T.space ≤ (compactSup T U).space from le_sup_left) hT
      · exact (show U.space ≤ (compactSup T U).space from le_sup_right) (hU j hj)
  obtain ⟨T, hT⟩ := hfinite Finset.univ
  refine ⟨T, ?_⟩
  intro v
  rw [← e.sum_repr v]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  exact T.space.sum_mem fun i hi => T.space.smul_mem _ (hT i hi)

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
 abbrev D := KPContFlatFullProductIwasawa.iwasawaData F ζ hζ
 abbrev Core := KPMsRationalCompactCrossPairing.Vplus F ζ hζ (D F ζ hζ)
 abbrev compactAction :=
  (KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp (D F ζ hζ).K.subtype

private theorem canonical_stage_bounds {S : Type*}
    [NormedAddCommGroup S] [NormedSpace ℂ S] [FiniteDimensional ℂ S]
    (ι : S →ₗ[ℂ] Core F ζ hζ)
    (hSmooth : ∀ v, (ι v).val ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)) :
    ∃ (T : KPGlobalEisensteinData.CompactTypeStage (compactAction F ζ hζ))
      (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ),
      (∀ v, (ι v).val ∈ T.space) ∧
      ∀ s v g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
        KPContFlatStageJetHolomorphy.L F ζ hζ ι s v (g * j.val) =
          KPContFlatStageJetHolomorphy.L F ζ hζ ι s v g := by
  obtain ⟨T, hT⟩ := finite_image_compact_type (compactAction F ζ hζ)
    ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp
      (KPGlobalTorusFunctionData.finitePart F ζ hζ).subtype)
    (KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
      (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)) ι
  obtain ⟨J, hJ⟩ := KPContFlatStageJetHolomorphy.stage_uniform_right_level F ζ hζ ι hSmooth
  exact ⟨T, J, hT, hJ⟩

 theorem literal_bounded_entire_stage (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (ι : (Fin n → ℂ) →ₗ[ℂ] Core F ζ hζ) (p : ℂ → (Fin n → ℂ))
      (T : KPGlobalEisensteinData.CompactTypeStage (compactAction F ζ hζ))
      (J : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ),
      Function.Injective ι ∧ Differentiable ℂ p ∧
      (∀ v, (ι v).val ∈ KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)) ∧
      (∀ v, (ι v).val ∈ T.space) ∧
      (∀ s v g (j : KPGlobalTorusFunctionData.globalLevel F ζ hζ J),
        KPContFlatStageJetHolomorphy.L F ζ hζ ι s v (g * j.val) =
          KPContFlatStageJetHolomorphy.L F ζ hζ ι s v g) ∧
      ∀ s g, KPContFlatStageJetHolomorphy.L F ζ hζ ι s (p s) g = f.val s g := by
  obtain ⟨n, ι, p, hι, hp, hSmooth, hpin⟩ :=
    literal_entire_coordinate_stage F ζ hζ K hK f
  obtain ⟨T, J, hT, hJ⟩ := canonical_stage_bounds F ζ hζ ι hSmooth
  refine ⟨n, ι, p, T, J, hι, hp, hSmooth, hT, hJ, ?_⟩
  intro s g
  simpa only [KPContFlatStageJetHolomorphy.parameterSection, pow_zero, one_mul]
    using hpin s g

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalStageBounds

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.Exceptional.FiniteWordReconstruction
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalStageRaising
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalStageBounds renaming literal_bounded_entire_stage → literal_bounded_entire_stage
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem literal_finite_word_reconstruction
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (m : Fin n → ℕ)
      (v : ∀ i, Fin (m i) → KPContActualSphericalFlatStage.Stage F ζ hζ (U i))
      (w : ∀ i, Fin (m i) → List (Fin
        (KPContActualSphericalRightFieldIdentification.groupDimension F)))
      (Q : ℂ → ℂ) (B : ∀ i, Fin (m i) → ℂ → ℂ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      (∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        ∀ s ∈ Metric.ball (0 : ℂ) r, Q s ≠ 0) ∧
      (∀ i j, AnalyticOnNhd ℂ (B i j) KPContinuation.spectralDomain) ∧
      ∀ s ∈ KPContinuation.spectralDomain, ∀ g,
        Q s * f.val s g = ∑ i, ∑ j, B i j s *
          KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ (w i j)
            ((KPContFlatSourceRecipe.flatR F ζ hζ s (v i j).val).val) g := by
  obtain ⟨n, ι, p, T, J, hι, hp, hSmooth, hT, hJ, hpin⟩ :=
    literal_bounded_entire_stage F ζ hζ K hK f
  have hrec (i : Fin n) :=
    KPGlobalResidualConstruction.ActualRaisingGeometry.actual_cleared_spherical_derivative_reconstruction
      F ζ hζ (ι (Pi.single i 1))
  choose U m v w q b hq hq0 hb he using hrec
  let Q : ℂ → ℂ := fun s => ∏ i : Fin n, q i s
  let C : Fin n → ℂ → ℂ := fun i s => ∏ k ∈ Finset.univ.erase i, q k s
  let B : ∀ i, Fin (m i) → ℂ → ℂ := fun i j s => p s i * C i s * b i j s
  have hQ : AnalyticOnNhd ℂ Q KPContinuation.spectralDomain :=
    Finset.univ.analyticOnNhd_fun_prod (fun i _ => hq i)
  have hQ0 : Q 0 = 1 := by simp [Q, hq0]
  have hC (i : Fin n) : AnalyticOnNhd ℂ (C i) KPContinuation.spectralDomain :=
    (Finset.univ.erase i).analyticOnNhd_fun_prod (fun k _ => hq k)
  have hp' (i : Fin n) : AnalyticOnNhd ℂ (fun s => p s i)
      KPContinuation.spectralDomain := by
    intro s hs
    exact ((differentiable_apply i).comp hp).analyticAt s
  have hB (i : Fin n) (j : Fin (m i)) :
      AnalyticOnNhd ℂ (B i j) KPContinuation.spectralDomain :=
    ((hp' i).mul (hC i)).mul (hb i j)
  have hdisk : ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, Q s ≠ 0 := by
    have hz : (0 : ℂ) ∈ KPContinuation.spectralDomain := by
      norm_num [KPContinuation.spectralDomain]
    have hn : ∀ᶠ s in 𝓝 (0 : ℂ), Q s ≠ 0 :=
      (hQ 0 hz).continuousAt.eventually_ne (by rw [hQ0]; exact one_ne_zero)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (KPContinuation.spectralDomain_isOpen.mem_nhds hz) hn)
    exact ⟨r, hr, fun s hs => (hball hs).1, fun s hs => (hball hs).2⟩
  refine ⟨n, U, m, v, w, Q, B, hQ, hQ0, hdisk, hB, ?_⟩
  intro s hs g
  have hi : ι (p s) = ∑ i : Fin n, (p s i) • ι (Pi.single i 1) := by
    calc
      ι (p s) = ι (∑ i : Fin n, Pi.single i (p s i)) :=
        congrArg ι (LinearMap.sum_single_apply (fun _ : Fin n => ℂ) (p s)).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← map_smul]
        congr 1
        ext k
        by_cases hk : k = i <;> simp [hk]
  have hf : f.val s g = ∑ i : Fin n, p s i *
      (KPContFlatSourceRecipe.flatR F ζ hζ s (ι (Pi.single i 1))).val g := by
    rw [← hpin s g]
    change (KPContFlatSourceRecipe.flatR F ζ hζ s (ι (p s))).val g = _
    rw [hi]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hQP : Q s = C i s * q i s :=
    (Finset.prod_erase_mul Finset.univ (fun k => q k s) (Finset.mem_univ i)).symm
  calc
    Q s * (p s i * (KPContFlatSourceRecipe.flatR F ζ hζ s (ι (Pi.single i 1))).val g) =
        (p s i * C i s) *
          (q i s * (KPContFlatSourceRecipe.flatR F ζ hζ s (ι (Pi.single i 1))).val g) := by
            rw [hQP]; ring
    _ = (p s i * C i s) * ∑ j, b i j s *
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ (w i j)
          ((KPContFlatSourceRecipe.flatR F ζ hζ s (v i j).val).val) g := by
            rw [he i s hs g]
    _ = _ := by simp only [Finset.mul_sum, B, mul_assoc]

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalStageRaising

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.FiniteWordChamberReconstruction
section







noncomputable section
open scoped Classical NumberField Topology BigOperators
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber
open KPLiteralRaw KPContActualSphericalRightFieldIdentification
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.CanonicalStageRaising renaming literal_finite_word_reconstruction → literal_finite_word_reconstruction
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem lift_eq (c : KPChamberBruhatTwoCells.RationalQuotient F) :
    KPContActualChamberNormalSeries.lift F ζ hζ c = rationalLift F ζ hζ (Quotient.out c) := by
  unfold KPContActualChamberNormalSeries.lift KPContFlatRationalCosetCovariance.matrixRationalHom
  change KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
    (KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv F
      (Quotient.out c)) = _
  rw [KPGlobalResidualKernel.RawStageL2.Outgoing.ChamberQuotient.rationalEquiv_lift]
  exact (KPLiteralExceptionalResidue.rationalLift_eq_constructed F ζ hζ (Quotient.out c)).symm

 theorem word_zero (w : List (Fin (groupDimension F))) :
    actualRightWord F ζ hζ w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [actualRightWord, ih]
    funext g
    exact deriv_const _ _

 theorem spherical_word_chamber
    (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
    (v : KPContActualSphericalFlatStage.Stage F ζ hζ U)
    (w : List (Fin (groupDimension F))) (s : ℂ) (hs : (1 : ℝ) / 3 < s.re)
    (g : G F ζ hζ) :
    Summable (fun c : KPChamberBruhatTwoCells.RationalQuotient F =>
      actualRightWord F ζ hζ w ((KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val)
        (rationalLift F ζ hζ (Quotient.out c) * g)) ∧
    actualRightWord F ζ hζ w
      (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
        (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
          (rationalLift F ζ hζ (Quotient.out c) * h)) g =
      ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
        actualRightWord F ζ hζ w ((KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val)
          (rationalLift F ζ hζ (Quotient.out c) * g) := by
  letI : AddCommGroup (KPMsRationalCompactCrossPairing.Source F ζ hζ 0) := Submodule.addCommGroup _
  letI : AddCommGroup (KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) := Submodule.addCommGroup _
  letI : AddCommGroup (KPContActualSphericalFlatStage.Stage F ζ hζ U) := Submodule.addCommGroup _
  by_cases hv : v = 0
  · subst v
    have hz : (KPContFlatSourceRecipe.flatR F ζ hζ s
        (0 : KPContActualSphericalFlatStage.Stage F ζ hζ U).val).val = fun _ => 0 := by
      funext h
      simp
    rw [hz, word_zero]
    simp only [tsum_zero]
    rw [word_zero]
    exact ⟨summable_zero, rfl⟩
  · let ι : ℂ →ₗ[ℂ] KPContActualSphericalFlatStage.Stage F ζ hζ U :=
      LinearMap.toSpanSingleton ℂ _ v
    have hι : Function.Injective ι := by
      intro a b hab
      exact (smul_left_injective ℂ (m := v) hv) hab
    have hterm (c : KPChamberBruhatTwoCells.RationalQuotient F) :
        KPContActualChamberNormalSeries.term F ζ hζ U ι (fun _ => 1) c s =
          fun h => (KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val
            (rationalLift F ζ hζ (Quotient.out c) * h) := by
      funext h
      simp [KPContActualChamberNormalSeries.term, KPContActualSphericalFlatStage.L,
        KPContFlatCommonLevelKernel.L, ι, lift_eq]
    have hsum := KPGlobalResidualConstruction.ActualWordChamber.actualRightWord_summable
      F ζ hζ U ι (fun _ => 1) hι (differentiableOn_const _) w s hs g
    have he := KPGlobalResidualConstruction.ActualWordChamber.actualRightWord_eq_tsum
      F ζ hζ U ι (fun _ => 1) hι (differentiableOn_const _) w s hs g
    simp_rw [hterm, KPGlobalResidualConstruction.ActualWordChamber.actualRightWord_left_translate]
      at hsum
    refine ⟨hsum, ?_⟩
    unfold KPContActualChamberNormalSeries.E at he
    simp_rw [hterm, KPGlobalResidualConstruction.ActualWordChamber.actualRightWord_left_translate]
      at he
    exact he

 theorem literal_finite_word_chamber
    (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ (n : ℕ) (U : Fin n → KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (m : Fin n → ℕ)
      (v : ∀ i, Fin (m i) → KPContActualSphericalFlatStage.Stage F ζ hζ (U i))
      (w : ∀ i, Fin (m i) → List (Fin (groupDimension F)))
      (Q : ℂ → ℂ) (B : ∀ i, Fin (m i) → ℂ → ℂ),
      AnalyticOnNhd ℂ Q KPContinuation.spectralDomain ∧ Q 0 = 1 ∧
      (∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ KPContinuation.spectralDomain ∧
        ∀ s ∈ Metric.ball (0 : ℂ) r, Q s ≠ 0) ∧
      (∀ i j, AnalyticOnNhd ℂ (B i j) KPContinuation.spectralDomain) ∧
      (∀ s ∈ KPContinuation.spectralDomain, ∀ g,
        Q s * f.val s g = ∑ i, ∑ j, B i j s * actualRightWord F ζ hζ (w i j)
          ((KPContFlatSourceRecipe.flatR F ζ hζ s (v i j).val).val) g) ∧
      ∀ s, (1 : ℝ) / 3 < s.re → ∀ g,
        Q s * eisenstein F ζ hζ K f s g = ∑ i, ∑ j, B i j s *
          actualRightWord F ζ hζ (w i j)
            (fun h => ∑' c : KPChamberBruhatTwoCells.RationalQuotient F,
              (KPContFlatSourceRecipe.flatR F ζ hζ s (v i j).val).val
                (rationalLift F ζ hζ (Quotient.out c) * h)) g := by
  obtain ⟨n, U, m, v, w, Q, B, hQ, hQ0, hdisk, hB, hrec⟩ :=
    literal_finite_word_reconstruction F ζ hζ K hK f
  refine ⟨n, U, m, v, w, Q, B, hQ, hQ0, hdisk, hB, hrec, ?_⟩
  intro s hs g
  have hΩ : s ∈ KPContinuation.spectralDomain :=
    KPContinuation.convergenceHalfPlane_subset_spectralDomain hs
  have hsum (i : Fin n) (j : Fin (m i)) :=
    spherical_word_chamber F ζ hζ (U i) (v i j) (w i j) s hs g
  unfold eisenstein
  rw [← tsum_mul_left]
  simp_rw [hrec s hΩ]
  rw [Summable.tsum_finsetSum (fun i _ =>
    summable_sum (fun j _ => (hsum i j).1.mul_left (B i j s)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Summable.tsum_finsetSum (fun j _ => (hsum i j).1.mul_left (B i j s))]
  apply Finset.sum_congr rfl
  intro j _
  rw [tsum_mul_left, (hsum i j).2]

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.LiteralWordChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.RationalCovariance
section







noncomputable section
open scoped Classical NumberField NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.RationalCovariance
open KPGlobalTorusFiniteStages KPGlobalTorusPeriodizationInverse
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)

 theorem scalar_torus (r : KPGlobalCenterRationalCharacter.R F ζ hζ)
    (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    RawSource.scalarValue F ζ hζ P C (r.val.val*g) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2 : ℂ) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
      RawSource.scalarValue F ζ hζ P C g := by
  unfold RawSource.scalarValue
  rw [SourceTorusCovariance.quotient_torus, map_smul, unitaryPeriodization_intertwines]
  change (KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val *
    ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ)) *
    (unitaryPeriodization F ζ hζ P (RawSource.quotientValue F ζ hζ P C g)).val.val (1*r.val) = _
  rw [one_mul]
  let f := unitaryPeriodization F ζ hζ P (RawSource.quotientValue F ζ hζ P C g)
  have hc := f.val.property r 1
  change f.val.val (r.val*1) = (rationalUnitCharacter F ζ hζ r : ℂ)*f.val.val 1 at hc
  rw [mul_one] at hc
  rw [hc]
  have hr := KPGlobalCenterRationalCharacter.nu_positive F ζ hζ r.val
  have hn : ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ) ≠ 0 := by
    exact_mod_cast hr.ne'
  have hchar : (rationalUnitCharacter F ζ hζ r : ℂ) =
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) /
        ((KPGlobalCenterRationalCharacter.nu F ζ hζ r.val : ℝ≥0) : ℂ) := by
    change ((rationalUnitValue F ζ hζ r : ℂˣ) : ℂ) = _
    simp [rationalUnitValue, Units.val_div_eq_div_val,
      KPGlobalCenterRationalCharacter.positiveComplex]
  rw [hchar]
  have hd : KPGlobalTorusFunctionData.deltaHalf F ζ hζ r.val =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2 : ℂ) := by
    unfold KPGlobalTorusFunctionData.deltaHalf KPGlobalExceptionalParameter.realLogPower
    have hpos : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) := by
      exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hd]
  field_simp
  rfl

 theorem scalar_upper (y : KPAdeles F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    RawSource.scalarValue F ζ hζ P C (KPGlobalTorusFunctionData.N F ζ hζ y*g) =
      RawSource.scalarValue F ζ hζ P C g := by
  unfold RawSource.scalarValue
  rw [RawSource.quotientValue_upper]

 theorem covariance (r : KPGlobalCenterRationalCharacter.R F ζ hζ)
    (y : KPAdeles F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    RawSource.scalarValue F ζ hζ P C ((r.val.val*KPGlobalTorusFunctionData.N F ζ hζ y)*g) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ r.val : NNReal) : ℝ)) (1/2+0) *
      (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r : ℂ) *
      RawSource.scalarValue F ζ hζ P C g := by
  rw [mul_assoc, scalar_torus, scalar_upper]
  simp

end DedekindZetaZeroFree.EisensteinReferenceSections.RationalCovariance

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ArchimedeanSectionSmoothness
section








noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SourceSmooth
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages KPLiteralChamber
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (P : CompatibleModelData F ζ hζ) (C : LocalFiberData F ζ hζ P)
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_right → sectionTuple_right

 theorem complexMatrix_section (w : InfinitePlace F) (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    LocalCovariance.complexMatrix F ζ hζ w (sectionTuple F ζ hζ (fun _ => M) (Sum.inl w)) = M := by
  unfold LocalCovariance.complexMatrix sectionTuple
  change Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ M) = M
  apply Units.ext
  ext i j
  simp [Matrix.GeneralLinearGroup.map]

 theorem arch_chart_smooth (g : RestrictedCover F ζ hζ) (w : InfinitePlace F) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : KPGlobalResidualConstruction.ArchCoordinates F =>
      LocalCovariance.arch F ζ hζ w
        ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) (Sum.inl w)))
      (KPGlobalResidualConstruction.archDomain F) := by
  let M := LocalCovariance.complexMatrix F ζ hζ w (g (Sum.inl w))
  let A (z : KPGlobalResidualConstruction.ArchCoordinates F) := M * rightMatrix (z w)
  let B (z : KPGlobalResidualConstruction.ArchCoordinates F) : Matrix (Fin 2) (Fin 2) ℂ :=
    M.val * !![z w 1 + z w 0*z w 2, z w 0; z w 2, 1]
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have hBA z (hz : z ∈ KPGlobalResidualConstruction.archDomain F) : B z = (A z).val := by
    dsimp [B, A]
    rw [rightMatrix_val _ (hz w)]
  let f := KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff _ f).mp f.property).2
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => KPCplxPrincipalSeriesCharts.matrixFunction f (B z))
      (KPGlobalResidualConstruction.archDomain F) := hf.comp hB.contDiffOn (fun z hz => by
    rw [Set.mem_setOf_eq, hBA z hz]
    exact Matrix.GeneralLinearGroup.det_ne_zero (A z))
  apply (contDiffOn_const.mul hs).congr
  intro z hz
  have he : ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) (Sum.inl w)).epsilon =
      (g (Sum.inl w)).epsilon := by
    change (g (Sum.inl w)).epsilon * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) _ _ = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one, mul_one]
  have hm : LocalCovariance.complexMatrix F ζ hζ w
      ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) (Sum.inl w)) = A z := by
    unfold LocalCovariance.complexMatrix
    change Matrix.GeneralLinearGroup.map _ (_ * _) = _
    rw [map_mul]
    change M * LocalCovariance.complexMatrix F ζ hζ w
      (sectionTuple F ζ hζ (fun _ => rightMatrix (z w)) (Sum.inl w)) = A z
    rw [complexMatrix_section]
  rw [LocalCovariance.arch, he, hm, hBA z hz]
  dsimp only [KPCplxPrincipalSeriesCharts.matrixFunction]
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero (A z))]
  congr 2

 theorem scalar_chart_smooth (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => RawSource.scalarValue F ζ hζ P C
      (g * KPGlobalResidualConstruction.archChart F ζ hζ z)) (KPGlobalResidualConstruction.archDomain F) := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
          RawSource.archProduct F ζ hζ (g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) *
          RawSource.scalarValue F ζ hζ P C (FiniteSourceTopology.finiteQuotient F ζ hζ g).val)
          (KPGlobalResidualConstruction.archDomain F) := by
        apply ContDiffOn.mul _ contDiffOn_const
        unfold RawSource.archProduct
        apply contDiffOn_prod
        intro w _
        exact arch_chart_smooth F ζ hζ g w
      apply hs.congr
      intro z _
      change RawSource.scalarValue F ζ hζ P C
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) * KPGlobalResidualConstruction.archChart F ζ hζ z) = _
      rw [← sectionTuple_right, ← map_mul, ← map_mul, FiniteSourceTopology.scalar_raw_factor]
      congr 2
      change scalarQuotient F ζ hζ (amalgamation F ζ hζ
        (FiniteSourceTopology.finiteProjection F ζ hζ (g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))))) =
          scalarQuotient F ζ hζ (amalgamation F ζ hζ (FiniteSourceTopology.finiteProjection F ζ hζ g))
      congr 2
      apply RestrictedProduct.ext
      intro v
      cases v with
      | inl w => rfl
      | inr q => change g (Sum.inr q) * 1 = g (Sum.inr q); exact mul_one _

 theorem scalar_induced : KPLiteralRaw.Induced F ζ hζ 0 (RawSource.scalarValue F ζ hζ P C) := by
  refine ⟨⟨SourceContinuity.scalar_continuous F ζ hζ P C,
    scalar_chart_smooth F ζ hζ P C, SourceLevels.level F ζ hζ P C,
    SourceLevels.scalar_fixed F ζ hζ P C⟩, RationalCovariance.covariance F ζ hζ P C⟩

end DedekindZetaZeroFree.EisensteinReferenceSections.SourceSmooth

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.SectionKFinite
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SourceKFinite
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local notation "ζ" => R.A.zeta12
local notation "hζ" => R.A.primitive_zeta12
local notation "f" => RawSource.scalarValue F ζ hζ P C
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

 theorem finite_translate_locallyConstant : IsLocallyConstant
    (fun b : KPGlobalTorusFunctionData.finitePart F ζ hζ => KPLiteralRaw.rightAction F ζ hζ b.val f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro b
  let U := SourceLevels.level F ζ hζ P C
  have hc : Continuous (fun y : KPGlobalTorusFunctionData.finitePart F ζ hζ => b⁻¹*y) :=
    continuous_const.mul continuous_id
  have he : ∀ᶠ y in nhds b, b⁻¹*y ∈ U.toOpenSubgroup :=
    hc.continuousAt.preimage_mem_nhds (by simpa using U.toOpenSubgroup.isOpen.mem_nhds U.toOpenSubgroup.one_mem)
  filter_upwards [he] with y hy
  funext g
  have hmem : (b⁻¹*y).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    Subgroup.mem_map.mpr ⟨b⁻¹*y, hy, rfl⟩
  have hf := SourceLevels.scalar_fixed F ζ hζ P C (g*b.val) (b⁻¹*y).val hmem
  simpa [KPLiteralRaw.rightAction, mul_assoc] using hf

 theorem compact_translate_finite (k : RestrictedCover F ζ hζ)
    (hk : k ∈ ThetaExpansion.fullProductCompactPreimage R) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    f (g * scalarQuotient F ζ hζ (amalgamation F ζ hζ k)) =
      f (g * (FiniteSourceTopology.finiteQuotient F ζ hζ k).val) := by
  let b := FiniteSourceTopology.finiteProjection F ζ hζ k
  let a : RestrictedCover F ζ hζ := k * b⁻¹
  have hsplit : k = b*a := by
    apply RestrictedProduct.ext
    intro v
    cases v with
    | inl w => change k (Sum.inl w) = 1*(k (Sum.inl w)*1⁻¹); simp
    | inr q => change k (Sum.inr q) = k (Sum.inr q)*(k (Sum.inr q)*(k (Sum.inr q))⁻¹); simp
  have ha : ∀ q, a (Sum.inr q) = 1 := by intro q; change k (Sum.inr q)*(k (Sum.inr q))⁻¹ = 1; simp
  have hc : ∀ w, a (Sum.inl w) ∈ ThetaExpansion.complexSU2Compact R w := by
    intro w
    change k (Sum.inl w)*1⁻¹ ∈ _
    simpa [ThetaExpansion.iwasawaCompactFactor] using hk (Sum.inl w)
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change f (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
        scalarQuotient F ζ hζ (amalgamation F ζ hζ k)) =
          f (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) *
            scalarQuotient F ζ hζ (amalgamation F ζ hζ b))
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      unfold RawSource.scalarValue
      rw [RawSource.quotientValue_raw, RawSource.quotientValue_raw, hsplit, ← mul_assoc,
        CompactSource.value_right_arch R P C (g*b) a ha hc]

 theorem orbit_finite : (Set.range (fun k : ThetaExpansion.fullProductCompact R =>
    KPLiteralRaw.rightAction F ζ hζ k.val f)).Finite := by
  let J : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ) :=
    FiniteSourceTopology.finiteQuotient F ζ hζ '' (ThetaExpansion.fullProductCompactPreimage R : Set _)
  have hJ : IsCompact J := (ThetaExpansion.full_product_compact_preimage_is_compact R).image
    (FiniteSourceTopology.finiteQuotient_continuous F ζ hζ)
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  have hfin : (Set.range (fun b : J => KPLiteralRaw.rightAction F ζ hζ b.val.val f)).Finite :=
    ((finite_translate_locallyConstant R P C).comp_continuous continuous_subtype_val).range_finite
  apply hfin.subset
  rintro _ ⟨k, rfl⟩
  obtain ⟨u, hu, he⟩ := k.property
  refine ⟨⟨FiniteSourceTopology.finiteQuotient F ζ hζ u, ⟨u, hu, rfl⟩⟩, ?_⟩
  funext g
  change f (g * (FiniteSourceTopology.finiteQuotient F ζ hζ u).val) = f (g*k.val)
  rw [← he]
  exact (compact_translate_finite R P C u hu g).symm

 theorem scalar_kfinite : KPLiteralRaw.KFinite F ζ hζ (ThetaExpansion.fullProductCompact R) f := by
  let O := Set.range (fun k : ThetaExpansion.fullProductCompact R => KPLiteralRaw.rightAction F ζ hζ k.val f)
  let W := Submodule.span ℂ O
  have hfin : Module.Finite ℂ W := Module.Finite.of_fg (Submodule.fg_span (orbit_finite R P C))
  refine ⟨W, hfin, ?_, ?_⟩
  · have h : KPLiteralRaw.rightAction F ζ hζ (1 : ThetaExpansion.fullProductCompact R).val f ∈ W :=
      Submodule.subset_span ⟨1, rfl⟩
    simpa using h
  · intro k v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, rfl⟩ := hv
      apply Submodule.subset_span
      refine ⟨k*l, ?_⟩
      change KPLiteralRaw.rightAction F ζ hζ (k.val*l.val) f =
        KPLiteralRaw.rightAction F ζ hζ k.val (KPLiteralRaw.rightAction F ζ hζ l.val f)
      rw [map_mul, Module.End.mul_apply]
    | zero => simpa using W.zero_mem
    | add x y hx hy hix hiy => simpa using W.add_mem hix hiy
    | smul c x hx hi => simpa using W.smul_mem c hi

end DedekindZetaZeroFree.EisensteinReferenceSections.SourceKFinite

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.GlobalSmoothness
section








noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_right → sectionTuple_right
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)
local instance : DecidableEq (KPHilbert.Place F) := Classical.decEq _

theorem archValue_chart_smooth (g : Raw R) (w : InfinitePlace F)
    (f : Plus R N P C (Sum.inl w)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : KPGlobalResidualConstruction.ArchCoordinates F =>
      localValue R N P C (Sum.inl w)
        ((g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (fun w => rightMatrix (z w))) (Sum.inl w)) f)
      (KPGlobalResidualConstruction.archDomain F) := by
  let M := complexMatrix R w (g (Sum.inl w))
  let A (z : KPGlobalResidualConstruction.ArchCoordinates F) := M * rightMatrix (z w)
  let B (z : KPGlobalResidualConstruction.ArchCoordinates F) : Matrix (Fin 2) (Fin 2) ℂ :=
    M.val * !![z w 1 + z w 0*z w 2, z w 0; z w 2, 1]
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have hBA z (hz : z ∈ KPGlobalResidualConstruction.archDomain F) : B z = (A z).val := by
    dsimp [B, A]
    rw [rightMatrix_val _ (hz w)]
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff _ f.val).mp f.val.property).2
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => KPCplxPrincipalSeriesCharts.matrixFunction f.val (B z))
      (KPGlobalResidualConstruction.archDomain F) := hf.comp hB.contDiffOn (fun z hz => by
    rw [Set.mem_setOf_eq, hBA z hz]
    exact Matrix.GeneralLinearGroup.det_ne_zero (A z))
  apply (contDiffOn_const.mul hs).congr
  intro z hz
  have he : ((g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (fun w => rightMatrix (z w)))
      (Sum.inl w)).epsilon = (g (Sum.inl w)).epsilon := by
    change (g (Sum.inl w)).epsilon * 1 * KPLocalCover.sigmaTwo F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) _ _ = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one, mul_one]
  have hm : complexMatrix R w ((g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12
      (fun w => rightMatrix (z w))) (Sum.inl w)) = A z := by
    unfold complexMatrix
    change Matrix.GeneralLinearGroup.map _ (_ * _) = _
    rw [map_mul]
    change M * EisensteinReferenceSections.LocalCovariance.complexMatrix F R.A.zeta12 R.A.primitive_zeta12 w
      (sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (fun _ => rightMatrix (z w)) (Sum.inl w)) = A z
    rw [EisensteinReferenceSections.SourceSmooth.complexMatrix_section]
  change (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
    ((g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (fun w => rightMatrix (z w))) (Sum.inl w)).epsilon : ℂ) *
      f.val (complexMatrix R w ((g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12
        (fun w => rightMatrix (z w))) (Sum.inl w))) = _
  rw [he, hm, hBA z hz]
  dsimp only [KPCplxPrincipalSeriesCharts.matrixFunction]
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero (A z))]
  exact congrArg (fun a : KPCplxCharacterHaar.ComplexGL2 =>
    (KPSourceConvention.ordinaryGenuineCharacter F R.A.zeta12 R.A.primitive_zeta12
      (g (Sum.inl w)).epsilon : ℂ) * f.val a) (Units.ext rfl)

theorem scalarSource_chart_smooth (x : PlusCore R N P C) (g : Group R) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => scalarSourceEvaluator R N P C x
      (g * KPGlobalResidualConstruction.archChart F R.A.zeta12 R.A.primitive_zeta12 z))
      (KPGlobalResidualConstruction.archDomain F) := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad R P C)) := ⟨⟨bad R P C, le_rfl⟩⟩
  obtain ⟨s, z, rfl⟩ := Module.DirectLimit.exists_of x
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun a => scalarSourceEvaluator R N P C
    (RestrictedTensorSimple.stageInclusion _ _ _ s z) (g * KPGlobalResidualConstruction.archChart
      F R.A.zeta12 R.A.primitive_zeta12 a)) _
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun a => scalarSourceEvaluator R N P C
        (RestrictedTensorSimple.stageInclusion _ _ _ s (PiTensorProduct.tprod ℂ f))
        (g * KPGlobalResidualConstruction.archChart F R.A.zeta12 R.A.primitive_zeta12 a))
        (KPGlobalResidualConstruction.archDomain F) := by
      induction g using QuotientGroup.induction_on with
      | H g =>
        induction g using QuotientGroup.induction_on with
        | H g =>
          have ht : ContDiffOn ℝ (⊤ : ℕ∞) (fun a =>
              pureArchProduct R N P C s f (g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (fun w => rightMatrix (a w))) *
              scalarSourceEvaluator R N P C (RestrictedTensorSimple.stageInclusion _ _ _ s
                (PiTensorProduct.tprod ℂ (finitePure R N P C s f)))
                (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 g).val)
              (KPGlobalResidualConstruction.archDomain F) := by
            apply ContDiffOn.mul _ contDiffOn_const
            unfold pureArchProduct
            apply contDiffOn_prod
            intro w _
            exact archValue_chart_smooth R N P C g w _
          apply ht.congr
          intro a _
          change scalarSourceEvaluator R N P C _
            (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12 (amalgamation F R.A.zeta12 R.A.primitive_zeta12 g) *
              KPGlobalResidualConstruction.archChart F R.A.zeta12 R.A.primitive_zeta12 a) = _
          rw [← sectionTuple_right, ← map_mul, ← map_mul, scalarSource_pure_raw_factor]
          have he : EisensteinReferenceSections.FiniteSourceTopology.finiteProjection F R.A.zeta12 R.A.primitive_zeta12
              (g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (fun w => rightMatrix (a w))) =
              EisensteinReferenceSections.FiniteSourceTopology.finiteProjection F R.A.zeta12 R.A.primitive_zeta12 g := by
            apply RestrictedProduct.ext
            intro p
            cases p with
            | inl w => rfl
            | inr q => change g (Sum.inr q) * 1 = g (Sum.inr q); exact mul_one _
          have heq : EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12
              (g * sectionTuple F R.A.zeta12 R.A.primitive_zeta12 (fun w => rightMatrix (a w))) =
              EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 g := by
            apply Subtype.ext
            exact congrArg (fun v => scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
              (amalgamation F R.A.zeta12 R.A.primitive_zeta12 v)) he
          rw [heq]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact contDiffOn_const.mul hs
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply]
    exact hx.add hy

theorem scalarSource_smooth (x : PlusCore R N P C) :
    KPLiteralRaw.Smooth F R.A.zeta12 R.A.primitive_zeta12 (scalarSourceEvaluator R N P C x) :=
  ⟨scalarSource_continuous R N P C x, scalarSource_chart_smooth R N P C x,
    scalarSource_has_level R N P C x⟩

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RestrictedTensorEvaluation
section







noncomputable section
open scoped Classical NumberField Topology Matrix.Norms.Elementwise
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPAdelicCoverRestrictedProduct KPGlobalTorusFiniteStages KPLiteralChamber
open KPGlobalResidualConstruction
open _root_.DedekindZetaZeroFree.KPLiteralChamber renaming sectionTuple_right → sectionTuple_right
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

private theorem matrix_section (w : InfinitePlace F) (M : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    complexMatrix A w (sectionTuple F ζ hζ (fun _ => M) (Sum.inl w)) = M := by
  unfold complexMatrix sectionTuple
  change Matrix.GeneralLinearGroup.map _ (Matrix.GeneralLinearGroup.map _ M) = M
  apply Units.ext
  ext i j
  simp [Matrix.GeneralLinearGroup.map]

theorem localValue_arch_chart_smooth (g : Raw A) (w : InfinitePlace F)
    (f : Plus A P C (Sum.inl w)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ArchCoordinates F =>
      localValue A P C (Sum.inl w)
        ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) (Sum.inl w)) f)
      (archDomain F) := by
  let M := complexMatrix A w (g (Sum.inl w))
  let B (z : ArchCoordinates F) : Matrix (Fin 2) (Fin 2) ℂ :=
    M.val * !![z w 1 + z w 0*z w 2, z w 0; z w 2, 1]
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have hBA z (hz : z ∈ archDomain F) : B z = (M * rightMatrix (z w)).val := by
    dsimp [B]
    rw [rightMatrix_val _ (hz w)]
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff _ f.val).mp f.val.property).2
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      KPCplxPrincipalSeriesCharts.matrixFunction f.val (B z)) (archDomain F) :=
    hf.comp hB.contDiffOn (fun z hz => by
      rw [Set.mem_setOf_eq, hBA z hz]
      exact Matrix.GeneralLinearGroup.det_ne_zero (M * rightMatrix (z w)))
  apply ((contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun _ : ArchCoordinates F => (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ
      (g (Sum.inl w)).epsilon : ℂ)) (archDomain F)).mul hs).congr
  intro z hz
  have he : ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) (Sum.inl w)).epsilon =
      (g (Sum.inl w)).epsilon := by
    change (g (Sum.inl w)).epsilon * 1 * KPLocalCover.sigmaTwo F ζ hζ (Sum.inl w) _ _ = _
    rw [KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one, mul_one]
  have hm : complexMatrix A w
      ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) (Sum.inl w)) =
      M * rightMatrix (z w) := by
    unfold complexMatrix
    change Matrix.GeneralLinearGroup.map _ (_ * _) = _
    rw [map_mul]
    change M * complexMatrix A w (sectionTuple F ζ hζ (fun _ => rightMatrix (z w)) (Sum.inl w)) = _
    rw [matrix_section]
  rw [localValue, he, hm, hBA z hz]
  dsimp only [KPCplxPrincipalSeriesCharts.matrixFunction]
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero (M * rightMatrix (z w)))]
  congr 1
  exact congrArg (fun m : KPCplxCharacterHaar.ComplexGL2 => f.val m) (Units.ext rfl)

private theorem archScalar_chart_smooth (g : Raw A) (v : KPHilbert.Place F) (f : Plus A P C v) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ArchCoordinates F => archScalar A P C v
      ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) v) f) (archDomain F) := by
  cases v with
  | inl w => exact localValue_arch_chart_smooth A P C g w f
  | inr q => exact contDiffOn_const

private theorem finiteValue_chart (g : Raw A) (v : KPHilbert.Place F) (f : Plus A P C v)
    (z : ArchCoordinates F) :
    finiteValue A P C v ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) v) f =
      finiteValue A P C v (g v) f := by
  cases v with
  | inl w => rfl
  | inr q => change f.val (KPPGLLocalCover.coverQuotient F ζ hζ _ (g _ * 1)) = _; rw [mul_one]; rfl

private theorem rawStageValue_chart_smooth (s : RestrictedTensorSimple.Level (bad A P C))
    (x : RestrictedTensorSimple.Stage (Plus A P C) s.val) (g : Raw A) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ArchCoordinates F =>
      rawStageValue A P C s (g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) x)
      (archDomain F) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ArchCoordinates F =>
        ∏ j : s.val, archScalar A P C j.val
          ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) j.val) (x j)) (archDomain F) := by
      apply contDiffOn_prod
      intro j _
      exact archScalar_chart_smooth A P C g j.val (x j)
    have hf : (fun z : ArchCoordinates F => fun j : s.val => finiteValue A P C j.val
        ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) j.val) (x j)) =
        fun _ => fun j : s.val => finiteValue A P C j.val (g j.val) (x j) := by
      funext z j
      exact finiteValue_chart A P C g j.val (x j) z
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ArchCoordinates F =>
        rawStageValue A P C s (g * sectionTuple F ζ hζ (fun w => rightMatrix (z w)))
          (PiTensorProduct.tprod ℂ x)) (archDomain F) := by
      let b : ℂ := rationalEvaluation A (comparison A P C
        (RestrictedTensorSimple.stageInclusion (Fiber A P C) (reference A P C) (bad A P C) s
          (PiTensorProduct.tprod ℂ (fun j => finiteValue A P C j.val (g j.val) (x j)))))
      have hconst : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ArchCoordinates F => b)
          (archDomain F) := contDiffOn_const
      apply (hprod.mul hconst).congr
      intro z _
      have he := rawStageInsertion_arch_factorization A P C s x
        (g * sectionTuple F ζ hζ (fun w => rightMatrix (z w)))
      change rawStageValue A P C s _ (PiTensorProduct.tprod ℂ x) = _ at he
      rw [he]
      change _ * rationalEvaluation A (comparison A P C
        (RestrictedTensorSimple.stageInclusion (Fiber A P C) (reference A P C) (bad A P C) s
          (PiTensorProduct.tprod ℂ _))) = _ * b
      unfold b
      rw [congrFun hf z]
    have hsc : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ArchCoordinates F => c *
        rawStageValue A P C s (g * sectionTuple F ζ hζ (fun w => rightMatrix (z w)))
          (PiTensorProduct.tprod ℂ x)) (archDomain F) := contDiffOn_const.mul hs
    convert hsc using 1
    funext z
    exact map_smul _ c _
  | add x y hx hy => simpa only [map_add] using hx.add hy

theorem quotientCoreEvaluator_chart_smooth
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C))
    (g : G F ζ hζ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => quotientCoreEvaluator A P C x (g * archChart F ζ hζ z))
      (archDomain F) := by
  letI : Nonempty (RestrictedTensorSimple.Level (bad A P C)) := ⟨⟨bad A P C, le_rfl⟩⟩
  induction x using Module.DirectLimit.induction_on with
  | ih s x =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      induction g using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨u, hu⟩ := exists_reference_stage A P C g
        let t : RestrictedTensorSimple.Level (bad A P C) := ⟨s.val ∪ u.val,
          s.property.trans Finset.subset_union_left⟩
        have hst : s ≤ t := Finset.subset_union_left
        have ht : ∀ v, v ∉ t.val → localValue A P C v (g v) (plusReference A P C v) = reference A P C v :=
          fun v hv => hu v (fun h => hv (Finset.mem_union_right _ h))
        have ht' (z : ArchCoordinates F) : ∀ v, v ∉ t.val →
            localValue A P C v ((g * sectionTuple F ζ hζ (fun w => rightMatrix (z w))) v)
              (plusReference A P C v) = reference A P C v := by
          intro v hv
          cases v with
          | inl w =>
            have hb : Sum.inl w ∈ bad A P C := by
              simp [bad, ScalarAbsorption.fullBad]
            exact False.elim (hv (t.property hb))
          | inr q =>
            change localValue A P C _ (g _ * 1) _ = _
            rw [mul_one]
            exact ht _ hv
        have he : RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) s x =
            RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) t
              (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C) s t hst x) :=
          Module.DirectLimit.of_f.symm
        change ContDiffOn ℝ (⊤ : ℕ∞) (fun z => quotientCoreEvaluator A P C
          (RestrictedTensorSimple.stageInclusion (Plus A P C) (plusReference A P C) (bad A P C) s x)
          (scalarQuotient F ζ hζ (amalgamation F ζ hζ g) * archChart F ζ hζ z)) (archDomain F)
        rw [he]
        apply (rawStageValue_chart_smooth A P C t
          (RestrictedTensorSimple.transition (Plus A P C) (plusReference A P C) (bad A P C) s t hst x) g).congr
        intro z _
        dsimp only [quotientCoreEvaluator, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← sectionTuple_right, ← map_mul, ← map_mul, quotientCoreValue_raw]
        exact rawCoreInsertion_stage A P C t _ _ (ht' z)
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.RationalPeriodization.NormalizedInduction
section







noncomputable section
open scoped Classical NumberField NNReal
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources TensorActionSource KPGlobalTorusFiniteStages
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem scalarSource_rational_covariance (x : PlusCore R N P C)
    (r : KPGlobalCenterRationalCharacter.R F R.A.zeta12 R.A.primitive_zeta12)
    (y : KPAdeles F) (g : Group R) :
    scalarSourceEvaluator R N P C x ((r.val.val * KPGlobalTorusFunctionData.N
      F R.A.zeta12 R.A.primitive_zeta12 y) * g) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F R.A.zeta12 R.A.primitive_zeta12 r.val : NNReal) : ℝ)) (1/2+0) *
        (KPGlobalCenterRationalCharacter.lambdaR F R.A.zeta12 R.A.primitive_zeta12 r : ℂ) *
          scalarSourceEvaluator R N P C x g := by
  rw [mul_assoc]
  change (quotientRationalEvaluator R N P C x _).val.val 1 = _
  rw [quotientRationalEvaluator_torus, quotientRationalEvaluator_upperRoot, one_mul]
  have hf := (quotientRationalEvaluator R N P C x g).val.property r 1
  change (quotientRationalEvaluator R N P C x g).val.val (r.val * 1) =
    (KPGlobalCenterRationalCharacter.lambdaR F R.A.zeta12 R.A.primitive_zeta12 r : ℂ) *
      (quotientRationalEvaluator R N P C x g).val.val 1 at hf
  rw [mul_one] at hf
  rw [hf]
  rw [EisensteinReferenceSections.SeedScalarTransport.normalized_multiplier]
  simp only [KPGlobalTorusBorelTwistCompatibility.normPower, zero_mul, Complex.exp_zero, mul_one]
  exact (mul_assoc _ _ _).symm

theorem scalarSource_induced (x : PlusCore R N P C) :
    KPLiteralRaw.Induced F R.A.zeta12 R.A.primitive_zeta12 0 (scalarSourceEvaluator R N P C x) :=
  ⟨scalarSource_smooth R N P C x, scalarSource_rational_covariance R N P C x⟩

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.EvaluatorSmoothness
section








noncomputable section
open scoped Classical NumberField Topology
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPGlobalResidualConstruction Filter
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

theorem quotientCoreEvaluator_continuous
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    Continuous (quotientCoreEvaluator A P C x) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨U, hlevel⟩ := quotientCoreValue_uniform_level A P C x
  obtain ⟨V, hVo, hb, hVD, _, _, _, hthick, _⟩ :=
    KPLiteralChamber.JointProfile.ArchChartProduct.actual_archChart_product F ζ hζ
  apply continuous_iff_continuousAt.mpr
  intro g
  let J := fun y => quotientCoreEvaluator A P C x (g * archChart F ζ hζ y)
  have hJ : ContinuousAt J (archBase F) :=
    ((quotientCoreEvaluator_chart_smooth A P C x g).continuousOn.mono hVD).continuousAt
      (hVo.mem_nhds hb)
  have hbase : J (archBase F) = quotientCoreEvaluator A P C x g := by
    simp only [J, KPInterface.ResidueConstruction.Raw.archChart_base,
      Subgroup.coe_one, mul_one]
  apply Filter.tendsto_def.mpr
  intro S hS
  have hn : J ⁻¹' S ∈ nhds (archBase F) := hJ (by rwa [hbase])
  obtain ⟨W, hW, hoW, hbW⟩ := mem_nhds_iff.mp (Filter.inter_mem hn (hVo.mem_nhds hb))
  have hWV : W ⊆ V := fun y hy => (hW hy).2
  have hT := hthick W hoW hbW hWV U
  have hG : (fun k : G F ζ hζ => g⁻¹ * k) ⁻¹'
      {k | ∃ y ∈ W, ∃ u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U, k = archChart F ζ hζ y * u} ∈ nhds g := by
    have hc : ContinuousAt (fun k : G F ζ hζ => g⁻¹ * k) g :=
      continuousAt_const.mul continuousAt_id
    exact hc (by simpa using hT)
  apply Filter.mem_of_superset hG
  intro k hk
  obtain ⟨y, hy, u, hu, hk⟩ := hk
  have hk' : k = g * (archChart F ζ hζ y * u) := by rw [← hk]; group
  change quotientCoreEvaluator A P C x k ∈ S
  rw [hk', ← mul_assoc, hlevel _ u hu]
  exact (hW hy).1

theorem quotientCoreEvaluator_smooth
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C)) :
    KPLiteralRaw.Smooth F ζ hζ (quotientCoreEvaluator A P C x) :=
  ⟨quotientCoreEvaluator_continuous A P C x,
    quotientCoreEvaluator_chart_smooth A P C x, quotientCoreValue_uniform_level A P C x⟩
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.FiniteCompactOrbits
section







noncomputable section
open scoped Classical NumberField Topology
open NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing
open MomentSources KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η) (N : TraceHaarTransport R)
variable (P : CompatibleModelData F R.A.zeta12 R.A.primitive_zeta12)
variable (C : LocalFiberData F R.A.zeta12 R.A.primitive_zeta12 P)

theorem scalarSource_finiteTranslate_locallyConstant (x : PlusCore R N P C) :
    IsLocallyConstant (fun b : KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 =>
      KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 b.val (scalarSourceEvaluator R N P C x)) := by
  obtain ⟨U, hU⟩ := scalarSource_has_level R N P C x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro b
  have hc : Continuous (fun y : KPGlobalTorusFunctionData.finitePart F R.A.zeta12 R.A.primitive_zeta12 => b⁻¹ * y) :=
    continuous_const.mul continuous_id
  have he : ∀ᶠ y in nhds b, b⁻¹ * y ∈ U.toOpenSubgroup :=
    hc.continuousAt.preimage_mem_nhds (by simpa using U.toOpenSubgroup.isOpen.mem_nhds U.toOpenSubgroup.one_mem)
  filter_upwards [he] with y hy
  funext g
  have hm : (b⁻¹ * y).val ∈ KPGlobalTorusFunctionData.globalLevel F R.A.zeta12 R.A.primitive_zeta12 U :=
    Subgroup.mem_map.mpr ⟨b⁻¹ * y, hy, rfl⟩
  simpa [KPLiteralRaw.rightAction, mul_assoc] using hU (g * b.val) (b⁻¹ * y).val hm

theorem finiteProjectionCompact : IsCompact
    (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 ''
      (ThetaExpansion.fullProductCompactPreimage R : Set _)) :=
  (ThetaExpansion.full_product_compact_preimage_is_compact R).image
    (EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient_continuous F R.A.zeta12 R.A.primitive_zeta12)

theorem scalarSource_finiteOrbit_finite (x : PlusCore R N P C) :
    (Set.range (fun b : EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 ''
      (ThetaExpansion.fullProductCompactPreimage R : Set _) =>
        KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 b.val.val (scalarSourceEvaluator R N P C x))).Finite := by
  let J := EisensteinReferenceSections.FiniteSourceTopology.finiteQuotient F R.A.zeta12 R.A.primitive_zeta12 ''
      (ThetaExpansion.fullProductCompactPreimage R : Set _)
  letI : CompactSpace J := isCompact_iff_compactSpace.mp (finiteProjectionCompact R)
  exact ((scalarSource_finiteTranslate_locallyConstant R N P C x).comp_continuous continuous_subtype_val).range_finite

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource.RepairedInducing

end

end

-- Begin source: DedekindZetaZeroFree.Algebra.Multilinear.FiniteFunctionProducts
section







noncomputable section
open scoped Classical TensorProduct
namespace DedekindZetaZeroFree.FourierContinuation.FaithfulSource

variable {X : Type*}

def functionProduct (U V : Submodule ℂ (X → ℂ)) : Submodule ℂ (X → ℂ) :=
  LinearMap.range (TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (f : U) (g : V) => f.val * g.val)
    (by intros; ext x; simp [add_mul])
    (by intros; ext x; simp [mul_assoc])
    (by intros; ext x; simp [mul_add])
    (by intros; ext x; simp [mul_left_comm])))

theorem functionProduct_finite (U V : Submodule ℂ (X → ℂ))
    [Module.Finite ℂ U] [Module.Finite ℂ V] : Module.Finite ℂ (functionProduct U V) := by
  unfold functionProduct
  infer_instance

theorem mul_mem_functionProduct (U V : Submodule ℂ (X → ℂ))
    {f g : X → ℂ} (hf : f ∈ U) (hg : g ∈ V) : f * g ∈ functionProduct U V := by
  exact ⟨(⟨f, hf⟩ : U) ⊗ₜ[ℂ] (⟨g, hg⟩ : V), rfl⟩

theorem finite_product_space {ι : Type*} (s : Finset ι)
    (U : ι → Submodule ℂ (X → ℂ)) (hU : ∀ i ∈ s, Module.Finite ℂ (U i)) :
    ∃ W : Submodule ℂ (X → ℂ), Module.Finite ℂ W ∧
      ∀ f : ι → (X → ℂ), (∀ i ∈ s, f i ∈ U i) → (∏ i ∈ s, f i) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Submodule.span ℂ {1}, Module.Finite.of_fg (Submodule.fg_span (Set.finite_singleton _)), ?_⟩
    intro f hf
    simpa using (Submodule.subset_span (by simp : (1 : X → ℂ) ∈ ({1} : Set (X → ℂ))))
  | @insert i s hi ih =>
    obtain ⟨V, hV, hv⟩ := ih (fun j hj => hU j (Finset.mem_insert_of_mem hj))
    letI := hV
    letI := hU i (Finset.mem_insert_self _ _)
    refine ⟨functionProduct (U i) V, functionProduct_finite _ _, ?_⟩
    intro f hf
    rw [Finset.prod_insert hi]
    exact mul_mem_functionProduct _ _ (hf i (Finset.mem_insert_self _ _))
      (hv f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end DedekindZetaZeroFree.FourierContinuation.FaithfulSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.ScalarSections.RootAndTorusCovariance
section






noncomputable section
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.FourierContinuation.LiteralSource
open KPGlobalTorusFiniteStages KPAdelicCoverRestrictedProduct
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)
variable (P : CompatibleModelData F A.zeta12 A.primitive_zeta12)
variable (C : LocalFiberData F A.zeta12 A.primitive_zeta12 P)
local notation "ζ" => A.zeta12
local notation "hζ" => A.primitive_zeta12

theorem localValue_finite_torus (q : KPFinitePlace F)
    (f : Plus A P C (Sum.inr q)) (u g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q))
    (t : KPLocalExceptionalConstruction.actualTorus F ζ hζ q)
    (ht : t.val = KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) u) :
    localValue A P C (Sum.inr q) (u * g) f =
      KPLocalPrincipalSeries.deltaHalf (C.canonical q).borel
        ((C.canonical q).borel.torus t) •
      localTau F ζ hζ P C q t (localValue A P C (Sum.inr q) g f) := by
  let S := C.canonical q
  have hf := f.property.1 (S.borel.torus t) (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)
  change f.val (_ * _) = KPLocalPrincipalSeries.inducingScalar S.borel 0 (S.borel.torus t) •
    KPLocalStoneVonNeumann.tau (C.polarization q) (S.borel.retract (S.borel.torus t)) (f.val _) at hf
  rw [S.torus_full, ht, S.borel.retract_torus] at hf
  change f.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (u * g)) = _
  rw [map_mul]
  simpa only [S, localValue, localTau, KPLocalPrincipalSeries.inducingScalar,
    KPLocalPrincipalSeries.normPower, zero_mul, Complex.exp_zero, mul_one] using hf

theorem localValue_arch_torus (w : InfinitePlace F) (f : Plus A P C (Sum.inl w))
    (u g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w)) (a d : ℂˣ) (b : ℂ)
    (hu : complexMatrix A w u = KPCplxPrincipalSeriesCharts.upperTriangular a d b) :
    localValue A P C (Sum.inl w) (u * g) f =
      (KPCplxPrincipalSeriesCharts.inductionWeight KPCplxPrincipalSeriesCharts.positiveParameter a d : ℂ) *
      (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ u.epsilon : ℂ) *
      localValue A P C (Sum.inl w) g f := by
  have he : (u * g).epsilon = u.epsilon * g.epsilon := by
    rw [KPLocalCover.mul_epsilon, KPLocalChartTopology.complex_sigmaTwo_eq_one, mul_one]
  have hm : complexMatrix A w (u * g) = complexMatrix A w u * complexMatrix A w g := by
    unfold complexMatrix
    exact map_mul _ _ _
  change (KPSourceConvention.ordinaryGenuineCharacter F ζ hζ (u * g).epsilon : ℂ) *
    f.val (complexMatrix A w (u * g)) = _
  rw [he, hm, hu, f.val.property.1, map_mul, Units.val_mul]
  change _ = _ * _ * ((KPSourceConvention.ordinaryGenuineCharacter F ζ hζ g.epsilon : ℂ) *
    f.val (complexMatrix A w g))
  ring

theorem localValue_upper (v : KPHilbert.Place F) (f : Plus A P C v)
    (y : KPHilbert.Completion F v) (g : KPLocalCover.CubicGL2Raw F ζ hζ v) :
    localValue A P C v (KPStandardLocalRootLifts.N F ζ hζ v y * g) f = localValue A P C v g f := by
  cases v with
  | inr q =>
    let S := C.canonical q
    have hf := f.property.1 (S.borel.upperRoot (Multiplicative.ofAdd y))
      (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g)
    rw [KPLocalPrincipalSeries.upperRoot_trivial] at hf
    have hn := (S.openCell (C.polarization q)).upper_eq y
    change f.val (_ * _) = _ at hf
    rw [hn] at hf
    change f.val (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (_ * _)) = _
    rw [map_mul]
    exact hf
  | inl w =>
    let y' := (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)) y
    have hm : complexMatrix A w (KPStandardLocalRootLifts.N F ζ hζ (Sum.inl w) y) =
        KPCplxPrincipalSeriesCharts.upperTriangular 1 1 y' := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [complexMatrix, KPStandardLocalRootLifts.N, KubotaRankTwo.n,
          Matrix.GeneralLinearGroup.map, KPCplxPrincipalSeriesCharts.upperTriangular, y']
    rw [localValue_arch_torus A P C w f _ _ 1 1 y' hm]
    simp [KPStandardLocalRootLifts.N, KPLocalCover.sectionMap,
      KPCplxPrincipalSeriesCharts.inductionWeight, KPCplxPrincipalSeriesCharts.complexAbs]

theorem rawCoreInsertion_upper
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C))
    (y : KPAdeles F) (g : Raw A) :
    rawCoreInsertion A P C x (KPGlobalTorusFunctionData.rootTuple F ζ hζ y * g) =
      rawCoreInsertion A P C x g := by
  apply rawCoreInsertion_congr
  intro v f
  exact localValue_upper A P C v f _ _

theorem quotientCoreEvaluator_upper
    (x : RestrictedTensorSimple.Core (Plus A P C) (plusReference A P C) (bad A P C))
    (y : KPAdeles F) (g : KPGlobalResidualConstruction.G F ζ hζ) :
    quotientCoreEvaluator A P C x (KPGlobalTorusFunctionData.N F ζ hζ y * g) =
      quotientCoreEvaluator A P C x g := by
  induction g using QuotientGroup.induction_on with
  | H g =>
    induction g using QuotientGroup.induction_on with
    | H g =>
      change quotientCoreValue A P C x
        (scalarQuotient F ζ hζ (amalgamation F ζ hζ (KPGlobalTorusFunctionData.rootTuple F ζ hζ y)) *
          scalarQuotient F ζ hζ (amalgamation F ζ hζ g)) = _
      rw [← map_mul, ← map_mul, quotientCoreValue_raw]
      exact rawCoreInsertion_upper A P C x y g
end DedekindZetaZeroFree.FourierContinuation.LiteralSource

end

end
