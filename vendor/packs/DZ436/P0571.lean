-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0534
public import DZ436.P0429
public import DZ436.P0484
public import DZ436.P0468
public import DZ436.P0470
public import DZ436.P0523
public import DZ436.P0549
public import DZ436.P0505
public import DZ436.P0537
public import DZ436.P0545
public import DZ436.P0244
public import DZ436.P0394
public import DZ436.P0338
public import DZ436.P0366
public import DZ436.P0427
public import DZ436.P0519
public import DZ436.P0535
public import DZ436.P0362
public import DZ436.P0323

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJets.ChartCoefficientAveraging
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

section CompactZeroExtension
variable {X Y G : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
  [Group G] [Fintype G] [MulAction G X]
variable (Q : X → Y) (hQ : Continuous Q)
  (horbit : ∀ x y, Q x = Q y ↔ ∃ g : G, g • x = y)
  (hact : ∀ g : G, Continuous (fun x : X => g • x))
  (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]

 def globalAvg (f : ContinuousMap X ℂ) (y : Y) : ℂ :=
  if hy : y ∈ Set.range Q then
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g • Function.surjInv (Set.rangeFactorization_surjective (f := Q)) ⟨y,hy⟩)
  else 0

include hQ horbit hact in
private lemma globalAvg_meas (f : ContinuousMap X ℂ) : Measurable (globalAvg (G := G) Q f) := by
  have hc : IsCompact (Set.range Q) := by simpa using isCompact_univ.image hQ
  have hd : Measurable (fun y : Set.range Q =>
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g • Function.surjInv (Set.rangeFactorization_surjective (f := Q)) y)) := by

    have hm : Measurable (fun x : X => (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g • x)) :=
      measurable_const.mul (Finset.measurable_sum _ (fun g _ => (f.continuous.comp (hact g)).measurable))
    apply ((hQ.subtype_mk _).measurable.measurable_comp_iff_of_surjective
      (Set.rangeFactorization_surjective (f := Q))).mp
    convert hm using 1
    funext x
    obtain ⟨g,hg⟩ := (horbit x (Function.surjInv (Set.rangeFactorization_surjective (f := Q))
      (Set.rangeFactorization Q x))).mp (congrArg Subtype.val
        (Function.surjInv_eq (Set.rangeFactorization_surjective (f := Q)) (Set.rangeFactorization Q x))).symm
    change (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g • Function.surjInv
      (Set.rangeFactorization_surjective (f := Q)) (Set.rangeFactorization Q x)) = _
    rw [← hg]
    simp_rw [← mul_smul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)
  exact hd.dite measurable_const hc.isClosed.measurableSet

private lemma globalAvg_bound (f : ContinuousMap X ℂ) (y : Y) :
    ‖globalAvg (G := G) Q f y‖ ≤ ‖f‖ * ‖((Set.range Q).indicator (fun _ : Y => (1 : ℂ))) y‖ := by
  by_cases hy : y ∈ Set.range Q
  · simp only [globalAvg, dite_eq_left hy, Set.indicator_of_mem hy, norm_one, mul_one]
    have hn : (Fintype.card G : ℝ) > 0 := by exact_mod_cast Fintype.card_pos
    calc
      _ = (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, f (g • Function.surjInv (Set.rangeFactorization_surjective (f := Q)) ⟨y,hy⟩)‖ := by simp
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f (g • Function.surjInv (Set.rangeFactorization_surjective (f := Q)) ⟨y,hy⟩)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f‖ := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
        exact Finset.sum_le_sum (fun g _ => ContinuousMap.norm_coe_le_norm f _)
      _ = ‖f‖ := by simp [ne_of_gt hn]
  · simp [globalAvg, hy]

include hQ in
 lemma indicator_mem : MemLp ((Set.range Q).indicator (fun _ : Y => (1 : ℂ))) 2 μ := by
  have hc : IsCompact (Set.range Q) := by simpa using isCompact_univ.image hQ
  exact memLp_indicator_const 2 hc.isClosed.measurableSet.nullMeasurableSet 1 (Or.inr hc.measure_lt_top.ne)

include hQ horbit hact in
 lemma globalAvg_memLp (f : ContinuousMap X ℂ) : MemLp (globalAvg (G := G) Q f) 2 μ := by
  exact (indicator_mem Q hQ μ).of_le_mul
    (globalAvg_meas Q hQ horbit hact f).aestronglyMeasurable
    (Filter.Eventually.of_forall (globalAvg_bound Q f))

 def globalAvgLinear : ContinuousMap X ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (globalAvg_memLp Q hQ horbit hact μ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (globalAvg_memLp Q hQ horbit hact μ (f+g)),
      MemLp.coeFn_toLp (globalAvg_memLp Q hQ horbit hact μ f),
      MemLp.coeFn_toLp (globalAvg_memLp Q hQ horbit hact μ g),
      Lp.coeFn_add ((globalAvg_memLp Q hQ horbit hact μ f).toLp _) ((globalAvg_memLp Q hQ horbit hact μ g).toLp _)] with y hfg hf hg hadd
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hfg, hf, hg]
    by_cases hy : y ∈ Set.range Q <;> simp [globalAvg, hy, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (globalAvg_memLp Q hQ horbit hact μ (c • f)),
      MemLp.coeFn_toLp (globalAvg_memLp Q hQ horbit hact μ f),
      Lp.coeFn_smul c ((globalAvg_memLp Q hQ horbit hact μ f).toLp _)] with y hcf hf hsmul
    simp only [RingHom.id_apply]
    rw [hsmul]
    simp only [Pi.smul_apply]
    rw [hcf, hf]
    by_cases hy : y ∈ Set.range Q <;> simp [globalAvg, hy, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

 lemma globalAvgLinear_bound (f : ContinuousMap X ℂ) :
    ‖globalAvgLinear Q hQ horbit hact μ f‖ ≤ ‖(indicator_mem Q hQ μ).toLp _‖ * ‖f‖ := by
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (globalAvg_memLp Q hQ horbit hact μ f).aestronglyMeasurable
    (Filter.Eventually.of_forall (globalAvg_bound Q f)) 2
  change ‖(globalAvg_memLp Q hQ horbit hact μ f).toLp _‖ ≤ ‖(indicator_mem Q hQ μ).toLp _‖ * ‖f‖
  rw [Lp.norm_toLp, Lp.norm_toLp, mul_comm]
  calc
    _ ≤ (ENNReal.ofReal ‖f‖ * eLpNorm ((Set.range Q).indicator (fun _ : Y => (1 : ℂ))) 2 μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (indicator_mem Q hQ μ).eLpNorm_lt_top.ne) he
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]

 def globalAvgCLM : ContinuousMap X ℂ →L[ℂ] Lp ℂ 2 μ :=
  (globalAvgLinear Q hQ horbit hact μ).mkContinuous ‖(indicator_mem Q hQ μ).toLp _‖
    (globalAvgLinear_bound Q hQ horbit hact μ)

private lemma globalAvgCLM_matches (f : ContinuousMap X ℂ) (u : Y → ℂ)
    (hf : ∀ x, f x = u (Q x)) :
    (globalAvgCLM Q hQ horbit hact μ f : Y → ℂ) =ᵐ[μ] (Set.range Q).indicator u := by
  filter_upwards [MemLp.coeFn_toLp (globalAvg_memLp Q hQ horbit hact μ f)] with y hy
  change ((globalAvg_memLp Q hQ horbit hact μ f).toLp _) y = _
  rw [hy]
  by_cases h : y ∈ Set.range Q
  · simp only [globalAvg, dite_eq_left h, Set.indicator_of_mem h]
    have hqg : ∀ g : G, Q (g • Function.surjInv (Set.rangeFactorization_surjective (f := Q)) ⟨y,h⟩) = y := by
      intro g
      calc Q (g • Function.surjInv (Set.rangeFactorization_surjective (f := Q)) ⟨y,h⟩) =
          Q (Function.surjInv (Set.rangeFactorization_surjective (f := Q)) ⟨y,h⟩) :=
            (horbit _ _).mpr ⟨g⁻¹, inv_smul_smul g _⟩
        _ = y := congrArg Subtype.val (Function.surjInv_eq (Set.rangeFactorization_surjective (f := Q)) ⟨y,h⟩)
    simp_rw [hf, hqg]
    have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hn]
  · simp [globalAvg, h]
end CompactZeroExtension

section FiniteAverage
variable {X B G : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
  [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [Group G] [Fintype G] [MulAction G X]
variable (Q : X → B) (hQ : Continuous Q) (hsurj : Function.Surjective Q)
  (horbit : ∀ x y, Q x = Q y ↔ ∃ g : G, g • x = y)
  (hact : ∀ g : G, Continuous (fun x : X => g • x))

 def average (f : ContinuousMap X ℂ) (x : X) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g • x)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X] in
private theorem average_invariant (f : ContinuousMap X ℂ) (g : G) (x : X) :
    average (G := G) f (g • x) = average (G := G) f x := by
  unfold average
  congr 1
  simp_rw [← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)

omit [MeasurableSpace X] [BorelSpace X] [PolishSpace X] in
private theorem average_bound (f : ContinuousMap X ℂ) (x : X) :
    ‖average (G := G) f x‖ ≤ ‖f‖ := by
  have hn : (Fintype.card G : ℝ) > 0 := by exact_mod_cast Fintype.card_pos
  calc
    ‖average (G := G) f x‖ = (Fintype.card G : ℝ)⁻¹ * ‖∑ g : G, f (g • x)‖ := by
      simp [average]
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f (g • x)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖f‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      exact Finset.sum_le_sum (fun g _ => ContinuousMap.norm_coe_le_norm f _)
    _ = ‖f‖ := by simp [ne_of_gt hn]

 def descendedAverage (f : ContinuousMap X ℂ) (b : B) : ℂ :=
  average (G := G) f (Function.surjInv hsurj b)

include horbit in
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
  [TopologicalSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] in
private theorem descendedAverage_apply (f : ContinuousMap X ℂ) (x : X) :
    descendedAverage (G := G) Q hsurj f (Q x) = average (G := G) f x := by
  obtain ⟨g, hg⟩ := (horbit x (Function.surjInv hsurj (Q x))).mp
    (Function.surjInv_eq hsurj (Q x)).symm
  rw [descendedAverage, ← hg, average_invariant]

include hQ horbit hact in
private theorem descendedAverage_measurable (f : ContinuousMap X ℂ) :
    Measurable (descendedAverage (G := G) Q hsurj f) := by
  have hm : Measurable (average (G := G) f) := by
    unfold average
    exact measurable_const.mul (Finset.measurable_sum _ (fun g _ =>
      (f.continuous.comp (hact g)).measurable))
  apply (hQ.measurable.measurable_comp_iff_of_surjective hsurj).mp
  convert hm using 1
  funext x
  exact descendedAverage_apply Q hsurj horbit f x

variable (μ : Measure B) [IsFiniteMeasure μ]

include hQ horbit hact in
 theorem descendedAverage_memLp (f : ContinuousMap X ℂ) :
    MemLp (descendedAverage (G := G) Q hsurj f) 2 μ := by
  apply MemLp.of_bound (descendedAverage_measurable Q hQ hsurj horbit hact f).aestronglyMeasurable ‖f‖
  exact Filter.Eventually.of_forall (fun b => average_bound (G := G) f _)

 def averageLinear : ContinuousMap X ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (descendedAverage_memLp Q hQ hsurj horbit hact μ f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (descendedAverage_memLp Q hQ hsurj horbit hact μ (f+g)),
      MemLp.coeFn_toLp (descendedAverage_memLp Q hQ hsurj horbit hact μ f),
      MemLp.coeFn_toLp (descendedAverage_memLp Q hQ hsurj horbit hact μ g),
      Lp.coeFn_add ((descendedAverage_memLp Q hQ hsurj horbit hact μ f).toLp _)
        ((descendedAverage_memLp Q hQ hsurj horbit hact μ g).toLp _)] with b hfg hf hg hadd
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hfg, hf, hg]
    simp [descendedAverage, average, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (descendedAverage_memLp Q hQ hsurj horbit hact μ (c • f)),
      MemLp.coeFn_toLp (descendedAverage_memLp Q hQ hsurj horbit hact μ f),
      Lp.coeFn_smul c ((descendedAverage_memLp Q hQ hsurj horbit hact μ f).toLp _)] with b hcf hf hsmul
    simp only [RingHom.id_apply]
    rw [hsmul]
    simp only [Pi.smul_apply]
    rw [hcf, hf]
    simp [descendedAverage, average, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

 theorem averageLinear_bound (f : ContinuousMap X ℂ) :
    ‖averageLinear Q hQ hsurj horbit hact μ f‖ ≤
      (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * ‖f‖ := by
  apply Lp.norm_le_of_ae_bound (norm_nonneg f)
  filter_upwards [MemLp.coeFn_toLp (descendedAverage_memLp Q hQ hsurj horbit hact μ f)] with b hb
  change ‖((descendedAverage_memLp Q hQ hsurj horbit hact μ f).toLp _) b‖ ≤ ‖f‖
  rw [hb]
  exact average_bound (G := G) f _

def compactFiniteOrbitAverageToLp : ContinuousMap X ℂ →L[ℂ] Lp ℂ 2 μ :=
  (averageLinear Q hQ hsurj horbit hact μ).mkContinuous
    ((measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹)
    (averageLinear_bound Q hQ hsurj horbit hact μ)

theorem compactFiniteOrbitAverageToLp_ae (f : ContinuousMap X ℂ) :
    (compactFiniteOrbitAverageToLp Q hQ hsurj horbit hact μ f : B → ℂ) =ᵐ[μ]
      fun b => (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (g • Function.surjInv hsurj b) :=
  MemLp.coeFn_toLp (descendedAverage_memLp Q hQ hsurj horbit hact μ f)

theorem compactFiniteOrbitAverageToLp_norm_le :
    ‖compactFiniteOrbitAverageToLp Q hQ hsurj horbit hact μ‖ ≤
      (measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ := by
  apply LinearMap.mkContinuous_norm_le
  exact Real.rpow_nonneg (NNReal.coe_nonneg _) _

theorem compactFiniteOrbitAverageToLp_matches (f : ContinuousMap X ℂ) (u : B → ℂ)
    (hf : ∀ x, f x = u (Q x)) :
    (compactFiniteOrbitAverageToLp Q hQ hsurj horbit hact μ f : B → ℂ) =ᵐ[μ] u := by
  filter_upwards [compactFiniteOrbitAverageToLp_ae Q hQ hsurj horbit hact μ f] with b hb
  rw [hb]
  have hqg : ∀ g : G, Q (g • Function.surjInv hsurj b) = b := by
    intro g
    calc Q (g • Function.surjInv hsurj b) = Q (Function.surjInv hsurj b) :=
          (horbit _ _).mpr ⟨g⁻¹, inv_smul_smul g _⟩
      _ = b := Function.surjInv_eq hsurj b
  simp_rw [hf, hqg]
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hn]
end FiniteAverage

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem compact_root_scalar_formula (a : ActualChart (U := U) (H := H))
    (v : Sections F ζ hζ U R P H) (ε : rootsOfUnity 3 F) (x : KPContCotangentActualOverlap.M F) :
    (scalarRepresentative F ζ hζ U R P H v).val
      (Quotient.mk (coveredRelation F ζ hζ U)
        (labeledA (placeEquiv F ζ hζ) x,
         KPCuspGenuineMonodromy.central F ζ hζ ε * (H.atlas U).representative a.component)) =
      (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * (isotropyChart a).coefficient v x := by
  have he := KPContSectorScalarLineAlgebra.S_apply F ζ hζ U R P H
    (scalarRepresentative F ζ hζ U R P H v) a.component
    (labeledA (placeEquiv F ζ hζ) x)
  have hS : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
      (scalarRepresentative F ζ hζ U R P H v) = v :=
    (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply v
  have hg := (scalarRepresentative F ζ hζ U R P H v).property ε
    (Quotient.mk (coveredRelation F ζ hζ U)
      (labeledA (placeEquiv F ζ hζ) x, (H.atlas U).representative a.component))
  rw [z_mk] at hg
  rw [hg, ← he, hS]
  simp [LiftedChart.coefficient, isotropyChart, ChartKind.representative, chi_coe]

local instance : TopologicalSpace (rootsOfUnity 3 F) := ⊥
local instance : DiscreteTopology (rootsOfUnity 3 F) := ⟨rfl⟩
local instance : MeasurableSpace (rootsOfUnity 3 F) := ⊤
local instance : BorelSpace (rootsOfUnity 3 F) := ⟨(borel_eq_top_of_discrete).symm⟩

@[instance_reducible]  def rootAction (a : ActualChart (U := U) (H := H))
    (C : Set (KPContCotangentActualOverlap.M F)) (hI : ∀ g : Gamma a, (isotropyArrow a g).psi '' C = C) :
    MulAction (Gamma a) (rootsOfUnity 3 F × C) where
  smul g p := (p.1 * g.val.2⁻¹, ⟨(isotropyArrow a g).psi p.2.val, by
    have hh := Set.mem_image_of_mem (isotropyArrow a g).psi p.2.property
    exact (congrArg (fun D : Set (KPContCotangentActualOverlap.M F) => (isotropyArrow a g).psi p.2.val ∈ D) (hI g)).mp hh⟩)
  one_smul p := by
    apply Prod.ext
    · change p.1 * (1 : rootsOfUnity 3 F)⁻¹ = p.1
      simp
    · apply Subtype.ext
      exact (gammaMulAction a).one_smul p.2.val
  mul_smul g h p := by
    apply Prod.ext
    · change p.1 * (g.val.2 * h.val.2)⁻¹ = (p.1*h.val.2⁻¹)*g.val.2⁻¹
      group
    · apply Subtype.ext
      exact (gammaMulAction a).mul_smul g h p.2.val

private lemma psi_cont (a : ActualChart (U := U) (H := H)) (g : Gamma a) :
    Continuous (isotropyArrow a g).psi := by
  have hA : Continuous (labeledA (placeEquiv F ζ hζ)) := by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  have hAi : Continuous (labeledAInv (placeEquiv F ζ hζ)) := by
    apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
    exact continuous_pi (fun k => continuous_apply _)
  change Continuous (fun x => labeledAInv (placeEquiv F ζ hζ)
    ((1⁻¹ * g.val.1.val.val * 1) • labeledA (placeEquiv F ζ hζ) x))
  exact hAi.comp ((KPCuspSiegel.continuous_action F _).comp hA)

private lemma rootAction_cont (a : ActualChart (U := U) (H := H))
    (C : Set (KPContCotangentActualOverlap.M F)) (hI : ∀ g : Gamma a, (isotropyArrow a g).psi '' C = C) (g : Gamma a) :
    Continuous ((rootAction a C hI).smul g) := by
  apply Continuous.prodMk
  · exact continuous_fst.mul continuous_const
  · exact ((psi_cont a g).comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _

 def rawRootMap (a : ActualChart (U := U) (H := H)) (C : Set (KPContCotangentActualOverlap.M F)) :
    rootsOfUnity 3 F × C → CoveredSpherical F ζ hζ U := fun p =>
  Quotient.mk (coveredRelation F ζ hζ U)
    (labeledA (placeEquiv F ζ hζ) p.2.val,
     KPCuspGenuineMonodromy.central F ζ hζ p.1 * (H.atlas U).representative a.component)

private lemma rawRootMap_cont (a : ActualChart (U := U) (H := H)) (C : Set (KPContCotangentActualOverlap.M F)) :
    Continuous (rawRootMap a C) := by
  apply continuous_quotient_mk'.comp
  apply Continuous.prodMk
  · have hA : Continuous (labeledA (placeEquiv F ζ hζ)) := by
      apply continuous_pi
      intro k
      exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
    exact hA.comp (continuous_subtype_val.comp continuous_snd)
  · apply Continuous.mul _ continuous_const
    exact (continuous_of_discreteTopology).comp continuous_fst

 def rootCoefficient (a : ActualChart (U := U) (H := H))
    (C : Set (KPContCotangentActualOverlap.M F)) (f : ContinuousMap C ℂ) : ContinuousMap (rootsOfUnity 3 F × C) ℂ where
  toFun p := (KPCuspGenuineMonodromy.chi F ζ hζ p.1 : ℂ) * f p.2
  continuous_toFun := by
    apply Continuous.mul _ (f.continuous.comp continuous_snd)
    exact (continuous_of_discreteTopology : Continuous (fun e : rootsOfUnity 3 F =>
      (KPCuspGenuineMonodromy.chi F ζ hζ e : ℂ))).comp continuous_fst

theorem one_chart_compact_coefficient_averaging_source (a : ActualChart (U := U) (H := H))
    (C : Set (KPContCotangentActualOverlap.M F)) (hC : IsCompact C) (hD : C ⊆ omega a)
    (hI : ∀ g : Gamma a, (isotropyArrow a g).psi '' C = C) :
    letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    ∃ T : ContinuousMap C ℂ →L[ℂ] KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U,
      (∀ f, ∀ᵐ x ∂coveredMeasure F ζ hζ R U,
        KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x ∉ q a '' C → T f x = 0) ∧
      ∀ (v : Sections F ζ hζ U R P H) (f : ContinuousMap C ℂ),
        (∀ x : C, f x = (isotropyChart a).coefficient v x.val) →
      ∀ b : BorelL2Sections F ζ hζ U R P H, b.val = v →
        (T f : KPContSectorCoveredQuotientVocabulary.CoveredSpherical F ζ hζ U → ℂ) =ᵐ[
          coveredMeasure F ζ hζ R U]
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U ⁻¹' (q a '' C)).indicator
          (scalarRepresentative F ζ hζ U R P H v).val := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  letI : Finite (Gamma a) := finite_Gamma a
  letI : Fintype (Gamma a) := Fintype.ofFinite _
  letI : MulAction (Gamma a) (rootsOfUnity 3 F × C) := rootAction a C hI
  letI : IsFiniteMeasureOnCompacts (coveredMeasure F ζ hζ R U) :=
    KPContSectorFixedMeasureLocalFiniteness.coveredMeasure_finiteOnCompacts F ζ hζ R U
  have geom := compact_root_chart_geometry_source a C hC hD hI
  change Set.range (rawRootMap a C) = _ ∧ _ at geom
  have horbit : ∀ p r : rootsOfUnity 3 F × C, rawRootMap a C p = rawRootMap a C r ↔
      ∃ g : Gamma a, (rootAction a C hI).smul g p = r := by
    intro p r
    change rawRootMap a C p = rawRootMap a C r ↔ _
    have hh := geom.2 p r
    change rawRootMap a C p = rawRootMap a C r ↔ _ at hh
    rw [hh]
    constructor
    · rintro ⟨g, hr, hx⟩
      exact ⟨g, Prod.ext hr.symm (Subtype.ext hx.symm)⟩
    · rintro ⟨g, he⟩
      exact ⟨g, (congrArg Prod.fst he).symm, (congrArg (fun p => p.2.val) he).symm⟩
  let L := globalAvgCLM (rawRootMap a C) (rawRootMap_cont a C) horbit
    (rootAction_cont a C hI) (coveredMeasure F ζ hζ R U)
  let J : ContinuousMap C ℂ →ₗ[ℂ] ContinuousMap (rootsOfUnity 3 F × C) ℂ :=
    { toFun := rootCoefficient a C
      map_add' := by intro f g; ext p; simp [rootCoefficient, mul_add]
      map_smul' := by intro c f; ext p; simp [rootCoefficient, smul_eq_mul, mul_left_comm] }
  have hJ : ∀ f, ‖J f‖ ≤ 1 * ‖f‖ := by
    intro f
    rw [one_mul]
    apply (ContinuousMap.norm_le (J f) (norm_nonneg f)).mpr
    intro p
    change ‖(KPCuspGenuineMonodromy.chi F ζ hζ p.1 : ℂ) * f p.2‖ ≤ _
    rw [norm_mul, ← chi_coe, Circle.norm_coe, one_mul]
    exact ContinuousMap.norm_coe_le_norm f _
  let T := L.comp (J.mkContinuous 1 hJ)
  refine ⟨T, ?_, ?_⟩
  · intro f
    filter_upwards [MemLp.coeFn_toLp (globalAvg_memLp (rawRootMap a C) (rawRootMap_cont a C)
      horbit (rootAction_cont a C hI) (coveredMeasure F ζ hζ R U) (rootCoefficient a C f))] with x hx
    intro hnot
    change ((globalAvg_memLp (rawRootMap a C) (rawRootMap_cont a C)
      horbit (rootAction_cont a C hI) (coveredMeasure F ζ hζ R U) (rootCoefficient a C f)).toLp _) x = 0
    rw [hx]
    have hn : x ∉ Set.range (rawRootMap a C) := by rw [geom.1]; exact hnot
    simp [globalAvg, hn]
  · intro v f hf b hb
    have hh := globalAvgCLM_matches (rawRootMap a C) (rawRootMap_cont a C) horbit
      (rootAction_cont a C hI) (coveredMeasure F ζ hζ R U) (rootCoefficient a C f)
      (scalarRepresentative F ζ hζ U R P H v).val (fun p => by
        change (KPCuspGenuineMonodromy.chi F ζ hζ p.1 : ℂ) * f p.2 = _
        rw [hf]
        exact (compact_root_scalar_formula a v p.1 p.2.val).symm)
    change (L (rootCoefficient a C f) : CoveredSpherical F ζ hζ U → ℂ) =ᵐ[_] _
    rw [geom.1] at hh
    exact hh

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJets.FiniteCoefficientReconstruction
section






noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

section Cut
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
 def cutLinear : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)
  map_add' f g := by
    have he : S.indicator ((f+g : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        S.indicator ((f : X → ℂ) + (g : X → ℂ)) := (Lp.coeFn_add f g).indicator
    have ht := (((Lp.memLp (f+g)).indicator hS.nullMeasurableSet).toLp_congr
      (((Lp.memLp f).indicator hS.nullMeasurableSet).add ((Lp.memLp g).indicator hS.nullMeasurableSet))
      (he.trans (Filter.Eventually.of_forall (fun x => by by_cases hx : x ∈ S <;> simp [hx, Pi.add_apply]))))
    exact ht.trans (MemLp.toLp_add _ _)
  map_smul' c f := by
    have he : S.indicator ((c • f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        S.indicator (c • (f : X → ℂ)) := (Lp.coeFn_smul c f).indicator
    have ht := (((Lp.memLp (c • f)).indicator hS.nullMeasurableSet).toLp_congr
      (((Lp.memLp f).indicator hS.nullMeasurableSet).const_smul c)
      (he.trans (Filter.Eventually.of_forall (fun x => by by_cases hx : x ∈ S <;> simp [hx, Pi.smul_apply, smul_eq_mul]))))
    exact ht.trans (MemLp.toLp_const_smul c _)
include hS in
 lemma cut_bound (f : Lp ℂ 2 μ) : ‖cutLinear μ S hS f‖ ≤ 1 * ‖f‖ := by
  change ‖((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _‖ ≤ _
  rw [Lp.norm_toLp, one_mul, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top f).ne (eLpNorm_indicator_le f hS.nullMeasurableSet)
 def cutLp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (cutLinear μ S hS).mkContinuous 1 (cut_bound μ S hS)
private lemma cutLp_ae (f : Lp ℂ 2 μ) : (cutLp μ S hS f : X → ℂ) =ᵐ[μ] S.indicator (f : X → ℂ) := by
  change (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator (f : X → ℂ)) : X → ℂ) =ᵐ[μ] _
  exact @MemLp.coeFn_toLp X ℂ _ 2 μ _ (S.indicator (f : X → ℂ)) ((Lp.memLp f).indicator hS.nullMeasurableSet)

end Cut

 theorem finite_compact_lifts
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] (K : Set Y) (hK : IsCompact K)
    (m : ℕ) (D : Fin m → Set X) (Q : Fin m → X → Y)
    (hD : ∀ i, IsOpen (D i)) (hQ : ∀ i, IsOpenMap (Q i))
    (hcov : K ⊆ ⋃ i, Q i '' D i) :
    ∃ C : Fin m → Set X, (∀ i, IsCompact (C i)) ∧
      (∀ i, C i ⊆ D i) ∧ K ⊆ ⋃ i, Q i '' C i := by
  have hlocal : ∀ y : K, ∃ i : Fin m, ∃ (C : Set X),
      IsCompact C ∧ C ⊆ D i ∧ y.val ∈ Q i '' interior C := by
    intro y
    obtain ⟨i, x, hx, hxy⟩ := Set.mem_iUnion.mp (hcov y.property)
    obtain ⟨C, hCn, hCD, hCc⟩ := local_compact_nhds ((hD i).mem_nhds hx)
    exact ⟨i, C, hCc, hCD, x, mem_interior_iff_mem_nhds.mpr hCn, hxy⟩
  choose idx C hCc hCD hCy using hlocal
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K => Q (idx y) '' interior (C y))
    (fun y => hQ (idx y) _ isOpen_interior) (fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hCy ⟨y, hy⟩⟩)
  refine ⟨fun i => ⋃ y ∈ t.filter (fun y => idx y = i), C y, ?_, ?_, ?_⟩
  · intro i
    exact (t.filter (fun y => idx y = i)).finite_toSet.isCompact_biUnion
      (fun y _ => hCc y)
  · intro i x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
    have he : idx y = i := (Finset.mem_filter.mp hy).2
    exact he ▸ hCD y hxy
  · intro y hy
    obtain ⟨p, hp, x, hx, hxy⟩ := Set.mem_iUnion₂.mp (ht hy)
    refine Set.mem_iUnion.mpr ⟨idx p, x, ?_, hxy⟩
    exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩,
      interior_subset hx⟩

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 def labeledHomeomorph : KPContCotangentActualOverlap.M F ≃ₜ KPCuspGenuineMonodromy.SymmetricSpace F where
  toFun := labeledA (placeEquiv F ζ hζ)
  invFun := labeledAInv (placeEquiv F ζ hζ)
  left_inv x := by simp [labeledA, labeledAInv]
  right_inv x := by funext k; simp [labeledA, labeledAInv]
  continuous_toFun := by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  continuous_invFun := by
    apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
    exact continuous_pi (fun k => continuous_apply _)

private theorem chart_q_open (a : ActualChart (U := U) (H := H)) :
    IsOpenMap (q a) := by
  have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
      fun x => (H.atlas U).components ⟨a.component, x⟩ := by
    funext x
    exact ((H.atlas U).components_formula a.component x).symm
  have hc : IsOpenEmbedding (KPFiniteCuspAtlas.componentMap F ζ hζ U
      ((H.atlas U).representative a.component)) := by
    rw [he]
    exact (H.atlas U).components.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
  have hp : IsOpenMap (KPCuspSiegel.projection F
      (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)) := by
    letI : ContinuousConstSMul (KPContSectorPhaseComponentCharts.Component F ζ hζ U R P H a.component)
        (KPCuspGenuineMonodromy.SymmetricSpace F) :=
      ⟨fun g => KPCuspSiegel.continuous_action F g.val⟩
    exact isOpenMap_quotient_mk'_mul
  exact hc.isOpenMap.comp (hp.comp (labeledHomeomorph (ζ := ζ) (hζ := hζ)).isOpenMap)

theorem finite_actual_compact_lifts
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (m : ℕ) (charts : Fin m → ActualChart (U := U) (H := H))
    (cover : K ⊆ ⋃ i, (charts i).baseDomain) :
    ∃ (C : Fin m → Set (KPContCotangentActualOverlap.M F)) (hC : ∀ i, IsCompact (C i)),
      (∀ i, C i ⊆ omega (charts i)) ∧ K ⊆ ⋃ i, q (charts i) '' C i := by
  have hc : K ⊆ ⋃ i, q (charts i) '' omega (charts i) := by
    intro y hy
    obtain ⟨i, x, hx⟩ := Set.mem_iUnion.mp (cover hy)
    refine Set.mem_iUnion.mpr ⟨i, labeledAInv (placeEquiv F ζ hζ) x.val, ?_, ?_⟩
    · change labeledA (placeEquiv F ζ hζ) (labeledAInv (placeEquiv F ζ hζ) x.val) ∈ (charts i).domain
      change (labeledHomeomorph (ζ := ζ) (hζ := hζ))
        ((labeledHomeomorph (ζ := ζ) (hζ := hζ)).symm x.val) ∈ (charts i).domain
      rw [Homeomorph.apply_symm_apply]
      exact x.property
    · change q (charts i) ((labeledHomeomorph (ζ := ζ) (hζ := hζ)).symm x.val) = y
      change KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative (charts i).component)
        (KPCuspSiegel.projection F _ ((labeledHomeomorph (ζ := ζ) (hζ := hζ))
          ((labeledHomeomorph (ζ := ζ) (hζ := hζ)).symm x.val))) = y
      rw [Homeomorph.apply_symm_apply]
      exact hx
  obtain ⟨C, hC, hD, hcov⟩ := finite_compact_lifts K hK m (fun i => omega (charts i))
    (fun i => q (charts i)) (fun i => (charts i).domain_open.preimage
      (labeledHomeomorph (ζ := ζ) (hζ := hζ)).continuous) (fun i => chart_q_open (charts i)) hc
  exact ⟨C, hC, hD, hcov⟩

private theorem gamma_continuous (a : ActualChart (U := U) (H := H))
    (g : Gamma a) : Continuous ((isotropyArrow a g).psi) := by
  have hA : Continuous (labeledA (placeEquiv F ζ hζ)) := by
    apply continuous_pi
    intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  have hAi : Continuous (labeledAInv (placeEquiv F ζ hζ)) := by
    apply (CotangentLogCoframe.A (d F)).symm.continuous.comp
    exact continuous_pi (fun k => continuous_apply _)
  have he : (isotropyArrow a g).psi = fun x => labeledAInv (placeEquiv F ζ hζ)
      ((g.val.1.val : KPCuspArithmetic.PGL2 F) • labeledA (placeEquiv F ζ hζ) x) := by
    funext x
    change coordinateMap (isotropyChart a) (isotropyChart a) g.val.1.val x = _
    simp [coordinateMap, isotropyChart, ChartKind.representative]
  rw [he]
  exact hAi.comp ((KPCuspSiegel.continuous_action F _).comp hA)

private theorem finite_invariant_compact_lift
    (a : ActualChart (U := U) (H := H)) (C : Set (KPContCotangentActualOverlap.M F)) (hC : IsCompact C)
    (hD : C ⊆ omega a) :
    ∃ D : Set (KPContCotangentActualOverlap.M F), IsCompact D ∧ D ⊆ omega a ∧ C ⊆ D ∧
      ∀ g : Gamma a, (isotropyArrow a g).psi '' D = D := by
  letI : Finite (Gamma a) := finite_Gamma a
  letI : MulAction (Gamma a) (KPContCotangentActualOverlap.M F) := gammaMulAction a
  let D := ⋃ g : Gamma a, (isotropyArrow a g).psi '' C
  have hone : ∀ x, (isotropyArrow a 1).psi x = x := (gammaMulAction a).one_smul
  have hmul : ∀ (g h : Gamma a) x, (isotropyArrow a (g*h)).psi x =
      (isotropyArrow a g).psi ((isotropyArrow a h).psi x) := (gammaMulAction a).mul_smul
  refine ⟨D, isCompact_iUnion (fun g => hC.image (gamma_continuous a g)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    exact KPContActualCotangentMeasurableFamilies.isotropy_mem a g y (hD hy)
  · intro x hx
    refine Set.mem_iUnion.mpr ⟨1, x, hx, hone x⟩
  · intro g
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨g*h, z, hz, hmul g h z⟩
    · intro hx
      refine ⟨(isotropyArrow a g⁻¹).psi x, ?_, ?_⟩
      · obtain ⟨h, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨g⁻¹*h, z, hz, hmul g⁻¹ h z⟩
      · rw [← hmul, mul_inv_cancel, hone]

theorem finite_actual_invariant_compact_lifts
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (m : ℕ) (charts : Fin m → ActualChart (U := U) (H := H))
    (cover : K ⊆ ⋃ i, (charts i).baseDomain) :
    ∃ (C : Fin m → Set (KPContCotangentActualOverlap.M F)) (hC : ∀ i, IsCompact (C i)),
      (∀ i, C i ⊆ omega (charts i)) ∧
      (∀ i (g : Gamma (charts i)), (isotropyArrow (charts i) g).psi '' C i = C i) ∧
      K ⊆ ⋃ i, q (charts i) '' C i := by
  obtain ⟨C, hC, hD, hcov⟩ := finite_actual_compact_lifts K hK m charts cover
  choose D hDc hDd hDC hDi using fun i => finite_invariant_compact_lift (charts i) (C i) (hC i) (hD i)
  refine ⟨D, hDc, hDd, hDi, ?_⟩
  intro y hy
  obtain ⟨i, x, hx, hxy⟩ := Set.mem_iUnion.mp (hcov hy)
  exact Set.mem_iUnion.mpr ⟨i, x, hDC i hx, hxy⟩

private lemma continuous_chartQ (a : ActualChart (U := U) (H := H)) : Continuous (q a) := by
  have he : KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component) =
      fun x => (H.atlas U).components ⟨a.component,x⟩ := by
    funext x; exact ((H.atlas U).components_formula a.component x).symm
  have hc : Continuous (KPFiniteCuspAtlas.componentMap F ζ hζ U ((H.atlas U).representative a.component)) := by
    rw [he]; exact (H.atlas U).components.continuous.comp continuous_sigmaMk
  have hA : Continuous (labeledA (placeEquiv F ζ hζ)) := by
    apply continuous_pi; intro k
    exact (continuous_apply _).comp (CotangentLogCoframe.A (d F)).continuous
  exact hc.comp (continuous_quotient_mk'.comp hA)

private lemma lp_finsetSum_ae {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {I : Type*} (t : Finset I) (f : I → Lp ℂ 2 μ) :
    (∑ i ∈ t, f i : Lp ℂ 2 μ) =ᵐ[μ] (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 μ
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (Lp.coeFn_add _ _).trans ((Filter.EventuallyEq.refl _ _).add ih)

private lemma partition_sum {X : Type*} (m : ℕ) (A : Fin m → Set X) (u : X → ℂ) (x : X) :
    ∑ i : Fin m, (disjointed A i).indicator u x = (⋃ i, A i).indicator u x := by
  classical
  by_cases hx : x ∈ ⋃ i, A i
  · have hd : x ∈ ⋃ i, disjointed A i := by rwa [iUnion_disjointed]
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
    rw [Set.indicator_of_mem hx]
    rw [← Set.indicator_of_mem hi u]
    apply Finset.sum_eq_single i
    · intro j _ hji
      have hj : x ∉ disjointed A j := by
        intro hj
        exact Set.disjoint_left.mp (disjoint_disjointed A hji) hj hi
      simp [hj]
    · simp
  · rw [Set.indicator_of_notMem hx]
    apply Finset.sum_eq_zero
    intro i _
    have hn : x ∉ disjointed A i := fun h => hx (Set.mem_iUnion.mpr ⟨i, disjointed_subset A i h⟩)
    simp [hn]

theorem finite_compact_coefficient_reconstruction_source
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (m : ℕ) (charts : Fin m → ActualChart (U := U) (H := H))
    (cover : K ⊆ ⋃ i, (charts i).baseDomain) :
    ∃ (C : Fin m → Set (KPContCotangentActualOverlap.M F)) (hC : ∀ i, IsCompact (C i)),
      (∀ i, C i ⊆ omega (charts i)) ∧
      K ⊆ ⋃ i, q (charts i) '' C i ∧
      (letI : ∀ i, CompactSpace (C i) := fun i => isCompact_iff_compactSpace.mp (hC i)
       ∃ T : ((i : Fin m) → ContinuousMap (C i) ℂ) →L[ℂ]
         KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U,
       ∀ (v : Sections F ζ hζ U R P H),
         IsSmoothSections F ζ hζ U R P H v →
         tsupport (sectionNorm F ζ hζ U R P H v) ⊆ K →
       ∀ (f : (i : Fin m) → ContinuousMap (C i) ℂ),
         (∀ i (x : C i), f i x = (isotropyChart (charts i)).coefficient v x.val) →
       ∀ b : BorelL2Sections F ζ hζ U R P H, b.val = v →
         T f = (toSector F ζ hζ U R P H b :
           KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U)) := by
  obtain ⟨C,hC,hD,hI,hcov⟩ := finite_actual_invariant_compact_lifts K hK m charts cover
  letI : ∀ i, CompactSpace (C i) := fun i => isCompact_iff_compactSpace.mp (hC i)
  choose T hT0 hT using fun i => one_chart_compact_coefficient_averaging_source (charts i) (C i) (hC i) (hD i) (hI i)
  let A : Fin m → Set (KPFiniteCuspAtlas.rawXU F ζ hζ U) := fun i => q (charts i) '' C i
  have hA : ∀ i, MeasurableSet (A i) := fun i => ((hC i).image (continuous_chartQ (charts i))).isClosed.measurableSet
  let S : Fin m → Set (CoveredSpherical F ζ hζ U) := fun i =>
    KPContSectorCoveredQuotientVocabulary.q F ζ hζ U ⁻¹' disjointed A i
  have hS : ∀ i, MeasurableSet (S i) := by
    intro i
    apply (KPContSectorQuotientRelationsComparison.q_continuous F ζ hζ U).measurable
    rw [disjointed_eq_inter_compl]
    exact (hA i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hA j).compl)
  let L : ((i : Fin m) → ContinuousMap (C i) ℂ) →L[ℂ] KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U :=
    ∑ i : Fin m, ((cutLp (coveredMeasure F ζ hζ R U) (S i) (hS i)).comp (T i)).comp (ContinuousLinearMap.proj i)
  refine ⟨C,hC,hD,hcov,L,?_⟩
  intro v hv hs f hf b hb
  have hi : ∀ i, (cutLp (coveredMeasure F ζ hζ R U) (S i) (hS i) (T i (f i)) : CoveredSpherical F ζ hζ U → ℂ) =ᵐ[
      coveredMeasure F ζ hζ R U] (S i).indicator (scalarRepresentative F ζ hζ U R P H v).val := by
    intro i
    have h1 := cutLp_ae (coveredMeasure F ζ hζ R U) (S i) (hS i) (T i (f i))
    have h2 := (hT i v (f i) (hf i) b hb).indicator (s := S i)
    refine h1.trans (h2.trans (Filter.Eventually.of_forall ?_))
    intro x
    by_cases hx : x ∈ S i
    · have ha : KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x ∈ A i := disjointed_subset A i hx
      simp [hx, ha, A]
    · simp [hx]
  apply Lp.ext
  have hsum := lp_finsetSum_ae (coveredMeasure F ζ hζ R U) Finset.univ
    (fun i => cutLp (coveredMeasure F ζ hζ R U) (S i) (hS i) (T i (f i)))
  have hmatch := Filter.eventually_all.mpr hi
  have hb' := MemLp.coeFn_toLp (representative_memLp F ζ hζ U R P H b)
  filter_upwards [hsum, hmatch, hb'] with x hsum hmatch hb'
  change (L f : CoveredSpherical F ζ hζ U → ℂ) x = _
  have hL : L f = ∑ i : Fin m, cutLp (coveredMeasure F ζ hζ R U) (S i) (hS i) (T i (f i)) := by simp [L]
  rw [hL, hsum]
  simp_rw [hmatch]

  have pp : ∑ i : Fin m, (S i).indicator (scalarRepresentative F ζ hζ U R P H v).val x =
      (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U ⁻¹' (⋃ i, A i)).indicator
        (scalarRepresentative F ζ hζ U R P H v).val x := by
    simpa only [S, Set.indicator, Set.mem_preimage] using
      partition_sum m A (fun _ => (scalarRepresentative F ζ hζ U R P H v).val x)
        (KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x)
  rw [pp]
  change _ = ((representative_memLp F ζ hζ U R P H b).toLp _) x
  rw [hb']
  rw [hb]
  by_cases hx : KPContSectorCoveredQuotientVocabulary.q F ζ hζ U x ∈ ⋃ i, A i
  · exact Set.indicator_of_mem (show x ∈ KPContSectorCoveredQuotientVocabulary.q F ζ hζ U ⁻¹' (⋃ i, A i) from hx)
      (scalarRepresentative F ζ hζ U R P H v).val
  · have hz : (scalarRepresentative F ζ hζ U R P H v).val x = 0 := by
      have hnorm := sectionNorm_pullback F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H v) x
      have hSv : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H
          (scalarRepresentative F ζ hζ U R P H v) = v :=
        (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply v
      rw [hSv] at hnorm
      apply norm_eq_zero.mp
      rw [← hnorm]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      exact hx (hcov (hs hmem))
    simp [hx, hz]

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJets.SmoothSupportedSections
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology Filter

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

section ScalarCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem scalar_point_holomorphic (U : Set E) (O : Set ℂ) (f : ℂ → E → ℂ)
    (hh : ∀ (C : Set E) (hC : IsCompact C), C ⊆ U →
      ∀ (n : ℕ) (v : Fin n → E),
        letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
        ∃ j : ℂ → ContinuousMap C ℂ, DifferentiableOn ℂ j O ∧
          ∀ s ∈ O, ∀ x : C, j s x = iteratedFDerivWithin ℝ n (f s) U x.val v)
    (x : E) (hx : x ∈ U) : DifferentiableOn ℂ (fun s => f s x) O := by
  have hC : IsCompact ({x} : Set E) := isCompact_singleton
  letI : CompactSpace ({x} : Set E) := isCompact_iff_compactSpace.mp hC
  obtain ⟨j,hj,heq⟩ := hh {x} hC (Set.singleton_subset_iff.mpr hx) 0 (fun i => Fin.elim0 i)
  have hdiff := (ContinuousMap.evalCLM ℂ (⟨x, Set.mem_singleton x⟩ : ({x} : Set E))).differentiable.comp_differentiableOn hj
  apply hdiff.congr
  intro s hs
  simpa [iteratedFDerivWithin_zero_apply] using (heq s hs ⟨x, Set.mem_singleton x⟩).symm

private theorem scalar_jet_joint (U : Set E) (O : Set ℂ) (f : ℂ → E → ℂ)
    (hh : ∀ (C : Set E) (hC : IsCompact C), C ⊆ U →
      ∀ (n : ℕ) (v : Fin n → E),
        letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
        ∃ j : ℂ → ContinuousMap C ℂ, DifferentiableOn ℂ j O ∧
          ∀ s ∈ O, ∀ x : C, j s x = iteratedFDerivWithin ℝ n (f s) U x.val v)
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) (n : ℕ) (v : Fin n → E) :
    ContinuousOn (fun p : ℂ × E => iteratedFDerivWithin ℝ n (f p.1) U p.2 v) (O ×ˢ C) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨j,hj,heq⟩ := hh C hC hCU n v
  have hjoint : ContinuousOn (fun p : ℂ × C => j p.1 p.2) (O ×ˢ Set.univ) :=
    continuous_eval.comp_continuousOn ((hj.continuousOn.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ O ×ˢ (Set.univ : Set C)) => hp.1)).prodMk continuous_snd.continuousOn)
  apply continuousOn_iff_continuous_restrict.mpr
  let g : (O ×ˢ C) → ℂ × C := fun p => (p.val.1, ⟨p.val.2, p.property.2⟩)
  have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p => p.property.2))
  have hc : Continuous (fun p : (O ×ˢ C) => j p.val.1 ⟨p.val.2, p.property.2⟩) :=
    hjoint.comp_continuous hg (fun p => ⟨p.property.1, Set.mem_univ _⟩)
  apply hc.congr
  intro p
  exact heq p.val.1 p.property.1 ⟨p.val.2, p.property.2⟩
private theorem jet_constant_word (n : ℕ) (u : E → ℂ) (U : Set E) (hU : IsOpen U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (x : E) (hx : x ∈ U) (v : Fin n → E) :
    iteratedFDerivWithin ℝ n u U x v =
      RightFrame.PullbackWords.constantDirectionWord (List.ofFn v) u x := by
  rw [iteratedFDerivWithin_of_isOpen n hU hx]
  induction n generalizing x with
  | zero => simp [RightFrame.PullbackWords.constantDirectionWord,
      RightFrame.PullbackWords.directionalWord, iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [((hu x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := n) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) |>.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ n u y (Fin.tail v)) =ᶠ[𝓝 x]
        RightFrame.PullbackWords.constantDirectionWord (List.ofFn (Fin.tail v)) u :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy _
    rw [heq.fderiv_eq]
    simp only [List.ofFn_succ, RightFrame.PullbackWords.constantDirectionWord,
      RightFrame.PullbackWords.directionalWord]
    rfl

private theorem basis_word (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (w : List (Fin (Module.finrank ℝ E))) (u : E → ℂ) :
    RightFrame.PullbackWords.directionalWord (fun i _ => b i) w u =
      RightFrame.PullbackWords.constantDirectionWord (w.map b) u := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [RightFrame.PullbackWords.directionalWord, List.map_cons,
      RightFrame.PullbackWords.constantDirectionWord] at ih ⊢
    rw [ih]

theorem scalar_parameter_jet_smooth (U : Set E) (hU : IsOpen U) (O : Set ℂ) (hO : IsOpen O)
    (f : ℂ → E → ℂ) (hsp : ∀ s ∈ O, ContDiffOn ℝ (⊤ : ℕ∞) (f s) U)
    (hh : ∀ (C : Set E) (hC : IsCompact C), C ⊆ U →
      ∀ (n : ℕ) (v : Fin n → E),
        letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
        ∃ j : ℂ → ContinuousMap C ℂ, DifferentiableOn ℂ j O ∧
          ∀ s ∈ O, ∀ x : C, j s x = iteratedFDerivWithin ℝ n (f s) U x.val v)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => iteratedDerivWithin k (fun z => f z x) O s) U := by
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.mp hO s hs
  let r := ε/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hdisk : Metric.closedBall s r ⊆ O := fun z hz =>
    hεO (lt_of_le_of_lt hz (by change ε / 2 < ε; linarith))
  let b := Module.finBasis ℝ E
  have hj : ∀ (w : List (Fin (Module.finrank ℝ E))) (C : Set E), IsCompact C → C ⊆ U →
      ContinuousOn (fun p : ℂ × E => RightFrame.PullbackWords.directionalWord (fun i _ => b i) w (f p.1) p.2)
        (Metric.closedBall s r ×ˢ C) := by
    intro w C hC hCU
    have ht := scalar_jet_joint U O f hh C hC hCU (w.map b).length (w.map b).get
    apply (ht.mono (Set.prod_mono hdisk (Set.Subset.refl C))).congr
    intro p hp
    dsimp only
    rw [basis_word]
    have hword := (jet_constant_word _ _ U hU (hsp p.1 (hdisk hp.1)) _ (hCU hp.2) (w.map b).get).symm
    simpa only [List.ofFn_get] using hword
  have hc := RightFrame.CauchyCoefficient.coefficient_smooth U hU
    (fun i _ => b i) (fun _ => contDiffOn_const) (fun _ _ => ⟨b, fun _ => rfl⟩)
    O hO f s r hr hdisk hsp hj (fun x hx => scalar_point_holomorphic U O f hh x hx) k
  have heq (x : E) (hx : x ∈ U) :
      iteratedDerivWithin k (fun z => f z x) O s =
        (k.factorial : ℂ) * RightFrame.CauchyCoefficient.cauchyCoefficient f s r k x := by
    rw [iteratedDerivWithin_of_isOpen hO hs]
    have hf := (scalar_point_holomorphic U O f hh x hx).mono hdisk
    have hi := hf.circleIntegral_one_div_sub_center_pow_smul hr k
    have hkernel : (fun z => (z-s) ^ (-((k : ℤ)+1)) * f z x) =
        (fun z => (1 / (z-s) ^ (k+1)) • f z x) := by
      funext z
      rw [show -((k : ℤ)+1) = -((k+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      simp only [one_div, smul_eq_mul]
    unfold RightFrame.CauchyCoefficient.cauchyCoefficient
    rw [hkernel, hi, smul_eq_mul]
    have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    field_simp
  exact (contDiffOn_const.mul hc).congr (fun x hx => heq x hx)

end ScalarCalculus

def pointwiseJets (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ)
    (k : ℕ) (s : ℂ) : Sections F ζ hζ U R P H := fun i =>
  ⟨fun x => iteratedDerivWithin k (fun z => (w z i).val x) O s, by
    constructor
    · intro x ε hε
      have heq : (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ ε : ℂ) * (w z i).val x) =
          (fun z => (w z i).val x) := by
        funext z
        exact (w z i).property.1 x ε hε
      rw [← iteratedDerivWithin_const_mul_field, heq]
    · intro γ x
      have heq : (fun z => (w z i).val ((γ : KPCuspArithmetic.PGL2 F) • x)) =
          (fun z => (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line i).rho γ) : ℂ) * (w z i).val x) := by
        funext z
        exact (w z i).property.2 γ x
      dsimp only
      rw [heq, iteratedDerivWithin_const_mul_field]⟩

@[simp] theorem pointwiseJets_zero (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ) (s : ℂ) :
    pointwiseJets w O 0 s = w s := by
  funext i
  apply Subtype.ext
  simp [pointwiseJets]

@[simp] theorem pointwiseJets_apply (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ)
    (k : ℕ) (s : ℂ) (i) (x) :
    (pointwiseJets w O k s i).val x = iteratedDerivWithin k (fun z => (w z i).val x) O s := rfl

theorem pointwiseJets_frame (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ)
    (k : ℕ) (s : ℂ) (a : ActualChart (U := U) (H := H)) (x : KPContCotangentActualOverlap.M F) :
    (isotropyChart a).coefficient (pointwiseJets w O k s) x =
      iteratedDerivWithin k (fun z => (isotropyChart a).coefficient (w z) x) O s := by
  simp only [LiftedChart.coefficient, pointwiseJets_apply, iteratedDerivWithin_const_mul_field]

theorem pointwiseJets_support (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsClosed K)
    (hsupport : ∀ s ∈ O, tsupport (sectionNorm F ζ hζ U R P H (w s)) ⊆ K)
    (k : ℕ) (s : ℂ) (hs : s ∈ O) :
    tsupport (sectionNorm F ζ hζ U R P H (pointwiseJets w O k s)) ⊆ K := by
  apply closure_minimal _ hK
  intro b hb
  by_contra hbK
  let p := (H.atlas U).components.symm b
  obtain ⟨x, hx⟩ := Quotient.mk_surjective p.2
  have hbase : (H.atlas U).components ⟨p.1, Quotient.mk _ x⟩ = b := by
    rw [hx]
    exact (H.atlas U).components.apply_symm_apply b
  have hzero : Set.EqOn (fun z => (w z p.1).val x) (fun _ => (0 : ℂ)) O := by
    intro z hz
    apply norm_eq_zero.mp
    rw [← sectionNorm_component, hbase]
    exact image_eq_zero_of_notMem_tsupport (fun h => hbK (hsupport z hz h))
  have hz := iteratedDerivWithin_congr (n := k) hzero hs
  simp only [iteratedDerivWithin_fun_const_zero] at hz
  have hnorm : sectionNorm F ζ hζ U R P H (pointwiseJets w O k s) b = 0 := by
    rw [← hbase, sectionNorm_component, pointwiseJets_apply, hz, norm_zero]
  exact hb hnorm
private theorem labeledAInv_smooth (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F)) :
    ContDiff ℝ (⊤ : ℕ∞) (labeledAInv p) := by
  unfold labeledAInv
  apply (CotangentLogCoframe.A (d F)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro k
  exact contDiff_apply ℝ (fun _ => (ℂ × ℝ)) (p k)

private theorem action_smooth (g : KPCuspArithmetic.PGL2 F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : KPCuspGenuineMonodromy.SymmetricSpace F => g • x) := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  rw [← hG]
  have he : (fun x : KPCuspGenuineMonodromy.SymmetricSpace F =>
      (Matrix.ProjGenLinGroup.mk G : KPCuspArithmetic.PGL2 F) • x) = KPCuspSiegel.glAction F G := by
    funext x; exact KPCuspSiegel.action_mk F G x
  rw [he]
  exact (KPArch.productAction_contDiff (KPCuspLogShape.dimension F)
    (fun k => Matrix.GeneralLinearGroup.map (KPCusp.complexPlace F k).embedding G)).of_le le_top

private theorem labeledA_labeledAInv' (p : Fin (d F) ≃ Fin (KPCuspLogShape.dimension F))
    (x : KPCuspGenuineMonodromy.SymmetricSpace F) : labeledA p (labeledAInv p x) = x := by
  funext k
  simp [labeledA, labeledAInv]

private theorem chart_smooth_to_domain (v : Sections F ζ hζ U R P H)
    (a : ActualChart (U := U) (H := H))
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) ((isotropyChart a).coefficient v) (omega a)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (v a.component).val a.domain := by
  have hm : Set.MapsTo (labeledAInv (placeEquiv F ζ hζ)) a.domain (omega a) := by
    intro x hx
    simpa only [omega, Set.mem_preimage, labeledA_labeledAInv'] using hx
  have hh := hv.comp (labeledAInv_smooth (placeEquiv F ζ hζ)).contDiffOn hm
  apply hh.congr
  intro x hx
  simp only [Function.comp_apply, LiftedChart.coefficient, isotropyChart,
    ChartKind.representative, labeledA_labeledAInv', one_smul, map_one, Units.val_one, one_mul]

theorem finite_chart_smooth_sections (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U))
    (hK : IsClosed K) (v : Sections F ζ hζ U R P H)
    (hvK : tsupport (sectionNorm F ζ hζ U R P H v) ⊆ K)
    (m : ℕ) (charts : Fin m → ActualChart (U := U) (H := H))
    (hcover : K ⊆ ⋃ i, (charts i).baseDomain)
    (hv : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) ((isotropyChart (charts j)).coefficient v)
      (omega (charts j))) : IsSmoothSections F ζ hζ U R P H v := by
  intro i
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let b : KPFiniteCuspAtlas.rawXU F ζ hζ U := (H.atlas U).components ⟨i, Quotient.mk _ x⟩
  by_cases hbK : b ∈ K
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover hbK)
    obtain ⟨y, hy⟩ := hj
    have hxy : (H.atlas U).components ⟨(charts j).component, Quotient.mk _ y.val⟩ =
        (H.atlas U).components ⟨i, Quotient.mk _ x⟩ := by
      rw [(H.atlas U).components_formula]
      exact hy
    have hij : (charts j).component = i := congrArg Sigma.fst ((H.atlas U).components.injective hxy)
    subst i
    have hloc := chart_smooth_to_domain v (charts j) (hv j)
    have hq : (Quotient.mk _ y.val : KPCuspSiegel.OrbitQuotient F
        (KPCuspGenuineMonodromy.Component F ζ hζ U ((H.atlas U).representative (charts j).component))) =
        Quotient.mk _ x := by
      exact eq_of_heq (Sigma.mk.inj ((H.atlas U).components.injective hxy)).2
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact hq))
    have hlocAt := hloc.contDiffAt ((charts j).domain_open.mem_nhds y.property)
    rw [← hγ] at hlocAt
    have hcomp := hlocAt.comp x (action_smooth (γ : KPCuspArithmetic.PGL2 F)).contDiffAt
    let c : ℂ := (KPCuspGenuineMonodromy.chi F ζ hζ (((H.atlas U).line (charts j).component).rho γ) : ℂ)
    have hc : c ≠ 0 := Units.ne_zero _
    have hh := hcomp.const_smul c⁻¹
    apply hh.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro z
    change (v (charts j).component).val z = c⁻¹ * (v (charts j).component).val ((γ : KPCuspArithmetic.PGL2 F) • z)
    rw [(v (charts j).component).property.2 γ z]
    simp [c, ← mul_assoc, hc]
  · have hbase : Continuous (fun z : KPCuspGenuineMonodromy.SymmetricSpace F =>
        (H.atlas U).components ⟨i, Quotient.mk _ z⟩) :=
      (H.atlas U).components.continuous.comp (continuous_sigmaMk.comp continuous_quotient_mk')
    have he : (v i).val =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
      have hnh : ∀ᶠ z in 𝓝 x, (H.atlas U).components ⟨i, Quotient.mk _ z⟩ ∉ K :=
        hbase.continuousAt.eventually (hK.isOpen_compl.mem_nhds hbK)
      filter_upwards [hnh] with z hz
      apply norm_eq_zero.mp
      rw [← sectionNorm_component]
      exact image_eq_zero_of_notMem_tsupport (fun h => hz (hvK h))
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem parameter_jets_sections_source
    (O : Set ℂ) (_hO : IsOpen O)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (_hK : IsCompact K)
    (w : ℂ → Sections F ζ hζ U R P H)
    (_smooth : ∀ s ∈ O, IsSmoothSections F ζ hζ U R P H (w s))
    (_support : ∀ s ∈ O, tsupport (sectionNorm F ζ hζ U R P H (w s)) ⊆ K)
    (m : ℕ) (charts : Fin m → ActualChart (U := U) (H := H))
    (_cover : K ⊆ ⋃ i, (charts i).baseDomain)
    (_holomorphic : ∀ i, ChartHolomorphicOn (charts i) w O) :
    ∃ wk : ℕ → ℂ → Sections F ζ hζ U R P H,
      (∀ s ∈ O, wk 0 s = w s) ∧
      (∀ k s, s ∈ O → IsSmoothSections F ζ hζ U R P H (wk k s) ∧
        tsupport (sectionNorm F ζ hζ U R P H (wk k s)) ⊆ K) ∧
      (∀ k s, s ∈ O → ∀ i x,
        (wk k s i).val x = iteratedDerivWithin k (fun z => (w z i).val x) O s) ∧
      (∀ k s, s ∈ O → ∀ a : ActualChart (U := U) (H := H),
        (fun y : a.domain => (isotropyChart a).coefficient (wk k s)
          (KPContActualCotangentPieceHilbertSum.coordinates a y).val) =ᵐ[a.liftedMeasure]
        (fun y : a.domain => iteratedDerivWithin k
          (fun z => (isotropyChart a).coefficient (w z)
            (KPContActualCotangentPieceHilbertSum.coordinates a y).val) O s)) := by
  refine ⟨pointwiseJets w O, fun s _ => pointwiseJets_zero w O s, ?_, ?_, ?_⟩
  · intro k s hs
    have hsupp := pointwiseJets_support w O K _hK.isClosed _support k s hs
    refine ⟨finite_chart_smooth_sections K _hK.isClosed (pointwiseJets w O k s)
      hsupp m charts _cover ?_, hsupp⟩
    intro j
    have hA : ContDiff ℝ (⊤ : ℕ∞) (labeledA (placeEquiv F ζ hζ)) := by
      apply contDiff_pi.mpr
      intro q
      exact (contDiff_apply ℝ (fun _ => (ℂ × ℝ)) ((placeEquiv F ζ hζ).symm q)).comp
        (CotangentLogCoframe.A (d F)).contDiff
    have hU : IsOpen (omega (charts j)) := (charts j).domain_open.preimage hA.continuous
    have hsp : ∀ z ∈ O, ContDiffOn ℝ (⊤ : ℕ∞)
        ((isotropyChart (charts j)).coefficient (w z)) (omega (charts j)) := by
      intro z hz
      have heq : (isotropyChart (charts j)).coefficient (w z) =
          (w z (charts j).component).val ∘ labeledA (placeEquiv F ζ hζ) := by
        funext x
        simp [LiftedChart.coefficient, isotropyChart, ChartKind.representative]
      rw [heq]
      exact ((_smooth z hz (charts j).component).comp hA).contDiffOn
    have hh := scalar_parameter_jet_smooth (omega (charts j)) hU O _hO
      (fun z => (isotropyChart (charts j)).coefficient (w z)) hsp (_holomorphic j) k s hs
    exact hh.congr (fun x _ => pointwiseJets_frame w O k s (charts j) x)
  · intro k s hs i x
    rfl
  · intro k s hs a
    exact Filter.Eventually.of_forall (fun y => pointwiseJets_frame w O k s a
      (KPContActualCotangentPieceHilbertSum.coordinates a y).val)

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.CompactJets.HolomorphicL2SectorClasses
section







noncomputable section
open scoped Classical NumberField
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

open KPContSectorSmoothFramesSupport KPContSectorCoveredQuotientVocabulary
open KPContSectorFixedPushforwardSupport KPContSectorLineL2Isometry
open KPContActualSectorSmoothTestModules KPContActualSectorTestDifferentialDescent
open KPContCotangentActualOverlap KPContCotangentOverlapRationalBranches
open KPContCotangentActualGenuineTwistIsotropy

section CompactReconstruction
variable {X C : Type*} [MeasurableSpace X]
  [TopologicalSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
variable (μ : Measure X) (q : X → C) (hq : Measurable q)
  (a : X → ℂ) (ha : MemLp a 2 μ)

include hq ha in
 theorem reconstruction_memLp (f : ContinuousMap C ℂ) :
    MemLp (fun x => a x * f (q x)) 2 μ := by
  apply ha.of_le_mul (c := ‖f‖)
    (ha.aestronglyMeasurable.mul ((f.continuous.measurable.comp hq).aestronglyMeasurable))
  filter_upwards [] with x
  change ‖a x * f (q x)‖ ≤ ‖f‖ * ‖a x‖
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)

 def reconstructionLinear : ContinuousMap C ℂ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (reconstruction_memLp μ q hq a ha f).toLp (fun x => a x * f (q x))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (reconstruction_memLp μ q hq a ha (f+g)),
      MemLp.coeFn_toLp (reconstruction_memLp μ q hq a ha f),
      MemLp.coeFn_toLp (reconstruction_memLp μ q hq a ha g),
      Lp.coeFn_add ((reconstruction_memLp μ q hq a ha f).toLp _) ((reconstruction_memLp μ q hq a ha g).toLp _)] with x hfg hf hg hadd
    rw [hadd]
    simp only [Pi.add_apply]
    rw [hfg, hf, hg]
    simp only [ContinuousMap.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (reconstruction_memLp μ q hq a ha (c • f)),
      MemLp.coeFn_toLp (reconstruction_memLp μ q hq a ha f),
      Lp.coeFn_smul c ((reconstruction_memLp μ q hq a ha f).toLp _)] with x hcf hf hsmul
    simp only [RingHom.id_apply]
    rw [hsmul]
    simp only [Pi.smul_apply]
    rw [hcf, hf]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    ring

end CompactReconstruction

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

theorem smooth_supported_mem_borelL2
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (hK : IsCompact K)
    (v : Sections F ζ hζ U R P H)
    (hv : IsSmoothSections F ζ hζ U R P H v)
    (hs : tsupport (sectionNorm F ζ hζ U R P H v) ⊆ K) :
    v ∈ BorelL2Sections F ζ hζ U R P H := by
  have hc : ∀ i, Continuous (v i).val := fun i => (hv i).continuous
  have hs' : HasCompactSupport (sectionNorm F ζ hζ U R P H v) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hs
  have hscalar : HasCompactSupport (scalarRepresentative F ζ hζ U R P H v).val := by
    apply (hasCompactSupport_iff F ζ hζ U R P H _).mpr
    simpa [scalarRepresentative_eq_symm] using hs'
  have hlp := KPContSectorFixedMeasureLocalFiniteness.compactSupport_memLp
    F ζ hζ R U _ ((continuous_iff F ζ hζ U R P H v).mp hc) hscalar
  exact ⟨fun i => (hc i).measurable,
    (finite_integral_iff F ζ hζ U R P H v (fun i => (hc i).measurable)).mpr hlp⟩

theorem toSector_represents (b : BorelL2Sections F ζ hζ U R P H) :
    Represents (toSector F ζ hζ U R P H b) b.val := by
  exact ⟨MemLp.coeFn_toLp (representative_memLp F ζ hζ U R P H b), b, rfl, rfl⟩

theorem represents_unique {v : Sections F ζ hζ U R P H}
    {V W : KPContSectorClosedLpSubspace.H F ζ hζ R U}
    (hV : Represents V v) (hW : Represents W v) : V = W := by
  apply Subtype.ext
  apply Lp.ext
  exact hV.1.trans hW.1.symm

section Calculus
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
private lemma clm_iterated (T : E →L[ℂ] G) (j : ℂ → E) (O : Set ℂ) (hO : IsOpen O)
    (hj : DifferentiableOn ℂ j O) (k : ℕ) (s : ℂ) (hs : s ∈ O) :
    iteratedDerivWithin k (fun z => T (j z)) O s = T (iteratedDerivWithin k j O s) := by
  unfold iteratedDerivWithin
  exact congrArg (fun f => f (fun _ => 1)) (T.iteratedFDerivWithin_comp_left
    (hj.contDiffOn hO (n := (⊤ : WithTop ℕ∞)) s hs) hO.uniqueDiffOn hs (i := k) le_top)
private lemma jet_differentiable (j : ℂ → E) (O : Set ℂ) (hO : IsOpen O)
    (hj : DifferentiableOn ℂ j O) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDerivWithin k j O) O := by
  have hd := (hj.contDiffOn hO (n := (⊤ : WithTop ℕ∞))).differentiableOn_iteratedFDerivWithin
    (by simp : (k : WithTop ℕ∞) < ⊤) hO.uniqueDiffOn
  exact ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => ℂ) E (fun _ => 1)).differentiable.comp_differentiableOn hd)
end Calculus

private lemma scalar_jets (w : ℂ → Sections F ζ hζ U R P H) (O : Set ℂ) (k : ℕ) (s : ℂ)
    (x : CoveredSpherical F ζ hζ U) :
    (scalarRepresentative F ζ hζ U R P H (pointwiseJets w O k s)).val x =
      iteratedDerivWithin k (fun z => (scalarRepresentative F ζ hζ U R P H (w z)).val x) O s := by
  obtain ⟨⟨i,v⟩,rfl⟩ := (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H).surjective x
  refine Quotient.inductionOn v ?_
  rintro ⟨m,y⟩
  refine Quotient.inductionOn m ?_
  intro e
  have hf : ∀ a : Sections F ζ hζ U R P H,
      (scalarRepresentative F ζ hζ U R P H a).val
        (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H
          ⟨i,Quotient.mk _ (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U e,y)⟩) =
      (chi F ζ hζ e : ℂ) * (a i).val y := by
    intro a
    have ht := phase_component_restriction F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H a) i
      (KPContSectorPhaseComponentCharts.phaseClass F ζ hζ U e) y
    have hS : KPContSectorScalarLineAlgebra.S F ζ hζ U R P H (scalarRepresentative F ζ hζ U R P H a) = a :=
      (KPContSectorScalarLineAlgebra.S F ζ hζ U R P H).apply_symm_apply a
    rw [hS, phaseCoefficient_class] at ht
    exact ht
  have hf' : ∀ a : Sections F ζ hζ U R P H,
      (scalarRepresentative F ζ hζ U R P H a).val
        (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H
          ⟨i,Quotient.mk _ (Quotient.mk _ e,y)⟩) = (chi F ζ hζ e : ℂ) * (a i).val y := hf
  rw [hf']
  have he : (fun z => (scalarRepresentative F ζ hζ U R P H (w z)).val
      (KPContSectorPhaseComponentCharts.componentHomeomorph F ζ hζ U R P H
        ⟨i, Quotient.mk _ (Quotient.mk _ e,y)⟩)) = fun z => (chi F ζ hζ e : ℂ) * (w z i).val y := by
    funext z; exact hf (w z)
  rw [he, pointwiseJets_apply, iteratedDerivWithin_const_mul_field]

theorem parameter_jets_sector_classes_source
    (O : Set ℂ) (_hO : IsOpen O)
    (K : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)) (_hK : IsCompact K)
    (w : ℂ → Sections F ζ hζ U R P H)
    (wk : ℕ → ℂ → Sections F ζ hζ U R P H)
    (_hwk0 : ∀ s ∈ O, wk 0 s = w s)
    (_hsupp : ∀ k s, s ∈ O → IsSmoothSections F ζ hζ U R P H (wk k s) ∧
      tsupport (sectionNorm F ζ hζ U R P H (wk k s)) ⊆ K)
    (_hderiv : ∀ k s, s ∈ O → ∀ i x,
      (wk k s i).val x = iteratedDerivWithin k (fun z => (w z i).val x) O s)
    (m : ℕ) (charts : Fin m → ActualChart (U := U) (H := H))
    (_cover : K ⊆ ⋃ i, (charts i).baseDomain)
    (_holomorphic : ∀ i, ChartHolomorphicOn (charts i) w O) :
    ∃ W : ℕ → ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U,
      (∀ k s, s ∈ O → Represents (W k s) (wk k s) ∧
        ∀ V : KPContSectorClosedLpSubspace.H F ζ hζ R U,
          Represents V (wk k s) → V = W k s) ∧
      (∀ k, DifferentiableOn ℂ (W k) O) ∧
      (∀ k s, s ∈ O → iteratedDerivWithin k (W 0) O s = W k s) ∧
      (∀ k (L : Set ℂ), IsCompact L → L ⊆ O →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ L, ‖W k s‖ ≤ B) ∧
      (∀ k s, s ∈ O →
        (W k s : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) =ᵐ[coveredMeasure F ζ hζ R U]
        (fun x => iteratedDerivWithin k
          (fun z => (scalarRepresentative F ζ hζ U R P H (w z)).val x) O s)) := by
  obtain ⟨C,hC,hD,hcov,T,hT⟩ := finite_compact_coefficient_reconstruction_source K _hK m charts _cover
  letI : ∀ i, CompactSpace (C i) := fun i => isCompact_iff_compactSpace.mp (hC i)
  choose j hj he using fun i => _holomorphic i (C i) (hC i) (hD i) 0 (fun x => Fin.elim0 x)
  have he' : ∀ i s, s ∈ O → ∀ x : C i, j i s x = (isotropyChart (charts i)).coefficient (w s) x.val := by
    intro i s hs x
    simpa [iteratedFDerivWithin_zero_apply] using he i s hs x
  let J : ℂ → ((i : Fin m) → ContinuousMap (C i) ℂ) := fun s i => j i s
  have hJ : DifferentiableOn ℂ J O := differentiableOn_pi.mpr hj
  have hwpoint : ∀ k s, s ∈ O → wk k s = pointwiseJets w O k s := by
    intro k s hs
    funext i; apply Subtype.ext; funext x
    exact _hderiv k s hs i x
  let b : ∀ k s, s ∈ O → BorelL2Sections F ζ hζ U R P H := fun k s hs =>
    ⟨wk k s, smooth_supported_mem_borelL2 K _hK (wk k s) (_hsupp k s hs).1 (_hsupp k s hs).2⟩
  let W : ℕ → ℂ → KPContSectorClosedLpSubspace.H F ζ hζ R U := fun k s =>
    if hs : s ∈ O then toSector F ζ hζ U R P H (b k s hs) else 0
  have hrep : ∀ k s (hs : s ∈ O), Represents (W k s) (wk k s) := by
    intro k s hs
    simpa only [W, dite_eq_left hs] using toSector_represents (b k s hs)
  have hcoeff : ∀ k s (hs : s ∈ O) i (x : C i),
      iteratedDerivWithin k J O s i x = (isotropyChart (charts i)).coefficient (wk k s) x.val := by
    intro k s hs i x
    let E := ((i : Fin m) → ContinuousMap (C i) ℂ)
    let ev : E →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.proj i)
    have hd := clm_iterated ev J O _hO hJ k s hs
    change iteratedDerivWithin k (fun z => j i z x) O s = iteratedDerivWithin k J O s i x at hd
    rw [← hd, hwpoint k s hs, pointwiseJets_frame]
    exact iteratedDerivWithin_congr (n := k) (fun z hz => he' i z hz x) hs
  have hclass : ∀ k s (hs : s ∈ O), T (iteratedDerivWithin k J O s) =
      (W k s : KPContSectorClosedLpSubspace.CoveredL2 F ζ hζ R U) := by
    intro k s hs
    have ht := hT (wk k s) (_hsupp k s hs).1 (_hsupp k s hs).2
      (iteratedDerivWithin k J O s) (hcoeff k s hs) (b k s hs) rfl
    simpa only [W, dite_eq_left hs] using ht
  let Pj := (KPContSectorClosedLpSubspace.H F ζ hζ R U).orthogonalProjectionOnto
  have hpr : ∀ k s (hs : s ∈ O), Pj (T (iteratedDerivWithin k J O s)) = W k s := by
    intro k s hs
    rw [hclass k s hs]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (W k s)
  have hdiff : ∀ k, DifferentiableOn ℂ (W k) O := by
    intro k
    exact (Pj.differentiable.comp_differentiableOn
      (T.differentiable.comp_differentiableOn (jet_differentiable J O _hO hJ k))).congr
        (fun s hs => (hpr k s hs).symm)
  refine ⟨W, (fun k s hs => ⟨hrep k s hs, fun V hV => represents_unique hV (hrep k s hs)⟩), hdiff, ?_, ?_, ?_⟩
  · intro k s hs
    have h0 : Set.EqOn (W 0) (fun z => Pj (T (J z))) O := by
      intro z hz
      simpa only [iteratedDerivWithin_zero] using (hpr 0 z hz).symm
    rw [iteratedDerivWithin_congr (n := k) h0 hs]
    change iteratedDerivWithin k (fun z => (Pj.comp T) (J z)) O s = W k s
    rw [clm_iterated (Pj.comp T) J O _hO hJ k s hs]
    exact hpr k s hs
  · intro k L hL hLO
    obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn ((hdiff k).continuousOn.mono hLO)
    exact ⟨max 0 B, le_max_left _ _, fun s hs => (hB s hs).trans (le_max_right _ _)⟩
  · intro k s hs
    have hp := (hrep k s hs).1
    rw [hwpoint k s hs] at hp
    exact hp.trans (Filter.Eventually.of_forall (scalar_jets w O k s))

end DedekindZetaZeroFree.KPContActualCompactSectionL2Jets

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.IwasawaNormDiscrepancy
section







noncomputable section
open scoped NumberField Classical Topology BigOperators NNReal
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy
open KPLiteralRaw KPLiteralChamber
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def discrepancy (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (g : G F ζ hζ) : ℝ :=
  Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ
    (literalIwasawa F ζ hζ K hK) g : NNReal) : ℝ)) -
  KPContFlatFullProductIwasawa.alpha F ζ hζ g

private theorem log_borel (D : KPGlobalTorusBorelTwistCompatibility.IwasawaData F ζ hζ)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D
      ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) : NNReal) : ℝ)) =
    Real.log (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) +
      Real.log (((KPGlobalTorusBorelTwistCompatibility.iwasawaNorm F ζ hζ D g : NNReal) : ℝ)) := by
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_borel_mul]
  simp only [Units.val_mul, NNReal.coe_mul]
  exact Real.log_mul (NNReal.coe_ne_zero.mpr (Units.ne_zero _))
    (NNReal.coe_ne_zero.mpr (Units.ne_zero _))

 theorem discrepancy_borel (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (t : KPGlobalTorusFunctionData.E F ζ hζ) (x : KPAdeles F) (g : G F ζ hζ) :
    discrepancy F ζ hζ K hK ((t.val * KPGlobalTorusFunctionData.N F ζ hζ x) * g) =
      discrepancy F ζ hζ K hK g := by
  unfold discrepancy KPContFlatFullProductIwasawa.alpha
  rw [log_borel, log_borel]
  ring

private theorem insertion_mem (K : Subgroup (G F ζ hζ))
    (h : ∀ (w : InfinitePlace F) (k : KPCplxCharacterHaar.ComplexSU2),
      KPGlobalResidualConstruction.complexCompactLift F ζ hζ w k ∈ K)
    (u : InfinitePlace F → KPCplxCharacterHaar.ComplexSU2) :
    PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w))) ∈ K := by
  rw [show PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ from rfl,
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  apply list_prod_mem
  intro k hk
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hk
  exact h w (u w)

private theorem discrepancy_eq_finiteComponent (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (g : G F ζ hζ) :
    discrepancy F ζ hζ K hK g = discrepancy F ζ hζ K hK
      (KPContFlatLogNormSmooth.finiteComponent F ζ hζ g) := by
  let a := PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g
  obtain ⟨y, x, u, hfac, hy⟩ :=
    KPContFlatArchProjectionNorm.archimedean_factorization F ζ hζ a
  let k := PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ
    (fun w => Matrix.ProjGenLinGroup.mk (KPCplxCharacterHaar.complexSU2Embedding (u w)))
  have hk : k ∈ K := insertion_mem F ζ hζ K hK.2.2 u
  have hkD : k ∈ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K :=
    insertion_mem F ζ hζ _ (KPContFlatFullProductIwasawa.complexCompactLift_mem F ζ hζ) u
  have hfin : KPContFlatLogNormSmooth.finiteComponent F ζ hζ g ∈
      PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ := by
    apply RepresentationTheory.ArchFiniteSplitting.arch_kernel_le_finite F ζ hζ
    change PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ
      (KPContFlatLogNormSmooth.finiteComponent F ζ hζ g) = 1
    unfold KPContFlatLogNormSmooth.finiteComponent
    rw [map_mul, map_inv, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion]
    simp
  have hc : Commute k (KPContFlatLogNormSmooth.finiteComponent F ζ hζ g) :=
    RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite F ζ hζ _ ⟨_, hfin⟩
  have hg : g = ((KPGlobalTorusFunctionData.archDiagonalLift F ζ hζ (fun w => (y w : ℂ)) *
      KPGlobalTorusFunctionData.N F ζ hζ x) *
      KPContFlatLogNormSmooth.finiteComponent F ζ hζ g) * k := by
    calc
      g = PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ a *
          KPContFlatLogNormSmooth.finiteComponent F ζ hζ g := by
        dsimp [a, KPContFlatLogNormSmooth.finiteComponent]; group
      _ = _ := by rw [hfac]; dsimp [k] at hc ⊢; rw [mul_assoc, hc.eq, ← mul_assoc]
  conv_lhs => rw [hg]
  unfold discrepancy KPContFlatFullProductIwasawa.alpha
  rw [KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact
      F ζ hζ (literalIwasawa F ζ hζ K hK) _ ⟨k, hk⟩,
    KPGlobalTorusBorelTwistCompatibility.iwasawaNorm_right_compact
      F ζ hζ (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ) _ ⟨k, hkD⟩]
  change discrepancy F ζ hζ K hK
    ((KPGlobalTorusFunctionData.torusArchChart F ζ hζ (fun w => (y w : ℂ))).val *
      KPGlobalTorusFunctionData.N F ζ hζ x * KPContFlatLogNormSmooth.finiteComponent F ζ hζ g) = _
  exact discrepancy_borel F ζ hζ K hK _ _ _

 theorem discrepancy_locallyConstant (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) :
    IsLocallyConstant (discrepancy F ζ hζ K hK) := by
  let c : G F ζ hζ → KPGlobalTorusFunctionData.finitePart F ζ hζ := fun g =>
    ⟨KPContFlatLogNormSmooth.finiteComponent F ζ hζ g,
      KPContFlatLogNormSmooth.finiteComponent_mem F ζ hζ g⟩
  have hc : Continuous c := by
    have hsplit := RepresentationTheory.ArchFiniteSplitting.splitting_maps_continuous F ζ hζ
    exact (((hsplit.1.comp hsplit.2).inv).mul continuous_id).subtype_mk _
  have hKlc :=
    KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.iwasawaNorm_finite_locallyConstant
      (F := F) (ζ := ζ) (hζ := hζ) (D := literalIwasawa F ζ hζ K hK)
  have hDlc :=
    KPGlobalResidualKernelSplit.RawStageL2.OutgoingSplit.ZeroProfileSteps.FiniteNormPartition.iwasawaNorm_finite_locallyConstant
      (F := F) (ζ := ζ) (hζ := hζ) (D := KPContFlatFullProductIwasawa.iwasawaData F ζ hζ)
  have h := ((hKlc.comp (fun n : (ℝ≥0)ˣ => Real.log ((n : ℝ≥0) : ℝ))).comp₂
    (hDlc.comp (fun n : (ℝ≥0)ˣ => Real.log ((n : ℝ≥0) : ℝ))) (· - ·)).comp_continuous hc
  convert h using 1
  funext g
  exact discrepancy_eq_finiteComponent F ζ hζ K hK g

 theorem discrepancy_range_finite (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) :
    (Set.range (discrepancy F ζ hζ K hK)).Finite := by
  let D := KPContFlatFullProductIwasawa.iwasawaData F ζ hζ
  let : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact
  have h := (discrepancy_locallyConstant F ζ hζ K hK).comp_continuous
    (continuous_subtype_val : Continuous (fun k : D.K => (k : G F ζ hζ)))
  apply h.range_finite.subset
  rintro v ⟨g, rfl⟩
  obtain ⟨t, x, k, hg⟩ := D.decomposition g
  refine ⟨k, ?_⟩
  rw [hg, discrepancy_borel]
  rfl

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy

end

section

noncomputable section
open scoped NumberField Classical Topology BigOperators NNReal
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy
open KPLiteralRaw KPLiteralChamber
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 theorem literal_reweight_finite_expansion (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ C : Finset ℝ, ∀ (s : ℂ) (g : G F ζ hζ),
      Complex.exp (-s * (KPContFlatFullProductIwasawa.alpha F ζ hζ g : ℂ)) * f.val s g =
        ∑ a ∈ C, Complex.exp (s * (a : ℂ)) *
          (if discrepancy F ζ hζ K hK g = a then f.val 0 g else 0) := by
  let C := (discrepancy_range_finite F ζ hζ K hK).toFinset
  refine ⟨C, ?_⟩
  intro s g
  have hmem : discrepancy F ζ hζ K hK g ∈ C :=
    (Set.Finite.mem_toFinset _).mpr (Set.mem_range_self g)
  rw [Finset.sum_eq_single (discrepancy F ζ hζ K hK g)]
  · rw [KPLiteralChamber.JointProfile.literal_flat_multiplier_formula F ζ hζ K hK]
    simp only [ite_true]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    unfold discrepancy
    rw [Complex.ofReal_sub]
    ring
  · intro b hb hne
    simp [Ne.symm hne]
  · exact fun h => (h hmem).elim

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.IwasawaDiscrepancyCuts
section








noncomputable section
open scoped NumberField Classical Topology NNReal
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts
open KPLiteralRaw KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy → discrepancy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_locallyConstant → discrepancy_locallyConstant
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_borel → discrepancy_borel
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def cut (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (a : ℝ) (v : Functions F ζ hζ) : Functions F ζ hζ :=
  fun g => if discrepancy F ζ hζ K hK g = a then v g else 0

private theorem compact_mask_locallyConstant (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) :
    IsLocallyConstant (fun k : K => fun g => discrepancy F ζ hζ K hK (g * k.val)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro k
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  have he : ∀ᶠ l : K in 𝓝 k, ∀ v : K,
      discrepancy F ζ hζ K hK (v.val * l.val) =
        discrepancy F ζ hζ K hK (v.val * k.val) := by
    have he' : ∀ᶠ l : K in 𝓝 k, ∀ v ∈ (Set.univ : Set K),
        discrepancy F ζ hζ K hK (v.val * l.val) =
          discrepancy F ζ hζ K hK (v.val * k.val) := by
      apply IsCompact.eventually_forall_of_forall_eventually isCompact_univ
      intro v _
      have h := (discrepancy_locallyConstant F ζ hζ K hK).eventually_eq (v.val * k.val)
      have hc₁ : Continuous (fun p : K × K => p.2.val * p.1.val) :=
        (continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp continuous_fst)
      have hc₂ : Continuous (fun p : K × K => p.2.val * k.val) :=
        (continuous_subtype_val.comp continuous_snd).mul continuous_const
      filter_upwards [hc₁.continuousAt h, hc₂.continuousAt h] with p hp₁ hp₂
      exact hp₁.trans hp₂.symm
    simpa only [Set.mem_univ, forall_true_left] using he'
  filter_upwards [he] with l hl
  funext g
  obtain ⟨t, x, v, hg⟩ := hK.2.1 g
  rw [hg, mul_assoc (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) v.val l.val,
    mul_assoc (t.val * KPGlobalTorusFunctionData.N F ζ hζ x) v.val k.val,
    discrepancy_borel, discrepancy_borel]
  exact hl v

 def maskMap (m : G F ζ hζ → ℝ) (a : ℝ) :
    Functions F ζ hζ →ₗ[ℂ] Functions F ζ hζ where
  toFun v g := if m g = a then v g else 0
  map_add' v w := by ext g; by_cases h : m g = a <;> simp [h]
  map_smul' c v := by ext g; by_cases h : m g = a <;> simp [h]

 theorem cut_KFinite (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (a : ℝ) (v : Functions F ζ hζ)
    (hv : KFinite F ζ hζ K v) : KFinite F ζ hζ K (cut F ζ hζ K hK a v) := by
  obtain ⟨W, hW, hvW, hstable⟩ := hv
  letI : Module.Finite ℂ W := hW
  let B := Set.range (fun k : K => fun g => discrepancy F ζ hζ K hK (g * k.val))
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  letI : Finite B := (compact_mask_locallyConstant F ζ hζ K hK).range_finite.to_subtype
  let spaces : B → Submodule ℂ (Functions F ζ hζ) := fun m => W.map (maskMap F ζ hζ m.val a)
  haveI : ∀ m, FiniteDimensional ℂ (spaces m) := fun m => inferInstanceAs
    (FiniteDimensional ℂ (W.map (maskMap F ζ hζ m.val a)))
  haveI : FiniteDimensional ℂ ↥(⨆ m : B, spaces m) := inferInstance
  let S := Submodule.span ℂ (Set.range (fun k : K =>
    rightAction F ζ hζ k.val (cut F ζ hζ K hK a v)))
  have hS : S ≤ ⨆ m : B, spaces m := by
    apply Submodule.span_le.mpr
    rintro w ⟨k, rfl⟩
    let m : B := ⟨_, Set.mem_range_self k⟩
    apply Submodule.mem_iSup_of_mem m
    apply Submodule.mem_map.mpr
    exact ⟨rightAction F ζ hζ k.val v, hstable k v hvW, rfl⟩
  haveI : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hS
  refine ⟨S, inferInstance, ?_, ?_⟩
  · exact Submodule.subset_span ⟨1, by ext g; simp [rightAction]⟩
  · intro k w hw
    apply Submodule.span_induction (p := fun w _ => rightAction F ζ hζ k.val w ∈ S)
      ?_ ?_ ?_ ?_ hw
    · rintro w ⟨l, rfl⟩
      apply Submodule.subset_span
      exact ⟨k * l, by ext g; simp [rightAction, mul_assoc]⟩
    · exact S.zero_mem
    · intro x y hx hy ihx ihy
      exact S.add_mem ihx ihy
    · intro c x hx ih
      exact S.smul_mem c ih

private theorem discrepancy_right_level (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) :
    ∃ U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ, ∀ g u,
      u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
        discrepancy F ζ hζ K hK (g * u) = discrepancy F ζ hζ K hK g := by
  obtain ⟨U, hU⟩ := KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level
    (literalIwasawa F ζ hζ K hK)
  obtain ⟨V, hV⟩ := KPGlobalResidualKernel.ResidualChamberConstruction.RegularSymmetrySteps.exists_iwasawaNorm_right_level
    (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ)
  refine ⟨(⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup,
      U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩ : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ), ?_⟩
  intro g u hu
  have hu' : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U ∧
      u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V := by
    rcases Subgroup.mem_map.mp hu with ⟨w, hw, rfl⟩
    exact ⟨Subgroup.mem_map.mpr ⟨w, hw.1, rfl⟩, Subgroup.mem_map.mpr ⟨w, hw.2, rfl⟩⟩
  unfold discrepancy KPContFlatFullProductIwasawa.alpha
  rw [hU g ⟨u, hu'.1⟩, hV g ⟨u, hu'.2⟩]

 theorem cut_smooth (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (a : ℝ) (v : Functions F ζ hζ)
    (hv : Smooth F ζ hζ v) : Smooth F ζ hζ (cut F ζ hζ K hK a v) := by
  have he (g : G F ζ hζ) : cut F ζ hζ K hK a v =ᶠ[𝓝 g]
      (if discrepancy F ζ hζ K hK g = a then v else fun _ => 0) := by
    filter_upwards [(discrepancy_locallyConstant F ζ hζ K hK).eventually_eq g] with x hx
    simp only [cut, hx]
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro g
    apply ContinuousAt.congr_of_eventuallyEq _ (he g)
    split_ifs
    · exact hv.1.continuousAt
    · exact continuousAt_const
  · intro g x hx
    have hc : ContinuousOn (fun z => g * KPGlobalResidualConstruction.archChart F ζ hζ z)
        (KPGlobalResidualConstruction.archDomain F) :=
      continuousOn_const.mul (KPGlobalResidualConstruction.ActualMovingCompact.archChart_continuousOn F ζ hζ)
    have hel := (hc x hx) (he (g * KPGlobalResidualConstruction.archChart F ζ hζ x))
    have hpoint := (he (g * KPGlobalResidualConstruction.archChart F ζ hζ x)).self_of_nhds
    split_ifs at hel hpoint
    · exact (hv.2.1 g x hx).congr_of_eventuallyEq hel hpoint
    · exact contDiffWithinAt_const.congr_of_eventuallyEq hel hpoint
  · obtain ⟨U, hU⟩ := hv.2.2
    obtain ⟨V, hV⟩ := discrepancy_right_level F ζ hζ K hK
    refine ⟨(⟨U.toOpenSubgroup ⊓ V.toOpenSubgroup,
      U.isCompact.inter_right V.toOpenSubgroup.isClosed⟩ : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ), ?_⟩
    intro g u hu
    have hu' : u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U ∧
        u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V := by
      rcases Subgroup.mem_map.mp hu with ⟨w, hw, rfl⟩
      exact ⟨Subgroup.mem_map.mpr ⟨w, hw.1, rfl⟩, Subgroup.mem_map.mpr ⟨w, hw.2, rfl⟩⟩
    simp only [cut, hV g u hu'.2, hU g u hu'.1]

 def cutFlat (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (a : ℝ) (f : Flat F ζ hζ K) : Flat F ζ hζ K := by
  refine ⟨fun s => cut F ζ hζ K hK a (f.val s), ?_, ?_, ?_⟩
  · intro s
    refine ⟨cut_smooth F ζ hζ K hK a (f.val s) (f.property.1 s).1, ?_⟩
    intro r x g
    simp only [cut, discrepancy_borel]
    split_ifs
    · exact (f.property.1 s).2 r x g
    · simp
  · intro s t k
    simp only [cut]
    split_ifs
    · exact f.property.2.1 s t k
    · simp
  · exact cut_KFinite F ζ hζ K hK a (f.val 0) f.property.2.2

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts

end

section

noncomputable section
open scoped NumberField Classical Topology NNReal
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts
open KPLiteralRaw KPLiteralChamber
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy → discrepancy
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_locallyConstant → discrepancy_locallyConstant
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_borel → discrepancy_borel
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming discrepancy_range_finite → discrepancy_range_finite
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.NormDiscrepancy renaming literal_reweight_finite_expansion → literal_reweight_finite_expansion
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

 def cutCore (K : Subgroup (G F ζ hζ)) (hK : IwasawaCompact F ζ hζ K)
    (a : ℝ) (f : Flat F ζ hζ K) :
    KPMsRationalCompactCrossPairing.Vplus F ζ hζ (literalIwasawa F ζ hζ K hK) :=
  literalCore F ζ hζ K hK (cutFlat F ζ hζ K hK a f)

 theorem cutCore_formula (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (a : ℝ) (f : Flat F ζ hζ K) (g : G F ζ hζ) :
    (cutCore F ζ hζ K hK a f).val.val g =
      if discrepancy F ζ hζ K hK g = a then f.val 0 g else 0 := rfl

 theorem reweight_expansion_in_literal_core (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ C : Finset ℝ, ∀ (s : ℂ) (g : G F ζ hζ),
      Complex.exp (-s * (KPContFlatFullProductIwasawa.alpha F ζ hζ g : ℂ)) * f.val s g =
        ∑ a ∈ C, Complex.exp (s * (a : ℂ)) * (cutCore F ζ hζ K hK a f).val.val g := by
  obtain ⟨C, hC⟩ := literal_reweight_finite_expansion F ζ hζ K hK f
  refine ⟨C, ?_⟩
  intro s g
  simpa only [cutCore_formula] using hC s g

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts

end
end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Sections.CompactTensorProfiles
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer
open KPLiteralRaw KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

 def quotientHom : RestrictedCover F ζ hζ →* G F ζ hζ :=
  (scalarQuotient F ζ hζ).comp (amalgamation F ζ hζ)

 theorem local_arch_mem (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (w : InfinitePlace F)
    (x : PrincipalOfKP.archimedeanLocalCompact F ζ hζ w) :
    quotientHom F ζ hζ (localToRestricted F ζ hζ (Sum.inl w) x.val) ∈ K := by
  have hle : PrincipalOfKP.archimedeanLocalCompact F ζ hζ w ≤
      K.comap ((quotientHom F ζ hζ).comp
        (RestrictedProduct.mulSingleMonoidHom (compact F ζ hζ) (Sum.inl w))) := by
    apply (Subgroup.closure_le _).mpr
    rintro a ⟨k, rfl⟩
    exact hK.2.2 w k
  exact hle x.property

 def finiteProjection : RestrictedCover F ζ hζ →* RestrictedCover F ζ hζ :=
  RestrictedProduct.mapAlongMonoidHom
    (KPLocalCover.CubicGL2Raw F ζ hζ) (KPLocalCover.CubicGL2Raw F ζ hζ)
    id Filter.tendsto_id
    (fun v => match v with | Sum.inl _ => 1 | Sum.inr _ => MonoidHom.id _)
    (Filter.Eventually.of_forall (by intro v a ha; cases v <;> simpa using ha))

private theorem finiteProjection_continuous : Continuous (finiteProjection F ζ hζ) := by
  unfold finiteProjection RestrictedProduct.mapAlongMonoidHom
  exact RestrictedProduct.mapAlong_continuous _ _ id Filter.tendsto_id _
    (Filter.Eventually.of_forall (by intro v a ha; cases v <;> simpa using ha))
    (fun v => by cases v <;> first | exact continuous_const | exact continuous_id)

private theorem finiteProjection_infinite (x : RestrictedCover F ζ hζ) (w : InfinitePlace F) :
    finiteProjection F ζ hζ x (Sum.inl w) = 1 := rfl

private theorem finiteProjection_finite (x : RestrictedCover F ζ hζ)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    finiteProjection F ζ hζ x (Sum.inr q) = x (Sum.inr q) := rfl

 theorem finiteProjection_mem (x : RestrictedCover F ζ hζ) :
    quotientHom F ζ hζ (finiteProjection F ζ hζ x) ∈
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  apply Subgroup.mem_map.mpr
  refine ⟨finiteProjection F ζ hζ x, ?_, rfl⟩
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker]
  intro w
  rfl

 def archProjection (x : RestrictedCover F ζ hζ) : RestrictedCover F ζ hζ :=
  ((Finset.univ : Finset (InfinitePlace F)).toList.map
    (fun w => localToRestricted F ζ hζ (Sum.inl w) (x (Sum.inl w)))).prod

 theorem archProjection_infinite (x : RestrictedCover F ζ hζ) (w : InfinitePlace F) :
    archProjection F ζ hζ x (Sum.inl w) = x (Sum.inl w) := by
  change (RestrictedProduct.evalMonoidHom
    (KPLocalCover.CubicGL2Raw F ζ hζ) (Sum.inl w)) _ = _
  rw [archProjection, map_list_prod, List.map_map]
  simp only [Function.comp_def, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
    RestrictedProduct.coe_mulSingle_apply]
  rw [List.prod_map_eq_pow_single w _ (by
    intro w' hw' _
    simp [Pi.mulSingle_apply, hw', Ne.symm hw'])]
  rw [List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)]
  simp

 theorem archProjection_finite (x : RestrictedCover F ζ hζ)
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    archProjection F ζ hζ x (Sum.inr q) = 1 := by
  change (RestrictedProduct.evalMonoidHom
    (KPLocalCover.CubicGL2Raw F ζ hζ) (Sum.inr q)) _ = _
  rw [archProjection, map_list_prod, List.map_map]
  simp [Function.comp_def, localToRestricted, RestrictedProduct.mulSingleMonoidHom_apply,
    RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_apply]

 theorem tuple_factorization (x : RestrictedCover F ζ hζ) :
    x = archProjection F ζ hζ x * finiteProjection F ζ hζ x := by
  ext v
  cases v with
  | inl w => simp [RestrictedProduct.mul_apply, archProjection_infinite, finiteProjection_infinite]
  | inr q => simp [RestrictedProduct.mul_apply, archProjection_finite, finiteProjection_finite]

private theorem archProjection_mem (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K)
    (x : PrincipalOfKP.fullCompactPreimageMax F ζ hζ) :
    quotientHom F ζ hζ (archProjection F ζ hζ x.val) ∈ K := by
  rw [archProjection, map_list_prod, List.map_map]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
  exact local_arch_mem F ζ hζ K hK w ⟨x.val (Sum.inl w), x.property (Sum.inl w)⟩

 def finiteProjectionHom : RestrictedCover F ζ hζ →*
    KPGlobalTorusFunctionData.finitePart F ζ hζ :=
  ((quotientHom F ζ hζ).comp (finiteProjection F ζ hζ)).codRestrict _
    (finiteProjection_mem F ζ hζ)

private theorem finiteProjectionHom_continuous : Continuous (finiteProjectionHom F ζ hζ) := by
  apply Continuous.subtype_mk
  exact (PrincipalOfKP.continuous_scalarQuotient_comp_amalgamation F ζ hζ).comp
    (finiteProjection_continuous F ζ hζ)

 def finiteCompactSet : Set (KPGlobalTorusFunctionData.finitePart F ζ hζ) :=
  finiteProjectionHom F ζ hζ '' (PrincipalOfKP.fullCompactPreimageMax F ζ hζ : Set _)

private theorem finiteCompactSet_compact : IsCompact (finiteCompactSet F ζ hζ) :=
  (PrincipalOfKP.fullCompactPreimageMax_isCompact F ζ hζ).image
    (finiteProjectionHom_continuous F ζ hζ)

 theorem archProjection_commutes_finite (x : RestrictedCover F ζ hζ)
    (b : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (quotientHom F ζ hζ (archProjection F ζ hζ x)) b.val := by
  obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp b.property
  have hc : Commute (archProjection F ζ hζ x) y := by
    show _ * _ = _ * _
    ext v
    cases v with
    | inl w =>
      have hw : y (Sum.inl w) = 1 := (Subgroup.mem_iInf.mp hy) w
      simp [RestrictedProduct.mul_apply, hw]
    | inr q => simp [RestrictedProduct.mul_apply, archProjection_finite]
  change quotientHom F ζ hζ y = b.val at he
  rw [← he]
  exact hc.map (quotientHom F ζ hζ)

private theorem fullCompact_factorization_commuting (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K)
    (k : PrincipalOfKP.iwasawaCompactSubgroupMax F ζ hζ) :
    ∃ (a : K) (b : KPGlobalTorusFunctionData.finitePart F ζ hζ),
      b ∈ finiteCompactSet F ζ hζ ∧ k.val = a.val * b.val ∧
      ∀ c : KPGlobalTorusFunctionData.finitePart F ζ hζ, Commute a.val c.val := by
  obtain ⟨x, hx, hxe⟩ := Subgroup.mem_map.mp k.property
  refine ⟨⟨quotientHom F ζ hζ (archProjection F ζ hζ x),
    archProjection_mem F ζ hζ K hK ⟨x, hx⟩⟩,
    finiteProjectionHom F ζ hζ x, ⟨x, hx, rfl⟩, ?_,
    archProjection_commutes_finite F ζ hζ x⟩
  change k.val = quotientHom F ζ hζ (archProjection F ζ hζ x) *
    quotientHom F ζ hζ (finiteProjection F ζ hζ x)
  rw [← map_mul, ← tuple_factorization]
  exact hxe.symm

 theorem kfinite_fullCompact (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (v : Functions F ζ hζ)
    (hv : Smooth F ζ hζ v) (hk : KFinite F ζ hζ K v) :
    KFinite F ζ hζ (PrincipalOfKP.iwasawaCompactSubgroupMax F ζ hζ) v := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨S, hS, hvS, hs⟩ := hk
  letI : Module.Finite ℂ S := hS
  obtain ⟨U, hU⟩ := hv.2.2
  let A := K ⊓ Subgroup.centralizer (KPGlobalTorusFunctionData.finitePart F ζ hζ : Set _)
  let W := Submodule.span ℂ (Set.range (fun a : A => rightAction F ζ hζ a.val v))
  have hWS : W ≤ S := by
    apply Submodule.span_le.mpr
    rintro w ⟨a, rfl⟩
    exact hs ⟨a.val, a.property.1⟩ v hvS
  letI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWS
  have hWU : ∀ w ∈ W, ∀ g u, u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U →
      w (g * u) = w g := by
    intro w hw
    apply Submodule.span_induction (p := fun w _ => ∀ g u,
      u ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U → w (g * u) = w g)
      ?_ ?_ ?_ ?_ hw
    · rintro w ⟨a, rfl⟩ g u hu
      obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hu
      have hc : b.val * a.val = a.val * b.val := a.property.2 b.val b.property
      change v (g * b.val * a.val) = v (g * a.val)
      rw [mul_assoc, hc, ← mul_assoc]
      exact hU _ _ ⟨b, hb, rfl⟩
    · simp
    · intro x y hx hy ihx ihy g u hu
      simp only [Pi.add_apply, ihx g u hu, ihy g u hu]
    · intro c x hx ih g u hu
      simp only [Pi.smul_apply, ih g u hu]
  let translate : KPGlobalTorusFunctionData.finitePart F ζ hζ →
      (W →ₗ[ℂ] Functions F ζ hζ) := fun b =>
    (rightAction F ζ hζ b.val).comp W.subtype
  have ht : IsLocallyConstant translate := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro b
    have he : ∀ᶠ l : KPGlobalTorusFunctionData.finitePart F ζ hζ in 𝓝 b,
        b⁻¹ * l ∈ U.toOpenSubgroup :=
      (continuous_const.mul continuous_id).continuousAt
        (by simpa using U.toOpenSubgroup.mem_nhds_one)
    filter_upwards [he] with l hl
    apply LinearMap.ext
    intro w
    funext g
    have hu : (b⁻¹ * l).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
      ⟨b⁻¹ * l, hl, rfl⟩
    simpa [translate, rightAction, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using
      hWU w.val w.property (g * b.val) _ hu
  let B := Set.range (fun b : finiteCompactSet F ζ hζ => translate b.val)
  letI : CompactSpace (finiteCompactSet F ζ hζ) :=
    isCompact_iff_compactSpace.mp (finiteCompactSet_compact F ζ hζ)
  letI : Finite B := (ht.comp_continuous continuous_subtype_val).range_finite.to_subtype
  let spaces : B → Submodule ℂ (Functions F ζ hζ) := fun t => t.val.range
  haveI : ∀ t, FiniteDimensional ℂ (spaces t) := fun t => inferInstanceAs
    (FiniteDimensional ℂ t.val.range)
  haveI : FiniteDimensional ℂ ↥(⨆ t : B, spaces t) := inferInstance
  let T := Submodule.span ℂ (Set.range (fun k : PrincipalOfKP.iwasawaCompactSubgroupMax F ζ hζ =>
    rightAction F ζ hζ k.val v))
  have hT : T ≤ ⨆ t : B, spaces t := by
    apply Submodule.span_le.mpr
    rintro w ⟨k, rfl⟩
    obtain ⟨a, b, hb, he, hc⟩ := fullCompact_factorization_commuting F ζ hζ K hK k
    let a' : A := ⟨a.val, a.property, fun c h => (hc ⟨c,h⟩).eq.symm⟩
    let t : B := ⟨translate b, Set.mem_range_self (⟨b,hb⟩ : finiteCompactSet F ζ hζ)⟩
    apply Submodule.mem_iSup_of_mem t
    apply LinearMap.mem_range.mpr
    refine ⟨⟨rightAction F ζ hζ a'.val v, Submodule.subset_span ⟨a',rfl⟩⟩, ?_⟩
    ext g
    change v (g * b.val * a.val) = v (g * k.val)
    rw [he, mul_assoc, (hc b).eq.symm]
  letI : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le hT
  refine ⟨T, inferInstance, Submodule.subset_span ⟨1, ?_⟩, ?_⟩
  · ext g; simp [rightAction]
  · intro k w hw
    apply Submodule.span_induction (p := fun w _ => rightAction F ζ hζ k.val w ∈ T)
      ?_ ?_ ?_ ?_ hw
    · rintro w ⟨l,rfl⟩
      exact Submodule.subset_span ⟨k*l, by ext g; simp [rightAction, mul_assoc]⟩
    · exact T.zero_mem
    · intro x y hx hy ihx ihy; exact T.add_mem ihx ihy
    · intro c x hx ih; exact T.smul_mem c ih

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer

end

section

noncomputable section
open scoped NumberField Classical Topology
open NumberField
namespace DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer
open KPLiteralRaw KPAdelicCoverRestrictedProduct
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology

private theorem finite_translate_locallyConstant (v : Functions F ζ hζ)
    (hv : Smooth F ζ hζ v) :
    IsLocallyConstant (fun b : KPGlobalTorusFunctionData.finitePart F ζ hζ =>
      rightAction F ζ hζ b.val v) := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (adelic_pgl_topological_cover F ζ hζ).2.2.1
  obtain ⟨U, hU⟩ := hv.2.2
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro b
  have he : ∀ᶠ l : KPGlobalTorusFunctionData.finitePart F ζ hζ in 𝓝 b,
      b⁻¹ * l ∈ U.toOpenSubgroup :=
    (continuous_const.mul continuous_id).continuousAt
      (by simpa using U.toOpenSubgroup.mem_nhds_one)
  filter_upwards [he] with l hl
  funext g
  have hu : (b⁻¹ * l).val ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U :=
    ⟨b⁻¹ * l, hl, rfl⟩
  simpa [rightAction, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using
    hU (g * b.val) _ hu

 theorem finiteCompact_translate_range (v : Functions F ζ hζ)
    (hv : Smooth F ζ hζ v) :
    (Set.range (fun b : finiteCompactSet F ζ hζ => rightAction F ζ hζ b.val.val v)).Finite := by
  letI : CompactSpace (finiteCompactSet F ζ hζ) :=
    isCompact_iff_compactSpace.mp (finiteCompactSet_compact F ζ hζ)
  exact ((finite_translate_locallyConstant F ζ hζ v hv).comp_continuous
    continuous_subtype_val).range_finite

open KPLiteralChamber

 theorem literal_zero_mem_canonical_core (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    literalSource F ζ hζ K f 0 ∈ KPMsRationalCompactCrossPairing.sourceCore F ζ hζ
      (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ) := by
  obtain ⟨S, hS, hfS, hstable⟩ := kfinite_fullCompact F ζ hζ K hK (f.val 0)
    (f.property.1 0).1 f.property.2.2
  letI : Module.Finite ℂ S := hS
  let e : KPMsRationalCompactCrossPairing.Source F ζ hζ 0 →ₗ[ℂ] Functions F ζ hζ :=
    { toFun := fun v => v.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Injective e := by intro v w h; exact Subtype.ext h
  let T : KPGlobalEisensteinData.CompactTypeStage
      ((KPGlobalTorusFunctionData.borelRightTranslation F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0)).comp
          (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ).K.subtype) :=
    { space := S.comap e
      finiteDimensional := FiniteDimensional.of_injective
        (e.restrict (fun _ hv => hv : ∀ v ∈ S.comap e, e v ∈ S))
        (by
          intro v w h
          apply Subtype.ext
          apply he
          exact congrArg (fun x : S => (x : Functions F ζ hζ)) h)
      invariant := by intro k v hv; exact hstable k (e v) hv }
  obtain ⟨p, hp⟩ := literal_zero_induced_lift F ζ hζ K hK f
  have hs : literalSource F ζ hζ K f 0 ∈
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
    refine ⟨p, ?_⟩
    apply Subtype.ext
    funext g
    rw [KPGlobalTorusBorelTwistCompatibility.scalarSection_formula, hp]
    simp [KPGlobalTorusFunctionData.deltaHalf, literalSource]
  obtain ⟨U, hU⟩ := (f.property.1 0).1.2.2
  apply Submodule.mem_iSup_of_mem U
  apply Submodule.mem_iSup_of_mem T
  refine ⟨⟨hs, ?_⟩, hfS⟩
  intro u
  apply Subtype.ext
  funext g
  exact hU g u.val.val (Subgroup.mem_map.mpr ⟨u.val, u.property, rfl⟩)

open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming cutFlat → cutFlat
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming cutCore → cutCore
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming cutCore_formula → cutCore_formula
open _root_.DedekindZetaZeroFree.KPLiteralExceptionalResidue.DiscrepancyCuts renaming reweight_expansion_in_literal_core → reweight_expansion_in_literal_core

 def canonicalCutCore (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (a : ℝ) (f : Flat F ζ hζ K) :
    KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatFullProductIwasawa.iwasawaData F ζ hζ) :=
  ⟨literalSource F ζ hζ K (cutFlat F ζ hζ K hK a f) 0,
    literal_zero_mem_canonical_core F ζ hζ K hK (cutFlat F ζ hζ K hK a f)⟩

 theorem reweight_expansion_in_canonical_core (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (f : Flat F ζ hζ K) :
    ∃ C : Finset ℝ, ∀ (s : ℂ) (g : G F ζ hζ),
      Complex.exp (-s * (KPContFlatFullProductIwasawa.alpha F ζ hζ g : ℂ)) * f.val s g =
        ∑ a ∈ C, Complex.exp (s * (a : ℂ)) * (canonicalCutCore F ζ hζ K hK a f).val.val g := by
  obtain ⟨C,hC⟩ := reweight_expansion_in_literal_core F ζ hζ K hK f
  exact ⟨C,hC⟩

end DedekindZetaZeroFree.KPLiteralExceptionalResidue.CompactTupleTransfer

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.RaisingOperators.SphericalDerivativeReconstruction
section









noncomputable section
open scoped Classical NumberField NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry

theorem matrixExp_single_slot
    (F : Type) [Field F] [NumberField F] (w : NumberField.InfinitePlace F)
    (i : Fin 3) (j : Fin 2) (t : ℝ) :
    KPSmoothLocalQuotientCharts.matrixExp F (t • Pi.single (w, i, j) 1) =
      Function.update (fun _ => (1 : Matrix.ProjGenLinGroup (Fin 2) ℂ)) w
        (Matrix.ProjGenLinGroup.mk
          (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • slotLieMatrix i j))) := by
  funext v
  have he : KPSmoothLocalQuotientCharts.lieMatrix F (t • Pi.single (w, i, j) 1) v =
      if v = w then (t : ℂ) • slotLieMatrix i j else 0 := by
    by_cases hv : v = w
    · subst v
      ext a b
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [KPSmoothLocalQuotientCharts.lieMatrix, slotLieMatrix, Pi.single_apply,
          Complex.ext_iff]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [KPSmoothLocalQuotientCharts.lieMatrix, slotLieMatrix, Pi.single_apply, hv,
          Complex.ext_iff]
  simp only [KPSmoothLocalQuotientCharts.matrixExp, he]
  by_cases hv : v = w
  · subst v
    simp [KPSmoothActualFlowData.matrixExponential]
  · simp [hv]

theorem actualRight_single_slot
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (b : Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))
    (f : KPGlobalTorusFunctionData.G F ζ hζ → ℂ) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    KPContActualSphericalRightFieldIdentification.actualRight F ζ hζ b f g =
      deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update (fun _ => (1 : Matrix.ProjGenLinGroup (Fin 2) ℂ))
          (KPContActualSphericalRightFieldIdentification.lieEnumeration F b).1
          (Matrix.ProjGenLinGroup.mk (KPSmoothActualFlowData.matrixExponential
            ((t : ℂ) • slotLieMatrix
              (KPContActualSphericalRightFieldIdentification.lieEnumeration F b).2.1
              (KPContActualSphericalRightFieldIdentification.lieEnumeration F b).2.2)))))) 0 := by
  unfold KPContActualSphericalRightFieldIdentification.actualRight
  congr 1
  funext t
  rw [matrixExp_single_slot]

 theorem insertion_commutes_finite
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a) c.val := by
  apply DedekindZetaZeroFree.RepresentationTheory.ArchFiniteSplitting.insertion_commutes_finite
    F ζ hζ a ⟨c.val, ?_⟩
  obtain ⟨x, hx, he⟩ := c.property
  exact Subgroup.mem_map.mpr ⟨x, fun w => Subgroup.mem_iInf.mp hx w, he⟩

 theorem update_mul_single
    (F : Type) [Field F] [NumberField F] (w : NumberField.InfinitePlace F)
    (a : KPSmoothActualFlowData.GInfinity F)
    (g h : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
    Function.update a w g * Function.update (fun _ => 1) w h =
      Function.update a w (g * h) := by
  funext v
  by_cases hv : v = w <;> simp [hv]

theorem slice_actualRight_native
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : NumberField.InfinitePlace F) (i : Fin 3) (j : Fin 2)
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : ∀ g : KPCplxCharacterHaar.ComplexGL2,
      h (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) = f g)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    KPContActualSphericalRightFieldIdentification.actualRight F ζ hζ
      ((KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm (w, i, j)) h
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) =
      KPContHolomorphicKGeneration.rightLieFunction (slotLieMatrix i j) f g := by
  rw [actualRight_single_slot]
  simp only [Equiv.apply_symm_apply]
  unfold KPContHolomorphicKGeneration.rightLieFunction
  rw [← DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.rightDerivative_fderiv]
  congr 1
  funext t
  let e := Matrix.ProjGenLinGroup.mk
    (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • slotLieMatrix i j))
  have hc := insertion_commutes_finite F ζ hζ
    (Function.update (fun _ => 1) w e) c
  have hm := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
  have he : (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) *
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (Function.update (fun _ => 1) w e) =
      KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk
          (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • slotLieMatrix i j)))) * c.val := by
    rw [mul_assoc, hc.eq.symm, ← mul_assoc, ← hm, update_mul_single, ← map_mul]
  exact (congrArg h he).trans (hf _)

theorem slice_actualRightWord_native
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : NumberField.InfinitePlace F) (r : List (Fin 3 × Fin 2))
    (a : KPSmoothActualFlowData.GInfinity F)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ)
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : ∀ g : KPCplxCharacterHaar.ComplexGL2,
      h (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) = f g)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
      (r.map (fun ij => (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm
        (w, ij.1, ij.2))) h
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (Function.update a w (Matrix.ProjGenLinGroup.mk g)) * c.val) =
      KPContHolomorphicKGeneration.rightWord KPCplxPrincipalSeriesCharts.positiveParameter
        (r.map (fun ij => slotLieMatrix ij.1 ij.2)) f g := by
  induction r generalizing h f g with
  | nil => exact hf g
  | cons ij r ih =>
    simp only [List.map_cons, KPContActualSphericalRightFieldIdentification.actualRightWord,
      KPContHolomorphicKGeneration.rightWord, List.foldr_cons]
    apply slice_actualRight_native F ζ hζ w ij.1 ij.2 a c
      (KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
        (r.map (fun ij => (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm
          (w, ij.1, ij.2))) h)
      (KPContHolomorphicKGeneration.rightWord KPCplxPrincipalSeriesCharts.positiveParameter
        (r.map (fun ij => slotLieMatrix ij.1 ij.2)) f)
      (fun g => ih h f hf g) g

def nativeSlotRight (i : Fin 3) (j : Fin 2)
    (f : KPCplxCharacterHaar.ComplexGL2 → ℂ) (g : KPCplxCharacterHaar.ComplexGL2) : ℂ :=
  deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential
    ((t : ℂ) • slotLieMatrix i j))) 0

def nativeSlotWord (r : List (Fin 3 × Fin 2))
    (f : KPCplxCharacterHaar.ComplexGL2 → ℂ) : KPCplxCharacterHaar.ComplexGL2 → ℂ :=
  r.foldr (fun ij => nativeSlotRight ij.1 ij.2) f

theorem actualRight_pure_tensor
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (w : NumberField.InfinitePlace F) (i : Fin 3) (j : Fin 2)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (C : ℂ)
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (f : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 → ℂ)
    (hf : ∀ a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2,
      h (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val) = C * ∏ v, f v (a v))
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    KPContActualSphericalRightFieldIdentification.actualRight F ζ hζ
      ((KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm (w, i, j)) h
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val) =
      C * ∏ v, (Function.update f w
        (nativeSlotRight i j (f w))) v (a v) := by
  rw [actualRight_single_slot]
  simp only [Equiv.apply_symm_apply]
  have he (t : ℝ) :
      h ((KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val) *
        KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk
            (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • slotLieMatrix i j))))) =
      C * (f w (a w * KPSmoothActualFlowData.matrixExponential
        ((t : ℂ) • slotLieMatrix i j))) * ∏ v ∈ Finset.univ.erase w, f v (a v) := by
    let e := KPSmoothActualFlowData.matrixExponential ((t : ℂ) • slotLieMatrix i j)
    have hc := insertion_commutes_finite F ζ hζ
      (Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk e)) c
    have hm := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.1
    have ha : (fun v => Matrix.ProjGenLinGroup.mk (a v)) *
        Function.update (fun _ => 1) w (Matrix.ProjGenLinGroup.mk e) =
        (fun v => Matrix.ProjGenLinGroup.mk ((Function.update a w (a w * e)) v)) := by
      funext v
      by_cases hv : v = w <;> simp [hv, map_mul]
    rw [mul_assoc, hc.eq.symm, ← mul_assoc, ← hm, ha, hf]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
    simp only [Function.update_self]
    rw [mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro v hv
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [show (fun t : ℝ => h _) = (fun t : ℝ =>
      C * (f w (a w * KPSmoothActualFlowData.matrixExponential
        ((t : ℂ) • slotLieMatrix i j))) * ∏ v ∈ Finset.univ.erase w, f v (a v)) from funext he]
  rw [deriv_mul_const_field, deriv_const_mul_field]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w)]
  simp only [Function.update_self]
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro v hv
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

def wordAtSlot {F : Type} [Field F] [NumberField F]
    (v : NumberField.InfinitePlace F)
    (r : List (KPContActualSphericalRightFieldIdentification.LieIndex F)) :
    List (Fin 3 × Fin 2) :=
  r.filterMap (fun b => if b.1 = v then some b.2 else none)

theorem actualRightWord_pure_tensor
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (r : List (KPContActualSphericalRightFieldIdentification.LieIndex F))
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (C : ℂ)
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (f : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 → ℂ)
    (hf : ∀ a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2,
      h (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val) = C * ∏ v, f v (a v))
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
      (r.map (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm) h
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val) =
      C * ∏ v, nativeSlotWord (wordAtSlot v r) (f v) (a v) := by
  induction r generalizing h f a with
  | nil => simpa [wordAtSlot, nativeSlotWord,
      KPContActualSphericalRightFieldIdentification.actualRightWord] using hf a
  | cons b r ih =>
    simp only [List.map_cons, KPContActualSphericalRightFieldIdentification.actualRightWord]
    rw [actualRight_pure_tensor F ζ hζ b.1 b.2.1 b.2.2 c C _
      (fun v => nativeSlotWord (wordAtSlot v r) (f v)) (fun a => ih h f hf a)]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    by_cases he : v = b.1
    · subst v
      simp [wordAtSlot, nativeSlotWord]
    · simp [wordAtSlot, nativeSlotWord, he, Ne.symm he]

theorem nativeSlotWord_principal_series
    (r : List (Fin 3 × Fin 2))
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (g : KPCplxCharacterHaar.ComplexGL2) :
    nativeSlotWord r f g =
      KPContHolomorphicKGeneration.rightWord KPCplxPrincipalSeriesCharts.positiveParameter
        (r.map (fun ij => slotLieMatrix ij.1 ij.2)) f g := by
  induction r generalizing f g with
  | nil => rfl
  | cons ij r ih =>
    change nativeSlotRight ij.1 ij.2 (nativeSlotWord r f) g =
      KPContHolomorphicKGeneration.rightLieDerivative KPCplxPrincipalSeriesCharts.positiveParameter
        (slotLieMatrix ij.1 ij.2)
        (KPContHolomorphicKGeneration.rightWord KPCplxPrincipalSeriesCharts.positiveParameter
          (r.map (fun ij => slotLieMatrix ij.1 ij.2)) f) g
    unfold nativeSlotRight
    have he : nativeSlotWord r f =
        (KPContHolomorphicKGeneration.rightWord KPCplxPrincipalSeriesCharts.positiveParameter
          (r.map (fun ij => slotLieMatrix ij.1 ij.2)) f :
          KPCplxCharacterHaar.ComplexGL2 → ℂ) := funext (ih f)
    rw [he, DedekindZetaZeroFree.RepresentationTheory.KPSmoothCoreCasimirEnergy.CasimirHessian.rightDerivative_fderiv]
    rfl

theorem actualRightWord_principal_tensor
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (r : List (KPContActualSphericalRightFieldIdentification.LieIndex F))
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (C : ℂ)
    (h : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (f : NumberField.InfinitePlace F →
      KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : ∀ a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2,
      h (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val) = C * ∏ v, f v (a v))
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
      (r.map (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm) h
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun v => Matrix.ProjGenLinGroup.mk (a v)) * c.val) =
      C * ∏ v, KPContHolomorphicKGeneration.rightWord
        KPCplxPrincipalSeriesCharts.positiveParameter
        ((wordAtSlot v r).map (fun ij => slotLieMatrix ij.1 ij.2)) (f v) (a v) := by
  rw [actualRightWord_pure_tensor F ζ hζ r c C h (fun v => (f v : _ → ℂ)) hf a]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  exact nativeSlotWord_principal_series _ _ _

private theorem finite_arch_projection_eq_one
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ c.val = 1 := by
  apply PGLComplex.AdelicSlicesRaw.finiteSubgroup_le_archProjection_ker F ζ hζ
  obtain ⟨x, hx, he⟩ := c.property
  exact Subgroup.mem_map.mpr ⟨x, fun w => Subgroup.mem_iInf.mp hx w, he⟩

private theorem alpha_arch_finite_formula
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) :
    KPContFlatSourceRecipe.alpha F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
      (∑ w, KPContFlatLogNormSmooth.complexMatrixLogNorm (a w)) +
        KPContFlatSourceRecipe.alpha F ζ hζ c.val := by
  have hc := finite_arch_projection_eq_one F ζ hζ c
  have hα := KPContFlatLogNormSmooth.alpha_eq_arch_sum_add_finite F ζ hζ c.val
  have hαc : KPContFlatLogNormSmooth.finiteLogNorm F ζ hζ c.val =
      KPContFlatSourceRecipe.alpha F ζ hζ c.val := by
    have h1 : KPContFlatLogNormSmooth.complexProjectiveLogNorm 1 = 0 := by
      rw [← map_one (Matrix.ProjGenLinGroup.mk), KPContFlatLogNormSmooth.complexProjectiveLogNorm_mk]
      norm_num [KPContFlatLogNormSmooth.complexMatrixLogNorm]
    rw [hc] at hα
    simpa only [Pi.one_apply, h1, Finset.sum_const_zero, zero_add,
      KPContFlatSourceRecipe.alpha] using hα.symm
  unfold KPContFlatSourceRecipe.alpha
  rw [show KPSmoothActualFlowData.archimedeanInsertion F ζ hζ =
    PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ from rfl]
  rw [KPContFlatLogNormSmooth.alpha_eq_arch_sum_add_finite, map_mul,
    PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion, hc, mul_one]
  have hfin : KPContFlatLogNormSmooth.finiteComponent F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) = c.val := by
    rw [show KPSmoothActualFlowData.archimedeanInsertion F ζ hζ =
      PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ from rfl]
    unfold KPContFlatLogNormSmooth.finiteComponent
    rw [map_mul, PGLComplex.AdelicSlicesRaw.archProjection_archimedeanInsertion, hc, mul_one]
    group
  have hfin' : KPContFlatLogNormSmooth.finiteLogNorm F ζ hζ
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
      KPContFlatLogNormSmooth.finiteLogNorm F ζ hζ c.val := by
    unfold KPContFlatLogNormSmooth.finiteLogNorm
    rw [hfin]
    have hcc : KPContFlatLogNormSmooth.finiteComponent F ζ hζ c.val = c.val := by
      unfold KPContFlatLogNormSmooth.finiteComponent
      rw [hc, show PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ 1 = 1 from
        (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1]
      simp
    rw [hcc]
  rw [show PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ =
    KPSmoothActualFlowData.archimedeanInsertion F ζ hζ from rfl, hfin', hαc]
  congr 1
  exact Finset.sum_congr rfl (fun w _ => KPContFlatLogNormSmooth.complexProjectiveLogNorm_mk (a w))

private theorem flatR_pure_tensor_formula
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (C : ℂ)
    (f : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 → ℂ)
    (hf : ∀ a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2,
      t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) = C * ∏ w, f w (a w))
    (s : ℂ) (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    (KPContFlatSourceRecipe.flatR F ζ hζ s t).val
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
      (Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℂ))*C) *
        ∏ w, (Complex.exp (s * (KPContFlatLogNormSmooth.complexMatrixLogNorm (a w) : ℂ))*f w (a w)) := by
  rw [KPContFlatSourceRecipe.flatR_formula, alpha_arch_finite_formula F ζ hζ, hf]
  push_cast
  rw [mul_add, Complex.exp_add, Finset.prod_mul_distrib, ← Complex.exp_sum]
  simp only [Finset.mul_sum]
  ring

private theorem complex_spherical_twist (s : ℂ) (g : KPCplxCharacterHaar.ComplexGL2) :
    Complex.exp (s * (KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ)) *
      KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter g =
        KPContHolomorphicKGeneration.complexSpherical s g := by
  have hr : 0 < ‖((g : Matrix (Fin 2) (Fin 2) ℂ).det)‖ /
      (‖g 1 0‖^2+‖g 1 1‖^2) := by
    have hsq := KPContFlatLogNormSmooth.complexMatrixLogNorm_argument_pos g
    have hn : 0 ≤ ‖((g : Matrix (Fin 2) (Fin 2) ℂ).det)‖ /
        (‖g 1 0‖^2+‖g 1 1‖^2) := by positivity
    nlinarith
  rw [← KPContHolomorphicKGeneration.complexSpherical_zero]
  unfold KPContFlatLogNormSmooth.complexMatrixLogNorm KPContHolomorphicKGeneration.complexSpherical
  dsimp only [KPCplxPrincipalSeriesCharts.bottomRowNormSq]
  rw [Real.log_pow, ← Complex.exp_add]
  push_cast
  congr 1
  change s * (2 * (Real.log (‖((g : Matrix (Fin 2) (Fin 2) ℂ).det)‖ /
    (‖g 1 0‖^2+‖g 1 1‖^2)) : ℂ)) + _ = _
  have hdet : ((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ).det := rfl
  rw [hdet]
  ring

private theorem spherical_word_matrix_smooth (w : KPContHolomorphicKGeneration.RealLieWord) (s : ℂ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (KPCplxPrincipalSeriesCharts.matrixFunction (KPContHolomorphicKGeneration.complexSphericalWord w s))
      {g | g.det ≠ 0} := by
  obtain ⟨n,p,h,hh,he⟩ := ActualRaisingLocal.sphericalWord_polynomial_smooth_factors w
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun g => s * (KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ)) {g | g.det ≠ 0} := by
    apply ContDiffOn.mul contDiffOn_const
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      (KPContFlatLogNormSmooth.complexMatrixLogNorm_contDiffOn.of_le (by simp))
  have hf := ((KPCplxPrincipalSeriesCharts.principalSeries_mem_iff _ _).mp
    (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter).property).2
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞) (fun g => ∑ j, (p j).eval s * h j g) {g | g.det ≠ 0} := by
    apply ContDiffOn.sum
    intro j hj
    exact contDiffOn_const.mul (hh j)
  apply ((hs.cexp.mul hf).mul hsum).congr
  intro g hg
  let a := Matrix.GeneralLinearGroup.mkOfDetNeZero g hg
  have hm (f : KPCplxCharacterHaar.ComplexGL2 → ℂ) :
      KPCplxPrincipalSeriesCharts.matrixFunction f g = f a := by
    simp only [KPCplxPrincipalSeriesCharts.matrixFunction]
    rw [dite_eq_left (show g.det ≠ 0 from hg)]
  rw [hm, he, ← complex_spherical_twist]
  rw [hm (KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter)]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem parameter_path_hasDeriv_components (g : KPCplxCharacterHaar.ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, HasDerivAt (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j) (((g : Matrix (Fin 2) (Fin 2) ℂ) * M) i j) 0 := by
  letI : @CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ)
      (inferInstance : NormedRing (Matrix (Fin 2) (Fin 2) ℂ)).toUniformSpace := by
    change CompleteSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) M (0 : ℝ)
  have hmat := h.const_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hmat
  intro i j
  have hi := (ContinuousLinearMap.proj i : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  have he : (fun t : ℝ => (t : ℂ) • M) = fun t => t • M := by
    funext t; ext i j; simp [Complex.real_smul]
  convert hj using 1
  · funext t
    change ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) i j =
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp (t • M)) i j
    rw [congrFun he t]
  · rfl

open scoped Matrix.Norms.Elementwise in
private theorem rightDerivative_smooth_fderiv (f : KPCplxCharacterHaar.ComplexGL2 → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (KPCplxPrincipalSeriesCharts.matrixFunction f) {g | g.det ≠ 0})
    (g : KPCplxCharacterHaar.ComplexGL2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    deriv (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) 0 =
      fderiv ℝ (KPCplxPrincipalSeriesCharts.matrixFunction f) (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) := by
  have hmat : HasDerivAt (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M))
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) 0 :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (parameter_path_hasDeriv_components g M i))
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hc := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmat (by simp)
  have heq : (fun t : ℝ => f (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))) =
      KPCplxPrincipalSeriesCharts.matrixFunction f ∘ (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M)) := by
    funext t
    have hu := Matrix.GeneralLinearGroup.det_ne_zero (g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M))
    have he : ((g * KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M) := by congr 1
    dsimp only [Function.comp_def]
    rw [← he]
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos (show ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (KPSmoothActualFlowData.matrixExponential ((t : ℂ) • M) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
        simpa only [Units.val_mul] using hu)]
    apply congrArg f
    apply Units.ext
    rfl
  rw [heq]
  exact hc.deriv

open scoped Matrix.Norms.Elementwise in

private theorem nativeSlotWord_complex_spherical
    (r : List (Fin 3 × Fin 2)) (s : ℂ) (g : KPCplxCharacterHaar.ComplexGL2) :
    nativeSlotWord r (KPContHolomorphicKGeneration.complexSpherical s) g =
      KPContHolomorphicKGeneration.complexSphericalWord
        (r.map (fun ij => slotLieMatrix ij.1 ij.2)) s g := by
  induction r generalizing g with
  | nil => rfl
  | cons ij r ih =>
    change nativeSlotRight ij.1 ij.2 (nativeSlotWord r (KPContHolomorphicKGeneration.complexSpherical s)) g =
      KPContHolomorphicKGeneration.rightLieFunction (slotLieMatrix ij.1 ij.2)
        (KPContHolomorphicKGeneration.complexSphericalWord (r.map (fun ij => slotLieMatrix ij.1 ij.2)) s) g
    have he : nativeSlotWord r (KPContHolomorphicKGeneration.complexSpherical s) =
        KPContHolomorphicKGeneration.complexSphericalWord (r.map (fun ij => slotLieMatrix ij.1 ij.2)) s := funext ih
    unfold nativeSlotRight
    rw [he, rightDerivative_smooth_fderiv _ (spherical_word_matrix_smooth _ _)]
    rfl

theorem actualRightWord_flat_spherical_tensor
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (c : KPGlobalTorusFunctionData.finitePart F ζ hζ) (C : ℂ)
    (ht : ∀ a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2,
      t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) = C *
        ∏ w, KPCplxPrincipalSeriesCharts.sphericalSection KPCplxPrincipalSeriesCharts.positiveParameter (a w))
    (r : List (KPContActualSphericalRightFieldIdentification.LieIndex F))
    (s : ℂ) (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2) :
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
      (r.map (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm)
      ((KPContFlatSourceRecipe.flatR F ζ hζ s t).val)
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
      (Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℂ))*C) *
        ∏ w, KPContHolomorphicKGeneration.complexSphericalWord
          ((wordAtSlot w r).map (fun ij => slotLieMatrix ij.1 ij.2)) s (a w) := by
  have hf : ∀ a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2,
      (KPContFlatSourceRecipe.flatR F ζ hζ s t).val
        (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
        (Complex.exp (s * (KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℂ))*C) *
          ∏ w, KPContHolomorphicKGeneration.complexSpherical s (a w) := by
    intro a
    rw [flatR_pure_tensor_formula F ζ hζ t c C _ ht]
    simp_rw [complex_spherical_twist]
  rw [actualRightWord_pure_tensor F ζ hζ r c _ _ _ hf]
  simp_rw [nativeSlotWord_complex_spherical]

theorem sourceCore_le_scalarSmooth
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :
    KPMsRationalCompactCrossPairing.sourceCore F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ) ≤
      KPMsRationalCompactCrossPairing.scalarSmooth F ζ hζ
        (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) := by
  unfold KPMsRationalCompactCrossPairing.sourceCore KPGlobalEisensteinData.hcHeckeCore
  exact iSup_le fun _ => iSup_le fun _ => inf_le_left.trans inf_le_left

theorem source_common_level
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ U : KPMsRationalCompactCrossPairing.Level F ζ hζ,
      t ∈ KPContFlatCommonLevelKernel.CommonLevel F ζ hζ U ∧
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤ (KPContFlatSourceRecipe.D F ζ hζ).K ∧
      ∀ s g (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U),
        (KPContFlatSourceRecipe.flatR F ζ hζ s t).val (g * u.val) =
          (KPContFlatSourceRecipe.flatR F ζ hζ s t).val g := by
  obtain ⟨V, hV⟩ := KPGlobalResidualKernel.ScatteringResidue.scalarSmooth_exists_right_level
    (KPMsRationalCompactCrossPairing.sourcePolarization F ζ hζ 0) t.val
    (sourceCore_le_scalarSmooth F ζ hζ t.property)
  obtain ⟨K, hK⟩ := KPCompactFiniteLevel.exists_level F ζ hζ
  let U : KPMsRationalCompactCrossPairing.Level F ζ hζ :=
    ⟨V.toOpenSubgroup ⊓ K.toOpenSubgroup, V.isCompact.inter_right K.toOpenSubgroup.isClosed⟩
  have hUV : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ V := Subgroup.map_mono inf_le_left
  have hUK : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ K := Subgroup.map_mono inf_le_right
  have halpha (g : KPGlobalTorusFunctionData.G F ζ hζ)
      (u : KPGlobalTorusFunctionData.globalLevel F ζ hζ U) :
      KPContFlatSourceRecipe.alpha F ζ hζ (g * u.val) = KPContFlatSourceRecipe.alpha F ζ hζ g :=
    KPContFlatFullProductIwasawa.alpha_mul_compact F ζ hζ g ⟨u.val, hK (hUK u.property)⟩
  refine ⟨U, ?_, hUK.trans hK, ?_⟩
  · intro g u
    refine ⟨hV g ⟨u.val, hUV u.property⟩, ?_⟩
    rw [halpha g u, sub_self, Complex.ofReal_zero, zero_mul]
  · intro s g u
    rw [KPContFlatSourceRecipe.flatR_formula, KPContFlatSourceRecipe.flatR_formula,
      halpha g u, hV g ⟨u.val, hUV u.property⟩]

theorem spherical_source_reconstruction
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ))
    (ht : t ∈ KPContFlatCommonLevelKernel.rightKInfinityFixed F ζ hζ) :
    ∃ (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (v : KPContActualSphericalFlatStage.Stage F ζ hζ U),
      ∀ s g, (KPContFlatSourceRecipe.flatR F ζ hζ s t).val g =
        KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ []
          ((KPContFlatSourceRecipe.flatR F ζ hζ s v.val).val) g := by
  obtain ⟨U, hU, _, _⟩ := source_common_level F ζ hζ t
  exact ⟨U, ⟨t, hU, ht⟩, fun _ _ => rfl⟩

theorem actual_source_flat_finite_pure_core
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (n : ℕ) (v : Fin n → KPContActualSphericalFlatStage.Stage F ζ hζ U)
      (f : Fin n → NumberField.InfinitePlace F →
        KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter),
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤ (KPContFlatSourceRecipe.D F ζ hζ).K ∧
      (∀ j w, KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter (f j w)) ∧
      ∀ (s : ℂ) (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
        (KPContFlatSourceRecipe.flatR F ζ hζ s t).val
          (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
            (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
          ∑ j, (KPContFlatSourceRecipe.flatR F ζ hζ s (v j).val).val c.val *
            ∏ w, Complex.exp (s * (KPContFlatLogNormSmooth.complexMatrixLogNorm (a w) : ℂ)) * f j w (a w) := by
  obtain ⟨U,n,v,f,hU,hf,he⟩ := actual_source_finite_pure_core F ζ hζ t
  refine ⟨U,n,v,f,hU,hf,?_⟩
  intro s a c
  rw [KPContFlatSourceRecipe.flatR_formula, alpha_arch_finite_formula F ζ hζ, he,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [KPContFlatSourceRecipe.flatR_formula, Finset.prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  rw [mul_add, Complex.exp_add, Finset.mul_sum]
  ring

 def raisingTracelessCoordinates (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![(X 0 0 - X 1 1)/2, X 0 1, X 1 0]

open ActualRaisingLocal.SphericalReseeding in

private theorem source_finite_pure_with_spherical_formula
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (n : ℕ) (v : Fin n → KPContActualSphericalFlatStage.Stage F ζ hζ U)
      (f : Fin n → NumberField.InfinitePlace F →
        KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter),
      KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤ (KPContFlatSourceRecipe.D F ζ hζ).K ∧
      (∀ j w, KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter (f j w)) ∧
      (∀ (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
        t.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
          ∑ j, (v j).val.val.val c.val * ∏ w, f j w (a w)) ∧
      ∀ j (a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2)
        (c : KPGlobalTorusFunctionData.finitePart F ζ hζ),
        (v j).val.val.val (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
          (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) =
          (v j).val.val.val c.val * ∏ w, KPCplxPrincipalSeriesCharts.sphericalSection
            KPCplxPrincipalSeriesCharts.positiveParameter (a w) := by
  obtain ⟨U₀,htU,hUK,_⟩ := source_common_level F ζ hζ t
  obtain ⟨n,m,k,A,f,hf,he⟩ := actual_source_uniform_finite_evaluation_separation F ζ hζ t
  have hb := fun j : Fin n => actual_source_finite_evaluation_spherical_reseeding F ζ hζ t
    U₀ htU hUK m k (A j)
  choose V v hV hVK hv hvfiber using hb
  let H := U₀.toOpenSubgroup ⊓ Finset.univ.inf (fun j : Fin n => (V j).toOpenSubgroup)
  let U : KPMsRationalCompactCrossPairing.Level F ζ hζ :=
    ⟨H, U₀.isCompact.of_isClosed_subset H.isClosed (fun _ hx => hx.1)⟩
  have hUU : U.toOpenSubgroup ≤ U₀.toOpenSubgroup := inf_le_left
  have hUV (j : Fin n) : U.toOpenSubgroup ≤ (V j).toOpenSubgroup :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ j))
  have hglobal (j : Fin n) : KPGlobalTorusFunctionData.globalLevel F ζ hζ U ≤
      KPGlobalTorusFunctionData.globalLevel F ζ hζ (V j) := Subgroup.map_mono (hUV j)
  let vv : Fin n → KPContActualSphericalFlatStage.Stage F ζ hζ U := fun j =>
    ⟨(v j).val, (fun g u => (v j).property.1 g ⟨u.val,hglobal j u.property⟩), (v j).property.2⟩
  have hInsertion : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (fun w => Matrix.ProjGenLinGroup.mk (1 : KPCplxCharacterHaar.ComplexGL2)) = 1 := by
    have h := (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1
    convert h using 1
    congr 1
  refine ⟨U,n,vv,f,(Subgroup.map_mono hUU).trans hUK,hf,?_,?_⟩
  rotate_left
  · intro j a c
    have hv1 := hv j (fun _ => 1) c
    simp only [sphericalProduct_one, one_mul, hInsertion] at hv1
    rw [hv j a c, mul_comm, ← hv1]
    rfl
  intro a c
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  have hc := hv j (fun _ => 1) c
  simp only [sphericalProduct_one, one_mul] at hc
  rw [hInsertion,one_mul] at hc
  exact congrArg (fun z => z * ∏ w, f j w (a w)) hc.symm

 def LocalClears (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter) : Prop :=
  ∃ (n : ℕ) (r : Fin n → List (Fin 3 × Fin 2)) (q : ℂ → ℂ) (b : Fin n → ℂ → ℂ),
    AnalyticOnNhd ℂ q Set.univ ∧ q 0 = 1 ∧ (∀ j, AnalyticOnNhd ℂ (b j) Set.univ) ∧
    ∀ (s : ℂ) (g : KPCplxCharacterHaar.ComplexGL2), q s * Complex.exp (s * (KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ)) * f g =
      ∑ j, b j s * KPContHolomorphicKGeneration.complexSphericalWord
        ((r j).map (fun ij => slotLieMatrix ij.1 ij.2)) s g

private theorem harmonic_local_clears (ℓ : ℕ)
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : f ∈ KPCplxIntertwinerEigenvalues.harmonicKType KPCplxPrincipalSeriesCharts.positiveParameter ℓ) :
    LocalClears f := by
  obtain ⟨n,W,q,b,hq,hq0,hb,he⟩ := ActualRaisingLocal.local_harmonic_cleared_word_reconstruction ℓ f hf
  have hex := fun j : Fin n => complex_spherical_word_six_real_expansion (W j)
  choose m r c hr using hex
  let I := Σ j : Fin n, Fin (m j)
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun k => r (e.symm k).1 (e.symm k).2, q,
    fun k s => b (e.symm k).1 s*c (e.symm k).1 (e.symm k).2, hq,hq0,
    fun k => (hb _).mul analyticOnNhd_const, ?_⟩
  intro s g
  have hlog : (KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ) =
      2*(Real.log (‖((Matrix.GeneralLinearGroup.det g : ℂˣ) : ℂ)‖ /
        KPCplxPrincipalSeriesCharts.bottomRowNormSq g) : ℂ) := by
    unfold KPContFlatLogNormSmooth.complexMatrixLogNorm KPCplxPrincipalSeriesCharts.bottomRowNormSq
    rw [Real.log_pow]; push_cast; rfl
  rw [hlog, show s*(2*(Real.log _ : ℂ)) = 2*s*(Real.log _ : ℂ) by ring, he]
  simp_rw [hr, Finset.mul_sum]
  have hsum := Fintype.sum_sigma (fun k : I => b k.1 s*c k.1 k.2 *
    KPContHolomorphicKGeneration.complexSphericalWord
      ((r k.1 k.2).map (fun ij => slotLieMatrix ij.1 ij.2)) s g)
  simp_rw [← mul_assoc]
  rw [← hsum]
  exact (Equiv.sum_comp e.symm _).symm

private theorem clears_zero : LocalClears (0 : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter) := by
  refine ⟨0, fun k => Fin.elim0 k, fun _ => 1, fun k => Fin.elim0 k,
    analyticOnNhd_const, rfl, fun k => Fin.elim0 k, ?_⟩
  intro s g
  simp

private theorem clears_add
    (f h : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : LocalClears f) (hh : LocalClears h) : LocalClears (f+h) := by
  obtain ⟨n,r,q,b,hq,hq0,hb,he⟩ := hf
  obtain ⟨m,u,p,d,hp,hp0,hd,hf⟩ := hh
  let I := Fin n ⊕ Fin m
  let e := Fintype.equivFin I
  let rr : I → List (Fin 3 × Fin 2) := Sum.elim r u
  let bb : I → ℂ → ℂ := Sum.elim (fun j s => p s*b j s) (fun j s => q s*d j s)
  refine ⟨Fintype.card I, rr ∘ e.symm, fun s => q s*p s, fun j => bb (e.symm j),
    hq.mul hp, by simp [hq0,hp0], ?_, ?_⟩
  · intro j
    change AnalyticOnNhd ℂ (bb (e.symm j)) Set.univ
    cases e.symm j with
    | inl k => exact hp.mul (hb k)
    | inr k => exact hq.mul (hd k)
  · intro s g
    have heq : (q s*p s)*Complex.exp (s*(KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ))*(f+h) g =
        p s*(q s*Complex.exp (s*(KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ))*f g) +
        q s*(p s*Complex.exp (s*(KPContFlatLogNormSmooth.complexMatrixLogNorm g : ℂ))*h g) := by
      change _ * _ * (f g+h g) = _; ring
    rw [heq, he, hf, Finset.mul_sum, Finset.mul_sum]
    have hsum := Equiv.sum_comp e.symm (fun j : I => bb j s *
      KPContHolomorphicKGeneration.complexSphericalWord ((rr j).map (fun ij => slotLieMatrix ij.1 ij.2)) s g)
    change _ = ∑ j, bb (e.symm j) s * KPContHolomorphicKGeneration.complexSphericalWord
      ((rr (e.symm j)).map (fun ij => slotLieMatrix ij.1 ij.2)) s g
    rw [hsum, Fintype.sum_sum_type]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl; intro j hj; dsimp [rr,bb]; ring
    · apply Finset.sum_congr rfl; intro j hj; dsimp [rr,bb]; ring

private theorem kfinite_local_clears
    (f : KPCplxPrincipalSeriesCharts.PrincipalSeries KPCplxPrincipalSeriesCharts.positiveParameter)
    (hf : KPContHolomorphicKGeneration.IsKFinite KPCplxPrincipalSeriesCharts.positiveParameter f) :
    LocalClears f := by
  obtain ⟨I,a,ha,he⟩ := RepresentationTheory.KPContHolomorphicKGenerationProve.kFinite_finite_harmonic_decomposition _ f hf
  rw [← he]
  clear he
  induction I using Finset.induction_on with
  | empty => simpa using clears_zero
  | @insert ℓ I hℓ ih =>
    rw [Finset.sum_insert hℓ]
    exact clears_add _ _ (harmonic_local_clears ℓ (a ℓ) (ha ℓ (Finset.mem_insert_self ℓ I)))
      (ih (fun k hk => ha k (Finset.mem_insert_of_mem hk)))

 def assembledWord {F : Type} [Field F] [NumberField F]
    (l : List (NumberField.InfinitePlace F)) (r : NumberField.InfinitePlace F → List (Fin 3 × Fin 2)) :
    List (KPContActualSphericalRightFieldIdentification.LieIndex F) :=
  l.flatMap (fun v => (r v).map (fun ij => (v,ij)))

private theorem assembledWord_slot {F : Type} [Field F] [NumberField F]
    (l : List (NumberField.InfinitePlace F)) (hl : l.Nodup)
    (r : NumberField.InfinitePlace F → List (Fin 3 × Fin 2)) (v : NumberField.InfinitePlace F) :
    wordAtSlot v (assembledWord l r) = if v ∈ l then r v else [] := by
  induction l with
  | nil => simp [assembledWord,wordAtSlot]
  | cons a l ih =>
    have hal : a ∉ l := (List.nodup_cons.mp hl).1
    have hll := (List.nodup_cons.mp hl).2
    have hfilter : wordAtSlot v ((r a).map (fun ij => (a,ij))) = if a = v then r a else [] := by
      unfold wordAtSlot
      rw [List.filterMap_map]
      by_cases h : a = v
      · subst a
        simp only [Function.comp_def, ite_true]
        change List.filterMap (some ∘ id) (r v) = r v
        rw [List.filterMap_eq_map, List.map_id]
      · simp only [Function.comp_def, h, ite_false]
        simp
    change wordAtSlot v (((r a).map (fun ij => (a,ij))) ++ assembledWord l r) = _
    unfold wordAtSlot at ⊢
    rw [List.filterMap_append]
    change wordAtSlot v ((r a).map (fun ij => (a,ij))) ++ wordAtSlot v (assembledWord l r) = _
    rw [hfilter, ih hll]
    by_cases hav : a = v
    · subst a; simp [hal]
    · simp [hav, Ne.symm hav]

private theorem assembled_all_slots {F : Type} [Field F] [NumberField F]
    (r : NumberField.InfinitePlace F → List (Fin 3 × Fin 2)) (v : NumberField.InfinitePlace F) :
    wordAtSlot v (assembledWord Finset.univ.toList r) = r v := by
  rw [assembledWord_slot _ (Finset.nodup_toList _) r v]
  simp

private theorem analytic_finite_prod {I : Type*} (l : Finset I) (f : I → ℂ → ℂ)
    (hf : ∀ i ∈ l, AnalyticOnNhd ℂ (f i) Set.univ) :
    AnalyticOnNhd ℂ (fun s => ∏ i ∈ l, f i s) Set.univ := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) Set.univ)
  | @insert i l hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i l)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem actual_cleared_spherical_derivative_reconstruction
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (t : KPMsRationalCompactCrossPairing.Vplus F ζ hζ
      (KPContFlatSourceRecipe.D F ζ hζ)) :
    ∃ (U : KPMsRationalCompactCrossPairing.Level F ζ hζ)
      (n : ℕ) (v : Fin n → KPContActualSphericalFlatStage.Stage F ζ hζ U)
      (w : Fin n → List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))
      (q : ℂ → ℂ) (b : Fin n → ℂ → ℂ),
      AnalyticOnNhd ℂ q KPContinuation.spectralDomain ∧ q 0 = 1 ∧
      (∀ j, AnalyticOnNhd ℂ (b j) KPContinuation.spectralDomain) ∧
      ∀ s ∈ KPContinuation.spectralDomain, ∀ g,
        q s * (KPContFlatSourceRecipe.flatR F ζ hζ s t).val g =
          ∑ j, b j s * KPContActualSphericalRightFieldIdentification.actualRightWord
            F ζ hζ (w j)
            ((KPContFlatSourceRecipe.flatR F ζ hζ s (v j).val).val) g := by
  obtain ⟨U,n,v,f,hU,hf,ht,hv⟩ := source_finite_pure_with_spherical_formula F ζ hζ t
  have hc := fun j w => kfinite_local_clears (f j w) (hf j w)
  choose m r q b hq hq0 hb he using hc
  let Q : ℂ → ℂ := fun s => ∏ j : Fin n, ∏ w : NumberField.InfinitePlace F, q j w s
  let P : Fin n → ℂ → ℂ := fun j s => ∏ w : NumberField.InfinitePlace F, q j w s
  let E : Fin n → ℂ → ℂ := fun j s => ∏ k ∈ Finset.univ.erase j, P k s
  let I := Σ j : Fin n, (w : NumberField.InfinitePlace F) → Fin (m j w)
  let e := Fintype.equivFin I
  let rr : I → List (KPContActualSphericalRightFieldIdentification.LieIndex F) :=
    fun k => assembledWord Finset.univ.toList (fun w => r k.1 w (k.2 w))
  let B : I → ℂ → ℂ := fun k s => E k.1 s * ∏ w : NumberField.InfinitePlace F, b k.1 w (k.2 w) s
  have hP j : AnalyticOnNhd ℂ (P j) Set.univ := analytic_finite_prod _ _ (fun w _ => hq j w)
  have hE j : AnalyticOnNhd ℂ (E j) Set.univ := analytic_finite_prod _ _ (fun k _ => hP k)
  have hQ : AnalyticOnNhd ℂ Q Set.univ := analytic_finite_prod _ _ (fun j _ => hP j)
  refine ⟨U,Fintype.card I, fun k => v (e.symm k).1,
    fun k => (rr (e.symm k)).map (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm,
    Q, fun k => B (e.symm k), hQ.mono (Set.subset_univ _), ?_, ?_, ?_⟩
  · simp [Q,hq0]
  · intro k
    exact ((hE (e.symm k).1).mul
      (analytic_finite_prod _ _ (fun w _ => hb (e.symm k).1 w ((e.symm k).2 w)))).mono (Set.subset_univ _)
  · intro s hs g
    let c : KPGlobalTorusFunctionData.finitePart F ζ hζ :=
      ⟨KPContFlatLogNormSmooth.finiteComponent F ζ hζ g, KPContFlatLogNormSmooth.finiteComponent_mem F ζ hζ g⟩
    let a : NumberField.InfinitePlace F → KPCplxCharacterHaar.ComplexGL2 :=
      fun w => (PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g w).out
    have hg : g = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
        (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val := by
      have ha : (fun w => Matrix.ProjGenLinGroup.mk (a w)) = PGLComplex.AdelicSlicesRaw.archProjection F ζ hζ g := by
        funext w; exact Quotient.out_eq _
      rw [ha]
      dsimp [c, KPContFlatLogNormSmooth.finiteComponent]
      rw [show KPSmoothActualFlowData.archimedeanInsertion F ζ hζ =
        PGLComplex.AdelicSlicesRaw.archimedeanInsertion F ζ hζ from rfl]
      group
    rw [hg, KPContFlatSourceRecipe.flatR_formula, alpha_arch_finite_formula F ζ hζ, ht, Finset.mul_sum]
    have hterm (j : Fin n) :
      Q s * (Complex.exp (s * ((∑ w, KPContFlatLogNormSmooth.complexMatrixLogNorm (a w)) +
          KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℝ)) *
            ((v j).val.val.val c.val * ∏ w, f j w (a w))) =
        ∑ k : (w : NumberField.InfinitePlace F) → Fin (m j w),
          B ⟨j,k⟩ s * KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ
            ((rr ⟨j,k⟩).map (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm)
            ((KPContFlatSourceRecipe.flatR F ζ hζ s (v j).val).val)
            (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
              (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val) := by
      have hQP : Q s = E j s * P j s := (Finset.prod_erase_mul Finset.univ (fun k => P k s) (Finset.mem_univ j)).symm
      have hprod := congrArg (fun z : ℂ => z) (Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
        rfl (fun w hw => he j w s (a w)))
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
      change P j s * (∏ w, Complex.exp (s * (KPContFlatLogNormSmooth.complexMatrixLogNorm (a w) : ℂ))) *
          (∏ w, f j w (a w)) = _ at hprod
      rw [Fintype.prod_sum] at hprod
      have hweight : Complex.exp (s * ((∑ w, KPContFlatLogNormSmooth.complexMatrixLogNorm (a w)) +
          KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℝ)) =
          Complex.exp (s*(KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℂ))*
            ∏ w, Complex.exp (s*(KPContFlatLogNormSmooth.complexMatrixLogNorm (a w) : ℂ)) := by
        push_cast; rw [mul_add, Complex.exp_add, ← Complex.exp_sum]; simp only [Finset.mul_sum]; ring
      rw [hQP,hweight]
      calc
        _ = (E j s * (Complex.exp (s*(KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℂ)) * (v j).val.val.val c.val)) *
            (P j s * (∏ w, Complex.exp (s*(KPContFlatLogNormSmooth.complexMatrixLogNorm (a w) : ℂ))) *
              (∏ w, f j w (a w))) := by ring
        _ = _ := by
          rw [hprod, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [actualRightWord_flat_spherical_tensor F ζ hζ (v j).val c _ (fun a => hv j a c) (rr ⟨j,k⟩) s a]
          simp only [rr, assembled_all_slots, B]
          rw [Finset.prod_mul_distrib]
          ring
    rw [Finset.mul_sum]
    change ∑ j, Q s * (Complex.exp (s * ((∑ w, KPContFlatLogNormSmooth.complexMatrixLogNorm (a w)) +
      KPContFlatSourceRecipe.alpha F ζ hζ c.val : ℝ)) * ((v j).val.val.val c.val * ∏ w, f j w (a w))) = _
    simp_rw [hterm]
    have hsum := Fintype.sum_sigma (fun k : I => B k s * KPContActualSphericalRightFieldIdentification.actualRightWord
      F ζ hζ ((rr k).map (KPContActualSphericalRightFieldIdentification.lieEnumeration F).symm)
      ((KPContFlatSourceRecipe.flatR F ζ hζ s (v k.1).val).val)
      (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ (fun w => Matrix.ProjGenLinGroup.mk (a w)) * c.val))
    rw [← hsum]
    exact (Equiv.sum_comp e.symm _).symm

end DedekindZetaZeroFree.KPGlobalResidualConstruction.ActualRaisingGeometry

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.RightDifferentialWords.CompactHolomorphy
section







noncomputable section
namespace DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy
open KPContLocalNorm KPContRightJets KPClearedResolvent
open Filter Set Topology
open scoped NumberField Classical
open _root_.DedekindZetaZeroFree.KPContRightJets renaming rightWord_smooth → rightWord_smooth

private theorem rightWord_append {m b : ℕ}
    (fields : Fin b → Space m → Space m) (v w : List (Fin b)) (f : Space m → ℂ) :
    rightWord fields v (rightWord fields w f) = rightWord fields (v ++ w) f := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [rightWord, List.cons_append, ih]

private theorem rightCombination_append {m b : ℕ}
    (fields : Fin b → Space m → Space m) (terms : List (ℂ × List (Fin b)))
    (w : List (Fin b)) (f : Space m → ℂ) :
    rightCombination fields terms (rightWord fields w f) =
      rightCombination fields (terms.map (fun t => (t.1, t.2 ++ w))) f := by
  funext x
  simp only [rightCombination, List.map_map, Function.comp_def, rightWord_append]

private theorem rightSmoothHolomorphicOn_word {m b : ℕ} (T : LocalBall m)
    (fields : Fin b → Space m → Space m)
    (hf : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T.carrier)
    (u : ℂ → Space m → ℂ) (O : Set ℂ)
    (hu : RightSmoothHolomorphicOn T fields u O) (w : List (Fin b)) :
    RightSmoothHolomorphicOn T fields (fun s => rightWord fields w (u s)) O := by
  refine ⟨fun s hs => rightWord_smooth T fields hf w (u s) (hu.1 s hs), ?_⟩
  intro K hK hKT terms
  obtain ⟨j, hj, he⟩ := hu.2 K hK hKT (terms.map (fun t => (t.1, t.2 ++ w)))
  refine ⟨j, hj, ?_⟩
  intro s hs x
  rw [rightCombination_append]
  exact he s hs x

private theorem rightWord_eqOn {m b : ℕ} (T : LocalBall m)
    (fields : Fin b → Space m → Space m) (w : List (Fin b))
    (f g : Space m → ℂ) (he : Set.EqOn f g T.carrier) :
    Set.EqOn (rightWord fields w f) (rightWord fields w g) T.carrier := by
  induction w with
  | nil => exact he
  | cons i w ih =>
    intro x hx
    have hfg : rightWord fields w f =ᶠ[𝓝 x] rightWord fields w g :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx) (fun y hy => ih hy)
    exact congrArg (fun D : Space m →L[ℝ] ℂ => D (fields i x)) hfg.fderiv_eq

private theorem rightCombination_eqOn {m b : ℕ} (T : LocalBall m)
    (fields : Fin b → Space m → Space m) (terms : List (ℂ × List (Fin b)))
    (f g : Space m → ℂ) (he : Set.EqOn f g T.carrier) :
    Set.EqOn (rightCombination fields terms f) (rightCombination fields terms g) T.carrier := by
  intro x hx
  unfold rightCombination
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [rightWord_eqOn T fields t.2 f g he hx]

private theorem rightSmoothHolomorphicOn_congr {m b : ℕ} (T : LocalBall m)
    (fields : Fin b → Space m → Space m) (u v : ℂ → Space m → ℂ) (O : Set ℂ)
    (hu : RightSmoothHolomorphicOn T fields u O)
    (he : ∀ s ∈ O, Set.EqOn (u s) (v s) T.carrier) :
    RightSmoothHolomorphicOn T fields v O := by
  refine ⟨fun s hs => (hu.1 s hs).congr (he s hs).symm, ?_⟩
  intro K hK hKT terms
  obtain ⟨j, hj, hjv⟩ := hu.2 K hK hKT terms
  refine ⟨j, hj, ?_⟩
  intro s hs x
  exact (hjv s hs x).trans
    (rightCombination_eqOn T fields terms (u s) (v s) (he s hs) (hKT x.property))

open KPContActualSphericalRightFieldIdentification
open KPContSectorCoveredQuotientVocabulary

 theorem actualRightWord_append
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (v w : List (Fin (groupDimension F))) (f : ActualCover F ζ hζ → ℂ) :
    actualRightWord F ζ hζ v (actualRightWord F ζ hζ w f) =
      actualRightWord F ζ hζ (v ++ w) f := by
  induction v with
  | nil => rfl
  | cons i v ih => simp only [actualRightWord, List.cons_append, ih]

section ActualChart
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
variable {U : KPMsFixedHaarDisintegration.Level F ζ hζ}
variable {R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ}
variable {P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ}
variable {H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P}

 theorem actualRightWord_compact_holomorphy
    (D : GroupChart F ζ hζ U R P H) (u : ℂ → ActualCover F ζ hζ → ℂ)
    (O : Set ℂ) (hu : RightSmoothHolomorphicOn D.T D.fields
      (fun s x => u s (D.groupLift x)) O) (w : List (Fin (groupDimension F))) :
    RightSmoothHolomorphicOn D.T D.fields
      (fun s x => actualRightWord F ζ hζ w (u s) (D.groupLift x)) O := by
  have hw := rightSmoothHolomorphicOn_word D.T D.fields D.fields_smooth_actual
    (fun s x => u s (D.groupLift x)) O hu w
  apply rightSmoothHolomorphicOn_congr D.T D.fields _ _ O hw
  intro s hs x hx
  exact (D.identification.right_iteration (u s) (hu.1 s hs) w x hx).symm

end ActualChart
end DedekindZetaZeroFree.KPContinuation.NativeWordCompactHolomorphy

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Continuation.SmoothSections.RightDifferentialHolomorphy
section








noncomputable section
open scoped Classical NumberField
open Topology Filter

namespace DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy

open KPContLocalNorm KPContActualChartRestrictionDensity
open KPContSectorCoveredQuotientVocabulary KPContSectorSmoothFramesSupport
open KPContSectorLineL2Isometry

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
variable (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
variable (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
variable (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)

abbrev Combination :=
  List (ℂ × List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F)))

def lift (u : Sections F ζ hζ U R P H) :
    KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ :=
  fun g => (scalarRepresentative F ζ hζ U R P H u).val
    (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))

def rightCombination (D : Combination F)
    (f : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ) :
    KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ :=
  fun g => (D.map (fun t => t.1 *
    KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ t.2 f g)).sum

def baseProjection : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ →
    KPFiniteCuspAtlas.rawXU F ζ hζ U :=
  fun g => q F ζ hζ U
    (KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g))

def CoherentSeries (W : ℂ → smoothSections F ζ hζ U R P H)
    (b : ℕ → smoothSections F ζ hζ U R P H) (c : ℂ) (r : ℝ) : Prop :=
  ∀ A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H,
    SmoothPowerSeriesOn A.ball c r
      (fun j => KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H (b j).val A)
      (fun s => KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H (W s).val A)

structure CompactBaseCover
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) where
  count : ℕ
  chart : Fin count → KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H
  compact : Fin count → Set (Space (KPCuspLogShape.dimension F * 3))
  isCompact : ∀ j, IsCompact (compact j)
  contained : ∀ j, compact j ⊆ (chart j).ball.carrier
  base : Set (KPFiniteCuspAtlas.rawXU F ζ hζ U)
  base_compact : IsCompact base
  base_eq : base = ⋃ j, basePoint F ζ hζ U R P H (chart j).component '' compact j
  projection_contained : baseProjection F ζ hζ U '' C ⊆ base

structure CompactEstimate
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) (D : Combination F) where
  cover : CompactBaseCover F ζ hζ U R P H C
  constant : ℝ
  positive : 0 < constant
  seminorm_bound : ∀ (u : Sections F ζ hζ U R P H)
    (hu : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (cover.chart j))
      (cover.chart j).ball.carrier),
    sSup ((fun g => ‖rightCombination F ζ hζ D (lift F ζ hζ U R P H u) g‖) '' C) ≤
      constant * ∑ j, compactJetSeminorm (KPContRightJets.combinationOrder D)
        (cover.chart j).ball (cover.compact j) (cover.isCompact j) (cover.contained j)
        (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (cover.chart j)) (hu j)
  raw_bound : ∀ (u : Sections F ζ hζ U R P H),
    (∀ j, ContDiffOn ℝ (⊤ : ℕ∞)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (cover.chart j))
      (cover.chart j).ball.carrier) →
    ∀ B : ℝ, 0 ≤ B →
      (∀ j, ∀ α : MultiIndex (KPCuspLogShape.dimension F * 3)
          (KPContRightJets.combinationOrder D), ∀ x ∈ cover.compact j,
        ‖coordinateDerivative α
          (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (cover.chart j)) x‖ ≤ B) →
      sSup ((fun g => ‖rightCombination F ζ hζ D (lift F ζ hζ U R P H u) g‖) '' C) ≤
        constant * B

def UniformRightSeries
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) (D : Combination F)
    (W : ℂ → smoothSections F ζ hζ U R P H)
    (b : ℕ → smoothSections F ζ hζ U R P H) (c : ℂ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t < r → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ M ≥ N, ∀ s ∈ Metric.closedBall c t, ∀ g ∈ C,
      ‖(∑ j ∈ Finset.range M, (s - c) ^ j *
          rightCombination F ζ hζ D (lift F ζ hζ U R P H (b j).val) g) -
        rightCombination F ζ hζ D (lift F ζ hζ U R P H (W s).val) g‖ < ε

def CompactRightHolomorphic
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) (hC : IsCompact C)
    (D : Combination F) (W : ℂ → smoothSections F ζ hζ U R P H)
    (b : ℕ → smoothSections F ζ hζ U R P H) (c : ℂ) (r : ℝ) : Prop :=
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  ∃ f : ℂ → ContinuousMap C ℂ, ∃ a : ℕ → ContinuousMap C ℂ,
    (∀ s ∈ Metric.ball c r, ∀ g : C,
      f s g = rightCombination F ζ hζ D (lift F ζ hζ U R P H (W s).val) g) ∧
    (∀ j, ∀ g : C,
      a j g = rightCombination F ζ hζ D (lift F ζ hζ U R P H (b j).val) g) ∧
    DifferentiableOn ℂ f (Metric.ball c r) ∧
    (∀ s ∈ Metric.ball c r, HasSum (fun j => (s - c) ^ j • a j) (f s)) ∧
    (∀ t : ℝ, 0 ≤ t → t < r → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ M ≥ N, ∀ s ∈ Metric.closedBall c t,
        ‖(∑ j ∈ Finset.range M, (s - c) ^ j • a j) - f s‖ < ε)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

private lemma coord_smooth {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (l : List (Fin n)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivativeList l u) U := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private lemma coord_perm {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    {l r : List (Fin n)} (hp : l.Perm r) :
    Set.EqOn (coordinateDerivativeList l u) (coordinateDerivativeList r u) U := by
  induction hp with
  | nil => intro x hx; rfl
  | cons i hp ih =>
    intro x hx
    have heq : coordinateDerivativeList _ u =ᶠ[nhds x] coordinateDerivativeList _ u :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => ih hy
    exact congrArg (fun f : Space n →L[ℝ] ℂ => f (EuclideanSpace.single i 1)) heq.fderiv_eq
  | swap i j l =>
    intro x hx
    let f := coordinateDerivativeList l u
    have hf := coord_smooth hU u hu l
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have hd := hfd.differentiableOn (by simp)
    have hfx := (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    have hdx := hd.differentiableAt (hU.mem_nhds hx)
    have hsym := second_derivative_symmetric_of_eventually_of_real
      (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy =>
        ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)).hasFDerivAt)
      hdx.hasFDerivAt (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [coordinateDerivativeList]
    rw [fderiv_clm_apply hdx (differentiableAt_const _),
      fderiv_clm_apply hdx (differentiableAt_const _)]
    simpa using hsym.symm
  | trans h1 h2 ih1 ih2 => exact fun x hx => (ih1 hx).trans (ih2 hx)

private lemma list_index {n k : ℕ} (l : List (Fin n)) (hl : l.length ≤ k) :
    ∃ α : MultiIndex n k, α.directions.Perm l := by
  classical
  have hsum : ∑ i : Fin n, l.count i = l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.count_cons, beq_iff_eq]
      simp [Finset.sum_add_distrib, ih (by simpa using Nat.le_of_succ_le hl)]
  let α : MultiIndex n k := ⟨fun i => ⟨l.count i, Nat.lt_succ_of_le (List.count_le_length.trans hl)⟩,
    by simpa using hsum.trans_le hl⟩
  refine ⟨α, List.perm_iff_count.mpr ?_⟩
  intro i
  simp only [MultiIndex.directions, List.count_flatMap, Function.comp_def, List.count_replicate]
  change ((List.finRange n).map (fun j => if (j == i) = true then l.count j else 0)).sum = l.count i
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  simp
private lemma vector_decomp {n : ℕ} (v : Space n) :
    v = ∑ i : Fin n, (v i) • EuclideanSpace.single i 1 := by
  apply PiLp.ext
  intro j
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma pull_deriv {n m : ℕ} {U : Set (Space m)} {V : Set (Space n)}
    (hU : IsOpen U) (hV : IsOpen V) (π : Space m → Space n)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π U) (himage : π '' U ⊆ V)
    (u : Space n → ℂ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u V)
    (l : List (Fin n)) (g : Space m) (hg : g ∈ U) (v : Space m) :
    fderiv ℝ (fun x => coordinateDerivativeList l u (π x)) g v =
      ∑ i : Fin n, ((fderiv ℝ π g v) i : ℂ) * coordinateDerivativeList (i :: l) u (π g) := by
  have hgV := himage ⟨g, hg, rfl⟩
  have hdπ := (hπ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hg)
  have hdu := ((coord_smooth hV u hu l).differentiableOn (by simp)).differentiableAt (hV.mem_nhds hgV)
  change fderiv ℝ (coordinateDerivativeList l u ∘ π) g v = _
  rw [fderiv_comp g hdu hdπ]
  change fderiv ℝ (coordinateDerivativeList l u) (π g) (fderiv ℝ π g v) = _
  conv_lhs => arg 2; rw [vector_decomp (fderiv ℝ π g v)]
  rw [map_sum]
  simp [coordinateDerivativeList]

private lemma word_expansion {n m b : ℕ} {U : Set (Space m)} {V : Set (Space n)}
    (hU : IsOpen U) (hV : IsOpen V) (π : Space m → Space n) (frame : Space m → ℂ)
    (fields : Fin b → Space m → Space m)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π U)
    (hframe : ContDiffOn ℝ (⊤ : ℕ∞) frame U)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) U)
    (himage : π '' U ⊆ V) (w : List (Fin b)) :
    ∃ ts : List ((Space m → ℂ) × List (Fin n)),
      (∀ t ∈ ts, ContDiffOn ℝ (⊤ : ℕ∞) t.1 U ∧ t.2.length ≤ w.length) ∧
      ∀ u : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u V →
        ∀ g ∈ U, KPContRightJets.rightWord fields w (KPContRightJets.scalarLift π frame u) g =
          (ts.map (fun t => t.1 g * coordinateDerivativeList t.2 u (π g))).sum := by
  induction w with
  | nil =>
    refine ⟨[(frame, [])], ?_, ?_⟩
    · intro t ht; simp only [List.mem_singleton] at ht; subst t; exact ⟨hframe, by simp⟩
    · intro u hu g hg; simp [KPContRightJets.rightWord, KPContRightJets.scalarLift, coordinateDerivativeList]
  | cons i w ih =>
    obtain ⟨ts, hts, heq⟩ := ih
    let expand : ((Space m → ℂ) × List (Fin n)) → List ((Space m → ℂ) × List (Fin n)) :=
      fun t => (fun g => fderiv ℝ t.1 g (fields i g), t.2) ::
        (List.finRange n).map (fun j =>
          (fun g => t.1 g * ((fderiv ℝ π g (fields i g)) j : ℂ), j :: t.2))
    refine ⟨ts.flatMap expand, ?_, ?_⟩
    · intro t ht
      obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨hsm, hsl⟩ := hts s hs
      simp only [expand, List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨j, hj, rfl⟩
      · exact ⟨(hsm.fderiv_of_isOpen hU (by simp)).clm_apply (hfields i), by simpa using hsl.trans (Nat.le_succ _)⟩
      · refine ⟨hsm.mul ?_, by simpa using Nat.succ_le_succ hsl⟩
        have hdπ : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ π) U := hπ.fderiv_of_isOpen hU (by simp)
        exact Complex.ofRealCLM.contDiff.comp_contDiffOn
          (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn (hdπ.clm_apply (hfields i))))
    · intro u hu g hg
      have hevent : KPContRightJets.rightWord fields w (KPContRightJets.scalarLift π frame u) =ᶠ[nhds g]
          (fun x => (ts.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum) :=
        Filter.Eventually.mono (hU.mem_nhds hg) fun x hx => heq u hu x hx
      simp only [KPContRightJets.rightWord]
      rw [hevent.fderiv_eq]
      have term_deriv (s : (Space m → ℂ) × List (Fin n)) (hs : s ∈ ts) :
          fderiv ℝ (fun x => s.1 x * coordinateDerivativeList s.2 u (π x)) g (fields i g) =
          ((expand s).map (fun t => t.1 g * coordinateDerivativeList t.2 u (π g))).sum := by
        have hd1 := ((hts s hs).1.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hg)
        have hdc := ((coord_smooth hV u hu s.2).comp hπ (fun x hx => himage ⟨x,hx,rfl⟩)).differentiableOn (by simp)
        dsimp only [Function.comp_def] at hdc
        rw [fderiv_fun_mul hd1 (hdc.differentiableAt (hU.mem_nhds hg))]
        simp only [add_apply, smul_apply, smul_eq_mul]
        rw [pull_deriv hU hV π hπ himage u hu s.2 g hg (fields i g)]
        simp only [expand, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
        rw [← List.ofFn_eq_map, List.sum_ofFn]
        simp only [Finset.mul_sum]
        ring_nf
      have sum_deriv : ∀ ss : List ((Space m → ℂ) × List (Fin n)),
          (∀ s ∈ ss, s ∈ ts) →
          fderiv ℝ (fun x => (ss.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum) g (fields i g) =
          ((ss.flatMap expand).map (fun t => t.1 g * coordinateDerivativeList t.2 u (π g))).sum := by
        intro ss hss
        induction ss with
        | nil => simp
        | cons s ss ih =>
          have hs := hss s (by simp)
          have hterm (t) (ht : t ∈ ss) := (hts t (hss t (by simp [ht]))).1.mul
            ((coord_smooth hV u hu t.2).comp hπ (fun x hx => himage ⟨x,hx,rfl⟩))
          have list_smooth : ∀ ll : List ((Space m → ℂ) × List (Fin n)),
              (∀ t ∈ ll, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => t.1 x * coordinateDerivativeList t.2 u (π x)) U) →
              ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ll.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum) U := by
            intro ll hall
            induction ll with
            | nil => exact contDiffOn_const
            | cons t ll ih =>
              exact (hall t (by simp)).add (ih (fun z hz => hall z (by simp [hz])))
          have htail := list_smooth ss hterm
          have hhead := (hts s hs).1.mul ((coord_smooth hV u hu s.2).comp hπ (fun x hx => himage ⟨x,hx,rfl⟩))
          dsimp only [Function.comp_def] at hhead
          simp only [List.map_cons, List.sum_cons]
          rw [fderiv_fun_add (hhead.differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds hg))
            (htail.differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds hg))]
          simp only [add_apply, List.flatMap_cons, List.map_append, List.sum_append]
          rw [term_deriv s hs, ih (fun t ht => hss t (by simp [ht]))]
      exact sum_deriv ts (fun _ h => h)

private lemma word_congr {m b : ℕ} {V : Set (Space m)} (hV : IsOpen V)
    (fields : Fin b → Space m → Space m) (w : List (Fin b))
    {f g : Space m → ℂ} (h : Set.EqOn f g V) :
    Set.EqOn (KPContRightJets.rightWord fields w f) (KPContRightJets.rightWord fields w g) V := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    intro x hx
    have he : KPContRightJets.rightWord fields w f =ᶠ[nhds x]
        KPContRightJets.rightWord fields w g :=
      Filter.Eventually.mono (hV.mem_nhds hx) fun y hy => ih hy
    exact congrArg (fun d : Space m →L[ℝ] ℂ => d (fields i x)) he.fderiv_eq

private lemma word_smooth {m b : ℕ} {V : Set (Space m)} (hV : IsOpen V)
    (fields : Fin b → Space m → Space m)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) V)
    (w : List (Fin b)) (f : Space m → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f V) :
    ContDiffOn ℝ (⊤ : ℕ∞) (KPContRightJets.rightWord fields w f) V := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact (ih.fderiv_of_isOpen hV (by simp)).clm_apply (hfields i)

private lemma jets_lower {n k l : ℕ} (hkl : k ≤ l)
    (u : Space n → ℂ) (K : Set (Space n)) (B : ℝ)
    (h : ∀ α : MultiIndex n l, ∀ x ∈ K, ‖coordinateDerivative α u x‖ ≤ B) :
    ∀ α : MultiIndex n k, ∀ x ∈ K, ‖coordinateDerivative α u x‖ ≤ B := by
  intro α x hx
  let β : MultiIndex n l := ⟨fun i => ⟨(α.val i).val,
    lt_of_lt_of_le (α.val i).isLt (Nat.add_le_add_right hkl 1)⟩, le_trans α.property hkl⟩
  exact h β x hx

private lemma word_bound {n m b : ℕ} {V : Set (Space m)} {T : Set (Space n)}
    (hV : IsOpen V) (hT : IsOpen T) (π : Space m → Space n) (frame : Space m → ℂ)
    (fields : Fin b → Space m → Space m)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π V) (hf : ContDiffOn ℝ (⊤ : ℕ∞) frame V)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) V) (himage : Set.MapsTo π V T)
    (K : Set (Space m)) (hK : IsCompact K) (hKV : K ⊆ V) (w : List (Fin b)) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u T →
      ∀ B : ℝ, 0 ≤ B →
      (∀ α : MultiIndex n w.length, ∀ x ∈ π '' K, ‖coordinateDerivative α u x‖ ≤ B) →
      ∀ x ∈ K, ‖KPContRightJets.rightWord fields w (KPContRightJets.scalarLift π frame u) x‖ ≤ A * B := by
  obtain ⟨ts, hts, heq⟩ := word_expansion hV hT π frame fields hπ hf hfields
    (by rintro _ ⟨x,hx,rfl⟩; exact himage hx) w
  have hsum : ContinuousOn (fun x => (ts.map (fun t => ‖t.1 x‖)).sum) K := by
    have aux : ∀ ss : List ((Space m → ℂ) × List (Fin n)), (∀ s ∈ ss, s ∈ ts) →
        ContinuousOn (fun x => (ss.map (fun t => ‖t.1 x‖)).sum) K := by
      intro ss hs
      induction ss with
      | nil => exact continuousOn_const
      | cons s ss ih =>
        exact ((hts s (hs s (by simp))).1.continuousOn.mono hKV).norm.add
          (ih (fun t ht => hs t (by simp [ht])))
    exact aux ts (fun _ h => h)
  obtain ⟨M,hM⟩ := hK.bddAbove_image hsum
  refine ⟨max 0 M + 1, by positivity, ?_⟩
  intro u hu B hB hj x hx
  rw [heq u hu x (hKV hx)]
  have hjlist (t : (Space m → ℂ) × List (Fin n)) (ht : t ∈ ts) :
      ‖coordinateDerivativeList t.2 u (π x)‖ ≤ B := by
    obtain ⟨α,hα⟩ := list_index t.2 (hts t ht).2
    rw [← coord_perm hT u hu hα (himage (hKV hx))]
    exact hj α (π x) ⟨x,hx,rfl⟩
  have aux : ∀ ss : List ((Space m → ℂ) × List (Fin n)), (∀ t ∈ ss, t ∈ ts) →
      ‖(ss.map (fun t => t.1 x * coordinateDerivativeList t.2 u (π x))).sum‖ ≤
        (ss.map (fun t => ‖t.1 x‖)).sum * B := by
    intro ss hall
    induction ss with
    | nil => simp
    | cons t ss ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hjlist t (hall t (by simp))) (norm_nonneg _))
        (ih (fun s hs => hall s (by simp [hs]))))
  exact (aux ts (fun _ h => h)).trans (mul_le_mul_of_nonneg_right
    ((hM ⟨x,hx,rfl⟩).trans ((le_max_right 0 M).trans (le_add_of_nonneg_right zero_le_one))) hB)

private lemma combination_bound {n m b : ℕ} {V : Set (Space m)} {T : Set (Space n)}
    (hV : IsOpen V) (hT : IsOpen T) (π : Space m → Space n) (frame : Space m → ℂ)
    (fields : Fin b → Space m → Space m)
    (hπ : ContDiffOn ℝ (⊤ : ℕ∞) π V) (hf : ContDiffOn ℝ (⊤ : ℕ∞) frame V)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) V) (himage : Set.MapsTo π V T)
    (K : Set (Space m)) (hK : IsCompact K) (hKV : K ⊆ V)
    (D : List (ℂ × List (Fin b))) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : Space n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) u T →
      ∀ B : ℝ, 0 ≤ B →
      (∀ α : MultiIndex n (KPContRightJets.combinationOrder D), ∀ x ∈ π '' K,
        ‖coordinateDerivative α u x‖ ≤ B) →
      ∀ x ∈ K, ‖KPContRightJets.rightCombination fields D (KPContRightJets.scalarLift π frame u) x‖ ≤ A * B := by
  induction D with
  | nil => exact ⟨1,by norm_num,fun u hu B hB hj x hx => by simpa [KPContRightJets.rightCombination] using hB⟩
  | cons t ts ih =>
    obtain ⟨Aw,hAw,hw⟩ := word_bound hV hT π frame fields hπ hf hfields himage K hK hKV t.2
    obtain ⟨At,hAt,ht⟩ := ih
    refine ⟨‖t.1‖ * Aw + At, add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) hAw.le) hAt, ?_⟩
    intro u hu B hB hj x hx
    have hw' := hw u hu B hB (jets_lower (by simp [KPContRightJets.combinationOrder]) u _ B hj) x hx
    have ht' := ht u hu B hB (jets_lower (by simp [KPContRightJets.combinationOrder]) u _ B hj) x hx
    simp only [KPContRightJets.rightCombination,List.map_cons,List.sum_cons]
    calc
      _ ≤ ‖t.1 * KPContRightJets.rightWord fields t.2 (KPContRightJets.scalarLift π frame u) x‖ +
          ‖KPContRightJets.rightCombination fields ts (KPContRightJets.scalarLift π frame u) x‖ := norm_add_le _ _
      _ ≤ ‖t.1‖ * (Aw * B) + At * B := by
        rw [norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hw' (norm_nonneg _)) ht'
      _ = _ := by ring

 lemma level_projection (u : U.toOpenSubgroup)
    (g : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ (g * (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))) =
    KPContSectorQuotientRelationsComparison.piTilde F ζ hζ U
      (KPSmoothLocalQuotientCharts.quotientMap F ζ hζ g) := by
  unfold KPContSectorQuotientRelationsComparison.piTilde
  dsimp only [Function.comp_def]
  rw [KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk,
    KPContSectorCoveredQuotientVocabulary.coveredActualMap_mk]
  congr 1
  apply DoubleCoset.eq.mpr
  refine ⟨1, (KPContSectorCoveredQuotientVocabulary.Gamma F ζ hζ).one_mem,
    ((u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)⁻¹), ?_, by simp⟩
  apply Subgroup.inv_mem
  exact Subgroup.subset_closure (Set.mem_union_right _ ⟨u.val,u.property,rfl⟩)

private lemma insertion_commutes (a : KPSmoothActualFlowData.GInfinity F)
    (v : FiniteCover F ζ hζ) :
    Commute (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a)
      (v.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) := by
  let e := (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose
  let v' : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ :=
    ⟨v.val, by
      rw [KPMsResidualTailRestoration.OutgoingTailL2.CoordinateDescent.fullCusp_finiteSubgroup_eq F ζ hζ]
      exact v.property⟩
  have he := (PGLComplex.AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ).choose_spec.1
  have ha : e (a,1) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a := by
    exact (he a 1).trans (mul_one _)
  have hv : e (1,v') = v.val := by
    have hh : e (1,v') = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ 1 * v.val := he 1 v'
    rw [(KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1, one_mul] at hh
    exact hh
  rw [← ha,← hv]
  exact (show Commute (a, (1 : PGLComplex.AdelicSlicesRaw.finiteSubgroup F ζ hζ)) (1,v') from by
    change (a,1) * (1,v') = (1,v') * (a,1); simp).map e.toMonoidHom

private lemma word_level (u : U.toOpenSubgroup)
    (f : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ → ℂ)
    (hf : ∀ g, f (g * (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) = f g)
    (w : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))) :
    ∀ g, KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w f
      (g * (u.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) =
      KPContActualSphericalRightFieldIdentification.actualRightWord F ζ hζ w f g := by
  induction w with
  | nil => exact hf
  | cons i w ih =>
    intro g
    unfold KPContActualSphericalRightFieldIdentification.actualRightWord
      KPContActualSphericalRightFieldIdentification.actualRight
    congr 1
    funext t
    rw [mul_assoc, (insertion_commutes F ζ hζ _ u.val).eq.symm, ← mul_assoc, ih]

private lemma piece_combination
    (p : KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H))
    (u : Sections F ζ hζ U R P H)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u p.chart) p.chart.ball.carrier)
    (D : Combination F) (x : Space (KPContActualSphericalRightFieldIdentification.groupDimension F))
    (hx : x ∈ p.openSet) (v : U.toOpenSubgroup) :
    rightCombination F ζ hζ D (lift F ζ hζ U R P H u)
      (p.group.groupLift x * (v.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) =
    KPContRightJets.rightCombination p.group.fields D
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u p.chart ∘ p.projection) x := by
  have hs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => lift F ζ hζ U R P H u (p.group.groupLift y)) p.openSet :=
    (hu.comp p.smooth_projection p.projection_inside).congr (fun y hy => p.scalar_formula u y hy)
  unfold rightCombination KPContRightJets.rightCombination
  congr 1
  apply List.map_congr_left
  intro t ht
  congr 1
  rw [word_level F ζ hζ U v _ (fun g =>
    congrArg (fun z => (scalarRepresentative F ζ hζ U R P H u).val z)
      (level_projection F ζ hζ U v g))]
  rw [p.local_word _ hs t.2 x hx]
  exact word_congr p.isOpen p.group.fields t.2 (p.scalar_formula u) hx

private lemma coefficient_smooth (u : smoothSections F ζ hζ U R P H)
    (A : KPContActualSmoothLineGluing.ChartBall F ζ hζ U R P H) :
    ContDiff ℝ (⊤ : ℕ∞) (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val A) := by
  unfold KPContActualSmoothLineGluing.coefficient frameCoefficient
  rw [scalarRepresentative_eq_symm, LinearEquiv.apply_symm_apply]
  obtain ⟨ε,hε⟩ := Quotient.exists_rep A.phase
  rw [← hε]
  have he : (fun x => (liftFrame F ζ hζ U (coordinates F x)
      (phaseCoefficient F ζ hζ U R P H u.val A.component (Quotient.mk _ ε) (coordinates F x)) : ℂ)) =
      fun x => (chi F ζ hζ ε : ℂ) * (u.val A.component).val (coordinates F x) := by
    funext x
    exact phaseCoefficient_class F ζ hζ U R P H u.val A.component ε (coordinates F x)
  rw [he]
  exact contDiff_const.mul ((u.property A.component).comp
    (CoreChartLocalizers.CutoffConstruction.ChartDensityConstruction.coordinates_contDiff _))

private lemma piece_bound
    (p : KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H)) (D : Combination F) :
    ∃ A : ℝ, 0 < A ∧ ∀ u : Sections F ζ hζ U R P H,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u p.chart) p.chart.ball.carrier →
      ∀ B : ℝ, 0 ≤ B →
      (∀ α : MultiIndex (KPCuspLogShape.dimension F * 3) (KPContRightJets.combinationOrder D),
        ∀ x ∈ p.projection '' p.compact,
          ‖coordinateDerivative α (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u p.chart) x‖ ≤ B) →
      ∀ g ∈ p.group.piece p.compact,
        ‖rightCombination F ζ hζ D (lift F ζ hζ U R P H u) g‖ ≤ A * B := by
  obtain ⟨A,hA,hbound⟩ := combination_bound p.isOpen Metric.isOpen_ball p.projection
    (fun _ => 1) p.group.fields p.smooth_projection contDiffOn_const p.fields_smooth
    p.projection_inside p.compact p.isCompact p.compact_inside D
  refine ⟨A,hA,?_⟩
  intro u hu B hB hj g hg
  obtain ⟨x,hx,v,rfl⟩ := hg
  rw [piece_combination F ζ hζ U R P H p u hu D x (p.compact_inside hx) v]
  have hh := hbound _ hu B hB hj x hx
  have he : KPContRightJets.scalarLift p.projection (fun _ => 1)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u p.chart) =
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u p.chart ∘ p.projection) := by
    funext y; simp only [KPContRightJets.scalarLift,one_mul,Function.comp_def]
  rw [he] at hh
  exact hh

 def cover_of_pieces {n : ℕ}
    (p : Fin n → KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H))
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))
    (hp : C ⊆ ⋃ j, (p j).group.piece (p j).compact) :
    CompactBaseCover F ζ hζ U R P H C where
  count := n
  chart j := (p j).chart
  compact j := (p j).projection '' (p j).compact
  isCompact j := (p j).compact_projection
  contained j := by rintro _ ⟨x,hx,rfl⟩; exact (p j).projection_inside ((p j).compact_inside hx)
  base := ⋃ j, basePoint F ζ hζ U R P H (p j).chart.component '' ((p j).projection '' (p j).compact)
  base_compact := isCompact_iUnion (fun j => (p j).compact_projection.image
    (by
      have he : basePoint F ζ hζ U R P H (p j).chart.component =
          fun x => Quotient.mk (KPFiniteCuspAtlas.sphericalRelation F ζ hζ U)
            (coordinates F x,(H.atlas U).representative (p j).chart.component) := by
        funext x; exact (H.atlas U).components_formula _ _
      rw [he]
      exact continuous_quotient_mk'.comp ((coordinates F).continuous.prodMk continuous_const)))
  base_eq := rfl
  projection_contained := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨j,x,hx,v,rfl⟩ := Set.mem_iUnion.mp (hp hg)
    apply Set.mem_iUnion.mpr
    refine ⟨j,(p j).projection x,⟨x,hx,rfl⟩,?_⟩
    unfold baseProjection
    rw [level_projection F ζ hζ U v]
    exact ((p j).base_formula x ((p j).compact_inside hx)).symm

private lemma sup_bound {G : Type*} (C : Set G) (f : G → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ g ∈ C, ‖f g‖ ≤ B) : sSup ((fun g => ‖f g‖) '' C) ≤ B := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simpa using hB
  · exact csSup_le (hC.image _) (by rintro _ ⟨g,hg,rfl⟩; exact h g hg)

private lemma jet_bound {n : ℕ} (l : ℕ) (T : LocalBall n) (K : Set (Space n))
    (hK : IsCompact K) (hKT : K ⊆ T.carrier) (u : Space n → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u T.carrier) (α : MultiIndex n l) (x : K) :
    ‖coordinateDerivative α u x‖ ≤ compactJetSeminorm l T K hK hKT u hu := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (ContinuousMap.norm_coe_le_norm (compactJet T K hKT u hu α) x).trans
    (norm_le_pi_norm (compactJet (m := l) T K hKT u hu) α)

private lemma estimate_of_pieces {n : ℕ}
    (p : Fin n → KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H))
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))
    (hp : C ⊆ ⋃ j, (p j).group.piece (p j).compact) (D : Combination F) :
    Nonempty (CompactEstimate F ζ hζ U R P H C D) := by
  choose A hA hb using (fun j => piece_bound F ζ hζ U R P H (p j) D)
  let E := cover_of_pieces F ζ hζ U R P H p C hp
  let B : ℝ := 1 + ∑ j, A j
  have hB : 0 < B := by
    have hh : 0 ≤ ∑ j, A j := Finset.sum_nonneg (fun j _ => (hA j).le)
    dsimp [B]; linarith
  have hAj (j : Fin n) : A j ≤ B := by
    have hh := Finset.single_le_sum (fun j _ => (hA j).le) (Finset.mem_univ j)
    dsimp [B]; linarith
  have raw (u : Sections F ζ hζ U R P H)
      (hu : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞)
        (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (E.chart j)) (E.chart j).ball.carrier)
      (b : ℝ) (hbb : 0 ≤ b)
      (hj : ∀ j, ∀ α : MultiIndex (KPCuspLogShape.dimension F * 3) (KPContRightJets.combinationOrder D),
        ∀ x ∈ E.compact j,
          ‖coordinateDerivative α (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (E.chart j)) x‖ ≤ b) :
      sSup ((fun g => ‖rightCombination F ζ hζ D (lift F ζ hζ U R P H u) g‖) '' C) ≤ B * b := by
    apply sup_bound C _ (mul_nonneg hB.le hbb)
    intro g hg
    obtain ⟨j,hjC⟩ := Set.mem_iUnion.mp (hp hg)
    exact (hb j u (hu j) b hbb (hj j) g hjC).trans (mul_le_mul_of_nonneg_right (hAj j) hbb)
  refine ⟨{ cover := E, constant := B, positive := hB, raw_bound := raw, seminorm_bound := ?_ }⟩
  intro u hu
  let qj (j : Fin E.count) := compactJetSeminorm (KPContRightJets.combinationOrder D)
    (E.chart j).ball (E.compact j) (E.isCompact j) (E.contained j)
    (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u (E.chart j)) (hu j)
  have hqj (j : Fin E.count) : 0 ≤ qj j := by
    letI : CompactSpace (E.compact j) := isCompact_iff_compactSpace.mp (E.isCompact j)
    dsimp [qj,compactJetSeminorm]
    unfold jetMaxNorm
    exact norm_nonneg _
  apply raw u hu
  · exact Finset.sum_nonneg (fun j _ => hqj j)
  · intro j α x hx
    exact (jet_bound _ _ _ (E.isCompact j) (E.contained j) _ (hu j) α ⟨x,hx⟩).trans
      (Finset.single_le_sum (f := qj) (fun k _ => hqj k) (Finset.mem_univ j))

private lemma word_sum_sub {m b : ℕ} (T : Set (Space m)) (hT : IsOpen T)
    (fields : Fin b → Space m → Space m)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T)
    (w : List (Fin b)) (s : Finset ℕ) (c : ℕ → ℂ)
    (f : ℕ → Space m → ℂ) (v : Space m → ℂ)
    (hf : ∀ q ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f q) T)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v T) :
    ∀ g ∈ T,
      KPContRightJets.rightWord fields w (fun x => (∑ q ∈ s, c q * f q x) - v x) g =
        (∑ q ∈ s, c q * KPContRightJets.rightWord fields w (f q) g) - KPContRightJets.rightWord fields w v g := by
  induction w with
  | nil => intro g hg; rfl
  | cons i w ih =>
    intro g hg
    have hn := hT.mem_nhds hg
    have hd (q : ℕ) (hq : q ∈ s) :
        DifferentiableAt ℝ (KPContRightJets.rightWord fields w (f q)) g :=
      ((word_smooth hT fields hfields w _ (hf q hq)).differentiableOn
        (by simp)).differentiableAt hn
    have hdv : DifferentiableAt ℝ (KPContRightJets.rightWord fields w v) g :=
      ((word_smooth hT fields hfields w _ hv).differentiableOn
        (by simp)).differentiableAt hn
    have heq : KPContRightJets.rightWord fields w (fun x => (∑ q ∈ s, c q * f q x) - v x) =ᶠ[
        nhds g] (fun x => (∑ q ∈ s, c q * KPContRightJets.rightWord fields w (f q) x) -
          KPContRightJets.rightWord fields w v x) := Filter.Eventually.mono hn (fun x hx => ih x hx)
    simp only [KPContRightJets.rightWord]
    rw [heq.fderiv_eq, fderiv_fun_sub
      (DifferentiableAt.fun_sum (fun q hq => (hd q hq).const_mul (c q))) hdv,
      fderiv_fun_sum (fun q hq => (hd q hq).const_mul (c q))]
    simp only [sub_apply, sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    rw [fderiv_const_mul (hd q hq)]
    rfl

private lemma combination_sum_sub {m b : ℕ} (T : Set (Space m)) (hT : IsOpen T)
    (fields : Fin b → Space m → Space m)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T)
    (D : List (ℂ × List (Fin b))) (s : Finset ℕ) (c : ℕ → ℂ)
    (f : ℕ → Space m → ℂ) (v : Space m → ℂ)
    (hf : ∀ q ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f q) T)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v T) :
    ∀ x ∈ T,
      KPContRightJets.rightCombination fields D (fun y => (∑ q ∈ s, c q * f q y) - v y) x =
        (∑ q ∈ s, c q * KPContRightJets.rightCombination fields D (f q) x) -
          KPContRightJets.rightCombination fields D v x := by
  intro x hx
  induction D with
  | nil => simp [KPContRightJets.rightCombination]
  | cons t ts ih =>
    simp only [KPContRightJets.rightCombination,List.map_cons,List.sum_cons] at ih ⊢
    rw [word_sum_sub T hT fields hfields t.2 s c f v hf hv x hx, ih]
    simp only [mul_sub,mul_add,Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    simp only [mul_left_comm (t.1)]
    ring

private lemma piece_series
    (p : KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H)) (D : Combination F)
    (W : ℂ → smoothSections F ζ hζ U R P H) (b : ℕ → smoothSections F ζ hζ U R P H)
    (c : ℂ) (r : ℝ) (hc : CoherentSeries F ζ hζ U R P H W b c r) :
    UniformRightSeries F ζ hζ U R P H (p.group.piece p.compact) D W b c r := by
  obtain ⟨A,hA,he⟩ := combination_bound p.isOpen Metric.isOpen_ball p.projection
    (fun _ => 1) p.group.fields p.smooth_projection contDiffOn_const p.fields_smooth
    p.projection_inside p.compact p.isCompact p.compact_inside D
  intro t ht htr ε hε
  have hδ : 0 < ε / (2 * A) := div_pos hε (mul_pos (by norm_num) hA)
  obtain ⟨N,hN⟩ := (hc p.chart).2.2 (p.projection '' p.compact) p.compact_projection
    (by rintro _ ⟨x,hx,rfl⟩; exact p.projection_inside (p.compact_inside hx))
    (KPContRightJets.combinationOrder D) t ht htr (ε / (2*A)) hδ
  refine ⟨N,?_⟩
  intro M hM s hs g hg
  obtain ⟨x,hx,v,rfl⟩ := hg
  let a := fun j => KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H (b j).val p.chart
  let u := KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H (W s).val p.chart
  let tail := fun y => (∑ j ∈ Finset.range M, (s-c)^j * a j y) - u y
  have ha j : ContDiffOn ℝ (⊤ : ℕ∞) (a j) p.chart.ball.carrier := (hc p.chart).1 j
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) u p.chart.ball.carrier :=
    (hc p.chart).2.1 s (Metric.closedBall_subset_ball htr hs)
  have htail : ContDiffOn ℝ (⊤ : ℕ∞) tail p.chart.ball.carrier :=
    (ContDiffOn.sum (fun j _ => contDiffOn_const.mul (ha j))).sub hu
  have hbnd := he tail htail (ε / (2*A)) hδ.le
    (fun α y hy => (hN M hM s hs α ⟨y,hy⟩).le) x hx
  have hap j : ContDiffOn ℝ (⊤ : ℕ∞) (a j ∘ p.projection) p.openSet :=
    (ha j).comp p.smooth_projection p.projection_inside
  have hup : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ p.projection) p.openSet :=
    hu.comp p.smooth_projection p.projection_inside
  have hformula : KPContRightJets.scalarLift p.projection (fun _ => 1) tail =
      fun y => (∑ j ∈ Finset.range M, (s-c)^j * (a j ∘ p.projection) y) -
        (u ∘ p.projection) y := by funext y; simp [KPContRightJets.scalarLift,tail]
  rw [hformula,combination_sum_sub p.openSet p.isOpen p.group.fields p.fields_smooth D
    (Finset.range M) (fun j => (s-c)^j) (fun j => a j ∘ p.projection) (u ∘ p.projection)
    (fun j _ => hap j) hup x (p.compact_inside hx)] at hbnd
  have hbformula j : rightCombination F ζ hζ D (lift F ζ hζ U R P H (b j).val)
      (p.group.groupLift x * (v.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) =
      KPContRightJets.rightCombination p.group.fields D (a j ∘ p.projection) x :=
    piece_combination F ζ hζ U R P H p (b j).val (ha j) D x (p.compact_inside hx) v
  rw [piece_combination F ζ hζ U R P H p (W s).val hu D x (p.compact_inside hx) v]
  simp_rw [hbformula]
  apply lt_of_le_of_lt hbnd
  have hh : A * (ε / (2*A)) = ε/2 := by field_simp
  rw [hh]; linarith

private lemma series_of_pieces {n : ℕ}
    (p : Fin n → KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H))
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))
    (hp : C ⊆ ⋃ j, (p j).group.piece (p j).compact) (D : Combination F)
    (W : ℂ → smoothSections F ζ hζ U R P H) (b : ℕ → smoothSections F ζ hζ U R P H)
    (c : ℂ) (r : ℝ) (hc : CoherentSeries F ζ hζ U R P H W b c r) :
    UniformRightSeries F ζ hζ U R P H C D W b c r := by
  intro t ht htr ε hε
  choose N hN using (fun j => piece_series F ζ hζ U R P H (p j) D W b c r hc t ht htr ε hε)
  refine ⟨Finset.univ.sup N,?_⟩
  intro M hM s hs g hg
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hp hg)
  exact hN j M ((Finset.le_sup (Finset.mem_univ j)).trans hM) s hs g hj

private lemma combination_smooth {m b : ℕ} (T : Set (Space m)) (hT : IsOpen T)
    (fields : Fin b → Space m → Space m)
    (hfields : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fields i) T)
    (D : List (ℂ × List (Fin b))) (f : Space m → ℂ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (KPContRightJets.rightCombination fields D f) T := by
  induction D with
  | nil => exact contDiffOn_const
  | cons t ts ih => exact (contDiffOn_const.mul (word_smooth hT fields hfields t.2 f hf)).add ih

private lemma piece_continuous
    (p : KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H)) (D : Combination F)
    (u : smoothSections F ζ hζ U R P H) :
    ContinuousOn (rightCombination F ζ hζ D (lift F ζ hζ U R P H u.val))
      (p.group.piece p.compact) := by
  letI : T2Space (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI : CompactSpace p.compact := isCompact_iff_compactSpace.mp p.isCompact
  letI : CompactSpace U.toOpenSubgroup := isCompact_iff_compactSpace.mp U.isCompact
  let φ : p.compact × U.toOpenSubgroup → p.group.piece p.compact := fun z =>
    ⟨p.group.groupLift z.1.val * (z.2.val : KPSmoothLocalQuotientCharts.ActualCover F ζ hζ),
      ⟨z.1.val,z.1.property,z.2,rfl⟩⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact (((p.group.groupLift_continuous.mono
      (p.compact_inside.trans p.contained)).domRestrict).comp continuous_fst).mul
      ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨x,hx,v,hg⟩ := g.property
    exact ⟨(⟨x,hx⟩,v),Subtype.ext hg.symm⟩
  have hquot : IsQuotientMap φ := hφ.isClosedMap.isQuotientMap hφ hsurj
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hquot.continuous_iff.mpr
  have hcoef : ContDiffOn ℝ (⊤ : ℕ∞)
      (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val p.chart) p.chart.ball.carrier :=
    (coefficient_smooth F ζ hζ U R P H u p.chart).contDiffOn
  have hc := combination_smooth p.openSet p.isOpen p.group.fields p.fields_smooth D
    _ (hcoef.comp p.smooth_projection p.projection_inside)
  have hcomp : Continuous (fun z : p.compact × U.toOpenSubgroup =>
      KPContRightJets.rightCombination p.group.fields D
        (KPContActualSmoothLineGluing.coefficient F ζ hζ U R P H u.val p.chart ∘ p.projection) z.1.val) :=
    ((hc.continuousOn.mono p.compact_inside).domRestrict).comp continuous_fst
  apply hcomp.congr
  intro z
  exact (piece_combination F ζ hζ U R P H p u.val hcoef D z.1.val
    (p.compact_inside z.1.property) z.2).symm

private lemma finite_compact_continuous {G : Type*} [TopologicalSpace G] [T2Space G]
    {ι : Type*} [Fintype ι] (K : ι → Set G) (hK : ∀ i, IsCompact (K i))
    (f : G → ℂ) (hf : ∀ i, ContinuousOn f (K i)) : ContinuousOn f (⋃ i, K i) := by
  have aux (S : Finset ι) : ContinuousOn f (⋃ i ∈ S, K i) ∧ IsCompact (⋃ i ∈ S, K i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hf i).union_of_isClosed ih.1 (hK i).isClosed ih.2.isClosed,(hK i).union ih.2⟩
  simpa using (aux Finset.univ).1

 lemma continuous_of_pieces {n : ℕ}
    (p : Fin n → KPContActualRightCanonicalRefinement.Piece (F := F) (ζ := ζ) (hζ := hζ)
      (U := U) (R := R) (P := P) (H := H))
    (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ))
    (hp : C ⊆ ⋃ j, (p j).group.piece (p j).compact) (D : Combination F)
    (u : smoothSections F ζ hζ U R P H) :
    ContinuousOn (rightCombination F ζ hζ D (lift F ζ hζ U R P H u.val)) C := by
  letI : T2Space (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  exact (finite_compact_continuous (fun j => (p j).group.piece (p j).compact)
    (fun j => (p j).piece_compact) _ (fun j => piece_continuous F ζ hζ U R P H (p j) D u)).mono hp

end DedekindZetaZeroFree.KPContActualCommonDiskRightHolomorphy

namespace DedekindZetaZeroFree

open KPContSectorSmoothFramesSupport KPContActualCommonDiskRightHolomorphy

theorem kp_cont_actual_common_disk_right_holomorphy
    (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (U : KPMsFixedHaarDisintegration.Level F ζ hζ)
    (R : KPSmoothLocalQuotientCharts.HaarRecipe F ζ hζ)
    (P : KPMsFixedHaarDisintegration.SphericalTransport F ζ hζ)
    (H : KPMsFixedHaarDisintegration.AllLevels F ζ hζ R P)
    (_actual : KPContActualFixedSectorRealization.LevelRealization F ζ hζ U R P H)
    (O : Set ℂ) (_hO : IsOpen O)
    (W : ℂ → smoothSections F ζ hζ U R P H)
    (b : ℕ → smoothSections F ζ hζ U R P H)
    (c : ℂ) (r : ℝ) (_hr : 0 < r) (_disk : Metric.ball c r ⊆ O)
    (_coherent : CoherentSeries F ζ hζ U R P H W b c r) :
    ∀ (C : Set (KPSmoothLocalQuotientCharts.ActualCover F ζ hζ)) (hC : IsCompact C)
      (D : Combination F),
      Nonempty (CompactEstimate F ζ hζ U R P H C D) ∧
      UniformRightSeries F ζ hζ U R P H C D W b c r ∧
      CompactRightHolomorphic F ζ hζ U R P H C hC D W b c r := by
  intro C hC D
  obtain ⟨n,p,hp⟩ := KPContActualRightCanonicalRefinement.compact_refinement _actual C hC
  have hest := estimate_of_pieces F ζ hζ U R P H p C hp D
  have hseries := series_of_pieces F ζ hζ U R P H p C hp D W b c r _coherent
  refine ⟨hest,hseries,?_⟩
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f : ℂ → ContinuousMap C ℂ := fun s =>
    ⟨fun g => rightCombination F ζ hζ D (lift F ζ hζ U R P H (W s).val) g,
      (continuous_of_pieces F ζ hζ U R P H p C hp D (W s)).domRestrict⟩
  let a : ℕ → ContinuousMap C ℂ := fun j =>
    ⟨fun g => rightCombination F ζ hζ D (lift F ζ hζ U R P H (b j).val) g,
      (continuous_of_pieces F ζ hζ U R P H p C hp D (b j)).domRestrict⟩
  have hh := KPContCompactBanachSeries.compact_pointwise_series f a c r _hr
    (fun t ht htr ε hε => by
      obtain ⟨N,hN⟩ := hseries t ht htr ε hε
      exact ⟨N,fun M hM s hs g => hN M hM s hs g.val g.property⟩)
  exact ⟨f,a,by intros; rfl,by intros; rfl,hh.1,hh.2.1,hh.2.2⟩

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ArithmeticCompletionCoordinates
section







noncomputable section
namespace DedekindZetaZeroFree.ThetaActualArithmeticBinding
open NumberField IsDedekindDomain
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

def actualPlace {F : Type} [Field F] [NumberField F] : KPPlace F → KPHilbert.Place F
  | Sum.inl p => Sum.inr p
  | Sum.inr v => Sum.inl v

def completionEquiv {F : Type} [Field F] [NumberField F] (v : KPPlace F) :
    KPCompletion F v ≃+* KPHilbert.Completion F (actualPlace v) := by
  cases v <;> exact RingEquiv.refl _

end DedekindZetaZeroFree.ThetaActualArithmeticBinding

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.GLCoverCoordinates
section






noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.KPReferenceChange.StandardCover
open ThetaActualArithmeticBinding
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (v : KPPlace F)

abbrev GLCover := KPLocalCover.CubicGL2Raw F ζ hζ (actualPlace v)
abbrev G := KPPGLLocalCover.CubicPGL2 F ζ hζ (actualPlace v)

abbrev topGL : TopologicalSpace (GLCover F ζ hζ v) :=
  KPAdelicCoverRestrictedProduct.localTopology F ζ hζ (actualPlace v)
attribute [local instance] topGL

abbrev topG : TopologicalSpace (G F ζ hζ v) := inferInstance
attribute [local instance] topG

def n : AddChar (KPCompletion F v) (G F ζ hζ v) where
  toFun x := KPPGLLocalCover.N F ζ hζ (actualPlace v) (completionEquiv v x)
  map_zero_eq_one' := by
    simp only [map_zero, KPPGLLocalCover.N, KPStandardLocalRootLifts.N_zero, map_one]
  map_add_eq_mul' x y := by rw [map_add, KPPGLLocalCover.N_add]

def lowerN : AddChar (KPCompletion F v) (G F ζ hζ v) where
  toFun x := KPPGLLocalCover.LowerN F ζ hζ (actualPlace v) (completionEquiv v x)
  map_zero_eq_one' := by
    simp only [map_zero, KPPGLLocalCover.LowerN, KPStandardLocalRootLifts.LowerN_zero, map_one]
  map_add_eq_mul' x y := by rw [map_add, KPPGLLocalCover.LowerN_add]

abbrev w := KPPGLLocalCover.W F ζ hζ (actualPlace v)

instance topGroupG : IsTopologicalGroup (G F ζ hζ v) := by
  cases v with
  | inl p =>
    let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ p
    have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ p
    exact (KPPGLLocalCover.finite_topological_cover F ζ hζ p m hm).2.2.1
  | inr w => exact (KPPGLLocalCover.complex_topological_cover F ζ hζ w).2.2.1

end DedekindZetaZeroFree.KPReferenceChange.StandardCover

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Smooth.ComplexCoverImageAction
section







noncomputable section
open scoped NumberField Classical
open NumberField
namespace DedekindZetaZeroFree.KPReferenceChange.StandardCover
open StandardComplexImage KPCplxActualImage KPCplxPrincipalSeriesCharts
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F) (w : InfinitePlace F)

def complexRho : Representation ℂ (G F A.zeta12 A.primitive_zeta12 (Sum.inr w))
    (Theta frequency) where
  toFun g := {
    toFun := action A w g
    map_add' := by
      intro x y
      unfold action
      rw [← smul_add]
      congr 1
      induction matrix A w g using Quotient.inductionOn with
      | _ m => rfl
    map_smul' := by
      intro c x
      unfold action
      have hh : imageAction frequency (matrix A w g) (c • x) =
          c • imageAction frequency (matrix A w g) x := by
        induction matrix A w g using Quotient.inductionOn with
        | _ m => rfl
      rw [hh, smul_comm]
      rfl }
  map_one' := LinearMap.ext (fun x => action_one A w x)
  map_mul' g h := LinearMap.ext (fun x => action_mul A w g h x)

end DedekindZetaZeroFree.KPReferenceChange.StandardCover

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.ComplexTraceCharacter
section








noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped Classical
namespace DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource
open NumberField KPReferenceChange.StandardComplexImage
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPInterface.ResidueConstruction.Raw
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F) (w : InfinitePlace F)

def complexLocalPsi : ContinuousAddChar (KPCompletion F (Sum.inr w)) :=
  by
    change ContinuousAddChar (KPHilbert.Completion F (Sum.inl w))
    exact actualLocalPsi F (PrincipalOfKP.standardCharacter F) (Sum.inl w)

theorem complexLocalPsi_trace (x : KPHilbert.Completion F (Sum.inl w)) :
    (complexLocalPsi w).toAddChar x = (archTraceCharacter w x : ℂ) := by
  change (adelicTraceQuotientCharacter F (QuotientAddGroup.mk (Pi.single w x, 0)) : ℂ) = _
  exact congrArg (fun t : Circle => (t : ℂ))
    ((adelicTraceQuotientCharacter_mk F (Pi.single w x, 0)).trans
      (adelicTraceCharacter_arch_single F w x))

end DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ComplexWhittakerLine
section






noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource
open NumberField KPReferenceChange.StandardComplexImage
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPInterface.ResidueConstruction.Raw
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F) (w : InfinitePlace F)

def complexRootAction : Representation ℂ (Multiplicative (KPHilbert.Completion F (Sum.inl w)))
    (Theta frequency) :=
  (KPReferenceChange.StandardCover.complexRho A w).comp
    (actualLocalRoot F A.zeta12 A.primitive_zeta12 (Sum.inl w)).toMonoidHom

def complexRawPsi : ContinuousAddChar (KPHilbert.Completion F (Sum.inl w)) :=
  actualLocalPsi F (PrincipalOfKP.standardCharacter F) (Sum.inl w)

theorem complexRawPsi_trace (x : KPHilbert.Completion F (Sum.inl w)) :
    (complexRawPsi w).toAddChar x = (archTraceCharacter w x : ℂ) := complexLocalPsi_trace w x

theorem complexRootAction_apply (x : KPHilbert.Completion F (Sum.inl w)) (h : Theta frequency) :
    complexRootAction A w (Multiplicative.ofAdd x) h =
      imageAction frequency (Matrix.ProjGenLinGroup.mk (upperUnipotent (coordinate A w x))) h := by
  change action A w (KPPGLLocalCover.N F A.zeta12 A.primitive_zeta12 (Sum.inl w) x) h = _
  rw [KPPGLLocalCover.N, ← standard_upper, action_splitMatrix]

theorem complex_whittakerLine : KPReflectionSpec.LocalWhittakerLine (V := Theta frequency)
    (complexRootAction A w) (complexRawPsi w).toAddChar.toMonoidHom := by
  have he : localWhittakerSpace _ (Theta frequency) (complexRootAction A w)
      (complexRawPsi w).toAddChar.toMonoidHom =
      KPCplxWhittakerUnique.whittakerSpace frequency (character (frequency : ℂ)) := by
    ext ell
    change (∀ t : Multiplicative (KPHilbert.Completion F (Sum.inl w)), ∀ h : Theta frequency,
      ell (complexRootAction A w t h) = (complexRawPsi w).toAddChar t.toAdd * ell h) ↔
      (∀ t : ℂ, ∀ h : Theta frequency,
        ell (imageAction frequency (Matrix.ProjGenLinGroup.mk (upperUnipotent t)) h) =
          (character (frequency : ℂ) t : ℂ) * ell h)
    constructor
    · intro hell t h
      have hx := hell (Multiplicative.ofAdd ((coordinate A w).symm t)) h
      change ell (complexRootAction A w (Multiplicative.ofAdd ((coordinate A w).symm t)) h) =
        (complexRawPsi w).toAddChar ((coordinate A w).symm t) * ell h at hx
      rw [complexRootAction_apply, complexRawPsi_trace, trace_character] at hx
      rw [(coordinate A w).apply_symm_apply t] at hx
      exact hx
    · intro hell t h
      change ell (complexRootAction A w (Multiplicative.ofAdd t.toAdd) h) =
        (complexRawPsi w).toAddChar t.toAdd * ell h
      rw [complexRootAction_apply, complexRawPsi_trace, trace_character]
      exact hell (coordinate A w t.toAdd) h
  unfold KPReflectionSpec.LocalWhittakerLine
  rw [he]
  apply (KPCplxWhittakerUnique.whittaker_dimension_one frequency (character (frequency : ℂ)) _ _).2
  · exact Circle.exp.continuous.comp (Complex.continuous_re.comp (continuous_const.mul continuous_id))
  · intro hone
    obtain ⟨x, hx⟩ := actualLocalPsi_nontrivial F (PrincipalOfKP.standardCharacter F)
      (PrincipalOfKP.standardCharacter_nontrivial F) (Sum.inl w)
    apply hx
    change (complexRawPsi w).toAddChar x = 1
    rw [complexRawPsi_trace, trace_character]
    exact congrArg (fun c : AddChar ℂ Circle => (c (coordinate A w x) : ℂ)) hone

end DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ComplexFirstRootBounds
section






noncomputable section
attribute [local instance] ContinuousLinearMap.addCommGroup
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource
open NumberField KPReferenceChange.StandardComplexImage
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPInterface.ResidueConstruction.Raw
local instance : AddCommGroup (Theta frequency) := inferInstance
variable {F : Type} [Field F] [NumberField F]
variable (A : SArithmeticData F) (w : InfinitePlace F)

theorem complexJacquet_mem :
    KPCplxJacquetFunctional.thetaJacquetFunctional frequency ∈
      localWhittakerSpace _ (Theta frequency) (complexRootAction A w)
        (complexRawPsi w).toAddChar.toMonoidHom := by
  intro t h
  change (KPCplxJacquetFunctional.thetaJacquetFunctional frequency)
    (complexRootAction A w (Multiplicative.ofAdd t.toAdd) h) =
    (complexRawPsi w).toAddChar t.toAdd * _
  rw [complexRootAction_apply, complexRawPsi_trace, trace_character]
  exact KPCplxJacquetFunctional.thetaJacquetFunctional_covariance frequency _ _

private theorem scalar_of_line {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ V) (hW : Module.finrank ℂ W = 1) (J : V) (hJ : J ∈ W)
    (hJne : J ≠ 0) (ell : V) (hell : ell ∈ W) (hne : ell ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ ell = t • J := by
  have hjne : (⟨J, hJ⟩ : W) ≠ 0 := fun hz => hJne (congrArg (fun z : W => (z : V)) hz)
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hW hjne (⟨ell, hell⟩ : W)
  have he := congrArg (fun z : W => (z : V)) ht
  refine ⟨t, ?_, he.symm⟩
  intro hz
  apply hne
  simpa [hz] using he.symm

theorem complexWhittaker_scalar
    (ell : Theta frequency →L[ℂ] ℂ)
    (hell : ell ∈ localWhittakerSpace _ (Theta frequency) (complexRootAction A w)
      (complexRawPsi w).toAddChar.toMonoidHom) (hne : ell ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ ell = t • KPCplxJacquetFunctional.thetaJacquetFunctional frequency := by
  have hd : Module.finrank ℂ (localWhittakerSpace _ (Theta frequency) (complexRootAction A w)
      (complexRawPsi w).toAddChar.toMonoidHom) = 1 := complex_whittakerLine A w
  have hmem : KPCplxJacquetFunctional.thetaJacquetFunctional frequency ∈
      localWhittakerSpace (Multiplicative (KPHilbert.Completion F (Sum.inl w)))
        (Theta frequency) (complexRootAction A w)
        (complexRawPsi w).toAddChar.toMonoidHom := complexJacquet_mem A w
  exact scalar_of_line _ hd _ hmem
    (KPCplxJacquetFunctional.thetaJacquetFunctional_ne_zero frequency) ell hell hne

theorem complexJacquet_actualDiagonal (h : Theta frequency) (y : ℂˣ) :
    KPCplxJacquetFunctional.thetaJacquetFunctional frequency
      (action A w (KPPGLLocalCover.A F A.zeta12 A.primitive_zeta12 (Sum.inl w)
        (Units.map (coordinate A w).symm.toRingHom.toMonoidHom y)) h) =
      KPCplxRootDerivativeVectors.whittakerValue frequency h y := by
  rw [KPPGLLocalCover.A, ← standard_diagonal, action_splitMatrix]
  have hu : Units.map (coordinate A w).toMonoidHom
      (Units.map (coordinate A w).symm.toRingHom.toMonoidHom y) = y := by
    apply Units.ext
    exact (coordinate A w).apply_symm_apply _
  rw [hu]
  rfl

end DedekindZetaZeroFree.KPActualReflectionData.StandardLocalSource

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ComplexSphericalNormalization
section







noncomputable section
open scoped NumberField Classical ENNReal
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts KPCplxActualImage
open KPCplxRootDerivativeVectors KPReferenceChange.StandardComplexImage
open KPActualReflectionData.StandardLocalSource
variable {F : Type} [Field F] [NumberField F]

theorem besselKThird_eq_KThird (z : ℝ) (hz : 0 < z) :
    KPCplxBessel.besselKThird z = KThird z := by
  rw [KPCplxBessel.besselKThird_eq_modifiedBesselK z hz, KThird_eq_integral z hz]
  unfold KPCplxBessel.modifiedBesselK thirdBesselSchlafliIntegrand
  congr 1
  funext u
  congr 1
  congr 1
  ring

def sphericalSeed : Theta frequency := vZero (4 * Real.pi) frequency

theorem sphericalSeed_value (y : ℂˣ) :
    whittakerValue frequency sphericalSeed y =
      (‖(y : ℂ)‖ : ℂ) * (KThird (4 * Real.pi * ‖(y : ℂ)‖) : ℂ) := by
  rw [sphericalSeed, whittaker_vZero (4 * Real.pi) (by positivity)
    frequency frequency_coe, radius,
    besselKThird_eq_KThird _ (mul_pos (by positivity) (norm_pos_iff.mpr y.ne_zero))]
  exact Complex.ofReal_mul _ _

theorem sphericalSeed_mem_core :
    (sphericalSeed : PrincipalSeries negativeParameter) ∈ KPGlobalResidualConstruction.complexCore := by
  change (sphericalSeed : PrincipalSeries negativeParameter) ∈
    imageSubmodule (1 : ℂˣ) ⊓ ⨆ ℓ, KPCplxIntertwinerEigenvalues.harmonicKType negativeParameter ℓ
  rw [imageSubmodule_eq_top, top_inf_eq]
  apply Submodule.mem_iSup_of_mem 0
  change (vZero (4 * Real.pi) frequency : PrincipalSeries negativeParameter) ∈ _
  rw [vZero, SetLike.val_smul, intertwinerToImage_coe,
    KPCplxIntertwinerEigenvalues.standardIntertwiner_spherical]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  rw [KPCplxIntertwinerEigenvalues.harmonicKType_zero_eq_span]
  exact Submodule.subset_span (Set.mem_singleton _)

def sphericalCoreSeed : KPGlobalResidualConstruction.complexCore :=
  ⟨(sphericalSeed : PrincipalSeries negativeParameter), sphericalSeed_mem_core⟩

theorem sphericalCoreSeed_SU2_fixed (k : ComplexSU2) :
    KPGlobalResidualConstruction.complexCoreSU2Action k sphericalCoreSeed = sphericalCoreSeed := by
  apply Subtype.ext
  have h := vZero_spherical (4 * Real.pi) (by positivity) frequency frequency_coe
    ⟨Matrix.ProjGenLinGroup.mk (complexSU2Embedding k), ⟨k, rfl⟩⟩
  change KPCplxPrincipalSeriesCharts.pi negativeParameter (Matrix.ProjGenLinGroup.mk (complexSU2Embedding k))
    (vZero (4 * Real.pi) frequency).val = (vZero (4 * Real.pi) frequency).val
  exact congrArg (fun v : Theta frequency => v.val) h

theorem sphericalSeed_detected : whittakerValue frequency sphericalSeed 1 ≠ 0 := by
  rw [sphericalSeed_value]
  simp only [Units.val_one, norm_one, Complex.ofReal_one, mul_one, one_mul]
  exact Complex.ofReal_ne_zero.mpr (KThird_pos _ (by positivity)).ne'

theorem completion_coordinate_norm (A : SArithmeticData F) (w : InfinitePlace F)
    (z : w.Completion) : ‖coordinate A w z‖ = ‖z‖ := by
  have hi := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F A.zeta12 A.primitive_zeta12 w)).isometry
  have hd := hi.dist_eq z 0
  change dist (coordinate A w z) (coordinate A w 0) = dist z 0 at hd
  simpa only [map_zero, dist_zero_right] using hd

theorem sphericalSeed_completion_value (A : SArithmeticData F) (w : InfinitePlace F)
    (z : w.Completionˣ) :
    KPCplxJacquetFunctional.thetaJacquetFunctional frequency
      (action A w (KPPGLLocalCover.A F A.zeta12 A.primitive_zeta12 (Sum.inl w) z)
        sphericalSeed) =
      (‖(z : w.Completion)‖ : ℂ) *
        (KThird (4 * Real.pi * Real.sqrt (‖(z : w.Completion)‖ ^ 2)) : ℂ) := by
  let y : ℂˣ := Units.map (coordinate A w).toMonoidHom z
  have hu : Units.map (coordinate A w).symm.toRingHom.toMonoidHom y = z := by
    apply Units.ext
    exact (coordinate A w).symm_apply_apply _
  rw [← hu, complexJacquet_actualDiagonal, sphericalSeed_value]
  have hn : ‖(y : ℂ)‖ = ‖(z : w.Completion)‖ := completion_coordinate_norm A w _
  rw [hn, Real.sqrt_sq (norm_nonneg _), hu]

theorem sphericalCoreSeed_ne_zero : sphericalCoreSeed ≠ 0 := by
  intro hz
  have he : (sphericalSeed : PrincipalSeries negativeParameter) = 0 :=
    congrArg (fun h : KPGlobalResidualConstruction.complexCore => h.val) hz
  have hv : sphericalSeed = 0 := Subtype.ext he
  apply sphericalSeed_detected
  rw [hv]
  unfold whittakerValue
  have hz' : imageAction frequency (Matrix.ProjGenLinGroup.mk (diagonal (1 : ℂˣ)))
      (0 : Theta frequency) = 0 := by
    apply Subtype.ext
    change KPCplxPrincipalSeriesCharts.pi negativeParameter (Matrix.ProjGenLinGroup.mk (diagonal (1 : ℂˣ))) 0 = 0
    exact KPGlobalResidualConstruction.pi_zero _ _
  rw [hz', map_zero]

def coreInStandardImage : KPGlobalResidualConstruction.complexCore →ₗ[ℂ] Theta frequency :=
  KPGlobalResidualConstruction.complexCore.subtype.codRestrict (imageSubmodule frequency)
    (fun h => by rw [imageSubmodule_eq_top]; trivial)

@[simp] theorem coreInStandardImage_spherical : coreInStandardImage sphericalCoreSeed =
    sphericalSeed := rfl

theorem continuous_whittaker_sphericalCore_ne_zero (A : SArithmeticData F)
    (w : InfinitePlace F) (ell : Theta frequency →L[ℂ] ℂ)
    (hell : ell ∈ localWhittakerSpace _ (Theta frequency) (complexRootAction A w)
      (complexRawPsi w).toAddChar.toMonoidHom) (hne : ell ≠ 0) :
    ell (coreInStandardImage sphericalCoreSeed) ≠ 0 := by
  obtain ⟨a, ha, he⟩ := complexWhittaker_scalar A w ell hell hne
  rw [coreInStandardImage_spherical, he, ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply mul_ne_zero ha
  have hv : KPCplxJacquetFunctional.thetaJacquetFunctional frequency sphericalSeed =
      whittakerValue frequency sphericalSeed 1 := by
    unfold whittakerValue
    have hd : diagonal (1 : ℂˣ) = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.one_apply]
    rw [hd, Matrix.ProjGenLinGroup.mk_one]
    congr 1
    apply Subtype.ext
    exact (KPCplxPrincipalSeriesCharts.pi_one _ _).symm
  rw [hv]
  exact sphericalSeed_detected

theorem sphericalSeed_completion_normalization (A : SArithmeticData F)
    (w : InfinitePlace F) (ell : Theta frequency →L[ℂ] ℂ)
    (hell : ell ∈ localWhittakerSpace _ (Theta frequency) (complexRootAction A w)
      (complexRawPsi w).toAddChar.toMonoidHom) (hne : ell ≠ 0) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ z : w.Completionˣ,
      t * ell (action A w (KPPGLLocalCover.A F A.zeta12 A.primitive_zeta12 (Sum.inl w) z)
        sphericalSeed) = (‖(z : w.Completion)‖ : ℂ) *
          (KThird (4 * Real.pi * Real.sqrt (‖(z : w.Completion)‖ ^ 2)) : ℂ) := by
  obtain ⟨a, ha, he⟩ := complexWhittaker_scalar A w ell hell hne
  refine ⟨a⁻¹, inv_ne_zero ha, fun z => ?_⟩
  rw [he, ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ ha, one_mul, sphericalSeed_completion_value]

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.TensorNormalization
section








noncomputable section
open scoped NumberField Classical
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open NumberField MeasureTheory MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}

def tensorFunction (D : SourceFactorization R Q T)
    (s : RestrictedTensorSimple.Level D.bad) (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    Functions R :=
  D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x))

theorem core_period_integrable (D : SourceFactorization R Q T)
    (x : RestrictedTensorSimple.Core (actualLocal R D.finiteData) D.references D.bad)
    (g : Group R) : Integrable (fun q => D.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  exact FourierContinuation.sameResidue_period_integrable T (D.core_same_residue x) g

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped NumberField Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}

def tensorFunction (D : SourceFactorization R Q T)
    (s : RestrictedTensorSimple.Level D.bad) (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    Functions R :=
  D.coreMap (RestrictedTensorSimple.stageInclusion _ D.references D.bad s (PiTensorProduct.tprod ℂ x))

theorem tensorFunction_update_smul (D : SourceFactorization R Q T)
    (s : RestrictedTensorSimple.Level D.bad) (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (p : s.val) (c : ℂ) :
    _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x p (c • x p)) = c • _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x := by
  unfold _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction
  rw [(PiTensorProduct.tprod ℂ).map_update_smul, Function.update_eq_self,
    RingHom.id_apply, map_smul, map_smul]

def integrablePeriods : Submodule ℂ (Functions R) where
  carrier := {f | ∀ g, Integrable (fun q => f
    (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
      star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro f h hf hh g
    convert (hf g).add (hh g) using 1
    ext q
    simp only [Pi.add_apply, add_mul]
  smul_mem' := by
    intro c f hf g
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hf g).const_mul c

theorem core_period_integrable (D : SourceFactorization R Q T)
    (x : RestrictedTensorSimple.Core (actualLocal R D.finiteData) D.references D.bad)
    (g : Group R) : Integrable (fun q => D.coreMap x
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq := by
  exact FourierContinuation.sameResidue_period_integrable T (D.core_same_residue x) g

def coreFourier (D : SourceFactorization R Q T) (g : Group R) :
    RestrictedTensorSimple.Core (actualLocal R D.finiteData) D.references D.bad →ₗ[ℂ] ℂ where
  toFun x := fourier R Q.dq (D.coreMap x) g
  map_add' x y := by
    unfold MomentSources.fourier
    simp only [map_add, Pi.add_apply, add_mul]
    exact integral_add (core_period_integrable R D x g) (core_period_integrable R D y g)
  map_smul' c x := by
    unfold MomentSources.fourier
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _

theorem tensorFunction_ne_zero (D : SourceFactorization R Q T)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) (hx : ∀ p, x p ≠ 0) :
    _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x ≠ 0 := by
  classical
  let φ : ∀ p : s.val, Module.Dual ℂ (actualLocal R D.finiteData p) := fun p =>
    Classical.choose (Module.Projective.exists_dual_eq_one ℂ (hx p))
  have hφ (p : s.val) : φ p (x p) = 1 :=
    Classical.choose_spec (Module.Projective.exists_dual_eq_one ℂ (hx p))
  let L := PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ φ)
  have hL : L (PiTensorProduct.tprod ℂ x) = 1 := by
    simp [L, PiTensorProduct.dualDistrib_apply, hφ]
  have href (p : KPHilbert.Place F) (hp : p ∉ D.bad) : D.references p ≠ 0 := by
    intro he
    have hv := D.reference_value p hp
    rw [he, map_zero] at hv
    exact zero_ne_one hv
  intro he
  have hcore : RestrictedTensorSimple.stageInclusion _ D.references D.bad s
      (PiTensorProduct.tprod ℂ x) = 0 :=
    D.core_injective (he.trans (map_zero D.coreMap).symm)
  have ht : PiTensorProduct.tprod ℂ x = 0 :=
    RestrictedTensorSimple.stageInclusion_injective _ D.references D.bad href s
      (hcore.trans (map_zero _).symm)
  rw [ht, map_zero] at hL
  exact zero_ne_one hL

theorem spherical_frozen_tensor (D : SourceFactorization R Q T) :
    ∃ (s : RestrictedTensorSimple.Level D.bad)
      (x : ∀ p : s.val, actualLocal R D.finiteData p),
      s.val = D.bad ∧
      (∀ (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val),
        x ⟨Sum.inl w, hw⟩ = sphericalCoreSeed) ∧
      (∀ (q : R.A.Sf) (hq : Sum.inr q.val ∈ s.val),
        D.ell (Sum.inr q.val) (x ⟨Sum.inr q.val, hq⟩) = 1) ∧
      (∀ g, Integrable (fun q => tensorFunction R D s x
        (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
          star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq) ∧
      tensorFunction R D s x ∈ sameResidueModule T ∧
      fourier R Q.dq (tensorFunction R D s x) 1 =
        ∏ p : s.val, D.ell p (x p) ∧ tensorFunction R D s x ≠ 0 := by
  choose v V hv hVo hV1 hV using factorization_finite_unit_vector R D
  let s : RestrictedTensorSimple.Level D.bad := ⟨D.bad, le_rfl⟩
  let x : ∀ p : s.val, actualLocal R D.finiteData p := fun p =>
    match p.val with
    | Sum.inl _ => sphericalCoreSeed
    | Sum.inr q => if hq : q ∈ R.A.Sf then v ⟨q, hq⟩ else D.references (Sum.inr q)
  refine ⟨s, x, rfl, ?_, ?_, ?_, D.core_same_residue _, D.product_exact s x, ?_⟩
  · intro w hw
    rfl
  · intro q hq
    change D.ell (Sum.inr q.val)
      (if h : q.val ∈ R.A.Sf then v ⟨q.val, h⟩ else D.references (Sum.inr q.val)) = 1
    rw [dif_pos q.property]
    exact hv q
  · intro g
    exact core_period_integrable R D _ g
  · apply tensorFunction_ne_zero R D s x
    intro p
    rcases p with ⟨p, hp⟩
    cases p with
    | inl w => exact sphericalCoreSeed_ne_zero
    | inr q =>
      have hq : q ∈ R.A.Sf := by
        have hb := (D.bad_exact (Sum.inr q)).mp hp
        rcases hb with ⟨w, hw⟩ | ⟨q', he, hq'⟩
        · cases hw
        · cases he
          exact hq'
      change (if h : q ∈ R.A.Sf then v ⟨q, h⟩ else D.references (Sum.inr q)) ≠ 0
      rw [dif_pos hq]
      intro hz
      have hh := hv ⟨q, hq⟩
      rw [hz, map_zero] at hh
      exact zero_ne_one hh

theorem tensorFunction_spherical_compact (D : SourceFactorization R Q T)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (w : InfinitePlace F) (hw : Sum.inl w ∈ s.val)
    (hx : x ⟨Sum.inl w, hw⟩ = sphericalCoreSeed)
    (k : KPCplxCharacterHaar.ComplexSU2) (g : Group R) :
    _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x
      (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12 R.A.primitive_zeta12 w k) =
        _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s x g := by
  have hi := D.complex_intertwining w k s hw x g
  change _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D s (Function.update x ⟨Sum.inl w, hw⟩
    (KPGlobalResidualConstruction.complexCoreSU2Action k (x ⟨Sum.inl w, hw⟩))) g = _ at hi
  have hfix : KPGlobalResidualConstruction.complexCoreSU2Action k (x ⟨Sum.inl w, hw⟩) =
      x ⟨Sum.inl w, hw⟩ := by rw [hx, sphericalCoreSeed_SU2_fixed]
  rw [hfix, Function.update_eq_self] at hi
  exact hi.symm

end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.FiniteTensorStabilizers
section






noncomputable section
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}

def finiteDiagonal (p : R.A.Sf) (u : (p.val.adicCompletion F)ˣ) : Group R :=
  KPAdelicCoverRestrictedProduct.scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
    (KPAdelicCoverRestrictedProduct.localInjection F R.A.zeta12 R.A.primitive_zeta12
      (Sum.inr p.val)
      (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr p.val) u))

def finiteDiagonalWord (l : List R.A.Sf) (u : ∀ p : R.A.Sf, (p.val.adicCompletion F)ˣ) : Group R :=
  (l.map (fun p => finiteDiagonal R p (u p))).prod

theorem tensor_finite_pointwise_neighborhood (D : SourceFactorization R Q T)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p)
    (q : R.A.Sf) (hq : Sum.inr q.val ∈ s.val) :
    ∃ V : Set (q.val.adicCompletion F)ˣ, IsOpen V ∧ 1 ∈ V ∧
      ∀ u ∈ V, ∀ g : Group R,
        tensorFunction R D s x (g * finiteDiagonal R q u) = tensorFunction R D s x g := by
  obtain ⟨V, hVo, hV1, hfix⟩ := finite_vector_fixed_near_one R q.val (D.finiteData q.val)
    (x ⟨Sum.inr q.val, hq⟩)
  refine ⟨V, hVo, hV1, fun u hu g => ?_⟩
  have hi := D.finite_intertwining q.val
    (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) u) s hq x g
  change tensorFunction R D s (Function.update x ⟨Sum.inr q.val, hq⟩
    (KPRankOneShellRepair.actualCanonicalImageRepresentation F R.A.zeta12 R.A.primitive_zeta12
      q.val (D.finiteData q.val).inducing (D.finiteData q.val).inducing.polarization
      (D.finiteData q.val).haar (D.finiteData q.val).haar_integer
      (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) u)
      (x ⟨Sum.inr q.val, hq⟩))) g = tensorFunction R D s x (g * finiteDiagonal R q u) at hi
  rw [hfix u hu, Function.update_eq_self] at hi
  exact hi.symm

theorem tensor_finite_common_neighborhood (D : SourceFactorization R Q T)
    (s : RestrictedTensorSimple.Level D.bad)
    (x : ∀ p : s.val, actualLocal R D.finiteData p) :
    ∃ V : ∀ q : R.A.Sf, Set (q.val.adicCompletion F)ˣ,
      (∀ q, IsOpen (V q)) ∧ (∀ q, 1 ∈ V q) ∧
      ∀ (u : ∀ q : R.A.Sf, (q.val.adicCompletion F)ˣ), (∀ q, u q ∈ V q) →
        ∀ (l : List R.A.Sf) (g : Group R),
          tensorFunction R D s x (g * finiteDiagonalWord R l u) = tensorFunction R D s x g := by
  have hq (q : R.A.Sf) : Sum.inr q.val ∈ s.val :=
    s.property ((D.bad_exact _).mpr (Or.inr ⟨q.val, rfl, q.property⟩))
  choose V hVo hV1 hfix using fun q => tensor_finite_pointwise_neighborhood R D s x q (hq q)
  refine ⟨V, hVo, hV1, fun u hu l => ?_⟩
  induction l with
  | nil => intro g; simp [finiteDiagonalWord]
  | cons q l ih =>
    intro g
    change tensorFunction R D s x (g * (finiteDiagonal R q (u q) * finiteDiagonalWord R l u)) = _
    rw [← mul_assoc, ih, hfix q (u q) (hu q) g]

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FiniteProjector.LocalDiagonalGeometry
section






noncomputable section
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.FiniteWhittakerProjectors
open NumberField MomentSources KPAdelicCoverRestrictedProduct
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

private theorem eval_localIdele_units (v w : KPHilbert.Place F)
    (z : (KPHilbert.Completion F v)ˣ) :
    Units.map (adeleEval F w).toMonoidHom (KPRationalAdelicSplitting.localIdele F v z) =
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) v z w := by
  apply Units.ext
  exact congrArg Units.val (eval_localIdele F v w z)

attribute [local simp] eval_localIdele_units

theorem selected_localIdele_finite (y : R.A.G) (q : R.A.Sf) :
    Units.map (adeleEval F (Sum.inr q.val)).toMonoidHom (MomentSources.localIdele R y) = y.2 q := by
  unfold MomentSources.localIdele
  simp only [map_mul, map_prod]
  have he (p : KPHilbert.Place F) (z : (KPHilbert.Completion F p)ˣ) :
      Units.map (adeleEval F (Sum.inr q.val)).toMonoidHom (KPRationalAdelicSplitting.localIdele F p z) =
        Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) p z (Sum.inr q.val) :=
    eval_localIdele_units p (Sum.inr q.val) z
  simp only [he]
  have ha : (∏ w : InfinitePlace F, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
      (Sum.inl w) (y.1 w) (Sum.inr q.val)) = 1 := by
    apply Finset.prod_eq_one
    intro w _
    exact Pi.mulSingle_eq_of_ne (by simp) _
  rw [ha, one_mul, Finset.prod_eq_single q]
  · simp
  · intro p _ hpq
    exact Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne (Subtype.val_injective.ne hpq.symm)) _
  · simp

end DedekindZetaZeroFree.FiniteWhittakerProjectors

end

section

noncomputable section
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MomentSources KPAdelicCoverRestrictedProduct
open _root_.DedekindZetaZeroFree.KPRationalAdelicSplitting renaming eval_localIdele → eval_localIdele
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)

private theorem eval_localIdele_units (v w : KPHilbert.Place F)
    (z : (KPHilbert.Completion F v)ˣ) :
    Units.map (adeleEval F w).toMonoidHom (KPRationalAdelicSplitting.localIdele F v z) =
      Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) v z w := by
  apply Units.ext
  exact congrArg Units.val (eval_localIdele F v w z)

attribute [local simp] eval_localIdele_units

theorem selected_localIdele_arch (y : R.A.G) (w : InfinitePlace F) :
    Units.map (adeleEval F (Sum.inl w)).toMonoidHom (MomentSources.localIdele R y) = y.1 w := by
  unfold MomentSources.localIdele
  simp only [map_mul, map_prod]
  have he (p : KPHilbert.Place F) (z : (KPHilbert.Completion F p)ˣ) :
      Units.map (adeleEval F (Sum.inl w)).toMonoidHom (KPRationalAdelicSplitting.localIdele F p z) =
        Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) p z (Sum.inl w) :=
    eval_localIdele_units p (Sum.inl w) z
  simp only [he]
  have hf : (∏ p : R.A.Sf, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
      (Sum.inr p.val) (y.2 p) (Sum.inl w)) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    exact Pi.mulSingle_eq_of_ne (by simp) _
  rw [hf, mul_one, Finset.prod_eq_single w]
  · simp
  · intro b _ hbw
    exact Pi.mulSingle_eq_of_ne (Sum.inl_injective.ne hbw.symm) _
  · simp

theorem selected_localIdele_finite (y : R.A.G) (q : R.A.Sf) :
    Units.map (adeleEval F (Sum.inr q.val)).toMonoidHom (MomentSources.localIdele R y) = y.2 q := by
  unfold MomentSources.localIdele
  simp only [map_mul, map_prod]
  have he (p : KPHilbert.Place F) (z : (KPHilbert.Completion F p)ˣ) :
      Units.map (adeleEval F (Sum.inr q.val)).toMonoidHom (KPRationalAdelicSplitting.localIdele F p z) =
        Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) p z (Sum.inr q.val) :=
    eval_localIdele_units p (Sum.inr q.val) z
  simp only [he]
  have ha : (∏ w : InfinitePlace F, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
      (Sum.inl w) (y.1 w) (Sum.inr q.val)) = 1 := by
    apply Finset.prod_eq_one
    intro w _
    exact Pi.mulSingle_eq_of_ne (by simp) _
  rw [ha, one_mul, Finset.prod_eq_single q]
  · simp
  · intro p _ hpq
    exact Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne (Subtype.val_injective.ne hpq.symm)) _
  · simp

theorem selected_localIdele_exterior (y : R.A.G) (q : KPFinitePlace F) (hq : q ∉ R.A.Sf) :
    Units.map (adeleEval F (Sum.inr q)).toMonoidHom (MomentSources.localIdele R y) = 1 := by
  unfold MomentSources.localIdele
  simp only [map_mul, map_prod]
  have he (p : KPHilbert.Place F) (z : (KPHilbert.Completion F p)ˣ) :
      Units.map (adeleEval F (Sum.inr q)).toMonoidHom (KPRationalAdelicSplitting.localIdele F p z) =
        Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ) p z (Sum.inr q) :=
    eval_localIdele_units p (Sum.inr q) z
  simp only [he]
  have ha : (∏ w : InfinitePlace F, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
      (Sum.inl w) (y.1 w) (Sum.inr q)) = 1 := by
    apply Finset.prod_eq_one
    intro w _
    exact Pi.mulSingle_eq_of_ne (by simp) _
  have hf : (∏ p : R.A.Sf, Pi.mulSingle (M := fun v => (KPHilbert.Completion F v)ˣ)
      (Sum.inr p.val) (y.2 p) (Sum.inr q)) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    apply Pi.mulSingle_eq_of_ne
    intro he
    exact hq ((Sum.inr_injective he) ▸ p.property)
  rw [ha, hf, one_mul]

private theorem list_product_single {I M : Type*} [DecidableEq I] [Monoid M]
    (l : List I) (hl : l.Nodup) (i : I) (hi : i ∈ l) (f : I → M)
    (hf : ∀ j ∈ l, j ≠ i → f j = 1) : (l.map f).prod = f i := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    have hn := List.nodup_cons.mp hl
    by_cases hji : j = i
    · subst j
      have he : (l.map f).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact hf k (List.mem_cons_of_mem _ hk) (fun he => hn.1 (he ▸ hk))
      simp [he]
    · have him : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      simp only [List.map_cons, List.prod_cons,
        hf j List.mem_cons_self hji, one_mul]
      exact ih hn.2 him (fun k hk => hf k (List.mem_cons_of_mem _ hk))

def finiteDiagonalTuple (l : List R.A.Sf)
    (u : ∀ q : R.A.Sf, (q.val.adicCompletion F)ˣ) : RestrictedCover F R.A.zeta12 R.A.primitive_zeta12 :=
  (l.map (fun q => localToRestricted F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val)
    (KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) (u q)))).prod

theorem finiteDiagonalWord_tuple (l : List R.A.Sf)
    (u : ∀ q : R.A.Sf, (q.val.adicCompletion F)ˣ) :
    finiteDiagonalWord R l u = scalarQuotient F R.A.zeta12 R.A.primitive_zeta12
      (amalgamation F R.A.zeta12 R.A.primitive_zeta12 (finiteDiagonalTuple R l u)) := by
  unfold finiteDiagonalWord finiteDiagonalTuple
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  rfl

theorem finiteDiagonalTuple_arch (u : ∀ q : R.A.Sf, (q.val.adicCompletion F)ˣ)
    (w : InfinitePlace F) : finiteDiagonalTuple R Finset.univ.toList u (Sum.inl w) = 1 := by
  change (RestrictedProduct.evalMonoidHom _ (Sum.inl w)) (finiteDiagonalTuple R _ u) = 1
  unfold finiteDiagonalTuple
  rw [map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  simp [localToRestricted]

theorem finiteDiagonalTuple_finite (u : ∀ q : R.A.Sf, (q.val.adicCompletion F)ˣ)
    (q : R.A.Sf) : finiteDiagonalTuple R Finset.univ.toList u (Sum.inr q.val) =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q.val) (u q) := by
  change (RestrictedProduct.evalMonoidHom _ (Sum.inr q.val)) (finiteDiagonalTuple R _ u) = _
  unfold finiteDiagonalTuple
  rw [map_list_prod, List.map_map]
  rw [list_product_single Finset.univ.toList (Finset.nodup_toList _) q (by simp)]
  · simp [localToRestricted]
  · intro p _ hpq
    have hval : q.val ≠ p.val := (Subtype.val_injective.ne hpq).symm
    simp [localToRestricted, Sum.inr_injective.ne hval]

theorem finiteDiagonalTuple_exterior (u : ∀ q : R.A.Sf, (q.val.adicCompletion F)ˣ)
    (q : KPFinitePlace F) (hq : q ∉ R.A.Sf) :
    finiteDiagonalTuple R Finset.univ.toList u (Sum.inr q) = 1 := by
  change (RestrictedProduct.evalMonoidHom _ (Sum.inr q)) (finiteDiagonalTuple R _ u) = 1
  unfold finiteDiagonalTuple
  rw [map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  have hval : q ≠ p.val := fun he => hq (he.symm ▸ p.property)
  simp [localToRestricted, Sum.inr_injective.ne hval]

theorem diagonal_arch_finite (y : R.A.G) :
    diagonal R y = diagonal R (y.1, 1) * finiteDiagonalWord R Finset.univ.toList y.2 := by
  rw [finiteDiagonalWord_tuple]
  unfold diagonal KPRationalAdelicSplitting.pglA KPRationalAdelicSplitting.A
  rw [← map_mul, ← map_mul]
  apply congrArg (scalarQuotient F R.A.zeta12 R.A.primitive_zeta12)
  apply congrArg (amalgamation F R.A.zeta12 R.A.primitive_zeta12)
  apply RestrictedProduct.ext
  intro p
  cases p with
  | inl w =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
      (Units.map (adeleEval F (Sum.inl w)).toMonoidHom (MomentSources.localIdele R y)) =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w)
        (Units.map (adeleEval F (Sum.inl w)).toMonoidHom (MomentSources.localIdele R (y.1, 1))) *
          finiteDiagonalTuple R _ y.2 (Sum.inl w)
    rw [selected_localIdele_arch, selected_localIdele_arch, finiteDiagonalTuple_arch, mul_one]
  | inr q =>
    change KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
      (Units.map (adeleEval F (Sum.inr q)).toMonoidHom (MomentSources.localIdele R y)) =
      KPStandardLocalRootLifts.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inr q)
        (Units.map (adeleEval F (Sum.inr q)).toMonoidHom (MomentSources.localIdele R (y.1, 1))) *
          finiteDiagonalTuple R _ y.2 (Sum.inr q)
    by_cases hq : q ∈ R.A.Sf
    · let p : R.A.Sf := ⟨q, hq⟩
      rw [selected_localIdele_finite R y p, selected_localIdele_finite R (y.1, 1) p,
        finiteDiagonalTuple_finite R y.2 p]
      simp only [Prod.snd, Pi.one_apply, KPStandardLocalRootLifts.A_one, one_mul]
      rfl
    · rw [selected_localIdele_exterior R y q hq, selected_localIdele_exterior R (y.1, 1) q hq,
        finiteDiagonalTuple_exterior R y.2 q hq, KPStandardLocalRootLifts.A_one, one_mul]

end DedekindZetaZeroFree.RootDerivatives

end
end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.SphericalTensorResidueData
section







noncomputable section
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.RootDerivatives
open NumberField MeasureTheory MomentSources
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (R : PrincipalMellin.ActualRecipe S η)
variable {Q : AdmissibleFlatSources R} {T : Realization R Q}

structure PreparedSphericalTensor (D : SourceFactorization R Q T) where
  stage : RestrictedTensorSimple.Level D.bad
  entries : ∀ p : stage.val, actualLocal R D.finiteData p
  stage_exact : stage.val = D.bad
  spherical : ∀ (w : InfinitePlace F) (hw : Sum.inl w ∈ stage.val),
    entries ⟨Sum.inl w, hw⟩ = sphericalCoreSeed
  finite_value : ∀ (q : R.A.Sf) (hq : Sum.inr q.val ∈ stage.val),
    D.ell (Sum.inr q.val) (entries ⟨Sum.inr q.val, hq⟩) = 1
  nonzero : tensorFunction R D stage entries ≠ 0
  neighborhood : ∀ q : R.A.Sf, Set (q.val.adicCompletion F)ˣ
  open_neighborhood : ∀ q, IsOpen (neighborhood q)
  one_neighborhood : ∀ q, 1 ∈ neighborhood q
  finite_fixed : ∀ (u : ∀ q : R.A.Sf, (q.val.adicCompletion F)ˣ),
    (∀ q, u q ∈ neighborhood q) → ∀ (l : List R.A.Sf) (g : Group R),
      tensorFunction R D stage entries (g * finiteDiagonalWord R l u) =
        tensorFunction R D stage entries g

theorem prepared_spherical_tensor_exists (D : SourceFactorization R Q T) :
    Nonempty (PreparedSphericalTensor R D) := by
  obtain ⟨s, x, hs, harch, hfin, _, _, _, hne⟩ := spherical_frozen_tensor R D
  obtain ⟨V, hVo, hV1, hfix⟩ := tensor_finite_common_neighborhood R D s x
  exact ⟨{
    stage := s
    entries := x
    stage_exact := hs
    spherical := harch
    finite_value := hfin
    nonzero := hne
    neighborhood := V
    open_neighborhood := hVo
    one_neighborhood := hV1
    finite_fixed := hfix }⟩

namespace PreparedSphericalTensor
variable {R} {D : SourceFactorization R Q T} (P : PreparedSphericalTensor R D)

def value : Functions R := _root_.DedekindZetaZeroFree.FiniteWhittakerProjectors.tensorFunction R D P.stage P.entries

theorem period_integrable (g : Group R) :
    Integrable (fun q => P.value
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * g) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq :=
  core_period_integrable R D _ g

theorem product_at_one : fourier R Q.dq P.value 1 =
    ∏ p : P.stage.val, D.ell p (P.entries p) := D.product_exact _ _

theorem complex_compact (w : InfinitePlace F)
    (k : KPCplxCharacterHaar.ComplexSU2) (g : Group R) :
    P.value (g * KPGlobalResidualConstruction.complexCompactLift F R.A.zeta12
      R.A.primitive_zeta12 w k) = P.value g := by
  have hw : Sum.inl w ∈ P.stage.val := by
    rw [P.stage_exact]
    exact (D.bad_exact _).mpr (Or.inl ⟨w, rfl⟩)
  exact tensorFunction_spherical_compact R D P.stage P.entries w hw (P.spherical w hw) k g

theorem diagonal_near_pointwise (y : R.A.G)
    (hy : ∀ q : R.A.Sf, y.2 q ∈ P.neighborhood q) (g : Group R) :
    P.value (g * diagonal R y) = P.value (g * diagonal R (y.1, 1)) := by
  rw [diagonal_arch_finite, ← mul_assoc]
  exact P.finite_fixed y.2 hy Finset.univ.toList _

theorem diagonal_near_period (y : R.A.G)
    (hy : ∀ q : R.A.Sf, y.2 q ∈ P.neighborhood q) :
    Integrable (fun q => P.value
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) * diagonal R y) *
        star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq ∧
    Integrable (fun q => P.value
      (KPGlobalTorusFunctionData.N F R.A.zeta12 R.A.primitive_zeta12 (Quotient.out q) *
        diagonal R (y.1, 1)) * star (adelicTraceQuotientCharacter F q : ℂ)) Q.dq ∧
    fourier R Q.dq P.value (diagonal R y) = fourier R Q.dq P.value (diagonal R (y.1, 1)) := by
  refine ⟨P.period_integrable _, P.period_integrable _, ?_⟩
  unfold MomentSources.fourier
  apply integral_congr_ae
  filter_upwards [] with q
  rw [P.diagonal_near_pointwise y hy]

end PreparedSphericalTensor

end DedekindZetaZeroFree.RootDerivatives

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.SphericalTensor.SmoothGlobalization
section








noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory RootDerivatives
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def sphericalHCSpan (R : PrincipalMellin.ActualRecipe S η) (f : Functions R) :
    Submodule ℂ (Functions R) :=
  Submodule.span ℂ {h | ∃ (a : Group R)
    (word : List (Fin (KPContActualSphericalRightFieldIdentification.groupDimension F))),
    h = KPLiteralRaw.rightAction F R.A.zeta12 R.A.primitive_zeta12 a
      (KPContActualSphericalRightFieldIdentification.actualRightWord
        F R.A.zeta12 R.A.primitive_zeta12 word f)}

structure SphericalTransportData (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N) where
  tensor : PreparedSphericalTensor R A.factorization
  localForm : ∀ w : InfinitePlace F,
    KPCplxActualImage.Theta KPReferenceChange.StandardComplexImage.frequency →L[ℂ] ℂ
  restriction : ∀ w z, localForm w (coreInStandardImage z) = A.factorization.ell (Sum.inl w) z
  whittaker : ∀ w, localForm w ∈ localWhittakerSpace _
    (KPCplxActualImage.Theta KPReferenceChange.StandardComplexImage.frequency)
    (KPActualReflectionData.StandardLocalSource.complexRootAction R.A w)
    (KPActualReflectionData.StandardLocalSource.complexRawPsi w).toAddChar.toMonoidHom
  seed_nonzero : ∀ w, localForm w sphericalSeed ≠ 0
  period_nonzero : fourier R A.sources.dq tensor.value 1 ≠ 0
  source_detected : ∃ v, (A.sources.flat v).val 0 ≠ 0 ∧ A.realization.theta v ≠ 0 ∧
    fourier R A.sources.dq (A.realization.theta v) 1 ≠ 0
  arch_product : ∀ y : R.A.G,
    fourier R A.sources.dq tensor.value (diagonal R (y.1, 1)) =
      ∏ w : InfinitePlace F, localForm w
        (KPReferenceChange.StandardComplexImage.action R.A w
          (KPPGLLocalCover.A F R.A.zeta12 R.A.primitive_zeta12 (Sum.inl w) (y.1 w)) sphericalSeed)
  core_generated : ∀ x, A.factorization.coreMap x ∈ sphericalHCSpan R tensor.value

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.SphericalTensor.SingleSlotNormalization
section






noncomputable section
open scoped Classical NumberField
namespace DedekindZetaZeroFree.ThetaExpansion
open MomentSources NumberField MeasureTheory RootDerivatives
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

structure NormalizedSphericalTensor (R : PrincipalMellin.ActualRecipe S η)
    {N : TraceHaarTransport R} (A : JointExteriorCoefficientSources R N) (D : SphericalTransportData R A) where
  scalar : ℂ
  scalar_nonzero : scalar ≠ 0
  slot_mem : Sum.inr A.factorization.scalarSlot.val ∈ D.tensor.stage.val
  entries : ∀ p : D.tensor.stage.val, actualLocal R A.factorization.finiteData p
  entries_exact : entries = Function.update D.tensor.entries
    ⟨Sum.inr A.factorization.scalarSlot.val, slot_mem⟩
    (scalar • D.tensor.entries ⟨Sum.inr A.factorization.scalarSlot.val, slot_mem⟩)
  realization_exact : tensorFunction R A.factorization D.tensor.stage entries = scalar • D.tensor.value
  realization_nonzero : tensorFunction R A.factorization D.tensor.stage entries ≠ 0
  period_nonzero : fourier R A.sources.dq (tensorFunction R A.factorization D.tensor.stage entries) 1 ≠ 0
  spherical_near : ∀ y : R.A.G, (∀ p, y.2 p ∈ D.tensor.neighborhood p) →
    fourier R A.sources.dq (tensorFunction R A.factorization D.tensor.stage entries) (diagonal R y) =
      firstRootSphericalProduct R y

theorem normalizedSphericalTensor_nonempty
    (R : PrincipalMellin.ActualRecipe S η) {N : TraceHaarTransport R}
    (A : JointExteriorCoefficientSources R N) (D : SphericalTransportData R A) :
    Nonempty (NormalizedSphericalTensor R A D) := by
  have hn (w : InfinitePlace F) : D.localForm w ≠ 0 := by
    intro hz
    exact D.seed_nonzero w (by rw [hz]; rfl)
  choose t ht he using fun w => sphericalSeed_completion_normalization R.A w
    (D.localForm w) (D.whittaker w) (hn w)
  let c : ℂ := ∏ w : InfinitePlace F, t w
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun w _ => ht w)
  have hslot : Sum.inr A.factorization.scalarSlot.val ∈ D.tensor.stage.val := by
    rw [D.tensor.stage_exact]
    exact (A.factorization.bad_exact _).mpr
      (Or.inr ⟨_, rfl, A.factorization.scalarSlot.property⟩)
  let p : D.tensor.stage.val := ⟨Sum.inr A.factorization.scalarSlot.val, hslot⟩
  let x := Function.update D.tensor.entries p (c • D.tensor.entries p)
  have hx : tensorFunction R A.factorization D.tensor.stage x = c • D.tensor.value :=
    tensorFunction_update_smul R A.factorization D.tensor.stage D.tensor.entries p c
  have hper (g : Group R) : fourier R A.sources.dq (c • D.tensor.value) g =
      c * fourier R A.sources.dq D.tensor.value g := by
    unfold MomentSources.fourier
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul _ _
  refine ⟨⟨c, hc, hslot, x, rfl, hx, ?_, ?_, ?_⟩⟩
  · rw [hx]
    exact smul_ne_zero hc D.tensor.nonzero
  · rw [hx, hper]
    exact mul_ne_zero hc D.period_nonzero
  · intro y hy
    rw [hx, hper, (D.tensor.diagonal_near_period y hy).2.2, D.arch_product y]
    unfold c firstRootSphericalProduct
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun w _ => he w (y.1 w))

end DedekindZetaZeroFree.ThetaExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.SphericalChamberReduction
section






noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.FourierContinuation.CurrentSphericalReduction
open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPLocalGoodSphericalImage KPRankOneTameSphericalFactor KPRankOneShellContinuation
open KPLocalExceptionalConstruction KPLocalTameIntertwiningBlock KPRankOneShellRepair
open _root_.DedekindZetaZeroFree.KPLocalTameIntertwiningBlock renaming compact_extension_one → compact_extension_one
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
variable (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
theorem actual_spherical_chamber
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (hu : UnramifiedCompactInducingData S.borel P S.iwasawa)
    (hW : (compactTorus S.borel S.iwasawa).map S.borel.weyl.toMulEquiv.toMonoidHom = compactTorus S.borel S.iwasawa)
    (φp : compactPicture S.borel P S.iwasawa .plus) (φm : compactPicture S.borel P S.iwasawa .minus)
    (hp : IsSphericalVector (LocalField F q) S.borel P S.iwasawa .plus φp)
    (hm : IsSphericalVector (LocalField F q) S.borel P S.iwasawa .minus φm)
    (hscalar : ∀ s : ℂ, convergenceHalfPlane .plus s →
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ .plus s φp 1 1 = forwardFactor (LocalField F q) μ s) :
    ∀ s : ℂ, convergenceHalfPlane .plus s → ∀ (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q),
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ .plus s φp g h = forwardFactor (LocalField F q) μ s *
        ((compactTrivialization S.borel P S.iwasawa .minus (-s) φm).val g).val h := by
  intro s hs g h
  let B := actualCanonicalContinued F q ζ hζ S P μ hμ .plus s
  let vp : compactLevel S.borel P S.iwasawa .plus S.iwasawa.compact :=
    ⟨φp, spherical_vector_mem_level (LocalField F q) S.borel P S.iwasawa .plus φp hp⟩
  have hlevel : B φp ∈ compactLevel S.borel P S.iwasawa .minus S.iwasawa.compact := by
    rw [show B φp = _ from actualCanonicalContinued_eq_level F q ζ hζ S P μ hμ .plus s S.iwasawa.compact le_rfl vp]
    exact (continuedLevel (LocalField F q) S.borel P S.iwasawa S.iwasawa.compact .plus
      (actualCanonicalLevelNumerator F ζ hζ q S P S.iwasawa.compact le_rfl μ hμ .plus) s vp).property
  have hf := minus_compact_level_formula (LocalField F q) S.borel P S.iwasawa hu hW φm (B φp) hm hlevel
  have he := actualCanonicalContinued_chamber F q ζ hζ S P μ hμ .plus s hs φp 1 1
  simp only [transportToSections, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at he
  have hv := congrArg (fun v : InducedModule P => v.val 1)
    (compact_extension_one (LocalField F q) S.borel P S.iwasawa .minus (-s) (B φp))
  change ((compactTrivialization S.borel P S.iwasawa .minus (-s) (B φp)).val 1).val 1 = _ at he
  erw [hv, hscalar s hs] at he
  rw [he] at hf
  rw [← actualCanonicalContinued_chamber F q ζ hζ S P μ hμ .plus s hs φp g h]
  simp only [transportToSections, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change ((compactTrivialization S.borel P S.iwasawa .minus (-s) (B φp)).val g).val h = _
  rw [hf, map_smul]
  rfl
end DedekindZetaZeroFree.FourierContinuation.CurrentSphericalReduction

end

end
