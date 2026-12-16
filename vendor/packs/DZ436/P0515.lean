-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactConjugationInvariance
section






noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.CompactHaar
open MeasureTheory Set Filter Topology
open scoped NNReal

private theorem continuous_translated_integral
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (f : G → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (fun g => ∫ x, f (x * g) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro g
  obtain ⟨s, hsc, hsn⟩ := exists_compact_mem_nhds g
  let t : Set G := (fun p : G × G => p.1 * p.2⁻¹) '' (tsupport f ×ˢ s)
  have htc : IsCompact t := (hfc.prod hsc).image (by fun_prop)
  have hc : ContinuousOn (fun p : G × G => f (p.2 * p.1)) (s ×ˢ univ) :=
    (hf.comp (by fun_prop)).continuousOn
  have hz : ∀ p x, p ∈ s → x ∉ t → f (x * p) = 0 := by
    intro p x hp hx
    by_contra hh
    apply hx
    refine ⟨(x * p, p), ⟨subset_tsupport _ hh, hp⟩, ?_⟩
    simp
  exact (continuousOn_integral_of_compact_support htc hc hz).continuousAt hsn

theorem continuous_modularCharacter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Continuous (Measure.modularCharacter (G := G)) := by
  borelize G
  let μ : Measure G := Measure.haar
  obtain ⟨⟨f, hf⟩, hfc, hfn, hf1⟩ :
      ∃ f : C(G, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 :=
    exists_continuous_nonneg_pos 1
  have hi : (∫ x, f x ∂μ) ≠ 0 := ne_of_gt
    (hf.integral_pos_of_hasCompactSupport_nonneg_nonzero hfc hfn hf1)
  have he (g : G) : (Measure.modularCharacter g : ℝ) =
      (∫ x, f (x * g) ∂μ) / ∫ x, f x ∂μ := by
    change (Measure.modularCharacterFun g : ℝ) = _
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ g,
      Measure.haarScalarFactor_eq_integral_div _ _ hf hfc hi,
      integral_map (continuous_mul_const g).aemeasurable hf.aestronglyMeasurable]
  apply NNReal.isEmbedding_coe.continuous_iff.mpr
  have heq : (fun g : G => (Measure.modularCharacter g : ℝ)) =
      (fun g => (∫ x, f (x * g) ∂μ) / ∫ x, f x ∂μ) := funext he
  change Continuous (fun g : G => (Measure.modularCharacter g : ℝ))
  rw [heq]
  exact (continuous_translated_integral μ f hf hfc).div_const _

theorem compact_character_eq_one
    {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    (χ : K →* ℝ≥0) (hχ : Continuous χ) (k : K) : χ k = 1 := by
  have hb : BddAbove (Set.range χ) :=
    (isCompact_range hχ).bddAbove
  obtain ⟨M, hM⟩ := hb
  have hle (a : K) : χ a ≤ 1 := by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (lt_of_not_ge h)
    have hp : χ a ^ n ≤ M := by
      rw [← map_pow]
      exact hM (Set.mem_range_self _)
    exact (not_lt_of_ge hp) hn
  have hp : χ k * χ k⁻¹ = 1 := by rw [← map_mul]; simp
  have hlow : 1 ≤ χ k := by
    calc
      1 = χ k * χ k⁻¹ := hp.symm
      _ ≤ χ k * 1 := by gcongr; exact hle k⁻¹
      _ = χ k := mul_one _
  exact le_antisymm (hle k) hlow

theorem map_mul_right_compact
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Group K] [TopologicalSpace K] [CompactSpace K]
    (π : K →* G) (hπ : Continuous π)
    (μ : Measure G) [μ.IsHaarMeasure] [Measure.InnerRegular μ] (k : K) :
    Measure.map (fun a : G => a * π k) μ = μ := by
  have he := compact_character_eq_one ((Measure.modularCharacter (G := G)).comp π)
    (continuous_modularCharacter.comp hπ) k
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
  change Measure.modularCharacter (π k) • μ = μ
  rw [show Measure.modularCharacter (π k) = 1 from he, one_smul]

theorem map_conjugation_compact
    {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [Group K] [TopologicalSpace K] [CompactSpace K]
    (π : K →* G) (hπ : Continuous π)
    (μ : Measure G) [μ.IsHaarMeasure] [Measure.InnerRegular μ] (k : K) :
    Measure.map (fun a : G => (π k)⁻¹ * a * π k) μ = μ := by
  have hc : (fun a : G => (π k)⁻¹ * a * π k) =
      (fun a : G => a * π k) ∘ (fun a : G => (π k)⁻¹ * a) := rfl
  rw [hc, ← Measure.map_map (continuous_mul_const _).measurable
    (continuous_const_mul _).measurable, map_mul_left_eq_self,
    map_mul_right_compact π hπ μ k]

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.CompactHaar

namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel
open MeasureTheory Set

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactAverages.ConjugationAndSupport
section






section

noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.CompactModular
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped NNReal Topology

private theorem continuous_modular_character
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Continuous (Measure.modularCharacter (G := G)) := by
  borelize G
  let μ : Measure G := Measure.haar
  obtain ⟨f, hf, hn, hp⟩ :
      ∃ f : C(G, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 :=
    exists_continuous_nonneg_pos 1
  have hI : (∫ x, f x ∂μ) ≠ 0 :=
    ne_of_gt (f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hf hn hp)
  have hc : Continuous (fun g : G => ∫ x, f (x * g) ∂μ) := by
    have h := continuous_integral_apply_inv_mul (μ := μ.inv) f.continuous hf
    have he (g : G) : (∫ y, f (y⁻¹ * g) ∂μ.inv) = ∫ x, f (x * g) ∂μ := by
      change (∫ y, f (y⁻¹ * g) ∂Measure.map Inv.inv μ) = _
      have hm : AEStronglyMeasurable (fun y : G => f (y⁻¹ * g)) (Measure.map Inv.inv μ) :=
        (f.continuous.comp (continuous_inv.mul continuous_const)).aestronglyMeasurable
      simpa only [inv_inv] using integral_map (μ := μ) measurable_inv.aemeasurable hm
    simpa only [he] using h
  have he : (fun g : G => (Measure.modularCharacter g : ℝ)) =
      (fun g : G => (∫ x, f (x * g) ∂μ) / ∫ x, f x ∂μ) := by
    funext g
    change (Measure.modularCharacterFun g : ℝ) = _
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ g,
      Measure.haarScalarFactor_eq_integral_div _ _ f.continuous hf hI,
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  apply NNReal.isEmbedding_coe.continuous_iff.2
  change Continuous (fun g : G => (Measure.modularCharacter g : ℝ))
  rw [he]
  exact hc.div_const _

private theorem compact_character_eq_one
    {K : Type*} [TopologicalSpace K] [Group K] [CompactSpace K]
    (χ : K →* ℝ≥0) (hχ : Continuous χ) (hp : ∀ k, 0 < χ k) (k : K) : χ k = 1 := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty)
    hχ.continuousOn
  have hle (j : K) : χ j ≤ 1 := by
    have hh : χ x * χ j ≤ χ x * 1 := by
      have hm : χ (x * j) ≤ χ x := hx (Set.mem_univ (x * j))
      simpa only [map_mul, mul_one] using hm
    exact (mul_le_mul_iff_right₀ (hp x)).mp hh
  apply le_antisymm (hle k)
  have hh := mul_le_mul_left (hle k⁻¹) (χ k)
  simpa only [← map_mul, inv_mul_cancel, map_one, one_mul] using hh

theorem modular_character_compact_image
    {G K : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    [TopologicalSpace K] [Group K] [CompactSpace K]
    (π : K →* G) (hπ : Continuous π) (k : K) :
    Measure.modularCharacter (π k) = 1 := by
  exact compact_character_eq_one ((Measure.modularCharacter).comp π)
    (continuous_modular_character.comp hπ) (fun j => Measure.modularCharacterFun_pos (π j)) k

theorem map_compact_conjugation
    {G K : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace K] [Group K] [CompactSpace K]
    (π : K →* G) (hπ : Continuous π)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular] (k : K) :
    Measure.map (fun a : G => (π k)⁻¹ * a * π k) μ = μ := by
  have h : Measure.modularCharacterFun (π k) = 1 :=
    modular_character_compact_image π hπ k
  rw [show (fun a : G => (π k)⁻¹ * a * π k) =
    (fun a : G => a * π k) ∘ (fun a : G => (π k)⁻¹ * a) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self,
    Measure.map_right_mul_eq_modularCharacterFun_smul, h, one_smul]

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.CompactModular

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.AverageBasic
open MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Topology Pointwise

variable {G K : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace K] [Group K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]

def average (π : K →* G) (ν : Measure K) (f : G → ℝ) (a : G) : ℝ :=
  ∫ k, f ((π k)⁻¹ * a * π k) ∂ν

theorem continuous_integrand (π : K →* G) (hπ : Continuous π)
    (f : G → ℝ) (hf : Continuous f) :
    Continuous (fun p : G × K => f ((π p.2)⁻¹ * p.1 * π p.2)) :=
  hf.comp (((hπ.comp continuous_snd).inv.mul continuous_fst).mul
    (hπ.comp continuous_snd))

theorem continuous_average (π : K →* G) (hπ : Continuous π)
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν]
    (f : G → ℝ) (hf : Continuous f) : Continuous (average π ν f) := by
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := univ) isCompact_univ
  · exact (continuous_integrand π hπ f hf).continuousOn
  · intro p x _ hx
    exact False.elim (hx (mem_univ x))

theorem average_nonneg (π : K →* G) (ν : Measure K)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (a : G) : 0 ≤ average π ν f a :=
  integral_nonneg (fun _ => hf _)

theorem tsupport_average_subset (π : K →* G) (hπ : Continuous π)
    (ν : Measure K) (f : G → ℝ) (hf : HasCompactSupport f) :
    tsupport (average π ν f) ⊆
      (fun p : K × G => π p.1 * p.2 * (π p.1)⁻¹) '' (univ ×ˢ tsupport f) := by
  have hc : IsCompact ((fun p : K × G => π p.1 * p.2 * (π p.1)⁻¹) ''
      (univ ×ˢ tsupport f)) :=
    (isCompact_univ.prod hf).image
      (((hπ.comp continuous_fst).mul continuous_snd).mul (hπ.comp continuous_fst).inv)
  apply closure_minimal _ hc.isClosed
  intro a ha
  by_contra hmem
  have hz (k : K) : f ((π k)⁻¹ * a * π k) = 0 := by
    by_contra hn
    apply hmem
    refine ⟨(k, (π k)⁻¹ * a * π k), ⟨mem_univ _, subset_tsupport f hn⟩, ?_⟩
    dsimp
    group
  exact ha (by simp only [average, hz, integral_zero])

theorem compact_support_average (π : K →* G) (hπ : Continuous π)
    (ν : Measure K) (f : G → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (average π ν f) := by
  have hc : IsCompact ((fun p : K × G => π p.1 * p.2 * (π p.1)⁻¹) ''
      (univ ×ˢ tsupport f)) :=
    (isCompact_univ.prod hf).image
      (((hπ.comp continuous_fst).mul continuous_snd).mul (hπ.comp continuous_fst).inv)
  exact hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_average_subset π hπ ν f hf)

theorem compact_support_integrand (π : K →* G) (hπ : Continuous π)
    (f : G → ℝ) (hf : HasCompactSupport f) :
    HasCompactSupport (fun p : G × K => f ((π p.2)⁻¹ * p.1 * π p.2)) := by
  let S := (fun p : K × G => π p.1 * p.2 * (π p.1)⁻¹) '' (univ ×ˢ tsupport f)
  have hc : IsCompact S :=
    (isCompact_univ.prod hf).image
      (((hπ.comp continuous_fst).mul continuous_snd).mul (hπ.comp continuous_fst).inv)
  apply (hc.prod isCompact_univ).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (hc.isClosed.prod isClosed_univ)
  intro p hp
  refine ⟨?_, mem_univ _⟩
  refine ⟨(p.2, (π p.2)⁻¹ * p.1 * π p.2), ⟨mem_univ _, subset_tsupport f hp⟩, ?_⟩
  dsimp
  group

theorem integral_average [LocallyCompactSpace G]
    (π : K →* G) (hπ : Continuous π)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegular]
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] [IsProbabilityMeasure ν]
    (f : G → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ a, average π ν f a ∂μ) = ∫ a, f a ∂μ := by
  unfold average
  have hs := integral_integral_swap_of_hasCompactSupport
    (f := fun a : G => fun k : K => f ((π k)⁻¹ * a * π k)) (μ := μ) (ν := ν)
    (continuous_integrand π hπ f hf) (compact_support_integrand π hπ f hfc)
  rw [hs]
  have he (k : K) : (∫ a, f ((π k)⁻¹ * a * π k) ∂μ) = ∫ a, f a ∂μ := by
    have hm : Measurable (fun a : G => (π k)⁻¹ * a * π k) :=
      (continuous_const.mul continuous_id |>.mul continuous_const).measurable
    have hi := integral_map (μ := μ) hm.aemeasurable hf.aestronglyMeasurable
    rw [CompactModular.map_compact_conjugation π hπ μ k] at hi
    exact hi.symm
  simp [he]

theorem uniform_conjugation_neighborhood (π : K →* G) (hπ : Continuous π)
    (O : Set G) (hO : O ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ k : K, ∀ a ∈ V, π k * a * (π k)⁻¹ ∈ O := by
  have hc : Continuous (fun p : G × K => π p.2 * p.1 * (π p.2)⁻¹) :=
    ((hπ.comp continuous_snd).mul continuous_fst).mul (hπ.comp continuous_snd).inv
  have hu : ∀ᶠ a in 𝓝 (1 : G), ∀ k ∈ (univ : Set K), π k * a * (π k)⁻¹ ∈ O := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    have ho : O ∈ 𝓝 (π k * (1 : G) * (π k)⁻¹) := by simpa using hO
    exact hc.continuousAt.eventually_mem ho
  refine ⟨{a | ∀ k ∈ (univ : Set K), π k * a * (π k)⁻¹ ∈ O}, hu, ?_⟩
  intro k a ha
  exact ha k (mem_univ k)

theorem average_support_shrinks (π : K →* G) (hπ : Continuous π)
    (ν : Measure K) (f : ℕ → G → ℝ) (hf : ∀ m, HasCompactSupport (f m))
    (hs : ∀ O ∈ 𝓝 (1 : G), ∀ᶠ m in atTop, tsupport (f m) ⊆ O) :
    ∀ O ∈ 𝓝 (1 : G), ∀ᶠ m in atTop, tsupport (average π ν (f m)) ⊆ O := by
  intro O hO
  obtain ⟨V, hV, hu⟩ := uniform_conjugation_neighborhood π hπ O hO
  filter_upwards [hs V hV] with m hm
  intro a ha
  obtain ⟨⟨k, x⟩, ⟨_, hx⟩, rfl⟩ := tsupport_average_subset π hπ ν (f m) (hf m) ha
  exact hu k x (hm hx)

end DedekindZetaZeroFree.KPSpatialSmoothing.ArchKernel.AverageBasic

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PowerEnvelopes.Definitions
section






namespace DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets
noncomputable section

def finitePowerMajorant (M r : ℝ) : ℝ :=
  if r ≤ M then Real.rpow r (1 / 4 : ℝ) else 0

def archPowerMajorant (B r : ℝ) : ℝ :=
  min (Real.rpow r (1 / 4 : ℝ)) (Real.rpow r (-B))

theorem finitePowerMajorant_nonneg (M r : ℝ) (hr : 0 ≤ r) :
    0 ≤ finitePowerMajorant M r := by
  unfold finitePowerMajorant
  split_ifs
  · exact Real.rpow_nonneg hr _
  · exact le_refl 0

theorem archPowerMajorant_nonneg (B r : ℝ) (hr : 0 ≤ r) :
    0 ≤ archPowerMajorant B r := by
  exact le_min (Real.rpow_nonneg hr _) (Real.rpow_nonneg hr _)

end
end DedekindZetaZeroFree.ThetaRawSheetEnvelope.WeightedWhittakerSheets

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.GroupCharts.AEL2TubeTransfer
section








noncomputable section
open MeasureTheory
open scoped ENNReal
namespace DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

theorem exists_full_tube_l2_transfer_constant_ae {E V X : Type*}
    [MeasurableSpace E] [MeasurableSpace V] [MeasurableSpace X]
    (μ : Measure E) (ν : Measure V) (m : Measure X) [SFinite μ] [IsFiniteMeasure ν]
    (tube : E × V → X) (htube : AEMeasurable tube (μ.prod ν))
    {a : ℝ≥0∞} (ha : a ≠ ∞) (hdom : Measure.map tube (μ.prod ν) ≤ a • m)
    (hν : ν Set.univ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → ℂ), MemLp f 2 m →
      ∀ (g : E → ℂ), (f ∘ tube =ᵐ[μ.prod ν] fun p => g p.1) →
        MemLp g 2 μ ∧ lpNorm g 2 μ ≤ C * lpNorm f 2 m := by
  let w := ν Set.univ
  let b := (w⁻¹ * a) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hwT : w ≠ ∞ := measure_ne_top _ _
  have hw : w ≠ 0 := hν
  have hb : b ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hν) ha)
  refine ⟨b.toReal + 1, by positivity, ?_⟩
  intro f hf g hinv
  have hfm := hf.of_measure_le_smul ha hdom
  have hfp := (hfm.comp_of_map htube).ae_eq hinv
  have hν' : ν ≠ 0 := by intro h; exact hν (by simp [h])
  have hga := hfp.aestronglyMeasurable.of_comp_fst hν'
  have hgm : MemLp g 2 (w • μ) := by
    rw [← Measure.map_fst_prod]
    apply (memLp_map_measure_iff (by
      simpa only [Measure.map_fst_prod] using hga.smul_measure w)
      measurable_fst.aemeasurable).mpr
    exact hfp
  have hg : MemLp g 2 μ := by
    have hh := hgm.smul_measure (c := w⁻¹) (ENNReal.inv_ne_top.mpr hν)
    simpa only [smul_smul, ENNReal.inv_mul_cancel hw hwT, one_smul] using hh
  refine ⟨hg, ?_⟩
  have hmap : eLpNorm f 2 (Measure.map tube (μ.prod ν)) =
      eLpNorm (fun p : E × V => g p.1) 2 (μ.prod ν) :=
    (eLpNorm_map_measure hfm.aestronglyMeasurable htube).trans (eLpNorm_congr_ae hinv)
  have hfst : eLpNorm (fun p : E × V => g p.1) 2 (μ.prod ν) = eLpNorm g 2 (w • μ) := by
    have ham : AEStronglyMeasurable g (Measure.map Prod.fst (μ.prod ν)) := by
      simpa only [Measure.map_fst_prod] using hga.smul_measure w
    exact (eLpNorm_map_measure ham measurable_fst.aemeasurable).symm.trans
      (by rw [Measure.map_fst_prod])
  have hscale : μ = w⁻¹ • (w • μ) := by
    rw [smul_smul, ENNReal.inv_mul_cancel hw hwT, one_smul]
  have he : eLpNorm g 2 μ ≤ b * eLpNorm f 2 m := by
    calc
      eLpNorm g 2 μ = w⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm g 2 (w • μ) := by
        conv_lhs => rw [hscale]
        rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
        rfl
      _ ≤ w⁻¹ ^ (1 / (2 : ℝ≥0∞)).toReal *
          (a ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 m) := by
        apply mul_le_mul_right
        rw [← hfst, ← hmap]
        exact eLpNorm_le_of_measure_le_smul hdom
      _ = b * eLpNorm f 2 m := by rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hb hf.eLpNorm_ne_top) he
  calc
    lpNorm g 2 μ ≤ b.toReal * lpNorm f 2 m := by simpa only [lpNorm, ENNReal.toReal_mul] using ht
    _ ≤ (b.toReal + 1) * lpNorm f 2 m := mul_le_mul_of_nonneg_right (by linarith) lpNorm_nonneg

end DedekindZetaZeroFree.KPGroupChartFullTubeHaarL2

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactMeromorphicAverages
section








noncomputable section
open scoped Topology
open MeasureTheory Filter
namespace DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

def averageCLM {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    C(X, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

theorem averageCLM_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (v : C(X, ℂ)) : averageCLM μ v = ∫ x, v x ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ v) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ v)

end DedekindZetaZeroFree.CompactPeriodAnalyticity.UpperPeriodContinuation

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.FiniteCharacterBessel
section






namespace DedekindZetaZeroFree

open scoped Classical ComplexConjugate
open RCLike

theorem detector_finite_character_bessel
    (G : Type*) [CommGroup G] [Fintype G]
    (J : Type*) [Fintype J]
    (χ : J → (G →* ℂˣ)) (hχ : Function.Injective χ)
    (A : G → ℂ) :
    (∑ j : J, ‖∑ g : G, star ((χ j g : ℂˣ) : ℂ) * A g‖ ^ 2) ≤
      (Fintype.card G : ℝ) * ∑ g : G, ‖A g‖ ^ 2 := by
  classical
  let ψ : J → AddChar (Additive G) ℂ := fun j =>
    { toFun := fun g => (χ j g.toMul : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intros; simp }
  have hψ : Function.Injective ψ := by
    intro i j h
    apply hχ
    ext g
    exact congrArg (fun f : AddChar (Additive G) ℂ => f (Additive.ofMul g)) h
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have ho (i j : J) :
      (∑ g : G, star (χ i g : ℂ) * (χ j g : ℂ)) =
        (Fintype.card G : ℂ) * if i = j then 1 else 0 := by
    have h := AddChar.wInner_cWeight_eq_boole (ψ i) (ψ j)
    simp only [wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card,
      RCLike.inner_apply, starRingEnd_apply, Fintype.card_additive] at h
    simp only [hψ.eq_iff] at h
    have hnC : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    rw [div_eq_iff hnC] at h
    have hs := Fintype.sum_equiv Additive.ofMul
      (fun g : G => star (χ i g : ℂ) * (χ j g : ℂ))
      (fun g : Additive G => (ψ j g) * star (ψ i g)) (by intro g; change star (χ i g : ℂ) * (χ j g : ℂ) = (χ j g : ℂ) * star (χ i g : ℂ); ring)
    rw [← hs] at h
    simpa only [mul_comm] using h
  let n : ℝ := Fintype.card G
  let c : ℝ := (Real.sqrt n)⁻¹
  have hn' : 0 < n := hn
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc2 : c ^ 2 * n = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hn'.le, inv_mul_cancel₀ hn'.ne']
  let v : J → EuclideanSpace ℂ G := fun j =>
    WithLp.toLp 2 (fun g => (c : ℂ) * (χ j g : ℂ))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [v, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply,
      map_mul, Complex.star_def, Complex.conj_ofReal]
    have hh : (∑ g : G, ((c : ℂ) * (χ j g : ℂ)) * ((c : ℂ) * conj (χ i g : ℂ))) =
        (c : ℂ)^2 * ∑ g : G, star (χ i g : ℂ) * (χ j g : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp only [Complex.star_def]
      ring
    rw [hh, ho]
    have hcC : (c : ℂ)^2 * (Fintype.card G : ℂ) = 1 := by
      exact_mod_cast hc2
    rw [← mul_assoc, hcC, one_mul]
  have hb := hv.sum_inner_products_le (WithLp.toLp 2 A)
    (s := Finset.univ)
  have hvA (j : J) : inner ℂ (v j) (WithLp.toLp 2 A) =
      (c : ℂ) * ∑ g : G, star (χ j g : ℂ) * A g := by
    simp only [v, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply,
      map_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simp only [hvA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
    mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp] at hb
  have hb' := mul_le_mul_of_nonneg_left hb hn'.le
  rw [← mul_assoc, mul_comm n, hc2, one_mul] at hb'
  exact hb'

end DedekindZetaZeroFree

end
