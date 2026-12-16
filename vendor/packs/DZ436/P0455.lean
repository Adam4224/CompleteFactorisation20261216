-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0460
public import DZ436.P0372
public import DZ436.P0446
public import DZ436.P0434

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.IntegrableLogPushforwardDensity
section






namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

theorem integrable_log_density_of_radial_section
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (ν : Measure G) [ν.IsMulLeftInvariant] [SFinite ν]
    (L : G → ℝ) (hL : Measurable L)
    (a : ℝ → G) (ha : Measurable a)
    (hLa : ∀ s y, L (a s * y) = s + L y)
    (w : G → ℂ) (hw : Integrable w ν) :
    ∃ q : ℝ → ℂ, Integrable q ∧ ∀ φ : ℝ → ℂ,
      Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
      (∫ y, w y * φ (L y) ∂ν) = ∫ t, q t * φ t := by
  let T : (ℝ × G) ≃ᵐ (ℝ × G) :=
    { toFun := fun p => (p.1, a p.1 * p.2)
      invFun := fun p => (p.1, (a p.1)⁻¹ * p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      measurable_toFun := measurable_fst.prodMk ((ha.comp measurable_fst).mul measurable_snd)
      measurable_invFun := measurable_fst.prodMk ((ha.comp measurable_fst).inv.mul measurable_snd) }
  have hT : MeasurePreserving T (volume.prod ν) (volume.prod ν) := by
    exact (MeasurePreserving.id volume).skew_product
      (g := fun s y => a s * y)
      ((ha.comp measurable_fst).mul measurable_snd)
      (Filter.Eventually.of_forall fun s => (measurePreserving_mul_left ν (a s)).map_eq)
  let U : (ℝ × G) ≃ᵐ (ℝ × G) :=
    { toFun := fun p => (p.1 - L p.2, p.2)
      invFun := fun p => (p.1 + L p.2, p.2)
      left_inv := by intro p; dsimp; congr 1; ring
      right_inv := by intro p; dsimp; congr 1; ring
      measurable_toFun := (measurable_fst.sub (hL.comp measurable_snd)).prodMk measurable_snd
      measurable_invFun := (measurable_fst.add (hL.comp measurable_snd)).prodMk measurable_snd }
  have hU : MeasurePreserving U (volume.prod ν) (volume.prod ν) := by
    have h := (MeasurePreserving.id ν).skew_product
      (measurable_snd.sub (hL.comp measurable_fst))
      (Filter.Eventually.of_forall fun y => (measurePreserving_add_right volume (-L y)).map_eq)
    have hh := (Measure.measurePreserving_swap (μ := ν) (ν := volume)).comp
      (h.comp (Measure.measurePreserving_swap (μ := volume) (ν := ν)))
    change MeasurePreserving (fun p : ℝ × G => (p.1 - L p.2, p.2)) _ _
    simpa only [Function.comp_def, id_eq, sub_eq_add_neg, Prod.swap, Prod.fst, Prod.snd] using hh
  let κ : ℝ → ℂ := (Set.Ioc (0 : ℝ) 1).indicator (fun _ => 1)
  have hκ : Integrable κ := by
    exact (integrableOn_const (by simp : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤)).integrable_indicator measurableSet_Ioc
  have hiκ : (∫ s, κ s) = 1 := by
    simp [κ, integral_indicator measurableSet_Ioc, integral_const, Real.volume_Ioc]
  let K : ℝ × G → ℂ := fun p => κ (p.1 - L p.2) * w (a (p.1 - L p.2) * p.2)
  have hK : Integrable K (volume.prod ν) := by
    exact hU.integrable_comp_of_integrable (hT.integrable_comp_of_integrable (hκ.mul_prod hw))
  refine ⟨fun t => ∫ y, K (t, y) ∂ν, hK.integral_prod_left, ?_⟩
  intro φ hφ hb
  obtain ⟨C, hC⟩ := hb
  have hwφ : Integrable (fun y => w y * φ (L y)) ν :=
    hw.mul_bdd (hφ.measurable.comp hL).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hC _)
  have hf : Integrable (fun p : ℝ × G => κ p.1 * (w p.2 * φ (L p.2)))
      (volume.prod ν) := hκ.mul_prod hwφ
  have hp : (fun p : ℝ × G => κ p.1 * (w p.2 * φ (L p.2))) ∘ T ∘ U =
      fun p => K p * φ p.1 := by
    funext p
    dsimp [Function.comp_def, T, U, K]
    rw [hLa]
    simp only [sub_add_cancel]
    ring
  have hKφ : Integrable (fun p : ℝ × G => K p * φ p.1) (volume.prod ν) := by
    rw [← hp]
    exact hU.integrable_comp_of_integrable (hT.integrable_comp_of_integrable hf)
  have he := (hU.integral_comp U.measurableEmbedding _).trans
    (hT.integral_comp T.measurableEmbedding (fun p : ℝ × G => κ p.1 * (w p.2 * φ (L p.2))))
  change (∫ p, ((fun p : ℝ × G => κ p.1 * (w p.2 * φ (L p.2))) ∘ T ∘ U) p ∂volume.prod ν) = _ at he
  rw [hp, integral_prod _ hKφ] at he
  simp only [integral_mul_const] at he
  rw [integral_prod_mul κ (fun y => w y * φ (L y)), hiκ, one_mul] at he
  exact he.symm
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
 def realInto (F : Type) [Field F] [NumberField F] (v : InfinitePlace F) : ℝ →+* v.Completion :=
  if hv : v.IsReal then (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom
  else (InfinitePlace.Completion.ringEquivComplexOfIsComplex (v.not_isReal_iff_isComplex.mp hv)).symm.toRingHom.comp Complex.ofRealHom
private lemma realInto_norm {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) (x : ℝ) :
    ‖realInto F v x‖ = ‖x‖ := by
  dsimp [realInto]
  split_ifs with hv
  · change ‖(InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm x‖ = |x|
    have hn := (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero
      (map_zero _) ((InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm x)
    simpa only [← InfinitePlace.Completion.ringEquivRealOfIsReal_apply,
      RingEquiv.apply_symm_apply, Real.norm_eq_abs] using hn.symm
  · have hn := (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _) ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (v.not_isReal_iff_isComplex.mp hv)).symm (x : ℂ))
    change ‖(InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (v.not_isReal_iff_isComplex.mp hv)).symm (x : ℂ)‖ = |x|
    rw [← hn, show (InfinitePlace.Completion.extensionEmbedding v)
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (v.not_isReal_iff_isComplex.mp hv)).symm (x : ℂ)) = (x : ℂ) from
          (InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (v.not_isReal_iff_isComplex.mp hv)).apply_symm_apply (x : ℂ)]
    exact Complex.norm_real x
private lemma realInto_continuous {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) :
    Continuous (realInto F v) := by
  dsimp [realInto]
  split_ifs with hv
  · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.continuous
  · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (v.not_isReal_iff_isComplex.mp hv)).symm.continuous.comp Complex.continuous_ofReal
 def radial {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℝ) : (SLocalProduct F S)ˣ where
  val := ((fun v => realInto F v (Real.exp (s / (2 * Fintype.card (InfinitePlace F))))), 1)
  inv := ((fun v => realInto F v (Real.exp (-s / (2 * Fintype.card (InfinitePlace F))))), 1)
  val_inv := by
    apply Prod.ext
    · funext v
      change realInto F v _ * realInto F v _ = 1
      rw [← map_mul, ← Real.exp_add]
      rw [show _ + _ = (0 : ℝ) by ring, Real.exp_zero, map_one]
    · simp
  inv_val := by
    apply Prod.ext
    · funext v
      change realInto F v _ * realInto F v _ = 1
      rw [← map_mul, ← Real.exp_add]
      rw [show _ + _ = (0 : ℝ) by ring, Real.exp_zero, map_one]
    · simp
private lemma radial_continuous {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Continuous (radial S) := by
  apply Units.continuous_iff.mpr
  constructor
  · apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro v
    exact (realInto_continuous v).comp (by fun_prop)
  · apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro v
    exact (realInto_continuous v).comp (by fun_prop)
private lemma modulus_pos {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (y : (SLocalProduct F S)ˣ) :
    0 < ProbeWeight.modulus F S y := by
  apply mul_pos
  · apply Finset.prod_pos
    intro v _
    exact pow_pos (Units.norm_pos (Units.map
      ((Pi.evalMonoidHom (fun v : InfinitePlace F => v.Completion) v).comp
        (MonoidHom.fst _ _)) y)) _
  · apply Finset.prod_pos
    intro v _
    have hz : y.val.2 v ≠ 0 := by
      intro hz
      have he := congrArg (fun x : SLocalProduct F S => x.2 v) y.val_inv
      change y.val.2 v * y.inv.2 v = 1 at he
      rw [hz, zero_mul] at he
      exact zero_ne_one he
    exact norm_pos_iff.mpr hz

theorem modulus_mul
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (y z : (SLocalProduct F S)ˣ) :
    ProbeWeight.modulus F S (y * z) =
      ProbeWeight.modulus F S y * ProbeWeight.modulus F S z := by
  have h1 : (∏ v : InfinitePlace F, ‖((y * z).val).1 v‖ ^ 2) =
      (∏ v, ‖(y.val).1 v‖ ^ 2) * ∏ v, ‖(z.val).1 v‖ ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [Units.val_mul, Prod.fst_mul]
    have h : ((y.val).1 * (z.val).1) v = (y.val).1 v * (z.val).1 v := Pi.mul_apply ..
    rw [h, norm_mul, mul_pow]
  have h2 : (∏ v : ↥S, ‖((y * z).val).2 v‖) =
      (∏ v, ‖(y.val).2 v‖) * ∏ v, ‖(z.val).2 v‖ := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    rw [Units.val_mul, Prod.snd_mul]
    have h : ((y.val).2 * (z.val).2) v = (y.val).2 v * (z.val).2 v := Pi.mul_apply ..
    rw [h, norm_mul]
  rw [ProbeWeight.modulus, ProbeWeight.modulus, ProbeWeight.modulus, h1, h2]
  ring

private lemma radial_modulus {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (s : ℝ) :
    ProbeWeight.modulus F S (radial S s) = Real.exp s := by
  have hn : (Fintype.card (InfinitePlace F) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [ProbeWeight.modulus, radial, realInto_norm, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Pi.one_apply, norm_one, Finset.prod_const_one, mul_one]
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp
 def prodUnitsD (M N : Type*) [Monoid M] [Monoid N]
    [TopologicalSpace M] [TopologicalSpace N] : (M × N)ˣ ≃ₜ* Mˣ × Nˣ where
  __ := MulEquiv.prodUnits
  continuous_toFun := Homeomorph.prodUnits.continuous
  continuous_invFun := Homeomorph.prodUnits.symm.continuous
 def prodCongrD {M N P Q : Type*} [Monoid M] [Monoid N] [Monoid P] [Monoid Q]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    (e : M ≃ₜ* N) (f : P ≃ₜ* Q) : M × P ≃ₜ* N × Q where
  __ := e.toMulEquiv.prodCongr f.toMulEquiv
  continuous_toFun := e.continuous.prodMap f.continuous
  continuous_invFun := e.symm.continuous.prodMap f.symm.continuous
private lemma units_embedding {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Topology.IsEmbedding (Units.val : (SLocalProduct F S)ˣ → SLocalProduct F S) := by
  let e0 := (prodUnitsD (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)).trans
    (prodCongrD ContinuousMulEquiv.piUnits ContinuousMulEquiv.piUnits)
  have hi := ((Topology.IsEmbedding.piMap (fun v : InfinitePlace F =>
    (Units.isEmbedding_val₀ (G₀ := v.Completion)))).prodMap
    (Topology.IsEmbedding.piMap (fun v : S =>
      (Units.isEmbedding_val₀ (G₀ := v.val.adicCompletion F)))))
  exact hi.comp e0.toHomeomorph.isEmbedding

theorem schwartzTensor_integrable_log_pushforward_density
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ q : ℝ → ℂ, Integrable q ∧
      ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
        (∫ y : (SLocalProduct F S)ˣ,
          (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
            φ (Real.log (ProbeWeight.modulus F S y)) ∂ν) =
          ∫ t : ℝ, q t * φ t := by
  letI : MeasurableSpace (SLocalProduct F S) := borel _
  letI : BorelSpace (SLocalProduct F S) := ⟨rfl⟩
  letI : BorelSpace (SLocalProduct F S)ˣ := ⟨by
    change MeasurableSpace.comap Units.val (borel (SLocalProduct F S)) = borel _
    rw [(units_embedding S).isInducing.eq_induced, borel_comap]⟩
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : S) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : S) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI (v : InfinitePlace F) : SecondCountableTopology v.Completion := by
    by_cases hv : v.IsReal
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).toHomeomorph.secondCountableTopology
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (v.not_isReal_iff_isComplex.mp hv)).toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (InfiniteAdeleRing F) :=
    inferInstanceAs (SecondCountableTopology ((v : InfinitePlace F) → v.Completion))
  letI : SecondCountableTopology (SLocalProduct F S)ˣ := (units_embedding S).secondCountableTopology
  letI := hν
  letI : SFinite ν := inferInstance
  have hnorm : Continuous (fun x : SLocalProduct F S =>
      (∏ v : InfinitePlace F, ‖x.1 v‖ ^ (2 : ℕ)) * ∏ v : S, ‖x.2 v‖) := by
    fun_prop
  have hm : Measurable (ProbeWeight.modulus F S) := hnorm.measurable.comp Units.continuous_val.measurable
  have hrad : Measurable (radial S) := (radial_continuous S).measurable
  have hshift (s : ℝ) (y : (SLocalProduct F S)ˣ) :
      Real.log (ProbeWeight.modulus F S (radial S s * y)) =
        s + Real.log (ProbeWeight.modulus F S y) := by
    rw [modulus_mul, radial_modulus, Real.log_mul (Real.exp_ne_zero _) (modulus_pos S y).ne', Real.log_exp]
  have hw : Integrable (fun y : (SLocalProduct F S)ˣ =>
      h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) ν := by
    obtain ⟨c, gReal, gComplex, gFinite, hFinite, htensor⟩ := hh
    apply ProbeSheetGlobalIntegrability.tensor_units_mellin_integrable F S h c
      (fun v => (gReal v : ℝ → ℂ)) (fun v => (gComplex v : ℂ → ℂ))
      gFinite htensor (σ : ℂ) _ _ _ ν hν
    · intro v νv hνv
      letI := hνv
      exact ProbeSheetGlobalIntegrability.schwartz_realUnitsMellin_integrable
        (gReal v) νv (σ : ℂ) hσ
    · intro v νv hνv
      letI := hνv
      exact ProbeSheetFourierMellinBounds.schwartz_complexUnitsMellin_integrable_of_isHaarMeasure
        (gComplex v) νv (σ : ℂ) hσ
    · intro v νv hνv
      letI := hνv
      exact ProbeSheetGlobalIntegrability.finiteUnitsMellin_integrable F v.val
        (gFinite v) (hFinite v).1 (hFinite v).2 νv (σ : ℂ) hσ
  exact integrable_log_density_of_radial_section ν (fun y => Real.log (ProbeWeight.modulus F S y))
    (Real.measurable_log.comp hm) (radial S) hrad hshift _ hw

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ComplexUnits.MinimumPowerIntegrability
section






namespace DedekindZetaZeroFree.SheetPowerMinIntegrability
noncomputable section
open MeasureTheory Set

private lemma scalar_integrable (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
    IntegrableOn (fun r : ℝ => min (r ^ (a-1)) (r ^ (b-1))) (Ioi 0) := by
  have hm : Measurable (fun r : ℝ => min (r ^ (a-1)) (r ^ (b-1))) := by fun_prop
  have hn : IntegrableOn (fun r : ℝ => min (r ^ (a-1)) (r ^ (b-1))) (Ioc 0 1) := by
    have hi : IntegrableOn (fun r : ℝ => r ^ (a-1)) (Ioo 0 1) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 1)]
      linarith
    have hi' : IntegrableOn (fun r : ℝ => r ^ (a-1)) (Ioc 0 1) :=
      hi.congr_set_ae Ioo_ae_eq_Ioc.symm
    apply hi'.mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hr.1.le _))]
    exact min_le_left _ _
  have hf : IntegrableOn (fun r : ℝ => min (r ^ (a-1)) (r ^ (b-1))) (Ioi 1) := by
    have hi := integrableOn_Ioi_rpow_of_lt (a := b-1) (c := 1) (by linarith) (by norm_num)
    apply hi.mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_trans (by norm_num) hr.le
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg hr0 _))]
    exact min_le_right _ _
  simpa only [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)] using hn.union hf

private lemma complex_integrable (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
    Integrable (fun z : ℂ => min (‖z‖ ^ a) (‖z‖ ^ b))
      (volume.withDensity (fun z : ℂ => ENNReal.ofReal ((Real.pi*‖z‖^2)⁻¹))) := by
  have hd : Measurable (fun z : ℂ => ENNReal.ofReal ((Real.pi*‖z‖^2)⁻¹)) := by fun_prop
  rw [integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have hi : Integrable (fun z : ℂ => min (‖z‖ ^ (a-2)) (‖z‖ ^ (b-2))) volume := by
    apply (integrable_fun_norm_addHaar (E := ℂ)
      (f := fun r : ℝ => min (r ^ (a-2)) (r ^ (b-2))) volume).mpr
    apply (scalar_integrable a b ha hb).congr_fun _ measurableSet_Ioi
    intro r hr
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    rw [mul_min_of_nonneg _ _ (le_of_lt hr)]
    congr 1
    · conv_rhs => lhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      congr 1
      ring
    · conv_rhs => lhs; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr]
      congr 1
      ring
  apply (hi.const_mul Real.pi⁻¹).congr
  filter_upwards [(volume : Measure ℂ).ae_ne 0] with z hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hp (c : ℝ) : ‖z‖ ^ (c-2) = (‖z‖^2)⁻¹ * ‖z‖^c := by
    rw [Real.rpow_sub hz0, Real.rpow_two]
    exact div_eq_inv_mul _ _
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  rw [hp a, hp b, ← mul_min_of_nonneg _ _ (by positivity), mul_inv_rev]
  ring

theorem complex_units_min_powers_integrable (a b : ℝ) (ha : 0 < a) (hb : b < 0)
    (ν : Measure ℂˣ) [ν.IsHaarMeasure] :
    Integrable (fun z : ℂˣ => min (‖z.val‖ ^ a) (‖z.val‖ ^ b)) ν := by
  letI : BorelSpace ℂˣ := ⟨by
    change (borel ℂ).comap Units.val = borel _
    rw [← borel_comap, ← Units.isOpenEmbedding_val.isEmbedding.isInducing.eq_induced]⟩
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let μ₀ : Measure ℂˣ := Measure.comap Units.val
    (volume.withDensity (fun z : ℂ => ENNReal.ofReal ((Real.pi*‖z‖^2)⁻¹)))
  letI : μ₀.IsHaarMeasure := ProbeSheetFourierMellinBounds.complexUnits_density_isHaarMeasure volume
  have hi : Integrable (fun z : ℂˣ => min (‖z.val‖ ^ a) (‖z.val‖ ^ b)) μ₀ :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding.integrableOn_range_iff_comap.mp
      (complex_integrable a b ha hb).integrableOn
  rw [Measure.isMulLeftInvariant_eq_smul ν μ₀]
  exact hi.smul_measure ENNReal.coe_ne_top

end
end DedekindZetaZeroFree.SheetPowerMinIntegrability

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.RadialLogDensityFactorization
section








section

namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.RadialIsolation
noncomputable section
open MeasureTheory

 def oneKernel (g : SchwartzMap ℝ ℂ) (σ t : ℝ) : ℂ :=
  g (Real.exp (t / 2)) * (Real.exp (σ * t) : ℂ)
private theorem oneKernel_integrable (g : SchwartzMap ℝ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (oneKernel g σ) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (σ + 1))
  let C₀ := SchwartzMap.seminorm ℝ 0 0 g
  let C₁ := SchwartzMap.seminorm ℝ k 0 g
  let M : ℝ → ℝ := fun t => (C₀ + C₁) * if t ≤ 0 then Real.exp (σ * t) else Real.exp (-t)
  have hb : ∀ t, ‖oneKernel g σ t‖ ≤ M t := by
    intro t
    simp only [oneKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    by_cases ht : t ≤ 0
    · simp only [M, if_pos ht]
      exact (mul_le_mul_of_nonneg_right (g.norm_le_seminorm ℝ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (apply_nonneg _ _)) (Real.exp_pos _).le)
    · simp only [M, if_neg ht]
      have ht0 : 0 ≤ t := le_of_lt (lt_of_not_ge ht)
      have hg := g.norm_pow_mul_le_seminorm ℝ k (Real.exp (t / 2))
      have hpow : ‖Real.exp (t / 2)‖ ^ k = Real.exp ((k : ℝ) / 2 * t) := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
        congr 1
        ring
      rw [hpow] at hg
      have hgb : ‖g (Real.exp (t / 2))‖ ≤ C₁ / Real.exp ((k : ℝ) / 2 * t) := by
        exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hg)
      have hh : σ - (k : ℝ) / 2 ≤ -1 := by linarith
      calc
        ‖g (Real.exp (t / 2))‖ * Real.exp (σ * t) ≤
            (C₁ / Real.exp ((k : ℝ) / 2 * t)) * Real.exp (σ * t) :=
          mul_le_mul_of_nonneg_right hgb (Real.exp_pos _).le
        _ = C₁ * Real.exp ((σ - (k : ℝ) / 2) * t) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ C₁ * Real.exp (-t) := by
          apply mul_le_mul_of_nonneg_left _ (apply_nonneg _ _)
          apply Real.exp_le_exp.mpr
          nlinarith
        _ ≤ (C₀ + C₁) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (apply_nonneg _ _)) (Real.exp_pos _).le
  have hl : IntegrableOn M (Set.Iic 0) := by
    apply ((integrableOn_exp_mul_Iic hσ 0).const_mul (C₀ + C₁)).congr
    filter_upwards [self_mem_ae_restrict measurableSet_Iic] with t ht
    simp only [M, Set.mem_Iic.mp ht, if_true]
  have hr : IntegrableOn M (Set.Ioi 0) := by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (C₀ + C₁)).congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    simp only [M, not_le.mpr (Set.mem_Ioi.mp ht), if_false, neg_one_mul]
  have hi : Integrable M := by
    simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hl.union hr
  apply hi.mono' _ (Filter.Eventually.of_forall hb)
  have hc : Continuous (oneKernel g σ) := g.continuous.comp (by fun_prop) |>.mul (by fun_prop)
  exact hc.aestronglyMeasurable

private theorem positive_log_substitution (f : ℝ → ℂ) :
    (IntegrableOn f (Set.Ioi 0) ↔
      Integrable (fun t : ℝ => (Real.exp (t / 2) / 2) • f (Real.exp (t / 2)))) ∧
    (∫ x : ℝ in Set.Ioi 0, f x) =
      ∫ t : ℝ, (Real.exp (t / 2) / 2) • f (Real.exp (t / 2)) := by
  have hrange : (fun t : ℝ => Real.exp (t / 2)) '' Set.univ = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    constructor
    · rintro ⟨t, rfl⟩; exact Real.exp_pos _
    · intro hx
      exact ⟨2 * Real.log x, by simpa using Real.exp_log hx⟩
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (t / 2) / 2) t := by
    simpa only [div_eq_mul_inv, one_mul, id_eq] using
      ((hasDerivAt_id t).div_const 2).exp
  have hinj : Function.Injective (fun t : ℝ => Real.exp (t / 2)) := by
    intro t u h
    exact (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp (Real.exp_injective h)
  rw [← hrange]
  constructor
  · simpa only [integrableOn_univ, abs_of_pos (by positivity : 0 < Real.exp (_ / 2) / 2)] using
      integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
        (fun t _ => (hd t).hasDerivWithinAt) hinj.injOn f
  · simpa only [setIntegral_univ, abs_of_pos (by positivity : 0 < Real.exp (_ / 2) / 2)] using
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun t _ => (hd t).hasDerivWithinAt) hinj.injOn f
private theorem log_values (σ t : ℝ) :
    Real.log (Real.exp (t / 2) ^ 2) = t ∧
    ((Real.exp (t / 2) ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) = (Real.exp (σ * t) : ℂ) := by
  have he : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, Real.log_exp]
  constructor
  · rfl
  · rw [← Complex.ofReal_cpow (Real.exp_pos t).le σ, ← Real.exp_mul]
    rw [mul_comm]

 def reflected (g : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) g

private theorem positive_test (g : SchwartzMap ℝ ℂ) (σ : ℝ) (hσ : 0 < σ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (hb : ∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) :
    IntegrableOn (fun x : ℝ => (g x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) / (x : ℂ)) *
      φ (Real.log (x ^ 2))) (Set.Ioi 0) ∧
    (∫ x : ℝ in Set.Ioi 0, (g x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) / (x : ℂ)) *
      φ (Real.log (x ^ 2))) =
      ∫ t : ℝ, (1 / 2 : ℂ) * oneKernel g σ t * φ t := by
  let f : ℝ → ℂ := fun x => (g x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) / (x : ℂ)) *
    φ (Real.log (x ^ 2))
  have heq : (fun t => (Real.exp (t / 2) / 2) • f (Real.exp (t / 2))) =
      (fun t => (1 / 2 : ℂ) * oneKernel g σ t * φ t) := by
    funext t
    obtain ⟨hl, hc⟩ := log_values σ t
    simp only [f, hl, hc, Complex.real_smul, oneKernel]
    push_cast
    field_simp
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (fun t : ℝ => (1 / 2 : ℂ) * oneKernel g σ t * φ t) :=
    ((oneKernel_integrable g σ hσ).const_mul _).mul_bdd hφ.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have hs := positive_log_substitution f
  rw [heq] at hs
  exact ⟨hs.1.mpr hi, hs.2⟩

theorem real_multiplicative_haar_log_test
    (g : SchwartzMap ℝ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (rawRealSignedLogKernel g σ) ∧
      ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
        (∫ x : ℝ,
          (g x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) / ((|x| : ℝ) : ℂ)) *
            φ (Real.log (x ^ 2))) =
          ∫ t : ℝ, rawRealSignedLogKernel g σ t * φ t := by
  obtain ⟨k, hk⟩ := real_signed_log_kernel_isSchwartz g σ hσ
  have hi : Integrable (rawRealSignedLogKernel g σ) := by
    exact k.integrable.congr (Filter.Eventually.of_forall hk)
  refine ⟨hi, ?_⟩
  intro φ hφ hb
  let f : ℝ → ℂ := fun x =>
    (g x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) / ((|x| : ℝ) : ℂ)) * φ (Real.log (x ^ 2))
  have hp := positive_test g σ hσ φ hφ hb
  have hn := positive_test (reflected g) σ hσ φ hφ hb
  have hpos : IntegrableOn f (Set.Ioi 0) := by
    apply hp.1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    simp only [f, abs_of_pos (Set.mem_Ioi.mp hx)]
  have hneg : IntegrableOn (fun x => f (-x)) (Set.Ioi 0) := by
    apply hn.1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    change (g (-x) * _ / (x : ℂ)) * _ = _
    simp only [f, neg_sq, abs_neg, abs_of_pos (Set.mem_Ioi.mp hx)]
  have hleft : IntegrableOn f (Set.Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hneg
    simpa [Function.comp_def] using h
  have hright : (∫ x : ℝ in Set.Ioi 0, f x) =
      ∫ t : ℝ, (1 / 2 : ℂ) * oneKernel g σ t * φ t := by
    rw [← hp.2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [f, abs_of_pos (Set.mem_Ioi.mp hx)]
  have hleft_eq : (∫ x : ℝ in Set.Iic 0, f x) =
      ∫ t : ℝ, (1 / 2 : ℂ) * oneKernel (reflected g) σ t * φ t := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, ← hn.2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change _ = (g (-x) * _ / (x : ℂ)) * _
    simp only [f, neg_sq, abs_neg, abs_of_pos (Set.mem_Ioi.mp hx)]
  change (∫ x : ℝ, f x) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi hleft hpos, hleft_eq, hright]
  have hip := ((oneKernel_integrable g σ hσ).const_mul (1 / 2 : ℂ)).mul_bdd
    hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb.choose_spec)
  have hin := ((oneKernel_integrable (reflected g) σ hσ).const_mul (1 / 2 : ℂ)).mul_bdd
    hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb.choose_spec)
  rw [← integral_add hin hip]
  apply integral_congr_ae
  filter_upwards with t
  change (1 / 2 : ℂ) * (g (-Real.exp (t / 2)) * _) * φ t +
    (1 / 2 : ℂ) * (g (Real.exp (t / 2)) * _) * φ t = _
  simp only [rawRealSignedLogKernel]
  ring

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.RadialIsolation

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.RadialIsolation
noncomputable section
open MeasureTheory Set MeasureTheory.Measure

 def pol (g : ℂ → ℂ) (σ : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  g ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
    (p.1 ^ (2 * σ - 1) : ℝ) * φ (Real.log (p.1 ^ 2))
private lemma pol_meas (g : SchwartzMap ℂ ℂ) (σ : ℝ) (φ : ℝ → ℂ)
    (hφ : Continuous φ) : AEStronglyMeasurable (pol g σ φ) := by
  unfold pol
  apply Measurable.aestronglyMeasurable
  apply Measurable.mul
  · apply Measurable.mul
    · exact g.continuous.measurable.comp (by fun_prop)
    · exact Complex.continuous_ofReal.measurable.comp (measurable_fst.pow_const _)
  · exact hφ.measurable.comp (Real.measurable_log.comp (by fun_prop))
private lemma circle_norm (r θ : ℝ) (hr : 0 < r) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
private lemma pol_bound (g : SchwartzMap ℂ ℂ) (σ : ℝ) (φ : ℝ → ℂ)
    (C : ℝ) (hC : ∀ t, ‖φ t‖ ≤ C) (m : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ‖pol g σ φ p‖ ≤ (SchwartzMap.seminorm ℝ m 0 g * C) * p.1 ^ (2 * σ - 1 - m) := by
  have hn := circle_norm p.1 p.2 hp
  have hs := SchwartzMap.norm_pow_mul_le_seminorm ℝ g m
    ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  rw [hn] at hs
  have hg : ‖g ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ≤
      SchwartzMap.seminorm ℝ m 0 g / p.1 ^ m := (le_div_iff₀ (pow_pos hp m)).mpr (by simpa [mul_comm] using hs)
  have hC0 : 0 ≤ C := (norm_nonneg (φ 0)).trans (hC 0)
  unfold pol
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp _)]
  calc
    _ ≤ (SchwartzMap.seminorm ℝ m 0 g / p.1 ^ m) * p.1 ^ (2 * σ - 1) * C :=
      mul_le_mul (mul_le_mul_of_nonneg_right hg (Real.rpow_nonneg hp.le _)) (hC _) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_sub hp (2 * σ - 1) (m : ℝ), Real.rpow_natCast]; ring
private lemma pol_int (g : SchwartzMap ℂ ℂ) (σ : ℝ) (hσ : 0 < σ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (C : ℝ) (hC : ∀ t, ‖φ t‖ ≤ C) :
    IntegrableOn (pol g σ φ) (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * σ)
  have hsmall : IntegrableOn (fun r : ℝ => r ^ (2 * σ - 1)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith : -1 < 2 * σ - 1)).1
  have hlarge : IntegrableOn (fun r : ℝ => r ^ (2 * σ - 1 - m)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hθ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) := integrable_const _
  have h₁ : IntegrableOn (pol g σ φ) (Ioc 0 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, volume_eq_prod, ← Measure.prod_restrict]
    apply ((hsmall.const_mul (SchwartzMap.seminorm ℝ 0 0 g * C)).mul_prod hθ).mono'
    · rw [Measure.prod_restrict, ← volume_eq_prod]; exact (pol_meas g σ φ hφ).restrict
    · have ha := ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) ((measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).prod (measurableSet_Ioo (a := -Real.pi) (b := Real.pi)))
      rw [volume_eq_prod, ← Measure.prod_restrict] at ha
      filter_upwards [ha] with p hp
      have hp := hp.1
      simpa [mul_one] using pol_bound g σ φ C hC 0 p hp.1
  have h₂ : IntegrableOn (pol g σ φ) (Ioi 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [IntegrableOn, volume_eq_prod, ← Measure.prod_restrict]
    apply ((hlarge.const_mul (SchwartzMap.seminorm ℝ m 0 g * C)).mul_prod hθ).mono'
    · rw [Measure.prod_restrict, ← volume_eq_prod]; exact (pol_meas g σ φ hφ).restrict
    · have ha := ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) ((measurableSet_Ioi (a := (1 : ℝ))).prod (measurableSet_Ioo (a := -Real.pi) (b := Real.pi)))
      rw [volume_eq_prod, ← Measure.prod_restrict] at ha
      filter_upwards [ha] with p hp
      have hp := hp.1
      simpa [mul_one] using pol_bound g σ φ C hC m p (lt_trans (by norm_num) hp)
  have heq : (Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) ∪
      (Ioi 1 ×ˢ Ioo (-Real.pi) Real.pi) = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [mem_union, mem_prod, mem_Ioc, mem_Ioi, mem_Ioo]
    constructor
    · rintro (h | h)
      · exact ⟨h.1.1, h.2⟩
      · exact ⟨lt_trans (by norm_num) h.1, h.2⟩
    · intro h
      by_cases hp : p.1 ≤ 1
      · exact Or.inl ⟨⟨h.1, hp⟩, h.2⟩
      · exact Or.inr ⟨lt_of_not_ge hp, h.2⟩
  rw [← heq]
  exact h₁.union h₂
private lemma circle_integral_shift (g : ℂ → ℂ) (r : ℝ) :
    (∫ θ : ℝ in Ioo (-Real.pi) Real.pi, g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      ∫ θ : ℝ in Icc 0 (2 * Real.pi), g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hp : Function.Periodic (fun θ : ℝ => g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (2 * Real.pi) := by
    intro θ
    apply congrArg g
    apply congrArg (fun z : ℂ => (r : ℂ) * z)
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.exp_mul_I_periodic (θ : ℂ)
  have hi := hp.intervalIntegral_add_eq (-Real.pi) 0
  simp only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hi
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
    ← integral_Icc_eq_integral_Ioc] at hi
  exact hi
private lemma polar_algebra (g : ℂ → ℂ) (σ : ℝ) (φ : ℝ → ℂ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    p.1 • ((g (Complex.polarCoord.symm p) *
      ((‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) /
      ((‖Complex.polarCoord.symm p‖ ^ 2 : ℝ) : ℂ)) *
      φ (Real.log (‖Complex.polarCoord.symm p‖ ^ 2))) = pol g σ φ p := by
  rw [Complex.norm_polarCoord_symm, abs_of_pos hp, Complex.polarCoord_symm_apply,
    ← Complex.exp_ofReal_mul_I]
  rw [← Complex.ofReal_cpow (sq_nonneg p.1) σ]
  have hr : (p.1 ^ 2 : ℝ) ^ σ = p.1 ^ (2 * σ) := by
    rw [← Real.rpow_natCast p.1 2, ← Real.rpow_mul hp.le]; norm_num
  rw [hr, Complex.real_smul, pol]
  have ht : p.1 ^ (2 * σ - 1) = p.1 ^ (2 * σ) / p.1 := by
    rw [Real.rpow_sub hp, Real.rpow_one]
  rw [ht]
  push_cast
  field_simp
  <;> ring
private lemma polar_test (g : SchwartzMap ℂ ℂ) (σ : ℝ) (hσ : 0 < σ)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (C : ℝ) (hC : ∀ t, ‖φ t‖ ≤ C) :
    (∫ z : ℂ, (g z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) /
      ((‖z‖ ^ 2 : ℝ) : ℂ)) * φ (Real.log (‖z‖ ^ 2))) =
    ∫ r : ℝ in Ioi 0, (∫ θ : ℝ in Icc 0 (2 * Real.pi),
      g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
      ((r ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) * φ (Real.log (r ^ 2)) / (r : ℂ) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, pol g σ φ p := by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      exact polar_algebra g σ φ p hp.1
    _ = ∫ r : ℝ in Ioi 0, ∫ θ : ℝ in Ioo (-Real.pi) Real.pi, pol g σ φ (r, θ) := by
      rw [volume_eq_prod]
      exact setIntegral_prod _ (by simpa [← volume_eq_prod] using pol_int g σ hσ φ hφ C hC)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [pol]
      rw [integral_mul_const, integral_mul_const, circle_integral_shift]
      rw [← Complex.ofReal_cpow (sq_nonneg r) σ]
      have he : (r ^ 2 : ℝ) ^ σ = r ^ (2 * σ) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num
      rw [he, Real.rpow_sub hr, Real.rpow_one]
      push_cast
      ring

private theorem radialLogIdentity
    (g : ℂ → ℂ) (σ : ℝ) (φ : ℝ → ℂ) :
    (∫ r : ℝ in Set.Ioi 0,
      ((∫ θ : ℝ in Set.Icc 0 (2 * Real.pi),
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        ((r ^ 2 : ℝ) : ℂ) ^ (σ : ℂ)) *
        φ (Real.log (r ^ 2)) / (r : ℂ)) =
      ∫ t : ℝ, rawComplexAngularLogKernel g σ t * φ t := by
  have hrange : (fun t : ℝ => Real.exp (t / 2)) '' Set.univ = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi]
    constructor
    · rintro ⟨t, rfl⟩; exact Real.exp_pos _
    · intro hx
      exact ⟨2 * Real.log x, by simpa using Real.exp_log hx⟩
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (t / 2) / 2) t := by
    simpa only [div_eq_mul_inv, one_mul, id_eq] using
      ((hasDerivAt_id t).div_const 2).exp
  have hinj : Function.Injective (fun t : ℝ => Real.exp (t / 2)) := by
    intro t u h
    exact (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp (Real.exp_injective h)
  rw [← hrange]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hd t).hasDerivWithinAt) hinj.injOn]
  rw [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with t
  have he : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp only [he, Real.log_exp,
    abs_of_pos (by positivity : 0 < Real.exp (t / 2) / 2),
    Complex.real_smul, rawComplexAngularLogKernel]
  rw [← Complex.ofReal_cpow (Real.exp_pos t).le σ, ← Real.exp_mul]
  push_cast
  field_simp
  simp only [mul_comm]

theorem complex_multiplicative_haar_log_test
    (g : SchwartzMap ℂ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (rawComplexAngularLogKernel g σ) ∧
      ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
        (∫ z : ℂ,
          (g z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) /
            ((‖z‖ ^ 2 : ℝ) : ℂ)) * φ (Real.log (‖z‖ ^ 2))) =
          ∫ t : ℝ, rawComplexAngularLogKernel g σ t * φ t := by
  obtain ⟨k, hk⟩ := complex_angular_log_kernel_isSchwartz g σ hσ
  constructor
  · exact k.integrable.congr (Filter.Eventually.of_forall hk)
  · intro φ hφ hbound
    obtain ⟨C, hC⟩ := hbound
    exact (polar_test g σ hσ φ hφ C hC).trans
      (radialLogIdentity g σ φ)

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.RadialIsolation

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

theorem finite_positive_weights_pushforward
    {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    (ν : Measure X) (L : X → ℝ) (hL : Measurable L)
    (u : ι → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hu0 : ∀ i x, 0 ≤ u i x) (hui : ∀ i, Integrable (u i) ν)
    (c : ι → ℂ) :
    ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (w : ℝ → ℂ),
      Integrable w μ ∧ ∀ φ : ℝ → ℂ, Continuous φ →
      (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
      (∫ x, (∑ i, c i * (u i x : ℂ)) * φ (L x) ∂ν) =
        ∫ s, w s * φ s ∂μ := by
  classical
  let ρ : ι → Measure ℝ := fun i =>
    Measure.map L (ν.withDensity (fun x => ENNReal.ofReal (u i x)))
  have hρ : ∀ i, IsFiniteMeasure (ρ i) := by
    intro i
    letI := isFiniteMeasure_withDensity_ofReal (hui i).2
    dsimp [ρ]
    infer_instance
  letI := hρ
  let μ : Measure ℝ := ∑ i, ρ i
  have hμ : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  letI := hμ
  have hle : ∀ i, ρ i ≤ μ := by
    intro i
    exact Finset.single_le_sum (fun j _ => (show 0 ≤ ρ j from bot_le)) (Finset.mem_univ i)
  have hac : ∀ i, ρ i ≪ μ := fun i => (hle i).absolutelyContinuous
  let d : ι → ℝ → ℝ := fun i s => ((ρ i).rnDeriv μ s).toReal
  have hd : ∀ i, Integrable (d i) μ := fun i => Measure.integrable_toReal_rnDeriv
  let w : ℝ → ℂ := fun s => ∑ i, c i * (d i s : ℂ)
  have hw : Integrable w μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hd i).ofReal.const_mul (c i))
  refine ⟨μ, hμ, w, hw, ?_⟩
  intro φ hφ hb
  obtain ⟨C, hC⟩ := hb
  have hφρ : ∀ i, Integrable φ (ρ i) := fun i =>
    Integrable.of_bound hφ.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  have hlocal : ∀ i,
      (∫ s, (d i s : ℂ) * φ s ∂μ) =
        ∫ x, (u i x : ℂ) * φ (L x) ∂ν := by
    intro i
    calc
      _ = ∫ s, φ s ∂ρ i := by
        simpa only [d, Complex.real_smul, smul_eq_mul] using
          (integral_rnDeriv_smul (f := φ) (hac i))
      _ = ∫ x, φ (L x) ∂ν.withDensity (fun x => ENNReal.ofReal (u i x)) :=
        integral_map hL.aemeasurable hφ.aestronglyMeasurable
      _ = _ := by
        rw [integral_withDensity_eq_integral_toReal_smul
          (hu i).ennreal_ofReal (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_ofReal (hu0 i _), Complex.real_smul, smul_eq_mul]
  have huint : ∀ i, Integrable (fun x => c i * (u i x : ℂ) * φ (L x)) ν :=
    fun i => ((hui i).ofReal.const_mul (c i)).mul_bdd
      (hφ.measurable.comp hL).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hC _)
  have hdφ : ∀ i, Integrable (fun s => c i * (d i s : ℂ) * φ s) μ :=
    fun i => ((hd i).ofReal.const_mul (c i)).mul_bdd
      hφ.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  simp only [w, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => huint i),
    integral_finsetSum _ (fun i _ => hdφ i)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc, integral_const_mul, hlocal i]

theorem integrable_weight_pushforward_finite
    {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (L : X → ℝ) (hL : Measurable L)
    (a : X → ℂ) (ha : Integrable a ν) :
    ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (w : ℝ → ℂ),
      Integrable w μ ∧ ∀ φ : ℝ → ℂ, Continuous φ →
      (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
      (∫ x, a x * φ (L x) ∂ν) = ∫ s, w s * φ s ∂μ := by
  let b := ha.aestronglyMeasurable.mk a
  have hb : Measurable b := ha.aestronglyMeasurable.measurable_mk
  have hab : a =ᵐ[ν] b := ha.aestronglyMeasurable.ae_eq_mk
  have hbi : Integrable b ν := ha.congr hab
  let u : Fin 4 → X → ℝ := ![
    fun x => ((b x).re.toNNReal : ℝ),
    fun x => ((-(b x).re).toNNReal : ℝ),
    fun x => ((b x).im.toNNReal : ℝ),
    fun x => ((-(b x).im).toNNReal : ℝ)]
  let c : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
  have hu : ∀ i, Measurable (u i) := by
    intro i
    fin_cases i <;> dsimp [u] <;> fun_prop
  have hu0 : ∀ i x, 0 ≤ u i x := by
    intro i x
    fin_cases i <;> dsimp [u] <;> positivity
  have hui : ∀ i, Integrable (u i) ν := by
    intro i
    fin_cases i
    · exact hbi.re.real_toNNReal
    · exact hbi.re.neg.real_toNNReal
    · exact hbi.im.real_toNNReal
    · exact hbi.im.neg.real_toNNReal
  have hdecomp : ∀ x, (∑ i, c i * (u i x : ℂ)) = b x := by
    intro x
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      u, c, zero_add, add_zero]
    have hr : ((b x).re.toNNReal : ℝ) - ((-(b x).re).toNNReal : ℝ) = (b x).re := by
      simp only [Real.coe_toNNReal']
      exact max_zero_sub_max_neg_zero_eq_self _
    have hi : ((b x).im.toNNReal : ℝ) - ((-(b x).im).toNNReal : ℝ) = (b x).im := by
      simp only [Real.coe_toNNReal']
      exact max_zero_sub_max_neg_zero_eq_self _
    simp only [Real.coe_toNNReal'] at hr hi
    apply Complex.ext <;> simp <;> linarith
  obtain ⟨μ, hμ, w, hw, he⟩ :=
    finite_positive_weights_pushforward ν L hL u hu hu0 hui c
  refine ⟨μ, hμ, w, hw, ?_⟩
  intro φ hφ hbound
  calc
    _ = ∫ x, b x * φ (L x) ∂ν := integral_congr_ae (hab.mul (Filter.EventuallyEq.rfl))
    _ = ∫ x, (∑ i, c i * (u i x : ℂ)) * φ (L x) ∂ν := by
      simp only [hdecomp]
    _ = _ := he φ hφ hbound

theorem radial_mixture_test_identity
    (μ : Measure ℝ) [SFinite μ] (w k : ℝ → ℂ)
    (hw : Integrable w μ) (hk : Integrable k)
    (φ : ℝ → ℂ) (hφ : Continuous φ)
    (hb : ∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) :
    (∫ t : ℝ, (∫ s : ℝ, w s * k (t - s) ∂μ) * φ t) =
      ∫ s : ℝ, w s * (∫ r : ℝ, k r * φ (r + s)) ∂μ := by
  obtain ⟨C, hC⟩ := hb
  have hK : Integrable (fun p : ℝ × ℝ => w p.2 * k (p.1 - p.2))
      (volume.prod μ) := hw.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hk
  have hKφ : Integrable (fun p : ℝ × ℝ =>
      (w p.2 * k (p.1 - p.2)) * φ p.1) (volume.prod μ) :=
    hK.mul_bdd (hφ.measurable.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.1)
  calc
    _ = ∫ t : ℝ, ∫ s : ℝ, (w s * k (t - s)) * φ t ∂μ := by
      simp only [integral_mul_const]
    _ = ∫ s : ℝ, (∫ t : ℝ, (w s * k (t - s)) * φ t) ∂μ :=
      integral_integral_swap hKφ
    _ = _ := by
      congr 1
      funext s
      have he := integral_add_right_eq_self (μ := volume)
        (fun t : ℝ => (w s * k (t - s)) * φ t) s
      rw [← he]
      simp only [add_sub_cancel_right, mul_assoc, integral_const_mul]

theorem radial_kernel_test_continuous_bounded
    (k : ℝ → ℂ) (hk : Integrable k) (φ : ℝ → ℂ)
    (hφ : Continuous φ) (hb : ∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) :
    Continuous (fun s : ℝ => ∫ r : ℝ, k r * φ (r + s)) ∧
      ∃ B : ℝ, ∀ s : ℝ, ‖∫ r : ℝ, k r * φ (r + s)‖ ≤ B := by
  obtain ⟨C, hC⟩ := hb
  have hmeas : ∀ s : ℝ, AEStronglyMeasurable
      (fun r : ℝ => k r * φ (r + s)) volume := by
    intro s
    exact hk.aestronglyMeasurable.mul
      (hφ.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hbound : ∀ s : ℝ, ∀ᵐ r : ℝ, ‖k r * φ (r + s)‖ ≤ ‖k r‖ * C := by
    intro s
    exact Filter.Eventually.of_forall fun r => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hki : ∀ s : ℝ, Integrable (fun r : ℝ => k r * φ (r + s)) := by
    intro s
    exact hk.mul_bdd
      (hφ.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => hC _)
  constructor
  · apply continuous_of_dominated hmeas hbound (hk.norm.mul_const C)
    exact Filter.Eventually.of_forall fun r =>
      continuous_const.mul (hφ.comp (continuous_const.add continuous_id))
  · refine ⟨(∫ r : ℝ, ‖k r‖) * C, fun s => ?_⟩
    calc
      _ ≤ ∫ r : ℝ, ‖k r * φ (r + s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r : ℝ, ‖k r‖ * C :=
        integral_mono_ae (hki s).norm (hk.norm.mul_const C) (hbound s)
      _ = _ := integral_mul_const _ _

theorem radial_factorization_of_residual_integral
    {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (L : X → ℝ) (hL : Measurable L)
    (a : X → ℂ) (ha : Integrable a ν)
    (k : ℝ → ℂ) (hk : Integrable k) :
    ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (w : ℝ → ℂ),
      Integrable w μ ∧ ∀ φ : ℝ → ℂ, Continuous φ →
      (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
      (∫ x, a x * (∫ r : ℝ, k r * φ (r + L x)) ∂ν) =
        ∫ t : ℝ, (∫ s : ℝ, w s * k (t - s) ∂μ) * φ t := by
  obtain ⟨μ, hμ, w, hw, he⟩ := integrable_weight_pushforward_finite ν L hL a ha
  letI := hμ
  refine ⟨μ, hμ, w, hw, ?_⟩
  intro φ hφ hb
  obtain ⟨hJ, hJb⟩ := radial_kernel_test_continuous_bounded k hk φ hφ hb
  calc
    _ = ∫ s : ℝ, w s * (∫ r : ℝ, k r * φ (r + s)) ∂μ := he _ hJ hJb
    _ = _ := (radial_mixture_test_identity μ w k hw hk φ hφ hb).symm

theorem schwartzTensor_log_pushforward_radial_factorization
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ) (w k : ℝ → ℂ),
      Integrable w μ ∧
      ((∃ g : SchwartzMap ℝ ℂ, k = rawRealSignedLogKernel g σ) ∨
       (∃ g : SchwartzMap ℂ ℂ, k = rawComplexAngularLogKernel g σ)) ∧
      ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
        (∫ y : (SLocalProduct F S)ˣ,
          (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
            φ (Real.log (ProbeWeight.modulus F S y)) ∂ν) =
          ∫ t : ℝ, (∫ s : ℝ, w s * k (t - s) ∂μ) * φ t := by
  obtain ⟨v, η, hη, L, a, hL, ha, hcases⟩ :=
    RadialIsolation.schwartzTensor_isolate_archimedean_integral S ν hν h hh σ hσ
  letI : MeasurableSpace (RadialIsolation.RemainingCoordinates S v) := borel _
  letI := hη
  rcases hcases with ⟨g, _, htest⟩ | ⟨g, _, htest⟩
  · obtain ⟨hk, hlocal⟩ := RadialIsolation.real_multiplicative_haar_log_test g σ hσ
    obtain ⟨μ, hμ, w, hw, he⟩ :=
      radial_factorization_of_residual_integral η L hL a ha
        (rawRealSignedLogKernel g σ) hk
    refine ⟨μ, hμ, w, rawRealSignedLogKernel g σ, hw, Or.inl ⟨g, rfl⟩, ?_⟩
    intro φ hφ hb
    calc
      _ = ∫ p, a p * (∫ x : ℝ,
          (g x * ((x ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) / ((|x| : ℝ) : ℂ)) *
            φ (Real.log (x ^ 2) + L p)) ∂η := htest φ hφ hb
      _ = ∫ p, a p * (∫ r : ℝ,
          rawRealSignedLogKernel g σ r * φ (r + L p)) ∂η := by
        congr 1
        funext p
        rw [hlocal (fun r => φ (r + L p))
          (hφ.comp (continuous_id.add continuous_const))
          (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun r => hC _⟩)]
      _ = _ := he φ hφ hb
  · obtain ⟨hk, hlocal⟩ := RadialIsolation.complex_multiplicative_haar_log_test g σ hσ
    obtain ⟨μ, hμ, w, hw, he⟩ :=
      radial_factorization_of_residual_integral η L hL a ha
        (rawComplexAngularLogKernel g σ) hk
    refine ⟨μ, hμ, w, rawComplexAngularLogKernel g σ, hw, Or.inr ⟨g, rfl⟩, ?_⟩
    intro φ hφ hb
    calc
      _ = ∫ p, a p * (∫ z : ℂ,
          (g z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (σ : ℂ) /
            ((‖z‖ ^ 2 : ℝ) : ℂ)) *
            φ (Real.log (‖z‖ ^ 2) + L p)) ∂η := htest φ hφ hb
      _ = ∫ p, a p * (∫ r : ℝ,
          rawComplexAngularLogKernel g σ r * φ (r + L p)) ∂η := by
        congr 1
        funext p
        rw [hlocal (fun r => φ (r + L p))
          (hφ.comp (continuous_id.add continuous_const))
          (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun r => hC _⟩)]
      _ = _ := he φ hφ hb

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.SmoothLogPushforwardDensities
section







section

namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity
noncomputable section
open MeasureTheory
open scoped Convolution
open scoped ContDiff

private lemma bddAbove_range_norm_schwartz (g : SchwartzMap ℝ ℂ) :
    BddAbove (Set.range fun x : ℝ => ‖g x‖) :=
  ⟨(SchwartzMap.seminorm ℝ 0 0) g, by
    rintro _ ⟨x, rfl⟩
    exact SchwartzMap.norm_le_seminorm ℝ g x⟩

 def schwartzIterDeriv (k : SchwartzMap ℝ ℂ) (m : ℕ) : SchwartzMap ℝ ℂ :=
  ((fun g : SchwartzMap ℝ ℂ => SchwartzMap.derivCLM ℝ ℂ g)^[m]) k

private lemma schwartzIterDeriv_zero (k : SchwartzMap ℝ ℂ) : schwartzIterDeriv k 0 = k := by
  simp [schwartzIterDeriv]

private lemma schwartzIterDeriv_succ (k : SchwartzMap ℝ ℂ) (m : ℕ) :
    schwartzIterDeriv k (m + 1) = SchwartzMap.derivCLM ℝ ℂ (schwartzIterDeriv k m) := by
  simp [schwartzIterDeriv, Function.iterate_succ_apply']

private lemma schwartzIterDeriv_succ_apply (k : SchwartzMap ℝ ℂ) (m : ℕ) (x : ℝ) :
    schwartzIterDeriv k (m + 1) x = deriv (schwartzIterDeriv k m) x := by
  rw [schwartzIterDeriv_succ, SchwartzMap.derivCLM_apply]

theorem schwartz_weighted_translates_smooth_integrable
    (k : SchwartzMap ℝ ℂ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (w : ℝ → ℂ) (hw : Integrable w μ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ∫ s : ℝ, w s * k (t - s) ∂μ) ∧
    Integrable (fun t : ℝ => ∫ s : ℝ, w s * k (t - s) ∂μ) := by
  classical
  have hMeasK : ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      AEStronglyMeasurable (fun s : ℝ => w s * g (x - s)) μ := by
    intro g x
    exact hw.aestronglyMeasurable.mul
      (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hIntK : ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      Integrable (fun s : ℝ => w s * g (x - s)) μ := by
    intro g x
    refine Integrable.mono' (hw.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) g))
      (hMeasK g x) (Filter.Eventually.of_forall fun s => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ g (x - s)) (norm_nonneg _)
  have hIntK' : ∀ (g : SchwartzMap ℝ ℂ) (x : ℝ),
      Integrable (fun a : ℝ =>
        ContinuousLinearMap.toSpanSingleton ℝ (w a * g (x - a))) μ := by
    intro g x
    refine Integrable.mono' (hw.norm.mul_const ((SchwartzMap.seminorm ℝ 0 0) g))
      ?_ (Filter.Eventually.of_forall fun a => ?_)
    · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous
        |>.comp_aestronglyMeasurable (hMeasK g x)
    · rw [ContinuousLinearMap.norm_toSpanSingleton, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (SchwartzMap.norm_le_seminorm ℝ g (x - a)) (norm_nonneg _)
  have hCont : ∀ m : ℕ,
      Continuous (fun x : ℝ => ∫ s, w s * schwartzIterDeriv k m (x - s) ∂μ) := by
    intro m
    have h : Continuous (fun x : ℝ =>
        (w ⋆[ContinuousLinearMap.lsmul ℝ ℂ, μ] (schwartzIterDeriv k m)) x) :=
      (bddAbove_range_norm_schwartz (schwartzIterDeriv k m))
        |>.continuous_convolution_right_of_integrable (ContinuousLinearMap.lsmul ℝ ℂ) hw
          (schwartzIterDeriv k m).continuous
    simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      using h
  have hIntOut : ∀ m : ℕ,
      Integrable (fun x : ℝ => ∫ s, w s * schwartzIterDeriv k m (x - s) ∂μ) volume := by
    intro m
    have hg : Integrable (fun x : ℝ => (schwartzIterDeriv k m : ℝ → ℂ) x) volume :=
      SchwartzMap.integrable (schwartzIterDeriv k m)
    have hprod : Integrable
        (fun p : ℝ × ℝ =>
          ContinuousLinearMap.lsmul ℝ ℂ (w p.2) (schwartzIterDeriv k m (p.1 - p.2)))
        (volume.prod μ) :=
      Integrable.convolution_integrand (μ := volume) (ν := μ) (f := w)
        (g := fun x : ℝ => (schwartzIterDeriv k m : ℝ → ℂ) x)
        (ContinuousLinearMap.lsmul ℝ ℂ) hw hg
    have h := hprod.integral_prod_left
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hDeriv : ∀ (m : ℕ) (x : ℝ),
      HasDerivAt (fun y : ℝ => ∫ s, w s * schwartzIterDeriv k m (y - s) ∂μ)
        (∫ s, w s * schwartzIterDeriv k (m + 1) (x - s) ∂μ) x := by
    intro m x
    have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := μ)
      (F := fun y a => w a * schwartzIterDeriv k m (y - a))
      (F' := fun y a =>
        ContinuousLinearMap.toSpanSingleton ℝ (w a * schwartzIterDeriv k (m + 1) (y - a)))
      (bound := fun a => ‖w a‖ * (SchwartzMap.seminorm ℝ 0 0) (schwartzIterDeriv k (m + 1)))
      (s := Set.univ) (x₀ := x)
      (by simp)
      (Filter.Eventually.of_forall fun y => hMeasK _ y)
      (hIntK _ x)
      (by
        exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ)).continuous
          |>.comp_aestronglyMeasurable (hMeasK (schwartzIterDeriv k (m + 1)) x))
      (Filter.Eventually.of_forall fun a => by
        intro y _
        rw [ContinuousLinearMap.norm_toSpanSingleton, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (SchwartzMap.norm_le_seminorm ℝ (schwartzIterDeriv k (m + 1)) (y - a)) (norm_nonneg _))
      (hw.norm.mul_const _)
      (Filter.Eventually.of_forall fun a => by
        intro y _
        have hgd : HasDerivAt (schwartzIterDeriv k m)
            (schwartzIterDeriv k (m + 1) (y - a)) (y - a) := by
          have h := (schwartzIterDeriv k m).hasDerivAt (y - a)
          rw [schwartzIterDeriv_succ_apply]
          exact h
        exact ((hgd.comp_sub_const y a).const_mul (w a)).hasFDerivAt)
    have h := hmain.hasDerivAt
    rw [ContinuousLinearMap.integral_apply (hIntK' _ x)] at h
    rw [show (∫ a, ContinuousLinearMap.toSpanSingleton ℝ
            (w a * schwartzIterDeriv k (m + 1) (x - a)) 1 ∂μ)
          = ∫ a, w a * schwartzIterDeriv k (m + 1) (x - a) ∂μ from
        integral_congr_ae (Filter.Eventually.of_forall fun a =>
          ContinuousLinearMap.toSpanSingleton_apply_one ℝ _)] at h
    exact h
  have hQ : ∀ n : ℕ, ∀ m : ℕ,
      ContDiff ℝ (n : ℕ∞ω) (fun x : ℝ => ∫ s, w s * schwartzIterDeriv k m (x - s) ∂μ) := by
    intro n
    induction n with
    | zero =>
      intro m
      simpa using hCont m
    | succ n ih =>
      intro m
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = ((n : ℕ∞ω) + 1) from by push_cast; rfl,
        contDiff_succ_iff_hasFDerivAt]
      refine ⟨fun x => ContinuousLinearMap.toSpanSingleton ℝ
        (∫ s, w s * schwartzIterDeriv k (m + 1) (x - s) ∂μ), ?_, ?_⟩
      · exact (ContinuousLinearEquiv.contDiff
          (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℂ))).comp (ih (m + 1))
      · intro x
        exact hasDerivAt_iff_hasFDerivAt.2 (hDeriv m x)
  constructor
  · rw [contDiff_infty]
    intro n
    simpa only [schwartzIterDeriv_zero] using hQ n 0
  · simpa only [schwartzIterDeriv_zero] using hIntOut 0

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

theorem log_pushforward_density_ae_unique
    (p q : ℝ → ℂ) (hp : Integrable p) (hq : Integrable q)
    (htest : ∀ φ : ℝ → ℂ, Continuous φ →
      (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
      (∫ t : ℝ, p t * φ t) = ∫ t : ℝ, q t * φ t) :
    p =ᵐ[volume] q := by
  apply ae_eq_of_integral_contDiff_smul_eq hp.locallyIntegrable hq.locallyIntegrable
  intro φ hφ hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hi := htest (fun t => (φ t : ℂ))
    (Complex.continuous_ofReal.comp hφ.continuous)
    ⟨C, fun t => by simpa using hC t⟩
  simpa only [Complex.real_smul, mul_comm] using hi

theorem smooth_representative_of_log_density_test_identity
    (q : ℝ → ℂ) (hq : Integrable q)
    (hex : ∃ r : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) r ∧ Integrable r ∧
      ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
        (∫ t : ℝ, r t * φ t) = ∫ t : ℝ, q t * φ t) :
    ∃ r : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) r ∧ r =ᵐ[volume] q := by
  obtain ⟨r, hr, hri, htest⟩ := hex
  exact ⟨r, hr, log_pushforward_density_ae_unique r q hri hq htest⟩

theorem schwartzTensor_log_pushforward_smooth_representative
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (σ : ℝ) (hσ : 0 < σ)
    (q : ℝ → ℂ) (hq : Integrable q)
    (htest : ∀ φ : ℝ → ℂ,
      Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
      (∫ y : (SLocalProduct F S)ˣ,
        (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
          φ (Real.log (ProbeWeight.modulus F S y)) ∂ν) =
        ∫ t : ℝ, q t * φ t) :
    ∃ r : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) r ∧ r =ᵐ[volume] q := by
  obtain ⟨μ, hμ, w, k, hw, hk, hpair⟩ :=
    ProbeSheetLogDensityRegularity.schwartzTensor_log_pushforward_radial_factorization
      S ν hν h hh σ hσ
  letI : IsFiniteMeasure μ := hμ
  have hkernel : ∃ K : SchwartzMap ℝ ℂ, ∀ t, K t = k t := by
    rcases hk with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · exact ProbeSheetLogDensityRegularity.real_signed_log_kernel_isSchwartz g σ hσ
    · exact ProbeSheetLogDensityRegularity.complex_angular_log_kernel_isSchwartz g σ hσ
  obtain ⟨K, hK⟩ := hkernel
  have hmix :=
    ProbeSheetLogDensityRegularity.schwartz_weighted_translates_smooth_integrable
      K μ w hw
  have hKeq : (K : ℝ → ℂ) = k := funext hK
  rw [hKeq] at hmix
  apply smooth_representative_of_log_density_test_identity q hq
  refine ⟨(fun t => ∫ s : ℝ, w s * k (t - s) ∂μ), hmix.1, hmix.2, ?_⟩
  intro φ hφ hb
  exact (hpair φ hφ hb).symm.trans (htest φ hφ hb)

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

def IsLogMellinDensity
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (h : SLocalProduct F S → ℂ) (a b : ℝ) (p : ℝ → ℝ → ℂ) : Prop :=
  (∀ σ ∈ Set.Icc a b, ContDiff ℝ (⊤ : ℕ∞) (p σ)) ∧
  (∀ σ ∈ Set.Icc a b, Integrable (p σ)) ∧
  (∀ σ ∈ Set.Icc a b, ∀ φ : ℝ → ℂ,
    Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
    (∫ y : (SLocalProduct F S)ˣ,
      (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
        φ (Real.log (ProbeWeight.modulus F S y)) ∂ν) =
    ∫ t : ℝ, p σ t * φ t)

theorem schwartzTensor_smooth_log_disintegration
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ p : ℝ → ℝ → ℂ, IsLogMellinDensity S ν h a b p  := by
  classical
  have hlocal : ∀ σ : ℝ, ∃ r : ℝ → ℂ, σ ∈ Set.Icc a b →
      ContDiff ℝ (⊤ : ℕ∞) r ∧ Integrable r ∧
        ∀ φ : ℝ → ℂ, Continuous φ → (∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) →
          (∫ y : (SLocalProduct F S)ˣ,
            (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
              φ (Real.log (ProbeWeight.modulus F S y)) ∂ν) =
            ∫ t : ℝ, r t * φ t := by
    intro σ
    by_cases hσ : σ ∈ Set.Icc a b
    · have hpos : 0 < σ := lt_of_lt_of_le ha hσ.1
      obtain ⟨q, hq, htest⟩ :=
        schwartzTensor_integrable_log_pushforward_density S ν hν h hh σ hpos
      obtain ⟨r, hr, hrq⟩ :=
        schwartzTensor_log_pushforward_smooth_representative S ν hν h hh
          σ hpos q hq htest
      refine ⟨r, fun _ => ⟨hr, hq.congr hrq.symm, ?_⟩⟩
      intro φ hφ hb
      rw [htest φ hφ hb]
      apply integral_congr_ae
      filter_upwards [hrq] with t ht
      rw [ht]
    · exact ⟨fun _ => 0, fun hs => (hσ hs).elim⟩
  choose p hp using hlocal
  exact ⟨p, (fun σ hσ => (hp σ hσ).1),
    (fun σ hσ => (hp σ hσ).2.1), (fun σ hσ => (hp σ hσ).2.2)⟩

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LogDensityWeakDerivatives
section






section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

private theorem hasCompactSupport_iteratedDeriv_realLogMellinTest {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∀ n : ℕ, HasCompactSupport (iteratedDeriv n f) := by
  intro n
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem IsLogMellinDensity.iteratedDeriv_test_identity
    {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _))}
    {h : SLocalProduct F S → ℂ} {a b : ℝ} {p : ℝ → ℝ → ℂ}
    (hp : IsLogMellinDensity S ν h a b p)
    (σ : ℝ) (hσ : σ ∈ Set.Icc a b) (n : ℕ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    (∫ y : (SLocalProduct F S)ˣ,
      (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
        ((iteratedDeriv n φ (Real.log (ProbeWeight.modulus F S y)) : ℝ) : ℂ) ∂ν) =
      ∫ t : ℝ, ((iteratedDeriv n φ t : ℝ) : ℂ) * p σ t := by
  have hcont : Continuous (fun t : ℝ => ((iteratedDeriv n φ t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hφ.continuous_iteratedDeriv n (by simp))
  have hcs : HasCompactSupport (fun t : ℝ => ((iteratedDeriv n φ t : ℝ) : ℂ)) :=
    (hasCompactSupport_iteratedDeriv_realLogMellinTest hφc n).comp_left Complex.ofReal_zero
  have hb : ∃ C : ℝ, ∀ t, ‖((iteratedDeriv n φ t : ℝ) : ℂ)‖ ≤ C :=
    hcs.exists_bound_of_continuous hcont
  rw [hp.2.2 σ hσ (fun t : ℝ => ((iteratedDeriv n φ t : ℝ) : ℂ)) hcont hb]
  apply integral_congr_ae
  filter_upwards with t
  exact mul_comm _ _

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open MeasureTheory

private theorem hasCompactSupport_iteratedDeriv_realTest {φ : ℝ → ℝ}
    (h : HasCompactSupport φ) (n : ℕ) : HasCompactSupport (iteratedDeriv n φ) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem integral_iteratedDeriv_test_mul
    (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    (∫ t : ℝ, ((iteratedDeriv n φ t : ℝ) : ℂ) * f t) =
      (-1 : ℂ) ^ n * ∫ t : ℝ, φ t • iteratedDeriv n f t := by
  revert hf f
  induction n with
  | zero =>
    intro f hf
    simp [Complex.real_smul]
  | succ n ih =>
    intro f hf
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
    have hcs : HasCompactSupport (fun t => ((iteratedDeriv n φ t : ℝ) : ℂ)) := by
      simpa only [Function.comp_def] using
        (hasCompactSupport_iteratedDeriv_realTest hφc n).comp_left
          (g := Complex.ofReal) Complex.ofReal_zero
    have hcs' : HasCompactSupport (fun t => ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ)) := by
      simpa only [Function.comp_def] using
        (hasCompactSupport_iteratedDeriv_realTest hφc (n + 1)).comp_left
          (g := Complex.ofReal) Complex.ofReal_zero
    have hcont : Continuous (fun t => ((iteratedDeriv n φ t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ.continuous_iteratedDeriv n (by simp))
    have hcont' : Continuous (fun t => ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ.continuous_iteratedDeriv (n + 1) (by simp))
    have hi0 : Integrable (fun t => ((iteratedDeriv n φ t : ℝ) : ℂ) * f t) :=
      (hcont.mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_right
    have hi1 : Integrable (fun t => ((iteratedDeriv n φ t : ℝ) : ℂ) * deriv f t) :=
      (hcont.mul (hf.continuous_deriv (by simp))).integrable_of_hasCompactSupport
        hcs.mul_right
    have hi2 : Integrable (fun t => ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ) * f t) :=
      (hcont'.mul hf.continuous).integrable_of_hasCompactSupport hcs'.mul_right
    have hGu : ∀ x, HasDerivAt (fun t => ((iteratedDeriv n φ t : ℝ) : ℂ))
        (((iteratedDeriv (n + 1) φ x : ℝ) : ℂ)) x := by
      intro x
      have hd : HasDerivAt (iteratedDeriv n φ) (iteratedDeriv (n + 1) φ x) x := by
        rw [iteratedDeriv_succ]
        exact (((hφ.of_le (by simp)).differentiable_iteratedDeriv' n).differentiableAt).hasDerivAt
      exact hd.ofReal_comp
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun t => ((iteratedDeriv n φ t : ℝ) : ℂ))
      (v := f)
      (u' := fun t => ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ))
      (v' := deriv f)
      (fun x _ => hGu x)
      (fun x _ => (hf.differentiable (by simp)).differentiableAt.hasDerivAt)
      hi1 hi2 hi0
    have hIBP : (∫ t : ℝ, ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ) * f t) =
        - ∫ t : ℝ, ((iteratedDeriv n φ t : ℝ) : ℂ) * deriv f t := by
      rw [hibp]; simp
    have hih := ih (deriv f) hf'
    have hInt : (∫ t : ℝ, φ t • iteratedDeriv n (deriv f) t) =
        ∫ t : ℝ, φ t • iteratedDeriv (n + 1) f t := by
      rw [← iteratedDeriv_succ']
    calc
      (∫ t : ℝ, ((iteratedDeriv (n + 1) φ t : ℝ) : ℂ) * f t)
          = - ∫ t : ℝ, ((iteratedDeriv n φ t : ℝ) : ℂ) * deriv f t := hIBP
      _ = - ((-1 : ℂ) ^ n * ∫ t : ℝ, φ t • iteratedDeriv n (deriv f) t) := by
            rw [hih]
      _ = (-1 : ℂ) ^ (n + 1) * ∫ t : ℝ, φ t • iteratedDeriv (n + 1) f t := by
            rw [hInt, pow_succ]; ring

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Topology

private theorem schwartz_iteratedDeriv (k : SchwartzMap ℝ ℂ) (n : ℕ) :
    ∃ K : SchwartzMap ℝ ℂ, (K : ℝ → ℂ) = iteratedDeriv n k := by
  induction n with
  | zero => exact ⟨k, by simp⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨SchwartzMap.derivCLM ℝ ℂ K, ?_⟩
    ext t
    rw [SchwartzMap.derivCLM_apply, iteratedDeriv_succ, ← hK]

private theorem weighted_translates_integrable
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w k : ℝ → ℂ)
    (hw : Integrable w μ) (hk : Integrable k) :
    Integrable (fun p : ℝ × ℝ => w p.1 * k (p.2 - p.1)) (μ.prod volume) := by
  have hT : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
      (μ.prod volume) (μ.prod volume) := by
    have h := (MeasurePreserving.id μ).skew_product
      (measurable_snd.sub measurable_fst)
      (Filter.Eventually.of_forall fun s =>
        (measurePreserving_add_right volume (-s)).map_eq)
    simpa only [id_eq, sub_eq_add_neg] using h
  exact hT.integrable_comp_of_integrable (hw.mul_prod hk)

private theorem weighted_translates_pairing
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w k : ℝ → ℂ)
    (hw : Integrable w μ) (hk : Integrable k)
    (φ : ℝ → ℂ) (hφ : Continuous φ) (hb : ∃ C : ℝ, ∀ t, ‖φ t‖ ≤ C) :
    (∫ t : ℝ, (∫ s : ℝ, w s * k (t - s) ∂μ) * φ t) =
      ∫ s : ℝ, w s * (∫ t : ℝ, k (t - s) * φ t) ∂μ := by
  obtain ⟨C, hC⟩ := hb
  have hi := (weighted_translates_integrable μ w k hw hk).mul_bdd
    (hφ.measurable.comp measurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hC p.2)
  have hs := integral_integral_swap
    (f := fun s t : ℝ => (w s * k (t - s)) * φ t) hi
  simpa only [Function.uncurry_def, ← integral_mul_const, ← integral_const_mul,
    mul_assoc] using hs.symm

theorem schwartzTensor_log_pushforward_integrable_weak_derivative
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (σ : ℝ) (hσ : 0 < σ) (n : ℕ) :
    ∃ q : ℝ → ℂ, Integrable q ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ y : (SLocalProduct F S)ˣ,
          (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
            ((iteratedDeriv n φ (Real.log (ProbeWeight.modulus F S y)) : ℝ) : ℂ) ∂ν) =
          (-1 : ℂ) ^ n * ∫ t : ℝ, φ t • q t := by
  obtain ⟨μ, hμ, w, k, hw, hk, hpair⟩ :=
    ProbeSheetLogDensityRegularity.schwartzTensor_log_pushforward_radial_factorization
      S ν hν h hh σ hσ
  letI : IsFiniteMeasure μ := hμ
  have hkernel : ∃ K : SchwartzMap ℝ ℂ, (K : ℝ → ℂ) = k := by
    rcases hk with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · obtain ⟨K, hK⟩ :=
        ProbeSheetLogDensityRegularity.real_signed_log_kernel_isSchwartz g σ hσ
      exact ⟨K, funext hK⟩
    · obtain ⟨K, hK⟩ :=
        ProbeSheetLogDensityRegularity.complex_angular_log_kernel_isSchwartz g σ hσ
      exact ⟨K, funext hK⟩
  obtain ⟨K, rfl⟩ := hkernel
  obtain ⟨Kn, hKn⟩ := schwartz_iteratedDeriv K n
  refine ⟨(fun t => ∫ s : ℝ, w s * Kn (t - s) ∂μ),
    (weighted_translates_integrable μ w Kn hw Kn.integrable).integral_prod_right, ?_⟩
  intro φ hφ hφc
  have hc : HasCompactSupport (iteratedDeriv n φ) := by
    clear hKn
    induction n with
    | zero => simpa using hφc
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hcont := hφ.continuous_iteratedDeriv n (by simp)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
  have he := hpair (fun t => ((iteratedDeriv n φ t : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hcont)
    ⟨C, fun t => by simpa using hC t⟩
  rw [weighted_translates_pairing μ w K hw K.integrable
    (fun t => ((iteratedDeriv n φ t : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hcont)
    ⟨C, fun t => by simpa using hC t⟩] at he
  obtain ⟨D, hD⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have he' := weighted_translates_pairing μ w Kn hw Kn.integrable
    (fun t => (φ t : ℂ)) (Complex.continuous_ofReal.comp hφ.continuous)
    ⟨D, fun t => by simpa using hD t⟩
  simp only [Complex.real_smul] at ⊢
  simp_rw [mul_comm (↑(φ _) : ℂ)]
  rw [he, he', ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => by
    have hks : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => K (t - s)) :=
      (K.smooth (⊤ : ℕ∞)).comp (contDiff_id.sub contDiff_const)
    have hibp := integral_iteratedDeriv_test_mul (fun t => K (t - s)) hks n φ hφ hφc
    rw [iteratedDeriv_comp_sub_const, ← hKn] at hibp
    simp only [Complex.real_smul] at hibp
    simp_rw [mul_comm (K (_ - s))]
    rw [hibp]
    simp_rw [mul_comm (Kn (_ - s))]
    ring

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

set_option maxHeartbeats 800000

theorem iteratedDeriv_integrable_of_test_pairing
    (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ)
    (q : ℝ → ℂ) (hq : Integrable q)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ t : ℝ, φ t • iteratedDeriv n f t) = ∫ t : ℝ, φ t • q t) :
    Integrable (iteratedDeriv n f) := by
  have hc : Continuous (iteratedDeriv n f) :=
    hf.continuous_iteratedDeriv n (by simp)
  have he : iteratedDeriv n f =ᵐ[volume] q :=
    ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable hq.locallyIntegrable htest
  exact hq.congr he.symm

theorem schwartzTensor_log_density_iteratedDeriv_integrable
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (a b : ℝ)
    (p : ℝ → ℝ → ℂ) (hp : IsLogMellinDensity S ν h a b p)
    (σ : ℝ) (hσ : σ ∈ Set.Icc a b) (hσpos : 0 < σ) (n : ℕ) :
    Integrable (iteratedDeriv n (p σ)) := by
  by_cases hn : n = 0
  · subst n
    simpa only [iteratedDeriv_zero] using hp.2.1 σ hσ
  · obtain ⟨q, hq, hweak⟩ :=
      schwartzTensor_log_pushforward_integrable_weak_derivative S ν hν h hh σ hσpos n
    apply iteratedDeriv_integrable_of_test_pairing (p σ) (hp.1 σ hσ) n q hq
    intro φ hφ hφc
    have hpair : (-1 : ℂ) ^ n * (∫ t : ℝ, φ t • iteratedDeriv n (p σ) t) =
        (-1 : ℂ) ^ n * (∫ t : ℝ, φ t • q t) := by
      calc
        _ = ∫ t : ℝ, ((iteratedDeriv n φ t : ℝ) : ℂ) * p σ t :=
          (integral_iteratedDeriv_test_mul (p σ) (hp.1 σ hσ) n φ hφ hφc).symm
        _ = ∫ y : (SLocalProduct F S)ˣ,
            (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
              ((iteratedDeriv n φ (Real.log (ProbeWeight.modulus F S y)) : ℝ) : ℂ) ∂ν :=
          (hp.iteratedDeriv_test_identity σ hσ n φ hφ hφc).symm
        _ = _ := hweak φ hφ hφc
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) hpair

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.VerticalStripRapidDecay
section






section

namespace DedekindZetaZeroFree.ProbeSheetVerticalDecay
noncomputable section
open MeasureTheory

theorem uniform_oscillatory_integral_rapid_decay
    {P : Type*} (s : Set P) (p : P → ℝ → ℂ)
    (hsmooth : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (p i))
    (hintegrable : ∀ i ∈ s, ∀ n : ℕ, Integrable (iteratedDeriv n (p i)))
    (hbound : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ i ∈ s,
      (∫ t : ℝ, ‖iteratedDeriv n (p i) t‖) ≤ D)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ s, ∀ τ : ℝ,
      ‖∫ t : ℝ, p i t * Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))‖ ≤
        C * (1 + |τ|) ^ (-B) := by
  obtain ⟨n, hn⟩ := exists_nat_ge B
  obtain ⟨D₀, hD₀, h₀⟩ := hbound 0
  obtain ⟨Dₙ, hDₙ, hₙ⟩ := hbound n
  refine ⟨2 ^ n * (D₀ + Dₙ), by positivity, ?_⟩
  intro i hi τ
  let w : ℝ := -τ / (2 * Real.pi)
  let F : ℂ := FourierTransform.fourier (p i) w
  have heq : F = ∫ t : ℝ, p i t *
      Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) := by
    rw [show F = FourierTransform.fourier (p i) w from rfl,
      Real.fourier_real_eq_integral_exp_smul]
    congr 1
    funext t
    rw [smul_eq_mul, mul_comm]
    congr 1
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    dsimp [w]
    push_cast
    field_simp
    <;> ring
  have hzero : ‖F‖ ≤ D₀ := by
    calc
      ‖F‖ ≤ ∫ t : ℝ, ‖p i t‖ := by
        rw [heq]
        apply (norm_integral_le_integral_norm _).trans
        apply le_of_eq
        congr 1
        funext t
        simp [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
      _ ≤ D₀ := by simpa using h₀ i hi
  have hderiv := congrFun (Real.fourier_iteratedDeriv (hsmooth i hi)
    (fun k _ => hintegrable i hi k) (n := n) (by simp)) w
  have hweight : |τ| ^ n * ‖F‖ ≤ Dₙ := by
    have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (w : ℂ))‖ = |τ| := by
      have hid : 2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) =
          -Complex.I * (τ : ℂ) := by
        have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        dsimp [w]
        push_cast
        field_simp
        <;> ring
      rw [hid]
      simp [norm_mul]
    calc
      |τ| ^ n * ‖F‖ = ‖FourierTransform.fourier (iteratedDeriv n (p i)) w‖ := by
        rw [hderiv, norm_smul, norm_pow, hnorm]
      _ ≤ ∫ t : ℝ, ‖iteratedDeriv n (p i) t‖ := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        apply (norm_integral_le_integral_norm _).trans
        apply le_of_eq
        congr 1
        funext t
        simp [norm_smul, Complex.norm_exp, Complex.mul_re]
      _ ≤ Dₙ := hₙ i hi
  have hpoly : (1 + |τ|) ^ n * ‖F‖ ≤ 2 ^ n * (D₀ + Dₙ) := by
    by_cases ht : |τ| ≤ 1
    · calc
        (1 + |τ|) ^ n * ‖F‖ ≤ 2 ^ n * ‖F‖ := by
          gcongr
          linarith
        _ ≤ 2 ^ n * (D₀ + Dₙ) := by gcongr; linarith
    · have ht' : 1 ≤ |τ| := le_of_lt (lt_of_not_ge ht)
      calc
        (1 + |τ|) ^ n * ‖F‖ ≤ (2 * |τ|) ^ n * ‖F‖ := by
          gcongr
          linarith
        _ = 2 ^ n * (|τ| ^ n * ‖F‖) := by rw [mul_pow]; ring
        _ ≤ 2 ^ n * (D₀ + Dₙ) := by gcongr; linarith
  have hpos : 0 < 1 + |τ| := by positivity
  have hnat : ‖F‖ ≤ (2 ^ n * (D₀ + Dₙ)) * (1 + |τ|) ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hpos n)).2 (by simpa [mul_comm] using hpoly)
  rw [← heq]
  apply hnat.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg τ]) (by linarith)

end
end DedekindZetaZeroFree.ProbeSheetVerticalDecay

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

private theorem probeModulus_pos
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (y : (SLocalProduct F S)ˣ) :
    0 < ProbeWeight.modulus F S y := by
  obtain ⟨ha, hb⟩ := Prod.isUnit_iff.mp y.isUnit
  unfold ProbeWeight.modulus
  apply mul_pos
  · apply Finset.prod_pos
    intro v _
    exact pow_pos (norm_pos_iff.mpr (isUnit_iff_ne_zero.mp (Pi.isUnit_iff.mp ha v))) _
  · apply Finset.prod_pos
    intro v _
    exact norm_pos_iff.mpr (isUnit_iff_ne_zero.mp (Pi.isUnit_iff.mp hb v))

private theorem modulus_cpow_split
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (y : (SLocalProduct F S)ˣ)
    (σ τ : ℝ) :
    (ProbeWeight.modulus F S y : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * Complex.I) =
      (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ) * (Real.log (ProbeWeight.modulus F S y) : ℂ)) := by
  have hpos := probeModulus_pos S y
  have hne : (ProbeWeight.modulus F S y : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hpos
  have hτ : (ProbeWeight.modulus F S y : ℂ) ^ ((τ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (τ : ℂ) * (Real.log (ProbeWeight.modulus F S y) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hne, (Complex.ofReal_log hpos.le).symm]
    congr 1
    ring
  rw [Complex.cpow_add (σ : ℂ) ((τ : ℂ) * Complex.I) hne, hτ]

theorem log_disintegration_fourier_identity
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (h : SLocalProduct F S → ℂ) (a b : ℝ)
    (p : ℝ → ℝ → ℂ) (hp : IsLogMellinDensity S ν h a b p) :
    ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      (∫ y : (SLocalProduct F S)ˣ, h y.val *
        (ProbeWeight.modulus F S y : ℂ) ^
          ((σ : ℂ) + (τ : ℂ) * Complex.I) ∂ν) =
      ∫ t : ℝ, p σ t * Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ)) := by
  intro σ hσ τ
  have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))) := by
    fun_prop
  have hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))‖ ≤ C := by
    refine ⟨1, fun t => ?_⟩
    rw [Complex.norm_exp]
    have hre : (Complex.I * (τ : ℂ) * (t : ℂ)).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hkey := hp.2.2 σ hσ
    (fun t : ℝ => Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))) hcont hbdd
  rw [← hkey]
  apply integral_congr_ae
  filter_upwards with y
  rw [modulus_cpow_split S y σ τ]
  ring

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open MeasureTheory

theorem derivative_envelopes_uniform_L1
    (p : ℝ → ℝ → ℂ) (K : Set ℝ)
    (hp : ∀ σ ∈ K, ContDiff ℝ (⊤ : ℕ∞) (p σ))
    (hM : ∀ n : ℕ, ∃ M : ℝ → ℝ,
      Integrable M ∧ (∀ t, 0 ≤ M t) ∧
      ∀ σ ∈ K, ∀ t, ‖iteratedDeriv n (p σ) t‖ ≤ M t) :
    (∀ σ ∈ K, ∀ n : ℕ, Integrable (iteratedDeriv n (p σ))) ∧
    (∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ σ ∈ K,
      (∫ t : ℝ, ‖iteratedDeriv n (p σ) t‖) ≤ D) := by
  have hI : ∀ σ ∈ K, ∀ n : ℕ, Integrable (iteratedDeriv n (p σ)) := by
    intro σ hσ n
    obtain ⟨M, hMint, hMpos, hbound⟩ := hM n
    apply hMint.mono ((hp σ hσ).continuous_iteratedDeriv n (by simp)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hMpos t)] using hbound σ hσ t
  refine ⟨hI, ?_⟩
  intro n
  obtain ⟨M, hMint, hMpos, hbound⟩ := hM n
  refine ⟨∫ t : ℝ, M t, integral_nonneg hMpos, ?_⟩
  intro σ hσ
  exact integral_mono (hI σ hσ n).norm hMint (hbound σ hσ)

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open MeasureTheory

private theorem verticalStrip_complexExpWeight_iteratedDeriv (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (Real.exp (c * t) : ℂ)) =
      fun t => (c : ℂ) ^ n * (Real.exp (c * t) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd := (((hasDerivAt_id t).const_mul c).exp.ofReal_comp).const_mul
      ((c : ℂ) ^ n)
    convert hd.deriv using 1 <;>
      simp only [pow_succ, Complex.ofReal_mul, id_eq, mul_one] <;> ring

private theorem verticalStrip_nonpositiveExpWeight_derivative_bound
    (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (c D : ℝ) (hD : |c| ≤ D) (n : ℕ) (t : ℝ) (ht : c * t ≤ 0) :
    ‖iteratedDeriv n (fun t => (Real.exp (c * t) : ℂ) * f t) t‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D ^ i *
        ‖iteratedDeriv (n - i) f t‖ := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.exp (c * t) : ℂ)) := by
    have he : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (c * t)) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp he
  rw [iteratedDeriv_fun_mul (hw.of_le (by simp)).contDiffAt
    (hf.of_le (by simp)).contDiffAt]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [verticalStrip_complexExpWeight_iteratedDeriv]
  simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (c * t) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr ht
  have hpow : |c| ^ i ≤ D ^ i := pow_le_pow_left₀ (abs_nonneg c) hD i
  calc
    (n.choose i : ℝ) * (|c| ^ i * Real.exp (c * t)) *
        ‖iteratedDeriv (n - i) f t‖ ≤
      (n.choose i : ℝ) * (D ^ i * 1) * ‖iteratedDeriv (n - i) f t‖ := by
        have hD0 : 0 ≤ D := (abs_nonneg c).trans hD
        gcongr
    _ = _ := by ring

theorem exponential_family_derivative_envelope
    (a b : ℝ) (hab : a ≤ b) (p : ℝ → ℝ → ℂ) (n : ℕ)
    (hp : ∀ σ ∈ Set.Icc a b, ContDiff ℝ (⊤ : ℕ∞) (p σ))
    (hshift : ∀ σ ∈ Set.Icc a b, ∀ τ ∈ Set.Icc a b,
      p σ = fun t => (Real.exp ((σ - τ) * t) : ℂ) * p τ t)
    (ha : ∀ k ≤ n, Integrable (iteratedDeriv k (p a)))
    (hb : ∀ k ≤ n, Integrable (iteratedDeriv k (p b))) :
    ∃ M : ℝ → ℝ, Integrable M ∧ (∀ t, 0 ≤ M t) ∧
      ∀ σ ∈ Set.Icc a b, ∀ t, ‖iteratedDeriv n (p σ) t‖ ≤ M t := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  let C : ℕ → ℝ := fun i => (n.choose i : ℝ) * (b - a) ^ i
  let M : ℝ → ℝ := fun t => ∑ i ∈ Finset.range (n + 1), C i *
    (‖iteratedDeriv (n - i) (p a) t‖ + ‖iteratedDeriv (n - i) (p b) t‖)
  have hC (i : ℕ) : 0 ≤ C i :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hab) i)
  refine ⟨M, ?_, ?_, ?_⟩
  · exact integrable_finsetSum _ fun i hi =>
      ((ha (n - i) (Nat.sub_le _ _)).norm.add
        (hb (n - i) (Nat.sub_le _ _)).norm).const_mul (C i)
  · intro t
    exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hC i) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro σ hσ t
    by_cases ht : t ≤ 0
    · rw [hshift σ hσ a ha_mem]
      have hD : |σ - a| ≤ b - a := by
        rw [abs_of_nonneg (sub_nonneg.mpr hσ.1)]; linarith [hσ.2]
      apply (verticalStrip_nonpositiveExpWeight_derivative_bound (p a) (hp a ha_mem) (σ - a) (b - a)
        hD n t (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ.1) ht)).trans
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (hC i)
    · rw [hshift σ hσ b hb_mem]
      have hD : |σ - b| ≤ b - a := by
        rw [abs_of_nonpos (sub_nonpos.mpr hσ.2)]; linarith [hσ.1]
      apply (verticalStrip_nonpositiveExpWeight_derivative_bound (p b) (hp b hb_mem) (σ - b) (b - a)
        hD n t (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hσ.2)
          (le_of_not_ge ht))).trans
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (hC i)

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
private lemma modulus_positive {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (y : (SLocalProduct F S)ˣ) :
    0 < ProbeWeight.modulus F S y := by
  apply mul_pos
  · apply Finset.prod_pos
    intro v _
    exact pow_pos (Units.norm_pos (Units.map
      ((Pi.evalMonoidHom (fun v : InfinitePlace F => v.Completion) v).comp
        (MonoidHom.fst _ _)) y)) _
  · apply Finset.prod_pos
    intro v _
    have hz : y.val.2 v ≠ 0 := by
      intro hz
      have he := congrArg (fun x : SLocalProduct F S => x.2 v) y.val_inv
      change y.val.2 v * y.inv.2 v = 1 at he
      rw [hz, zero_mul] at he
      exact zero_ne_one he
    exact norm_pos_iff.mpr hz

private lemma weight_shift (r σ τ : ℝ) (hr : 0 < r) :
    (r : ℂ) ^ (σ : ℂ) * (Real.exp ((τ - σ) * Real.log r) : ℂ) =
      (r : ℂ) ^ (τ : ℂ) := by
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le, ← Complex.ofReal_mul, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem logMellinDensity_parameter_shift
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (h : SLocalProduct F S → ℂ) (a b : ℝ)
    (p : ℝ → ℝ → ℂ) (hp : IsLogMellinDensity S ν h a b p)
    (σ τ : ℝ) (hσ : σ ∈ Set.Icc a b) (hτ : τ ∈ Set.Icc a b) :
    p τ = fun t => (Real.exp ((τ - σ) * t) : ℂ) * p σ t := by
  have hw : Continuous (fun t : ℝ => (Real.exp ((τ - σ) * t) : ℂ)) := by fun_prop
  apply MeasureTheory.Measure.eq_of_ae_eq (μ := volume) _
    (hp.1 τ hτ).continuous (hw.mul (hp.1 σ hσ).continuous)
  apply ae_eq_of_integral_contDiff_smul_eq (hp.2.1 τ hτ).locallyIntegrable
    (hw.mul (hp.1 σ hσ).continuous).locallyIntegrable
  intro g hg hgc
  have hc : Continuous (fun t => (g t : ℂ)) := Complex.continuous_ofReal.comp hg.continuous
  have hgcC : HasCompactSupport (fun t => (g t : ℂ)) := by
    exact hgc.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have hcb : ∃ C : ℝ, ∀ t, ‖(g t : ℂ)‖ ≤ C := by
    simpa only [Complex.norm_real] using hgc.exists_bound_of_continuous hg.continuous
  have htestc : Continuous (fun t => (Real.exp ((τ - σ) * t) : ℂ) * (g t : ℂ)) :=
    hw.mul hc
  have htestb : ∃ C : ℝ, ∀ t, ‖(Real.exp ((τ - σ) * t) : ℂ) * (g t : ℂ)‖ ≤ C :=
    (hgcC.mul_left).exists_bound_of_continuous htestc
  have ht := hp.2.2 τ hτ (fun t => (g t : ℂ)) hc hcb
  have hs := hp.2.2 σ hσ
    (fun t => (Real.exp ((τ - σ) * t) : ℂ) * (g t : ℂ)) htestc htestb
  have he : (∫ y : (SLocalProduct F S)ˣ,
      (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (τ : ℂ)) *
        (g (Real.log (ProbeWeight.modulus F S y)) : ℂ) ∂ν) =
    ∫ y : (SLocalProduct F S)ˣ,
      (h y.val * (ProbeWeight.modulus F S y : ℂ) ^ (σ : ℂ)) *
        ((Real.exp ((τ - σ) * Real.log (ProbeWeight.modulus F S y)) : ℂ) *
          (g (Real.log (ProbeWeight.modulus F S y)) : ℂ)) ∂ν := by
    apply integral_congr_ae
    filter_upwards with y
    rw [← weight_shift _ σ τ (modulus_positive S y)]
    ring
  rw [ht, hs] at he
  simpa only [Complex.real_smul, Pi.mul_apply, mul_comm, mul_left_comm, mul_assoc] using he

theorem schwartzTensor_log_density_derivative_envelopes
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ)
    (hh : ProbeSheetVerticalDecay.IsSchwartzTensor F S h)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (p : ℝ → ℝ → ℂ) (hp : IsLogMellinDensity S ν h a b p) :
    ∀ n : ℕ, ∃ M : ℝ → ℝ,
      Integrable M ∧ (∀ t, 0 ≤ M t) ∧
      ∀ σ ∈ Set.Icc a b, ∀ t, ‖iteratedDeriv n (p σ) t‖ ≤ M t := by
  intro n
  apply exponential_family_derivative_envelope a b hab p n hp.1
  · intro σ hσ τ hτ
    exact logMellinDensity_parameter_shift S ν h a b p hp τ σ hτ hσ
  · intro k _
    exact schwartzTensor_log_density_iteratedDeriv_integrable S ν hν h hh
      a b p hp a ⟨le_rfl, hab⟩ ha k
  · intro k _
    exact schwartzTensor_log_density_iteratedDeriv_integrable S ν hν h hh
      a b p hp b ⟨hab, le_rfl⟩ (lt_of_lt_of_le ha hab) k

end
end DedekindZetaZeroFree.ProbeSheetLogDensity

end

section

namespace DedekindZetaZeroFree.ProbeSheetVerticalDecay
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

theorem schwartzTensor_log_mellin_density
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν)
    (h : SLocalProduct F S → ℂ) (hh : IsSchwartzTensor F S h)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ p : ℝ → ℝ → ℂ,
      (∀ σ ∈ Set.Icc a b, ContDiff ℝ (⊤ : ℕ∞) (p σ)) ∧
      (∀ σ ∈ Set.Icc a b, ∀ n : ℕ, Integrable (iteratedDeriv n (p σ))) ∧
      (∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ σ ∈ Set.Icc a b,
        (∫ t : ℝ, ‖iteratedDeriv n (p σ) t‖) ≤ D) ∧
      (∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
        (∫ y : (SLocalProduct F S)ˣ, h y.val *
          (ProbeWeight.modulus F S y : ℂ) ^
            ((σ : ℂ) + (τ : ℂ) * Complex.I) ∂ν) =
        ∫ t : ℝ, p σ t * Complex.exp (Complex.I * (τ : ℂ) * (t : ℂ))) := by
  obtain ⟨p, hp⟩ :=
    ProbeSheetLogDensity.schwartzTensor_smooth_log_disintegration
      S ν hν h hh a b ha hab
  have hM := ProbeSheetLogDensity.schwartzTensor_log_density_derivative_envelopes
    S ν hν h hh a b ha hab p hp
  obtain ⟨hint, hbound⟩ :=
    ProbeSheetLogDensity.derivative_envelopes_uniform_L1 p (Set.Icc a b) hp.1 hM
  exact ⟨p, hp.1, hint, hbound,
    ProbeSheetLogDensity.log_disintegration_fourier_identity S ν h a b p hp⟩

end
end DedekindZetaZeroFree.ProbeSheetVerticalDecay

end

section
namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

theorem fourier_mellin_rapid_on_strip
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    (a b B : ℝ) (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖ProbeWeight.fourierMellin F A.Sf e μ ν W0
        ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B) := by
  have hfourier := ProbeSheetVerticalDecay.fourier_isSchwartzTensor
    A.Sf e he hne μ hμ W0 hW0 hcompact
  obtain ⟨p, hsmooth, hintegrable, hbound, hidentity⟩ :=
    ProbeSheetVerticalDecay.schwartzTensor_log_mellin_density A.Sf ν hν
      (ProbeWeight.fourier F A.Sf e μ W0) hfourier a b ha hab
  obtain ⟨C, hC, hdecay⟩ :=
    ProbeSheetVerticalDecay.uniform_oscillatory_integral_rapid_decay
      (Set.Icc a b) p hsmooth hintegrable hbound B hB
  refine ⟨C, hC, ?_⟩
  intro σ hσ τ
  rw [ProbeWeight.fourierMellin, hidentity σ hσ τ]
  exact hdecay σ hσ τ

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LogarithmicDerivativeContinuity
section







namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory NumberField.InfinitePlace
variable {F : Type} [Field F] [NumberField F]

namespace DerivativeContinuityProof
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local instance (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
local instance (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩

 def mixedHomeo (F : Type) [Field F] [NumberField F] : InfiniteAdeleRing F ≃ₜ mixedEmbedding.mixedSpace F :=
  (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace F => IsReal v)
    (fun v => v.Completion)).trans
    ((Homeomorph.prodCongr
      (Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph))
      ((Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph)).trans
        (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
          (Equiv.subtypeEquivRight (fun _ => InfinitePlace.not_isReal_iff_isComplex))))))
 def coord (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SLocalProduct F S ≃ₜ+ (mixedEmbedding.mixedSpace F × ((v : S) → v.val.adicCompletion F)) where
  toAddEquiv := ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toAddEquiv).prodCongr (AddEquiv.refl _)
  continuous_toFun := ((mixedHomeo F).prodCongr (Homeomorph.refl _)).continuous
  continuous_invFun := ((mixedHomeo F).prodCongr (Homeomorph.refl _)).symm.continuous

private lemma archPhase_coordinates {F : Type} [Field F] [NumberField F]
    (x : InfiniteAdeleRing F) :
    ProbeAdditive.archPhase F x =
      (∏ v : {v : InfinitePlace F // v.IsReal},
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * (InfiniteAdeleRing.ringEquiv_mixedSpace F x).1 v))) *
      ∏ v : {v : InfinitePlace F // v.IsComplex},
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * ((InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 v).re)) := by
  unfold ProbeAdditive.archPhase
  rw [Finset.mul_sum, Complex.exp_sum]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace F => v.IsReal)]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    simp only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
      ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply v.2,
      Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · apply Fintype.prod_equiv
      (Equiv.subtypeEquivRight (fun _ => InfinitePlace.not_isReal_iff_isComplex))
    intro v
    rfl

private lemma local_schwartz_transforms
    (fR : SchwartzMap ℝ ℂ) (fC : SchwartzMap ℂ ℂ) :
    (∃ g : SchwartzMap ℝ ℂ, ∀ y,
      g y = ∫ x : ℝ, fR x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 * (-x * y)))) ∧
    (∃ g : SchwartzMap ℂ ℂ, ∀ y,
      g y = ∫ x : ℂ, fC x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 * (-x * y).re))) := by
  obtain ⟨gR, hgR⟩ := ArchSelfDual.realFourier_schwartz fR
  obtain ⟨gC, hgC⟩ := ArchSelfDual.complexTraceFourier_schwartz fC
  constructor
  · refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      ((LinearEquiv.smulOfNeZero ℝ ℝ 2 (by norm_num)).toContinuousLinearEquiv) gR, ?_⟩
    intro y
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      LinearEquiv.coe_toContinuousLinearEquiv, LinearEquiv.smulOfNeZero_apply, smul_eq_mul,
      hgR, ArchSelfDual.realFourier, ArchSelfDual.realMeasure]
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    change ((-2 * Real.pi * (x * (2 * y)) : ℝ) : ℂ) * Complex.I = _
    push_cast
    ring
  · refine ⟨(2 : ℂ)⁻¹ • gC, ?_⟩
    intro y
    simp only [SchwartzMap.smul_apply, hgC, ArchSelfDual.complexTraceFourier_eq_integral,
      ArchSelfDual.complexMeasure, integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
    simp only [Complex.real_smul, Complex.ofReal_ofNat]
    rw [← mul_assoc]
    norm_num
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    ring

 def ContinuousSchwartzTensor (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : SLocalProduct F S → ℂ) : Prop :=
  ∃ (c : ℂ)
    (gReal : (v : {v : InfinitePlace F // v.IsReal}) → SchwartzMap ℝ ℂ)
    (gComplex : (v : {v : InfinitePlace F // v.IsComplex}) → SchwartzMap ℂ ℂ)
    (gFinite : (v : ↥S) → v.val.adicCompletion F → ℂ),
    (∀ v, Continuous (gFinite v)) ∧
    ∀ x, h x = c *
      ((∏ v, gReal v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 v)) *
       (∏ v, gComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
       ∏ v : ↥S, gFinite v (x.2 v))

private theorem fourier_tensor
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (μ : @Measure (SLocalProduct F S) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F S) _ _ (borel _) μ)
    (W : SLocalProduct F S → ℂ)
    (hW : ProbeWeight.IsAnnularTensor F S W)
    (hcompact : HasCompactSupport W) :
    ContinuousSchwartzTensor F S (ProbeWeight.fourier F S e μ W) := by
  classical
  letI : MeasurableSpace (SLocalProduct F S) := borel _
  letI : BorelSpace (SLocalProduct F S) := ⟨rfl⟩
  letI : μ.IsAddHaarMeasure := hμ
  obtain ⟨fR, fC, fF, hR, hC, hF, hW⟩ := hW
  let μf := fun v : S => Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v.val)
  letI (v : S) : SigmaCompactSpace (v.val.adicCompletion F) :=
    PoissonFinite.BallExpansion.finite_completion_sigmaCompact F v.val
  letI (v : S) : SigmaFinite (μf v) := inferInstance
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : S) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : S) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  let νr := Measure.pi (fun _ : {v : InfinitePlace F // v.IsReal} => (volume : Measure ℝ))
  let νc := Measure.pi (fun _ : {v : InfinitePlace F // v.IsComplex} => (volume : Measure ℂ))
  let ν := (νr.prod νc).prod (Measure.pi μf)
  let E := coord F S
  let μ' := Measure.map E μ
  letI : μ'.IsAddHaarMeasure := E.isAddHaarMeasure_map μ
  letI : ν.IsAddHaarMeasure := by dsimp [ν, νr, νc]; infer_instance
  have hμ' := Measure.isAddLeftInvariant_eq_smul μ' ν
  let a := μ'.addHaarScalarFactor ν
  have hr (v : {v : InfinitePlace F // v.IsReal}) :=
    (local_schwartz_transforms ((hR v).2.1.toSchwartzMap (hR v).1)
      (0 : SchwartzMap ℂ ℂ)).1
  have hc (v : {v : InfinitePlace F // v.IsComplex}) :=
    (local_schwartz_transforms (0 : SchwartzMap ℝ ℂ)
      ((hC v).2.1.toSchwartzMap (hC v).1)).2
  choose gR hgR using hr
  choose gC hgC using hc
  let gF := fun v : S => fun y => ∫ x, fF v x * (e v (-x * y) : ℂ) ∂μf v
  refine ⟨(a : ℂ), gR, gC, gF, ?_, ?_⟩
  · intro v
    change Continuous (fun y => ∫ x, fF v x * (e v (-x * y) : ℂ) ∂μf v)
    apply continuous_of_dominated (bound := fun x => ‖fF v x‖)
    · intro y
      exact ((hF v).1.continuous.mul
        (continuous_subtype_val.comp ((he v).comp
          (continuous_neg.mul continuous_const)))).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall fun x => by simp [norm_mul]
    · exact ((hF v).1.continuous.integrable_of_hasCompactSupport (hF v).2.1).norm
    · exact Filter.Eventually.of_forall fun x =>
        continuous_const.mul (continuous_subtype_val.comp
          ((he v).comp (continuous_const.mul continuous_id)))
  · intro y
    have hmap := integral_map_equiv (μ := μ) E.toHomeomorph.toMeasurableEquiv
      (fun x => W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y))
    have hi : ProbeWeight.fourier F S e μ W y =
        (a : ℂ) * ∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂ν := by
      unfold ProbeWeight.fourier
      have hmap' : (∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂μ') =
          ∫ x, W x * ProbeAdditive.phase F S e (-x * y) ∂μ := by
        change (∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂μ') =
          ∫ x, W (E.symm (E x)) * ProbeAdditive.phase F S e (-E.symm (E x) * y) ∂μ at hmap
        simpa only [ContinuousAddEquiv.symm_apply_apply] using hmap
      rw [← hmap', hμ']
      simp only [integral_smul_nnreal_measure, a, NNReal.smul_def, Complex.real_smul]
    rw [hi]
    congr 1
    have hfac (x : mixedEmbedding.mixedSpace F × ((v : S) → v.val.adicCompletion F)) :
        W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) =
        ((∏ v, fR v (x.1.1 v) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * (-x.1.1 v * (E y).1.1 v)))) *
         (∏ v, fC v (x.1.2 v) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * (-x.1.2 v * (E y).1.2 v).re)))) *
         ∏ v : S, fF v (x.2 v) * (e v (-x.2 v * y.2 v) : ℂ) := by
      rw [hW, ProbeAdditive.phase, archPhase_coordinates]
      have hx : InfiniteAdeleRing.ringEquiv_mixedSpace F (E.symm x).1 = x.1 := by
        exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x.1
      have hxy : InfiniteAdeleRing.ringEquiv_mixedSpace F (-E.symm x * y).1 =
          -x.1 * (E y).1 := by
        change InfiniteAdeleRing.ringEquiv_mixedSpace F (-(E.symm x).1 * y.1) = _
        rw [map_mul, map_neg, hx]
        rfl
      rw [hx, hxy]
      have hxf : (E.symm x).2 = x.2 := rfl
      simp only [hxf, Prod.fst_mul, Prod.snd_mul, Prod.fst_neg, Prod.snd_neg,
        Pi.mul_apply, Pi.neg_apply, Finset.prod_mul_distrib,
        Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    let kR := fun v (t : ℝ) => fR v t * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (2 * (-t * (E y).1.1 v)))
    let kC := fun v (t : ℂ) => fC v t * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (2 * (-t * (E y).1.2 v).re))
    let kF := fun v (t : v.val.adicCompletion F) => fF v t * (e v (-t * y.2 v) : ℂ)
    have hh : (∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂ν) =
        (∫ x, ((∏ v, kR v (x.1.1 v)) * ∏ v, kC v (x.1.2 v)) *
          ∏ v, kF v (x.2 v) ∂ν) := integral_congr_ae (Filter.Eventually.of_forall hfac)
    rw [hh]
    have hp := integral_prod_mul (μ := νr.prod νc) (ν := Measure.pi μf)
      (fun x => (∏ v, kR v (x.1 v)) * ∏ v, kC v (x.2 v))
      (fun x => ∏ v, kF v (x v))
    change (∫ x, ((∏ v, kR v (x.1.1 v)) * ∏ v, kC v (x.1.2 v)) *
        ∏ v, kF v (x.2 v) ∂(νr.prod νc).prod (Measure.pi μf)) = _
    rw [hp]
    have hp' := integral_prod_mul (μ := νr) (ν := νc)
      (fun x => ∏ v, kR v (x v)) (fun x => ∏ v, kC v (x v))
    rw [hp']
    have hpR := integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ)) kR
    have hpC := integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℂ)) kC
    have hpF := integral_fintype_prod_eq_prod (μ := μf) kF
    rw [hpR, hpC, hpF]
    simp only [hgR, hgC, gF, kR, kC, kF]
    rfl
 def complexEuler (g : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  (1 / 2 : ℝ) • SchwartzMap.bilinLeftCLM
    (ContinuousLinearMap.apply (E' := ℂ) ℝ ℂ).flip
    (Function.HasTemperateGrowth.id') (SchwartzMap.fderivCLM ℝ ℂ ℂ g)

@[simp] private theorem complexEuler_apply (g : SchwartzMap ℂ ℂ) (z : ℂ) :
    complexEuler g z = (1 / 2 : ℝ) • fderiv ℝ g z z := rfl

private theorem hasDerivAt_complexNormFlow (g : SchwartzMap ℂ ℂ) (z : ℂ) (u : ℝ) :
    HasDerivAt (fun v : ℝ => g ((Real.exp (v / 2) : ℂ) * z))
      (complexEuler g ((Real.exp (u / 2) : ℂ) * z)) u := by
  have h : HasDerivAt (fun v : ℝ => Real.exp (v / 2))
      (Real.exp (u / 2) / 2) u :=
    by simpa [div_eq_mul_inv] using ((hasDerivAt_id u).div_const 2).exp
  have hc := h.ofReal_comp.mul_const z
  have hd := g.differentiableAt.hasFDerivAt.comp_hasDerivAt u hc
  convert hd using 1
  · rfl
  · rw [complexEuler_apply, ← map_smul]
    congr 1
    simp [smul_eq_mul]
    ring

private theorem iteratedDeriv_complexNormFlow (g : SchwartzMap ℂ ℂ) (k : ℕ) (z : ℂ) (u : ℝ) :
    iteratedDeriv k (fun v : ℝ => g ((Real.exp (v / 2) : ℂ) * z)) u =
      ((complexEuler^[k]) g) ((Real.exp (u / 2) : ℂ) * z) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hf : iteratedDeriv k (fun v : ℝ => g ((Real.exp (v / 2) : ℂ) * z)) =
        fun v : ℝ => ((complexEuler^[k]) g) ((Real.exp (v / 2) : ℂ) * z) := funext ih
    rw [hf, (hasDerivAt_complexNormFlow ((complexEuler^[k]) g) z u).deriv,
      Function.iterate_succ_apply']
private theorem mixed_flow_complex (A : SArithmeticData F) (w : InfinitePlace F)
    (u : ℝ) (x : SLocalProduct F A.Sf) (v : {v : InfinitePlace F // v.IsComplex}) :
    (InfiniteAdeleRing.ringEquiv_mixedSpace F (complexNormFlowRaw A w u x).1).2 v =
      if v.val = w then (Real.exp (u / 2) : ℂ) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v
      else (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v := by
  change InfinitePlace.Completion.extensionEmbedding v.val
      (Function.update x.1 w
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
          (Real.exp (u / 2) : ℂ) * x.1 w) v.val) = _
  by_cases hv : v.val = w
  · subst w
    simp only [Function.update_self, ↓reduceIte]
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v.val))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place v.val)).symm
        (Real.exp (u / 2) : ℂ) * x.1 v.val) = _
    rw [map_mul, RingEquiv.apply_symm_apply]
    rfl
  · rw [Function.update_of_ne hv, if_neg hv]
    rfl

private theorem real_places_empty (A : SArithmeticData F) :
    IsEmpty {v : InfinitePlace F // v.IsReal} :=
  ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place v.val)) v.property⟩

private theorem tensor_flow_factor (A : SArithmeticData F) (w : InfinitePlace F)
    (g : (v : {v : InfinitePlace F // v.IsComplex}) → SchwartzMap ℂ ℂ)
    (u : ℝ) (x : SLocalProduct F A.Sf) :
    (∏ v, g v ((InfiniteAdeleRing.ringEquiv_mixedSpace F (complexNormFlowRaw A w u x).1).2 v)) =
      g ⟨w, A.complex_place w⟩ ((Real.exp (u / 2) : ℂ) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 ⟨w, A.complex_place w⟩) *
      ∏ v ∈ Finset.univ.erase ⟨w, A.complex_place w⟩,
        g v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨w, A.complex_place w⟩)]
  congr 1
  · rw [mixed_flow_complex]; simp
  · apply Finset.prod_congr rfl
    intro v hv
    have hne : v.val ≠ w := by
      intro h
      exact (Finset.mem_erase.mp hv).1 (Subtype.ext h)
    rw [mixed_flow_complex, if_neg hne]

 private theorem derivative_tensor (A : SArithmeticData F) (w : InfinitePlace F)
    (k : ℕ) (f : SLocalProduct F A.Sf → ℂ)
    (hf : ContinuousSchwartzTensor F A.Sf f) :
    ContinuousSchwartzTensor F A.Sf (logDerivativeRaw A w k f) := by
  obtain ⟨c, gr, gc, gf, hgf, hf⟩ := hf
  letI := real_places_empty A
  let v₀ : {v : InfinitePlace F // v.IsComplex} := ⟨w, A.complex_place w⟩
  let gc' := Function.update gc v₀ ((complexEuler^[k]) (gc v₀))
  refine ⟨c, gr, gc', gf, hgf, ?_⟩
  intro x
  have hflow : (fun u => f (complexNormFlowRaw A w u x)) =
      fun u => c * (gc v₀ ((Real.exp (u / 2) : ℂ) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v₀) *
        ∏ v ∈ Finset.univ.erase v₀,
          gc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
        ∏ v : ↥A.Sf, gf v (x.2 v) := by
    funext u
    rw [hf, tensor_flow_factor]
    simp [complexNormFlowRaw, v₀, mul_assoc]
  unfold logDerivativeRaw
  rw [hflow]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field,
    iteratedDeriv_complexNormFlow, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have hp : (∏ v, gc' v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) =
      ((complexEuler^[k]) (gc v₀)) ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v₀) *
      ∏ v ∈ Finset.univ.erase v₀, gc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
    simp only [gc', Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
  rw [hp]
  ring

private theorem tensor_continuous (A : SArithmeticData F)
    (f : SLocalProduct F A.Sf → ℂ) (hf : ContinuousSchwartzTensor F A.Sf f) :
    Continuous f := by
  obtain ⟨c, gr, gc, gf, hgf, hf⟩ := hf
  have hm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  rw [show f = _ from funext hf]
  apply Continuous.mul continuous_const
  apply Continuous.mul
  · apply Continuous.mul
    · apply continuous_finsetProd
      intro v hv
      exact (gr v).continuous.comp
        ((continuous_apply v).comp (continuous_fst.comp (hm.comp continuous_fst)))
    · apply continuous_finsetProd
      intro v hv
      exact (gc v).continuous.comp
        ((continuous_apply v).comp (continuous_snd.comp (hm.comp continuous_fst)))
  · apply continuous_finsetProd
    intro v hv
    exact (hgf v).comp ((continuous_apply v).comp continuous_snd)

end DerivativeContinuityProof

theorem raw_fourier_log_derivative_continuous
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (w : InfinitePlace F) (k : ℕ)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) :
    Continuous (logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)) := by
  exact DerivativeContinuityProof.tensor_continuous A _
    (DerivativeContinuityProof.derivative_tensor A w k _
      (DerivativeContinuityProof.fourier_tensor A.Sf e he μ hμ W0 hW0 hcompact))

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.NormSheetContinuityAndDifferentiation
section








section
set_option maxHeartbeats 1500000

namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds.SheetContinuityAtoms.Regularity
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]
local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _
local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

private theorem compact_phase_integral_contDiff
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (W d : X → ℂ) (c : X → ℝ) (hW : Continuous W) (hd : Continuous d)
    (hc : Continuous c) (hK : HasCompactSupport W) :
    ContDiff ℝ 1 (fun r : ℝ => ∫ x, W x * d x *
      Complex.exp ((c x * r : ℝ) * Complex.I) ∂μ) := by
  let f : ℝ → X → ℂ := fun r x => W x * d x *
    Complex.exp ((c x * r : ℝ) * Complex.I)
  let f' : ℝ → X → ℂ := fun r x => f r x * ((c x : ℂ) * Complex.I)
  have hf : Continuous (Function.uncurry f) := by
    dsimp [f]; fun_prop
  have hf' : Continuous (Function.uncurry f') := by
    dsimp [f', f]; fun_prop
  have hfs (r : ℝ) (x : X) (hx : x ∉ tsupport W) : f r x = 0 := by
    simp [f, image_eq_zero_of_notMem_tsupport hx]
  have hfs' (r : ℝ) (x : X) (hx : x ∉ tsupport W) : f' r x = 0 := by
    simp [f', hfs r x hx]
  have hi (r : ℝ) : Integrable (f r) μ := by
    apply (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    exact hK.mul_right.mul_right
  have hder (r : ℝ) (x : X) : HasDerivAt (fun r => f r x) (f' r x) r := by
    convert (((hasDerivAt_id r).const_mul (c x)).ofReal_comp.mul_const
      Complex.I).cexp.const_mul (W x * d x) using 1 <;> simp [f', f, mul_assoc]
  have hbound : Integrable (fun x => ‖W x‖ * ‖d x‖ * |c x|) μ := by
    apply (hW.norm.mul hd.norm |>.mul hc.abs).integrable_of_hasCompactSupport
    exact hK.norm.mul_right.mul_right
  have hdiff (r : ℝ) : HasDerivAt (fun r => ∫ x, f r x ∂μ) (∫ x, f' r x ∂μ) r := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (bound := fun x => ‖W x‖ * ‖d x‖ * |c x|)
      (Filter.univ_mem)
      (Filter.Eventually.of_forall fun r => (hi r).aestronglyMeasurable)
      (hi r) ((hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall ?_) hbound
      (Filter.Eventually.of_forall fun x r _ => hder r x)).2
    intro x r _
    simp only [f', f, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I]
    exact le_rfl
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r => (hdiff r).differentiableAt, ?_⟩
  have heq : deriv (fun r => ∫ x, f r x ∂μ) = fun r => ∫ x, f' r x ∂μ :=
    funext fun r => (hdiff r).deriv
  rw [heq]
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support hK
    hf'.continuousOn (fun r x _ hx => hfs' r x hx))

theorem fourier_log_radial_contDiff
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (W0 : SLocalProduct F A.Sf → ℂ) (hW0 : Continuous W0)
    (hcompact : HasCompactSupport W0) (T₀ : ℝ) (hT₀ : 0 < T₀) (t : A.G1) :
    ContDiff ℝ 1 (fun u : ℝ =>
      ProbeWeight.fourier F A.Sf e μ W0
        (sheetPointRaw A (T₀ * Real.exp u) t).val) := by
  letI := hμ
  let p : ℝ := 1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))
  let r : ℝ → ℝ := fun u => Real.exp ((Real.log T₀ + u) * p)
  let c : SLocalProduct F A.Sf → ℝ := fun x => 2 * Real.pi *
    ∑ w : InfinitePlace F, 2 *
      (InfinitePlace.Completion.extensionEmbedding w (-x.1 w * (t.val.1 w).val)).re
  let d : SLocalProduct F A.Sf → ℂ := fun x =>
    ∏ v : ↥A.Sf, (e v (-x.2 v * (t.val.2 v).val) : ℂ)
  have hc : Continuous c := by
    dsimp [c]
    apply continuous_const.mul
    apply continuous_finsetSum
    intro w _
    apply continuous_const.mul
    apply Complex.continuous_re.comp
    apply (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
    fun_prop
  have hd : Continuous d := by
    dsimp [d]
    apply continuous_finsetProd
    intro v _
    exact continuous_subtype_val.comp ((he v).comp (by fun_prop))
  have hr : ContDiff ℝ 1 r := by
    dsimp [r]
    apply Real.contDiff_exp.comp
    exact (contDiff_const.add contDiff_id).mul contDiff_const
  have hscale (u : ℝ) : (T₀ * Real.exp u) ^ p = r u := by
    rw [Real.rpow_def_of_pos (mul_pos hT₀ (Real.exp_pos u)),
      Real.log_mul hT₀.ne' (Real.exp_pos u).ne', Real.log_exp]
  have hyf (u : ℝ) (v : ↥A.Sf) :
      (sheetPointRaw A (T₀ * Real.exp u) t).val.2 v = (t.val.2 v).val := by
    have hpos := mul_pos hT₀ (Real.exp_pos u)
    unfold sheetPointRaw ellRaw
    rw [dif_pos hpos]
    change (t.val.2 v).val * (A.radialSection _ hpos).2 v = _
    simp [SArithmeticData.radialSection]
  have hya (u : ℝ) (w : InfinitePlace F) :
      InfinitePlace.Completion.extensionEmbedding w
        ((sheetPointRaw A (T₀ * Real.exp u) t).val.1 w) =
      InfinitePlace.Completion.extensionEmbedding w ((t.val.1 w).val) * (r u : ℂ) := by
    have hpos := mul_pos hT₀ (Real.exp_pos u)
    unfold sheetPointRaw ellRaw
    rw [dif_pos hpos]
    change InfinitePlace.Completion.extensionEmbedding w
      ((t.val.1 w).val * ((A.radialSection _ hpos).1 w).val) = _
    rw [map_mul]
    congr 1
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w))
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
        (((T₀ * Real.exp u) ^ p : ℝ) : ℂ)) = _
    rw [RingEquiv.apply_symm_apply, hscale]
  have hphase (u : ℝ) (x : SLocalProduct F A.Sf) :
      ProbeAdditive.phase F A.Sf e
        (-x * (sheetPointRaw A (T₀ * Real.exp u) t).val) =
      d x * Complex.exp ((c x * r u : ℝ) * Complex.I) := by
    unfold ProbeAdditive.phase ProbeAdditive.archPhase
    have hfin : (∏ v : ↥A.Sf,
        (e v ((-x * (sheetPointRaw A (T₀ * Real.exp u) t).val).2 v) : ℂ)) = d x := by
      apply Finset.prod_congr rfl
      intro v _
      change (e v (-x.2 v * (sheetPointRaw A (T₀ * Real.exp u) t).val.2 v) : ℂ) = _
      rw [hyf]
    rw [hfin, mul_comm]
    congr 1
    have harch (w : InfinitePlace F) :
        (InfinitePlace.Completion.extensionEmbedding w
          ((-x * (sheetPointRaw A (T₀ * Real.exp u) t).val).1 w)).re =
        (InfinitePlace.Completion.extensionEmbedding w
          (-x.1 w * (t.val.1 w).val)).re * r u := by
      change (InfinitePlace.Completion.extensionEmbedding w
        (-x.1 w * (sheetPointRaw A (T₀ * Real.exp u) t).val.1 w)).re = _
      rw [map_mul, hya, ← mul_assoc, ← map_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp only [harch]
    congr 1
    dsimp [c]
    push_cast
    simp only [← mul_assoc, ← Finset.sum_mul]
    ring
  have h := (compact_phase_integral_contDiff μ W0 d c hW0 hd hc hcompact).comp hr
  convert h using 1
  funext u
  unfold ProbeWeight.fourier
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [hphase]
    simp only [mul_assoc]

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds.SheetContinuityAtoms.Regularity

end

section
namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds.SheetContinuityAtoms.Derivative
noncomputable section
open scoped Classical NumberField Topology
open NumberField IsDedekindDomain MeasureTheory Filter
variable {F : Type} [Field F] [NumberField F]
local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _
local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

private theorem compact_integral_deriv {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (f d : ℝ → X → ℂ) (K : Set X) (hK : IsCompact K)
    (hf : Continuous (Function.uncurry f)) (hd : Continuous (Function.uncurry d))
    (hs : ∀ v x, x ∉ K → f v x = 0 ∧ d v x = 0)
    (hder : ∀ v x, HasDerivAt (fun v => f v x) (d v x) v) (v : ℝ) :
    Integrable (d v) μ ∧ HasDerivAt (fun v => ∫ x, f v x ∂μ) (∫ x, d v x ∂μ) v := by
  have hcf (v) : HasCompactSupport (f v) := by
    apply HasCompactSupport.intro hK
    intro x hx
    exact (hs v x hx).1
  have hcd (v) : HasCompactSupport (d v) := by
    apply HasCompactSupport.intro hK
    intro x hx
    exact (hs v x hx).2
  obtain ⟨B, hB⟩ := ((isCompact_closedBall v 1).prod hK).exists_bound_of_continuousOn hd.continuousOn
  have hm (v : ℝ) : Continuous (f v) := hf.comp (continuous_const.prodMk continuous_id)
  have hdm (v : ℝ) : Continuous (d v) := hd.comp (continuous_const.prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball v 1) (bound := K.indicator (fun _ => max B 0))
    (Metric.ball_mem_nhds v zero_lt_one)
    (Eventually.of_forall fun v => (hm v).aestronglyMeasurable)
    ((hm v).integrable_of_hasCompactSupport (hcf v))
    (hdm v).aestronglyMeasurable ?_ ?_ ?_)
  · exact Eventually.of_forall fun x a ha => by
      by_cases hx : x ∈ K
      · simpa [Set.indicator_of_mem hx] using
          (hB (a, x) ⟨Metric.ball_subset_closedBall ha, hx⟩).trans (le_max_left B 0)
      · simp [Set.indicator_of_notMem hx, (hs a x hx).2]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (C := max B 0) (μ := μ) (s := K) hK.measure_lt_top.ne)
  · exact Eventually.of_forall fun x a _ => hder a x

 def prof (A : SArithmeticData F) (a : InfinitePlace F → ℝ)
    (y : SLocalProduct F A.Sf) : SLocalProduct F A.Sf :=
  (fun w => (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm (a w : ℂ) * y.1 w, y.2)

private theorem prof_phase (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (a : InfinitePlace F → ℝ) (x y : SLocalProduct F A.Sf) :
    ProbeAdditive.phase F A.Sf e (-x * prof A a y) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((∑ w, 2 * a w * (InfinitePlace.Completion.extensionEmbedding w (-x.1 w * y.1 w)).re) : ℂ)) *
        ∏ v : ↥A.Sf, (e v (-x.2 v * y.2 v) : ℂ) := by
  have ht : (∑ w, 2 * (InfinitePlace.Completion.extensionEmbedding w ((-x * prof A a y).1 w)).re) =
      ∑ w, 2 * a w * (InfinitePlace.Completion.extensionEmbedding w (-x.1 w * y.1 w)).re := by
    apply Finset.sum_congr rfl
    intro w _
    have heq : InfinitePlace.Completion.extensionEmbedding w
      (-x.1 w * ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm (a w : ℂ) * y.1 w)) =
        (a w : ℂ) * InfinitePlace.Completion.extensionEmbedding w (-x.1 w * y.1 w) := by
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)) _ = _
      simp only [map_mul, RingEquiv.apply_symm_apply, InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
      ring
    change 2 * (InfinitePlace.Completion.extensionEmbedding w (-x.1 w * ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm (a w : ℂ) * y.1 w))).re = _
    rw [heq]
    simp [Complex.mul_re]
    ring
  have ht' := congrArg (fun r : ℝ => (r : ℂ)) ht
  push_cast at ht'
  unfold ProbeAdditive.phase ProbeAdditive.archPhase
  rw [ht']
  rfl

private theorem prof_kernel_deriv (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (a da : ℝ → InfinitePlace F → ℝ) (ha : ∀ v w, HasDerivAt (fun v => a v w) (da v w) v)
    (W : SLocalProduct F A.Sf → ℂ) (x y : SLocalProduct F A.Sf) (v : ℝ) :
    HasDerivAt (fun v => W x * ProbeAdditive.phase F A.Sf e (-x * prof A (a v) y))
      (W x * ProbeAdditive.phase F A.Sf e (-x * prof A (a v) y) *
        (2 * (Real.pi : ℂ) * Complex.I *
          ((∑ w, 2 * da v w * (InfinitePlace.Completion.extensionEmbedding w (-x.1 w * y.1 w)).re) : ℂ))) v := by
  simp_rw [prof_phase]
  have h := ((HasDerivAt.fun_sum (u := Finset.univ) (fun w _ =>
    ((ha v w).const_mul 2).mul_const
      (InfinitePlace.Completion.extensionEmbedding w (-x.1 w * y.1 w)).re)).ofReal_comp.const_mul
        (2 * (Real.pi : ℂ) * Complex.I)).cexp
  convert (h.const_mul (W x)).mul_const
      (∏ v : ↥A.Sf, (e v (-x.2 v * y.2 v) : ℂ)) using 1
  · funext v; push_cast; ring
  · push_cast; ring

 def coeff {A : SArithmeticData F} (da : InfinitePlace F → ℝ) (x y : SLocalProduct F A.Sf) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I *
    ((∑ w, 2 * da w * (InfinitePlace.Completion.extensionEmbedding w (-x.1 w * y.1 w)).re : ℝ) : ℂ)

private theorem prof_fourier_deriv (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle) (he : ∀ v, Continuous (e v))
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (W : SLocalProduct F A.Sf → ℂ) (hW : Continuous W) (hK : HasCompactSupport W)
    (a da : ℝ → InfinitePlace F → ℝ)
    (ha : ∀ v w, HasDerivAt (fun v => a v w) (da v w) v)
    (hca : ∀ w, Continuous (fun v => a v w)) (hcda : ∀ w, Continuous (fun v => da v w))
    (y : SLocalProduct F A.Sf) (v : ℝ) :
    Integrable (fun x => W x * ProbeAdditive.phase F A.Sf e (-x * prof A (a v) y) * coeff (da v) x y) μ ∧
    HasDerivAt (fun v => ProbeWeight.fourier F A.Sf e μ W (prof A (a v) y))
      (∫ x, W x * ProbeAdditive.phase F A.Sf e (-x * prof A (a v) y) * coeff (da v) x y ∂μ) v := by
  letI := hμ
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : A.Sf) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : SecondCountableTopology (InfiniteAdeleRing F) := inferInstanceAs
    (SecondCountableTopology ((v : InfinitePlace F) → v.Completion))
  letI : SecondCountableTopology (SLocalProduct F A.Sf) := inferInstance
  have hcont (w : InfinitePlace F) : Continuous (fun p : ℝ × SLocalProduct F A.Sf =>
      (InfinitePlace.Completion.extensionEmbedding w (-p.2.1 w * y.1 w)).re) := by
    exact Complex.continuous_re.comp ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
      ((((continuous_apply w).comp (continuous_fst.comp continuous_snd)).neg).mul continuous_const))
  have hcoord := hca
  have hdcoord := hcda
  have hp : Continuous (fun p : ℝ × SLocalProduct F A.Sf =>
      ProbeAdditive.phase F A.Sf e (-p.2 * prof A (a p.1) y)) := by
    simp_rw [prof_phase]
    apply Continuous.mul
    · apply Continuous.cexp
      apply Continuous.const_mul
      apply continuous_finsetSum
      intro w _
      exact ((Complex.continuous_ofReal.comp ((hcoord w).comp continuous_fst)).const_mul 2).mul
        (Complex.continuous_ofReal.comp (hcont w))
    · apply continuous_finsetProd
      intro v _
      exact continuous_subtype_val.comp ((he v).comp
        ((((continuous_apply v).comp (continuous_snd.comp continuous_snd)).neg).mul continuous_const))
  have hdc : Continuous (fun p : ℝ × SLocalProduct F A.Sf => coeff (da p.1) p.2 y) := by
    unfold coeff
    push_cast
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro w _
    exact ((Complex.continuous_ofReal.comp ((hdcoord w).comp continuous_fst)).const_mul 2).mul
      (Complex.continuous_ofReal.comp (hcont w))
  exact compact_integral_deriv μ
    (fun v x => W x * ProbeAdditive.phase F A.Sf e (-x * prof A (a v) y))
    (fun v x => W x * ProbeAdditive.phase F A.Sf e (-x * prof A (a v) y) * coeff (da v) x y)
    (tsupport W) hK.isCompact
    ((hW.comp continuous_snd).mul hp) (((hW.comp continuous_snd).mul hp).mul hdc)
    (fun v x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun v x => by simpa only [coeff, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using prof_kernel_deriv A e a da ha W x y v) v

set_option backward.isDefEq.respectTransparency false in
private theorem prof_single (A : SArithmeticData F) (w : InfinitePlace F)
    (v : ℝ) (y : SLocalProduct F A.Sf) :
    prof A (fun j => if j = w then Real.exp (v / 2) else 1) y = complexNormFlowRaw A w v y := by
  apply Prod.ext
  · funext j
    by_cases hj : j = w
    · subst j; simp [prof, complexNormFlowRaw, Function.update_self]
    · simp [prof, complexNormFlowRaw, hj, Ne.symm hj, Function.update_of_ne]
  · rfl

private theorem sheet_prof (A : SArithmeticData F) (T : ℝ) (hT : 0 < T)
    (t : A.G1) (u v : ℝ) :
    (sheetPointRaw A (T * Real.exp v) t).val =
      prof A (fun _ => Real.exp ((v-u) / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))))
        (sheetPointRaw A (T * Real.exp u) t).val := by
  have hv : 0 < T * Real.exp v := mul_pos hT (Real.exp_pos _)
  have hu : 0 < T * Real.exp u := mul_pos hT (Real.exp_pos _)
  have hr : (T * Real.exp v) ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) =
      Real.exp ((v-u) / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) *
        (T * Real.exp u) ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) := by
    rw [Real.rpow_def_of_pos hv, Real.rpow_def_of_pos hu, ← Real.exp_add,
      Real.log_mul hT.ne' (Real.exp_ne_zero _), Real.log_mul hT.ne' (Real.exp_ne_zero _),
      Real.log_exp, Real.log_exp]
    congr 1
    ring
  apply Prod.ext
  · funext w
    change ((localUnitsRaw A t.val).val * (ellRaw A (T * Real.exp v)).val).1 w = _
    simp only [ellRaw, dif_pos hv, dif_pos hu, prof, localUnitsRaw, sheetPointRaw,
      SArithmeticData.radialSection]
    change (t.val.1 w).val *
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
        (((T * Real.exp v) ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℝ) : ℂ) =
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
        (Real.exp ((v-u) / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℂ) *
      ((t.val.1 w).val *
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
          (((T * Real.exp u) ^ (1 / (2 * (InfinitePlace.nrComplexPlaces F : ℝ))) : ℝ) : ℂ))
    rw [hr, Complex.ofReal_mul, map_mul]
    ring
  · funext w
    simp only [sheetPointRaw, ellRaw, dif_pos hv, dif_pos hu, prof, localUnitsRaw,
      SArithmeticData.radialSection]
    rfl

set_option backward.isDefEq.respectTransparency false in

theorem fourier_log_radial_deriv
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (W0 : SLocalProduct F A.Sf → ℂ) (hW0 : Continuous W0)
    (hcompact : HasCompactSupport W0) (T₀ : ℝ) (hT₀ : 0 < T₀)
    (t : A.G1) (u : ℝ) :
    deriv (fun v : ℝ => ProbeWeight.fourier F A.Sf e μ W0
      (sheetPointRaw A (T₀ * Real.exp v) t).val) u =
    (InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ *
      ∑ w : InfinitePlace F, logDerivativeRaw A w 1
        (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A (T₀ * Real.exp u) t).val := by
  let r : ℝ := InfinitePlace.nrComplexPlaces F
  let y := (sheetPointRaw A (T₀ * Real.exp u) t).val
  let a : ℝ → InfinitePlace F → ℝ := fun v _ => Real.exp ((v-u) / (2*r))
  let da : ℝ → InfinitePlace F → ℝ := fun v _ => Real.exp ((v-u) / (2*r)) / (2*r)
  have hda : ∀ v w, HasDerivAt (fun v => a v w) (da v w) v := by
    intro v w
    simpa [a, da, div_eq_mul_inv, mul_comm] using
      (((hasDerivAt_id v).sub_const u).div_const (2*r)).exp
  have hca (w) : Continuous (fun v => a v w) := by unfold a; fun_prop
  have hcda (w) : Continuous (fun v => da v w) := by unfold da; fun_prop
  have H := prof_fourier_deriv A e he μ hμ W0 hW0 hcompact a da hda hca hcda y u
  have hprof : ∀ v, prof A (a v) y = (sheetPointRaw A (T₀ * Real.exp v) t).val :=
    fun v => (sheet_prof A T₀ hT₀ t u v).symm
  have hzero : prof A (a u) y = y := by
    apply Prod.ext
    · funext w; simp [prof, a]
    · rfl
  have hd := H.2
  simp_rw [hprof] at hd
  rw [hd.deriv]
  have hsingle (w : InfinitePlace F) :
      Integrable (fun x => W0 x * ProbeAdditive.phase F A.Sf e (-x*y) *
        coeff (fun j => if j = w then (1/2 : ℝ) else 0) x y) μ ∧
      logDerivativeRaw A w 1 (ProbeWeight.fourier F A.Sf e μ W0) y =
        ∫ x, W0 x * ProbeAdditive.phase F A.Sf e (-x*y) *
          coeff (fun j => if j = w then (1/2 : ℝ) else 0) x y ∂μ := by
    let b : ℝ → InfinitePlace F → ℝ := fun v j => if j = w then Real.exp (v/2) else 1
    let db : ℝ → InfinitePlace F → ℝ := fun v j => if j = w then Real.exp (v/2) / 2 else 0
    have hb : ∀ v j, HasDerivAt (fun v => b v j) (db v j) v := by
      intro v j
      by_cases hj : j = w
      · simpa [b, db, hj, div_eq_mul_inv, mul_comm] using ((hasDerivAt_id v).div_const 2).exp
      · simpa [b, db, hj] using hasDerivAt_const v (1 : ℝ)
    have hcb (j) : Continuous (fun v => b v j) := by unfold b; split_ifs <;> fun_prop
    have hcdb (j) : Continuous (fun v => db v j) := by unfold db; split_ifs <;> fun_prop
    obtain ⟨hi, hd⟩ := prof_fourier_deriv A e he μ hμ W0 hW0 hcompact b db hb hcb hcdb y 0
    have hby : prof A (b 0) y = y := by
      apply Prod.ext
      · funext j; simp [prof, b]
      · rfl
    simp only [hby] at hi hd
    have hdb : db 0 = fun j => if j = w then (1/2 : ℝ) else 0 := by
      funext j; simp [db]
    rw [hdb] at hi hd
    refine ⟨hi, ?_⟩
    unfold logDerivativeRaw
    rw [iteratedDeriv_one]
    have heq : (fun v => ProbeWeight.fourier F A.Sf e μ W0 (prof A (b v) y)) =
        (fun v => ProbeWeight.fourier F A.Sf e μ W0 (complexNormFlowRaw A w v y)) := by
      funext v; rw [prof_single]
    rw [heq] at hd
    exact hd.deriv
  change (∫ x, W0 x * ProbeAdditive.phase F A.Sf e (-x * y) * coeff (da u) x y ∂μ) =
    (InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ * ∑ w, logDerivativeRaw A w 1 (ProbeWeight.fourier F A.Sf e μ W0) y
  simp_rw [(hsingle _).2]
  rw [← integral_finsetSum _ (fun w _ => (hsingle w).1), ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hdau : da u = fun _ => 1 / (2*r) := by funext w; simp [da]
  rw [hdau]
  change W0 x * ProbeAdditive.phase F A.Sf e (-x*y) * coeff (fun _ => 1/(2*r)) x y = _
  simp only [coeff]
  push_cast
  simp only [Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro w _
  simp only [apply_ite Complex.ofReal, mul_ite, ite_mul, mul_zero, zero_mul,
    Complex.ofReal_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  dsimp [r]
  push_cast
  ring

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds.SheetContinuityAtoms.Derivative

end

section
namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds.SheetContinuityAtoms.Integrability
noncomputable section
set_option maxHeartbeats 800000
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

private theorem sheet_continuous (A : SArithmeticData F) :
    Continuous (fun p : {T : ℝ // 0 < T} × A.G1 => (sheetPointRaw A p.1 p.2).val) := by
  have hc : Continuous (localUnitsRaw A) := by
    change Continuous (Homeomorph.prodUnits.symm ∘
      (ContinuousMulEquiv.piUnits.symm.toHomeomorph.prodCongr
        ContinuousMulEquiv.piUnits.symm.toHomeomorph))
    fun_prop
  have he : (fun p : {T : ℝ // 0 < T} × A.G1 => (sheetPointRaw A p.1 p.2).val) =
      fun p => (localUnitsRaw A p.2.val).val *
        (localUnitsRaw A (A.radialSection p.1.val p.1.property)).val := by
    funext p
    simp [sheetPointRaw, ellRaw, p.1.property]
  rw [he]
  exact (Units.continuous_val.comp (hc.comp
    (continuous_subtype_val.comp continuous_snd))).mul
    (Units.continuous_val.comp (hc.comp
      (A.continuous_radialSection.comp continuous_fst)))

private theorem sheet_bounds
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (dt : @Measure A.G1 (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (w : InfinitePlace F) (k : ℕ)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      Integrable (fun t => logDerivativeRaw A w k
        (ProbeWeight.fourier F A.Sf e μ W0) (sheetPointRaw A T t).val) dt ∧
      (∫ t, ‖logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A T t).val‖ ∂dt) ≤ C * T ^ (-1 : ℝ) := by
  obtain ⟨M, R, hM, hR, hbound⟩ :=
    raw_fourier_log_derivative_envelope A e he hne μ hμ w k 2 W0 hW0 hcompact
  obtain ⟨C, hC, hsheet⟩ :=
    raw_radial_envelope_sheet_bounds A dt hdt 1 2 R (by norm_num) (by norm_num) hR
  have hc := raw_fourier_log_derivative_continuous A e he μ hμ w k W0 hW0 hcompact
  refine ⟨M * C, mul_nonneg hM hC, ?_⟩
  intro T hT
  obtain ⟨hB, hBbound⟩ := hsheet T hT
  have hp : Continuous (fun t : A.G1 => ((⟨T, hT⟩ : {T : ℝ // 0 < T}), t)) :=
    continuous_const.prodMk continuous_id
  have hs : Continuous (fun t : A.G1 => (sheetPointRaw A T t).val) :=
    Continuous.comp
      (g := fun p : {T : ℝ // 0 < T} × A.G1 => (sheetPointRaw A p.1 p.2).val)
      (f := fun t : A.G1 => ((⟨T, hT⟩ : {T : ℝ // 0 < T}), t))
      (sheet_continuous A) hp
  have hm : AEStronglyMeasurable (fun t : A.G1 =>
      logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A T t).val) dt := by
    apply Continuous.aestronglyMeasurable
    exact Continuous.comp
      (g := logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0))
      (f := fun t : A.G1 => (sheetPointRaw A T t).val) hc hs
  have hmajorant := hB.const_mul M
  have hb : ∀ᵐ t ∂dt,
      ‖logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A T t).val‖ ≤
      M * radialFiniteEnvelopeRaw A 2 R (sheetPointRaw A T t).val :=
    Filter.Eventually.of_forall fun t => hbound _
  have hi := hmajorant.mono' hm hb
  refine ⟨hi, ?_⟩
  calc
    (∫ t, ‖logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A T t).val‖ ∂dt) ≤
        ∫ t, M * radialFiniteEnvelopeRaw A 2 R (sheetPointRaw A T t).val ∂dt :=
      integral_mono_ae hi.norm hmajorant hb
    _ = M * (∫ t, radialFiniteEnvelopeRaw A 2 R (sheetPointRaw A T t).val ∂dt) :=
      integral_const_mul _ _
    _ ≤ M * (C * T ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left hBbound hM
    _ = (M * C) * T ^ (-1 : ℝ) := (mul_assoc _ _ _).symm

theorem fourier_log_radial_integrability
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (dt : @Measure A.G1 (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    (T₀ : ℝ) (hT₀ : 0 < T₀) (a b : ℝ) :
    Integrable (fun t => ProbeWeight.fourier F A.Sf e μ W0
      (sheetPointRaw A T₀ t).val) dt ∧
    ∀ w : InfinitePlace F, Integrable (fun p : ℝ × A.G1 =>
      logDerivativeRaw A w 1 (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A (T₀ * Real.exp p.1) p.2).val)
      ((volume.restrict (Set.Ioc a b)).prod dt) := by
  letI := hdt
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : A.Sf) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  letI : SecondCountableTopology A.G := inferInstance
  letI : SecondCountableTopology A.G1 :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  letI (v : A.Sf) : LocallyCompactSpace (v.val.adicCompletion F) :=
    (PoissonS.finite_components_locallyCompact F A.Sf).1 v
  letI : LocallyCompactSpace A.G := inferInstance
  have hn : Continuous A.norm := by
    unfold SArithmeticData.norm
    fun_prop
  letI : LocallyCompactSpace A.G1 :=
    IsClosed.locallyCompactSpace (isClosed_singleton.preimage hn)
  letI : SFinite dt := inferInstance
  have hp : Continuous (fun p : ℝ × A.G1 =>
      ((⟨T₀ * Real.exp p.1, mul_pos hT₀ (Real.exp_pos _)⟩ :
        {T : ℝ // 0 < T}), p.2)) := by
    fun_prop
  have hs : Continuous (fun p : ℝ × A.G1 =>
      (sheetPointRaw A (T₀ * Real.exp p.1) p.2).val) :=
    Continuous.comp
      (g := fun p : {T : ℝ // 0 < T} × A.G1 => (sheetPointRaw A p.1 p.2).val)
      (f := fun p : ℝ × A.G1 =>
        ((⟨T₀ * Real.exp p.1, mul_pos hT₀ (Real.exp_pos _)⟩ :
          {T : ℝ // 0 < T}), p.2))
      (sheet_continuous A) hp
  constructor
  · let w : InfinitePlace F := Classical.arbitrary _
    obtain ⟨C, hC, hb⟩ := sheet_bounds A e he hne μ dt hμ hdt w 0 W0 hW0 hcompact
    have hz : ∀ x : SLocalProduct F A.Sf, complexNormFlowRaw A w 0 x = x := by
      intro x
      apply Prod.ext
      · funext v
        by_cases hv : v = w
        · subst v
          simp only [complexNormFlowRaw, zero_div, Real.exp_zero,
            Complex.ofReal_one, map_one, one_mul]
          exact Function.update_self _ _ _
        · exact Function.update_of_ne hv _ _
      · rfl
    simpa only [logDerivativeRaw, iteratedDeriv_zero, hz] using (hb T₀ hT₀).1
  · intro w
    obtain ⟨C, hC, hb⟩ := sheet_bounds A e he hne μ dt hμ hdt w 1 W0 hW0 hcompact
    have hc := raw_fourier_log_derivative_continuous A e he μ hμ w 1 W0 hW0 hcompact
    have hm : AEStronglyMeasurable (fun p : ℝ × A.G1 =>
        logDerivativeRaw A w 1 (ProbeWeight.fourier F A.Sf e μ W0)
          (sheetPointRaw A (T₀ * Real.exp p.1) p.2).val)
        ((volume.restrict (Set.Ioc a b)).prod dt) := by
      apply Continuous.aestronglyMeasurable
      exact Continuous.comp
        (g := logDerivativeRaw A w 1 (ProbeWeight.fourier F A.Sf e μ W0))
        (f := fun p : ℝ × A.G1 => (sheetPointRaw A (T₀ * Real.exp p.1) p.2).val)
        hc hs
    apply (integrable_prod_iff hm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun u => (hb _ (mul_pos hT₀ (Real.exp_pos u))).1
    · have hbound : Integrable (fun u : ℝ => C * (T₀ * Real.exp u) ^ (-1 : ℝ))
          (volume.restrict (Set.Ioc a b)) := by
        apply IntegrableOn.mono_set (t := Set.Icc a b) _ Set.Ioc_subset_Icc_self
        apply ContinuousOn.integrableOn_Icc
        apply Continuous.continuousOn
        simp only [Real.rpow_neg_one]
        exact continuous_const.mul
          ((continuous_const.mul Real.continuous_exp).inv₀
            (fun u => ne_of_gt (mul_pos hT₀ (Real.exp_pos u))))
      apply hbound.mono' hm.norm.integral_prod_right'
      apply Filter.Eventually.of_forall
      intro u
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact (hb _ (mul_pos hT₀ (Real.exp_pos u))).2

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds.SheetContinuityAtoms.Integrability

end

section
namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField Topology
open NumberField IsDedekindDomain MeasureTheory Filter
variable {F : Type} [Field F] [NumberField F]
local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _
local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩
local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩
private theorem raw_continuous_localUnits (A : SArithmeticData F) : Continuous (localUnitsRaw A) := by
  change Continuous (Homeomorph.prodUnits.symm ∘
    (ContinuousMulEquiv.piUnits.symm.toHomeomorph.prodCongr
      ContinuousMulEquiv.piUnits.symm.toHomeomorph))
  fun_prop
theorem raw_sheet_continuous (A : SArithmeticData F) :
    Continuous (fun p : {T : ℝ // 0 < T} × A.G1 => (sheetPointRaw A p.1 p.2).val) := by
  have he : (fun p : {T : ℝ // 0 < T} × A.G1 => (sheetPointRaw A p.1 p.2).val) =
      fun p => (localUnitsRaw A p.2.val).val * (localUnitsRaw A (A.radialSection p.1.val p.1.property)).val := by
    funext p
    simp [sheetPointRaw, ellRaw, p.1.property]
  rw [he]
  exact (Units.continuous_val.comp ((raw_continuous_localUnits A).comp
    (continuous_subtype_val.comp continuous_snd))).mul
    (Units.continuous_val.comp ((raw_continuous_localUnits A).comp
      (A.continuous_radialSection.comp continuous_fst)))
private theorem raw_annular_continuous (A : SArithmeticData F)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0) : Continuous W0 := by
  obtain ⟨fr, fc, ff, hr, hc, hf, heq⟩ := hW0
  have hm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  have he : W0 = (fun x =>
      (∏ v, fr v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 v)) *
      (∏ v, fc v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
      ∏ v : ↥A.Sf, ff v (x.2 v)) := funext heq
  rw [he]
  apply Continuous.mul
  · apply Continuous.mul
    · apply continuous_finsetProd
      intro v hv
      exact (hr v).1.continuous.comp ((continuous_apply v).comp (continuous_fst.comp (hm.comp continuous_fst)))
    · apply continuous_finsetProd
      intro v hv
      exact (hc v).1.continuous.comp ((continuous_apply v).comp (continuous_snd.comp (hm.comp continuous_fst)))
  · apply continuous_finsetProd
    intro v hv
    exact (hf v).1.continuous.comp ((continuous_apply v).comp continuous_snd)
theorem raw_fourier_continuous (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) : Continuous (ProbeWeight.fourier F A.Sf e μ W0) := by
  letI := hμ
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : A.Sf) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI : ∀ w : InfinitePlace F, SecondCountableTopology w.Completion := fun w =>
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI : Countable (InfinitePlace F) := inferInstance
  letI : SecondCountableTopology (InfiniteAdeleRing F) := inferInstanceAs
    (SecondCountableTopology ((v : InfinitePlace F) → v.Completion))
  letI : SecondCountableTopology (SLocalProduct F A.Sf) := inferInstance
  have hc := raw_annular_continuous A W0 hW0
  have hp : Continuous (ProbeAdditive.phase F A.Sf e) :=
    ProbeAdditiveGramBounds.trace_phase_continuous F A.Sf e he _ (fun _ => rfl)
  have hn : ∀ x, ‖ProbeAdditive.phase F A.Sf e x‖ = 1 :=
    ProbeAdditiveGramBounds.trace_phase_norm F A.Sf e _ (fun _ => rfl)
  exact continuous_of_dominated
    (fun y => (hc.mul (hp.comp (continuous_neg.mul continuous_const))).aestronglyMeasurable)
    (fun y => Filter.Eventually.of_forall fun x => by simp [norm_mul, hn])
    (hc.integrable_of_hasCompactSupport hcompact).norm
    (Filter.Eventually.of_forall fun x =>
      (continuous_const.mul (hp.comp (continuous_const.mul continuous_id))))
theorem raw_sheet_integral_continuous_of_majorant (A : SArithmeticData F)
    (dt : @Measure A.G1 (borel _)) (f : SLocalProduct F A.Sf → ℂ)
    (hf : Continuous f)
    (hmajorant : ∀ T₀ : {T : ℝ // 0 < T}, ∃ B : A.G1 → ℝ,
      Integrable B dt ∧ ∀ᶠ T in 𝓝 T₀, ∀ᵐ t ∂dt,
        ‖f (sheetPointRaw A T.val t).val‖ ≤ B t) :
    ContinuousOn (fun T : ℝ => ∫ t, f (sheetPointRaw A T t).val ∂dt) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_continuousAt.mpr
  intro T₀
  obtain ⟨B, hB, hbound⟩ := hmajorant T₀
  refine continuousAt_of_dominated (bound := B) ?_ hbound hB ?_
  · exact Filter.Eventually.of_forall fun T =>
      (hf.comp ((raw_sheet_continuous A).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t =>
      (hf.comp ((raw_sheet_continuous A).comp
        (continuous_id.prodMk continuous_const))).continuousAt

section RadialFTC
open Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem anchored_bound (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hi : IntervalIntegrable (fun u => ‖deriv f u‖) volume (-1) 1)
    {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    ‖f u‖ ≤ ‖f 0‖ + ∫ v in (-1 : ℝ)..1, ‖deriv f v‖ := by
  have hc : Continuous f := hf.continuous
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hbi : IntegrableOn (fun u => ‖deriv f u‖) (Ioc (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi
  have hstep (a b : ℝ) (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) :
      ‖f b - f a‖ ≤ ∫ v in (-1 : ℝ)..1, ‖deriv f v‖ := by
    have hs : Ioc a b ⊆ Ioc (-1) 1 := Ioc_subset_Ioc ha hb
    calc
      ‖f b - f a‖ ≤ ∫ v in a..b, ‖deriv f v‖ := by
        apply norm_sub_le_integral_of_norm_deriv_le_of_le hab hc.continuousOn
          hd.differentiableOn (Eventually.of_forall (fun _ _ => le_rfl))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hbi.mono_set hs)
      _ ≤ ∫ v in (-1 : ℝ)..1, ‖deriv f v‖ := by
        rw [intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact setIntegral_mono_set hbi (Eventually.of_forall (fun _ => norm_nonneg _))
          (Eventually.of_forall (fun _ h => hs h))
  have hdisp : ‖f u - f 0‖ ≤ ∫ v in (-1 : ℝ)..1, ‖deriv f v‖ := by
    by_cases h : 0 ≤ u
    · exact hstep 0 u h (by norm_num) hu.2
    · rw [norm_sub_rev]
      exact hstep u 0 (le_of_not_ge h) hu.1 (by norm_num)
  exact (norm_le_insert' (f u) (f 0)).trans (add_le_add_right hdisp _)
theorem radial_derivative_integrable_majorant [SFinite μ] (f : ℝ → X → ℂ)
    (hf : ∀ x, ContDiff ℝ 1 (fun u => f u x))
    (h0 : Integrable (f 0) μ)
    (h1 : Integrable (fun p : ℝ × X => deriv (fun u => f u p.2) p.1)
      ((volume.restrict (Ioc (-1 : ℝ) 1)).prod μ)) :
    ∃ B : X → ℝ, Integrable B μ ∧ ∀ u ∈ Icc (-1 : ℝ) 1,
      ∀ᵐ x ∂μ, ‖f u x‖ ≤ B x := by
  refine ⟨fun x => ‖f 0 x‖ + ∫ u in (-1 : ℝ)..1,
      ‖deriv (fun v => f v x) u‖, ?_, ?_⟩
  · simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact h0.norm.add h1.integral_norm_prod_right
  · intro u hu
    filter_upwards [h1.prod_left_ae] with x hx
    exact anchored_bound (fun v => f v x) (hf x)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hx.norm) hu

end RadialFTC

private theorem raw_secondCountable_G1 (A : SArithmeticData F) :
    SecondCountableTopology A.G1 := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : A.Sf) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI : SecondCountableTopology A.G := inferInstance
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem positive_sheet_continuous
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (dt : @Measure A.G1 (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    : ContinuousOn (fun T : ℝ =>
      ∫ t, ProbeWeight.fourier F A.Sf e μ W0 (sheetPointRaw A T t).val ∂dt)
      (Set.Ioi 0) := by
  letI := hdt
  letI := raw_secondCountable_G1 A
  letI (v : A.Sf) : LocallyCompactSpace (v.val.adicCompletion F) :=
    (PoissonS.finite_components_locallyCompact F A.Sf).1 v
  letI : LocallyCompactSpace A.G := inferInstance
  have hnorm : Continuous A.norm := by
    unfold SArithmeticData.norm
    fun_prop
  letI : LocallyCompactSpace A.G1 :=
    IsClosed.locallyCompactSpace (isClosed_singleton.preimage hnorm)
  letI : SFinite dt := inferInstance
  apply raw_sheet_integral_continuous_of_majorant A dt _
    (raw_fourier_continuous A e he μ hμ W0 hW0 hcompact)
  intro T₀
  let f : ℝ → A.G1 → ℂ := fun u t => ProbeWeight.fourier F A.Sf e μ W0
    (sheetPointRaw A (T₀.val * Real.exp u) t).val
  have hf : ∀ t, ContDiff ℝ 1 (fun u => f u t) := fun t =>
    SheetContinuityAtoms.Regularity.fourier_log_radial_contDiff A e he μ hμ W0
      (raw_annular_continuous A W0 hW0) hcompact T₀.val T₀.property t
  obtain ⟨h0, h1⟩ := SheetContinuityAtoms.Integrability.fourier_log_radial_integrability
    A e he hne μ dt hμ hdt W0 hW0 hcompact hannular T₀.val T₀.property (-1) 1
  have hf0 : Integrable (f 0) dt := by simpa [f] using h0
  have hderiv : Integrable (fun p : ℝ × A.G1 => deriv (fun u => f u p.2) p.1)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod dt) := by
    have heq : (fun p : ℝ × A.G1 => deriv (fun u => f u p.2) p.1) =
        fun p => (InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ *
          ∑ w : InfinitePlace F, logDerivativeRaw A w 1
            (ProbeWeight.fourier F A.Sf e μ W0)
            (sheetPointRaw A (T₀.val * Real.exp p.1) p.2).val := by
      funext p
      exact SheetContinuityAtoms.Derivative.fourier_log_radial_deriv A e he μ hμ W0
        (raw_annular_continuous A W0 hW0) hcompact T₀.val T₀.property p.2 p.1
    rw [heq]
    exact (integrable_finsetSum Finset.univ (fun w _ => h1 w)).const_mul _
  obtain ⟨B, hB, hb⟩ := radial_derivative_integrable_majorant f hf hf0 hderiv
  refine ⟨B, hB, ?_⟩
  have hg : Continuous (fun T : {T : ℝ // 0 < T} => Real.log (T.val / T₀.val)) :=
    (continuous_subtype_val.div_const T₀.val).log
      (fun T => (div_pos T.property T₀.property).ne')
  have hg0 : Real.log (T₀.val / T₀.val) = 0 := by simp [T₀.property.ne']
  have hnear : ∀ᶠ T : {T : ℝ // 0 < T} in 𝓝 T₀,
      Real.log (T.val / T₀.val) ∈ Set.Icc (-1 : ℝ) 1 := by
    apply hg.continuousAt.eventually
    change ∀ᶠ y : ℝ in 𝓝 (Real.log (T₀.val / T₀.val)), y ∈ Set.Icc (-1 : ℝ) 1
    rw [hg0]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hnear] with T hT
  have heq : T₀.val * Real.exp (Real.log (T.val / T₀.val)) = T.val := by
    rw [Real.exp_log (div_pos T.property T₀.property)]
    exact mul_div_cancel₀ T.val T₀.property.ne'
  simpa only [f, heq] using hb (Real.log (T.val / T₀.val)) hT

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.NormSheetLogarithmicDerivativeBounds
section






namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

theorem sheet_log_derivative_bounds
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (dt : @Measure A.G1 (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hdt : @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt)
    (w : InfinitePlace F)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    (σ : ℝ) (k : ℕ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      Integrable (fun t => logDerivativeRaw A w k
        (ProbeWeight.fourier F A.Sf e μ W0) (sheetPointRaw A T t).val) dt ∧
      (∫ t, ‖logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A T t).val‖ ∂dt) ≤ C * T ^ (-σ) := by
  letI : MeasurableSpace A.G1 := borel _
  letI : BorelSpace A.G1 := ⟨rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt σ
  obtain ⟨M, R, hM, hR, hbound⟩ :=
    raw_fourier_log_derivative_envelope A e he hne μ hμ w k N W0 hW0 hcompact
  obtain ⟨C, hC, hsheet⟩ := raw_radial_envelope_sheet_bounds A dt hdt σ N R hσ hN hR
  have hcontinuous := raw_fourier_log_derivative_continuous A e he μ hμ w k W0 hW0 hcompact
  refine ⟨M * C, mul_nonneg hM hC, ?_⟩
  intro T hT
  obtain ⟨hB, hBbound⟩ := hsheet T hT
  have hmeas : AEStronglyMeasurable (fun t => logDerivativeRaw A w k
      (ProbeWeight.fourier F A.Sf e μ W0) (sheetPointRaw A T t).val) dt := by
    apply Continuous.aestronglyMeasurable
    have hparam : Continuous (fun t : A.G1 =>
        ((⟨T, hT⟩ : {T : ℝ // 0 < T}), t)) :=
      continuous_const.prodMk continuous_id
    have hs : Continuous (fun t : A.G1 => (sheetPointRaw A T t).val) :=
      Continuous.comp
        (g := fun p : {T : ℝ // 0 < T} × A.G1 => (sheetPointRaw A p.1 p.2).val)
        (f := fun t : A.G1 => ((⟨T, hT⟩ : {T : ℝ // 0 < T}), t))
        (raw_sheet_continuous A) hparam
    exact Continuous.comp
      (g := logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0))
      (f := fun t : A.G1 => (sheetPointRaw A T t).val) hcontinuous hs
  have hmajorant := hB.const_mul M
  have hbound_ae : ∀ᵐ t ∂dt,
      ‖logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A T t).val‖ ≤
      M * radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val :=
    Filter.Eventually.of_forall fun t => hbound (sheetPointRaw A T t).val
  have hint := hmajorant.mono' hmeas hbound_ae
  refine ⟨hint, ?_⟩
  calc
    (∫ t, ‖logDerivativeRaw A w k (ProbeWeight.fourier F A.Sf e μ W0)
        (sheetPointRaw A T t).val‖ ∂dt) ≤
        ∫ t, M * radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val ∂dt :=
      integral_mono_ae hint.norm hmajorant hbound_ae
    _ = M * (∫ t, radialFiniteEnvelopeRaw A N R (sheetPointRaw A T t).val ∂dt) :=
      integral_const_mul _ _
    _ ≤ M * (C * T ^ (-σ)) := mul_le_mul_of_nonneg_left hBbound hM
    _ = (M * C) * T ^ (-σ) := (mul_assoc _ _ _).symm

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.NormOneFourierSheetEstimates
section







namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

namespace ProbeSheet
variable {F : Type} [Field F] [NumberField F]

def localUnits (A : SArithmeticData F) : A.G ≃* (SLocalProduct F A.Sf)ˣ :=
  ((MulEquiv.piUnits).symm.prodCongr (MulEquiv.piUnits).symm).trans
    (MulEquiv.prodUnits).symm

def ell (A : SArithmeticData F) (T : ℝ) : (SLocalProduct F A.Sf)ˣ :=
  if hT : 0 < T then localUnits A (A.radialSection T hT) else 1

def complexNormFlow (A : SArithmeticData F) (w : InfinitePlace F)
    (u : ℝ) (x : SLocalProduct F A.Sf) : SLocalProduct F A.Sf :=
  (Function.update x.1 w
    ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (A.complex_place w)).symm
      (Real.exp (u / 2) : ℂ) * x.1 w), x.2)

def logDerivative (A : SArithmeticData F) (w : InfinitePlace F) (k : ℕ)
    (f : SLocalProduct F A.Sf → ℂ) (x : SLocalProduct F A.Sf) : ℂ :=
  iteratedDeriv k (fun u : ℝ => f (complexNormFlow A w u x)) 0

local instance (A : SArithmeticData F) : MeasurableSpace (SLocalProduct F A.Sf) := borel _

local instance (A : SArithmeticData F) : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩

local instance (A : SArithmeticData F) : MeasurableSpace A.G1 := borel _
local instance (A : SArithmeticData F) : BorelSpace A.G1 := ⟨rfl⟩

def radialMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun T => ENNReal.ofReal (1 / T))

def sheetPoint (A : SArithmeticData F) (T : ℝ) (t : A.G1) :
    (SLocalProduct F A.Sf)ˣ := localUnits A t.val * ell A T

def HaarDisintegration (A : SArithmeticData F)
    (ν : Measure (SLocalProduct F A.Sf)ˣ) (dt : Measure A.G1) : Prop :=
  ν = Measure.map (fun p : ℝ × A.G1 => sheetPoint A p.1 p.2)
    (radialMeasure.prod dt)

def envelope (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : Measure (SLocalProduct F A.Sf)) (dt : Measure A.G1)
    (W0 : SLocalProduct F A.Sf → ℂ) (T : ℝ) : ℂ :=
  ∫ t, ProbeWeight.fourier F A.Sf e μ W0 (sheetPoint A T t).val ∂dt

def MellinEstimates (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : Measure (SLocalProduct F A.Sf)) (ν : Measure (SLocalProduct F A.Sf)ˣ)
    (dt : Measure A.G1) (w : InfinitePlace F)
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight) : Prop :=
  let W0hat := ProbeWeight.fourier F A.Sf e μ W0
  let V0 := envelope A e μ dt W0
  let M := ProbeWeight.fourierMellin F A.Sf e μ ν W0
  (∀ T : ℝ, 0 < T → Integrable (fun t => W0hat (sheetPoint A T t).val) dt) ∧
  (∀ (σ : ℝ) (k : ℕ), 0 < σ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ T : ℝ, 0 < T →
      Integrable (fun t => logDerivative A w k W0hat (sheetPoint A T t).val) dt ∧
      (∫ t, ‖logDerivative A w k W0hat (sheetPoint A T t).val‖ ∂dt) ≤
        C * T ^ (-σ)) ∧
  (∀ z : ℂ, 0 < z.re →
    Integrable (fun y : (SLocalProduct F A.Sf)ˣ =>
      W0hat y.val * (ProbeWeight.modulus F A.Sf y : ℂ) ^ z) ν ∧
    IntegrableOn (fun T : ℝ => V0 T * (T : ℂ) ^ z / (T : ℂ)) (Set.Ioi 0) ∧
    (∫ T in Set.Ioi (0 : ℝ), V0 T * (T : ℂ) ^ z / (T : ℂ)) = M z) ∧
  DifferentiableOn ℂ M {z | 0 < z.re} ∧
  (∀ (σ0 σ1 B : ℝ), 0 < σ0 → σ0 ≤ σ1 → 0 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc σ0 σ1, ∀ τ : ℝ,
      ‖M ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B)) ∧
  Differentiable ℂ (probeRealWeightMellin W1) ∧
  (∀ (σ0 σ1 B : ℝ), σ0 ≤ σ1 → 0 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc σ0 σ1, ∀ τ : ℝ,
      ‖probeRealWeightMellin W1 ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C * (1 + |τ|) ^ (-B)) ∧
  (∀ (c T : ℝ), 0 < c → 0 < T →
    Integrable (fun τ : ℝ => M ((c : ℂ) + (τ : ℂ) * Complex.I) *
      (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I)) ∧
    V0 T = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ τ : ℝ, M ((c : ℂ) + (τ : ℂ) * Complex.I) *
        (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I))

open MeasureTheory.Measure
variable (A : SArithmeticData F)
local instance : MeasurableSpace A.G := borel _
local instance : BorelSpace A.G := ⟨rfl⟩

lemma norm_pos (x : A.G) : 0 < A.norm x := by
  unfold SArithmeticData.norm
  exact mul_pos (Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.mpr (x.1 w).ne_zero) _)
    (Finset.prod_pos fun v _ => norm_pos_iff.mpr (x.2 v).ne_zero)
lemma norm_mul (x y : A.G) : A.norm (x * y) = A.norm x * A.norm y := by
  simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    Units.val_mul, _root_.norm_mul, mul_pow, Finset.prod_mul_distrib]
  ring
lemma norm_div (x y : A.G) : A.norm (x / y) = A.norm x / A.norm y := by
  simp [SArithmeticData.norm, norm_div, div_pow, Finset.prod_div_distrib, div_mul_div_comm]
lemma continuous_norm : Continuous A.norm := by
  unfold SArithmeticData.norm
  fun_prop
lemma locallyCompact_G : LocallyCompactSpace A.G := by
  letI (v : A.Sf) : LocallyCompactSpace (v.val.adicCompletion F) :=
    (PoissonS.finite_components_locallyCompact F A.Sf).1 v
  infer_instance
lemma secondCountable_G : SecondCountableTopology A.G := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : A.Sf) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (A.complex_place w)).toHomeomorph.secondCountableTopology
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI (v : A.Sf) : SecondCountableTopology (v.val.adicCompletion F)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  letI (w : InfinitePlace F) : SecondCountableTopology w.Completionˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  infer_instance
lemma locallyCompact_G1 : LocallyCompactSpace A.G1 := by
  letI := locallyCompact_G A
  exact IsClosed.locallyCompactSpace (isClosed_singleton.preimage (continuous_norm A))
lemma secondCountable_G1 : SecondCountableTopology A.G1 := by
  letI := secondCountable_G A
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
lemma continuous_localUnits : Continuous (localUnits A) := by
  change Continuous (Homeomorph.prodUnits.symm ∘
    (ContinuousMulEquiv.piUnits.symm.toHomeomorph.prodCongr
      ContinuousMulEquiv.piUnits.symm.toHomeomorph))
  fun_prop
lemma continuous_localUnits_symm : Continuous (localUnits A).symm := by
  change Continuous ((ContinuousMulEquiv.piUnits.toHomeomorph.prodCongr
    ContinuousMulEquiv.piUnits.toHomeomorph) ∘ Homeomorph.prodUnits)
  fun_prop

def normOnePart (x : A.G) : A.G1 :=
  ⟨x / A.radialSection (A.norm x) (norm_pos A x), by
    change A.norm _ = 1
    rw [ProbeSheet.norm_div, A.norm_radialSection, div_self (norm_pos A x).ne']⟩
lemma continuous_normOnePart : Continuous (normOnePart A) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : A.G => x / A.radialSection (A.norm x) _)
  simp only [div_eq_mul_inv]
  have hr : Continuous (fun x : A.G => A.radialSection (A.norm x) (norm_pos A x)) :=
    A.continuous_radialSection.comp
      ((continuous_norm A).subtype_mk fun x => norm_pos A x)
  fun_prop

def logSplit : A.G ≃ₜ Multiplicative ℝ × A.G1 where
  toFun x := (Multiplicative.ofAdd (Real.log (A.norm x)), normOnePart A x)
  invFun p := p.2.val * A.radialSection (Real.exp p.1.toAdd) (Real.exp_pos _)
  left_inv x := by
    change x / A.radialSection (A.norm x) _ * A.radialSection (Real.exp (Real.log (A.norm x))) _ = x
    simp [Real.exp_log (norm_pos A x)]
  right_inv p := by
    have hn : A.norm (p.2.val * A.radialSection (Real.exp p.1.toAdd) (Real.exp_pos _)) =
        Real.exp p.1.toAdd := by
      rw [norm_mul, show A.norm p.2.val = 1 from p.2.property, A.norm_radialSection, one_mul]
    apply Prod.ext
    · change Multiplicative.ofAdd (Real.log _) = _
      rw [hn, Real.log_exp]
      rfl
    · apply Subtype.ext
      change (_ * _) / _ = _
      simp only [hn, mul_div_cancel_right]
  continuous_toFun :=
    (continuous_ofAdd.comp ((continuous_norm A).log
      (fun x => (norm_pos A x).ne'))).prodMk (continuous_normOnePart A)
  continuous_invFun := continuous_subtype_val.comp continuous_snd |>.mul
    (A.continuous_radialSection.comp
      ((Real.continuous_exp.comp (continuous_toAdd.comp continuous_fst)).subtype_mk fun _ => Real.exp_pos _))

lemma logSplit_mul (x y : A.G) : logSplit A (x * y) = logSplit A x * logSplit A y := by
  apply Prod.ext
  · change Multiplicative.ofAdd (Real.log (A.norm (x * y))) =
      Multiplicative.ofAdd (Real.log (A.norm x) + Real.log (A.norm y))
    rw [ProbeSheet.norm_mul, Real.log_mul (norm_pos A x).ne' (norm_pos A y).ne']
  · apply Subtype.ext
    change x * y / A.radialSection (A.norm (x * y)) _ =
      (x / A.radialSection (A.norm x) _) * (y / A.radialSection (A.norm y) _)
    have hs : A.radialSection (A.norm (x * y)) (norm_pos A (x * y)) =
        A.radialSection (A.norm x) (norm_pos A x) * A.radialSection (A.norm y) (norm_pos A y) := by
      simp only [ProbeSheet.norm_mul]
      exact A.radialSection_mul _ _ (norm_pos A x) (norm_pos A y)
    rw [hs]
    exact (div_mul_div_comm x _ y _).symm

def logSplitMul : A.G ≃ₜ* Multiplicative ℝ × A.G1 where
  __ := logSplit A
  map_mul' := logSplit_mul A

lemma map_log_radial : Measure.map Real.log radialMeasure = volume := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure ℝ)
    (s := Set.Ioi 0) (f := Real.log)
    (f' := fun x => ContinuousLinearMap.toSpanSingleton ℝ x⁻¹)
    measurableSet_Ioi.nullMeasurableSet
    (fun x hx => (Real.hasDerivAt_log (ne_of_gt hx)).hasFDerivAt.hasFDerivWithinAt)
    Real.strictMonoOn_log.injOn
  have him : Real.log '' Set.Ioi 0 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    exact ⟨Real.exp u, Real.exp_pos u, Real.log_exp u⟩
  have hd (x : ℝ) : (ContinuousLinearMap.toSpanSingleton ℝ x⁻¹).det = x⁻¹ := by
    exact ContinuousLinearMap.det_toSpanSingleton _
  simp only [hd, him, Measure.restrict_univ] at h
  convert h using 2
  unfold radialMeasure
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp [one_div, abs_of_pos (show 0 < x from hx)]
lemma map_exp_volume : Measure.map Real.exp volume = radialMeasure := by
  rw [← map_log_radial, Measure.map_map Real.continuous_exp.measurable Real.measurable_log]
  calc
    Measure.map (Real.exp ∘ Real.log) radialMeasure = Measure.map id radialMeasure := by
      apply Measure.map_congr
      apply (withDensity_absolutelyContinuous _ _).ae_le
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.exp_log hx
    _ = radialMeasure := Measure.map_id

local instance : MeasurableSpace (Multiplicative ℝ) := borel _
local instance : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
def mulVolume : Measure (Multiplicative ℝ) := Measure.map Multiplicative.ofAdd volume
instance : mulVolume.IsHaarMeasure := by
  let e : ℝ ≃ₜ Multiplicative ℝ := ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  have hfin : IsFiniteMeasureOnCompacts mulVolume :=
    IsFiniteMeasureOnCompacts.map volume e
  have hopen : IsOpenPosMeasure mulVolume := by
    exact continuous_ofAdd.isOpenPosMeasure_map Multiplicative.ofAdd.surjective
  refine { hfin, hopen with
    map_mul_left_eq_self := ?_ }
  intro x
  unfold mulVolume
  rw [Measure.map_map (by fun_prop) continuous_ofAdd.measurable]
  change Measure.map (Multiplicative.ofAdd ∘ (x.toAdd + ·)) volume = _
  rw [← Measure.map_map continuous_ofAdd.measurable (by fun_prop), map_add_left_eq_self]

def localUnitsContinuous : A.G ≃ₜ* (SLocalProduct F A.Sf)ˣ where
  __ := localUnits A
  continuous_toFun := continuous_localUnits A
  continuous_invFun := continuous_localUnits_symm A

def unitLogSplit : (SLocalProduct F A.Sf)ˣ ≃ₜ* Multiplicative ℝ × A.G1 :=
  (localUnitsContinuous A).symm.trans (logSplitMul A)

lemma unitLogSplit_symm_apply (p : Multiplicative ℝ × A.G1) :
    (unitLogSplit A).symm p = sheetPoint A (Real.exp p.1.toAdd) p.2 := by
  change localUnits A (p.2.val * A.radialSection (Real.exp p.1.toAdd) _) = _
  rw [map_mul]
  simp [sheetPoint, ell, Real.exp_pos]

lemma units_val_isEmbedding :
    Topology.IsEmbedding (Units.val : (SLocalProduct F A.Sf)ˣ → SLocalProduct F A.Sf) := by
  have hc : Topology.IsEmbedding (fun x : A.G =>
      ((fun w => (x.1 w).val), (fun v => (x.2 v).val))) :=
    (Topology.IsEmbedding.piMap (fun _ => Units.isEmbedding_val₀)).prodMap
      (Topology.IsEmbedding.piMap (fun _ => Units.isEmbedding_val₀))
  exact hc.comp (localUnitsContinuous A).symm.toHomeomorph.isEmbedding

local instance unitsBorelSpace : BorelSpace (SLocalProduct F A.Sf)ˣ := by
  constructor
  change (borel (SLocalProduct F A.Sf)).comap Units.val = borel _
  rw [← borel_comap, ← (units_val_isEmbedding A).isInducing.eq_induced]

set_option synthInstance.maxHeartbeats 180000 in
lemma measurable_sheetPoint : Measurable (fun p : ℝ × A.G1 => sheetPoint A p.1 p.2) := by
  have he : Measurable (ell A) := by
    unfold ell
    exact Measurable.dite
      (((continuous_localUnits A).comp A.continuous_radialSection).measurable)
      measurable_const measurableSet_Ioi
  have hm : MeasurableMul₂ (SLocalProduct F A.Sf)ˣ := by
    letI := secondCountable_G A
    letI : SecondCountableTopology (SLocalProduct F A.Sf)ˣ :=
      (localUnitsContinuous A).symm.toHomeomorph.secondCountableTopology
    infer_instance
  letI := hm
  letI := secondCountable_G A
  unfold sheetPoint
  exact ((continuous_localUnits A).measurable.comp
    (continuous_subtype_val.comp continuous_snd).measurable).mul (he.comp measurable_fst)

set_option synthInstance.maxHeartbeats 180000 in
lemma sheet_map_log_product (dt : Measure A.G1) [SFinite dt] :
    Measure.map (fun p : ℝ × A.G1 => sheetPoint A p.1 p.2)
      (radialMeasure.prod dt) =
    Measure.map (unitLogSplit A).symm (mulVolume.prod dt) := by
  have hm : Measure.map (fun p : ℝ × A.G1 =>
      (Multiplicative.ofAdd p.1, p.2)) (volume.prod dt) = mulVolume.prod dt := by
    change Measure.map (Prod.map Multiplicative.ofAdd id) (volume.prod dt) = _
    simpa only [Measure.map_id, mulVolume] using
      (Measure.map_prod_map (volume : Measure ℝ) dt
        continuous_ofAdd.measurable measurable_id).symm
  have hr : Measure.map (fun p : ℝ × A.G1 => (Real.exp p.1, p.2))
      (volume.prod dt) = radialMeasure.prod dt := by
    change Measure.map (Prod.map Real.exp id) (volume.prod dt) = _
    simpa only [map_exp_volume, Measure.map_id] using
      (Measure.map_prod_map (volume : Measure ℝ) dt
        Real.continuous_exp.measurable measurable_id).symm
  letI := secondCountable_G A
  have hup : Measurable (fun p : ℝ × A.G1 => (Multiplicative.ofAdd p.1, p.2)) :=
    (continuous_ofAdd.comp continuous_fst |>.prodMk continuous_snd).measurable
  have hus : Measurable (unitLogSplit A).symm :=
    (unitLogSplit A).symm.continuous.measurable
  rw [← hr, ← hm,
    Measure.map_map (measurable_sheetPoint A) (by fun_prop),
    Measure.map_map hus hup]
  congr 1
  funext p
  exact (unitLogSplit_symm_apply A (Multiplicative.ofAdd p.1, p.2)).symm

lemma sheet_map_isHaar (dt : Measure A.G1) [dt.IsHaarMeasure] :
    (Measure.map (fun p : ℝ × A.G1 => sheetPoint A p.1 p.2)
      (radialMeasure.prod dt)).IsHaarMeasure := by
  letI := locallyCompact_G1 A
  letI := secondCountable_G1 A
  rw [sheet_map_log_product A dt]
  letI : (mulVolume.prod dt).IsHaarMeasure := inferInstance
  exact (unitLogSplit A).symm.isHaarMeasure_map (mulVolume.prod dt)

lemma normalized_haar_exists
    (ν : Measure (SLocalProduct F A.Sf)ˣ) [ν.IsHaarMeasure] :
    ∃ dt : Measure A.G1, dt.IsHaarMeasure ∧ HaarDisintegration A ν dt := by
  letI := locallyCompact_G A
  letI := secondCountable_G A
  letI := locallyCompact_G1 A
  letI := secondCountable_G1 A
  letI : LocallyCompactSpace (SLocalProduct F A.Sf)ˣ :=
    (localUnitsContinuous A).symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  letI : SecondCountableTopology (SLocalProduct F A.Sf)ˣ :=
    (localUnitsContinuous A).symm.toHomeomorph.secondCountableTopology
  let dt₀ : Measure A.G1 := Measure.haar
  let ν₀ : Measure (SLocalProduct F A.Sf)ˣ :=
    Measure.map (fun p : ℝ × A.G1 => sheetPoint A p.1 p.2) (radialMeasure.prod dt₀)
  letI : dt₀.IsHaarMeasure := by dsimp [dt₀]; infer_instance
  letI : ν₀.IsHaarMeasure := sheet_map_isHaar A dt₀
  let c : NNReal := ν.haarScalarFactor ν₀
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν ν₀).ne'
  refine ⟨c • dt₀, Measure.IsHaarMeasure.nnreal_smul dt₀ hc, ?_⟩
  unfold HaarDisintegration
  rw [Measure.prod_smul_right, Measure.map_smul c (measurable_sheetPoint A).aemeasurable]
  exact Measure.isMulLeftInvariant_eq_smul ν ν₀

lemma modulus_localUnits (A : SArithmeticData F) (x : A.G) :
    ProbeWeight.modulus F A.Sf (localUnits A x) = A.norm x := by
  rfl
lemma modulus_sheetPoint (A : SArithmeticData F) (T : ℝ) (hT : 0 < T) (t : A.G1) :
    ProbeWeight.modulus F A.Sf (sheetPoint A T t) = T := by
  unfold sheetPoint ell
  rw [dif_pos hT, ← map_mul, modulus_localUnits, ProbeSheet.norm_mul,
    show A.norm t.val = 1 from t.property, A.norm_radialSection, one_mul]

lemma radial_integrable_iff (f : ℝ → ℂ) :
    Integrable f radialMeasure ↔ IntegrableOn (fun T => f T / (T : ℂ)) (Set.Ioi 0) := by
  unfold radialMeasure
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  have hp : 0 < T := hT
  simp only [one_div, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), Complex.ofReal_inv, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, smul_eq_mul]
  ring
lemma radial_integral (f : ℝ → ℂ) :
    (∫ T, f T ∂radialMeasure) = ∫ T in Set.Ioi (0 : ℝ), f T / (T : ℂ) := by
  unfold radialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  have hp : 0 < T := hT
  simp only [one_div, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), Complex.ofReal_inv, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, smul_eq_mul]
  ring

lemma sheet_mellin_of_integrable (A : SArithmeticData F)
    (ν : Measure (SLocalProduct F A.Sf)ˣ) (dt : Measure A.G1) [dt.IsHaarMeasure]
    (hdis : HaarDisintegration A ν dt) (f : (SLocalProduct F A.Sf)ˣ → ℂ) (z : ℂ)
    (hi : Integrable (fun y => f y * (ProbeWeight.modulus F A.Sf y : ℂ) ^ z) ν) :
    IntegrableOn (fun T : ℝ => (∫ t, f (sheetPoint A T t) ∂dt) * (T : ℂ) ^ z / (T : ℂ))
      (Set.Ioi 0) ∧
    (∫ T in Set.Ioi (0 : ℝ), (∫ t, f (sheetPoint A T t) ∂dt) * (T : ℂ) ^ z / (T : ℂ)) =
      ∫ y, f y * (ProbeWeight.modulus F A.Sf y : ℂ) ^ z ∂ν := by
  letI := locallyCompact_G1 A
  letI := secondCountable_G1 A
  have hs : SFinite radialMeasure := by unfold radialMeasure; infer_instance
  letI := hs
  let g : ℝ × A.G1 → ℂ := fun p => f (sheetPoint A p.1 p.2) *
    (ProbeWeight.modulus F A.Sf (sheetPoint A p.1 p.2) : ℂ) ^ z
  have hig : Integrable g (radialMeasure.prod dt) := by
    rw [hdis] at hi
    exact hi.comp_aemeasurable (measurable_sheetPoint A).aemeasurable
  have hae : (fun T : ℝ => ∫ t, g (T, t) ∂dt) =ᶠ[ae radialMeasure]
      (fun T : ℝ => (∫ t, f (sheetPoint A T t) ∂dt) * (T : ℂ) ^ z) := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    dsimp [g]
    simp only [modulus_sheetPoint A T hT, integral_mul_const]
  refine ⟨(radial_integrable_iff _).mp (hig.integral_prod_left.congr hae), ?_⟩
  rw [← radial_integral, ← integral_congr_ae hae, ← integral_prod g hig]
  rw [hdis] at hi ⊢
  exact (integral_map (measurable_sheetPoint A).aemeasurable hi.aestronglyMeasurable).symm

lemma complexNormFlow_zero (A : SArithmeticData F) (w : InfinitePlace F)
    (x : SLocalProduct F A.Sf) : complexNormFlow A w 0 x = x := by
  apply Prod.ext
  · dsimp [complexNormFlow]
    simp only [zero_div, Real.exp_zero, Complex.ofReal_one, map_one, one_mul]
    exact Function.update_eq_self w x.1
  · rfl
lemma logDerivative_zero (A : SArithmeticData F) (w : InfinitePlace F)
    (f : SLocalProduct F A.Sf → ℂ) (x : SLocalProduct F A.Sf) :
    logDerivative A w 0 f x = f x := by
  simp [logDerivative, iteratedDeriv_zero, complexNormFlow_zero]

end ProbeSheet

open Filter Asymptotics
open scoped Topology

namespace ProbeSheet.MellinProof
private theorem realWeight_eventually_zero_top (W : ProbeRealAnnularWeight) :
    (fun t : ℝ => (W t : ℂ)) =ᶠ[atTop] 0 := by
  have h := (hasCompactSupport_iff_eventuallyEq.mp W.compactSupport).filter_mono
    ((atTop_le_cocompact : (atTop : Filter ℝ) ≤ cocompact ℝ).trans
      cocompact_le_coclosedCompact)
  filter_upwards [h] with t ht
  simp [ht]
private theorem realWeight_eventually_zero_zero (W : ProbeRealAnnularWeight) :
    (fun t : ℝ => (W t : ℂ)) =ᶠ[𝓝[>] 0] 0 := by
  have hz : (0 : ℝ) ∉ tsupport W.toFun := by
    intro h
    exact lt_irrefl (0 : ℝ) (W.support_positive h)
  have h : W.toFun =ᶠ[𝓝[>] (0 : ℝ)] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hz).filter_mono nhdsWithin_le_nhds
  filter_upwards [h] with t ht
  simp [ht]
private theorem realWeight_mellin_eq (W : ProbeRealAnnularWeight) :
    probeRealWeightMellin W = mellin (fun t : ℝ => (W t : ℂ)) := by
  funext z
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  simp only [smul_eq_mul]
  rw [Complex.cpow_sub _ _ hn]
  simp only [Complex.cpow_one]
  ring
theorem realWeight_mellin_differentiable (W : ProbeRealAnnularWeight) :
    Differentiable ℂ (probeRealWeightMellin W) := by
  rw [realWeight_mellin_eq]
  intro z
  apply mellin_differentiableAt_of_isBigO_rpow
    (a := z.re + 1) (b := z.re - 1)
  · exact (Complex.continuous_ofReal.comp W.smooth.continuous).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  · exact (isBigO_zero _ _).congr' (realWeight_eventually_zero_top W).symm Filter.EventuallyEq.rfl
  · linarith
  · exact (isBigO_zero _ _).congr' (realWeight_eventually_zero_zero W).symm Filter.EventuallyEq.rfl
  · linarith
theorem realWeight_mellin_convergent (W : ProbeRealAnnularWeight) (z : ℂ) :
    MellinConvergent (fun t : ℝ => (W t : ℂ)) z := by
  apply mellinConvergent_of_isBigO_rpow (a := z.re + 1) (b := z.re - 1)
  · exact (Complex.continuous_ofReal.comp W.smooth.continuous).continuousOn.locallyIntegrableOn
      measurableSet_Ioi
  · exact (isBigO_zero _ _).congr' (realWeight_eventually_zero_top W).symm Filter.EventuallyEq.rfl
  · linarith
  · exact (isBigO_zero _ _).congr' (realWeight_eventually_zero_zero W).symm Filter.EventuallyEq.rfl
  · linarith

private theorem cpow_mul_integrable {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : tsupport f ⊆ Set.Ioi 0) (z : ℂ) :
    Integrable (fun t : ℝ => (t : ℂ) ^ z * f t) := by
  have hcs : HasCompactSupport (fun t : ℝ => (t : ℂ) ^ z * f t) := hc.mul_left
  apply Continuous.integrable_of_hasCompactSupport ?_ hcs
  apply continuous_of_tsupport
  intro t ht
  have ht' : t ∈ tsupport f := tsupport_mul_subset_right ht
  have hpos : 0 < t := hp ht'
  exact ((continuousAt_cpow_const (by simpa using hpos)).comp
    Complex.continuous_ofReal.continuousAt).mul hf.continuousAt
private theorem cpow_derivative (z : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ z) (z * (t : ℂ) ^ (z - 1)) t := by
  simpa only [mul_one, id_eq] using
    ((hasDerivAt_id (t : ℂ)).cpow_const (c := z) (by simpa using ht)).comp_ofReal

theorem annular_mellin_logDerivative {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hp : tsupport f ⊆ Set.Ioi 0) (z : ℂ) :
    mellin (fun t : ℝ => (t : ℂ) * deriv f t) z = -z * mellin f z := by
  have hdc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdp : tsupport (deriv f) ⊆ Set.Ioi 0 := tsupport_deriv_subset.trans hp
  have hi := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ => (t : ℂ) ^ z) (v := f)
    (u' := fun t : ℝ => z * (t : ℂ) ^ (z - 1)) (v' := deriv f)
    (fun t ht => cpow_derivative z t (hp ht))
    (fun t _ => (hf.differentiable (by simp) t).hasDerivAt)
    (cpow_mul_integrable hdc hc.deriv hdp z)
    (by simpa only [Pi.mul_def, mul_assoc] using
      (cpow_mul_integrable hf.continuous hc hp (z - 1)).const_mul z)
    (cpow_mul_integrable hf.continuous hc hp z)
  simp only [Pi.mul_def, mul_assoc, integral_const_mul] at hi
  have hleft : mellin (fun t : ℝ => (t : ℂ) * deriv f t) z =
      ∫ t : ℝ, (t : ℂ) ^ z * deriv f t := by
    unfold mellin
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · apply integral_congr_ae
      filter_upwards [] with t
      by_cases ht : 0 < t
      · rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]
        simp only [smul_eq_mul]
        field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
      · have hd : deriv f t = 0 := deriv_of_notMem_tsupport (fun h => ht (hp h))
        simp [hd]
    · intro t ht
      have hd : deriv f t = 0 := deriv_of_notMem_tsupport (fun h => ht (hp h))
      simp [hd]
  have hright : mellin f z = ∫ t : ℝ, (t : ℂ) ^ (z - 1) * f t := by
    unfold mellin
    simp only [smul_eq_mul]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hd : f t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hp h))
    simp [hd]
  rw [hleft, hright]
  simpa [neg_mul] using hi

private theorem globalMellin_eq {f : ℝ → ℂ} (hp : tsupport f ⊆ Set.Ioi 0) (z : ℂ) :
    mellin f z = ∫ t : ℝ, (t : ℂ) ^ (z - 1) * f t := by
  unfold mellin
  simp only [smul_eq_mul]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  simp [image_eq_zero_of_notMem_tsupport (fun h => ht (hp h))]
theorem annular_mellin_bounded_on_strip {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hp : tsupport f ⊆ Set.Ioi 0)
    (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖mellin f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C := by
  let g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ ((a : ℂ) - 1) * f t‖ +
    ‖(t : ℂ) ^ ((b : ℂ) - 1) * f t‖
  have hg : Integrable g := (cpow_mul_integrable hf hc hp _).norm.add (cpow_mul_integrable hf hc hp _).norm
  refine ⟨∫ t, g t, integral_nonneg (fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro σ hσ τ
  rw [globalMellin_eq hp]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (cpow_mul_integrable hf hc hp _).norm hg
  filter_upwards [] with t
  by_cases ht : 0 < t
  · simp only [g, _root_.norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero,
      zero_mul, sub_zero, add_zero]
    have hh : t ^ (σ - 1) ≤ t ^ (a - 1) + t ^ (b - 1) := by
      by_cases ht1 : t ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1 (sub_le_sub_right hσ.1 1)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
      · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht1) (sub_le_sub_right hσ.2 1)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))
    calc
      t ^ (σ - 1) * ‖f t‖ ≤ (t ^ (a - 1) + t ^ (b - 1)) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ = _ := by ring
  · have hz : f t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hp h))
    simp [g, hz]

 noncomputable def eulerIterate (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n + 1 => fun t => (t : ℂ) * deriv (eulerIterate f n) t
private theorem eulerIterate_properties {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hp : tsupport f ⊆ Set.Ioi 0) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (eulerIterate f n) ∧ HasCompactSupport (eulerIterate f n) ∧
    tsupport (eulerIterate f n) ⊆ Set.Ioi 0 := by
  induction n with
  | zero => exact ⟨hf, hc, hp⟩
  | succ n ih =>
    refine ⟨?_, ih.2.1.deriv.mul_left, tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans ih.2.2)⟩
    dsimp only [eulerIterate]
    exact (Complex.ofRealCLM.contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t : ℂ))).mul
      ((contDiff_infty_iff_deriv.mp ih.1).2)
private theorem eulerIterate_mellin {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hp : tsupport f ⊆ Set.Ioi 0) (n : ℕ) (z : ℂ) :
    mellin (eulerIterate f n) z = (-z) ^ n * mellin f z := by
  induction n with
  | zero => simp [eulerIterate]
  | succ n ih =>
    obtain ⟨hs, hc', hp'⟩ := eulerIterate_properties hf hc hp n
    rw [eulerIterate, annular_mellin_logDerivative hs hc' hp', ih, pow_succ]
    ring
theorem annular_mellin_rapid_on_strip {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hp : tsupport f ⊆ Set.Ioi 0) (a b B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖mellin f ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B) := by
  obtain ⟨n, hn⟩ := exists_nat_ge B
  obtain ⟨C0, hC0, hbound0⟩ := annular_mellin_bounded_on_strip hf.continuous hc hp a b
  obtain ⟨hs, hc', hp'⟩ := eulerIterate_properties hf hc hp n
  obtain ⟨Cn, hCn, hboundn⟩ := annular_mellin_bounded_on_strip hs.continuous hc' hp' a b
  refine ⟨(C0 + Cn) * 2 ^ n, mul_nonneg (add_nonneg hC0 hCn) (by positivity), ?_⟩
  intro σ hσ τ
  let z : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
  have hzn : ‖z‖ ^ n * ‖mellin f z‖ ≤ Cn := by
    have h := hboundn σ hσ τ
    rw [eulerIterate_mellin hf hc hp n, _root_.norm_mul, norm_pow, norm_neg] at h
    exact h
  have hτz : |τ| ≤ ‖z‖ := by
    simpa [z] using Complex.abs_im_le_norm z
  have hbase : 1 ≤ 1 + |τ| := le_add_of_nonneg_right (abs_nonneg τ)
  have hpow : (1 + |τ|) ^ B ≤ (1 + |τ|) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hbase hn
  have hprod : ‖mellin f z‖ * (1 + |τ|) ^ n ≤ (C0 + Cn) * 2 ^ n := by
    by_cases hτ : |τ| ≤ 1
    · have hh : (1 + |τ|) ^ n ≤ (2 : ℝ) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      exact (mul_le_mul (hbound0 σ hσ τ) hh (by positivity) hC0).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCn) (by positivity))
    · have hh : (1 + |τ|) ^ n ≤ (2 : ℝ) ^ n * ‖z‖ ^ n := by
        rw [← mul_pow]
        apply pow_le_pow_left₀ (by positivity)
        linarith
      calc
        ‖mellin f z‖ * (1 + |τ|) ^ n ≤ ‖mellin f z‖ * (2 ^ n * ‖z‖ ^ n) :=
          mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _ = (‖z‖ ^ n * ‖mellin f z‖) * 2 ^ n := by ring
        _ ≤ Cn * 2 ^ n := mul_le_mul_of_nonneg_right hzn (by positivity)
        _ ≤ (C0 + Cn) * 2 ^ n :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) (by positivity)
  have hprodB : ‖mellin f z‖ * (1 + |τ|) ^ B ≤ (C0 + Cn) * 2 ^ n :=
    (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans hprod
  rw [Real.rpow_neg (by positivity)]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) B)).mpr hprodB

theorem realWeight_mellin_rapid_on_strip (W : ProbeRealAnnularWeight)
    (a b B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
      ‖probeRealWeightMellin W ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C * (1 + |τ|) ^ (-B) := by
  rw [realWeight_mellin_eq]
  apply annular_mellin_rapid_on_strip (Complex.ofRealCLM.contDiff.comp W.smooth)
    (W.compactSupport.comp_left (by simp))
  · exact (tsupport_comp_subset Complex.ofReal_zero W.toFun).trans W.support_positive
  · exact hB

theorem vertical_integrable_of_quadratic_decay (M : ℂ → ℂ) (c C : ℝ)
    (hmeas : AEStronglyMeasurable (fun τ : ℝ => M ((c : ℂ) + (τ : ℂ) * Complex.I)))
    (hbound : ∀ τ : ℝ, ‖M ((c : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-2 : ℝ)) :
    Complex.VerticalIntegrable M c := by
  have hkernel : Integrable (fun τ : ℝ => (1 + |τ|) ^ (-2 : ℝ)) := by
    simpa only [Real.norm_eq_abs] using (integrable_one_add_norm (E := ℝ) (r := 2) (by simp))
  exact (hkernel.const_mul C).mono' hmeas (Filter.Eventually.of_forall hbound)

theorem inverse_kernel_integrable (M : ℂ → ℂ) (c T : ℝ) (hT : 0 < T)
    (hM : Complex.VerticalIntegrable M c) :
    Integrable (fun τ : ℝ => M ((c : ℂ) + (τ : ℂ) * Complex.I) *
      (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I)) := by
  have hk : Continuous (fun τ : ℝ => (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I)) := by
    apply Continuous.const_cpow
    · fun_prop
    · exact Or.inl (Complex.ofReal_ne_zero.mpr hT.ne')
  apply (hM.norm.const_mul (T ^ (-c))).mono'
    (hM.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  filter_upwards [] with τ
  simp only [Pi.mul_apply]
  rw [_root_.norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hT]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  exact le_of_eq (mul_comm _ _)

theorem mellin_inversion_explicit (f : ℝ → ℂ) (M : ℂ → ℂ) (c T : ℝ) (hT : 0 < T)
    (hconv : MellinConvergent f c) (hM : Complex.VerticalIntegrable M c)
    (heq : ∀ τ : ℝ, mellin f ((c : ℂ) + (τ : ℂ) * Complex.I) =
      M ((c : ℂ) + (τ : ℂ) * Complex.I)) (hcont : ContinuousAt f T) :
    Integrable (fun τ : ℝ => M ((c : ℂ) + (τ : ℂ) * Complex.I) *
      (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I)) ∧
    f T = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ τ : ℝ, M ((c : ℂ) + (τ : ℂ) * Complex.I) *
        (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I) := by
  refine ⟨inverse_kernel_integrable M c T hT hM, ?_⟩
  have hFm : Complex.VerticalIntegrable (mellin f) c := by
    unfold Complex.VerticalIntegrable
    have hh := hM
    unfold Complex.VerticalIntegrable at hh
    simpa only [heq] using hh
  have hi := mellinInv_mellin_eq c f hT hconv hFm hcont
  rw [← hi]
  unfold mellinInv
  simp only [heq, smul_eq_mul, Complex.real_smul, one_div, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat, neg_add]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with τ
  simp only [sub_eq_add_neg, mul_comm]

lemma mellinConvergent_iff_explicit (f : ℝ → ℂ) (z : ℂ) :
    MellinConvergent f z ↔
      IntegrableOn (fun T : ℝ => f T * (T : ℂ) ^ z / (T : ℂ)) (Set.Ioi 0) := by
  unfold MellinConvergent
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
  have hn : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
  simp only [smul_eq_mul, Complex.cpow_sub _ _ hn, Complex.cpow_one]
  ring
lemma mellin_eq_explicit (f : ℝ → ℂ) (z : ℂ) :
    mellin f z = ∫ T in Set.Ioi (0 : ℝ), f T * (T : ℂ) ^ z / (T : ℂ) := by
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro T hT
  have hn : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hT)
  simp only [smul_eq_mul, Complex.cpow_sub _ _ hn, Complex.cpow_one]
  ring

theorem positive_profile_mellin_inversion (V : ℝ → ℂ) (M : ℂ → ℂ)
    (hconv : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun T : ℝ => V T * (T : ℂ) ^ z / (T : ℂ)) (Set.Ioi 0))
    (heq : ∀ z : ℂ, 0 < z.re →
      (∫ T in Set.Ioi (0 : ℝ), V T * (T : ℂ) ^ z / (T : ℂ)) = M z)
    (hhol : DifferentiableOn ℂ M {z | 0 < z.re})
    (hdecay : ∀ (a b B : ℝ), 0 < a → a ≤ b → 0 ≤ B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
        ‖M ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B))
    (hcont : ContinuousOn V (Set.Ioi 0)) (c T : ℝ) (hc : 0 < c) (hT : 0 < T) :
    Integrable (fun τ : ℝ => M ((c : ℂ) + (τ : ℂ) * Complex.I) *
      (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I)) ∧
    V T = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ τ : ℝ, M ((c : ℂ) + (τ : ℂ) * Complex.I) *
        (T : ℂ) ^ (-(c : ℂ) - (τ : ℂ) * Complex.I) := by
  have hline : Continuous (fun τ : ℝ => M ((c : ℂ) + (τ : ℂ) * Complex.I)) := by
    apply hhol.continuousOn.comp_continuous (by fun_prop)
    intro τ
    simpa using hc
  obtain ⟨C, _, hb⟩ := hdecay c c 2 hc le_rfl (by norm_num)
  have hint := vertical_integrable_of_quadratic_decay M c C hline.aestronglyMeasurable
    (hb c ⟨le_rfl, le_rfl⟩)
  apply mellin_inversion_explicit V M c T hT
    ((mellinConvergent_iff_explicit _ _).mpr (hconv c hc)) hint
  · intro τ
    rw [mellin_eq_explicit]
    apply heq
    simpa using hc
  · exact (hcont T hT).continuousAt (isOpen_Ioi.mem_nhds hT)

theorem positive_profile_mellin_holomorphic (V : ℝ → ℂ) (M : ℂ → ℂ)
    (hcont : ContinuousOn V (Set.Ioi 0))
    (heq : ∀ z : ℂ, 0 < z.re →
      (∫ T in Set.Ioi (0 : ℝ), V T * (T : ℂ) ^ z / (T : ℂ)) = M z)
    (hbound : ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∀ T : ℝ, 0 < T →
      ‖V T‖ ≤ C * T ^ (-σ)) :
    DifferentiableOn ℂ M {z | 0 < z.re} := by
  have hu : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  intro z hz
  have hzpos : 0 < z.re := hz
  obtain ⟨Ca, hCa⟩ := hbound (z.re + 1) (by linarith)
  obtain ⟨Cb, hCb⟩ := hbound (z.re / 2) (by linarith)
  have htop : V =O[atTop] (fun T : ℝ => T ^ (-(z.re + 1))) := by
    apply IsBigO.of_bound Ca
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hT.le _)] using hCa T hT
  have hzero : V =O[𝓝[>] 0] (fun T : ℝ => T ^ (-(z.re / 2))) := by
    apply IsBigO.of_bound Cb
    filter_upwards [self_mem_nhdsWithin] with T hT
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hT) _)] using hCb T hT
  have hd : DifferentiableAt ℂ (mellin V) z :=
    mellin_differentiableAt_of_isBigO_rpow (hcont.locallyIntegrableOn measurableSet_Ioi)
      htop (by linarith) hzero (by linarith)
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds hz] with s hs
  exact ((mellin_eq_explicit V s).trans (heq s hs)).symm

end ProbeSheet.MellinProof

theorem probe_sheet_norm_one_haar_exists (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν) :
    ∃ dt : @Measure A.G1 (borel _),
      @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt ∧
      ProbeSheet.HaarDisintegration A ν dt := by
  letI : MeasurableSpace (SLocalProduct F A.Sf) := borel _
  letI : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩
  letI : MeasurableSpace A.G1 := borel _
  letI : BorelSpace A.G1 := ⟨rfl⟩
  letI := hν
  exact ProbeSheet.normalized_haar_exists A ν

theorem probe_sheet_mellin_estimates_of_disintegration (F : Type) [Field F] [NumberField F]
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
    (w : InfinitePlace F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x}) :
    ProbeSheet.MellinEstimates A e μ ν dt w W0 W1 := by
  letI : MeasurableSpace (SLocalProduct F A.Sf) := borel _
  letI : BorelSpace (SLocalProduct F A.Sf) := ⟨rfl⟩
  letI : MeasurableSpace A.G1 := borel _
  letI : BorelSpace A.G1 := ⟨rfl⟩
  letI := hdt
  let M := ProbeWeight.fourierMellin F A.Sf e μ ν W0
  let V := ProbeSheet.envelope A e μ dt W0
  have hglobal : ∀ z : ℂ, 0 < z.re → Integrable
      (fun y : (SLocalProduct F A.Sf)ˣ => ProbeWeight.fourier F A.Sf e μ W0 y.val *
        (ProbeWeight.modulus F A.Sf y : ℂ) ^ z) ν := by
    exact ProbeSheetFourierMellinBounds.fourier_mellin_integrable A e he hne μ ν hμ hν W0
      hW0 hcompact hannular
  have hprofile : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun T : ℝ => V T * (T : ℂ) ^ z / (T : ℂ)) (Set.Ioi 0) ∧
      (∫ T in Set.Ioi (0 : ℝ), V T * (T : ℂ) ^ z / (T : ℂ)) = M z := by
    intro z hz
    exact ProbeSheet.sheet_mellin_of_integrable A ν dt hnormalized
      (fun y => ProbeWeight.fourier F A.Sf e μ W0 y.val) z (hglobal z hz)
  have hdecay : ∀ (a b B : ℝ), 0 < a → a ≤ b → 0 ≤ B →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ τ : ℝ,
        ‖M ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-B) := by
    exact ProbeSheetFourierMellinBounds.fourier_mellin_rapid_on_strip A e he hne μ ν hμ hν W0
      hW0 hcompact hannular
  have hcont : ContinuousOn V (Set.Ioi 0) := by
    exact ProbeSheetFourierMellinBounds.positive_sheet_continuous A e he hne μ dt hμ hdt W0
      hW0 hcompact hannular
  have hsheet : ∀ (σ : ℝ) (k : ℕ), 0 < σ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : ℝ, 0 < T →
        Integrable (fun t => ProbeSheet.logDerivative A w k
          (ProbeWeight.fourier F A.Sf e μ W0) (ProbeSheet.sheetPoint A T t).val) dt ∧
        (∫ t, ‖ProbeSheet.logDerivative A w k (ProbeWeight.fourier F A.Sf e μ W0)
          (ProbeSheet.sheetPoint A T t).val‖ ∂dt) ≤ C * T ^ (-σ) := by
    exact ProbeSheetFourierMellinBounds.sheet_log_derivative_bounds A e he hne μ dt hμ hdt w W0
      hW0 hcompact hannular
  have henvelopeBound : ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, ∀ T : ℝ, 0 < T →
      ‖V T‖ ≤ C * T ^ (-σ) := by
    intro σ hσ
    obtain ⟨C, hC, hbound⟩ := hsheet σ 0 hσ
    refine ⟨C, ?_⟩
    intro T hT
    apply (norm_integral_le_integral_norm _).trans
    simpa only [ProbeSheet.logDerivative_zero] using (hbound T hT).2
  have hhol : DifferentiableOn ℂ M {z | 0 < z.re} :=
    ProbeSheet.MellinProof.positive_profile_mellin_holomorphic V M hcont
      (fun z hz => (hprofile z hz).2) henvelopeBound
  unfold ProbeSheet.MellinEstimates
  refine ⟨?_, hsheet, ?_, hhol, hdecay,
    ProbeSheet.MellinProof.realWeight_mellin_differentiable W1, ?_, ?_⟩
  · intro T hT
    obtain ⟨C, hC, hbound⟩ := hsheet 1 0 (by norm_num)
    simpa only [ProbeSheet.logDerivative_zero] using (hbound T hT).1
  · intro z hz
    exact ⟨hglobal z hz, hprofile z hz⟩
  · intro σ0 σ1 B _ hB
    exact ProbeSheet.MellinProof.realWeight_mellin_rapid_on_strip W1 σ0 σ1 B hB
  · exact ProbeSheet.MellinProof.positive_profile_mellin_inversion V M
      (fun z hz => (hprofile z hz).1) (fun z hz => (hprofile z hz).2) hhol hdecay hcont

theorem probe_sheet_mellin_estimates (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν)
    (w : InfinitePlace F) (W0 : SLocalProduct F A.Sf → ℂ)
    (W1 : ProbeRealAnnularWeight) (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x}) :
    ∃ dt : @Measure A.G1 (borel _),
      @Measure.IsHaarMeasure A.G1 _ _ (borel _) dt ∧
      ProbeSheet.HaarDisintegration A ν dt ∧
      ProbeSheet.MellinEstimates A e μ ν dt w W0 W1 := by
  obtain ⟨dt, hdt, hdisintegration⟩ := probe_sheet_norm_one_haar_exists F A ν hν
  exact ⟨dt, hdt, hdisintegration,
    probe_sheet_mellin_estimates_of_disintegration F A e he htrace hne μ ν dt
      hμ hν hdt hdisintegration w W0 W1 hW0 hcompact hannular⟩

end
end DedekindZetaZeroFree

end
