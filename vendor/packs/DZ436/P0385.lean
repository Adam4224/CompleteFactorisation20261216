-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0349
public import DZ436.P0363
public import DZ436.P0372
public import DZ436.P0343
public import DZ436.P0292
public import DZ436.P0255
public import DZ436.P0260
public import DZ436.P0252
public import DZ436.P0357
public import DZ436.P0316
public import DZ436.P0284
public import DZ436.P0351
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import DZ436.P0379
public import DZ436.P0327
public import DZ436.P0222
public import DZ436.P0367
public import DZ436.P0359
public import DZ436.P0227
public import DZ436.P0331

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.FiniteAdelicCoordinateCharts
section








noncomputable section

open scoped NumberField BigOperators Classical WithZero
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.FiniteHaarCharts

variable (F : Type) [Field F] [NumberField F]

abbrev Places := HeightOneSpectrum (𝓞 F)

def localMass (v : Places F) : ℝ :=
  (localNormalizedHaar F v
    (v.adicCompletionIntegers F : Set (v.adicCompletion F))).toReal

 def ringEquiv (v : Places F) :
    (TraceBaseChange.targetRaw F v).valuationSubring ≃+* Valued.integer (v.adicCompletion F) where
  toFun x := ⟨x, (Set.ext_iff.mp (LocalConductor.target_integerRing_eq F v) x).mp x.property⟩
  invFun x := ⟨x, (Set.ext_iff.mp (LocalConductor.target_integerRing_eq F v) x).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
private theorem integers (v : Places F) :
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).Integers (TraceBaseChange.targetRaw F v).valuationSubring where
  hom_inj := Subtype.val_injective
  map_le_one x := (ringEquiv F v x).property
  exists_of_le_one {x} hx := ⟨(ringEquiv F v).symm ⟨x,hx⟩,rfl⟩
private theorem val_integerMap (v : Places F) (x : 𝓞 F) :
    Valued.v (TraceBaseChange.integerMap F v x : v.adicCompletion F) = v.intValuation x := by
  change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) x) = _
  exact (v.valuedAdicCompletion_eq_valuation (K := F) x).trans (v.valuation_of_algebraMap (K := F) x)
private theorem integerMap_irreducible (v : Places F) (x : 𝓞 F)
    (hx : v.intValuation x = WithZero.exp (-1)) :
    Irreducible (TraceBaseChange.integerMap F v x) := by
  letI := (TraceBaseChange.targetRaw F v).valuationSubring_isDiscreteValuationRing
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
  · intro h
    have hv := val_integerMap F v x
    rw [h] at hv
    change Valued.v (0 : v.adicCompletion F) = _ at hv
    rw [map_zero, hx] at hv
    exact WithZero.exp_ne_zero hv.symm
  · ext a
    rw [← SetLike.mem_coe (p := Ideal.span {TraceBaseChange.integerMap F v x}),
      Valuation.Integers.coe_span_singleton_eq_setOfPred_le_v_algebraMap (integers F v)]
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, (integers F v).isUnit_iff_valuation_eq_one]
    change Valued.v (a : v.adicCompletion F) ≠ 1 ↔ Valued.v (a : v.adicCompletion F) ≤ Valued.v (TraceBaseChange.integerMap F v x : v.adicCompletion F)
    rw [val_integerMap F v x, hx]
    have ha : Valued.v (a : v.adicCompletion F) ≤ 1 := (integers F v).map_le_one a
    generalize Valued.v (a : v.adicCompletion F) = g at *
    induction g using WithZero.expRecOn with
    | zero => simp
    | exp i =>
      have hi : i ≤ 0 := by simpa using ha
      have hh : WithZero.exp i ≠ 1 ↔ i < 0 := by
        rw [ne_iff_lt_iff_le.mpr ha]
        simp
      rw [hh, WithZero.exp_le_exp]
      omega
private theorem map_prime (v : Places F) :
    Ideal.map (TraceBaseChange.integerMap F v) v.asIdeal =
      IsLocalRing.maximalIdeal (TraceBaseChange.targetRaw F v).valuationSubring := by
  letI := (TraceBaseChange.targetRaw F v).valuationSubring_isDiscreteValuationRing
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (integers F v).isUnit_iff_valuation_eq_one]
    change Valued.v (TraceBaseChange.integerMap F v x : v.adicCompletion F) ≠ 1
    rw [val_integerMap]
    exact ne_of_lt ((v.intValuation_lt_one_iff_mem x).mpr hx)
  · obtain ⟨x, hx⟩ := v.intValuation_exists_uniformizer
    rw [(integerMap_irreducible F v x hx).maximalIdeal_eq]
    apply Ideal.span_le.mpr
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    apply Ideal.mem_map_of_mem
    apply (v.intValuation_lt_one_iff_mem x).mp
    rw [hx]
    simpa using (show (-1 : ℤ) < 0 by omega)
private theorem map_other_prime (v w : Places F) (hvw : w ≠ v) :
    Ideal.map (TraceBaseChange.integerMap F v) w.asIdeal = ⊤ := by
  have hnot : ¬ w.asIdeal ≤ v.asIdeal := by
    intro h
    apply hvw
    apply HeightOneSpectrum.ext
    exact w.isMaximal.eq_of_le v.isPrime.ne_top h
  obtain ⟨x, hxw, hxv⟩ := SetLike.not_le_iff_exists.mp hnot
  have hxunit : IsUnit (TraceBaseChange.integerMap F v x) := by
    rw [(integers F v).isUnit_iff_valuation_eq_one]
    change Valued.v (TraceBaseChange.integerMap F v x : v.adicCompletion F) = 1
    rw [val_integerMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr hxv
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxw) hxunit
private theorem map_different_pow (v : Places F) :
    Ideal.map (TraceBaseChange.integerMap F v) (differentIdeal ℤ (𝓞 F)) =
      IsLocalRing.maximalIdeal (TraceBaseChange.targetRaw F v).valuationSubring ^ DifferentMass.exponent F v := by
  let s := (DifferentMass.exponent_finite_support F).toFinset
  have hs (w : Places F) (hw : DifferentMass.exponent F w ≠ 0) : w ∈ s :=
    (DifferentMass.exponent_finite_support F).mem_toFinset.mpr hw
  have hfactor : (∏ w ∈ s, w.asIdeal ^ DifferentMass.exponent F w) = differentIdeal ℤ (𝓞 F) := by
    rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity (DifferentMass.differentIdeal_ne_bot F)]
    symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    apply hs
    intro h
    exact hw (by simp [DifferentMass.exponent] at h ⊢; simp [h])
  rw [← hfactor]
  change (Ideal.mapHom (TraceBaseChange.integerMap F v)) _ = _
  rw [map_prod]
  change (∏ w ∈ s, Ideal.map (TraceBaseChange.integerMap F v) (w.asIdeal ^ DifferentMass.exponent F w)) = _
  simp_rw [Ideal.map_pow]
  by_cases hv : v ∈ s
  · rw [Finset.prod_eq_single v]
    · rw [map_prime]
    · intro w hw hwv
      rw [map_other_prime F v w hwv]
      simp
    · exact fun h => False.elim (h hv)
  · have he : DifferentMass.exponent F v = 0 := by
      by_contra h
      exact hv (hs v h)
    rw [he, pow_zero]
    apply Finset.prod_eq_one
    intro w hw
    rw [map_other_prime F v w (fun h => hv (h ▸ hw))]
    simp
private theorem exponent_comparison (v : Places F) :
    localDifferentExponent F v = DifferentMass.exponent F v := by
  letI := (TraceBaseChange.targetRaw F v).valuationSubring_isDiscreteValuationRing
  have h := (TraceBaseChange.map_globalDifferent_eq_localDifferent F v).symm.trans (map_different_pow F v)
  change localDifferent F v = _ at h
  rw [localDifferent_eq_maximalIdeal_pow] at h
  change IsLocalRing.maximalIdeal (TraceBaseChange.targetRaw F v).valuationSubring ^ localDifferentExponent F v = _ at h
  have hh := congrArg Order.coheight h
  rw [IsDiscreteValuationRing.coheight_pow_maximalIdeal, IsDiscreteValuationRing.coheight_pow_maximalIdeal] at hh
  exact_mod_cast hh

theorem localMass_eq_halfNormMass (v : Places F) :
    localMass F v = DifferentMass.halfNormMass F v := by
  rw [localMass, localNormalizedHaar_integerRing_toReal,
    localHalfDifferentFactor_eq_inv_sqrt, localDifferentNorm,
    exponent_comparison F v, Nat.cast_pow]
  rfl

theorem localMass_eq_inv_sqrt (v : Places F) :
    localMass F v =
      1 / Real.sqrt ((Ideal.absNorm v.asIdeal : ℝ) ^ DifferentMass.exponent F v) := by
  exact localMass_eq_halfNormMass F v

abbrev ExceptionalProduct (S : Finset (Places F)) :=
  (v : S) → v.1.adicCompletion F

abbrev Tail (S : Finset (Places F)) :=
  (v : {v : Places F // v ∉ S}) → v.1.adicCompletionIntegers F

abbrev ChartCoordinates (S : Finset (Places F)) := ExceptionalProduct F S × Tail F S

instance tail_compactSpace (S : Finset (Places F)) : CompactSpace (Tail F S) := by
  letI : ∀ v : {v : Places F // v ∉ S}, CompactSpace (v.1.adicCompletionIntegers F) :=
    fun v => isCompact_iff_compactSpace.mp (KPAdelicTopology.completionIntegers_isCompact F v.1)
  infer_instance

def tailPositiveCompact (S : Finset (Places F)) : PositiveCompacts (Tail F S) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by
    rw [interior_univ]
    exact Set.univ_nonempty⟩

def tailProbability (S : Finset (Places F)) : Measure (Tail F S) :=
  Measure.addHaarMeasure (tailPositiveCompact F S)

instance tailProbability_isAddHaarMeasure (S : Finset (Places F)) :
    (tailProbability F S).IsAddHaarMeasure := by
  unfold tailProbability
  infer_instance

instance tailProbability_isProbabilityMeasure (S : Finset (Places F)) :
    IsProbabilityMeasure (tailProbability F S) := by
  constructor
  exact Measure.addHaarMeasure_self (K₀ := tailPositiveCompact F S)

def tailMass (S : Finset (Places F)) : ℝ :=
  ∏ᶠ v : {v : Places F // v ∉ S}, localMass F v.1

def coordinateMeasure (S : Finset (Places F)) : Measure (ChartCoordinates F S) :=
  (Measure.pi (fun v : S => localNormalizedHaar F v.1)).prod
    (ENNReal.ofReal (tailMass F S) • tailProbability F S)

def integerProbability (v : Places F) : Measure (v.adicCompletionIntegers F) :=
  ENNReal.ofReal (1 / localMass F v) •
    ((localNormalizedHaar F v).restrict (v.adicCompletionIntegers F)).comap Subtype.val

instance integerProbability_isProbabilityMeasure (v : Places F) :
    IsProbabilityMeasure (integerProbability F v) := by
  have hv : MeasurableEmbedding
      (Subtype.val : v.adicCompletionIntegers F → v.adicCompletion F) :=
    MeasurableEmbedding.subtype_coe (KPAdelicTopology.completionIntegers_isOpen F v).measurableSet
  constructor
  rw [integerProbability, Measure.smul_apply, smul_eq_mul,
    Measure.comap_apply _ hv.injective (fun _ hs => hv.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe_subtype]
  change ENNReal.ofReal (1 / localMass F v) *
    ((localNormalizedHaar F v).restrict (v.adicCompletionIntegers F))
      (v.adicCompletionIntegers F) = 1
  rw [Measure.restrict_apply (KPAdelicTopology.completionIntegers_isOpen F v).measurableSet,
    Set.inter_self, localNormalizedHaar_integerRing]
  rw [localMass, localNormalizedHaar_integerRing_toReal]
  rw [← ENNReal.ofReal_mul (one_div_pos.mpr (localHalfDifferentFactor_pos F v)).le,
    one_div_mul_cancel (localHalfDifferentFactor_pos F v).ne', ENNReal.ofReal_one]

end DedekindZetaZeroFree.FiniteHaarCharts

end

section

noncomputable section

open scoped NumberField BigOperators Classical WithZero
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.FiniteHaarCharts

variable (F : Type) [Field F] [NumberField F]

abbrev Adeles := FiniteHaarNormalization.Adeles F

theorem localMass_pos (v : Places F) : 0 < localMass F v := by
  rw [localMass, localNormalizedHaar_integerRing_toReal]
  exact localHalfDifferentFactor_pos F v

theorem localMass_finite_mulSupport : (Function.mulSupport (localMass F)).Finite := by
  refine (finite_localDifferentSupport F).subset ?_
  intro v hv
  by_contra hnot
  let S := (finite_localDifferentSupport F).toFinset
  have hS : localDifferentSupport F ⊆ (S : Set (Places F)) := by
    intro w hw
    exact (finite_localDifferentSupport F).mem_toFinset.mpr hw
  have hvS : v ∉ S := by
    exact fun h => hnot ((finite_localDifferentSupport F).mem_toFinset.mp h)
  apply hv
  rw [localMass, localNormalizedHaar_integerRing_of_not_mem F S hS v hvS,
    ENNReal.toReal_one]

def chartSubgroup (S : Finset (Places F)) : AddSubgroup (Adeles F) where
  carrier := {x | ∀ v, v ∉ S → x v ∈ v.adicCompletionIntegers F}
  zero_mem' := by intro v hv; exact (v.adicCompletionIntegers F).zero_mem
  add_mem' := by
    intro x y hx hy v hv
    exact (v.adicCompletionIntegers F).toSubring.add_mem (hx v hv) (hy v hv)
  neg_mem' := by
    intro x hx v hv
    exact (v.adicCompletionIntegers F).toSubring.neg_mem (hx v hv)

abbrev Chart (S : Finset (Places F)) := chartSubgroup F S

def split (S : Finset (Places F)) (x : Chart F S) : ChartCoordinates F S :=
  (fun v => x.1 v.1, fun v => ⟨x.1 v.1, x.2 v.1 v.2⟩)

def join (S : Finset (Places F)) (x : ChartCoordinates F S) : Chart F S := by
  let a : (v : Places F) → v.adicCompletion F := fun v =>
    if hv : v ∈ S then x.1 ⟨v, hv⟩ else (x.2 ⟨v, hv⟩ : v.adicCompletion F)
  have ha : ∀ᶠ v in Filter.cofinite, a v ∈ v.adicCompletionIntegers F := by
    filter_upwards [show ∀ᶠ v in Filter.cofinite, v ∉ S from
      Filter.eventually_cofinite.mpr (by simpa using S.finite_toSet)] with v hv
    dsimp only [a]
    rw [dif_neg hv]
    exact (x.2 ⟨v, hv⟩).2
  exact ⟨RestrictedProduct.mk a ha, by
    intro v hv
    change a v ∈ v.adicCompletionIntegers F
    dsimp only [a]
    rw [dif_neg hv]
    exact (x.2 ⟨v, hv⟩).2⟩

def chart (S : Finset (Places F)) : Chart F S ≃ₜ+ ChartCoordinates F S where
  toFun := split F S
  invFun := join F S
  left_inv := by
    intro x
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro v
    change (if hv : v ∈ S then x.1 v else x.1 v) = x.1 v
    split <;> rfl
  right_inv := by
    intro x
    apply Prod.ext
    · funext v
      change (if hv : v.1 ∈ S then x.1 ⟨v.1, hv⟩ else
        (x.2 ⟨v.1, hv⟩ : v.1.adicCompletion F)) = x.1 v
      simp only [dif_pos v.2]
    · funext v
      apply Subtype.ext
      change (if hv : v.1 ∈ S then x.1 ⟨v.1, hv⟩ else
        (x.2 ⟨v.1, hv⟩ : v.1.adicCompletion F)) = (x.2 v : v.1.adicCompletion F)
      simp only [dif_neg v.2]
  map_add' := by
    intro x y
    rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · exact continuous_pi fun v => (RestrictedProduct.continuous_eval v.1).comp
        (continuous_subtype_val : Continuous (Subtype.val : Chart F S → Adeles F))
    · exact continuous_pi fun v =>
        ((RestrictedProduct.continuous_eval v.1).comp
          (continuous_subtype_val : Continuous (Subtype.val : Chart F S → Adeles F))).subtype_mk _
  continuous_invFun := by
    let P := RestrictedProduct
      (fun v : Places F => v.adicCompletion F)
      (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      (Filter.principal {v | v ∉ S})
    let j : ChartCoordinates F S → P := fun x => RestrictedProduct.mk
      (fun v => if hv : v ∈ S then x.1 ⟨v, hv⟩ else
        (x.2 ⟨v, hv⟩ : v.adicCompletion F))
      (Filter.eventually_principal.mpr (fun v hv => by
        rw [dif_neg hv]; exact (x.2 ⟨v, hv⟩).2))
    have hj : Continuous j := by
      apply RestrictedProduct.continuous_rng_of_principal.mpr
      apply continuous_pi
      intro v
      change @Continuous (ChartCoordinates F S) (v.adicCompletion F) _ _
        (fun x : ChartCoordinates F S => if hv : v ∈ S then (x.1 ⟨v, hv⟩ : v.adicCompletion F) else
          (x.2 ⟨v, hv⟩ : v.adicCompletion F))
      by_cases hv : v ∈ S
      · simpa only [Function.comp_def, j, dif_pos hv] using
          (continuous_apply (⟨v, hv⟩ : S)).comp
            (continuous_fst : Continuous (Prod.fst : ChartCoordinates F S → ExceptionalProduct F S))
      · simpa only [Function.comp_def, j, dif_neg hv] using
          (continuous_subtype_val : Continuous (Subtype.val : v.adicCompletionIntegers F → v.adicCompletion F)).comp
            ((continuous_apply (⟨v, hv⟩ : {v : Places F // v ∉ S})).comp
              (continuous_snd : Continuous (Prod.snd : ChartCoordinates F S → Tail F S)))
    have hfilter : Filter.cofinite ≤ Filter.principal {v : Places F | v ∉ S} :=
      Filter.le_principal_iff.mpr (Filter.eventually_cofinite.mpr
        (by simpa using S.finite_toSet))
    have hinc := RestrictedProduct.continuous_inclusion
      (R := fun v : Places F => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) hfilter
    apply Continuous.subtype_mk
    exact hinc.comp hj

@[simp] theorem chart_apply (S : Finset (Places F)) (x : Chart F S) :
    chart F S x = split F S x := rfl

@[simp] theorem chart_symm_apply (S : Finset (Places F)) (x : ChartCoordinates F S) :
    (chart F S).symm x = join F S x := rfl

theorem chartSubgroup_isOpen (S : Finset (Places F)) :
    IsOpen (chartSubgroup F S : Set (Adeles F)) := by
  exact RestrictedProduct.isOpen_forall_imp_mem (KPAdelicTopology.completionIntegers_isOpen F)

theorem chartSubgroup_measurableSet (S : Finset (Places F)) :
    MeasurableSet (chartSubgroup F S : Set (Adeles F)) := by
  exact (chartSubgroup_isOpen F S).measurableSet

theorem chart_inclusion_measurableEmbedding (S : Finset (Places F)) :
    MeasurableEmbedding (Subtype.val : Chart F S → Adeles F) := by
  exact MeasurableEmbedding.subtype_coe (chartSubgroup_measurableSet F S)

theorem chart_measurable (S : Finset (Places F)) : Measurable (chart F S) := by
  exact (chart F S).continuous.measurable

theorem tailMass_pos (S : Finset (Places F)) : 0 < tailMass F S := by
  rw [tailMass, finprod_subtype_eq_finprod_cond]
  change 0 < ∏ᶠ v ∈ ({v : Places F | v ∉ S} : Set (Places F)), localMass F v
  rw [finprod_mem_eq_prod (s := {v : Places F | v ∉ S}) _
    ((localMass_finite_mulSupport F).inter_of_right _)]
  exact Finset.prod_pos (fun v _ => localMass_pos F v)

theorem tailMass_eq_kappa_div (S : Finset (Places F)) :
    tailMass F S = FiniteHaarNormalization.kappa F / ∏ v ∈ S, localMass F v := by
  have hprod : (∏ v ∈ S, localMass F v) * tailMass F S =
      ∏ᶠ v : Places F, localMass F v := by
    have h := finprod_mem_inter_mul_sdiff' (f := localMass F)
      (s := Set.univ) (↑S : Set (Places F))
      (by simpa using localMass_finite_mulSupport F)
    rw [Set.univ_inter, finprod_mem_coe_finset, finprod_mem_univ] at h
    have hs : (Set.univ \ ↑S : Set (Places F)) = {v | v ∉ S} := by ext; simp
    rw [hs] at h
    rw [tailMass, finprod_subtype_eq_finprod_cond]
    exact h
  have hk : (∏ᶠ v : Places F, localMass F v) = FiniteHaarNormalization.kappa F := by
    simpa only [funext (localMass_eq_halfNormMass F)] using
      FiniteHaarNormalization.finprod_halfNormMass_eq_kappa F
  apply (eq_div_iff (ne_of_gt (Finset.prod_pos fun v _ => localMass_pos F v))).mpr
  rw [mul_comm, hprod, hk]

def chartMeasure (S : Finset (Places F)) : Measure (Chart F S) :=
  (FiniteHaarNormalization.measure F).comap Subtype.val

theorem map_chartMeasure (S : Finset (Places F)) :
    Measure.map (chart F S) (chartMeasure F S) = coordinateMeasure F S := by
  let i : Chart F S →+ Adeles F := (chartSubgroup F S).subtype
  have hi : Topology.IsOpenEmbedding i := (chartSubgroup_isOpen F S).isOpenEmbedding_subtypeVal
  haveI : (chartMeasure F S).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.comap (mH := inferInstance) (FiniteHaarNormalization.measure F) hi
  haveI : (Measure.map (chart F S) (chartMeasure F S)).IsAddHaarMeasure :=
    (chart F S).isAddHaarMeasure_map _
  haveI : (ENNReal.ofReal (tailMass F S) • tailProbability F S).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _
      (ENNReal.ofReal_ne_zero_iff.mpr (tailMass_pos F S)) ENNReal.ofReal_ne_top
  haveI : (coordinateMeasure F S).IsAddHaarMeasure := by
    unfold coordinateMeasure
    infer_instance
  let K : Set (ChartCoordinates F S) :=
    (Set.pi Set.univ (fun v : S => (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)))) ×ˢ Set.univ
  have hKcompact : IsCompact K :=
    (isCompact_univ_pi (fun v => KPAdelicTopology.completionIntegers_isCompact F v.1)).prod isCompact_univ
  have hKopen : IsOpen K :=
    (isOpen_set_pi (Set.toFinite Set.univ) (fun v _ => KPAdelicTopology.completionIntegers_isOpen F v.1)).prod isOpen_univ
  let K0 : PositiveCompacts (ChartCoordinates F S) :=
    ⟨⟨K, hKcompact⟩, by
      rw [hKopen.interior_eq]
      exact ⟨0, ⟨fun v _ => (v.1.adicCompletionIntegers F).zero_mem, Set.mem_univ _⟩⟩⟩
  have hmass : coordinateMeasure F S K = ENNReal.ofReal (FiniteHaarNormalization.kappa F) := by
    rw [coordinateMeasure, Measure.prod_prod, Measure.pi_pi, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    have he (v : S) : localNormalizedHaar F v.1 (v.1.adicCompletionIntegers F) =
        ENNReal.ofReal (localMass F v.1) := by
      rw [localMass, localNormalizedHaar_integerRing, ENNReal.toReal_ofReal (localHalfDifferentFactor_pos F v.1).le]
    simp_rw [he]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => (localMass_pos F v.1).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun v _ => (localMass_pos F v.1).le)]
    congr 1
    rw [Finset.prod_coe_sort, tailMass_eq_kappa_div]
    have hpos : 0 < ∏ v ∈ S, localMass F v := Finset.prod_pos fun v _ => localMass_pos F v
    field_simp
  have hpre : (Subtype.val : Chart F S → Adeles F) '' ((chart F S) ⁻¹' K) =
      FiniteHaarNormalization.integralCompact F := by
    rw [FiniteHaarNormalization.integralCompact_eq_coordinatewise]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ v
      by_cases hv : v ∈ S
      · exact hy.1 ⟨v, hv⟩ (Set.mem_univ _)
      · exact y.2 v hv
    · intro hx
      refine ⟨⟨x, fun v _ => hx v⟩, ?_, rfl⟩
      exact ⟨fun v _ => hx v.1, Set.mem_univ _⟩
  have hmapmass : Measure.map (chart F S) (chartMeasure F S) K =
      ENNReal.ofReal (FiniteHaarNormalization.kappa F) := by
    rw [Measure.map_apply (chart_measurable F S) hKopen.measurableSet,
      chartMeasure, (chart_inclusion_measurableEmbedding F S).comap_apply,
      hpre, FiniteHaarNormalization.measure_integralCompact]
  rw [Measure.addHaarMeasure_unique (Measure.map (chart F S) (chartMeasure F S)) K0,
    Measure.addHaarMeasure_unique (coordinateMeasure F S) K0]
  change Measure.map (chart F S) (chartMeasure F S) K • _ = coordinateMeasure F S K • _
  rw [hmass, hmapmass]

def cylinder (S : Finset (Places F))
    (B : (v : S) → Set (v.1.adicCompletion F)) : Set (Adeles F) :=
  {x | (∀ v : S, x v.1 ∈ B v) ∧
    ∀ v : Places F, v ∉ S → x v ∈ v.adicCompletionIntegers F}

theorem measure_cylinder (S : Finset (Places F))
    (B : (v : S) → Set (v.1.adicCompletion F))
    (hB : ∀ v, MeasurableSet (B v)) :
    FiniteHaarNormalization.measure F (cylinder F S B) =
      ENNReal.ofReal (tailMass F S) * ∏ v : S, localNormalizedHaar F v.1 (B v) := by
  let D : Set (ChartCoordinates F S) := (Set.pi Set.univ B) ×ˢ Set.univ
  have hD : MeasurableSet D := (MeasurableSet.univ_pi hB).prod MeasurableSet.univ
  have hc : (Subtype.val : Chart F S → Adeles F) '' ((chart F S) ⁻¹' D) =
      cylinder F S B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun v => hy.1 v (Set.mem_univ v), y.2⟩
    · rintro ⟨hx, hi⟩
      refine ⟨⟨x, hi⟩, ?_, rfl⟩
      exact ⟨fun v _ => hx v, Set.mem_univ _⟩
  have hin := chart_inclusion_measurableEmbedding F S
  rw [← hc, ← Measure.comap_apply _ hin.injective
      (fun _ hs => hin.measurableSet_image.mpr hs) _
      ((chart_measurable F S) hD)]
  change chartMeasure F S ((chart F S) ⁻¹' D) = _
  rw [← Measure.map_apply (chart_measurable F S) hD, map_chartMeasure,
    coordinateMeasure, Measure.prod_prod, Measure.pi_pi, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one, mul_comm]

def inclusion (S R : Finset (Places F)) (hSR : S ⊆ R) : Chart F S →+ Chart F R where
  toFun x := ⟨x.1, fun v hv => x.2 v (fun h => hv (hSR h))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end DedekindZetaZeroFree.FiniteHaarCharts

end
end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CompletionDifferentExponent
section







noncomputable section
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.FiniteOscillatoryStabilization

theorem globalDifferentExponent_eq_localDifferentExponent
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    PoissonS.differentExponent F v = (localDifferentExponent F v : ℤ) := by

  have hmass := FiniteHaarCharts.localMass_eq_inv_sqrt F v
  rw [FiniteHaarCharts.localMass, localNormalizedHaar_integerRing_toReal,
    localHalfDifferentFactor_eq_inv_sqrt, localDifferentNorm, Nat.cast_pow] at hmass
  have hs : Real.sqrt ((Ideal.absNorm v.asIdeal : ℝ) ^ localDifferentExponent F v) =
      Real.sqrt ((Ideal.absNorm v.asIdeal : ℝ) ^ DifferentMass.exponent F v) := by
    simpa only [one_div, inv_inj] using hmass
  have hp := (Real.sqrt_inj (by positivity) (by positivity)).mp hs
  have hexponent : localDifferentExponent F v = DifferentMass.exponent F v :=
    (pow_right_strictMono₀
      (by exact_mod_cast DifferentMass.one_lt_absNorm F v)).injective hp
  rw [hexponent, PoissonS.differentExponent,
    FractionalIdeal.count_coe F v differentIdeal_ne_bot,
    Ideal.count_associates_factors_eq differentIdeal_ne_bot v.isPrime v.ne_bot,
    HeightOneSpectrum.count_normalizedFactors_eq_multiplicity differentIdeal_ne_bot]
  rfl

end DedekindZetaZeroFree.FiniteOscillatoryStabilization

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Haar.FiniteRestrictedProductMeasure
section








noncomputable section
open scoped NumberField Classical ENNReal
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.KPAdditiveHaar

variable (F : Type) [Field F] [NumberField F]

local instance archMeasurable : MeasurableSpace (InfiniteAdeleRing F) := borel _
local instance archBorel : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩

def integralPositiveCompacts : PositiveCompacts (FiniteAdeleRing (𝓞 F) F) :=
  ⟨⟨(KPAdelicTopology.integralAdeles F : Set _),
    KPAdelicTopology.integralAdeles_isCompact F⟩, by
    rw [(KPAdelicTopology.integralAdeles_isOpen F).interior_eq]
    exact ⟨0, (KPAdelicTopology.integralAdeles F).zero_mem⟩⟩

def finiteMass : ℝ≥0∞ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    localNormalizedHaar F v (v.adicCompletionIntegers F : Set (v.adicCompletion F))

private theorem mulSupport_localMass_subset :
    Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) =>
      localNormalizedHaar F v
        (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ⊆
      localDifferentSupport F := by
  intro v hv
  by_contra h
  exact hv (by
    have hS : localDifferentSupport F ⊆
        (((finite_localDifferentSupport F).toFinset :
          Finset (HeightOneSpectrum (𝓞 F))) : Set _) := by
      rw [Set.Finite.coe_toFinset]
    exact localNormalizedHaar_integerRing_of_not_mem F _ hS v (by
      rw [Set.Finite.mem_toFinset]; exact h))

theorem local_masses_finite_support :
    (fun v : HeightOneSpectrum (𝓞 F) =>
      localNormalizedHaar F v
        (v.adicCompletionIntegers F : Set (v.adicCompletion F))).HasFiniteMulSupport := by
  apply (finite_localDifferentSupport F).subset
  intro v hv
  by_contra h
  apply hv
  exact localNormalizedHaar_integerRing_of_not_mem F
    (finite_localDifferentSupport F).toFinset (by simp) v (by simpa using h)

theorem finiteMass_eq_discriminant :
    finiteMass F = ENNReal.ofReal (1 / Real.sqrt |(NumberField.discr F : ℝ)|) ∧
    finiteMass F = ENNReal.ofReal (|(NumberField.discr F : ℝ)| ^ (-(1 : ℝ) / 2)) := by
  let S := (finite_localDifferentSupport F).toFinset
  have hS : PoissonS.ContainsDifferent F S := by
    intro v hv
    change v ∈ (finite_localDifferentSupport F).toFinset
    rw [Set.Finite.mem_toFinset]
    exact hv
  have hprod : finiteMass F = ENNReal.ofReal
      (∏ v ∈ S, localHalfDifferentFactor F v) := by
    rw [finiteMass, finprod_eq_prod_of_mulSupport_subset _ ?_]
    · simp_rw [localNormalizedHaar_integerRing]
      exact (ENNReal.ofReal_prod_of_nonneg
        (fun v _ => (localHalfDifferentFactor_pos F v).le)).symm
    · simpa [S] using mulSupport_localMass_subset F
  have hfactors : (∏ v ∈ S, localHalfDifferentFactor F v) =
      1 / Real.sqrt |(NumberField.discr F : ℝ)| := by
    rw [← Finset.prod_coe_sort]
    simp_rw [localHalfDifferentFactor_eq_inv_sqrt, localDifferentNorm, Nat.cast_pow,
      ← zpow_natCast,
      ← FiniteOscillatoryStabilization.globalDifferentExponent_eq_localDifferentExponent,
      one_div]
    rw [Finset.prod_inv_distrib,
      PoissonS.BallMeasureBalance.prod_sqrt_absNorm_pow_differentExponent F S hS]
  have hfirst := hprod.trans (congrArg ENNReal.ofReal hfactors)
  refine ⟨hfirst, ?_⟩
  rw [hfirst, show (-(1 : ℝ) / 2) = -(1 / 2) by ring,
    Real.rpow_neg (abs_nonneg _)]
  simp [Real.sqrt_eq_rpow, one_div]

def finiteMeasure : Measure (FiniteAdeleRing (𝓞 F) F) :=
  finiteMass F • Measure.addHaarMeasure (integralPositiveCompacts F)

theorem finiteMeasure_isAddHaarMeasure : (finiteMeasure F).IsAddHaarMeasure := by
  unfold finiteMeasure
  apply Measure.IsAddHaarMeasure.smul
  · apply finprod_ne_zero
    intro v
    rw [localNormalizedHaar_integerRing]
    exact (ENNReal.ofReal_pos.mpr (localHalfDifferentFactor_pos F v)).ne'
  · unfold finiteMass
    rw [finprod_eq_prod _ (local_masses_finite_support F)]
    apply ENNReal.prod_ne_top
    intro v hv
    rw [localNormalizedHaar_integerRing]
    exact ENNReal.ofReal_ne_top

theorem finiteMeasure_integral_mass :
    finiteMeasure F (KPAdelicTopology.integralAdeles F : Set _) = finiteMass F := by
  change finiteMass F * Measure.addHaarMeasure (integralPositiveCompacts F)
    (integralPositiveCompacts F : Set _) = _
  rw [Measure.addHaarMeasure_self, mul_one]

def archMeasure : Measure (InfiniteAdeleRing F) :=
  Measure.map (PoissonArch.infiniteAdeleToSpace F).symm (PoissonArch.traceMeasure F)

theorem archMeasure_isAddHaarMeasure : (archMeasure F).IsAddHaarMeasure := by
  haveI : (PoissonArch.traceMeasure F).IsAddHaarMeasure := by
    unfold PoissonArch.traceMeasure
    apply Measure.IsAddHaarMeasure.smul
    · exact (ENNReal.ofReal_pos.mpr (PoissonArch.haarScalar_pos F)).ne'
    · exact ENNReal.ofReal_ne_top
  exact (PoissonArch.infiniteAdeleToSpace F).symm.toContinuousAddEquiv.isAddHaarMeasure_map _

def adelicMeasure : Measure (AdeleRing (𝓞 F) F) :=
  Measure.map
    (fun x : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F =>
      (x : AdeleRing (𝓞 F) F))
    ((archMeasure F).prod (finiteMeasure F))

theorem adelicMeasure_isAddHaarMeasure : (adelicMeasure F).IsAddHaarMeasure := by
  letI := archMeasure_isAddHaarMeasure F
  letI := finiteMeasure_isAddHaarMeasure F
  letI : SigmaCompactSpace (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let e : (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) ≃+ AdeleRing (𝓞 F) F :=
    AddEquiv.refl _
  exact e.isAddHaarMeasure_map _ continuous_id continuous_id

end DedekindZetaZeroFree.KPAdditiveHaar

end

section

noncomputable section
open scoped NumberField Classical ENNReal
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.KPAdditiveHaar

variable (F : Type) [Field F] [NumberField F]

def integerProbabilityMeasure (v : HeightOneSpectrum (𝓞 F)) :
    Measure (v.adicCompletionIntegers F) :=
  Measure.comap (fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F))
    ((Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v)).restrict
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)))

set_option backward.isDefEq.respectTransparency false in
theorem integerProbabilityMeasure_isProbabilityMeasure (v : HeightOneSpectrum (𝓞 F)) :
    IsProbabilityMeasure (integerProbabilityMeasure F v) := by
  have he : MeasurableEmbedding (fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F)) :=
    (KPAdelicTopology.completionIntegers_isOpen F v).isOpenEmbedding_subtypeVal.measurableEmbedding
  apply isProbabilityMeasure_iff.mpr
  unfold integerProbabilityMeasure
  rw [he.comap_apply]
  have hr : Set.range (fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [Set.image_univ, hr, Measure.restrict_apply_self]
  exact Measure.addHaarMeasure_self

 theorem localNormalizedHaar_eq_addHaar_of_not_mem
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ localDifferentSupport F) :
    localNormalizedHaar F v =
      Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v) := by
  have hS : localDifferentSupport F ⊆
      (((finite_localDifferentSupport F).toFinset :
        Finset (HeightOneSpectrum (𝓞 F))) : Set _) := by
    rw [Set.Finite.coe_toFinset]
  have hv' : v ∉ (finite_localDifferentSupport F).toFinset := by
    rw [Set.Finite.mem_toFinset]; exact hv
  have hzero : localHalfDifferentFactor F v = 1 := by
    rw [localHalfDifferentFactor,
      localDifferentExponent_eq_zero_of_not_mem F _ hS v hv']
    simp
  rw [localNormalizedHaar, hzero, ENNReal.ofReal_one, one_smul]

theorem integerProbabilityMeasure_eq_local (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ localDifferentSupport F) :
    integerProbabilityMeasure F v =
      Measure.comap (fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F))
        ((localNormalizedHaar F v).restrict
          (v.adicCompletionIntegers F : Set (v.adicCompletion F))) := by
  unfold integerProbabilityMeasure localNormalizedHaar
  have he : localDifferentExponent F v = 0 :=
    localDifferentExponent_eq_zero_of_not_mem F
      (finite_localDifferentSupport F).toFinset (by simp) v (by simpa using hv)
  simp [localHalfDifferentFactor, he]

abbrev Chart (T : Finset (HeightOneSpectrum (𝓞 F))) :=
  ((v : T) → v.val.adicCompletion F) ×
    ((v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T}) → v.val.adicCompletionIntegers F)

def chartMap (T : Finset (HeightOneSpectrum (𝓞 F)))
    (x : Chart F T) : FiniteAdeleRing (𝓞 F) F :=
  ⟨fun v => if hv : v ∈ T then x.1 ⟨v, hv⟩ else (x.2 ⟨v, hv⟩ : v.adicCompletion F), by
    apply Filter.eventually_cofinite.mpr
    apply T.finite_toSet.subset
    intro v hv
    by_contra h
    have h' : v ∉ T := h
    apply hv
    change (if hv : v ∈ T then _ else _) ∈ _
    rw [dif_neg h']
    exact (x.2 ⟨v, h'⟩).property⟩

theorem chartMap_range (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Set.range (chartMap F T) =
      {a : FiniteAdeleRing (𝓞 F) F | ∀ v, v ∉ T → a v ∈ v.adicCompletionIntegers F} := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩ v hv
    change (if hv : v ∈ T then _ else _) ∈ _
    rw [dif_neg hv]
    exact (x.2 ⟨v, hv⟩).property
  · intro ha
    refine ⟨⟨fun v => a v.val, fun v => ⟨a v.val, ha v.val v.property⟩⟩, ?_⟩
    apply Subtype.ext
    funext v
    simp only [chartMap]
    split <;> rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem chartMap_isOpenEmbedding (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Topology.IsOpenEmbedding (chartMap F T) := by
  let X := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F
  let C := fun v : HeightOneSpectrum (𝓞 F) => (v.adicCompletionIntegers F : Set (X v))
  let e : Chart F T ≃ₜ RestrictedProduct X C (Filter.principal ((↑T : Set (HeightOneSpectrum (𝓞 F)))ᶜ)) :=
    { toFun := fun (x : Chart F T) => ⟨fun v => if hv : v ∈ T then x.1 ⟨v, hv⟩ else (x.2 ⟨v, hv⟩ : v.adicCompletion F), by
        apply Filter.eventually_principal.mpr
        intro v hv
        have hv' : v ∉ T := hv
        dsimp only
        rw [dif_neg hv']
        exact (x.2 ⟨v, hv'⟩).property⟩
      invFun := fun (a : RestrictedProduct X C (Filter.principal ((↑T : Set (HeightOneSpectrum (𝓞 F)))ᶜ))) => ⟨fun v => a v.val, fun v => ⟨a v.val, (Filter.eventually_principal.mp a.property) v.val v.property⟩⟩
      left_inv := fun x => by
        apply Prod.ext
        · funext v
          dsimp only [RestrictedProduct.instDFunLike, DFunLike.coe]
          simp [v.property]
        · funext v
          apply Subtype.ext
          dsimp only [RestrictedProduct.instDFunLike, DFunLike.coe]
          simp [v.property]
      right_inv := fun a => by
        apply Subtype.ext
        funext v
        dsimp
        split <;> rfl
      continuous_toFun := by
        apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
        intro v
        dsimp only [Function.comp_def, RestrictedProduct.instDFunLike, DFunLike.coe]
        by_cases hv : v ∈ T
        · simp only [dif_pos hv]
          exact
            (continuous_apply (⟨v, hv⟩ : T)).comp continuous_fst
        · simp only [dif_neg hv]
          exact
            (show Continuous (fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F)) from
              continuous_subtype_val).comp ((continuous_apply
              (⟨v, hv⟩ : {v : HeightOneSpectrum (𝓞 F) // v ∉ T})).comp continuous_snd)
      continuous_invFun := by
        apply Continuous.prodMk
        · exact continuous_pi fun v => RestrictedProduct.continuous_eval v.val
        · exact continuous_pi fun v =>
            (RestrictedProduct.continuous_eval v.val).subtype_mk _ }
  have hT : Filter.cofinite ≤ Filter.principal ((↑T : Set (HeightOneSpectrum (𝓞 F)))ᶜ) :=
    Filter.le_principal_iff.mpr T.finite_toSet.compl_mem_cofinite
  have hi := RestrictedProduct.isOpenEmbedding_inclusion_principal
    (KPAdelicTopology.completionIntegers_isOpen F) hT
  exact hi.comp e.isOpenEmbedding

def chartMeasure (T : Finset (HeightOneSpectrum (𝓞 F))) : Measure (Chart F T) :=
  (Measure.pi (fun v : T => localNormalizedHaar F v.val)).prod
    (Measure.infinitePi (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T} =>
      integerProbabilityMeasure F v.val))

private theorem finiteMeasure_eq_reference :
    finiteMeasure F = KPAdelicHaarReference.finiteMeasure F := by
  have hm : finiteMass F = ENNReal.ofReal (KPAdelicHaarReference.referenceMass F) := by
    let S := (finite_localDifferentSupport F).toFinset
    rw [KPAdelicHaarReference.referenceMass_eq_prod F S (by simp [S])]
    rw [finiteMass, finprod_eq_prod_of_mulSupport_subset _ ?_]
    · simp_rw [localNormalizedHaar_integerRing]
      exact (ENNReal.ofReal_prod_of_nonneg
        (fun v _ => (localHalfDifferentFactor_pos F v).le)).symm
    · simpa [S] using mulSupport_localMass_subset F
  unfold finiteMeasure KPAdelicHaarReference.finiteMeasure
  rw [hm]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem integerProbabilityMeasure_apply_local (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ localDifferentSupport F) (s : Set (v.adicCompletionIntegers F)) :
    integerProbabilityMeasure F v s = localNormalizedHaar F v (Subtype.val '' s) := by
  have he : MeasurableEmbedding (fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F)) :=
    (KPAdelicTopology.completionIntegers_isOpen F v).isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [integerProbabilityMeasure_eq_local F v hv, he.comap_restrict]
  have hp : (fun x : v.adicCompletionIntegers F => (x : v.adicCompletion F)) ⁻¹'
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact x.property
  rw [hp, Measure.restrict_univ, he.comap_apply]

private theorem chartMeasure_eq_reference (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : localDifferentSupport F ⊆ (T : Set (HeightOneSpectrum (𝓞 F)))) :
    chartMeasure F T = KPAdelicHaarLocalCharts.chartMeasure F T := by
  letI : ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T},
      IsProbabilityMeasure (integerProbabilityMeasure F v.val) :=
    fun v => integerProbabilityMeasure_isProbabilityMeasure F v.val
  have ht : KPAdelicHaarLocalCharts.tailMeasure F T =
      Measure.infinitePi (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ T} =>
        integerProbabilityMeasure F v.val) := by
    apply Measure.eq_infinitePi
    intro U s hs
    have hh := KPAdelicHaarLocalCharts.tailMeasure_cylinder F T hT U s (fun v _ => hs v)
    change KPAdelicHaarLocalCharts.tailMeasure F T (Set.pi (U : Set _) s) = _
    rw [show Set.pi (U : Set _) s =
      KPAdelicHaarLocalCharts.tailCylinder F T U s from rfl, hh]
    apply Finset.prod_congr rfl
    intro v hv
    exact (integerProbabilityMeasure_apply_local F v.val
      (fun h => v.property (hT h)) (s v)).symm
  unfold chartMeasure KPAdelicHaarLocalCharts.chartMeasure KPAdelicHaarLocalCharts.headMeasure
  rw [ht]

theorem finiteMeasure_chart (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : localDifferentSupport F ⊆ (T : Set (HeightOneSpectrum (𝓞 F)))) :
    (finiteMeasure F).restrict (Set.range (chartMap F T)) =
      Measure.map (chartMap F T) (chartMeasure F T) := by
  rw [finiteMeasure_eq_reference, chartMeasure_eq_reference F T hT]
  have he : chartMap F T = KPAdelicHaarLocalCharts.assemble F T := rfl
  rw [he, KPAdelicHaarLocalCharts.map_chartMeasure F T hT]
  congr 1
  rw [← he, chartMap_range]
  rfl

end DedekindZetaZeroFree.KPAdditiveHaar

end
end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Adeles.PositiveArchimedeanDilation
section








noncomputable section
open scoped Classical NumberField ENNReal
open NumberField MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
abbrev Adeles := KPGlobalTorusFunctionData.Adeles F

 def archSlot (u : InfinitePlace F → ℝ) (w : InfinitePlace F) : w.Completionˣ :=
  Units.map (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toMonoidHom
    (Units.mk0 (Real.exp (u w) : ℂ) (by exact_mod_cast Real.exp_ne_zero (u w)))

def archDiagonalIdele (u : InfinitePlace F → ℝ) : KPAdelicCoverRestrictedProduct.Ideles F where
  val := (fun w => (archSlot F ζ hζ u w).val, 1)
  inv := (fun w => (archSlot F ζ hζ u w).inv, 1)
  val_inv := by
    apply Prod.ext
    · funext w; exact (archSlot F ζ hζ u w).val_inv
    · exact one_mul _
  inv_val := by
    apply Prod.ext
    · funext w; exact (archSlot F ζ hζ u w).inv_val
    · exact one_mul _

theorem archDiagonalIdele_neg (u : InfinitePlace F → ℝ) :
    archDiagonalIdele F ζ hζ (fun w => -u w) = (archDiagonalIdele F ζ hζ u)⁻¹ := by
  apply Units.ext
  apply Prod.ext
  · funext w
    change (archSlot F ζ hζ (fun w => -u w) w).val = ((archSlot F ζ hζ u w)⁻¹).val
    unfold archSlot
    simp only [Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0]
    change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (-u w) : ℂ) =
      ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w) : ℂ))⁻¹
    rw [Real.exp_neg, Complex.ofReal_inv, map_inv₀]
  · rfl

private theorem arch_norm (u : InfinitePlace F → ℝ) :
    ‖(archDiagonalIdele F ζ hζ u).val.1‖ = Real.exp (2 * ∑ w, u w) := by
  rw [InfiniteAdeleRing.norm_def]
  have hv : ∀ w : InfinitePlace F, ‖(archDiagonalIdele F ζ hζ u).val.1 w‖ = Real.exp (u w) := by
    intro w
    let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have he := e.isometry.dist_eq ((archDiagonalIdele F ζ hζ u).val.1 w) 0
    have he0 : e 0 = 0 := (InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).map_zero
    rw [he0, dist_zero_right, dist_zero_right] at he
    rw [← he]
    change ‖(InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w))
      ((archDiagonalIdele F ζ hζ u).val.1 w)‖ = _
    have hcoord : (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w))
        ((archDiagonalIdele F ζ hζ u).val.1 w) = (Real.exp (u w) : ℂ) := by
      change (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w))
        ((InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w) : ℂ)) = _
      exact RingEquiv.apply_symm_apply _ _
    rw [hcoord, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp_rw [hv, (KPHilbert.infinite_isComplex F ζ hζ _).mult_eq_two,
    ← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  simp

 def archMul (d : (InfiniteAdeleRing F)ˣ) (x : Adeles F) : Adeles F :=
  (d.val * x.1, x.2)

private theorem map_arch_mul (d : (InfiniteAdeleRing F)ˣ) :
    Measure.map (archMul F d) (KPAdditiveHaar.adelicMeasure F) =
      (ENNReal.ofReal ‖d.val‖)⁻¹ • KPAdditiveHaar.adelicMeasure F := by
  let μa := KPAdditiveHaar.archMeasure F
  let μf := KPAdditiveHaar.finiteMeasure F
  letI : μa.IsAddHaarMeasure := KPAdditiveHaar.archMeasure_isAddHaarMeasure F
  letI : μf.IsAddHaarMeasure := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  let cast : InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → Adeles F := fun x => x
  have hc : Measurable cast := by
    have heq : (MeasurableSpace.prod inferInstance inferInstance :
      MeasurableSpace (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) =
      borel (Adeles F) := BorelSpace.measurable_eq
    change @Measurable _ _ (MeasurableSpace.prod inferInstance inferInstance) (borel _) _
    rw [heq]
    exact measurable_id
  letI : SigmaCompactSpace (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have hm : Measurable (archMul F d) := by
    have hh := ((continuous_const.mul continuous_fst).prodMk continuous_snd :
      Continuous (fun x : Adeles F => ((d.val * x.1, x.2) : Adeles F))).borel_measurable
    exact hh
  have hp : Measurable (Prod.map (fun x : InfiniteAdeleRing F => d.val * x)
      (id : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → _)) :=
    (continuous_const.mul continuous_id).measurable.prodMap measurable_id
  have harch : Measure.map (fun x : InfiniteAdeleRing F => d.val * x) μa =
      (ENNReal.ofReal ‖d.val‖)⁻¹ • μa := TateSLocalMeasurability.archimedean_map_mul F d
  have hprod : Measure.map (Prod.map (fun x : InfiniteAdeleRing F => d.val * x)
      (id : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F → _)) (μa.prod μf) =
      (ENNReal.ofReal ‖d.val‖)⁻¹ • (μa.prod μf) := by
    rw [← Measure.map_prod_map (f := fun x : InfiniteAdeleRing F => d.val * x) (g := id) μa μf (continuous_const.mul continuous_id).measurable measurable_id,
      Measure.map_id, harch, Measure.prod_smul_left]
  change Measure.map _ (Measure.map cast (μa.prod μf)) =
    (ENNReal.ofReal ‖d.val‖)⁻¹ • Measure.map cast (μa.prod μf)
  rw [Measure.map_map hm hc]
  have he : archMul F d ∘ cast =
      cast ∘ Prod.map (fun x : InfiniteAdeleRing F => d.val * x) id := rfl
  rw [he, ← Measure.map_map hc hp, hprod, Measure.map_smul _ hc.aemeasurable]

theorem integral_arch_mul (u : InfinitePlace F → ℝ) (h : Adeles F → ℂ)
    (hh : Measurable h) :
    (∫ x, h (x * ((archDiagonalIdele F ζ hζ u)⁻¹).val) ∂KPAdditiveHaar.adelicMeasure F) =
      (Real.exp (2 * ∑ w, u w) : ℂ) * ∫ x, h x ∂KPAdditiveHaar.adelicMeasure F := by
  let d : (InfiniteAdeleRing F)ˣ := Units.map (RingHom.fst _ _).toMonoidHom
    (archDiagonalIdele F ζ hζ (fun w => -u w))
  have hn : ‖d.val‖ = Real.exp (-(2 * ∑ w, u w)) := by
    change ‖(archDiagonalIdele F ζ hζ (fun w => -u w)).val.1‖ = _
    simpa only [Finset.sum_neg_distrib, mul_neg] using arch_norm F ζ hζ (fun w => -u w)
  have he : (fun x : Adeles F => x * ((archDiagonalIdele F ζ hζ u)⁻¹).val) = archMul F d := by
    funext x
    rw [← archDiagonalIdele_neg]
    apply Prod.ext
    · exact mul_comm _ _
    · exact mul_one _
  simp_rw [congrFun he]
  have hm : Measurable (archMul F d) := ((continuous_const.mul continuous_fst).prodMk continuous_snd).borel_measurable
  rw [← integral_map hm.aemeasurable hh.aestronglyMeasurable,
    map_arch_mul F d, integral_smul_measure, hn]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  simp only [Real.exp_neg, inv_inv]
  rfl

end DedekindZetaZeroFree.KPContinuation.ChamberOutgoingSource

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.TorusCovariance.FiniteAndAdelicHaarCharacters
section









noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Classical NumberField ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue
variable {F : Type} [Field F] [NumberField F]

private theorem integral_preimage (a : FiniteIdeleGroup F)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ha : a ∈ FiniteIdeleGroup.supportedAt (S : Set _)) :
    (fun x : FiniteHaarCharts.Adeles F =>
      (IdeleGroup.finiteEquivFiniteAdeleUnits a).val * x) ⁻¹'
      FiniteHaarNormalization.integralCompact F =
      FiniteHaarCharts.cylinder F S
        (fun v => (fun x => (a v.val).val * x) ⁻¹' v.val.adicCompletionIntegers F) := by
  rw [FiniteHaarNormalization.integralCompact_eq_coordinatewise]
  ext x
  change (∀ v, (a v).val * x v ∈ v.adicCompletionIntegers F) ↔
    ((∀ v : S, (a v.val).val * x v.val ∈ v.val.adicCompletionIntegers F) ∧
      ∀ v, v ∉ S → x v ∈ v.adicCompletionIntegers F)
  constructor
  · intro hx
    refine ⟨fun v => hx v.val, ?_⟩
    intro v hv
    have hu := (Submonoid.mem_units_iff _ _).mp (ha v hv)
    have hh := (v.adicCompletionIntegers F).mul_mem _ _ hu.2 (hx v)
    simpa [← mul_assoc] using hh
  · rintro ⟨hx, ht⟩ v
    by_cases hv : v ∈ S
    · exact hx ⟨v, hv⟩
    · have hu := (Submonoid.mem_units_iff _ _).mp (ha v hv)
      exact (v.adicCompletionIntegers F).mul_mem _ _ hu.1 (ht v hv)

private theorem local_preimage_mass (v : HeightOneSpectrum (𝓞 F))
    (a : (v.adicCompletion F)ˣ) :
    (localNormalizedHaar F v ((fun x => a.val * x) ⁻¹' v.adicCompletionIntegers F)).toReal =
      ‖a.val‖⁻¹ * FiniteHaarCharts.localMass F v := by
  have hs : MeasurableSet (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
    (KPAdelicTopology.completionIntegers_isOpen F v).measurableSet
  have he := congrArg (fun μ : Measure (v.adicCompletion F) =>
    (μ (v.adicCompletionIntegers F)).toReal)
    (CompletionHaarModule.map_mul F v (localNormalizedHaar F v) a)
  rw [Measure.map_apply (by fun_prop) hs, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (norm_nonneg _)] at he
  exact he

private theorem finite_intrinsic_char (a : FiniteIdeleGroup F)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ha : a ∈ FiniteIdeleGroup.supportedAt (S : Set _)) :
    (addEquivAddHaarChar (ContinuousAddEquiv.mulLeft
      (IdeleGroup.finiteEquivFiniteAdeleUnits a)) : ℝ) =
      ∏ v : S, ‖(a v.val).val‖ := by
  let μ := FiniteHaarNormalization.measure F
  let e := ContinuousAddEquiv.mulLeft (IdeleGroup.finiteEquivFiniteAdeleUnits a)
  have hm := addEquivAddHaarChar_smul_preimage μ
    (X := FiniteHaarNormalization.integralCompact F) e
  have hmass := congrArg ENNReal.toReal hm
  rw [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at hmass
  have hc := FiniteHaarCharts.measure_cylinder F S
    (fun v => (fun x => (a v.val).val * x) ⁻¹' v.val.adicCompletionIntegers F)
    (fun v => (KPAdelicTopology.completionIntegers_isOpen F v.val).measurableSet.preimage
      (by fun_prop))
  have hp : (μ (e ⁻¹' FiniteHaarNormalization.integralCompact F)).toReal =
      (∏ v : S, ‖(a v.val).val‖)⁻¹ * FiniteHaarNormalization.kappa F := by
    change (FiniteHaarNormalization.measure F ((fun x =>
      (IdeleGroup.finiteEquivFiniteAdeleUnits a).val * x) ⁻¹'
      FiniteHaarNormalization.integralCompact F)).toReal = _
    rw [integral_preimage a S ha, hc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (FiniteHaarCharts.tailMass_pos F S).le, ENNReal.toReal_prod]
    simp_rw [local_preimage_mass]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      FiniteHaarCharts.tailMass_eq_kappa_div]
    have hn : (∏ v : S, FiniteHaarCharts.localMass F v) ≠ 0 :=
      (Finset.prod_pos (fun v _ => FiniteHaarCharts.localMass_pos F v.val)).ne'
    have he : (∏ v ∈ S, FiniteHaarCharts.localMass F v) =
        ∏ v : S, FiniteHaarCharts.localMass F v.val :=
      Finset.prod_subtype S (p := fun v => v ∈ S) (by simp) _
    rw [he]
    field_simp
  rw [hp, FiniteHaarNormalization.measure_integralCompact_toReal] at hmass
  have hk := (FiniteHaarNormalization.kappa_pos F).ne'
  have hn : (∏ v : S, ‖(a v.val).val‖) ≠ 0 :=
    (Finset.prod_pos (fun v _ => norm_pos_iff.mpr (a v.val).ne_zero)).ne'
  have hh : (addEquivAddHaarChar e : ℝ) * (∏ v : S, ‖(a v.val).val‖)⁻¹ = 1 := by
    apply (mul_right_cancel₀ hk)
    simpa [mul_assoc] using hmass
  have hh' := congrArg (fun x : ℝ => x * (∏ v : S, ‖(a v.val).val‖)) hh
  rw [mul_assoc, inv_mul_cancel₀ hn, mul_one, one_mul] at hh'
  exact hh'

private theorem finite_arithmetic_norm (S : Finset (HeightOneSpectrum (𝓞 F)))
    (a : FiniteIdeleGroup F) (ha : a ∈ FiniteIdeleGroup.supportedAt (S : Set _)) :
    (∏ v : S, ‖(a v.val).val‖) = (((FiniteIdeleGroup.absoluteNorm a : ℝ≥0) : ℝ))⁻¹ := by
  have hlocal (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ) :
      ‖x.val‖ = ((FiniteIdeleGroup.primeNorm v : ℝ≥0) : ℝ) ^
        (-(FiniteIdeleGroup.localOrder v x).toAdd) := by
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    simp [FiniteIdeleGroup.localOrder_apply, FiniteIdeleGroup.primeNorm]
  have hs : (FiniteIdeleGroup.valuationVector a).toAdd.support ⊆ S := by
    intro v hv
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv)
      ((FiniteIdeleGroup.localOrder_eq_zero_iff v (a v)).mpr (ha v h))
  rw [FiniteIdeleGroup.absoluteNorm_apply, Finsupp.prod]
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, NNReal.coe_prod, NNReal.coe_zpow]
  simp_rw [hlocal, zpow_neg]
  rw [← Finset.prod_subtype S (p := fun v => v ∈ S) (by simp)
    (fun v => (((FiniteIdeleGroup.primeNorm v : ℝ≥0) : ℝ) ^
      (FiniteIdeleGroup.localOrder v (a v)).toAdd)⁻¹)]
  rw [Finset.prod_inv_distrib]
  congr 1
  symm
  apply Finset.prod_subset hs
  intro v hv hvs
  simp [Finsupp.notMem_support_iff.mp hvs]

theorem finite_idele_intrinsicHaarChar (a : FiniteIdeleGroup F) :
    (addEquivAddHaarChar (ContinuousAddEquiv.mulLeft
      (IdeleGroup.finiteEquivFiniteAdeleUnits a)) : ℝ) =
      (((FiniteIdeleGroup.absoluteNorm a : ℝ≥0) : ℝ))⁻¹ := by
  obtain ⟨S, hS⟩ := FiniteIdeleGroup.exists_finset_supportedAt a
  rw [finite_intrinsic_char a S hS, finite_arithmetic_norm S a hS]

theorem finite_idele_map_mul (a : FiniteIdeleGroup F)
    (μ : Measure (FiniteAdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure] :
    Measure.map (fun x => (IdeleGroup.finiteEquivFiniteAdeleUnits a).val * x) μ =
      (ENNReal.ofReal (((FiniteIdeleGroup.absoluteNorm a : ℝ≥0) : ℝ))) • μ := by
  have h := addEquivAddHaarChar_smul_map μ
    (ContinuousAddEquiv.mulLeft (IdeleGroup.finiteEquivFiniteAdeleUnits a))
  have hc : addEquivAddHaarChar (ContinuousAddEquiv.mulLeft
      (IdeleGroup.finiteEquivFiniteAdeleUnits a)) = (FiniteIdeleGroup.absoluteNorm a : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    simpa using finite_idele_intrinsicHaarChar a
  rw [hc] at h
  have hn : (FiniteIdeleGroup.absoluteNorm a : ℝ≥0) ≠ 0 := Units.ne_zero _
  have hh := congrArg (fun ν => (FiniteIdeleGroup.absoluteNorm a : ℝ≥0) • ν) h
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul] at hh
  change Measure.map (fun x => (IdeleGroup.finiteEquivFiniteAdeleUnits a).val * x) μ =
    (FiniteIdeleGroup.absoluteNorm a : ℝ≥0) • μ at hh
  simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.smul_def] using hh

private theorem global_map_arithmetic (a : (KPGlobalTorusFunctionData.Adeles F)ˣ) :
    Measure.map (fun x : KPGlobalTorusFunctionData.Adeles F => a.val * x)
      (KPAdditiveHaar.adelicMeasure F) =
      ((ENNReal.ofReal ‖a.val.1‖)⁻¹ * ENNReal.ofReal
        (((FiniteIdeleGroup.absoluteNorm
          ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).2 : ℝ≥0) : ℝ))) •
      KPAdditiveHaar.adelicMeasure F := by
  let μa := KPAdditiveHaar.archMeasure F
  let μf := KPAdditiveHaar.finiteMeasure F
  let : μa.IsAddHaarMeasure := KPAdditiveHaar.archMeasure_isAddHaarMeasure F
  let : μf.IsAddHaarMeasure := KPAdditiveHaar.finiteMeasure_isAddHaarMeasure F
  let d : (InfiniteAdeleRing F)ˣ := Units.map (RingHom.fst _ _).toMonoidHom a
  let b := ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).2
  have hb : (IdeleGroup.finiteEquivFiniteAdeleUnits b).val = a.val.2 := by
    exact congrArg (fun u : KPAdelicCoverRestrictedProduct.Ideles F => u.val.2)
      ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).apply_symm_apply a)
  let cast : InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F →
    KPGlobalTorusFunctionData.Adeles F := fun x => x
  have hc : Measurable cast := by
    have heq : (MeasurableSpace.prod inferInstance inferInstance :
      MeasurableSpace (InfiniteAdeleRing F × IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) =
      borel (KPGlobalTorusFunctionData.Adeles F) := BorelSpace.measurable_eq
    change @Measurable _ _ (MeasurableSpace.prod inferInstance inferInstance) (borel _) _
    rw [heq]
    exact measurable_id
  let : SigmaCompactSpace (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have hm : Measurable (fun x : KPGlobalTorusFunctionData.Adeles F => a.val * x) := by fun_prop
  have hp : Measurable (Prod.map (fun x : InfiniteAdeleRing F => d.val * x)
      (fun x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F => a.val.2 * x)) :=
    (continuous_const.mul continuous_id).measurable.prodMap
      (continuous_const.mul continuous_id).measurable
  have harch : Measure.map (fun x : InfiniteAdeleRing F => d.val * x) μa =
      (ENNReal.ofReal ‖d.val‖)⁻¹ • μa := TateSLocalMeasurability.archimedean_map_mul F d
  have hfinite : Measure.map (fun x => a.val.2 * x) μf =
      ENNReal.ofReal (((FiniteIdeleGroup.absoluteNorm b : ℝ≥0) : ℝ)) • μf := by
    simpa only [hb] using finite_idele_map_mul b μf
  have hprod : Measure.map (Prod.map (fun x : InfiniteAdeleRing F => d.val * x)
      (fun x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F => a.val.2 * x)) (μa.prod μf) =
      ((ENNReal.ofReal ‖d.val‖)⁻¹ *
        ENNReal.ofReal (((FiniteIdeleGroup.absoluteNorm b : ℝ≥0) : ℝ))) • (μa.prod μf) := by
    rw [← Measure.map_prod_map μa μf (by fun_prop) (by fun_prop),
      harch, hfinite, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  change Measure.map _ (Measure.map cast (μa.prod μf)) =
    _ • Measure.map cast (μa.prod μf)
  rw [Measure.map_map hm hc]
  have he : (fun x : KPGlobalTorusFunctionData.Adeles F => a.val * x) ∘ cast =
      cast ∘ Prod.map (fun x : InfiniteAdeleRing F => d.val * x)
        (fun x : IsDedekindDomain.FiniteAdeleRing (𝓞 F) F => a.val.2 * x) := rfl
  rw [he, ← Measure.map_map hc hp, hprod, Measure.map_smul _ hc.aemeasurable]
  rfl

private theorem global_ideleAbs (a : (KPGlobalTorusFunctionData.Adeles F)ˣ) :
    (((KPGlobalTorusFunctionData.ideleAbs F a : ℝ≥0) : ℝ)) =
      ‖a.val.1‖ / (((FiniteIdeleGroup.absoluteNorm
        ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).2 : ℝ≥0) : ℝ)) := by
  have hw (w : NumberField.InfinitePlace F) :
      ((InfiniteIdeleGroup.component w
        ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).1 : w.Completionˣ) : w.Completion) =
        a.val.1 w := by
    exact congrArg (fun u : KPAdelicCoverRestrictedProduct.Ideles F => u.val.1 w)
      ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).apply_symm_apply a)
  have harch : (((InfiniteIdeleGroup.archimedeanNorm
      ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).1 : ℝ≥0) : ℝ)) =
      ‖a.val.1‖ := by
    rw [InfiniteIdeleGroup.archimedeanNorm_apply, InfiniteAdeleRing.norm_def]
    simp only [Units.coe_prod, Units.val_pow_eq_pow_val, nnnormUnitHom_val,
      NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm, hw]
  change (((IdeleGroup.absoluteNorm
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a))⁻¹ : ℝ≥0ˣ) : ℝ) = _
  rw [IdeleGroup.absoluteNorm_apply]
  simp only [Units.val_inv_eq_inv_val, Units.val_mul, NNReal.coe_inv, NNReal.coe_mul]
  rw [mul_inv_rev, inv_inv, harch]
  simp only [div_eq_mul_inv]

theorem idele_intrinsicHaarChar_eq_ideleAbs (a : (KPGlobalTorusFunctionData.Adeles F)ˣ) :
    (addEquivAddHaarChar (ContinuousAddEquiv.mulLeft a) : ℝ) =
      (((KPGlobalTorusFunctionData.ideleAbs F a : ℝ≥0) : ℝ)) := by
  let μ := KPAdditiveHaar.adelicMeasure F
  let := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  let m := addEquivAddHaarChar (ContinuousAddEquiv.mulLeft a)
  let b := ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).2
  let q : ℝ := ((FiniteIdeleGroup.absoluteNorm b : ℝ≥0) : ℝ)
  have hm := addEquivAddHaarChar_smul_map μ (ContinuousAddEquiv.mulLeft a)
  change m • Measure.map (fun x => a.val * x) μ = μ at hm
  rw [global_map_arithmetic a] at hm
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (0 : KPGlobalTorusFunctionData.Adeles F)
  let k : KPGlobalTorusFunctionData.Adeles F → ℂ := K.indicator (fun _ => 1)
  have hi : (∫ x, k x ∂μ) ≠ 0 := by
    rw [show k = K.indicator (fun _ => (1 : ℂ)) from rfl,
      integral_indicator_const _ hK.measurableSet]
    simpa only [Complex.real_smul, mul_one, Complex.ofReal_ne_zero, measureReal_def] using
      (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ hKn).ne' hK.measure_ne_top).ne'
  have hn : 0 < ‖a.val.1‖ := by
    rw [InfiniteAdeleRing.norm_def]
    apply Finset.prod_pos
    intro w _
    apply pow_pos
    apply norm_pos_iff.mpr
    have hu := congrArg (fun x : KPGlobalTorusFunctionData.Adeles F => x.1 w) a.val_inv
    change a.val.1 w * a.inv.1 w = 1 at hu
    exact left_ne_zero_of_mul_eq_one hu
  have hq : 0 < q := by
    exact_mod_cast (show (0 : ℝ≥0) < (FiniteIdeleGroup.absoluteNorm b : ℝ≥0) from
      pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hh := congrArg (fun ν : Measure (KPGlobalTorusFunctionData.Adeles F) => ∫ x, k x ∂ν) hm
  rw [integral_smul_nnreal_measure, integral_smul_measure,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hn.le,
    ENNReal.toReal_ofReal hq.le] at hh
  have he : (m : ℂ) * ((‖a.val.1‖ : ℂ)⁻¹ * (q : ℂ)) = 1 := by
    apply mul_right_cancel₀ hi
    simpa [NNReal.smul_def, RCLike.real_smul_eq_coe_mul, mul_assoc, μ, q, b] using hh
  have he' : (m : ℂ) = (‖a.val.1‖ : ℂ) / (q : ℂ) := by
    have hh' := congrArg (fun x : ℂ => x * ((‖a.val.1‖ : ℂ) / (q : ℂ))) he
    have hn' : (‖a.val.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    field_simp [hn', hq'] at hh' ⊢
    exact hh'
  rw [global_ideleAbs a]
  exact_mod_cast he'

theorem idele_integral_mul_inv
    (μ : Measure (KPGlobalTorusFunctionData.Adeles F)) [μ.IsAddHaarMeasure]
    (a : (KPGlobalTorusFunctionData.Adeles F)ˣ) (k : KPGlobalTorusFunctionData.Adeles F → ℂ) :
    (∫ x, k (x * (↑a⁻¹ : KPGlobalTorusFunctionData.Adeles F)) ∂μ) =
      (((KPGlobalTorusFunctionData.ideleAbs F a : ℝ≥0) : ℝ) : ℂ) * ∫ x, k x ∂μ := by
  rw [adelic_integral_mul_idele_inv μ a k, idele_intrinsicHaarChar_eq_ideleAbs a]

end DedekindZetaZeroFree.KPGlobalResidualKernel.ScatteringResidue

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Haar.AdditiveCoordinateDecomposition
section







noncomputable section
open scoped Classical NumberField ENNReal
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.FourierContinuation.AdditiveCoordinate
open KPAdelicCoverRestrictedProduct
local notation "KPAdeles" => Adeles
variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))
set_option backward.isDefEq.respectTransparency false

def Away : AddSubgroup (KPAdeles F) :=
  (adeleEval F (Sum.inr q)).toAddMonoidHom.ker

def single : q.adicCompletion F →+ KPAdeles F where
  toFun := KPRationalAdelicSplitting.localAdele F (Sum.inr q)
  map_zero' := by
    apply Prod.ext <;> simp [KPRationalAdelicSplitting.localAdele]
  map_add' x y := by
    apply Prod.ext
    · change (0 : InfiniteAdeleRing F) = 0 + 0
      simp
    · exact RestrictedProduct.single_add _ _ _ _

@[simp] theorem eval_single (y : q.adicCompletion F) :
    adeleEval F (Sum.inr q) (single F q y) = y := by
  change RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) q y q = y
  exact RestrictedProduct.single_eq_same _ _ _

theorem continuous_eval : Continuous (adeleEval F (Sum.inr q)) :=
  (RestrictedProduct.continuous_eval q).comp continuous_snd

theorem continuous_single : Continuous (single F q) := by
  let s : Set (HeightOneSpectrum (𝓞 F)) := {q}ᶜ
  have hs : Filter.cofinite ≤ Filter.principal s :=
    Filter.le_principal_iff.mpr (Set.finite_singleton q).compl_mem_cofinite
  let f : q.adicCompletion F → RestrictedProduct (fun w => w.adicCompletion F)
      (fun w => (w.adicCompletionIntegers F : Set _)) (Filter.principal s) := fun x =>
    ⟨Pi.single q x, by
      intro w hw
      have hwq : w ≠ q := hw
      simpa [Pi.single_eq_of_ne hwq] using (w.adicCompletionIntegers F).zero_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr
    (_root_.continuous_single q)
  exact continuous_const.prodMk ((RestrictedProduct.continuous_inclusion hs).comp hf)

theorem away_isClosed : IsClosed (Away F q : Set (KPAdeles F)) :=
  isClosed_singleton.preimage (continuous_eval F q)

instance : LocallyCompactSpace (Away F q) :=
  (away_isClosed F q).locallyCompactSpace

def join : (Away F q × q.adicCompletion F) ≃+ KPAdeles F where
  toFun p := p.1.val + single F q p.2
  invFun x := (⟨x - single F q (adeleEval F (Sum.inr q) x), by
    change adeleEval F (Sum.inr q) (_ - _) = 0
    rw [map_sub, eval_single, sub_self]⟩, adeleEval F (Sum.inr q) x)
  left_inv p := by
    have hp : adeleEval F (Sum.inr q) p.1.val = 0 := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      change _ + _ - single F q (adeleEval F (Sum.inr q) (p.1.val + single F q p.2)) = _
      rw [map_add, hp, eval_single F q, zero_add, add_sub_cancel_right]
    · change adeleEval F (Sum.inr q) (p.1.val + single F q p.2) = _
      rw [map_add, hp, eval_single F q, zero_add]
  right_inv x := sub_add_cancel _ _
  map_add' p r := by simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, map_add]; abel

theorem continuous_join : Continuous (join F q) :=
  (continuous_subtype_val.comp continuous_fst).add ((continuous_single F q).comp continuous_snd)

theorem continuous_join_symm : Continuous (join F q).symm :=
  ((continuous_id.sub ((continuous_single F q).comp (continuous_eval F q))).subtype_mk _).prodMk
    (continuous_eval F q)

local instance : SecondCountableTopology (InfiniteAdeleRing F) :=
  (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isEmbedding.secondCountableTopology

instance : SecondCountableTopology (Away F q) :=
  (away_isClosed F q).isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology

local instance : SecondCountableTopology (q.adicCompletion F) := by
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : TopologicalSpace.SeparableSpace (q.adicCompletion F) :=
    ⟨⟨Set.range (algebraMap F (q.adicCompletion F)), Set.countable_range _,
      HeightOneSpectrum.denseRange_algebraMap F q⟩⟩
  infer_instance

local instance : SigmaCompactSpace (InfiniteAdeleRing F) :=
  (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.isClosedEmbedding.sigmaCompactSpace

instance : SigmaCompactSpace (Away F q) :=
  (away_isClosed F q).sigmaCompactSpace

local instance : (KPAdditiveHaar.adelicMeasure F).IsAddHaarMeasure :=
  KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F

local instance : (Measure.map (join F q).symm (KPAdditiveHaar.adelicMeasure F)).IsAddHaarMeasure :=
  (join F q).symm.isAddHaarMeasure_map _ (continuous_join_symm F q) (continuous_join F q)

def awayMeasure (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure] : Measure (Away F q) :=
  (Measure.addHaarScalarFactor
    (Measure.map (join F q).symm (KPAdditiveHaar.adelicMeasure F))
    ((Measure.addHaar : Measure (Away F q)).prod μ) : ℝ≥0∞) • Measure.addHaar

theorem split_measure (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure] :
    Measure.map (join F q).symm (KPAdditiveHaar.adelicMeasure F) =
      (awayMeasure F q μ).prod μ := by
  letI := KPAdditiveHaar.adelicMeasure_isAddHaarMeasure F
  letI : (Measure.map (join F q).symm (KPAdditiveHaar.adelicMeasure F)).IsAddHaarMeasure :=
    (join F q).symm.isAddHaarMeasure_map _ (continuous_join_symm F q) (continuous_join F q)
  rw [awayMeasure, Measure.prod_smul_left]
  exact Measure.isAddLeftInvariant_eq_smul _ _

instance awayMeasure_isAddHaarMeasure (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure] :
    (awayMeasure F q μ).IsAddHaarMeasure := by
  unfold awayMeasure
  apply Measure.IsAddHaarMeasure.smul
  · exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (Measure.map (join F q).symm (KPAdditiveHaar.adelicMeasure F))
      ((Measure.addHaar : Measure (Away F q)).prod μ)).ne'
  · exact ENNReal.coe_ne_top

theorem join_measurePreserving (μ : Measure (q.adicCompletion F)) [μ.IsAddHaarMeasure] :
    MeasurePreserving (join F q) ((awayMeasure F q μ).prod μ)
      (KPAdditiveHaar.adelicMeasure F) := by
  refine ⟨(continuous_join F q).measurable, ?_⟩
  rw [← split_measure F q μ, Measure.map_map (continuous_join F q).measurable
    (continuous_join_symm F q).measurable]
  simp only [Function.comp_def, AddEquiv.apply_symm_apply]
  exact @Measure.map_id' (KPAdeles F) _ (KPAdditiveHaar.adelicMeasure F)

end DedekindZetaZeroFree.FourierContinuation.AdditiveCoordinate

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.PositiveArchimedeanHaarCharacter
section






noncomputable section
open MeasureTheory
open scoped Classical NumberField ENNReal NNReal Topology
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
namespace DedekindZetaZeroFree.KPGlobalResidualConstruction.PositiveArchCharacter
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
open KPContinuation.ChamberOutgoingSource

theorem archDiagonalIdele_ideleAbs (u : NumberField.InfinitePlace F → ℝ) :
    (((KPGlobalTorusFunctionData.ideleAbs F (archDiagonalIdele F ζ hζ u) : ℝ≥0) : ℝ)) =
      Real.exp (2 * ∑ w, u w) := by
  let a := archDiagonalIdele F ζ hζ u
  have hf : ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).2 = 1 := by
    apply (IdeleGroup.finiteEquivFiniteAdeleUnits (K := F)).injective
    apply Units.ext
    have he := congrArg (fun u : KPAdelicCoverRestrictedProduct.Ideles F => u.val.2)
      ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).apply_symm_apply a)
    exact he
  have hw (w : NumberField.InfinitePlace F) :
      ((InfiniteIdeleGroup.component w
        ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a).1 : w.Completionˣ) : w.Completion) =
        (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w) : ℂ) := by
    have he := congrArg (fun u : KPAdelicCoverRestrictedProduct.Ideles F => u.val.1 w)
      ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).apply_symm_apply a)
    exact he
  change (((IdeleGroup.absoluteNorm
    ((IdeleGroup.equivAdeleRingUnitsContinuousMulEquiv F).symm a))⁻¹ : ℝ≥0ˣ) : ℝ) = _
  rw [IdeleGroup.absoluteNorm_apply, hf, map_one, one_mul, inv_inv,
    InfiniteIdeleGroup.archimedeanNorm_apply]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val, nnnormUnitHom_val,
    NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm]
  have hn (w : NumberField.InfinitePlace F) :
      ‖(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w) : ℂ)‖ = Real.exp (u w) := by
    let e := NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)
    have h := e.symm.isometry.dist_eq (Real.exp (u w) : ℂ) 0
    change dist ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm (Real.exp (u w) : ℂ))
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (KPHilbert.infinite_isComplex F ζ hζ w)).symm 0) = _ at h
    simpa [Complex.norm_real, abs_of_pos (Real.exp_pos _)] using h
  simp_rw [hw, hn, (KPHilbert.infinite_isComplex F ζ hζ _).mult_eq_two, ← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  simp

end DedekindZetaZeroFree.KPGlobalResidualConstruction.PositiveArchCharacter

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PGLComplex.AdelicSlices
section







noncomputable section
namespace DedekindZetaZeroFree.PGLComplex.AdelicSlices
open MeasureTheory Topology NumberField
open scoped Classical Pointwise NumberField ENNReal Matrix.Norms.Operator
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev ActualCover := KPCubicCoverConstruction.AdelicPGL2Cover F ζ hζ
abbrev rationalSplit := KPRationalAdelicSplitting.rationalPGLHom F ζ hζ
abbrev rationalSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (rationalSplit F ζ hζ).range

abbrev X := _root_.Quotient (QuotientGroup.rightRel (rationalSubgroup F ζ hζ))

instance : MeasurableSpace (ActualCover F ζ hζ) := borel _

instance : MeasurableSpace (X F ζ hζ) := borel _

instance : BorelSpace (ActualCover F ζ hζ) := ⟨rfl⟩

instance : BorelSpace (X F ζ hζ) := ⟨rfl⟩

def finiteTuples : Subgroup (KPAdelicCoverRestrictedProduct.RestrictedCover F ζ hζ) where
  carrier := {g | ∀ w : NumberField.InfinitePlace F, g (Sum.inl w) = 1}
  one_mem' := by simp
  mul_mem' := by intro g h hg hh w; simp [hg w, hh w]
  inv_mem' := by intro g hg w; simp [hg w]

def finiteSubgroup : Subgroup (ActualCover F ζ hζ) :=
  (finiteTuples F ζ hζ).map
    ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ))

abbrev FiniteLevel := CompactOpenLevel (finiteSubgroup F ζ hζ)

def levelSubgroup (U : FiniteLevel F ζ hζ) : Subgroup (ActualCover F ζ hζ) :=
  U.toOpenSubgroup.toSubgroup.map (finiteSubgroup F ζ hζ).subtype

abbrev centreMap := KPAdelicCoverRestrictedProduct.pglCentralInjection F ζ hζ

def rightSubgroup (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    Subgroup (ActualCover F ζ hζ) :=
  if geometric then levelSubgroup F ζ hζ U ⊔ (centreMap F ζ hζ).range
  else levelSubgroup F ζ hζ U

abbrev LevelSpace (U : FiniteLevel F ζ hζ) (geometric : Bool) :=
  DoubleCoset.Quotient (rationalSubgroup F ζ hζ : Set (ActualCover F ζ hζ))
    (rightSubgroup F ζ hζ U geometric : Set (ActualCover F ζ hζ))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    TopologicalSpace (LevelSpace F ζ hζ U geometric) :=
  inferInstanceAs (TopologicalSpace (_root_.Quotient _))

instance (U : FiniteLevel F ζ hζ) (geometric : Bool) :
    MeasurableSpace (LevelSpace F ζ hζ U geometric) := borel _

abbrev ArchGroup := NumberField.InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

instance : TopologicalSpace (ArchGroup F) := Pi.topologicalSpace
instance : MeasurableSpace (ArchGroup F) := borel _

def glArchProjection : KPAdelicCoverRestrictedProduct.AdelicGL2 F →* ArchGroup F where
  toFun g w := Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w))) g)
  map_one' := by ext w; simp
  map_mul' := by intro g h; ext w; simp

theorem scalars_le_arch_kernel : KPAdelicCoverRestrictedProduct.scalarSubgroup F ≤
    (glArchProjection F ζ hζ).ker := by
  rintro g ⟨u, rfl⟩
  change glArchProjection F ζ hζ (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1
  ext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar]

def archProjection : ActualCover F ζ hζ →* ArchGroup F :=
  (QuotientGroup.lift (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (glArchProjection F ζ hζ) (scalars_le_arch_kernel F ζ hζ)).comp
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

def archimedeanInsertion (g : ArchGroup F) : ActualCover F ζ hζ :=
  ((Finset.univ : Finset (InfinitePlace F)).toList.map fun v =>
    KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl v)
        (KPLocalCover.sectionMap F ζ hζ (Sum.inl v)
          (Matrix.GeneralLinearGroup.map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (KPHilbert.infinite_isComplex F ζ hζ v)).symm.toRingHom (g v).out)))).prod

theorem actual_product_splitting :
    ∃ e : (ArchGroup F × finiteSubgroup F ζ hζ) ≃ₜ* ActualCover F ζ hζ,
      (∀ a h, e (a, h) = archimedeanInsertion F ζ hζ a * h) ∧
      (∀ g, (e.symm g).1 = archProjection F ζ hζ g) ∧
      (∀ a, archProjection F ζ hζ (archimedeanInsertion F ζ hζ a) = a) ∧
      (archProjection F ζ hζ).ker = finiteSubgroup F ζ hζ ∧
      (centreMap F ζ hζ).range ≤ finiteSubgroup F ζ hζ ∧
      T2Space (ActualCover F ζ hζ) ∧ LocallyCompactSpace (ActualCover F ζ hζ) ∧
      SecondCountableTopology (ActualCover F ζ hζ) ∧
      T2Space (finiteSubgroup F ζ hζ) ∧ LocallyCompactSpace (finiteSubgroup F ζ hζ) := by
  obtain ⟨e, he, hinv, hsplit, hker, hcentre, hfiniteLC⟩ :=
    AdelicSlicesRaw.actualArchFiniteSplitting F ζ hζ
  letI := (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).1
  refine ⟨e, he, hinv, hsplit, hker, hcentre, inferInstance, ?_, ?_,
    inferInstance, hfiniteLC⟩
  · exact (ActualQuotient.actual_cover_lc_t2_group F ζ hζ).2.1
  · exact ActualQuotient.actual_cover_secondCountable F ζ hζ

end DedekindZetaZeroFree.PGLComplex.AdelicSlices

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.TensorTransformsAndLatticeSummability
section








set_option maxHeartbeats 1000000
noncomputable section
open scoped Classical nonZeroDivisors SchwartzMap
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.PoissonS

local instance productCompletionMeasurable (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance productCompletionBorel (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem lc_of_test {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {φ : G → ℂ} (hl : IsLocallyConstant φ)
    (hc : HasCompactSupport φ) (hn : φ ≠ 0) : LocallyCompactSpace G := by
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h
    apply hn
    funext x
    simpa using (not_exists.mp h x)
  apply hc.isCompact.locallyCompactSpace_of_mem_nhds_of_addGroup (x := x)
  have heq := hl.eventually_eq x
  apply Filter.mem_of_superset heq
  intro y hy
  exact subset_tsupport φ (by change φ y ≠ 0; rw [hy]; exact hx)

def tensorFunction (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ) : Space F S → ℂ :=
  fun x => fArch x.1 * ∏ v : S, φ v (x.2 v)

theorem tensorFunction_integrable
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) :
    Integrable (tensorFunction F S fArch φ) (productMeasure F S μ) := by
  by_cases hz : ∃ v, φ v = 0
  · obtain ⟨v, hv⟩ := hz
    have hzero : tensorFunction F S fArch φ = 0 := by
      funext x
      simp only [tensorFunction, Pi.zero_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
    rw [hzero]
    exact integrable_zero _ _ _
  have hn : ∀ v, φ v ≠ 0 := by simpa using hz
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI hv (v : S) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI : ∀ v : S, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  letI (v : S) : LocallyCompactSpace (v.val.adicCompletion F) :=
    lc_of_test (hlocal v) (hsupport v) (hn v)
  letI : ∀ v : S, SigmaFinite (μ v) := fun v => inferInstance
  have harch : Integrable fArch (PoissonArch.traceMeasure F) := by
    exact fArch.integrable.smul_measure ENNReal.ofReal_ne_top
  have hfin : Integrable (fun x : PoissonFinite.Space F S => ∏ v : S, φ v (x v))
      (Measure.pi μ) :=
    Integrable.fintype_prod_dep (fun v =>
      (hlocal v).continuous.integrable_of_hasCompactSupport (hsupport v))
  exact harch.mul_prod hfin

set_option backward.isDefEq.respectTransparency false in

theorem fourierIntegral_tensorFunction
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) (y : Space F S) :
    fourierIntegral F S e μ (tensorFunction F S fArch φ) y =
      PoissonArch.traceFourier F fArch y.1 *
        ∏ v : S, (∫ x, φ v x * (e v (-x * y.2 v) : ℂ) ∂μ v) := by
  by_cases hz : ∃ v, φ v = 0
  · obtain ⟨v, hv⟩ := hz
    have hzero : tensorFunction F S fArch φ = 0 := by
      funext x
      simp only [tensorFunction, Pi.zero_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), mul_zero]
    have hp : (∏ v : S, (∫ x, φ v x * (e v (-x * y.2 v) : ℂ) ∂μ v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    rw [hp, mul_zero, hzero]
    simp only [fourierIntegral, Pi.zero_apply, zero_mul, integral_zero]
  have hn : ∀ v, φ v ≠ 0 := by simpa using hz
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : S) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI : ∀ v : S, SecondCountableTopology (v.val.adicCompletion F) := fun v => inferInstance
  letI (v : S) : LocallyCompactSpace (v.val.adicCompletion F) :=
    lc_of_test (hlocal v) (hsupport v) (hn v)
  letI : ∀ v : S, SigmaFinite (μ v) := fun v => inferInstance
  unfold fourierIntegral tensorFunction productMeasure
  have hfactor (x : Space F S) :
      (fArch x.1 * ∏ v : S, φ v (x.2 v)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (PoissonArch.tracePairing F x.1 y.1 : ℂ)) *
          ∏ v : S, (e v (-x.2 v * y.2 v) : ℂ) =
      (fArch x.1 * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (PoissonArch.tracePairing F x.1 y.1 : ℂ))) *
          ∏ v : S, (φ v (x.2 v) * (e v (-x.2 v * y.2 v) : ℂ)) := by
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hfactor]
  letI : SFinite (PoissonArch.traceMeasure F) := by
    unfold PoissonArch.traceMeasure
    infer_instance
  have hi := integral_prod_mul
    (μ := PoissonArch.traceMeasure F) (ν := Measure.pi μ)
    (fun x : PoissonArch.Space F => fArch x * Complex.exp
      (-2 * (Real.pi : ℂ) * Complex.I * (PoissonArch.tracePairing F x y.1 : ℂ)))
    (fun x : PoissonFinite.Space F S => ∏ v : S, φ v (x v) *
      (e v (-x v * y.2 v) : ℂ))
  refine hi.trans ?_
  congr 1
  exact integral_fintype_prod_eq_prod (μ := μ)
    (fun v x => φ v x * (e v (-x * y.2 v) : ℂ))

private theorem unique_fourier (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) [Unique S]
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F)) [∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, ∃ x, e v x ≠ 1)
    (φ : (default : S).val.adicCompletion F → ℂ) (hlocal : IsLocallyConstant φ)
    (hsupport : HasCompactSupport φ) :
    IsLocallyConstant (fun y => ∫ x, φ x * (e default (-x*y) : ℂ) ∂μ default) ∧
    HasCompactSupport (fun y => ∫ x, φ x * (e default (-x*y) : ℂ) ∂μ default) := by
  let h : PoissonFinite.Space F S ≃ₜ (default : S).val.adicCompletion F := Homeomorph.piUnique _
  let Φ : PoissonFinite.Space F S → ℂ := φ ∘ h
  have hΦlocal : IsLocallyConstant Φ := hlocal.comp_continuous h.continuous
  have hΦsupport : HasCompactSupport Φ := hsupport.comp_homeomorph h
  obtain ⟨U, hoU, hpU⟩ := PoissonFinite.BallExpansion.exists_open_phase_annihilator F S e he
    (tsupport Φ) hΦsupport.isCompact
  have hf := PoissonFinite.fourierIntegral_isLocallyConstant_of_open_phase F S e μ Φ U hoU
    (fun u hu x hx => hpU u hu x (subset_tsupport Φ hx))
  obtain ⟨V, hoV, hpV⟩ := PoissonFinite.BallExpansion.exists_open_period_subgroup F S Φ hΦlocal hΦsupport
  letI : ∀ v : S, SigmaCompactSpace (v.val.adicCompletion F) :=
    fun v => PoissonFinite.BallExpansion.finite_completion_sigmaCompact F v.val
  have hg := PoissonFinite.fourierIntegral_hasCompactSupport_of_period F S e μ Φ V hpV
    (PoissonFinite.BallExpansion.isCompact_phase_annihilator F S e he hne V hoV)
  have heq : (PoissonFinite.fourierIntegral F S e μ Φ) ∘ h.symm =
      (fun y => ∫ x, φ x * (e default (-x*y) : ℂ) ∂μ default) := by
    funext y
    unfold PoissonFinite.fourierIntegral
    simp only [Function.comp_apply, Fintype.prod_unique]
    exact (measurePreserving_piUnique μ).integral_comp
      (MeasurableEquiv.piUnique _).measurableEmbedding
      (fun x => φ x * (e default (-x*y) : ℂ))
  rw [← heq]
  exact ⟨hf.comp_continuous h.symm.continuous, hg.comp_homeomorph h.symm⟩
private theorem local_fourier (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : AddChar (v.adicCompletion F) Circle)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (he : Continuous e) (hne : ∃ x, e x ≠ 1)
    (φ : v.adicCompletion F → ℂ) (hlocal : IsLocallyConstant φ)
    (hsupport : HasCompactSupport φ) :
    IsLocallyConstant (fun y => ∫ x, φ x * (e (-x*y) : ℂ) ∂μ) ∧
    HasCompactSupport (fun y => ∫ x, φ x * (e (-x*y) : ℂ) ∂μ) := by
  let S : Finset (HeightOneSpectrum (RingOfIntegers F)) := {v}
  letI : Unique S := ⟨⟨⟨v, Finset.mem_singleton_self v⟩⟩,
    fun w => Subtype.ext (Finset.mem_singleton.mp w.property)⟩
  have hw (w : S) : w.val = v := Finset.mem_singleton.mp w.property
  let e' : (w : S) → AddChar (w.val.adicCompletion F) Circle :=
    fun w => (hw w) ▸ e
  let μ' : (w : S) → Measure (w.val.adicCompletion F) :=
    fun w => (hw w) ▸ μ
  let φ' : (default : S).val.adicCompletion F → ℂ := (hw default) ▸ φ
  letI (w : S) : (μ' w).IsAddHaarMeasure := by
    rcases w with ⟨w, hwm⟩
    have h : w = v := Finset.mem_singleton.mp hwm
    subst w
    exact inferInstance
  have he' (w : S) : Continuous (e' w) := by
    rcases w with ⟨w, hwm⟩
    have h : w = v := Finset.mem_singleton.mp hwm
    subst w
    exact he
  have hne' (w : S) : ∃ x, e' w x ≠ 1 := by
    rcases w with ⟨w, hwm⟩
    have h : w = v := Finset.mem_singleton.mp hwm
    subst w
    exact hne
  have hl : IsLocallyConstant φ' := by dsimp [φ']; cases hw default; exact hlocal
  have hs : HasCompactSupport φ' := by dsimp [φ']; cases hw default; exact hsupport
  have h := unique_fourier F S e' μ' he' hne' φ' hl hs
  have hv : (default : S).val = v := rfl
  change IsLocallyConstant (fun y : v.adicCompletion F =>
    ∫ x, φ x * (e (-x*y) : ℂ) ∂μ) ∧
    HasCompactSupport (fun y : v.adicCompletion F =>
    ∫ x, φ x * (e (-x*y) : ℂ) ∂μ)
  at h
  exact h

theorem fourierIntegral_tensor_bruhatSchwartz
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, ∃ x, e v x ≠ 1)
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) :
    ∃ (gArch : 𝓢(PoissonArch.Space F, ℂ))
      (ψ : (v : S) → v.val.adicCompletion F → ℂ),
      (∀ v, IsLocallyConstant (ψ v)) ∧ (∀ v, HasCompactSupport (ψ v)) ∧
      ∀ y, fourierIntegral F S e μ (tensorFunction F S fArch φ) y =
        tensorFunction F S gArch ψ y := by
  obtain ⟨gArch, hgArch⟩ := PoissonArch.traceFourier_schwartz F fArch
  let ψ : (v : S) → v.val.adicCompletion F → ℂ :=
    fun v y => ∫ x, φ v x * (e v (-x * y) : ℂ) ∂μ v
  have hψ (v : S) : IsLocallyConstant (ψ v) ∧ HasCompactSupport (ψ v) :=
    local_fourier F v.val (e v) (μ v) (he v) (hne v) (φ v) (hlocal v) (hsupport v)
  refine ⟨gArch, ψ, fun v => (hψ v).1, fun v => (hψ v).2, ?_⟩
  intro y
  rw [fourierIntegral_tensorFunction F S e μ he fArch φ hlocal hsupport y]
  simp only [tensorFunction, hgArch, ψ]

private theorem mk_injective (F : Type) [Field F] [NumberField F] :
    Function.Injective (PoissonArch.minkowskiEmbedding F) :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm.injective.comp
    (NumberField.mixedEmbedding_injective (K := F))
private theorem coset_sum (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (f : 𝓢(PoissonArch.Space F, ℂ))
    (I : FractionalIdeal (RingOfIntegers F)⁰ F) (hI : I ≠ 0) (t a : F) (ha : a ≠ 0) :
    Summable (fun m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F =>
      ‖f (PoissonArch.minkowskiEmbedding F (a * m)) * PoissonFinite.idealCosetIndicator F I t m‖) := by
  let J : PoissonArch.NonzeroFractionalIdeal F :=
    Units.mk0 (FractionalIdeal.spanSingleton (RingOfIntegers F)⁰ a * I)
      (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha) hI)
  let P := {m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F | (m : F) - t ∈ I}
  let idx : P → PoissonArch.idealLattice F J := fun m =>
    ⟨PoissonArch.minkowskiEmbedding F (a * ((m.val : F) - t)),
      (PoissonArch.mem_idealLattice F J _).mpr ⟨_,
        FractionalIdeal.mem_singleton_mul.mpr ⟨_, m.property, rfl⟩, rfl⟩⟩
  have hinj : Function.Injective idx := by
    intro m n h
    apply Subtype.ext
    apply Subtype.ext
    apply sub_left_injective (b := t)
    apply mul_left_cancel₀ ha
    exact mk_injective F (congrArg Subtype.val h)
  have hs := (PoissonArch.summable_norm_schwartz_translate (PoissonArch.idealLattice F J) f
    (PoissonArch.minkowskiEmbedding F (a*t))).comp_injective hinj
  have heq (m : P) : PoissonArch.minkowskiEmbedding F (a*t) + (idx m : PoissonArch.Space F) =
      PoissonArch.minkowskiEmbedding F (a * (m.val : F)) := by
    change _ + PoissonArch.minkowskiEmbedding F (a * ((m.val : F)-t)) = _
    rw [← map_add]
    congr 1
    ring
  simp only [Function.comp_def, heq] at hs
  have hs' := (summable_subtype_iff_indicator (s := P)
    (f := fun m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F =>
      ‖f (PoissonArch.minkowskiEmbedding F (a * m))‖)).mp
    (show Summable ((fun m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F =>
      ‖f (PoissonArch.minkowskiEmbedding F (a * m))‖) ∘ Subtype.val) from hs)
  refine hs'.congr ?_
  intro m
  by_cases hm : (m : F)-t ∈ I <;>
    simp [P, Set.indicator_apply, PoissonFinite.idealCosetIndicator, hm]
private theorem field_sum (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) (a : F) (ha : a ≠ 0) :
    Summable (fun m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F =>
      ‖tensorFunction F S fArch φ ((diagonalHom F S) (a*m))‖) := by
  let φa : (v : S) → v.val.adicCompletion F → ℂ :=
    fun v x => φ v (FinitePlace.embedding v.val a * x)
  have hl (v : S) : IsLocallyConstant (φa v) :=
    (hlocal v).comp_continuous (continuous_const.mul continuous_id)
  have hs (v : S) : HasCompactSupport (φa v) :=
    (hsupport v).comp_homeomorph (Homeomorph.mulLeft₀ (FinitePlace.embedding v.val a)
      ((FinitePlace.embedding v.val).injective.ne (by simpa using ha)))
  obtain ⟨I, n, t, c, hI, hcoset⟩ := PoissonFinite.product_exists_ideal_coset_decomposition F S φa hl hs
  have hsum : Summable (fun m : (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F =>
      ∑ j, ‖c j‖ * ‖fArch (PoissonArch.minkowskiEmbedding F (a*m)) *
        PoissonFinite.idealCosetIndicator F I (t j) m‖) := by
    exact summable_sum (fun j _ => (coset_sum F S fArch I hI (t j) a ha).mul_left ‖c j‖)
  apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro m
  have ht : tensorFunction F S fArch φ ((diagonalHom F S) (a*m)) =
      ∑ j, c j * (fArch (PoissonArch.minkowskiEmbedding F (a*m)) *
        PoissonFinite.idealCosetIndicator F I (t j) m) := by
    change fArch (PoissonArch.minkowskiEmbedding F (a*m)) *
      (∏ v : S, φ v (FinitePlace.embedding v.val (a*m))) = _
    simp only [map_mul]
    change fArch (PoissonArch.minkowskiEmbedding F (a*m)) *
      (∏ v : S, φa v (FinitePlace.embedding v.val m)) = _
    rw [hcoset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ht]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])

theorem summable_norm_tensorFunction_lattice
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) (a : F) (ha : a ≠ 0) :
    Summable (fun m : lattice F S a => ‖tensorFunction F S fArch φ m‖) := by
  let R := (S : Set (HeightOneSpectrum (RingOfIntegers F))).integer F
  have hex (m : lattice F S a) : ∃ x : R, (diagonalHom F S) (a*x) = m.val := by
    obtain ⟨x, hx, hxm⟩ := AddSubgroup.mem_map.mp m.property
    exact ⟨⟨x, hx⟩, hxm⟩
  let idx : lattice F S a → R := fun m => (hex m).choose
  have hi (m : lattice F S a) : (diagonalHom F S) (a*idx m) = m.val := (hex m).choose_spec
  have hinj : Function.Injective idx := by
    intro m n h
    apply Subtype.ext
    rw [← hi m, ← hi n, h]
  have hs := (field_sum F S fArch φ hlocal hsupport a ha).comp_injective hinj
  simpa only [Function.comp_def, hi] using hs

theorem summable_norm_fourierIntegral_tensorFunction_lattice
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F))
    [hμ : ∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, ∃ x, e v x ≠ 1)
    (fArch : 𝓢(PoissonArch.Space F, ℂ))
    (φ : (v : S) → v.val.adicCompletion F → ℂ)
    (hlocal : ∀ v, IsLocallyConstant (φ v))
    (hsupport : ∀ v, HasCompactSupport (φ v)) (a : F) (ha : a ≠ 0) :
    Summable (fun h : lattice F S a⁻¹ =>
      ‖fourierIntegral F S e μ (tensorFunction F S fArch φ) h‖) := by
  obtain ⟨gArch, ψ, hψlocal, hψsupport, htransform⟩ :=
    fourierIntegral_tensor_bruhatSchwartz F S e μ he hne fArch φ hlocal hsupport
  have hg := summable_norm_tensorFunction_lattice F S gArch ψ hψlocal hψsupport
    a⁻¹ (inv_ne_zero ha)
  simpa only [htransform] using hg

end DedekindZetaZeroFree.PoissonS

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.QuadraticExtensionRealizationData
section








open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.LargeSieve

structure QuadraticRayExtensionData
    {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F f) where
  extension : ClassFieldTheory.FiniteAbelianExtension F
  character : (extension ≃ₐ[F] extension) →* ℂˣ
  degree_two : Module.finrank F extension = 2
  character_injective : Function.Injective character
  character_square : ∀ σ, character σ ^ 2 = 1
  unramified : ∀ p : HeightOneSpectrum (𝓞 F),
    p.asIdeal ⊔ f = ⊤ → Algebra.IsUnramifiedIn (𝓞 extension) p.asIdeal
  frobenius : ∀ (p : HeightOneSpectrum (𝓞 F)) (hp : p.asIdeal ⊔ f = ⊤)
    (Q : HeightOneSpectrum (𝓞 extension)), Q.asIdeal.LiesOver p.asIdeal →
      (character (ClassFieldTheory.arithmeticFrobeniusAt (K := F) Q) : ℂ) =
        η p.asIdeal

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.QuadraticExtensionRealization
section











namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical

theorem exists_quadraticRayExtensionData
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬η.IsPrincipal) : Nonempty (QuadraticRayExtensionData η) := by
  let m := RayBridge.fullModulus f hf
  let ψ : ClassFieldTheory.RayClassGroup m →* ℂˣ := RayBridge.descendedCharacter f hf η
  have hsq : ∀ x, ψ x ^ 2 = 1 := RayBridge.descendedCharacter_square f hf η hq
  have hn' : ψ ≠ 1 := RayBridge.descendedCharacter_ne_one f hf η hn
  obtain ⟨R⟩ := ClassFieldTheory.rayClassSubgroup_existence F m ψ.ker
  obtain ⟨χ, hinj, hsqχ, hagree, hdeg⟩ :=
    quadraticCharacter_of_rayClassRealization m ψ hsq hn' R
  exact ⟨{
    extension := R.extension
    character := χ
    degree_two := hdeg
    character_injective := hinj
    character_square := hsqχ
    unramified := by
      intro p hp
      exact R.unramifiedOutsideModulus.1 p
        ((RayBridge.prime_not_mem_fullModulus_support_iff f hf p).2 hp)
    frobenius := by
      intro p hp Q hQ
      have hv : p ∉ m.finitePart.support :=
        (RayBridge.prime_not_mem_fullModulus_support_iff f hf p).2 hp
      have h1 := R.artin_frobenius p hv Q hQ
      rw [← h1, hagree]
      exact RayBridge.descendedCharacter_apply_finitePrime f hf η p hp }⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.ExtensionConductorCharacter
section









namespace DedekindZetaZeroFree.LargeSieve.RootNumber

open scoped NumberField Classical
open IsDedekindDomain

theorem conductor_character
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬η.IsPrincipal) (d : QuadraticRayExtensionData η)
    (c : ClassFieldTheory.RayClassModulus F)
    (hc : ClassFieldTheory.IsAbelianConductor F d.extension c) :
    let g := finiteModulusIdeal c
    ∃ θ : DedekindZetaZeroFree.RayClassCharacter F g,
      ∀ p : HeightOneSpectrum (𝓞 F), p.asIdeal ⊔ g = ⊤ →
        ∀ Q : HeightOneSpectrum (𝓞 d.extension),
          Q.asIdeal.LiesOver p.asIdeal →
            θ p.asIdeal =
              (d.character (ClassFieldTheory.arithmeticFrobeniusAt (K := F) Q) : ℂ) := by
  dsimp only
  have hemb : ClassFieldTheory.EmbedsInRayClassField F d.extension
      (DedekindZetaZeroFree.LargeSieve.RayBridge.fullModulus (finiteModulusIdeal c)
        (finiteModulusIdeal_ne_bot c)) := by
    rw [fullModulus_finiteModulusIdeal hF c]
    exact (hc c).mpr le_rfl
  obtain ⟨A, -, hA⟩ := artin_at_containing_modulus d.extension
    (DedekindZetaZeroFree.LargeSieve.RayBridge.fullModulus (finiteModulusIdeal c)
      (finiteModulusIdeal_ne_bot c)) hemb
  refine ⟨RayBridge.characterFromRayGroup (finiteModulusIdeal c)
    (finiteModulusIdeal_ne_bot c) (d.character.comp A), ?_⟩
  intro p hcop Q hQ
  rw [RayBridge.characterFromRayGroup_apply (finiteModulusIdeal c)
        (finiteModulusIdeal_ne_bot c) (d.character.comp A) p.asIdeal p.ne_bot hcop,
      RayBridge.idealClass_prime (finiteModulusIdeal c)
        (finiteModulusIdeal_ne_bot c) p hcop]
  simp only [MonoidHom.comp_apply]
  rw [hA p (RayBridge.prime_not_mem_fullModulus_support (finiteModulusIdeal c)
        (finiteModulusIdeal_ne_bot c) p hcop) Q hQ]

end DedekindZetaZeroFree.LargeSieve.RootNumber

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.ConductorSupportUpperBound
section







namespace DedekindZetaZeroFree.LargeSieve.RootNumber

open scoped NumberField Classical
open IsDedekindDomain

theorem conductor_support_upper
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬η.IsPrincipal) (d : QuadraticRayExtensionData η)
    (c : ClassFieldTheory.RayClassModulus F)
    (hc : ClassFieldTheory.IsAbelianConductor F d.extension c) :
    ∀ p : HeightOneSpectrum (𝓞 F),
      p ∈ c.finitePart.support → p.asIdeal ⊔ f ≠ ⊤ := by
  intro p hp htop
  exact (Finsupp.mem_support_iff.mp hp)
    ((hc.finiteExponent_eq_zero_iff_unramified p).mpr
      (fun W hW => (d.unramified p htop) W.asIdeal W.isPrime hW))

end DedekindZetaZeroFree.LargeSieve.RootNumber

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.ConductorFrobeniusAgreement
section







namespace DedekindZetaZeroFree.LargeSieve.RootNumber

open scoped NumberField Classical
open IsDedekindDomain

theorem conductor_frobenius_agreement
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬η.IsPrincipal) (d : QuadraticRayExtensionData η)
    (c : ClassFieldTheory.RayClassModulus F)
    (hc : ClassFieldTheory.IsAbelianConductor F d.extension c) :
    let g := finiteModulusIdeal c
    ∀ θ : DedekindZetaZeroFree.RayClassCharacter F g,
      (∀ p : HeightOneSpectrum (𝓞 F), p.asIdeal ⊔ g = ⊤ →
        ∀ Q : HeightOneSpectrum (𝓞 d.extension),
          Q.asIdeal.LiesOver p.asIdeal →
            θ p.asIdeal =
              (d.character (ClassFieldTheory.arithmeticFrobeniusAt (K := F) Q) : ℂ)) →
      ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ (f * g) = ⊤ → η I = θ I := by
  classical
  intro g θ hθ I hI hIcop
  have hg : g ≠ ⊥ := finiteModulusIdeal_ne_bot c

  have hprime : ∀ p : HeightOneSpectrum (𝓞 F),
      p.asIdeal ⊔ (f * g) = ⊤ → η p.asIdeal = θ p.asIdeal := by
    intro p hp
    have hpf : p.asIdeal ⊔ f = ⊤ := by
      refine le_antisymm le_top ?_
      calc (⊤ : Ideal (𝓞 F)) = p.asIdeal ⊔ f * g := hp.symm
        _ ≤ p.asIdeal ⊔ f := sup_le_sup_left Ideal.mul_le_left _
    have hpg : p.asIdeal ⊔ g = ⊤ := by
      refine le_antisymm le_top ?_
      calc (⊤ : Ideal (𝓞 F)) = p.asIdeal ⊔ f * g := hp.symm
        _ ≤ p.asIdeal ⊔ g := sup_le_sup_left Ideal.mul_le_right _

    obtain ⟨Q, hQmax, hQlies⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 d.extension) p.asIdeal
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have h1 : Q.under (𝓞 F) = ⊥ := by
        rw [hbot]
        exact Ideal.under_bot (𝓞 F) (𝓞 d.extension)
      exact p.ne_bot (by rw [hQlies.over, h1])
    let Q' : HeightOneSpectrum (𝓞 d.extension) := ⟨Q, hQmax.isPrime, hQne⟩
    have hlies' : Q'.asIdeal.LiesOver p.asIdeal := hQlies
    exact (d.frobenius p hpf Q' hlies').symm.trans (hθ p hpg Q' hlies').symm
  exact prime_agreement hf hg
    (fun h => (Ideal.mul_eq_bot.mp h).elim hf hg)
    η θ hprime I hI hIcop

end DedekindZetaZeroFree.LargeSieve.RootNumber

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveConductorLowerBound
section







namespace DedekindZetaZeroFree.LargeSieve.RootNumber

open scoped NumberField Classical
open IsDedekindDomain

theorem primitive_conductor_lower
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬η.IsPrincipal) (hp : η.IsPrimitive)
    (d : QuadraticRayExtensionData η)
    (c : ClassFieldTheory.RayClassModulus F)
    (hc : ClassFieldTheory.IsAbelianConductor F d.extension c) :
    f ∣ finiteModulusIdeal c := by
  obtain ⟨θ, hθ⟩ :=
    conductor_character F hF f hf η hq hn d c hc
  refine DedekindZetaZeroFree.LargeSieve.RayComparison.primitive_conductor_dvd (m := f)
    (f := finiteModulusIdeal c) (q := ⊤) hf (finiteModulusIdeal_ne_bot c) (by simp)
    η θ hp ?_
  intro I hI hcop
  exact conductor_frobenius_agreement F hF f hf η hq hn d c hc θ hθ I hI
    (by simpa only [Ideal.mul_top] using hcop)

theorem primitive_conductor_support_lower
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬η.IsPrincipal) (hp : η.IsPrimitive)
    (d : QuadraticRayExtensionData η)
    (c : ClassFieldTheory.RayClassModulus F)
    (hc : ClassFieldTheory.IsAbelianConductor F d.extension c) :
    ∀ p : HeightOneSpectrum (𝓞 F),
      p.asIdeal ⊔ f ≠ ⊤ → p ∈ c.finitePart.support := by
  have hdvd : f ∣ finiteModulusIdeal c :=
    primitive_conductor_lower F hF f hf η hq hn hp d c hc
  have hle : finiteModulusIdeal c ≤ f := Ideal.dvd_iff_le.mp hdvd
  intro p hp
  rw [mem_finitePart_support_iff]
  intro hcontra
  exact hp (le_antisymm le_top (hcontra ▸ sup_le_sup_left hle p.asIdeal))

end DedekindZetaZeroFree.LargeSieve.RootNumber

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveQuadraticRamification
section









open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.LargeSieve

theorem quadratic_primitive_ramification
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬η.IsPrincipal) (hp : η.IsPrimitive)
    (d : QuadraticRayExtensionData η)
    (p : HeightOneSpectrum (𝓞 F)) :
    p.asIdeal ⊔ f ≠ ⊤ ↔
      ∃ Q : HeightOneSpectrum (𝓞 d.extension),
        Q.asIdeal.LiesOver p.asIdeal ∧
          ¬ Algebra.IsUnramifiedAt (𝓞 F) Q.asIdeal := by
  obtain ⟨c, hc⟩ := ClassFieldTheory.exists_abelianConductor F d.extension
  constructor
  · intro hbad
    exact (hc.mem_finiteSupport_iff_exists_ramified p).mp
      (RootNumber.primitive_conductor_support_lower F hF f hf η hq hn hp d c hc p hbad)
  · rintro ⟨Q, hQ, hram⟩
    exact RootNumber.conductor_support_upper F hF f hf η hq hn d c hc p
      ((hc.mem_finiteSupport_iff_exists_ramified p).mpr ⟨Q, hQ, hram⟩)

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PrimeExponentEquivalence
section






namespace DedekindZetaZeroFree.LargeSieve.IdealEuler

open scoped Classical
open IsDedekindDomain

universe u

section Helpers

open UniqueFactorizationMonoid

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

private theorem product_eq (e : HeightOneSpectrum R →₀ ℕ) :
    e.prod (fun p n => p.asIdeal ^ n) =
      (e.toMultiset.map HeightOneSpectrum.asIdeal).prod := by
  classical
  induction e using Finsupp.induction with
  | zero => simp [Finsupp.toMultiset_zero]
  | @single_add p n e hp hn ih =>
    rw [Finsupp.prod_add_index' (fun p : HeightOneSpectrum R => pow_zero p.asIdeal) (fun p : HeightOneSpectrum R => pow_add p.asIdeal),
      Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add,
      Multiset.prod_add, ← ih]
    rw [← Multiset.coe_mapAddMonoidHom, map_nsmul, Multiset.prod_nsmul]
    simp

theorem product_nonzero (e : HeightOneSpectrum R →₀ ℕ) :
    e.prod (fun p n => p.asIdeal ^ n) ≠ (⊥ : Ideal R) := by
  rw [product_eq]
  apply Multiset.prod_ne_zero_of_prime
  intro p hp
  obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
  exact q.prime

private theorem factors_product (e : HeightOneSpectrum R →₀ ℕ) :
    normalizedFactors (e.prod (fun p n => p.asIdeal ^ n)) =
      e.toMultiset.map HeightOneSpectrum.asIdeal := by
  rw [product_eq]
  apply normalizedFactors_prod_of_prime
  intro p hp
  obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
  exact q.prime

noncomputable def exponentProduct (e : HeightOneSpectrum R →₀ ℕ) :
    {I : Ideal R // I ≠ ⊥} := ⟨e.prod (fun p n => p.asIdeal ^ n), product_nonzero e⟩

theorem exponentProduct_bijective : Function.Bijective (@exponentProduct R _ _) := by
  classical
  constructor
  · intro e d h
    have h' := congrArg (fun I : {I : Ideal R // I ≠ ⊥} => normalizedFactors I.val) h
    change normalizedFactors (e.prod _) = normalizedFactors (d.prod _) at h'
    rw [factors_product, factors_product] at h'
    have := Multiset.map_injective HeightOneSpectrum.asIdeal_injective h'
    simpa using congrArg Multiset.toFinsupp this
  · intro I
    let m := (normalizedFactors I.val).attach.map
      (fun p => HeightOneSpectrum.ofPrime (prime_of_normalized_factor p.val p.property))
    have hm : m.map HeightOneSpectrum.asIdeal = normalizedFactors I.val := by
      simp [m, Multiset.map_map, Function.comp_def]
    refine ⟨m.toFinsupp, Subtype.ext ?_⟩
    change (m.toFinsupp.prod (fun p n => p.asIdeal ^ n)) = I.val
    rw [product_eq, Multiset.toFinsupp_toMultiset, hm]
    exact Ideal.prod_normalizedFactors_eq_self I.property

end Helpers

noncomputable def primeExponentEquiv (R : Type u) [CommRing R] [IsDedekindDomain R] :
    (HeightOneSpectrum R →₀ ℕ) ≃ {I : Ideal R // I ≠ ⊥} := by
  exact Equiv.ofBijective exponentProduct exponentProduct_bijective

theorem primeExponentEquiv_apply (R : Type u) [CommRing R] [IsDedekindDomain R]
    (e : HeightOneSpectrum R →₀ ℕ) :
    (primeExponentEquiv R e).val = e.prod (fun p n => p.asIdeal ^ n) := by
  rfl

theorem primeExponentEquiv_zero (R : Type u) [CommRing R] [IsDedekindDomain R] :
    (primeExponentEquiv R 0).val = ⊤ := by
  rw [primeExponentEquiv_apply]
  simp

theorem primeExponentEquiv_single (R : Type u) [CommRing R] [IsDedekindDomain R]
    (p : HeightOneSpectrum R) (n : ℕ) :
    (primeExponentEquiv R (Finsupp.single p n)).val = p.asIdeal ^ n := by
  rw [primeExponentEquiv_apply]
  simp

theorem primeExponentEquiv_add (R : Type u) [CommRing R] [IsDedekindDomain R]
    (e d : HeightOneSpectrum R →₀ ℕ) :
    (primeExponentEquiv R (e + d)).val =
      (primeExponentEquiv R e).val * (primeExponentEquiv R d).val := by
  simp only [primeExponentEquiv_apply]
  exact Finsupp.prod_add_index' (fun p : HeightOneSpectrum R => pow_zero p.asIdeal)
    (fun p : HeightOneSpectrum R => pow_add p.asIdeal)

end DedekindZetaZeroFree.LargeSieve.IdealEuler

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.FinitePrimeContractionFibers
section






namespace DedekindZetaZeroFree.LargeSieve.IdealEuler

open scoped NumberField Classical
open IsDedekindDomain

variable {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E]

theorem under_eq_iff_liesOver (Q : HeightOneSpectrum (𝓞 E))
    (p : HeightOneSpectrum (𝓞 F)) :
    Q.under (𝓞 F) = p ↔ Q.asIdeal.LiesOver p.asIdeal := by
  rw [Ideal.liesOver_iff]
  constructor
  · intro h
    have h' := congrArg HeightOneSpectrum.asIdeal h
    rw [HeightOneSpectrum.under_asIdeal] at h'
    exact h'.symm
  · intro h
    apply HeightOneSpectrum.ext
    rw [HeightOneSpectrum.under_asIdeal]
    exact h.symm

theorem finite_prime_liesOver (p : HeightOneSpectrum (𝓞 F)) :
    Finite {Q : HeightOneSpectrum (𝓞 E) // Q.asIdeal.LiesOver p.asIdeal} := by
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  let f : {Q : HeightOneSpectrum (𝓞 E) // Q.asIdeal.LiesOver p.asIdeal} →
      p.asIdeal.primesOver (𝓞 E) :=
    fun Q => ⟨Q.1.asIdeal, Q.1.isPrime, Q.2⟩
  have hf : Function.Injective f := by
    intro Q1 Q2 h
    have h2 : Q1.1.asIdeal = Q2.1.asIdeal := congrArg Subtype.val h
    exact Subtype.ext (HeightOneSpectrum.asIdeal_injective h2)
  exact Finite.of_injective f hf

theorem finite_prime_under_fiber (p : HeightOneSpectrum (𝓞 F)) :
    Finite {Q : HeightOneSpectrum (𝓞 E) // Q.under (𝓞 F) = p} := by
  haveI := finite_prime_liesOver (F := F) (E := E) p
  exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun Q => (under_eq_iff_liesOver Q p)).symm

end DedekindZetaZeroFree.LargeSieve.IdealEuler

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticLocalEulerFactors
section








open scoped NumberField Classical
open IsDedekindDomain

namespace DedekindZetaZeroFree.LargeSieve

private lemma invs {F : Type} [Field F] [NumberField F]
    {f : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F f}
    (d : QuadraticRayExtensionData η) (p : HeightOneSpectrum (𝓞 F))
    (Q : HeightOneSpectrum (𝓞 d.extension)) (hQ : Q.asIdeal.LiesOver p.asIdeal) :
    (p.asIdeal.primesOver (𝓞 d.extension)).ncard *
      (Q.asIdeal.ramificationIdx (𝓞 F) * Q.asIdeal.inertiaDeg (𝓞 F)) = 2 := by
  letI : Q.asIdeal.LiesOver p.asIdeal := hQ
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    p.asIdeal (𝓞 d.extension) (d.extension ≃ₐ[F] d.extension)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q.asIdeal
    (d.extension ≃ₐ[F] d.extension),
    Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal Q.asIdeal
    (d.extension ≃ₐ[F] d.extension),
    IsGalois.card_aut_eq_finrank, d.degree_two] at h
  exact h
 noncomputable def fiberEquiv {F E : Type} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] (p : HeightOneSpectrum (𝓞 F)) :
    {Q : HeightOneSpectrum (𝓞 E) // Q.asIdeal.LiesOver p.asIdeal} ≃
      p.asIdeal.primesOver (𝓞 E) where
  toFun Q := ⟨Q.1.asIdeal, Q.1.isPrime, Q.2⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, by
    letI : Q.1.LiesOver p.asIdeal := Q.2.2
    exact Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q.1⟩, Q.2.2⟩
  left_inv Q := rfl
  right_inv Q := rfl

private lemma fiber_card {F E : Type} [Field F] [Field E]
    [NumberField F] [NumberField E] [Algebra F E] (p : HeightOneSpectrum (𝓞 F)) :
    Nat.card {Q : HeightOneSpectrum (𝓞 E) // Q.asIdeal.LiesOver p.asIdeal} =
      (p.asIdeal.primesOver (𝓞 E)).ncard := by
  rw [Nat.card_congr (fiberEquiv p), Set.ncard_eq_toFinset_card']
  simp

private lemma constant_local {F : Type} [Field F] [NumberField F]
    {f : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F f}
    (d : QuadraticRayExtensionData η) (p : HeightOneSpectrum (𝓞 F))
    (Q : HeightOneSpectrum (𝓞 d.extension)) (hQ : Q.asIdeal.LiesOver p.asIdeal)
    (s : ℂ) (n g : ℕ)
    (hn : Q.asIdeal.inertiaDeg (𝓞 F) = n)
    (hg : (p.asIdeal.primesOver (𝓞 d.extension)).ncard = g) :
    (∏' Q : {Q : HeightOneSpectrum (𝓞 d.extension) // Q.asIdeal.LiesOver p.asIdeal},
      (1 - (Ideal.absNorm Q.val.asIdeal : ℂ) ^ (-s))⁻¹) =
      (1 - ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ n)⁻¹ ^ g := by
  letI := IdealEuler.finite_prime_liesOver (E := d.extension) p
  have hconst (R : {Q : HeightOneSpectrum (𝓞 d.extension) // Q.asIdeal.LiesOver p.asIdeal}) :
      (Ideal.absNorm R.1.asIdeal : ℂ) ^ (-s) =
        ((Ideal.absNorm p.asIdeal : ℂ) ^ (-s)) ^ n := by
    letI : Q.asIdeal.LiesOver p.asIdeal := hQ
    letI : R.1.asIdeal.LiesOver p.asIdeal := R.2
    have hr := Ideal.inertiaDeg_eq_of_isGaloisGroup p.asIdeal R.1.asIdeal Q.asIdeal
      (d.extension ≃ₐ[F] d.extension)
    rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal R.1.asIdeal, hr, hn]
    push_cast
    have hpow := Complex.cpow_mul_ofReal_nonneg
      (Nat.cast_nonneg (Ideal.absNorm p.asIdeal) : (0 : ℝ) ≤ _)
      (n : ℝ) (-s)
    rw [Real.rpow_natCast] at hpow
    push_cast at hpow
    rw [← hpow, Complex.cpow_nat_mul]
  simp_rw [hconst]
  letI := Fintype.ofFinite {Q : HeightOneSpectrum (𝓞 d.extension) // Q.asIdeal.LiesOver p.asIdeal}
  rw [tprod_fintype, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    fiber_card, hg]
private lemma unramified_cases {F : Type} [Field F] [NumberField F]
    {f : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F f}
    (d : QuadraticRayExtensionData η) (p : HeightOneSpectrum (𝓞 F))
    (hgood : p.asIdeal ⊔ f = ⊤)
    (Q : HeightOneSpectrum (𝓞 d.extension)) (hQ : Q.asIdeal.LiesOver p.asIdeal) :
    (η p.asIdeal = 1 ∧ Q.asIdeal.inertiaDeg (𝓞 F) = 1 ∧
      (p.asIdeal.primesOver (𝓞 d.extension)).ncard = 2) ∨
    (η p.asIdeal = -1 ∧ Q.asIdeal.inertiaDeg (𝓞 F) = 2 ∧
      (p.asIdeal.primesOver (𝓞 d.extension)).ncard = 1) := by
  letI : Q.asIdeal.LiesOver p.asIdeal := hQ
  have hunr := d.unramified p hgood Q.asIdeal Q.isPrime hQ
  letI := hunr
  have he := Ideal.ramificationIdx_eq_one Q.asIdeal (𝓞 F)
  have hefg := invs d p Q hQ
  rw [he, one_mul] at hefg
  have hord := ClassFieldTheory.orderOf_arithmeticFrobeniusAt_eq_inertiaDegree p Q hQ hunr
  have hχ := d.frobenius p hgood Q hQ
  have hs : (η p.asIdeal) ^ 2 = 1 := by
    rw [← hχ, ← Units.val_pow_eq_pow_val, d.character_square]
    rfl
  have hone : η p.asIdeal = 1 ↔ ClassFieldTheory.arithmeticFrobeniusAt (K := F) Q = 1 := by
    rw [← hχ]
    constructor
    · intro h
      apply d.character_injective
      rw [map_one]
      exact Units.ext h
    · intro h
      rw [h, map_one]
      rfl
  rcases sq_eq_one_iff.mp hs with h1 | hm
  · left
    have hi : Q.asIdeal.inertiaDeg (𝓞 F) = 1 := by
      rw [← hord, hone.mp h1, orderOf_one]
    rw [hi, mul_one] at hefg
    exact ⟨h1, hi, hefg⟩
  · right
    have hi : Q.asIdeal.inertiaDeg (𝓞 F) = 2 := by
      rw [← hord]
      apply orderOf_eq_prime
      · apply d.character_injective
        rw [map_pow, d.character_square, map_one]
      · intro h
        have hh := hone.mpr h
        rw [hm] at hh
        norm_num at hh
    rw [hi] at hefg
    exact ⟨hm, hi, by omega⟩
private lemma ramified_cases {F : Type} [Field F] [NumberField F]
    {f : Ideal (𝓞 F)} {η : DedekindZetaZeroFree.RayClassCharacter F f}
    (d : QuadraticRayExtensionData η) (p : HeightOneSpectrum (𝓞 F))
    (Q : HeightOneSpectrum (𝓞 d.extension)) (hQ : Q.asIdeal.LiesOver p.asIdeal)
    (hunr : ¬ Algebra.IsUnramifiedAt (𝓞 F) Q.asIdeal) :
    Q.asIdeal.inertiaDeg (𝓞 F) = 1 ∧
      (p.asIdeal.primesOver (𝓞 d.extension)).ncard = 1 := by
  letI : Q.asIdeal.LiesOver p.asIdeal := hQ
  have hefg := invs d p Q hQ
  have hepos := Q.asIdeal.ramificationIdx_pos (𝓞 F)
  have hfpos := Q.asIdeal.inertiaDeg_pos (𝓞 F)
  have he1 : Q.asIdeal.ramificationIdx (𝓞 F) ≠ 1 := by
    exact fun h => hunr (Ideal.ramificationIdx_eq_one_iff.mp h)
  have hgb : (p.asIdeal.primesOver (𝓞 d.extension)).ncard ≠ 0 := by
    intro h
    rw [h, zero_mul] at hefg
    omega
  have he2 : 2 ≤ Q.asIdeal.ramificationIdx (𝓞 F) := by omega
  have heupper : (p.asIdeal.primesOver (𝓞 d.extension)).ncard *
      (2 * Q.asIdeal.inertiaDeg (𝓞 F)) ≤ 2 := by
    calc _ ≤ (p.asIdeal.primesOver (𝓞 d.extension)).ncard *
        (Q.asIdeal.ramificationIdx (𝓞 F) * Q.asIdeal.inertiaDeg (𝓞 F)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he2)
      _ = 2 := hefg
  have hfupper : 2 * Q.asIdeal.inertiaDeg (𝓞 F) ≤ 2 := by
    calc _ ≤ (p.asIdeal.primesOver (𝓞 d.extension)).ncard *
        (2 * Q.asIdeal.inertiaDeg (𝓞 F)) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hgb)
      _ ≤ 2 := heupper
  have hi : Q.asIdeal.inertiaDeg (𝓞 F) = 1 := by omega
  rw [hi, mul_one] at heupper
  exact ⟨hi, by omega⟩

theorem quadratic_local_euler_factors
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f)
    (hq : ∀ I : Ideal (𝓞 F), η I ^ 3 = η I)
    (hn : ¬ η.IsPrincipal) (hp : η.IsPrimitive)
    (d : QuadraticRayExtensionData η)
    (p : HeightOneSpectrum (𝓞 F)) (s : ℂ) (hs : 1 < s.re) :
    (∏' Q : {Q : HeightOneSpectrum (𝓞 d.extension) //
        Q.asIdeal.LiesOver p.asIdeal},
      (1 - (Ideal.absNorm Q.val.asIdeal : ℂ) ^ (-s))⁻¹) =
      (1 - (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ *
        (1 - η p.asIdeal * (Ideal.absNorm p.asIdeal : ℂ) ^ (-s))⁻¹ := by
  classical
  let x : ℂ := (Ideal.absNorm p.asIdeal : ℂ) ^ (-s)
  by_cases hgood : p.asIdeal ⊔ f = ⊤
  · obtain ⟨Q⟩ : Nonempty (p.asIdeal.primesOver (𝓞 d.extension)) := inferInstance
    let Q' : HeightOneSpectrum (𝓞 d.extension) :=
      ⟨Q.1, Q.2.1, by
        letI : Q.1.LiesOver p.asIdeal := Q.2.2
        exact Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q.1⟩
    have hQ : Q'.asIdeal.LiesOver p.asIdeal := Q.2.2
    rcases unramified_cases d p hgood Q' hQ with ⟨hη, hi, hg⟩ | ⟨hη, hi, hg⟩
    · rw [constant_local d p Q' hQ s 1 2 hi hg, hη]
      change (1 - x ^ 1)⁻¹ ^ 2 = (1 - x)⁻¹ * (1 - 1 * x)⁻¹
      simp [pow_two]
    · rw [constant_local d p Q' hQ s 2 1 hi hg, hη]
      change (1 - x ^ 2)⁻¹ ^ 1 = (1 - x)⁻¹ * (1 - -1 * x)⁻¹
      rw [pow_one, neg_one_mul, sub_neg_eq_add, ← mul_inv_rev]
      congr 1
      ring
  · obtain ⟨Q, hQ, hunr⟩ :=
      (quadratic_primitive_ramification F hF f hf η hq hn hp d p).mp hgood
    have ⟨hi, hg⟩ := ramified_cases d p Q hQ hunr
    have hη : η p.asIdeal = 0 :=
      (η.eq_zero_iff' p.asIdeal).mpr (Or.inr hgood)
    rw [constant_local d p Q hQ s 1 1 hi hg, hη]
    change (1 - x ^ 1)⁻¹ ^ 1 = (1 - x)⁻¹ * (1 - 0 * x)⁻¹
    simp

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.SquarefreeGcdDecomposition
section






namespace DedekindZetaZeroFree.LargeSieve.SquarefreeGcd

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F]
variable {a b c d u v : Ideal (𝓞 F)}

private lemma bot_ne_top_ideal : (⊥ : Ideal (𝓞 F)) ≠ ⊤ := by
  intro hh
  have h1 : (1 : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := hh ▸ Submodule.mem_top
  rw [Ideal.mem_bot] at h1
  exact one_ne_zero h1

private lemma sup_eq_top_of_isRelPrime {x y : Ideal (𝓞 F)} (h : IsRelPrime x y) :
    x ⊔ y = ⊤ :=
  Ideal.isUnit_iff.mp (h (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right))

private lemma isRelPrime_of_sup_eq_top {x y : Ideal (𝓞 F)} (h : x ⊔ y = ⊤) :
    IsRelPrime x y := by
  intro z hzx hzy
  rw [Ideal.isUnit_iff]
  exact le_antisymm le_top
    (h ▸ sup_le (Ideal.dvd_iff_le.mp hzx) (Ideal.dvd_iff_le.mp hzy))

theorem ne_bot_of_squarefree (ha : Squarefree a) : a ≠ ⊥ := by
  intro h
  have hbot : (⊥ : Ideal (𝓞 F)) * ⊥ = ⊥ := Ideal.mul_eq_bot.mpr (Or.inl rfl)
  have hdvd : (⊥ : Ideal (𝓞 F)) * ⊥ ∣ a := by rw [hbot, h]
  have hunit : IsUnit (⊥ : Ideal (𝓞 F)) := ha (⊥ : Ideal (𝓞 F)) hdvd
  exact bot_ne_top_ideal ((Ideal.isUnit_iff (I := (⊥ : Ideal (𝓞 F)))).mp hunit)

theorem gcd_ne_bot (ha : Squarefree a) (hb : Squarefree b) : a ⊔ b ≠ ⊥ := by
  intro h
  exact ne_bot_of_squarefree ha (le_bot_iff.mp (h ▸ le_sup_left))

theorem squarefree_gcd (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a ⊔ b) :=
  ha.squarefree_of_dvd (Ideal.dvd_iff_le.mpr le_sup_left)

theorem existsUnique_strip (ha : Squarefree a) (hb : Squarefree b) :
    ∃! uv : Ideal (𝓞 F) × Ideal (𝓞 F),
      a = (a ⊔ b) * uv.1 ∧ b = (a ⊔ b) * uv.2 := by
  obtain ⟨u, hu⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : a ≤ a ⊔ b)
  obtain ⟨v, hv⟩ := Ideal.dvd_iff_le.mpr (le_sup_right : b ≤ a ⊔ b)
  refine ⟨(u, v), ⟨hu, hv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv'⟩
  have hne : a ⊔ b ≠ ⊥ := gcd_ne_bot ha hb
  exact Prod.ext (mul_left_cancel₀ hne (hu'.symm.trans hu))
    (mul_left_cancel₀ hne (hv'.symm.trans hv))

theorem strip_squarefree_and_coprime
    (ha : Squarefree a) (hb : Squarefree b)
    (had : a = (a ⊔ b) * u) (hbd : b = (a ⊔ b) * v) :
    Squarefree (a ⊔ b) ∧ Squarefree u ∧ Squarefree v ∧
      u ⊔ v = ⊤ ∧ (a ⊔ b) ⊔ u = ⊤ ∧ (a ⊔ b) ⊔ v = ⊤ := by
  have hua : u ∣ a := ⟨a ⊔ b, had.trans (mul_comm _ _)⟩
  have hvb : v ∣ b := ⟨a ⊔ b, hbd.trans (mul_comm _ _)⟩
  have hau : a ≤ u := had.le.trans (by
    calc (a ⊔ b) * u ≤ ⊤ * u := Submodule.smul_mono le_top le_rfl
      _ = u := Ideal.top_mul u)
  have hbv : b ≤ v := hbd.le.trans (by
    calc (a ⊔ b) * v ≤ ⊤ * v := Submodule.smul_mono le_top le_rfl
      _ = v := Ideal.top_mul v)
  refine ⟨squarefree_gcd ha hb, ha.squarefree_of_dvd hua, hb.squarefree_of_dvd hvb, ?_, ?_, ?_⟩
  · refine sup_eq_top_of_isRelPrime fun e heu hev => ?_
    have h1 : u ≤ e := Ideal.dvd_iff_le.mp heu
    have h2 : v ≤ e := Ideal.dvd_iff_le.mp hev
    have hd : a ⊔ b ≤ e := sup_le (hau.trans h1) (hbv.trans h2)
    exact ha e (Ideal.dvd_iff_le.mpr (had.le.trans (Submodule.smul_mono hd h1)))
  · refine sup_eq_top_of_isRelPrime fun e hed heu => ?_
    have h1 : u ≤ e := Ideal.dvd_iff_le.mp heu
    have h2 : a ⊔ b ≤ e := Ideal.dvd_iff_le.mp hed
    exact ha e (Ideal.dvd_iff_le.mpr (had.le.trans (Submodule.smul_mono h2 h1)))
  · refine sup_eq_top_of_isRelPrime fun e hed hev => ?_
    have h1 : v ≤ e := Ideal.dvd_iff_le.mp hev
    have h2 : a ⊔ b ≤ e := Ideal.dvd_iff_le.mp hed
    exact hb e (Ideal.dvd_iff_le.mpr (hbd.le.trans (Submodule.smul_mono h2 h1)))

theorem strip_coprime_aux
    (ha : Squarefree a) (hb : Squarefree b)
    (had : a = (a ⊔ b) * u) (hbd : b = (a ⊔ b) * v)
    (hac : a ⊔ c = ⊤) (hbc : b ⊔ c = ⊤) :
    (a ⊔ b) ⊔ c = ⊤ ∧ u ⊔ c = ⊤ ∧ v ⊔ c = ⊤ := by
  have hrel_ac : IsRelPrime a c := isRelPrime_of_sup_eq_top hac
  have hrel_bc : IsRelPrime b c := isRelPrime_of_sup_eq_top hbc
  have hua : u ∣ a := ⟨a ⊔ b, had.trans (mul_comm _ _)⟩
  have hvb : v ∣ b := ⟨a ⊔ b, hbd.trans (mul_comm _ _)⟩
  refine ⟨?_, ?_, ?_⟩
  · exact sup_eq_top_of_isRelPrime
      (fun e hed hec => hrel_ac (hed.trans (Ideal.dvd_iff_le.mpr le_sup_left)) hec)
  · exact sup_eq_top_of_isRelPrime (fun e heu hec => hrel_ac (heu.trans hua) hec)
  · exact sup_eq_top_of_isRelPrime (fun e hev hec => hrel_bc (hev.trans hvb) hec)

end DedekindZetaZeroFree.LargeSieve.SquarefreeGcd

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ExceptionalSquarefreeDecomposition
section







namespace DedekindZetaZeroFree.LargeSieve.Sieve

open scoped NumberField Classical

noncomputable def exceptionalDivisors (F : Type) [Field F] [NumberField F]
    (c q : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) :=
  (DedekindZetaZeroFree.LargeSieve.idealDivisors (UniqueFactorizationMonoid.radical q)).filter
    (fun t => t ⊔ c = ⊤)

variable {F : Type} [Field F] [NumberField F]
variable {c q b t u : Ideal (𝓞 F)}

private theorem isRelPrime_iff_sup_eq_top {I J : Ideal (𝓞 F)} :
    IsRelPrime I J ↔ I ⊔ J = ⊤ := by
  rw [← gcd_isUnit_iff_isRelPrime, Ideal.gcd_eq_sup, Ideal.isUnit_iff]

private theorem prime_dvd_radical_iff (hq : q ≠ ⊥) {d : Ideal (𝓞 F)} (hd : Prime d) :
    d ∣ UniqueFactorizationMonoid.radical q ↔ d ∣ q :=
  UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hd.irreducible hq

theorem exceptional_radical_ne_bot (hq : q ≠ ⊥) :
    UniqueFactorizationMonoid.radical q ≠ ⊥ :=
  UniqueFactorizationMonoid.radical_ne_zero

theorem exceptional_radical_squarefree (hq : q ≠ ⊥) :
    Squarefree (UniqueFactorizationMonoid.radical q) :=
  UniqueFactorizationMonoid.squarefree_radical

theorem exceptional_radical_dvd (hq : q ≠ ⊥) :
    UniqueFactorizationMonoid.radical q ∣ q :=
  UniqueFactorizationMonoid.radical_dvd_self

theorem sup_exceptional_radical_eq_top_iff (hq : q ≠ ⊥) (u : Ideal (𝓞 F)) :
    u ⊔ UniqueFactorizationMonoid.radical q = ⊤ ↔ u ⊔ q = ⊤ := by
  rw [← isRelPrime_iff_sup_eq_top, ← isRelPrime_iff_sup_eq_top]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hq
    rcases eq_or_ne n 0 with rfl | hn0
    · exact (isUnit_of_dvd_one hn).isRelPrime_right
    · exact IsRelPrime.of_dvd_right
        ((IsRelPrime.pow_right_iff (Nat.pos_of_ne_zero hn0)).mpr h) hn
  · intro h
    exact IsRelPrime.of_dvd_right h UniqueFactorizationMonoid.radical_dvd_self

theorem mem_exceptionalDivisors (hq : q ≠ ⊥) :
    t ∈ exceptionalDivisors F c q ↔
      t ∣ UniqueFactorizationMonoid.radical q ∧ t ⊔ c = ⊤ := by
  simp only [exceptionalDivisors, Finset.mem_filter,
    DedekindZetaZeroFree.LargeSieve.mem_idealDivisors (exceptional_radical_ne_bot hq)]

theorem exceptionalDivisors_properties (hq : q ≠ ⊥)
    (ht : t ∈ exceptionalDivisors F c q) :
    t ≠ ⊥ ∧ Squarefree t ∧ t ∣ q ∧ t ⊔ c = ⊤ ∧
      1 ≤ (Ideal.absNorm t : ℝ) := by
  obtain ⟨hdiv, hc⟩ := (mem_exceptionalDivisors hq).mp ht
  have htmem : t ∈ DedekindZetaZeroFree.LargeSieve.idealDivisors (UniqueFactorizationMonoid.radical q) :=
    (Finset.mem_filter.mp ht).1
  have htne : t ≠ ⊥ := DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors htmem
  refine ⟨htne, (exceptional_radical_squarefree hq).squarefree_of_dvd hdiv,
    hdiv.trans (exceptional_radical_dvd hq), hc, ?_⟩
  have h0 : Ideal.absNorm t ≠ 0 := fun h => htne (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : (1 : ℕ) ≤ Ideal.absNorm t := Nat.one_le_iff_ne_zero.mpr h0
  exact_mod_cast h1

theorem exceptional_decomposition_fixedPart (hq : q ≠ ⊥) (hcq : c ∣ q)
    (ht : t ∈ exceptionalDivisors F c q) (hu : Squarefree u)
    (huq : u ⊔ q = ⊤) (hbt : b = t * u) :
    t = b ⊔ UniqueFactorizationMonoid.radical q := by
  obtain ⟨htR, htc⟩ := (mem_exceptionalDivisors hq).mp ht
  have hrel : IsRelPrime u (UniqueFactorizationMonoid.radical q) :=
    isRelPrime_iff_sup_eq_top.mpr ((sup_exceptional_radical_eq_top_iff hq u).mpr huq)
  obtain ⟨R', hR'⟩ := htR
  have hR'dvd : R' ∣ UniqueFactorizationMonoid.radical q := ⟨t, by rw [hR', mul_comm]⟩
  have hsup : u ⊔ R' = ⊤ := isRelPrime_iff_sup_eq_top.mp (hrel.of_dvd_right hR'dvd)
  calc t = t * ⊤ := (Ideal.mul_top t).symm
    _ = t * (u ⊔ R') := by rw [hsup]
    _ = t * u ⊔ t * R' := Ideal.mul_sup t u R'
    _ = b ⊔ UniqueFactorizationMonoid.radical q := by rw [← hbt, hR']

theorem existsUnique_exceptional_decomposition (hq : q ≠ ⊥) (hcq : c ∣ q)
    (hb : Squarefree b) (hbc : b ⊔ c = ⊤) :
    ∃! tu : Ideal (𝓞 F) × Ideal (𝓞 F),
      tu.1 ∈ exceptionalDivisors F c q ∧ Squarefree tu.2 ∧
        tu.2 ⊔ q = ⊤ ∧ b = tu.1 * tu.2 := by
  set t₀ : Ideal (𝓞 F) := b ⊔ UniqueFactorizationMonoid.radical q with ht₀
  have ht0_dvd_b : t₀ ∣ b := Ideal.dvd_iff_le.mpr le_sup_left
  have ht0_dvd_R : t₀ ∣ UniqueFactorizationMonoid.radical q :=
    Ideal.dvd_iff_le.mpr le_sup_right
  have hrel_bc : IsRelPrime b c := isRelPrime_iff_sup_eq_top.mpr hbc
  have ht0_mem : t₀ ∈ exceptionalDivisors F c q := by
    rw [mem_exceptionalDivisors hq]
    refine ⟨ht0_dvd_R, ?_⟩
    refine isRelPrime_iff_sup_eq_top.mp ?_
    intro d hdt0 hdc
    exact hrel_bc (hdt0.trans ht0_dvd_b) hdc
  obtain ⟨u₀, hu₀⟩ := ht0_dvd_b
  have hsq_u₀ : Squarefree u₀ := (hu₀ ▸ hb).of_mul_right
  have hu₀ne : u₀ ≠ ⊥ := DedekindZetaZeroFree.LargeSieve.SquarefreeGcd.ne_bot_of_squarefree hsq_u₀
  have hrel_t0u₀ : IsRelPrime t₀ u₀ := IsRelPrime.of_squarefree_mul (hu₀ ▸ hb)
  have hu₀q : u₀ ⊔ q = ⊤ := by
    rw [← isRelPrime_iff_sup_eq_top]
    refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hu₀ne).mpr ?_
    intro d hdu₀ hdq hd
    have hdR : d ∣ UniqueFactorizationMonoid.radical q :=
      (prime_dvd_radical_iff hq hd).mpr hdq
    have hdb : d ∣ b := by rw [hu₀]; exact dvd_mul_of_dvd_right hdu₀ _
    have hdt0 : d ∣ t₀ :=
      Ideal.dvd_iff_le.mpr (sup_le (Ideal.dvd_iff_le.mp hdb) (Ideal.dvd_iff_le.mp hdR))
    exact hd.not_isUnit (hrel_t0u₀ hdt0 hdu₀)
  refine ⟨(t₀, u₀), ⟨ht0_mem, hsq_u₀, hu₀q, hu₀⟩, ?_⟩
  rintro ⟨t', u'⟩ ⟨ht', hu', huq', hbt'⟩
  have hteq : t' = t₀ :=
    exceptional_decomposition_fixedPart hq hcq ht' hu' huq' hbt'
  have ht0ne : t₀ ≠ ⊥ := DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors (Finset.mem_filter.mp ht0_mem).1
  have hbt'' : b = t' * u' := hbt'
  have hu_eq : u' = u₀ := by
    have h1 : t₀ * u' = b := by
      conv_rhs => rw [hbt'']
      rw [hteq]
    have h2 : t₀ * u₀ = b := hu₀.symm
    exact mul_left_cancel₀ ht0ne (h1.trans h2.symm)
  exact Prod.ext hteq hu_eq

theorem exceptional_decomposition_converse (hq : q ≠ ⊥) (hcq : c ∣ q)
    (ht : t ∈ exceptionalDivisors F c q) (hu : Squarefree u)
    (huq : u ⊔ q = ⊤) :
    Squarefree (t * u) ∧ (t * u) ⊔ c = ⊤ := by
  obtain ⟨htR, htc⟩ := (mem_exceptionalDivisors hq).mp ht
  have htne : t ≠ ⊥ := DedekindZetaZeroFree.LargeSieve.ne_bot_of_mem_idealDivisors (Finset.mem_filter.mp ht).1
  have hrel_uq : IsRelPrime u q := isRelPrime_iff_sup_eq_top.mpr huq
  have hrel_uc : IsRelPrime u c := fun d hdu hdc => hrel_uq hdu (hdc.trans hcq)
  have hrel_tu : IsRelPrime t u := by
    refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (a := t) htne).mpr ?_
    intro d hdt hdu hd
    have hdq : d ∣ q :=
      (prime_dvd_radical_iff hq hd).mp (hdt.trans htR)
    exact hd.not_isUnit (hrel_uq hdu hdq)
  have hrel_tuc : IsRelPrime (t * u) c :=
    (isRelPrime_iff_sup_eq_top.mpr htc).mul_left hrel_uc
  refine ⟨?_, isRelPrime_iff_sup_eq_top.mp hrel_tuc⟩
  rw [squarefree_mul_iff]
  exact ⟨hrel_tu, (exceptional_radical_squarefree hq).squarefree_of_dvd htR, hu⟩

end DedekindZetaZeroFree.LargeSieve.Sieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.GcdPairCharacterIdentities
section









namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

private theorem coprime_mul_iff (I J K : Ideal (𝓞 F)) :
    I ⊔ J * K = ⊤ ↔ I ⊔ J = ⊤ ∧ I ⊔ K = ⊤ := by
  simp only [← Ideal.isCoprime_iff_sup_eq, IsCoprime.mul_right_iff]

private theorem coprime_of_dvd {I J K : Ideal (𝓞 F)}
    (h : I ⊔ J = ⊤) (hd : K ∣ J) : I ⊔ K = ⊤ := by
  apply top_unique
  rw [← h]
  exact sup_le_sup_left (Ideal.dvd_iff_le.mp hd) I

theorem rawGcdPairTransport
    (hc : c ≠ ⊥) (Q : QuadraticHeckeFamily F c)
    {a b u v : Ideal (𝓞 F)}
    (ha : Squarefree a) (hb : Squarefree b)
    (hac : a ⊔ c = ⊤) (hbc : b ⊔ c = ⊤)
    (hclass : Q.cls a = Q.cls b)
    (hau : a = (a ⊔ b) * u) (hbv : b = (a ⊔ b) * v) :
    let R := c * a * b * Q.cond a * Q.cond b * Q.cond u * Q.cond v
    R ≠ ⊥ ∧
      (∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ R = ⊤ →
        (Q.χ a) n * (Q.χ b) n = (Q.χ u) n * (Q.χ v) n) ∧
      (∃ ψ : RayClassCharacter F (u * v), ψ.IsPrimitive ∧
        ∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ R = ⊤ →
          ψ n = (Q.χ a) n * (Q.χ b) n) ∧
      u * v ∣ Q.cond a * Q.cond b ∧
      Q.cond a ∣ u * v * Q.cond b := by
  letI : Group Q.G := Q.instGroup
  obtain ⟨hd, hu, hv, huv, hdu, hdv⟩ :=
    SquarefreeGcd.strip_squarefree_and_coprime ha hb hau hbv
  obtain ⟨hdc, huc, hvc⟩ :=
    SquarefreeGcd.strip_coprime_aux ha hb hau hbv hac hbc
  have huvclass : Q.cls u = Q.cls v := by
    have hA := congrArg Q.cls hau
    have hB := congrArg Q.cls hbv
    rw [Q.cls_mul _ _ hdc huc] at hA
    rw [Q.cls_mul _ _ hdc hvc] at hB
    rw [hA, hB] at hclass
    exact mul_left_cancel hclass
  have ha0 := SquarefreeGcd.ne_bot_of_squarefree ha
  have hb0 := SquarefreeGcd.ne_bot_of_squarefree hb
  have hu0 := SquarefreeGcd.ne_bot_of_squarefree hu
  have hv0 := SquarefreeGcd.ne_bot_of_squarefree hv
  have hca := (Q.primitive a ha hac).1
  have hcb := (Q.primitive b hb hbc).1
  have hcu := (Q.primitive u hu huc).1
  have hcv := (Q.primitive v hv hvc).1
  let R := c * a * b * Q.cond a * Q.cond b * Q.cond u * Q.cond v
  have hR0 : R ≠ ⊥ := by
    dsimp [R]
    simpa only [Ideal.mul_eq_bot, not_or] using
      ⟨⟨⟨⟨⟨⟨hc, ha0⟩, hb0⟩, hca⟩, hcb⟩, hcu⟩, hcv⟩
  have parts (n : Ideal (𝓞 F)) (hn : n ⊔ R = ⊤) :
      n ⊔ c = ⊤ ∧ n ⊔ a = ⊤ ∧ n ⊔ b = ⊤ ∧
      n ⊔ Q.cond a = ⊤ ∧ n ⊔ Q.cond b = ⊤ ∧
      n ⊔ Q.cond u = ⊤ ∧ n ⊔ Q.cond v = ⊤ := by
    dsimp [R] at hn
    simp only [coprime_mul_iff] at hn
    tauto
  have hu_dvd : u ∣ a := by rw [hau]; exact dvd_mul_left u (a ⊔ b)
  have hv_dvd : v ∣ b := by rw [hbv]; exact dvd_mul_left v (a ⊔ b)
  have prime_eq (p : Ideal (𝓞 F)) (hp : Prime p) (hpR : p ⊔ R = ⊤) :
      (Q.χ a) p * (Q.χ b) p = (Q.χ u) p * (Q.χ v) p := by
    obtain ⟨hpc, hpa, hpb, hpca, hpcb, hpcu, hpcv⟩ := parts p hpR
    have hpu := coprime_of_dvd hpa hu_dvd
    have hpv := coprime_of_dvd hpb hv_dvd
    have rap := Q.reciprocity a p ha hac hp.squarefree hpc (by simpa [sup_comm] using hpa)
    have rbp := Q.reciprocity b p hb hbc hp.squarefree hpc (by simpa [sup_comm] using hpb)
    have rup := Q.reciprocity u p hu huc hp.squarefree hpc (by simpa [sup_comm] using hpu)
    have rvp := Q.reciprocity v p hv hvc hp.squarefree hpc (by simpa [sup_comm] using hpv)
    have hap0 : (Q.χ a) p ≠ 0 := by
      exact fun hz => ((Q.χ a).eq_zero_iff' p).mp hz |>.elim hp.ne_zero
        (fun h => h hpca)
    have hpd0 : (Q.χ p) (a ⊔ b) ≠ 0 := by
      intro hz
      apply hap0
      rw [rap, hau, (Q.χ p).map_mul', hz, zero_mul, zero_mul]
    have hpdsq : ((Q.χ p) (a ⊔ b)) ^ 2 = 1 := by
      have hcube := Q.quadratic p (a ⊔ b) hp.squarefree hpc
      apply mul_left_cancel₀ hpd0
      calc
        (Q.χ p) (a ⊔ b) * ((Q.χ p) (a ⊔ b)) ^ 2 =
            ((Q.χ p) (a ⊔ b)) ^ 3 := by ring
        _ = (Q.χ p) (a ⊔ b) := hcube
        _ = (Q.χ p) (a ⊔ b) * 1 := by ring
    calc
      (Q.χ a) p * (Q.χ b) p =
          ((Q.χ p) (a ⊔ b)) ^ 2 * ((Q.χ p) u * (Q.χ p) v) *
            (Q.C (Q.cls a) (Q.cls p)) ^ 2 := by
        have hA : (Q.χ p) a = (Q.χ p) (a ⊔ b) * (Q.χ p) u := by
          calc (Q.χ p) a = (Q.χ p) ((a ⊔ b) * u) := congrArg (Q.χ p) hau
               _ = _ := (Q.χ p).map_mul' _ _
        have hB : (Q.χ p) b = (Q.χ p) (a ⊔ b) * (Q.χ p) v := by
          calc (Q.χ p) b = (Q.χ p) ((a ⊔ b) * v) := congrArg (Q.χ p) hbv
               _ = _ := (Q.χ p).map_mul' _ _
        rw [rap, rbp, ← hclass, hA, hB]
        ring
      _ = (Q.χ p) u * (Q.χ p) v := by rw [hpdsq, Q.C_sq]; ring
      _ = (Q.χ u) p * (Q.χ v) p := by
        rw [rup, rvp, ← huvclass]
        calc
          (Q.χ p) u * (Q.χ p) v =
              ((Q.χ p) u * (Q.χ p) v) * (Q.C (Q.cls u) (Q.cls p)) ^ 2 := by
                rw [Q.C_sq]; ring
          _ = _ := by ring
  have pair_eq : ∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ R = ⊤ →
      (Q.χ a) n * (Q.χ b) n = (Q.χ u) n * (Q.χ v) n := by
    intro n
    induction n using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro hn; exact (hn rfl).elim
    | h₂ n hn =>
        have hn' : n = ⊤ := Ideal.isUnit_iff.mp hn
        subst n
        simp only [(Q.χ a).map_top', (Q.χ b).map_top', (Q.χ u).map_top', (Q.χ v).map_top']
        intro _ _; trivial
    | h₃ n p hn hp ih =>
        intro _ hnp
        obtain ⟨hpR, hnR⟩ := (Ideal.isCoprime_iff_sup_eq.mp
          ((IsCoprime.mul_left_iff.mp (Ideal.isCoprime_iff_sup_eq.mpr hnp)).1)),
          (Ideal.isCoprime_iff_sup_eq.mp
          ((IsCoprime.mul_left_iff.mp (Ideal.isCoprime_iff_sup_eq.mpr hnp)).2))
        rw [(Q.χ a).map_mul', (Q.χ b).map_mul', (Q.χ u).map_mul', (Q.χ v).map_mul']
        calc
          ((Q.χ a) p * (Q.χ a) n) * ((Q.χ b) p * (Q.χ b) n) =
              ((Q.χ a) p * (Q.χ b) p) * ((Q.χ a) n * (Q.χ b) n) := by ring
          _ = ((Q.χ u) p * (Q.χ v) p) * ((Q.χ u) n * (Q.χ v) n) := by
            rw [prime_eq p hp hpR, ih hn hnR]
          _ = _ := by ring
  obtain ⟨ψ, hψ, hψagree⟩ := Q.product_primitive u v hu huc hv hvc huv huvclass
  have ψeq : ∀ n : Ideal (𝓞 F), n ≠ ⊥ → n ⊔ R = ⊤ →
      ψ n = (Q.χ a) n * (Q.χ b) n := by
    intro n hn hnR
    obtain ⟨_, _, _, _, _, hnu, hnv⟩ := parts n hnR
    rw [hψagree n (by rw [coprime_mul_iff]; exact ⟨hnu, hnv⟩),
      quadraticFamily_conj Q hv hvc]
    exact (pair_eq n hn hnR).symm
  have huv0 : u * v ≠ ⊥ := fun h => (Ideal.mul_eq_bot.mp h).elim hu0 hv0
  have div₁ : u * v ∣ Q.cond a * Q.cond b := by
    apply RayComparison.primitive_product_conductor_dvd huv0 hca hcb hR0 ψ (Q.χ a) (Q.χ b) hψ
    intro n hn hnmod
    apply ψeq n hn
    exact coprime_of_dvd hnmod (dvd_mul_left R _)
  have div₂ : Q.cond a ∣ u * v * Q.cond b := by
    apply RayComparison.primitive_product_conductor_dvd hca huv0 hcb hR0
      (Q.χ a) ψ (Q.χ b) (Q.primitive a ha hac).2
    intro n hn hnmod
    have hnR : n ⊔ R = ⊤ := coprime_of_dvd hnmod (dvd_mul_left R _)
    have hncb := (parts n hnR).2.2.2.2.1
    rw [ψeq n hn hnR]
    have hs := quadraticFamily_value_sq_eq_one Q hb hbc n hn hncb
    calc
      (Q.χ a) n = (Q.χ a) n * ((Q.χ b) n) ^ 2 := by rw [hs]; ring
      _ = _ := by ring
  exact ⟨hR0, pair_eq, ⟨ψ, hψ, ψeq⟩, div₁, div₂⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.QuadraticFamilies.UniformConductorControl
section






namespace DedekindZetaZeroFree.LargeSieve

open scoped NumberField Classical
open DedekindZetaZeroFree

private theorem mul_dvd_of_sup_eq_top {R : Type*} [CommRing R] [IsDedekindDomain R]
    {d u m : Ideal R} (h : d ⊔ u = ⊤) (hd : d ∣ m) (hu : u ∣ m) : d * u ∣ m := by
  rw [Ideal.dvd_iff_le]
  rw [Ideal.mul_eq_inf_of_coprime h]
  exact le_inf (Ideal.le_of_dvd hd) (Ideal.le_of_dvd hu)

private theorem dvd_of_dvd_mul_of_sup_eq_top {R : Type*} [CommRing R] [IsDedekindDomain R]
    {a q m : Ideal R} (h : a ⊔ q = ⊤) (hm : a ∣ m * q) : a ∣ m := by
  rw [Ideal.dvd_iff_le] at hm ⊢
  calc m = m * ⊤ := by rw [Ideal.mul_top]
    _ = m * (a ⊔ q) := by rw [h]
    _ = m * a ⊔ m * q := Ideal.mul_sup m a q
    _ ≤ a := sup_le (Ideal.mul_le_right (I := m) (J := a)) hm

private theorem dvd_or_dvd_of_isPrime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {p m q : Ideal R} (hp : p.IsPrime) (h : p ∣ m * q) : p ∣ m ∨ p ∣ q := by
  by_cases hpm : p ∣ m
  · exact Or.inl hpm
  · right
    rw [Ideal.dvd_iff_le] at h ⊢
    have hnot : ¬ (m ≤ p) := fun hle => hpm (Ideal.dvd_iff_le.mpr hle)
    obtain ⟨x, hxm, hxp⟩ : ∃ x, x ∈ m ∧ x ∉ p := by
      by_contra hc
      push Not at hc
      exact hnot fun x hx => hc x hx
    intro y hy
    exact (hp.mem_or_mem (h (Ideal.mul_mem_mul hxm hy))).resolve_left hxp

variable {F : Type} [Field F] [NumberField F]
variable {c : Ideal (𝓞 F)}

theorem allIndexConductorControl
    (hc : c ≠ ⊥) (Q : QuadraticHeckeFamily F c) :
    ∃ q : Ideal (𝓞 F), q ≠ ⊥ ∧ c ∣ q ∧
      (∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ c = ⊤ →
        Q.cond a ∣ a * q ∧ a ∣ Q.cond a * q) ∧
      (∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ →
        a ∣ Q.cond a) ∧
      (∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ c = ⊤ →
        ∀ p : Ideal (𝓞 F), p.IsPrime → p ∣ a → ¬ p ∣ q →
          p ∣ Q.cond a) := by
  classical
  haveI : Finite Q.G := Q.instFinite
  haveI : Fintype Q.G := Fintype.ofFinite Q.G

  let P : Q.G → Prop := fun g =>
    ∃ a : Ideal (𝓞 F), Squarefree a ∧ a ⊔ c = ⊤ ∧ Q.cls a = g

  let fac : Q.G → Ideal (𝓞 F) := fun g =>
    if h : P g then (Classical.choose h) * Q.cond (Classical.choose h) else ⊤
  let q : Ideal (𝓞 F) := c * ∏ g : Q.G, fac g
  have hq_eq : q = c * ∏ g : Q.G, fac g := rfl

  have hfac_ne : ∀ g : Q.G, fac g ≠ ⊥ := by
    intro g
    by_cases h : P g
    · obtain ⟨hsq, hcop, -⟩ := Classical.choose_spec h
      have hfac : fac g = (Classical.choose h) * Q.cond (Classical.choose h) := dif_pos h
      rw [hfac]
      intro hcon
      rw [Ideal.mul_eq_bot] at hcon
      exact hcon.elim (SquarefreeGcd.ne_bot_of_squarefree hsq) (Q.primitive _ hsq hcop).1
    · have hfac : fac g = ⊤ := dif_neg h
      rw [hfac]
      exact top_ne_bot
  have hprod_ne : ∀ s : Finset Q.G, (∏ g ∈ s, fac g) ≠ ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        intro hcon
        rw [Ideal.mul_eq_bot] at hcon
        exact hcon.elim (hfac_ne a) ih
  have hq_ne : q ≠ ⊥ := by
    rw [hq_eq]
    intro hcon
    rw [Ideal.mul_eq_bot] at hcon
    exact hcon.elim hc (hprod_ne Finset.univ)
  have hc_dvd_q : c ∣ q := by
    rw [hq_eq]
    exact dvd_mul_right c _

  have hpart1 : ∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ c = ⊤ →
      Q.cond a ∣ a * q ∧ a ∣ Q.cond a * q := by
    intro a ha hac
    have hmem : P (Q.cls a) := ⟨a, ha, hac, rfl⟩
    obtain ⟨hsq, hcop, hcls⟩ := Classical.choose_spec hmem
    let r : Ideal (𝓞 F) := Classical.choose hmem
    have hrsq : Squarefree r := hsq
    have hrc : r ⊔ c = ⊤ := hcop
    have hclass : Q.cls a = Q.cls r := hcls.symm

    obtain ⟨⟨u, v⟩, ⟨hau, hrv⟩, -⟩ := SquarefreeGcd.existsUnique_strip ha hrsq
    have htr := rawGcdPairTransport hc Q ha hrsq hac hrc hclass hau hrv
    obtain ⟨-, -, -, huv, hconda⟩ := htr

    have hfac_eq : fac (Q.cls a) = r * Q.cond r := dif_pos hmem
    have hfac_dvd : r * Q.cond r ∣ q := by
      have hmem' : fac (Q.cls a) ∣ ∏ g : Q.G, fac g :=
        Finset.dvd_prod_of_mem fac (Finset.mem_univ (Q.cls a))
      rw [hfac_eq] at hmem'
      rw [hq_eq]
      exact dvd_mul_of_dvd_right hmem' c
    have ht' : ∃ t, q = (r * Q.cond r) * t := hfac_dvd
    obtain ⟨t, ht⟩ := ht'
    have hr_dvd_q : r ∣ q :=
      dvd_trans (dvd_mul_right r (Q.cond r)) hfac_dvd
    have hcondr_dvd_q : Q.cond r ∣ q :=
      dvd_trans (dvd_mul_left (Q.cond r) r) hfac_dvd

    set d : Ideal (𝓞 F) := a ⊔ r with hd
    have hau' : a = d * u := hau
    have hrv' : r = d * v := hrv
    have hstrip := SquarefreeGcd.strip_squarefree_and_coprime ha hrsq hau hrv
    have hdu : d ⊔ u = ⊤ := hstrip.2.2.2.2.1
    refine ⟨?_, ?_⟩
    ·
      refine dvd_trans hconda ?_
      refine ⟨d * d * t, ?_⟩
      rw [ht, hau', hrv']
      ring
    ·
      have hd_dvd : d ∣ Q.cond a * q :=
        dvd_mul_of_dvd_right (dvd_trans (by rw [hrv']; exact dvd_mul_right d v) hr_dvd_q)
          (Q.cond a)
      have hu_dvd : u ∣ Q.cond a * q :=
        dvd_trans (dvd_trans (dvd_mul_right u v) huv) (mul_dvd_mul_left (Q.cond a) hcondr_dvd_q)
      have hdu_dvd : d * u ∣ Q.cond a * q := mul_dvd_of_sup_eq_top hdu hd_dvd hu_dvd
      rw [← hau'] at hdu_dvd
      exact hdu_dvd

  have hpart2 : ∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ q = ⊤ → a ∣ Q.cond a := by
    intro a ha haq
    have hac : a ⊔ c = ⊤ := by
      have hqc : q ≤ c := Ideal.le_of_dvd hc_dvd_q
      exact top_le_iff.mp (le_trans (le_of_eq haq.symm) (sup_le le_sup_left (hqc.trans le_sup_right)))
    exact dvd_of_dvd_mul_of_sup_eq_top haq (hpart1 a ha hac).2

  have hpart3 : ∀ a : Ideal (𝓞 F), Squarefree a → a ⊔ c = ⊤ →
      ∀ p : Ideal (𝓞 F), p.IsPrime → p ∣ a → ¬ p ∣ q → p ∣ Q.cond a := by
    intro a ha hac p hp hpa hpq
    exact (dvd_or_dvd_of_isPrime hp (dvd_trans hpa (hpart1 a ha hac).2)).resolve_right hpq
  exact ⟨q, hq_ne, hc_dvd_q, hpart1, hpart2, hpart3⟩

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.AngularAverageRegularityAndDecay
section






noncomputable section

open Classical MeasureTheory NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

def angularBox : Set (Angular K) :=
  Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)

private theorem compact_angularBox : IsCompact (angularBox K) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

private theorem cube_subset_box : angularCube K ⊆ angularBox K := by
  intro u hu i hi
  exact ⟨(hu i hi).1, (hu i hi).2.le⟩

private theorem measurable_cube : MeasurableSet (angularCube K) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

private theorem volume_cube : volume (angularCube K) = 1 := by
  simp [angularCube, Real.volume_pi_Ico]

private theorem continuous_slice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) : Continuous (mixedRadialTheta K I t) := by
  change Continuous ((fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
    (fun u : Angular K ↦ (t, u)))
  exact (continuousOn_mixedRadialTheta K I).comp_continuous
    (show Continuous (fun u : Angular K ↦ (t, u)) from
      continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)

theorem integrableOn_mixedRadialTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u ↦ mixedRadialTheta K I t u) (angularCube K) := by
  exact ((continuous_slice K I t ht).continuousOn.integrableOn_compact
    (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integrableOn_mixedRadialTheta_neg
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u ↦ mixedRadialTheta K I t (-u)) (angularCube K) := by
  exact (((continuous_slice K I t ht).comp continuous_neg).continuousOn.integrableOn_compact
    (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integral_one_angularCube :
    (∫ _u in angularCube K, (1 : ℂ)) = 1 := by
  simp [setIntegral_const, volume_cube K, Measure.real]

theorem mixedAngularAverage_sub_one
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedAngularAverage K I t - 1 =
      ∫ u in angularCube K, (mixedRadialTheta K I t u - 1) := by
  rw [integral_sub (integrableOn_mixedRadialTheta K I t ht)
    (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
  rfl

theorem mixedNegAngularAverage_sub_one
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedNegAngularAverage K I t - 1 =
      ∫ u in angularCube K, (mixedRadialTheta K I t (-u) - 1) := by
  rw [integral_sub (integrableOn_mixedRadialTheta_neg K I t ht)
    (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
  rfl

private theorem continuousOn_average
    (f : ℝ × Angular K → ℂ)
    (hf : ContinuousOn f (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ ∫ u in angularCube K, f (t, u)) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  change 0 < t at ht
  have hslice : ∀ x : ℝ, 0 < x → Continuous (fun u : Angular K ↦ f (x, u)) := by
    intro x hx
    change Continuous (f ∘ (fun u : Angular K ↦ (x, u)))
    exact hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨hx, Set.mem_univ _⟩)
  have hcp := (isCompact_Icc : IsCompact (Set.Icc (t / 2) (t + 1))).prod
    (compact_angularBox K)
  have hsub : Set.Icc (t / 2) (t + 1) ×ˢ angularBox K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    intro p hp
    exact ⟨lt_of_lt_of_le (by linarith) hp.1.1, Set.mem_univ _⟩
  obtain ⟨M, hM⟩ := hcp.bddAbove_image (hf.mono hsub).norm
  have hnb : Set.Ioo (t / 2) (t + 1) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt (fun x ↦ ∫ u in angularCube K, f (x, u)) t := by
    apply continuousAt_of_dominated (bound := fun _ ↦ M)
    · filter_upwards [hnb] with x hx
      exact (hslice x (by have := hx.1; linarith)).aestronglyMeasurable
    · filter_upwards [hnb] with x hx
      filter_upwards [ae_restrict_mem (measurable_cube K)] with u hu
      exact hM (Set.mem_image_of_mem _ ⟨⟨hx.1.le, hx.2.le⟩, cube_subset_box K hu⟩)
    · exact integrableOn_const (by simp [volume_cube K])
    · filter_upwards with u
      have hrad : ContinuousOn (fun x ↦ f (x, u)) (Set.Ioi (0 : ℝ)) := by
        change ContinuousOn (f ∘ (fun x : ℝ ↦ (x, u))) _
        exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx ↦ ⟨hx, Set.mem_univ _⟩)
      exact hrad.continuousAt (isOpen_Ioi.mem_nhds ht)
  exact hc.continuousWithinAt

theorem locallyIntegrableOn_mixedAngularAverage
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LocallyIntegrableOn (mixedAngularAverage K I) (Set.Ioi (0 : ℝ)) := by
  exact (continuousOn_average K _ (continuousOn_mixedRadialTheta K I)).locallyIntegrableOn
    measurableSet_Ioi

theorem locallyIntegrableOn_mixedNegAngularAverage
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LocallyIntegrableOn (mixedNegAngularAverage K I) (Set.Ioi (0 : ℝ)) := by
  have hf : ContinuousOn (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 (-p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    change ContinuousOn ((fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
      (fun p : ℝ × Angular K ↦ (p.1, -p.2))) _
    exact (continuousOn_mixedRadialTheta K I).comp
      (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun p hp ↦ ⟨hp.1, trivial⟩)
  exact (continuousOn_average K _ hf).locallyIntegrableOn measurableSet_Ioi

private theorem exp_rpow_isBigO (b p r : ℝ) (hb : 0 < b) (hp : 0 < p) :
    Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-b * t ^ p))
      (fun t : ℝ ↦ t ^ r) := by
  have h := ((isLittleO_exp_neg_mul_rpow_atTop hb (r / p)).comp_tendsto
    (tendsto_rpow_atTop hp)).isBigO
  apply h.congr' (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  change (t ^ p) ^ (r / p) = t ^ r
  rw [← Real.rpow_mul ht, mul_div_cancel₀ r hp.ne']

private theorem integral_centered_isBigO
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q : Angular K → Angular K)
    (hq : Continuous q) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
      (fun t : ℝ ↦ t ^ r) := by
  obtain ⟨B, b, hB, hb, htail⟩ := mixedRadialTheta_uniform_exponential_tail K I
    (q '' angularBox K) ((compact_angularBox K).image hq)
  have hbound : Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
      (fun t : ℝ ↦ Real.exp (-b * t ^ (2 / (Module.finrank ℚ K : ℝ)))) := by
    apply Asymptotics.IsBigO.of_bound B
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp [volume_cube K])
      (fun u hu ↦ htail t ht (q u) (Set.mem_image_of_mem q (cube_subset_box K hu)))
    simpa [Measure.real, volume_cube K, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  exact hbound.trans (exp_rpow_isBigO b _ r hb
    (div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))))

theorem mixedAngularAverage_isBigO_rpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ mixedAngularAverage K I t - 1)
      (fun t : ℝ ↦ t ^ r) := by
  apply (integral_centered_isBigO K I id continuous_id r).congr'
    _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact (mixedAngularAverage_sub_one K I t ht).symm

theorem mixedNegAngularAverage_isBigO_rpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ mixedNegAngularAverage K I t - 1)
      (fun t : ℝ ↦ t ^ r) := by
  apply (integral_centered_isBigO K I (fun u ↦ -u) continuous_neg r).congr'
    _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact (mixedNegAngularAverage_sub_one K I t ht).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.MixedThetaFunctionalEquationPair
section








noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

theorem mixedThetaPair_primal_integrable (K : Type) [Field K] [NumberField K] :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact (locallyIntegrableOn_mixedAngularAverage K
    (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).integrableOn_compact_subset
      hs hsc

theorem mixedThetaPair_dual_integrable (K : Type) [Field K] [NumberField K] :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), mixedNegAngularAverage K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact (locallyIntegrableOn_mixedNegAngularAverage K
    (traceDualIdealUnit K
      (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)))).integrableOn_compact_subset
        hs hsc

def mixedThetaPair (K : Type) [Field K] [NumberField K] : WeakFEPair ℂ where
  f := fun t ↦ (alpha K : ℂ) *
    ∑ C : ClassGroup (𝓞 K),
      mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t
  g := fun t ↦ (alpha K : ℂ) *
    ∑ C : ClassGroup (𝓞 K),
      mixedNegAngularAverage K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t
  k := 1
  ε := 1
  f₀ := (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  g₀ := (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  hk := by norm_num
  hε := by norm_num
  hf_int := mixedThetaPair_primal_integrable K
  hg_int := mixedThetaPair_dual_integrable K
  h_feq := by
    intro x hx
    simp only [Real.rpow_one, one_mul, smul_eq_mul]
    simp_rw [mixedAngularAverage_poisson K _ x hx]
    rw [← Finset.mul_sum]
    ring
  hf_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ mixedAngularAverage_isBigO_rpow K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) r)).const_mul_left
          (alpha K : ℂ)
    simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h
  hg_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ mixedNegAngularAverage_isBigO_rpow K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) r)).const_mul_left
            (alpha K : ℂ)
    simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h

@[simp] theorem mixedThetaPair_k (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).k = 1 := rfl

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.IdealClassThetaMellin
section








noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem exp_weight (s : ℂ) (x : ℝ) :
    (Real.exp x : ℂ) * (Real.exp x : ℂ) ^ (s - 1) = Complex.exp (s * x) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  ring
private theorem log_mellin (f : ℝ → ℂ) (s : ℂ) {c n : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hi : Integrable (fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a)))) :
    HasMellin f s ((n : ℂ) * (c : ℂ) ^ s *
      ∫ a : ℝ, Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a))) := by
  let h := fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a))
  let g := fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * f t
  have heq (x : ℝ) : Real.exp x • g (Real.exp x) =
      (c : ℂ) ^ s * h ((x - Real.log c) / n) := by
    have ha : n * ((x - Real.log c) / n) = x - Real.log c := by field_simp
    have ht : c * Real.exp (n * ((x - Real.log c) / n)) = Real.exp x := by
      rw [ha, Real.exp_sub, Real.exp_log hc]
      field_simp
    dsimp [g, h]
    rw [ht, ← mul_assoc, exp_weight,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
      ← Complex.ofReal_log hc.le, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
    <;> ring
  have hj : Integrable (fun x : ℝ ↦ h ((x - Real.log c) / n)) :=
    (hi.comp_div hn.ne').comp_sub_right (Real.log c)
  have hconv : MellinConvergent f s := by
    apply (integrable_comp_exp g).mp
    simpa only [heq] using hj.const_mul ((c : ℂ) ^ s)
  refine ⟨hconv, ?_⟩
  change (∫ t in Set.Ioi 0, g t) = _
  rw [← integral_comp_exp g]
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ ↦ h (x / n))]
  rw [Measure.integral_comp_div]
  simp only [abs_of_pos hn, Complex.real_smul]
  dsimp [h]
  ring
private theorem slab_coords (K : Type*) [Field K] [NumberField K]
    (a : ℝ) (u : Angular K) :
    unitSlabCoordinates (K := K) a u = angularLift K u + radialLift K a := by
  classical
  ext w
  by_cases hw : w = w₀ <;> simp [unitSlabCoordinates, unitRadialAngularEquiv,
    angularLift, radialLift, hw]

private theorem cov_pos (K : Type*) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) : 0 < mixedThetaCovolume K (FractionalIdeal.mk0 K J) := by
  unfold mixedThetaCovolume
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  have hJ := Ideal.absNorm_ne_zero_of_nonZeroDivisors J
  have hd : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  positivity

private theorem class_centered_mellin (K : Type) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ mixedAngularAverage K (FractionalIdeal.mk0 K J) t - 1) s
      ((Module.finrank ℚ K : ℂ) *
        (mixedThetaCovolume K (FractionalIdeal.mk0 K J) : ℂ) ^ s *
        ((2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
          ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
          fundamentalConeZeta K J s)) := by
  classical
  let I := FractionalIdeal.mk0 K J
  let n : ℝ := Module.finrank ℚ K
  let c := mixedThetaCovolume K I
  let F := fun y : realSpace K ↦ Complex.exp ((n : ℂ) * s * (y w₀ : ℂ)) *
    (fractionalShapeIdealTheta K I (NumberField.mixedEmbedding.fundamentalCone.expMapBasis y)
      (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) - 1)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hc : 0 < c := cov_pos K J
  have hi : IntegrableOn F (DedekindZetaZeroFree.Theta.unitFundamentalParamSet K) :=
    integrableOn_fractionalShapeIdealTheta_logMellin K J hs
  have hip : Integrable (fun p : ℝ × Angular K ↦ F (unitSlabCoordinates p.1 p.2))
      ((volume : Measure ℝ).prod ((volume : Measure (Angular K)).restrict (angularCube K))) := by
    have h := (integrableOn_radialSlab_iff F Set.univ).mp (by simpa using hi)
    unfold IntegrableOn at h
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  have hcoord (a : ℝ) (u : Angular K) :
      fractionalShapeIdealTheta K I
        (NumberField.mixedEmbedding.fundamentalCone.expMapBasis (unitSlabCoordinates a u))
        (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) =
        mixedRadialTheta K I (c * Real.exp (n * a)) u := by
    have ht : (Real.log (c * Real.exp (n * a)) - Real.log c) / n = a := by
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
      field_simp
      ring
    unfold mixedRadialTheta
    congr 1
    unfold mixedThetaShape
    change _ = NumberField.mixedEmbedding.fundamentalCone.expMapBasis
      (angularLift K u + radialLift K ((Real.log (c * Real.exp (n * a)) - Real.log c) / n))
    rw [ht, slab_coords]
  have hinner (a : ℝ) : (∫ u in angularCube K, F (unitSlabCoordinates a u)) =
      Complex.exp ((n : ℂ) * s * a) * (mixedAngularAverage K I (c * Real.exp (n * a)) - 1) := by
    have ht : 0 < c * Real.exp (n * a) := mul_pos hc (Real.exp_pos _)
    rw [mixedAngularAverage_sub_one K I _ ht, ← integral_const_mul]
    apply setIntegral_congr_fun (measurableSet_unitAngularParamSet (K := K))
    intro u hu
    dsimp [F]
    rw [unitSlabCoordinates_apply_w₀, hcoord]
  have havg := hip.integral_prod_left
  have hi' : Integrable (fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) *
      (mixedAngularAverage K I (c * Real.exp (n * a)) - 1)) := by
    simpa only [hinner] using havg
  have hm := log_mellin (fun t ↦ mixedAngularAverage K I t - 1) s hc hn hi'
  have hint := setIntegral_unitFundamentalParamSet_eq_radialAngular F hi
  change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) =
    ∫ a : ℝ, ∫ u in angularCube K, F (unitSlabCoordinates a u) at hint
  simp only [hinner] at hint
  rw [← hint] at hm
  have hcone := setIntegral_fractionalShapeIdealTheta_logMellin K J hs
  change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) = _ at hcone
  rw [hcone] at hm
  exact hm
private theorem cov_cpow (K : Type) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    (mixedThetaCovolume K (FractionalIdeal.mk0 K J) : ℂ) ^ s =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
        (((|discr K| : ℤ) : ℂ) ^ (s / 2)) := by
  have hN : 0 < (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  unfold mixedThetaCovolume
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  rw [Complex.ofReal_mul, Rat.cast_natCast]
  change (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) *
    (Real.sqrt |(discr K : ℝ)| : ℂ)) ^ s = _
  rw [Complex.mul_cpow_ofReal_nonneg hN.le (Real.sqrt_nonneg _)]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'),
    ← Complex.ofReal_log (Real.sqrt_nonneg _), Real.log_sqrt hD.le]
  have hd : ((|discr K| : ℤ) : ℂ) = Complex.ofReal |(discr K : ℝ)| := by norm_cast
  rw [hd, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
    ← Complex.ofReal_log hD.le]
  congr 1
  push_cast
  ring

private theorem normalized_calibration (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    (alpha K : ℂ) *
      ((Module.finrank ℚ K : ℂ) *
        (mixedThetaCovolume K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) : ℂ) ^ s *
        ((2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
          ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
          fundamentalConeZeta K (inverseClassIdealRepresentative K C) s)) =
        zetaGammaFactor K s * partialDedekindZeta K C s := by
  have hn : (Module.finrank ℚ K : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hr : (Units.regulator K : ℂ) ≠ 0 := by
    exact_mod_cast (Units.regulator_pos K).ne'
  have hw : (Units.torsionOrder K : ℂ) ≠ 0 := by
    exact_mod_cast Units.torsionOrder_ne_zero K
  rw [partialDedekindZeta_eq_normalized_fundamentalConeZeta K C hs,
    cov_cpow K _ s]
  unfold alpha zetaGammaFactor
  push_cast
  rw [← Nat.cast_add (R := ℤ), zpow_neg, zpow_natCast]
  field_simp [hn, hr, hw]
  <;> ring

theorem hasMellin_classTheta (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    HasMellin
      (fun t : ℝ ↦ (alpha K : ℂ) *
        (mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
      s (zetaGammaFactor K s * partialDedekindZeta K C s) := by
  have hm := class_centered_mellin K (inverseClassIdealRepresentative K C) hs
  have hscalar := hasMellin_const_smul hm.1 (alpha K : ℂ)
  change HasMellin _ s ((alpha K : ℂ) * _) at hscalar
  rw [hm.2, normalized_calibration K C hs] at hscalar
  exact hscalar

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaPairMellin
section







noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private lemma mixedThetaPair_f (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).f = fun t => (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K),
        mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t := rfl

private lemma mixedThetaPair_f0 (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).f₀ = (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ) := rfl

private lemma hasMellin_finset_sum {s : ℂ} {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℂ) (m : ι → ℂ)
    (h : ∀ i ∈ t, HasMellin (f i) s (m i)) :
    HasMellin (fun x => ∑ i ∈ t, f i x) s (∑ i ∈ t, m i) := by
  classical
  induction t using Finset.induction with
  | empty =>
      constructor
      · show MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (0 : ℂ)) (Set.Ioi 0)
        simpa using (MeasureTheory.integrableOn_zero
          (f := fun _ : ℝ => (0 : ℂ)) (s := Set.Ioi 0) (μ := volume))
      · simp [mellin]
  | insert a t ha ih =>
      have hfa := h a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, HasMellin (f i) s (m i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' := ih hft
      have hadd := hasMellin_add hfa.1 ih'.1
      rw [hfa.2, ih'.2] at hadd
      convert hadd using 2
      · exact Finset.sum_insert ha
      · exact Finset.sum_insert ha

theorem hasMellin_mixedThetaPair (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀)
      s (zetaGammaFactor K s * NumberField.dedekindZeta K s) := by

  have hfun : (fun t : ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀) =
      (fun t => ∑ C : ClassGroup (𝓞 K), (alpha K : ℂ) *
        (mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1)) := by
    rw [mixedThetaPair_f, mixedThetaPair_f0]
    funext t
    conv_rhs => rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hfun]

  have h := hasMellin_finset_sum (Finset.univ : Finset (ClassGroup (𝓞 K)))
    (fun C t => (alpha K : ℂ) *
      (mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
    (fun C => zetaGammaFactor K s * partialDedekindZeta K C s)
    (fun C _ => hasMellin_classTheta K C hs)

  rw [show (∑ C : ClassGroup (𝓞 K), zetaGammaFactor K s * partialDedekindZeta K C s)
      = zetaGammaFactor K s * NumberField.dedekindZeta K s by
    rw [← Finset.mul_sum, sum_partialDedekindZeta K hs]] at h
  exact h

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Inversion.MixedPairConstantTermSelfDuality
section








namespace DedekindZetaZeroFree.Hecke

theorem mixedThetaPair_selfdual (F : Type) [Field F] [NumberField F] :
    ∀ t : ℝ, 0 < t →
      (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f t =
        (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g t := by
  intro t ht
  change (_ : ℂ) * ∑ C : ClassGroup (NumberField.RingOfIntegers F),
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
        (FractionalIdeal.mk0 F
          (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C)) t =
    (_ : ℂ) * ∑ C : ClassGroup (NumberField.RingOfIntegers F),
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage F
        (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
          (FractionalIdeal.mk0 F
            (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C))) t
  congr 1
  symm
  calc
    _ = ∑ C : ClassGroup (NumberField.RingOfIntegers F),
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
          (FractionalIdeal.mk0 F
            (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F
              (principalTraceDualClassEquiv F C))) t := by
      apply Finset.sum_congr rfl
      intro C _
      rw [mixedNegAngularAverage_eq_mixedAngularAverage F _ t ht]
      exact mixedAngularAverage_class_invariant F _ _
        (mk_traceDual_inverseClassIdealRepresentative F C) t ht
    _ = _ := (principalTraceDualClassEquiv F).sum_comp
      (fun C ↦ DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
        (FractionalIdeal.mk0 F
          (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C)) t)

@[simp] theorem mixedThetaPair_k (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).k = 1 := rfl

@[simp] theorem mixedThetaPair_ε (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).ε = 1 := rfl

@[simp] theorem mixedThetaPair_f₀_eq_g₀ (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f₀ =
      (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g₀ := rfl

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.MixedPairExponentialTails
section






noncomputable section
open Classical MeasureTheory NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

open DedekindZetaZeroFree.AbelianQuotient.Theta

theorem mixedThetaPair_tailExponent_pos (F : Type) [Field F] [NumberField F] :
    0 < 2 / (Module.finrank ℚ F : ℝ) := by
  exact div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := F)))

private theorem centered_integral_tail (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (q : Angular F → Angular F)
    (hq : Continuous q) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ‖∫ u in angularCube F, (mixedRadialTheta F I t (q u) - 1)‖ ≤
        A * Real.exp (-B * t ^ (2 / (Module.finrank ℚ F : ℝ))) := by
  let box : Set (Angular F) := Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hc : IsCompact box := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hsub : angularCube F ⊆ box := by
    intro u hu i hi
    exact ⟨(hu i hi).1, (hu i hi).2.le⟩
  have hv : volume (angularCube F) = 1 := by
    simp [angularCube, Real.volume_pi_Ico]
  obtain ⟨A, B, hA, hB, htail⟩ := mixedRadialTheta_uniform_exponential_tail F I
    (q '' box) (hc.image hq)
  refine ⟨A, B, hA, hB, ?_⟩
  intro t ht
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp [hv])
    (fun u hu ↦ htail t ht (q u) (Set.mem_image_of_mem q (hsub hu)))
  simpa [Measure.real, hv] using h

private theorem decay_rate_mono (a b p t : ℝ) (hab : a ≤ b) (ht : 0 ≤ t) :
    Real.exp (-b * t ^ p) ≤ Real.exp (-a * t ^ p) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.rpow_nonneg ht p)

private theorem finite_sum_tail {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (p : ℝ)
    (h : ∀ i ∈ s, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ‖f i t‖ ≤ A * Real.exp (-B * t ^ p)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ‖∑ i ∈ s, f i t‖ ≤ A * Real.exp (-B * t ^ p) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1, 1, one_pos, one_pos, ?_⟩
      intro t ht
      simpa using (Real.exp_pos (-1 * t ^ p)).le
  | @insert i s hi ih =>
      obtain ⟨A, B, hA, hB, hb⟩ := h i (Finset.mem_insert_self i s)
      obtain ⟨C, D, hC, hD, hd⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      refine ⟨A + C, min B D, add_pos hA hC, lt_min hB hD, ?_⟩
      intro t ht
      rw [Finset.sum_insert hi]
      have ht0 : 0 ≤ t := le_trans zero_le_one ht
      calc
        ‖f i t + ∑ j ∈ s, f j t‖ ≤ ‖f i t‖ + ‖∑ j ∈ s, f j t‖ := norm_add_le _ _
        _ ≤ A * Real.exp (-B * t ^ p) + C * Real.exp (-D * t ^ p) :=
          add_le_add (hb t ht) (hd t ht)
        _ ≤ A * Real.exp (-(min B D) * t ^ p) + C * Real.exp (-(min B D) * t ^ p) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (decay_rate_mono _ _ _ _ (min_le_left _ _) ht0) hA.le)
            (mul_le_mul_of_nonneg_left (decay_rate_mono _ _ _ _ (min_le_right _ _) ht0) hC.le)
        _ = (A + C) * Real.exp (-(min B D) * t ^ p) := (add_mul _ _ _).symm

private theorem scaled_sum_tail {ι : Type*} [Fintype ι] (f : ι → ℝ → ℂ)
    (p : ℝ) (c : ℂ)
    (h : ∀ i, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ‖f i t - 1‖ ≤ A * Real.exp (-B * t ^ p)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ‖c * ∑ i, f i t - c * (Fintype.card ι : ℂ)‖ ≤
        A * Real.exp (-B * t ^ p) := by
  obtain ⟨A, B, hA, hB, hb⟩ := finite_sum_tail Finset.univ
    (fun i t ↦ f i t - 1) p (fun i _ ↦ h i)
  refine ⟨(‖c‖ + 1) * A, B, mul_pos (by positivity) hA, hB, ?_⟩
  intro t ht
  have heq : c * ∑ i, f i t - c * (Fintype.card ι : ℂ) = c * ∑ i, (f i t - 1) := by
    simp [Finset.sum_sub_distrib, mul_sub]
  rw [heq, norm_mul]
  calc
    ‖c‖ * ‖∑ i, (f i t - 1)‖ ≤ ‖c‖ * (A * Real.exp (-B * t ^ p)) :=
      mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
    _ ≤ (‖c‖ + 1) * (A * Real.exp (-B * t ^ p)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((‖c‖ + 1) * A) * Real.exp (-B * t ^ p) := (mul_assoc _ _ _).symm

theorem mixedThetaPair_exponential_tail (F : Type) [Field F] [NumberField F] :
    let P := DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F
    let p := 2 / (Module.finrank ℚ F : ℝ)
    0 < p ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      (‖P.f t - P.f₀‖ ≤ A * Real.exp (-B * t ^ p) ∧
       ‖P.g t - P.g₀‖ ≤ A * Real.exp (-B * t ^ p)) := by
  dsimp only
  refine ⟨mixedThetaPair_tailExponent_pos F, ?_⟩
  have hf : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
        ‖mixedAngularAverage F I t - 1‖ ≤
          A * Real.exp (-B * t ^ (2 / (Module.finrank ℚ F : ℝ))) := by
    intro I
    obtain ⟨A, B, hA, hB, hb⟩ := centered_integral_tail F I id continuous_id
    refine ⟨A, B, hA, hB, ?_⟩
    intro t ht
    rw [mixedAngularAverage_sub_one F I t (lt_of_lt_of_le zero_lt_one ht)]
    exact hb t ht
  have hg : ∀ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
        ‖mixedNegAngularAverage F I t - 1‖ ≤
          A * Real.exp (-B * t ^ (2 / (Module.finrank ℚ F : ℝ))) := by
    intro I
    obtain ⟨A, B, hA, hB, hb⟩ := centered_integral_tail F I (fun u ↦ -u) continuous_neg
    refine ⟨A, B, hA, hB, ?_⟩
    intro t ht
    rw [mixedNegAngularAverage_sub_one F I t (lt_of_lt_of_le zero_lt_one ht)]
    exact hb t ht
  obtain ⟨A, B, hA, hB, hb⟩ := scaled_sum_tail
    (fun C : ClassGroup (𝓞 F) ↦ mixedAngularAverage F
      (FractionalIdeal.mk0 F (inverseClassIdealRepresentative F C)))
    (2 / (Module.finrank ℚ F : ℝ)) (alpha F : ℂ) (fun C ↦ hf _)
  obtain ⟨C, D, hC, hD, hd⟩ := scaled_sum_tail
    (fun C : ClassGroup (𝓞 F) ↦ mixedNegAngularAverage F
      (traceDualIdealUnit F (FractionalIdeal.mk0 F (inverseClassIdealRepresentative F C))))
    (2 / (Module.finrank ℚ F : ℝ)) (alpha F : ℂ) (fun C ↦ hg _)
  refine ⟨A + C, min B D, add_pos hA hC, lt_min hB hD, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  constructor
  · change ‖(alpha F : ℂ) * ∑ C, mixedAngularAverage F
        (FractionalIdeal.mk0 F (inverseClassIdealRepresentative F C)) t -
        (alpha F : ℂ) * (Fintype.card (ClassGroup (𝓞 F)) : ℂ)‖ ≤ _
    calc
      _ ≤ A * Real.exp (-B * t ^ (2 / (Module.finrank ℚ F : ℝ))) := hb t ht
      _ ≤ A * Real.exp (-(min B D) * t ^ (2 / (Module.finrank ℚ F : ℝ))) :=
        mul_le_mul_of_nonneg_left (decay_rate_mono _ _ _ _ (min_le_left _ _) ht0) hA.le
      _ ≤ (A + C) * Real.exp (-(min B D) * t ^ (2 / (Module.finrank ℚ F : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) (Real.exp_pos _).le
  · change ‖(alpha F : ℂ) * ∑ C, mixedNegAngularAverage F
        (traceDualIdealUnit F (FractionalIdeal.mk0 F (inverseClassIdealRepresentative F C))) t -
        (alpha F : ℂ) * (Fintype.card (ClassGroup (𝓞 F)) : ℂ)‖ ≤ _
    calc
      _ ≤ C * Real.exp (-D * t ^ (2 / (Module.finrank ℚ F : ℝ))) := hd t ht
      _ ≤ C * Real.exp (-(min B D) * t ^ (2 / (Module.finrank ℚ F : ℝ))) :=
        mul_le_mul_of_nonneg_left (decay_rate_mono _ _ _ _ (min_le_right _ _) ht0) hC.le
      _ ≤ (A + C) * Real.exp (-(min B D) * t ^ (2 / (Module.finrank ℚ F : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (Real.exp_pos _).le

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Inversion.MixedPairGlobalSelfDuality
section






namespace DedekindZetaZeroFree.Hecke

theorem mixedThetaPair_global_selfDual (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g =
      (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f := by
  funext t
  calc
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g t =
        (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g
          (Real.exp (Real.log t)) := by
      simp only [DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair,
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage,
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta,
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaShape, Real.log_exp]
    _ = (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f
          (Real.exp (Real.log t)) :=
      (mixedThetaPair_selfdual F _ (Real.exp_pos _)).symm
    _ = (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f t := by
      simp only [DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair,
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage,
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta,
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaShape, Real.log_exp]

theorem mixedThetaPair_global_g₀_eq_f₀ (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g₀ =
      (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f₀ := by
  rfl

theorem mixedThetaPair_global_ε_eq_one (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).ε = 1 := by
  rfl

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrincipalCompletedIdealSeries
section







namespace DedekindZetaZeroFree.Hecke

open scoped NumberField

theorem principal_prefactor_all_ideal_hasSum
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F))
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hprimitive : η.IsPrimitive) (hprincipal : η.IsPrincipal)
    (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 F) =>
      (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
        (η I * (Ideal.absNorm I : ℂ) ^ (-s)))
      ((DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).Λ s) := by
  classical
  have hm : m = ⊤ := primitivePrincipal_modulus_eq_top η hprimitive hprincipal
  have hr : NumberField.InfinitePlace.nrRealPlaces F = 0 :=
    NumberField.nrRealPlaces_eq_zero_iff.mpr hF
  have hpref :
      (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F =
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s := by
    simp [hm, DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor, hr]
  have hM := (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).hasMellin
    (s := s) (by simpa using hs)
  have hZ := DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair F hs
  have hΛ : (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).Λ s =
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s *
        NumberField.dedekindZeta F s := hM.2.symm.trans hZ.2
  rw [hΛ]
  have hsum := (DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower F hs).mul_left
    (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor F s)
  convert hsum using 1
  funext I
  rw [hpref, primitivePrincipal_apply_eq_ite η hprimitive hprincipal I]
  by_cases hI : I = ⊥
  · simp [hI, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
  · simp [hI, DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Principal
section









namespace DedekindZetaZeroFree.Hecke

open scoped NumberField

theorem heckeFunctionalEquation_principal
    (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hη : η.IsPrimitive) (hprincipal : η.IsPrincipal) :
    ∃ (Λ E : ℂ → ℂ), DifferentiableOn ℂ Λ {s | s ≠ 0 ∧ s ≠ 1} ∧
      Differentiable ℂ E ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ s)) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) * Λ s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
        ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))) := by
  classical
  set P := DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F with hP
  have hk : P.k = 1 := rfl
  refine ⟨P.Λ, poleCleared P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact weakFEPair_differentiableOn_weightOne P hk
  · exact poleCleared_differentiable P hk
  · intro s hs
    exact principal_prefactor_all_ideal_hasSum F hF m η hη hprincipal s hs
  · intro s hs0 hs1
    exact weakFEPair_selfDual_reflection P hk (mixedThetaPair_global_selfDual F)
      (mixedThetaPair_global_g₀_eq_f₀ F) (mixedThetaPair_global_ε_eq_one F) s hs0 hs1
  · intro s hs0 hs1
    exact poleCleared_eq P hk s hs0 hs1
  · intro ε hε
    obtain ⟨hp, A, B, hA, hB, htail⟩ := mixedThetaPair_exponential_tail F
    refine WeakFEPair.orderOneBound_poleClear P hk
      ⟨A, B, 2 / (Module.finrank ℚ F : ℝ), hA.le, hB, hp, ?_⟩
      (poleCleared P) (fun s => rfl) ε hε
    intro t ht
    exact htail t ht

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation
section







namespace DedekindZetaZeroFree.Hecke

open scoped NumberField Classical

theorem heckeFunctionalEquation :
  ∀ (F : Type) [Field F] [NumberField F], NumberField.IsTotallyComplex F →
  ∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ → ∀ η : DedekindZetaZeroFree.RayClassCharacter F 𝔪, η.IsPrimitive →
    (¬ η.IsPrincipal → ∃ (Λ Λ' : ℂ → ℂ) (W : ℂ), Differentiable ℂ Λ ∧ Differentiable ℂ Λ' ∧ ‖W‖ = 1 ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm 𝔪 : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ s)) ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm 𝔪 : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ' s)) ∧
      (∀ s : ℂ, Λ s = W * Λ' (1 - s)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)))) ∧
    (η.IsPrincipal → ∃ (Λ E : ℂ → ℂ), DifferentiableOn ℂ Λ {s | s ≠ 0 ∧ s ≠ 1} ∧
      Differentiable ℂ E ∧
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
        (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm 𝔪 : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F *
          (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ s)) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) * Λ s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)))) := by
  intro F _ _ hF m hm η hprim
  exact ⟨fun hnonprincipal =>
      heckeNonprincipalFunctionalEquation F hF m hm η hprim hnonprincipal,
    fun hprincipal =>
      heckeFunctionalEquation_principal F hF m hm η hprim hprincipal⟩

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.PrincipalHeckeData
section






/-
https://github.com/openai/math
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical Topology
open Filter

namespace DedekindZetaZeroFree.LargeSieve

 lemma top_ne_bot_ringOfIntegers (F : Type) [Field F] [NumberField F] :
    (⊤ : Ideal (𝓞 F)) ≠ ⊥ := by
  intro h
  have h1 : (1 : 𝓞 F) = 0 := by
    have hm : (1 : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) :=
      h ▸ (show (1 : 𝓞 F) ∈ (⊤ : Ideal (𝓞 F)) from Submodule.mem_top)
    simpa using hm
  exact one_ne_zero h1

def principalCharacter (F : Type) [Field F] [NumberField F] :
    DedekindZetaZeroFree.RayClassCharacter F ⊤ where
  toFun I := if I = ⊥ then 0 else 1
  map_mul' := by
    intro I J
    rcases eq_or_ne I ⊥ with hI | hI
    · subst hI
      simp
    rcases eq_or_ne J ⊥ with hJ | hJ
    · subst hJ
      simp
    · have h : I * J ≠ ⊥ := fun h => (Ideal.mul_eq_bot.mp h).elim hI hJ
      simp [h, hI, hJ]
  map_top' := by
    simp [top_ne_bot_ringOfIntegers F]
  eq_zero_iff' := by
    intro I
    by_cases hI : I = ⊥ <;> simp [hI]
  map_span' := by
    intro α hα _ _
    have h : Ideal.span {α} ≠ ⊥ := by
      intro hbot
      have hmem : α ∈ (⊥ : Ideal (𝓞 F)) := by
        rw [← hbot]
        exact Ideal.subset_span (Set.mem_singleton α)
      exact hα (by simpa using hmem)
    simp [h]

@[simp] theorem principalCharacter_apply (F : Type) [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) :
    principalCharacter F I = if I = ⊥ then 0 else 1 := rfl

theorem principalCharacter_primitive (F : Type) [Field F] [NumberField F] :
    (principalCharacter F).IsPrimitive := by
  intro 𝔣 h𝔣
  exact (not_lt_of_ge le_top h𝔣).elim

theorem principalCharacter_principal (F : Type) [Field F] [NumberField F] :
    (principalCharacter F).IsPrincipal := by
  intro I hI _
  simp [principalCharacter, hI]

def principalDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  ((|NumberField.discr F| : ℤ) : ℝ)

def principalComplexPlaces (F : Type) [Field F] [NumberField F] : ℕ :=
  NumberField.InfinitePlace.nrComplexPlaces F

theorem principalDiscriminant_pos (F : Type) [Field F] [NumberField F] :
    0 < principalDiscriminant F := by
  rw [principalDiscriminant, Int.cast_pos]
  exact abs_pos.mpr (NumberField.discr_ne_zero F)

theorem principalComplexPlaces_pos (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) :
    1 ≤ principalComplexPlaces F := by
  have hfin := NumberField.IsTotallyComplex.finrank (K := F)
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [principalComplexPlaces]
  omega

structure PrincipalHeckeData (F : Type) [Field F] [NumberField F] where
  Lambda : ℂ → ℂ
  E : ℂ → ℂ
  Lambda_differentiableOn : DifferentiableOn ℂ Lambda {s | s ≠ 0 ∧ s ≠ 1}
  E_differentiable : Differentiable ℂ E
  Lambda_hasSum : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
    (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℂ)) ^ (s / 2) *
      Complex.Gammaℂ s ^ principalComplexPlaces F *
      ((principalCharacter F) I * (Ideal.absNorm I : ℂ) ^ (-s))) (Lambda s)
  Lambda_functional_equation : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Lambda s = Lambda (1 - s)
  E_eq_mul_Lambda : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) * Lambda s
  E_growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖E s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))
  E_functional_equation : ∀ s : ℂ, E s = E (1 - s)
  Lambda_eq_div : ∀ s : ℂ, s ≠ 0 → s ≠ 1 →
    Lambda s = E s / (s * (s - 1))
  residue_one : Tendsto (fun s : ℂ => (s - 1) * Lambda s) (𝓝[≠] (1 : ℂ)) (𝓝 (E 1))
  residue_zero : Tendsto (fun s : ℂ => s * Lambda s) (𝓝[≠] (0 : ℂ)) (𝓝 (-E 1))
  Lambda_dirichlet : ∀ s : ℂ, 1 < s.re →
    Lambda s = (principalDiscriminant F : ℂ) ^ (s / 2) *
      Complex.Gammaℂ s ^ principalComplexPlaces F *
        (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s))

theorem PrincipalHeckeData.E_zero_eq_one {F : Type} [Field F] [NumberField F]
    (data : PrincipalHeckeData F) : data.E 0 = data.E 1 := by
  simpa using data.E_functional_equation 0

theorem exists_principalHeckeData
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    Nonempty (PrincipalHeckeData F) := by
  have htop : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot_ringOfIntegers F
  obtain ⟨Λ, E, hΛ_holo, hE_entire, hseries, hFE, hE_eq, hgrowth⟩ :=
    (DedekindZetaZeroFree.Hecke.heckeFunctionalEquation F hF ⊤ htop (principalCharacter F) (principalCharacter_primitive F)).2
      (principalCharacter_principal F)

  have hΛdiv : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = E s / (s * (s - 1)) := by
    intro s hs0 hs1
    rw [hE_eq s hs0 hs1,
      mul_div_cancel_left₀ _ (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))]

  have hEfun : ∀ s : ℂ, E s = E (1 - s) := by
    have hEq : (fun s : ℂ => E s) = fun s : ℂ => E (1 - s) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ)) ?_ ?_ ?_
      · rw [Complex.analyticOnNhd_univ_iff_differentiable]
        exact hE_entire
      · rw [Complex.analyticOnNhd_univ_iff_differentiable]
        have h1s : Differentiable ℂ (fun s : ℂ => 1 - s) := by fun_prop
        exact hE_entire.comp h1s
      · filter_upwards [eventually_ne_nhds (show (2 : ℂ) ≠ 0 by norm_num),
          eventually_ne_nhds (show (2 : ℂ) ≠ 1 by norm_num)] with s hs0 hs1
        have h1s0 : (1 : ℂ) - s ≠ 0 := fun h => hs1 (sub_eq_zero.mp h).symm
        have h1s1 : (1 : ℂ) - s ≠ 1 := by
          intro h
          refine hs0 ?_
          have h1 : -s = 0 := by
            calc -s = (1 - s) - 1 := by ring
              _ = 1 - 1 := by rw [h]
              _ = 0 := by ring
          simpa using neg_eq_zero.mp h1
        rw [hE_eq s hs0 hs1, hE_eq (1 - s) h1s0 h1s1, hFE s hs0 hs1]
        ring
    intro s
    exact congrFun hEq s

  have hres1 : Tendsto (fun s : ℂ => (s - 1) * Λ s) (𝓝[≠] (1 : ℂ)) (𝓝 (E 1)) := by
    have hlim : Tendsto (E / id) (𝓝 (1 : ℂ)) (𝓝 (E 1)) := by
      have h : Tendsto (E / id) (𝓝 (1 : ℂ)) (𝓝 (E 1 / 1)) :=
        hE_entire.continuous.continuousAt.tendsto.div tendsto_id
          (by norm_num : (1 : ℂ) ≠ 0)
      simpa using h
    have hfun : (E / id) =ᶠ[𝓝[≠] (1 : ℂ)]
        (fun s : ℂ => (s - 1) * Λ s) := by
      filter_upwards [eventually_ne_nhdsWithin (show (1 : ℂ) ≠ 0 by norm_num),
        self_mem_nhdsWithin] with s hs0 hs1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs1
      change E s / s = (s - 1) * Λ s
      rw [hΛdiv s hs0 hs1]
      have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h2 : s * (s - 1) ≠ 0 := mul_ne_zero hs0 h1
      field_simp
    exact Tendsto.congr' hfun (hlim.mono_left nhdsWithin_le_nhds)

  have hres0 : Tendsto (fun s : ℂ => s * Λ s) (𝓝[≠] (0 : ℂ)) (𝓝 (-E 1)) := by
    have hlim : Tendsto (E / (fun s : ℂ => s - 1)) (𝓝 (0 : ℂ)) (𝓝 (-E 1)) := by
      have hf : Tendsto E (𝓝 (0 : ℂ)) (𝓝 (E 0)) :=
        hE_entire.continuous.continuousAt.tendsto
      have hg : Tendsto (fun s : ℂ => s - 1) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ) - 1)) :=
        tendsto_id.sub (tendsto_const_nhds (x := (1 : ℂ)))
      have h := hf.div hg (by norm_num : (0 : ℂ) - 1 ≠ 0)
      have h0 : E 0 / ((0 : ℂ) - 1) = -E 1 := by
        rw [show E 0 = E 1 from by simpa using hEfun 0]
        ring
      rw [h0] at h
      exact h
    have hfun : (E / (fun s : ℂ => s - 1)) =ᶠ[𝓝[≠] (0 : ℂ)]
        (fun s : ℂ => s * Λ s) := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_ne_nhdsWithin (show (0 : ℂ) ≠ 1 by norm_num)] with s hs0 hs1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs0
      change E s / (s - 1) = s * Λ s
      rw [hΛdiv s hs0 hs1]
      have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h2 : s * (s - 1) ≠ 0 := mul_ne_zero hs0 h1
      field_simp
    exact Tendsto.congr' hfun (hlim.mono_left nhdsWithin_le_nhds)

  have hbase : (((|NumberField.discr F| : ℤ) : ℂ) *
      (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℂ)) = (principalDiscriminant F : ℂ) := by
    rw [Ideal.absNorm_top, Nat.cast_one, mul_one, principalDiscriminant,
      ← Complex.ofReal_intCast]
  have hdir : ∀ s : ℂ, 1 < s.re →
      Λ s = (principalDiscriminant F : ℂ) ^ (s / 2) *
        Complex.Gammaℂ s ^ principalComplexPlaces F *
          (∑' I : Ideal (𝓞 F), if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) := by
    intro s hs
    have hg : ∀ I : Ideal (𝓞 F),
        principalCharacter F I * (Ideal.absNorm I : ℂ) ^ (-s) =
          (if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s)) := by
      intro I
      by_cases hI : I = ⊥ <;> simp [principalCharacter_apply, hI]
    have hseries' : HasSum (fun I : Ideal (𝓞 F) =>
        ((((|NumberField.discr F| : ℤ) : ℂ) *
          (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℂ)) ^ (s / 2) *
          Complex.Gammaℂ s ^ principalComplexPlaces F) *
        (if I = ⊥ then 0 else (Ideal.absNorm I : ℂ) ^ (-s))) (Λ s) :=
      (hseries s hs).congr_fun fun I => by
        rw [principalComplexPlaces, ← hg I]
    rw [← hseries'.tsum_eq, tsum_mul_left, hbase]
  exact ⟨(show PrincipalHeckeData F from
    { Lambda := Λ, E := E, Lambda_differentiableOn := hΛ_holo,
      E_differentiable := hE_entire, Lambda_hasSum := fun s hs => hseries s hs,
      Lambda_functional_equation := hFE, E_eq_mul_Lambda := hE_eq, E_growth := hgrowth,
      E_functional_equation := hEfun, Lambda_eq_div := hΛdiv, residue_one := hres1,
      residue_zero := hres0, Lambda_dirichlet := hdir })⟩

def principalHeckeData
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) :
    PrincipalHeckeData F :=
  Classical.choice (exists_principalHeckeData F hF)

def principalPoleCoefficient
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F) : ℂ :=
  (principalHeckeData F hF).E 1

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.IdealSeriesAndContinuationWitnesses
section






namespace DedekindZetaZeroFree.LargeSieve

noncomputable section
open scoped NumberField Classical

def heckeCompletionFactor (F : Type) [Field F] [NumberField F]
    (f : Ideal (𝓞 F)) (s : ℂ) : ℂ :=
  (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm f : ℂ)) ^ (s / 2) *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces F

def idealHeckeL {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (s : ℂ) : ℂ :=
  ∑' I : Ideal (𝓞 F), η I * (Ideal.absNorm I : ℂ) ^ (-s)

structure EntireHeckeWitness {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F f) where
  Λ : ℂ → ℂ
  Λdual : ℂ → ℂ
  W : ℂ
  differentiable : Differentiable ℂ Λ
  differentiable_dual : Differentiable ℂ Λdual
  norm_W : ‖W‖ = 1
  hasSum : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
    heckeCompletionFactor F f s * (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ s)
  hasSum_dual : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
    heckeCompletionFactor F f s *
      ((starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-s))) (Λdual s)
  functionalEquation : ∀ s : ℂ, Λ s = W * Λdual (1 - s)
  growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

structure PrincipalHeckeWitness {F : Type} [Field F] [NumberField F] {f : Ideal (𝓞 F)}
    (η : DedekindZetaZeroFree.RayClassCharacter F f) where
  Λ : ℂ → ℂ
  U : ℂ → ℂ
  differentiableOn : DifferentiableOn ℂ Λ {s | s ≠ 0 ∧ s ≠ 1}
  differentiable_U : Differentiable ℂ U
  hasSum : ∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) =>
    heckeCompletionFactor F f s * (η I * (Ideal.absNorm I : ℂ) ^ (-s))) (Λ s)
  functionalEquation : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)
  poleClearing : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → U s = s * (s - 1) * Λ s
  growth : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
    ‖U s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

theorem exists_entireHeckeWitness
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    {f : Ideal (𝓞 F)} (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hp : η.IsPrimitive)
    (hn : ¬ η.IsPrincipal) : Nonempty (EntireHeckeWitness η) := by
  obtain ⟨Λ, Λdual, W, hdiff, hdiff_dual, hW, hsum, hsum_dual, hfe, hgrowth⟩ :=
    (DedekindZetaZeroFree.Hecke.heckeFunctionalEquation F hF f hf η hp).1 hn
  exact ⟨{ Λ := Λ, Λdual := Λdual, W := W, differentiable := hdiff,
           differentiable_dual := hdiff_dual, norm_W := hW, hasSum := hsum,
           hasSum_dual := hsum_dual, functionalEquation := hfe, growth := hgrowth }⟩

theorem exists_principalHeckeWitness
    {F : Type} [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    {f : Ideal (𝓞 F)} (hf : f ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F f) (hp : η.IsPrimitive)
    (hn : η.IsPrincipal) : Nonempty (PrincipalHeckeWitness η) := by
  obtain ⟨Λ, U, hdiffOn, hdiffU, hsum, hfe, hpole, hgrowth⟩ :=
    (DedekindZetaZeroFree.Hecke.heckeFunctionalEquation F hF f hf η hp).2 hn
  exact ⟨{ Λ := Λ, U := U, differentiableOn := hdiffOn, differentiable_U := hdiffU,
           hasSum := hsum, functionalEquation := hfe, poleClearing := hpole,
           growth := hgrowth }⟩

end

end DedekindZetaZeroFree.LargeSieve

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.NonprincipalRayContinuation
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField

theorem nonprincipalRayHeckeData_exists
     (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (hprim : η.IsPrimitive) (hnp : ¬ η.IsPrincipal) :
    Nonempty (NonprincipalRayHeckeData F 𝔪 η) := by
  obtain ⟨Λ, Λ', W, hΛ, hΛ', hW, hser, hser', hrefl, hord⟩ :=
    (DedekindZetaZeroFree.Hecke.heckeFunctionalEquation F hF 𝔪 hm η hprim).1 hnp
  refine ⟨fun s => if 0 < s.re then Λ s / heckeCompletionFactor F 𝔪 s else 0,
    Λ, Λ', W, ?_, hΛ, hΛ', ?_, ?_, hser', hW, hrefl, hord⟩
  ·
    refine DifferentiableOn.congr (hΛ.differentiableOn.mul
      (differentiableOn_inv_heckeCompletionFactor F 𝔪 hm)) ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    simp only [if_pos hs, div_eq_mul_inv, Pi.mul_apply]
  ·
    intro s hs
    have hs0 : 0 < s.re := lt_trans zero_lt_one hs
    show HasSum (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s))
      (if 0 < s.re then Λ s / heckeCompletionFactor F 𝔪 s else 0)
    rw [if_pos hs0]
    exact hasSum_div_heckeCompletionFactor F 𝔪 hm s hs0
      (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) (Λ s) (hser s hs)
  ·
    intro s hs
    show Λ s = heckeCompletionFactor F 𝔪 s *
      (if 0 < s.re then Λ s / heckeCompletionFactor F 𝔪 s else 0)
    rw [if_pos hs, mul_div_cancel₀]
    exact heckeCompletionFactor_ne_zero F 𝔪 hm s hs

def nonprincipalRayHeckeData
     (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (hprim : η.IsPrimitive) (hnp : ¬ η.IsPrincipal) :
    NonprincipalRayHeckeData F 𝔪 η :=
  Classical.choice (nonprincipalRayHeckeData_exists F hF 𝔪 hm η hprim hnp)

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrincipalRayContinuation
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField

theorem principalRayHeckeData_exists
     (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (hprim : η.IsPrimitive) (hp : η.IsPrincipal) :
    Nonempty (PrincipalRayHeckeData F 𝔪 η) := by
  obtain ⟨Λ₀, E₀, hΛ_holo, hE_entire, hseries, hreflection, hE_eq, horder⟩ :=
    (DedekindZetaZeroFree.Hecke.heckeFunctionalEquation F hF 𝔪 hm η hprim).2 hp

  let R : ℂ → ℂ := fun s => E₀ s / (s * heckeCompletionFactor F 𝔪 s)

  let L : ℂ → ℂ := fun s => R s / (s - 1)

  have hL_eq : ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      L s = Λ₀ s / heckeCompletionFactor F 𝔪 s := by
    intro s hs hs1
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
    have hAne : heckeCompletionFactor F 𝔪 s ≠ 0 :=
      heckeCompletionFactor_ne_zero F 𝔪 hm s hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hE := hE_eq s hs0 hs1
    simp only [L, R]
    rw [hE]
    field_simp
  refine ⟨L, R, Λ₀, E₀, ?_, ?_, hΛ_holo, hE_entire, ?_, ?_, ?_, ?_,
    hreflection, horder⟩
  ·
    have hR_holo : DifferentiableOn ℂ R {s : ℂ | 0 < s.re} := by
      have hden : DifferentiableOn ℂ (fun s : ℂ => s * heckeCompletionFactor F 𝔪 s)
          {s : ℂ | 0 < s.re} :=
        differentiableOn_id.mul (differentiableOn_heckeCompletionFactor F 𝔪 hm)
      have hden_ne : ∀ s ∈ {s : ℂ | 0 < s.re},
          s * heckeCompletionFactor F 𝔪 s ≠ 0 := by
        intro s hs
        exact mul_ne_zero (Complex.ne_zero_of_re_pos hs)
          (heckeCompletionFactor_ne_zero F 𝔪 hm s hs)
      exact (hE_entire.differentiableOn.mono (Set.subset_univ _)).div hden hden_ne
    have hR' : DifferentiableOn ℂ R {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
      hR_holo.mono (fun s hs => hs.1)
    have h1 : DifferentiableOn ℂ (fun s : ℂ => s - 1) {s : ℂ | 0 < s.re ∧ s ≠ 1} :=
      differentiableOn_id.sub_const 1
    have h1ne : ∀ s ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1}, s - 1 ≠ 0 :=
      fun s hs => sub_ne_zero.mpr hs.2
    exact hR'.div h1 h1ne
  ·
    have hden : DifferentiableOn ℂ (fun s : ℂ => s * heckeCompletionFactor F 𝔪 s)
        {s : ℂ | 0 < s.re} :=
      differentiableOn_id.mul (differentiableOn_heckeCompletionFactor F 𝔪 hm)
    have hden_ne : ∀ s ∈ {s : ℂ | 0 < s.re},
        s * heckeCompletionFactor F 𝔪 s ≠ 0 := by
      intro s hs
      exact mul_ne_zero (Complex.ne_zero_of_re_pos hs)
        (heckeCompletionFactor_ne_zero F 𝔪 hm s hs)
    exact (hE_entire.differentiableOn.mono (Set.subset_univ _)).div hden hden_ne
  ·
    intro s hs
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
    have h := hasSum_div_heckeCompletionFactor F 𝔪 hm s hs0
      (fun I : Ideal (𝓞 F) => η I * (Ideal.absNorm I : ℂ) ^ (-s)) (Λ₀ s)
      (by simpa only [heckeCompletionFactor] using hseries s hs)
    rw [hL_eq s hs0 hs1]
    simpa using h
  ·
    intro s hs hs1
    have hAne : heckeCompletionFactor F 𝔪 s ≠ 0 :=
      heckeCompletionFactor_ne_zero F 𝔪 hm s hs
    rw [hL_eq s hs hs1, mul_div_assoc', mul_div_cancel_left₀ (Λ₀ s) hAne]
  ·
    intro s hs hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    simp only [L]
    rw [mul_div_assoc', mul_div_cancel_left₀ (R s) hs1']
  ·
    intro s hs
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
    have hAne : heckeCompletionFactor F 𝔪 s ≠ 0 :=
      heckeCompletionFactor_ne_zero F 𝔪 hm s hs
    have hden : s * heckeCompletionFactor F 𝔪 s ≠ 0 := mul_ne_zero hs0 hAne
    simp only [R]
    rw [mul_div_assoc', mul_div_cancel_left₀ (E₀ s) hden]

def principalRayHeckeData
     (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (hprim : η.IsPrimitive) (hp : η.IsPrincipal) :
    PrincipalRayHeckeData F 𝔪 η :=
  Classical.choice (principalRayHeckeData_exists F hF 𝔪 hm η hprim hp)

end

end DedekindZetaZeroFree

end
