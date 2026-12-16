-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0523
public import DZ436.P0422
public import DZ436.P0638
public import DZ436.P0649
public import DZ436.P0503
public import DZ436.P0385
public import DZ436.P0650
public import DZ436.P0645

@[expose] public section

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.LocalFrequencyCompatibility
section







namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

open scoped NumberField
open NumberField IsDedekindDomain UniqueFactorizationMonoid

theorem conductor_eq_primePart_mul_away
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    I = v.asIdeal ^ idealPrimeExponent v.asIdeal I * idealAwayPrimePart F v I := by
  classical
  rw [idealPrimeExponent, Multiset.pow_count, idealAwayPrimePart]
  have heq := Multiset.prod_filter_mul_prod_filter_not
    (s := normalizedFactors I) (fun p => p = v.asIdeal)
  simpa only [eq_comm, prod_normalizedFactors_eq hI, normalize_eq] using heq.symm

theorem away_span_eq_of_not_mem
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (ha : a ≠ 0)
    (hav : a ∉ v.asIdeal) :
    idealAwayPrimePart F v (Ideal.span {a}) = Ideal.span {a} := by
  classical
  have hspan : Ideal.span {a} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using ha
  have hv : v.asIdeal ∉ normalizedFactors (Ideal.span {a}) := by
    rw [mem_normalizedFactors_iff hspan]
    rintro ⟨_, hd⟩
    exact hav (Ideal.dvd_iff_le.mp hd (Ideal.mem_span_singleton_self a))
  unfold idealAwayPrimePart
  rw [Multiset.filter_eq_self.mpr (fun p hp => by intro he; subst p; exact hv hp)]
  simpa only [normalize_eq] using prod_normalizedFactors_eq hspan

theorem integral_unit_mem_higherUnits
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) (ha : a ≠ 0)
    (hav : a ∉ v.asIdeal) (k : ℕ) (hak : a - 1 ∈ v.asIdeal ^ k) :
    CRTLocalHigherUnits F v k (integralElementLocalUnit F v a ha) := by
  let b : v.adicCompletionIntegers F := algebraMap _ _ a
  have hb : IsUnit b := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) = 1
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
    exact (v.valuedAdicCompletion_eq_valuation' (K := F) (a : F)).trans
      (v.valuation_eq_one_iff_notMem.mpr hav)
  refine ⟨hb.unit, ?_, ?_⟩
  · apply Units.ext
    change ((hb.unit : v.adicCompletionIntegers F) : v.adicCompletion F) = _
    rw [hb.unit_spec]
    rfl
  · rw [hb.unit_spec]
    simpa only [b, map_sub, map_one] using
      (CRT_completed_power_mem_iff F v (a - 1) k).mpr hak

theorem frequency_local_component_nontrivial_below_conductor
    (F : Type) [Field F] [NumberField F]
    (omega : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (delta : (v.adicCompletion F)ˣ →ₜ* ℂˣ)
    (hlocal : IsFrequencyLocalComponent F omega v delta)
    (k : ℕ) (hk : k < idealPrimeExponent v.asIdeal omega.conductor) :
    ∃ x : (v.adicCompletion F)ˣ,
      CRTLocalHigherUnits F v k x ∧ delta x ≠ 1 := by
  classical
  let e := idealPrimeExponent v.asIdeal omega.conductor
  let q := idealAwayPrimePart F v omega.conductor
  have hq0 : q ≠ 0 := prod_ne_zero_of_subset_normalizedFactors (Multiset.filter_subset _ _)
  have hfactor : omega.conductor = v.asIdeal ^ e * q :=
    conductor_eq_primePart_mul_away F v _ omega.conductor_ne_zero
  have hle : omega.conductor ≤ v.asIdeal ^ k * q := by
    rw [hfactor]
    simpa only [mul_comm] using
      mul_le_mul_right (Ideal.pow_le_pow_right (I := v.asIdeal) hk.le) q
  have hlt : omega.conductor < v.asIdeal ^ k * q := by
    apply lt_of_le_of_ne hle
    intro heq
    have heq' : v.asIdeal ^ e = v.asIdeal ^ k :=
      mul_right_cancel₀ hq0 (hfactor.symm.trans heq)
    have hcounts := congrArg (fun I : Ideal (𝓞 F) => (normalizedFactors I).count v.asIdeal) heq'
    have hek : e = k := by simpa [v.irreducible.normalizedFactors_pow] using hcounts
    omega
  obtain ⟨a, ha, hacong, _, hacop, hane⟩ := omega.primitive _ hlt
  have hconductor_le : omega.conductor ≤ v.asIdeal := by
    rw [hfactor]
    exact Ideal.mul_le_left.trans (Ideal.pow_le_self (by omega))
  have hav : a ∉ v.asIdeal := by
    intro hav
    have hspan : Ideal.span {a} ≤ v.asIdeal := Ideal.span_le.mpr (by simpa using hav)
    exact v.isPrime.ne_top (top_unique ((hacop ▸ sup_le hspan hconductor_le) : ⊤ ≤ v.asIdeal))
  refine ⟨integralElementLocalUnit F v a ha,
    integral_unit_mem_higherUnits F v a ha hav k (Ideal.mul_le_left hacong), ?_⟩
  intro heq
  have hval := hlocal a ha (Ideal.mul_le_right hacong)
  rw [away_span_eq_of_not_mem F v a ha hav] at hval
  have hone : omega.character (Ideal.span {a}) = 1 := by
    have hi : (omega.character (Ideal.span {a}))⁻¹ = 1 := by
      rw [← hval, heq]
      rfl
    simpa only [inv_eq_one] using hi
  exact hane hone

private theorem positive_representative (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (a : 𝓞 F) :
    ∃ b : 𝓞 F, b - a ∈ m ∧ ∀ φ : F →+* ℝ, 0 < φ (b : F) := by
  have hn : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm)
  have hb : ∃ B : ℝ, ∀ φ : F →+* ℝ, -φ (a : F) < B := by
    exact ⟨∑ φ : F →+* ℝ, |φ (a : F)| + 1, fun φ => by
      have ht := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
        abs_nonneg ((i : F →+* ℝ) (a : F))) (Finset.mem_univ φ)
      linarith [neg_le_abs (φ (a : F))]⟩
  obtain ⟨B, hB⟩ := hb
  obtain ⟨n, hnB⟩ := exists_nat_gt B
  let b : 𝓞 F := a + (n * Ideal.absNorm m : ℕ)
  have hp (φ : F →+* ℝ) : 0 < φ (b : F) := by
    have hN : (1 : ℝ) ≤ Ideal.absNorm m := by exact_mod_cast hn
    have hnb : (n : ℝ) ≤ (n : ℝ) * Ideal.absNorm m := by
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    change 0 < (φ.comp (algebraMap (𝓞 F) F)) (a + (n * Ideal.absNorm m : ℕ))
    rw [map_add, map_natCast]
    simp only [Nat.cast_mul, RingHom.comp_apply]
    linarith [hB φ]
  refine ⟨b, ?_, hp⟩
  have hh : ((n * Ideal.absNorm m : ℕ) : 𝓞 F) ∈ m := by
    simpa only [Nat.cast_mul] using m.mul_mem_left (n : 𝓞 F) m.absNorm_mem
  simpa [b] using hh

private theorem completed_power_criterion
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (b : v.adicCompletionIntegers F) (n : ℕ) :
    b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n ↔
      Valued.v (b : v.adicCompletion F) ≤ WithZero.exp (-(n : ℤ)) := by
  obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
  let π := algebraMap (𝓞 F) (v.adicCompletionIntegers F) p
  have hπval : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1) :=
    (v.valuedAdicCompletion_eq_valuation p).trans ((v.valuation_of_algebraMap p).trans hp)
  have hπunif : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer
      (π : v.adicCompletion F) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (v.valuedAdicCompletion_surjective F)]
    exact hπval
  have hπirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr hπunif.is_generator
  have heq := (HeightOneSpectrum.adicCompletionIntegers.integers F v).maximalIdeal_pow_eq_setOf_le_v_algebraMap_pow hπirr n
  change b ∈ (↑(IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n) : Set _) ↔ _
  rw [heq]
  change Valued.v (b : v.adicCompletion F) ≤ Valued.v (π : v.adicCompletion F) ^ n ↔ _
  rw [hπval, ← WithZero.exp_nsmul]
  simp

set_option maxHeartbeats 800000 in

theorem higherUnits_mem_closure_positive_congruence
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (x : (v.adicCompletion F)ˣ)
    (hx : CRTLocalHigherUnits F v (idealPrimeExponent v.asIdeal f) x) :
    x ∈ closure {u : (v.adicCompletion F)ˣ | ∃ (a : 𝓞 F) (ha : a ≠ 0),
      a - 1 ∈ f ∧ (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧
      a ∉ v.asIdeal ∧ u = integralElementLocalUnit F v a ha} := by
  classical
  let e := idealPrimeExponent v.asIdeal f
  let q := idealAwayPrimePart F v f
  have hq0 : q ≠ 0 := prod_ne_zero_of_subset_normalizedFactors (Multiset.filter_subset _ _)
  have hcop : v.asIdeal ^ e ⊔ q = ⊤ := Ideal.pow_sup_eq_top
    (Conductor.LocalCertification.idealAwayPrimePart_coprime F v f)
  have hfactor : f = v.asIdeal ^ e * q := conductor_eq_primePart_mul_away F v f hf
  obtain ⟨b, rfl, hb⟩ := hx
  rw [Units.isEmbedding_val₀.closure_eq_preimage_closure_image]
  change (b : v.adicCompletion F) ∈ closure (Units.val ''
    {u : (v.adicCompletion F)ˣ | ∃ (a : 𝓞 F) (ha : a ≠ 0),
      a - 1 ∈ f ∧ (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧
      a ∉ v.asIdeal ∧ u = integralElementLocalUnit F v a ha})
  rw [mem_closure_iff_nhds']
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  let γ' : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom γ
  obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
  have hp' : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) p) = WithZero.exp (-1) :=
    (v.valuedAdicCompletion_eq_valuation p).trans ((v.valuation_of_algebraMap p).trans hp)
  obtain ⟨N, hN⟩ := Valued.exists_pow_lt_of_le_exp_neg_one hp'.le γ'
  let n := max N (e + 1)
  have hnN : N ≤ n := le_max_left _ _
  have hen : e ≤ n := by dsimp [n]; omega
  have hn0 : n ≠ 0 := by dsimp [n]; omega
  have hsmall : WithZero.exp (-(n : ℤ)) < (γ' : WithZero (Multiplicative ℤ)) := by
    apply lt_of_le_of_lt _ hN
    rw [hp', ← WithZero.exp_nsmul]
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    rw [WithZero.exp_le_exp]
    omega
  obtain ⟨c, hc⟩ := CRT_completed_residue_representative F v (b : v.adicCompletionIntegers F) n
  obtain ⟨d, hdc, hdq⟩ := Conductor.LocalCertification.exists_integral_away_congruent F v f n c
  have hmod0 : v.asIdeal ^ n * q ≠ ⊥ := mul_ne_zero (pow_ne_zero _ v.ne_bot) hq0
  obtain ⟨a, had, hpos⟩ := positive_representative F (v.asIdeal ^ n * q) hmod0 d
  have hac : a - c ∈ v.asIdeal ^ n := by
    convert (v.asIdeal ^ n).add_mem (Ideal.mul_le_left had) hdc using 1 <;> ring
  have haq : a - 1 ∈ q := by
    convert q.add_mem (Ideal.mul_le_right had) hdq using 1 <;> ring
  have hab : algebraMap (𝓞 F) (v.adicCompletionIntegers F) a - b ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n := by
    have hac' := (CRT_completed_power_mem_iff F v (a - c) n).mpr hac
    simp only [map_sub] at hac'
    convert (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ n).add_mem hac' hc using 1 <;> ring
  have haunit := CRT_congruent_isUnit F v n hn0 _ b hab
  have hav : a ∉ v.asIdeal := by
    have hval : Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) = 1 :=
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
        (R := 𝓞 F) (K := F) (v := v) (a := algebraMap _ _ a)).mp haunit
    apply (v.valuation_eq_one_iff_notMem (K := F)).mp
    change v.valuation F (a : F) = 1
    exact (v.valuedAdicCompletion_eq_valuation' (K := F) (a : F)).symm.trans hval
  have ha : a ≠ 0 := by intro h; exact hav (h ▸ v.asIdeal.zero_mem)
  have haf : a - 1 ∈ f := by
    rw [hfactor, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hcop)]
    refine ⟨?_, haq⟩
    apply (CRT_completed_power_mem_iff F v (a - 1) e).mp
    have hab' := Ideal.pow_le_pow_right hen hab
    convert (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ e).add_mem hab' hb using 1 <;>
      simp only [map_sub, map_one] <;> ring
  have has : algebraMap (𝓞 F) (v.adicCompletion F) a ∈ s := by
    apply hγ
    apply Valued.v.restrict_lt_iff_lt_embedding.mpr
    change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a - (b : v.adicCompletion F)) < _
    exact ((completed_power_criterion F v _ n).mp hab).trans_lt hsmall
  refine ⟨⟨algebraMap (𝓞 F) (v.adicCompletion F) a, ?_⟩, has⟩
  exact ⟨integralElementLocalUnit F v a ha, ⟨a, ha, haf, hpos, hav, rfl⟩, rfl⟩

theorem frequency_local_component_trivial_on_conductor
    (F : Type) [Field F] [NumberField F]
    (omega : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (delta : (v.adicCompletion F)ˣ →ₜ* ℂˣ)
    (hlocal : IsFrequencyLocalComponent F omega v delta)
    (x : (v.adicCompletion F)ˣ)
    (hx : CRTLocalHigherUnits F v (idealPrimeExponent v.asIdeal omega.conductor) x) :
    delta x = 1 := by
  let s : Set (v.adicCompletion F)ˣ := {u | ∃ (a : 𝓞 F) (ha : a ≠ 0),
    a - 1 ∈ omega.conductor ∧ (∀ φ : F →+* ℝ, 0 < φ (a : F)) ∧
    a ∉ v.asIdeal ∧ u = integralElementLocalUnit F v a ha}
  have heq : Set.EqOn delta (fun _ => 1) s := by
    rintro u ⟨a, ha, hacong, hpos, hav, rfl⟩
    apply Units.ext
    have hfactor := conductor_eq_primePart_mul_away F v omega.conductor omega.conductor_ne_zero
    have hacong' : a - 1 ∈ idealAwayPrimePart F v omega.conductor := by
      rw [hfactor] at hacong
      exact Ideal.mul_le_right hacong
    rw [hlocal a ha hacong', away_span_eq_of_not_mem F v a ha hav,
      omega.character.map_span' a ha hacong hpos, inv_one]
    rfl
  exact heq.closure delta.continuous continuous_const
    (higherUnits_mem_closure_positive_congruence F v omega.conductor omega.conductor_ne_zero x hx)

private theorem exponent_zero_of_coprime
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (f : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (hcop : v.asIdeal ⊔ f = ⊤) : idealPrimeExponent v.asIdeal f = 0 := by
  classical
  rw [idealPrimeExponent, Multiset.count_eq_zero, mem_normalizedFactors_iff hf]
  rintro ⟨_, hd⟩
  have heq : v.asIdeal ⊔ f = v.asIdeal := sup_eq_left.mpr (Ideal.dvd_iff_le.mp hd)
  exact v.isPrime.ne_top (heq.symm.trans hcop)

private theorem higherUnits_zero_of_norm_one
    (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ)
    (hx : ‖(x : v.adicCompletion F)‖ = 1) : CRTLocalHigherUnits F v 0 x := by
  have hv : Valued.v (x : v.adicCompletion F) = 1 :=
    Valued.toNormedField.norm_eq_one_iff.mp hx
  let a : v.adicCompletionIntegers F := ⟨x,
    (v.mem_adicCompletionIntegers _ F).mpr hv.le⟩
  have ha : IsUnit a :=
    (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
      (R := 𝓞 F) (K := F) (v := v) (a := a)).mpr hv
  rw [CRTLocalHigherUnits_zero_iff]
  refine ⟨ha.unit, ?_⟩
  apply Units.ext
  change ((ha.unit : v.adicCompletionIntegers F) : v.adicCompletion F) = _
  rw [ha.unit_spec]

theorem frequency_local_component_uniformizer
    (F : Type) [Field F] [NumberField F]
    (omega : PrimitiveFrequencyCharacter F) (v : HeightOneSpectrum (𝓞 F))
    (delta : (v.adicCompletion F)ˣ →ₜ* ℂˣ)
    (hlocal : IsFrequencyLocalComponent F omega v delta)
    (hcop : v.asIdeal ⊔ omega.conductor = ⊤)
    (pi : (v.adicCompletion F)ˣ)
    (hpi : ‖(pi : v.adicCompletion F)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹) :
    omega.character v.asIdeal = (delta pi : ℂ) := by
  classical
  have he : idealPrimeExponent v.asIdeal omega.conductor = 0 :=
    exponent_zero_of_coprime F v _ omega.conductor_ne_zero hcop
  have hfaway : idealAwayPrimePart F v omega.conductor = omega.conductor := by
    have hf := conductor_eq_primePart_mul_away F v omega.conductor omega.conductor_ne_zero
    simpa only [he, pow_zero, one_mul] using hf.symm
  obtain ⟨p, hp⟩ := v.intValuation_exists_uniformizer
  obtain ⟨d, hdp, hdf⟩ := Conductor.LocalCertification.exists_integral_away_congruent
    F v omega.conductor 2 p
  rw [show Conductor.Raw.idealAwayPrimePart F v omega.conductor = omega.conductor from hfaway] at hdf
  have hmod0 : v.asIdeal ^ 2 * omega.conductor ≠ ⊥ :=
    mul_ne_zero (pow_ne_zero _ v.ne_bot) omega.conductor_ne_zero
  obtain ⟨a, had, hpos⟩ := positive_representative F (v.asIdeal ^ 2 * omega.conductor) hmod0 d
  have hap : a - p ∈ v.asIdeal ^ 2 := by
    convert (v.asIdeal ^ 2).add_mem (Ideal.mul_le_left had) hdp using 1 <;> ring
  have haf : a - 1 ∈ omega.conductor := by
    convert omega.conductor.add_mem (Ideal.mul_le_right had) hdf using 1 <;> ring
  have haVal : v.intValuation a = WithZero.exp (-1) := by
    apply (v.intValuation.map_eq_of_sub_lt ?_).trans hp
    apply lt_of_le_of_lt ((v.intValuation_le_pow_iff_mem (a - p) 2).mpr hap)
    rw [hp, WithZero.exp_lt_exp]
    norm_num
  have ha : a ≠ 0 := by
    intro hz
    have hn : WithZero.exp (-1) ≠ (0 : WithZero (Multiplicative ℤ)) := WithZero.coe_ne_zero
    exact hn (by simpa only [hz, map_zero] using haVal.symm)
  have hspan0 : Ideal.span {a} ≠ ⊥ := by simpa [Ideal.span_singleton_eq_bot] using ha
  have hae : idealPrimeExponent v.asIdeal (Ideal.span {a}) = 1 := by
    have hval := v.intValuation_eq_exp_neg_multiplicity ha
    rw [haVal, WithZero.exp_inj, neg_inj] at hval
    change idealPrimeExponent v.asIdeal (Ideal.span {a}) = 1
    rw [idealPrimeExponent, v.count_normalizedFactors_eq_multiplicity hspan0]
    omega
  let u := integralElementLocalUnit F v a ha
  have hunorm : ‖(u : v.adicCompletion F)‖ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    change ‖FinitePlace.embedding v (a : F)‖ = _
    rw [FinitePlace.norm_embedding']
    have hval : v.valuation F (a : F) = WithZero.exp (-1) :=
      (v.valuation_of_algebraMap a).trans haVal
    rw [hval]
    simp [WithZeroMulInt.toNNReal]
  have heqdelta : delta (pi / u) = 1 := by
    apply frequency_local_component_trivial_on_conductor F omega v delta hlocal
    rw [he]
    apply higherUnits_zero_of_norm_one F v
    rw [Units.val_div_eq_div_val, norm_div, hpi, hunorm]
    apply div_self
    exact inv_ne_zero (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  have hdelta : delta pi = delta u := by
    rw [map_div] at heqdelta
    exact div_eq_one.mp heqdelta
  rw [hdelta]
  have hacong : a - 1 ∈ idealAwayPrimePart F v omega.conductor := by
    rw [hfaway]
    exact haf
  have hvalue := hlocal a ha hacong
  have hprincipal := omega.character.map_span' a ha haf hpos
  have hfactor := conductor_eq_primePart_mul_away F v (Ideal.span {a}) hspan0
  rw [hae, pow_one] at hfactor
  rw [hfactor, omega.character.map_mul'] at hprincipal
  exact (eq_inv_of_mul_eq_one_left hprincipal).trans hvalue.symm

theorem sprime_compatibility_of_frequency_local_components
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (omega : PrimitiveFrequencyCharacter F)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hlocal : ∀ v : {v // v ∈ A.Sf},
      ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
        delta.toMonoidHom = sigma.2 v ∧
          IsFrequencyLocalComponent F omega v.val delta) :
    FixedSInjectivity.SPrimeCompatibility A omega.conductor omega.character sigma := by
  intro v
  obtain ⟨delta, hdelta, hcomp⟩ := hlocal v
  constructor
  · intro x hx
    rw [← hdelta]
    exact frequency_local_component_trivial_on_conductor F omega v.val delta hcomp x hx
  constructor
  · intro k hk
    obtain ⟨x, hx, hne⟩ :=
      frequency_local_component_nontrivial_below_conductor F omega v.val delta hcomp k hk
    refine ⟨x, hx, ?_⟩
    rw [← hdelta]
    exact hne
  · intro hcop pi hpi
    rw [← hdelta]
    exact frequency_local_component_uniformizer F omega v.val delta hcomp hcop pi hpi

end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Moduli.ExteriorCRTIdelicCongruence
section






section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

open scoped NumberField Classical
open NumberField IsDedekindDomain RayClassBridge
open ClassFieldTheory.GlobalClassFieldComparison

noncomputable section

private theorem exp_zero_iff (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    idealPrimeExponent v.asIdeal I = 0 ↔ ¬ I ≤ v.asIdeal := by
  rw [idealPrimeExponent, Multiset.count_eq_zero,
    UniqueFactorizationMonoid.mem_normalizedFactors_iff hI]
  simp [v.prime, Ideal.dvd_iff_le]

private theorem exp_mul (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealPrimeExponent v.asIdeal (I * J) =
      idealPrimeExponent v.asIdeal I + idealPrimeExponent v.asIdeal J := by
  simp [idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.count_add]

private theorem le_pow_exp (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    I ≤ v.asIdeal ^ idealPrimeExponent v.asIdeal I := by
  rw [← Ideal.dvd_iff_le, pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI]
  simp [idealPrimeExponent]

private theorem ratio_higher (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hav : a ∉ v.asIdeal) (hbv : b ∉ v.asIdeal) (k : ℕ)
    (hab : a - b ∈ v.asIdeal ^ k) :
    integralElementLocalUnit F v a ha / integralElementLocalUnit F v b hb ∈
      RayClass.localHigherUnitGroup v k := by
  let aa : v.adicCompletionIntegers F := algebraMap _ _ a
  let bb : v.adicCompletionIntegers F := algebraMap _ _ b
  have hua : IsUnit aa := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) a) = 1
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
    exact (v.valuedAdicCompletion_eq_valuation' (K := F) (a : F)).trans
      (v.valuation_eq_one_iff_notMem.mpr hav)
  have hub : IsUnit bb := by
    rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    change Valued.v (algebraMap (𝓞 F) (v.adicCompletion F) b) = 1
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)]
    exact (v.valuedAdicCompletion_eq_valuation' (K := F) (b : F)).trans
      (v.valuation_eq_one_iff_notMem.mpr hbv)
  change _ ∈ ClassFieldTheory.rayLocalHigherUnitGroup v k
  rw [ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff]
  refine ⟨hua.unit / hub.unit, ?_, ?_⟩
  · change Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom
        (hua.unit / hub.unit) = _
    rw [map_div]
    have haeq : Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom hua.unit =
        integralElementLocalUnit F v a ha := by
      apply Units.ext
      change (↑hua.unit : v.adicCompletionIntegers F).val = _
      rw [hua.unit_spec]
      rfl
    have hbeq : Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom hub.unit =
        integralElementLocalUnit F v b hb := by
      apply Units.ext
      change (↑hub.unit : v.adicCompletionIntegers F).val = _
      rw [hub.unit_spec]
      rfl
    rw [haeq, hbeq]
  · have hmem : aa - bb ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ^ k := by
      simpa only [aa, bb, map_sub] using (CRT_completed_power_mem_iff F v (a - b) k).mpr hab
    have heq : ((hua.unit / hub.unit : (v.adicCompletionIntegers F)ˣ) :
        v.adicCompletionIntegers F) - 1 = (aa - bb) * ↑(hub.unit⁻¹) := by
      simp only [div_eq_mul_inv, Units.val_mul, hua.unit_spec]
      have hbi : bb * (↑(hub.unit⁻¹) : v.adicCompletionIntegers F) = 1 := by
        simpa only [hub.unit_spec] using hub.unit.mul_inv
      rw [sub_mul, hbi]
    rw [heq]
    exact Ideal.mul_mem_right _ _ hmem

theorem crt_removed_ratio_mem_primeTo
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (f fS qO : Ideal (𝓞 F)) (hf : f ≠ ⊥)
    (hsplit : FixedSResidue.ConductorSplit A f fS qO)
    (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0)
    (haunit : IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
      (algebraMap (𝓞 F) A.R a)))
    (hba : b - a ∈ qO) (hbS : b - 1 ∈ fS) :
    IdeleGroup.principalIdele F
        (Units.mk0 (a : F) (by exact_mod_cast ha) /
          Units.mk0 (b : F) (by exact_mod_cast hb)) /
      (∏ v : {v // v ∈ A.Sf}, IdeleGroup.finitePlaceIdele v.val
        (integralElementLocalUnit F v.val a ha)) ∈
      RayClass.idelePrimeToModulusSubgroup
        (rayClassModulusToOriginal F (narrowIdealModulus F f hf)) := by
  classical
  let m := rayClassModulusToOriginal F (narrowIdealModulus F f hf)
  have hme (v : HeightOneSpectrum (𝓞 F)) : m.finitePart v = idealPrimeExponent v.asIdeal f :=
    M_finitePart F f hf v
  have haqo : Ideal.span {a} ⊔ qO = ⊤ := by
    have hmap : Ideal.map (algebraMap (𝓞 F) A.R) (Ideal.span {a} ⊔ qO) = ⊤ := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have hu := Ideal.span_singleton_eq_top.mpr haunit
      have hh := congrArg (Ideal.comap (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO))) hu
      rw [← Set.image_singleton, ← Ideal.map_span, Ideal.comap_map_quotientMk,
        Ideal.comap_top] at hh
      simpa only [FixedSResidue.residueModulus, sup_comm] using hh
    have hh := congrArg (fun I : Ideal A.R => I.under (𝓞 F)) hmap
    rw [SIntegerLocalization.under_map_exterior A.Sf (Ideal.span {a} ⊔ qO) (by
      change (Ideal.span {a} ⊔ qO) ⊔ A.cS = ⊤
      rw [sup_assoc, hsplit.2.2.2.2.2, sup_top_eq])] at hh
    simpa only [Ideal.comap_top] using hh
  have hinsert (v : HeightOneSpectrum (𝓞 F)) :
      IdeleGroup.finiteComponent v
        (∏ w : {w // w ∈ A.Sf}, IdeleGroup.finitePlaceIdele w.val
          (integralElementLocalUnit F w.val a ha)) =
      if v ∈ A.Sf then integralElementLocalUnit F v a ha else 1 := by
    rw [map_prod]
    by_cases hv : v ∈ A.Sf
    · rw [if_pos hv]
      rw [Finset.prod_eq_single (⟨v, hv⟩ : {w // w ∈ A.Sf})]
      · exact IdeleGroup.finitePlaceIdele_finiteComponent_same v _
      · intro w _ hne
        exact IdeleGroup.finitePlaceIdele_finiteComponent_of_ne _ _ _ (by
          intro he; apply hne; exact Subtype.ext he.symm)
      · simp
    · rw [if_neg hv]
      apply Finset.prod_eq_one
      intro w _
      exact IdeleGroup.finitePlaceIdele_finiteComponent_of_ne _ _ _ (by
        intro he; exact hv (he ▸ w.property))
  have hprincipal (c : 𝓞 F) (hc : c ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
      IdeleGroup.finiteComponent v (IdeleGroup.principalIdele F
        (Units.mk0 (c : F) (by exact_mod_cast hc))) = integralElementLocalUnit F v c hc := by
    apply Units.ext
    rfl
  let z := IdeleGroup.principalIdele F
      (Units.mk0 (a : F) (by exact_mod_cast ha) / Units.mk0 (b : F) (by exact_mod_cast hb)) /
    (∏ w : {w // w ∈ A.Sf}, IdeleGroup.finitePlaceIdele w.val
      (integralElementLocalUnit F w.val a ha))
  constructor
  · change z.1 ∈ m.infiniteCongruenceSubgroup
    rw [RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff_local]
    intro w
    rw [RayClass.Modulus.localInfiniteCongruenceSubgroup_of_not_isReal m w
      (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place w))]
    trivial
  · intro v hv
    change z.2 v ∈ RayClass.localHigherUnitGroup v (m.finitePart v)
    rw [← IdeleGroup.finiteComponent_apply]
    dsimp only [z]
    rw [map_div, map_div, map_div, hprincipal a ha v, hprincipal b hb v, hinsert, hme]
    have hpos : idealPrimeExponent v.asIdeal f ≠ 0 := by
      rw [← hme]
      exact Finsupp.mem_support_iff.mp hv
    by_cases hvs : v ∈ A.Sf
    · rw [if_pos hvs]
      have hcS : A.cS ≤ v.asIdeal := by
        change A.Sf.prod (fun w => w.asIdeal) ≤ v.asIdeal
        exact Ideal.prod_le_inf.trans (Finset.inf_le hvs)
      have hq0 : idealPrimeExponent v.asIdeal qO = 0 := by
        apply (exp_zero_iff F v qO hsplit.2.2.1).mpr
        intro hq
        exact v.isPrime.ne_top (top_le_iff.mp (hsplit.2.2.2.2.2 ▸ sup_le hq hcS))
      have hexp : idealPrimeExponent v.asIdeal f = idealPrimeExponent v.asIdeal fS := by
        rw [hsplit.2.2.2.1, exp_mul F v fS qO hsplit.2.1 hsplit.2.2.1, hq0, add_zero]
      have hbpow : b - 1 ∈ v.asIdeal ^ idealPrimeExponent v.asIdeal f := by
        rw [hexp]
        exact le_pow_exp F v fS hsplit.2.1 hbS
      have hbv : b ∉ v.asIdeal := by
        intro hbmem
        have hpowle := Ideal.pow_le_self (I := v.asIdeal) hpos
        have h1 := v.asIdeal.sub_mem hbmem (hpowle hbpow)
        have : (1 : 𝓞 F) ∈ v.asIdeal := by simpa using h1
        exact v.isPrime.ne_top (v.asIdeal.eq_top_iff_one.mpr this)
      have hhigh := integral_unit_mem_higherUnits F v b hb hbv _ hbpow
      have hbmem : integralElementLocalUnit F v b hb ∈ RayClass.localHigherUnitGroup v
          (idealPrimeExponent v.asIdeal f) := by
        change _ ∈ ClassFieldTheory.rayLocalHigherUnitGroup v _
        rwa [ClassFieldTheory.mem_rayLocalHigherUnitGroup_iff]
      convert (RayClass.localHigherUnitGroup v (idealPrimeExponent v.asIdeal f)).inv_mem hbmem using 1
      simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hvs, div_one]
      have hs0 : idealPrimeExponent v.asIdeal fS = 0 := by
        apply (exp_zero_iff F v fS hsplit.2.1).mpr
        exact fun hs => hvs (hsplit.2.2.2.2.1 v hs)
      have hexp : idealPrimeExponent v.asIdeal f = idealPrimeExponent v.asIdeal qO := by
        rw [hsplit.2.2.2.1, exp_mul F v fS qO hsplit.2.1 hsplit.2.2.1, hs0, zero_add]
      have hqle : qO ≤ v.asIdeal := by
        by_contra hn
        exact hpos (hexp.trans ((exp_zero_iff F v qO hsplit.2.2.1).mpr hn))
      have hav : a ∉ v.asIdeal := by
        intro hamem
        have hspan : Ideal.span {a} ≤ v.asIdeal := Ideal.span_singleton_le_iff_mem _ |>.mpr hamem
        exact v.isPrime.ne_top (top_le_iff.mp (haqo ▸ sup_le hspan hqle))
      have hbv : b ∉ v.asIdeal := by
        intro hbmem
        exact hav (by
          have := v.asIdeal.sub_mem hbmem (hqle hba)
          simpa using this)
      apply ratio_higher F v a b ha hb hav hbv
      rw [hexp]
      exact le_pow_exp F v qO hsplit.2.2.1 (by simpa only [neg_sub] using qO.neg_mem hba)

end
end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

end

section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

open scoped NumberField Classical
open NumberField IsDedekindDomain RayClassBridge

noncomputable section

theorem removed_principal_integral_ratio_ideal
    (F : Type) [Field F] [NumberField F]
    (x : Fˣ) (s : IdeleGroup F) (b : 𝓞 F) (hb : b ≠ 0) :
    IdeleGroup.fractionalIdeal
        (IdeleGroup.principalIdele F
          (x / Units.mk0 (b : F) (by exact_mod_cast hb)) / s) =
      IdeleGroup.fractionalIdeal (IdeleGroup.principalIdele F x / s) /
        integralUnit F (Ideal.span {b}) (by simpa using hb) := by

  have hkey :
      toPrincipalIdeal (𝓞 F) F (Units.mk0 (b : F) (by exact_mod_cast hb)) =
        integralUnit F (Ideal.span {b}) (by simpa using hb) := by
    refine Units.ext ?_
    rw [coe_toPrincipalIdeal, RayClassBridge.integralUnit_val,
      FractionalIdeal.coeIdeal_span_singleton, Units.val_mk0]

  simp only [map_div, IdeleGroup.fractionalIdeal_principalIdele, hkey]
  rw [div_div, div_div, mul_comm]

end
end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

end

section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

open scoped NumberField Classical
open NumberField IsDedekindDomain UniqueFactorizationMonoid

noncomputable section

private theorem count_nf (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {I : Ideal (𝓞 F)} (hI : I ≠ 0) :
    FractionalIdeal.count F v (I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (idealPrimeExponent v.asIdeal I : ℤ) := by
 rw [FractionalIdeal.count_coe F v hI]
 unfold idealPrimeExponent
 congr 1
 open Associates in
 rw [factors_mk _ hI, count_some (irreducible_mk.mpr v.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, map_subtype_coe_factors',
    factors_eq_normalizedFactors, ← Multiset.count_map_eq_count' _ _ (mk_injective (M := Ideal (𝓞 F)))]

theorem exterior_removed_idele_ideal
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (a : 𝓞 F) (ha : a ≠ 0) (e : A.Exterior)
    (he : Ideal.span {algebraMap (𝓞 F) A.R a} = A.extendIdeal e)
    (z : _root_.IdeleGroup F)
    (hzS : ∀ v ∈ A.Sf, IdeleGroup.finiteComponent v z = 1)
    (hzext : ∀ v, v ∉ A.Sf → IdeleGroup.finiteComponent v z =
      integralElementLocalUnit F v a ha) :
    IdeleGroup.fractionalIdeal z = RayClassBridge.integralUnit F e.val e.property.1 := by
  apply FractionalIdealGroup.ext_count
  intro v
  have hc : FractionalIdeal.count F v
      (IdeleGroup.fractionalIdeal z : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
      (FiniteIdeleGroup.localOrder v (IdeleGroup.finiteComponent v z)).toAdd := by
    change FractionalIdeal.count F v
      (((FractionalIdealGroup.factorization (K := F)) (FiniteIdeleGroup.valuationVector z.2) :
        FractionalIdealGroup F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = _
    rw [FractionalIdealGroup.count_factorization, FiniteIdeleGroup.valuationVector_apply]
    rfl
  rw [hc]
  change _ = FractionalIdeal.count F v (e.val : FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  rw [count_nf F v e.property.1]
  by_cases hv : v ∈ A.Sf
  · rw [hzS v hv]
    have hcop := (A.exterior_iff ⟨e.val, e.property.1⟩).mp e.property.2 v hv
    have hn : v.asIdeal ∉ normalizedFactors e.val := by
      intro hn
      have hd := Ideal.dvd_iff_le.mp ((mem_normalizedFactors_iff e.property.1).mp hn).2
      exact v.isPrime.ne_top (top_le_iff.mp (hcop ▸ sup_le hd le_rfl))
    simp [idealPrimeExponent, Multiset.count_eq_zero.mpr hn]
  · rw [hzext v hv, FiniteIdeleGroup.localOrder_apply]
    have hval := SIntegerLocalization.generator_completion_valuation A.Sf e.val e.property.1
      (algebraMap (𝓞 F) A.R a)
      ((FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne ha) he
      (Units.mk0 (a : F) (by exact_mod_cast ha)) rfl v hv
    change Valued.v (algebraMap F (v.adicCompletion F) (a : F)) = _ at hval
    change -WithZero.log (Valued.v (algebraMap F (v.adicCompletion F) (a : F))) = _
    rw [hval, WithZero.log_exp, neg_neg]

open RayClassBridge ClassFieldTheory.GlobalClassFieldComparison

theorem finite_component_eq_idelic
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (omega : PrimitiveFrequencyCharacter F)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hlocal : ∀ v : {v // v ∈ A.Sf},
      ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
        delta.toMonoidHom = sigma.2 v ∧ IsFrequencyLocalComponent F omega v.val delta)
    (v : {v // v ∈ A.Sf}) (u : (v.val.adicCompletion F)ˣ) :
    sigma.2 v u = ideleClassCharacter F
      (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12)
      omega.conductor omega.conductor_ne_zero omega.character
      (IdeleGroup.finitePlaceIdeleClass v.val u) := by
  let hc := primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  obtain ⟨delta, hdelta, hspec⟩ := hlocal v
  have hcan : Conductor.Raw.IsFrequencyLocalComponent F omega v.val
      (Conductor.canonicalFrequencyLocalCharacter F hc omega v.val) :=
    Conductor.LocalTwistSteps.idelic_restriction_is_raw_local_component F hc omega
      v.val _ (by intro u; rfl)
  have heq := Conductor.LocalTwistSteps.raw_local_component_unique F omega v.val
    delta (Conductor.canonicalFrequencyLocalCharacter F hc omega v.val) hspec hcan
  rw [← hdelta, heq]
  rfl

def finiteDiagonalIdele
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F) (x : Fˣ) :
    IdeleGroup F :=
  ∏ v : {v // v ∈ A.Sf}, IdeleGroup.finitePlaceIdele v.val
    (ClassFieldTheory.finitePlaceUnitEmbedding v.val x)

theorem localInverseProduct_eq_finiteDiagonal
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (omega : PrimitiveFrequencyCharacter F)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hinfinite : ∀ w : InfinitePlace F, sigma.1 w = 1)
    (hlocal : ∀ v : {v // v ∈ A.Sf},
      ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
        delta.toMonoidHom = sigma.2 v ∧ IsFrequencyLocalComponent F omega v.val delta)
    (n : FixedSResidue.NonzeroSInteger A) :
    FixedSResidue.localInverseProduct A sigma n =
      ((ideleClassCharacter F
        (primitive12_totallyComplex F A.zeta12 A.primitive_zeta12)
        omega.conductor omega.conductor_ne_zero omega.character
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
          (finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n))) : ℂ))⁻¹ := by
  simp only [FixedSResidue.localInverseProduct, hinfinite, MonoidHom.one_apply,
    Units.val_one, inv_one, Finset.prod_const_one, one_mul,
    finiteDiagonalIdele, map_prod, Units.coe_prod, Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  rw [finite_component_eq_idelic F A omega sigma hlocal v]
  rfl

theorem primeTo_idele_evaluation (F : Type) [Field F] [NumberField F] (hc : NumberField.IsTotallyComplex F)
 (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m)
 (a : IdeleGroup F) (ha : a ∈ RayClass.idelePrimeToModulusSubgroup
  (rayClassModulusToOriginal F (narrowIdealModulus F m hm))) :
 ideleClassCharacter F hc m hm η (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a) =
 fractionalCharacter F m hm η
   ⟨IdeleGroup.fractionalIdeal a, RayClass.fractionalIdeal_mem_primeToModulusIdeals _ a ha⟩ := by
 let M := narrowIdealModulus F m hm
 let M' := rayClassModulusToOriginal F M
 let A : RayClass.idelePrimeToModulusSubgroup M' := ⟨a,ha⟩
 let I : ClassFieldTheory.rayClassPrimeToIdeals M :=
   ⟨IdeleGroup.fractionalIdeal a, RayClass.fractionalIdeal_mem_primeToModulusIdeals _ a ha⟩
 have he : rayClassGroupEquivOriginalIdele F M
     (QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo M) I) =
       QuotientGroup.mk' M'.congruenceSubgroup
         (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a) := by
   apply (RayClass.rayClassGroupEquivIdealRayClassGroup M').injective
   simp only [rayClassGroupEquivOriginalIdele, MulEquiv.trans_apply,
      MulEquiv.apply_symm_apply]
   have hI : rayClassGroupEquivOriginal F M
       (QuotientGroup.mk' (ClassFieldTheory.rayPrincipalIdealSubgroupInPrimeTo M) I) =
       RayClass.idealRayProjection M' A := by
     rfl
   rw [hI]
   symm
   rw [RayClass.rayClassGroupEquivIdealRayClassGroup, MulEquiv.trans_apply,
     MulEquiv.trans_apply]
   have hproj : RayClass.rayClassGroupEquivIdeleQuotient M'
       (QuotientGroup.mk' M'.congruenceSubgroup
         (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a)) =
       RayClass.primeToRayClassProjection M' A := by
     rfl
   rw [hproj, ← RayClass.quotientRaySubgroupEquivIdeleRayQuotient_mk,
     MulEquiv.symm_apply_apply, RayClass.quotientRaySubgroupEquivIdealRayClassGroup_mk]
   exact (MulEquiv.apply_symm_apply _ _).symm
 change rayCharacter F hc m hm η
   ((rayClassGroupEquivOriginalIdele F M).symm
     (QuotientGroup.mk' M'.congruenceSubgroup
       (QuotientGroup.mk' (IdeleGroup.principalSubgroup F) a))) = _
 rw [← he, MulEquiv.symm_apply_apply]
 exact DFunLike.congr_fun (rayCharacter_comp_quotient F hc m hm η) I

theorem principal_ratio_transfer
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (omega : PrimitiveFrequencyCharacter F)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hinfinite : ∀ w : InfinitePlace F, sigma.1 w = 1)
    (hlocal : ∀ v : {v // v ∈ A.Sf},
      ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
        delta.toMonoidHom = sigma.2 v ∧ IsFrequencyLocalComponent F omega v.val delta)
    (n : FixedSResidue.NonzeroSInteger A) (y : Fˣ)
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hcI : I ⊔ omega.conductor = ⊤) (hcJ : J ⊔ omega.conductor = ⊤)
    (hprime :
      IdeleGroup.principalIdele F (FixedSResidue.fieldUnit A n / y) /
        finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n) ∈
      RayClass.idelePrimeToModulusSubgroup
        (rayClassModulusToOriginal F
          (narrowIdealModulus F omega.conductor omega.conductor_ne_zero)))
    (hideal :
      IdeleGroup.fractionalIdeal
        (IdeleGroup.principalIdele F (FixedSResidue.fieldUnit A n / y) /
          finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n)) =
        integralUnit F I hI / integralUnit F J hJ) :
    omega.character I = FixedSResidue.localInverseProduct A sigma n * omega.character J := by
  let hc := primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
  let z := IdeleGroup.principalIdele F (FixedSResidue.fieldUnit A n / y) /
    finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n)
  have heval := primeTo_idele_evaluation F hc omega.conductor
    omega.conductor_ne_zero omega.character z hprime
  have heq : (⟨IdeleGroup.fractionalIdeal z,
      RayClass.fractionalIdeal_mem_primeToModulusIdeals _ z hprime⟩ :
      ClassFieldTheory.rayClassPrimeToIdeals
        (narrowIdealModulus F omega.conductor omega.conductor_ne_zero)) =
      integralPrimeTo F omega.conductor omega.conductor_ne_zero I hI hcI /
        integralPrimeTo F omega.conductor omega.conductor_ne_zero J hJ hcJ := by
    apply Subtype.ext
    exact hideal
  rw [heq] at heval
  have hprin : QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
      (IdeleGroup.principalIdele F (FixedSResidue.fieldUnit A n / y)) = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨_, rfl⟩
  have hzclass : QuotientGroup.mk' (IdeleGroup.principalSubgroup F) z =
      (QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
        (finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n)))⁻¹ := by
    change QuotientGroup.mk' (IdeleGroup.principalSubgroup F) (_ / _) = _
    rw [map_div, hprin, one_div]
  rw [hzclass, map_inv, map_div] at heval
  have hval := congrArg (fun u : ℂˣ => (u : ℂ)) heval
  rw [Units.val_inv_eq_inv_val, Units.val_div_eq_div_val,
    fractionalCharacter_integral, fractionalCharacter_integral,
    ← localInverseProduct_eq_finiteDiagonal F A omega sigma hinfinite hlocal n] at hval
  have hJval : omega.character J ≠ 0 :=
    (rayClassCharacter_ne_zero_iff F omega.conductor omega.character J).mpr ⟨hJ, hcJ⟩
  exact (div_eq_iff hJval).mp hval.symm

theorem sFiniteInsertion_component (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
  (x : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
  IdeleGroup.finiteComponent v
    (∏ w : {w // w ∈ A.Sf}, IdeleGroup.finitePlaceIdele w.val
      (ClassFieldTheory.finitePlaceUnitEmbedding w.val x)) =
    if v ∈ A.Sf then ClassFieldTheory.finitePlaceUnitEmbedding v x else 1 := by
  rw [map_prod]
  by_cases hv : v ∈ A.Sf
  · rw [if_pos hv]
    rw [Finset.prod_eq_single (⟨v, hv⟩ : {w // w ∈ A.Sf})]
    · exact IdeleGroup.finitePlaceIdele_finiteComponent_same v _
    · intro w hw hne
      apply IdeleGroup.finitePlaceIdele_finiteComponent_of_ne
      intro he
      exact hne (Subtype.ext he.symm)
    · simp
  · rw [if_neg hv]
    apply Finset.prod_eq_one
    intro w hw
    apply IdeleGroup.finitePlaceIdele_finiteComponent_of_ne
    intro he
    exact hv (he ▸ w.property)

theorem s_removed_principal_ideal (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
  (a : 𝓞 F) (ha : a ≠ 0) (e : A.Exterior)
  (he : Ideal.span {algebraMap (𝓞 F) A.R a} = A.extendIdeal e) :
  IdeleGroup.fractionalIdeal
    (IdeleGroup.principalIdele F (Units.mk0 (a : F) (by exact_mod_cast ha)) /
      ∏ w : {w // w ∈ A.Sf}, IdeleGroup.finitePlaceIdele w.val
        (integralElementLocalUnit F w.val a ha)) =
    RayClassBridge.integralUnit F e.val e.property.1 := by
  let x : Fˣ := Units.mk0 (a : F) (by exact_mod_cast ha)
  have hu (v : HeightOneSpectrum (𝓞 F)) :
      integralElementLocalUnit F v a ha = ClassFieldTheory.finitePlaceUnitEmbedding v x := by
    apply Units.ext
    rfl
  simp_rw [hu]
  apply exterior_removed_idele_ideal F A a ha e he
  · intro v hv
    rw [map_div, sFiniteInsertion_component, if_pos hv]
    have hp : IdeleGroup.finiteComponent v (IdeleGroup.principalIdele F x) =
      ClassFieldTheory.finitePlaceUnitEmbedding v x := by
      apply Units.ext
      rfl
    rw [hp, div_self']
  · intro v hv
    rw [map_div, sFiniteInsertion_component, if_neg hv, div_one, hu]
    apply Units.ext
    rfl

private theorem unit_quotient_coprime {R : Type*} [CommRing R]
    (q : Ideal R) (x : R) :
    IsUnit (Ideal.Quotient.mk q x) ↔ Ideal.span {x} ⊔ q = ⊤ := by
  constructor
  · intro h
    have he : Ideal.map (Ideal.Quotient.mk q) (Ideal.span {x} ⊔ q) = ⊤ := by
      simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton,
        Ideal.map_quotient_self, sup_bot_eq]
      exact Ideal.span_singleton_eq_top.mpr h
    have hh := congrArg (Ideal.comap (Ideal.Quotient.mk q)) he
    rw [Ideal.comap_map_quotientMk, Ideal.comap_top, sup_left_comm, sup_idem] at hh
    exact hh
  · intro hc
    have hh := congrArg (Ideal.map (Ideal.Quotient.mk q)) hc
    simpa only [Ideal.map_sup, Ideal.map_top, Ideal.map_quotient_self,
      sup_bot_eq, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] using hh

private theorem exterior_map_top_reflect
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (J : Ideal (𝓞 F)) (hJ : J ⊔ A.cS = ⊤)
    (hmap : Ideal.map (algebraMap (𝓞 F) A.R) J = ⊤) : J = ⊤ := by
  have h := congrArg (fun I : Ideal A.R => I.under (𝓞 F)) hmap
  rw [SIntegerLocalization.under_map_exterior A.Sf J hJ] at h
  simpa only [Ideal.comap_top] using h

private theorem exterior_coprime_supported
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (J : Ideal (𝓞 F)) (hJ0 : J ≠ ⊥) (hJ : J ⊔ A.cS = ⊤)
    (fS : Ideal (𝓞 F))
    (hsupp : ∀ v : HeightOneSpectrum (𝓞 F), fS ≤ v.asIdeal → v ∈ A.Sf) :
    J ⊔ fS = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (J ⊔ fS) hne
  have hM0 : M ≠ ⊥ := ne_bot_of_le_ne_bot hJ0 (le_sup_left.trans hle)
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, hM0⟩
  have hv : v ∈ A.Sf := hsupp v (le_sup_right.trans hle)
  have hc : A.cS ≤ M := by
    change A.Sf.prod (fun w => w.asIdeal) ≤ v.asIdeal
    exact (Ideal.prod_le_inf : A.Sf.prod (fun w => w.asIdeal) ≤ A.Sf.inf (fun w => w.asIdeal)).trans
      (Finset.inf_le hv)
  have htop : (⊤ : Ideal (𝓞 F)) ≤ M := by
    rw [← hJ]
    exact sup_le (le_sup_left.trans hle) hc
  exact hM.ne_top (top_unique htop)

theorem integral_exterior_crt_coprime
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (f fS qO : Ideal (𝓞 F)) (hsplit : FixedSResidue.ConductorSplit A f fS qO)
    (a b : 𝓞 F) (hb : b ≠ 0)
    (haunit : IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
      (algebraMap (𝓞 F) A.R a)))
    (hba : b - a ∈ qO) (hbS : b - 1 ∈ fS)
    (hbext : Ideal.span {b} ⊔ A.cS = ⊤)
    (e : A.Exterior)
    (he : Ideal.span {algebraMap (𝓞 F) A.R a} = A.extendIdeal e) :
    e.val ⊔ f = ⊤ ∧ Ideal.span {b} ⊔ f = ⊤ := by
  have heq : e.val ⊔ qO = ⊤ := by
    apply exterior_map_top_reflect F A _ (by rw [sup_assoc, sup_left_comm, e.property.2, sup_top_eq])
    rw [Ideal.map_sup]
    change A.extendIdeal e ⊔ FixedSResidue.residueModulus A qO = ⊤
    rw [← he]
    exact (unit_quotient_coprime _ _).mp haunit
  have hbunit : IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
      (algebraMap (𝓞 F) A.R b)) := by
    have hcong : Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
        (algebraMap (𝓞 F) A.R b) = Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
        (algebraMap (𝓞 F) A.R a) := by
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ hba
    rw [hcong]
    exact haunit
  have hbq : Ideal.span {b} ⊔ qO = ⊤ := by
    apply exterior_map_top_reflect F A _ (by rw [sup_assoc, sup_left_comm, hbext, sup_top_eq])
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    exact (unit_quotient_coprime _ _).mp hbunit
  have hes : e.val ⊔ fS = ⊤ := exterior_coprime_supported F A e.val e.property.1
    e.property.2 fS hsplit.2.2.2.2.1
  have hbs : Ideal.span {b} ⊔ fS = ⊤ :=
    RayClassBridge.span_add_modulus_eq_top_of_sub_one_mem F fS b hbS
  rw [hsplit.2.2.2.1]
  exact ⟨Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr hes).mul_right
      (Ideal.isCoprime_iff_sup_eq.mpr heq)),
    Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr hbs).mul_right
      (Ideal.isCoprime_iff_sup_eq.mpr hbq))⟩

theorem integral_exterior_crt_transfer
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (omega : PrimitiveFrequencyCharacter F) (fS qO : Ideal (𝓞 F))
    (hsplit : FixedSResidue.ConductorSplit A omega.conductor fS qO)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hinfinite : ∀ w : InfinitePlace F, sigma.1 w = 1)
    (hlocal : ∀ v : {v // v ∈ A.Sf},
      ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
        delta.toMonoidHom = sigma.2 v ∧
          IsFrequencyLocalComponent F omega v.val delta)
    (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0)
    (haunit : IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
      (algebraMap (𝓞 F) A.R a)))
    (hba : b - a ∈ qO) (hbS : b - 1 ∈ fS)
    (hbext : Ideal.span {b} ⊔ A.cS = ⊤)
    (e : A.Exterior)
    (he : Ideal.span {algebraMap (𝓞 F) A.R a} = A.extendIdeal e) :
    omega.character e.val =
      FixedSResidue.localInverseProduct A sigma
        ⟨algebraMap (𝓞 F) A.R a,
          (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne ha⟩ *
        omega.character (Ideal.span {b}) := by
  let n : FixedSResidue.NonzeroSInteger A :=
    ⟨algebraMap (𝓞 F) A.R a,
      (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne ha⟩
  let x : Fˣ := Units.mk0 (a : F) (by exact_mod_cast ha)
  let y : Fˣ := Units.mk0 (b : F) (by exact_mod_cast hb)
  have hnx : FixedSResidue.fieldUnit A n = x := by
    apply Units.ext
    rfl
  have hs : finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n) =
      ∏ v : {v // v ∈ A.Sf}, IdeleGroup.finitePlaceIdele v.val
        (integralElementLocalUnit F v.val a ha) := by
    rw [hnx]
    unfold finiteDiagonalIdele
    apply Finset.prod_congr rfl
    intro v hv
    congr 1
    apply Units.ext
    rfl
  obtain ⟨hcI, hcJ⟩ := integral_exterior_crt_coprime F A omega.conductor fS qO
    hsplit a b hb haunit hba hbS hbext e he
  have hprime :
      IdeleGroup.principalIdele F (FixedSResidue.fieldUnit A n / y) /
        finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n) ∈
      RayClass.idelePrimeToModulusSubgroup
        (rayClassModulusToOriginal F
          (narrowIdealModulus F omega.conductor omega.conductor_ne_zero)) := by
    rw [hs, hnx]
    exact crt_removed_ratio_mem_primeTo F A omega.conductor fS qO
      omega.conductor_ne_zero hsplit a b ha hb haunit hba hbS
  have hideal :
      IdeleGroup.fractionalIdeal
        (IdeleGroup.principalIdele F (FixedSResidue.fieldUnit A n / y) /
          finiteDiagonalIdele F A (FixedSResidue.fieldUnit A n)) =
        integralUnit F e.val e.property.1 /
          integralUnit F (Ideal.span {b}) (by simpa using hb) := by
    rw [hs, hnx]
    rw [removed_principal_integral_ratio_ideal F x _ b hb]
    rw [s_removed_principal_ideal F A a ha e he]
  exact principal_ratio_transfer F A omega sigma hinfinite hlocal n y
    e.val (Ideal.span {b}) e.property.1 (by simpa using hb) hcI hcJ hprime hideal

end
end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.ExteriorResidueCharacters
section






section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

open scoped NumberField Classical
open NumberField IsDedekindDomain

theorem integral_residue_congr_iff
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (qO : Ideal (𝓞 F)) (hq : qO ≠ ⊥) (hcop : qO ⊔ A.cS = ⊤)
    (a b : 𝓞 F) :
    Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
        (algebraMap (𝓞 F) A.R a) =
      Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
        (algebraMap (𝓞 F) A.R b) ↔ a - b ∈ qO := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
  change a - b ∈ (FixedSResidue.residueModulus A qO).under (𝓞 F) ↔ _
  rw [FixedSResidue.residueModulus,
    SIntegerLocalization.under_map_exterior A.Sf qO hcop]

end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

end

section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]

private lemma unit_iff_span_sup {R : Type*} [CommRing R] (I : Ideal R) (x : R) :
    IsUnit (Ideal.Quotient.mk I x) ↔ Ideal.span {x} ⊔ I = ⊤ := by
  rw [isUnit_iff_exists_inv, Ideal.eq_top_iff_one]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hm : x * z - 1 ∈ I := Ideal.Quotient.eq.mp (by simpa using hy)
    have hx : x * z ∈ Ideal.span {x} ⊔ I :=
      Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨z, rfl⟩)
    have hd : x * z - 1 ∈ Ideal.span {x} ⊔ I := Ideal.mem_sup_right hm
    simpa using (Ideal.span {x} ⊔ I).sub_mem hx hd
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨Ideal.Quotient.mk I z, ?_⟩
    have hh := congrArg (Ideal.Quotient.mk I) hab
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hb] using hh

private lemma exists_ne_zero_sub_mem {R : Type*} [CommRing R] [Nontrivial R]
    (I : Ideal R) (hI : I ≠ ⊥) (a : R) : ∃ b : R, b ≠ 0 ∧ b - a ∈ I := by
  by_cases ha : a = 0
  · obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨x, hx0, by rw [ha, sub_zero]; exact hxI⟩
  · exact ⟨a, ha, by simp⟩

private lemma coprime_of_support (A : SArithmeticData F) (fS qO : Ideal (𝓞 F))
    (hfS : fS ≠ ⊥)
    (hsupp : ∀ v : HeightOneSpectrum (𝓞 F), fS ≤ v.asIdeal → v ∈ A.Sf)
    (hcop : qO ⊔ A.cS = ⊤) : IsCoprime qO fS := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal (qO ⊔ fS) h
  have hfM : fS ≤ M := le_trans le_sup_right hle
  have hMb : M ≠ ⊥ := by
    intro h0
    exact hfS (le_bot_iff.mp (h0 ▸ hfM))
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hMmax.isPrime, hMb⟩
  have hvSf : v ∈ A.Sf := hsupp v (by simpa [v] using hfM)
  have hcSM : A.cS ≤ M := by
    have hdvd : M ∣ A.cS := by
      simpa [SArithmeticData.cS, v] using
        Finset.dvd_prod_of_mem (fun v' : HeightOneSpectrum (𝓞 F) => v'.asIdeal) hvSf
    exact Ideal.dvd_iff_le.mp hdvd
  have hle' : qO ⊔ A.cS ≤ M := sup_le (le_trans le_sup_left hle) hcSM
  rw [hcop] at hle'
  exact hMmax.ne_top (top_le_iff.mp hle')

theorem exists_exterior_crt_representative
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (f fS qO : Ideal (𝓞 F))
    (hsplit : FixedSResidue.ConductorSplit A f fS qO) (a : 𝓞 F) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ b - a ∈ qO ∧ b - 1 ∈ fS ∧
      Ideal.span {b} ⊔ A.cS = ⊤ := by
  obtain ⟨hf, hfS, hqO, hfac, hsupp, hcS⟩ := hsplit
  by_cases hm : fS * A.cS = ⊤
  ·
    have hfStop : fS = ⊤ := top_le_iff.mp (hm ▸ Ideal.mul_le_left)
    have hcStop : A.cS = ⊤ := top_le_iff.mp (hm ▸ Ideal.mul_le_right)
    obtain ⟨b, hb0, hba⟩ := exists_ne_zero_sub_mem qO hqO a
    exact ⟨b, hb0, hba, by rw [hfStop]; exact Submodule.mem_top, by rw [hcStop, sup_top_eq]⟩
  ·
    have hcop_fS : IsCoprime qO fS := coprime_of_support A fS qO hfS hsupp hcS
    have hcop_cS : IsCoprime qO A.cS := Ideal.isCoprime_iff_sup_eq.mpr hcS
    have hcop : IsCoprime qO (fS * A.cS) := hcop_fS.mul_right hcop_cS

    let I : Fin 2 → Ideal (𝓞 F) := ![qO, fS * A.cS]
    have hpair : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hij
          | exact hcop
          | exact hcop.symm
    obtain ⟨b, hb⟩ := Ideal.exists_forall_sub_mem_ideal (I := I) hpair (x := ![a, 1])
    have hba : b - a ∈ qO := by simpa [I] using hb 0
    have hbm : b - 1 ∈ fS * A.cS := by simpa [I] using hb 1
    have hbS : b - 1 ∈ fS := Ideal.mul_le_left hbm
    have hbcS : b - 1 ∈ A.cS := Ideal.mul_le_right hbm

    have hb0 : b ≠ 0 := by
      intro hb0
      have h1 : (1 : 𝓞 F) ∈ fS * A.cS := by
        have : -(1 : 𝓞 F) ∈ fS * A.cS := by simpa [hb0] using hbm
        simpa using neg_mem this
      exact hm ((fS * A.cS).eq_top_iff_one.mpr h1)
    have hspan : Ideal.span {b} ⊔ A.cS = ⊤ := by
      rw [← unit_iff_span_sup A.cS b]
      have h1 : Ideal.Quotient.mk A.cS b = Ideal.Quotient.mk A.cS 1 :=
        Ideal.Quotient.eq.mpr (by simpa using hbcS)
      rw [h1, map_one]
      exact isUnit_one
    exact ⟨b, hb0, hba, hbS, hspan⟩

end

end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter.ExteriorCharacterSteps

end

section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section
set_option maxHeartbeats 800000
variable {F : Type} [Field F] [NumberField F]

def inverseLocalCharacter (A : SArithmeticData F) (sigma : FixedSResidue.FullLocalCharacters A) :
    Fˣ →* ℂˣ where
  toFun x := (∏ w : InfinitePlace F, (sigma.1 w ((A.diagonal x).1 w))⁻¹) *
    ∏ v : {v // v ∈ A.Sf}, (sigma.2 v ((A.diagonal x).2 v))⁻¹
  map_one' := by simp
  map_mul' := by
    intro x y
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_inv_rev,
      Finset.prod_mul_distrib]
    ac_rfl

theorem localInverseProduct_eq (A : SArithmeticData F)
    (sigma : FixedSResidue.FullLocalCharacters A) (n : FixedSResidue.NonzeroSInteger A) :
    FixedSResidue.localInverseProduct A sigma n =
      (inverseLocalCharacter A sigma (FixedSResidue.fieldUnit A n) : ℂ) := by
  simp [FixedSResidue.localInverseProduct, inverseLocalCharacter]

theorem localInverseProduct_ne_zero (A : SArithmeticData F)
    (sigma : FixedSResidue.FullLocalCharacters A) (n : FixedSResidue.NonzeroSInteger A) :
    FixedSResidue.localInverseProduct A sigma n ≠ 0 := by
  rw [localInverseProduct_eq]
  exact Units.ne_zero _

theorem localInverseProduct_mul (A : SArithmeticData F)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (n m : FixedSResidue.NonzeroSInteger A) :
    FixedSResidue.localInverseProduct A sigma ⟨n.val * m.val, mul_ne_zero n.property m.property⟩ =
      FixedSResidue.localInverseProduct A sigma n * FixedSResidue.localInverseProduct A sigma m := by
  have hfield : FixedSResidue.fieldUnit A ⟨n.val * m.val, mul_ne_zero n.property m.property⟩ =
      FixedSResidue.fieldUnit A n * FixedSResidue.fieldUnit A m := by
    apply Units.ext
    rfl
  simp only [localInverseProduct_eq, hfield, map_mul, Units.val_mul]

def numeratorExterior (A : SArithmeticData F) (n : FixedSResidue.NonzeroSInteger A) :
    A.Exterior := A.exteriorIdealEquiv.symm
      ⟨Ideal.span {n.val}, Ideal.span_singleton_eq_bot.not.mpr n.property⟩

theorem numeratorExterior_generates (A : SArithmeticData F)
    (n : FixedSResidue.NonzeroSInteger A) :
    A.extendIdeal (numeratorExterior A n) = Ideal.span {n.val} := by
  exact congrArg Subtype.val (A.exteriorIdealEquiv.apply_symm_apply _)

theorem numeratorExterior_unique (A : SArithmeticData F)
    (n : FixedSResidue.NonzeroSInteger A) (a : A.Exterior)
    (ha : Ideal.span {n.val} = A.extendIdeal a) : numeratorExterior A n = a := by
  apply A.exteriorIdealEquiv.injective
  apply Subtype.ext
  exact (numeratorExterior_generates A n).trans ha

theorem numeratorExterior_mul (A : SArithmeticData F)
    (n m : FixedSResidue.NonzeroSInteger A) :
    (numeratorExterior A ⟨n.val * m.val, mul_ne_zero n.property m.property⟩).val =
      (numeratorExterior A n).val * (numeratorExterior A m).val := by
  have hcopn : IsCoprime (numeratorExterior A n).val A.cS :=
    Ideal.isCoprime_iff_sup_eq.mpr (numeratorExterior A n).property.2
  have hcopm : IsCoprime (numeratorExterior A m).val A.cS :=
    Ideal.isCoprime_iff_sup_eq.mpr (numeratorExterior A m).property.2
  have hcop : (numeratorExterior A n).val * (numeratorExterior A m).val ⊔ A.cS = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp (hcopn.mul_left hcopm)
  have hne : (numeratorExterior A n).val * (numeratorExterior A m).val ≠ ⊥ :=
    mul_ne_zero (numeratorExterior A n).property.1 (numeratorExterior A m).property.1
  let a : A.Exterior := ⟨(numeratorExterior A n).val * (numeratorExterior A m).val, hne, hcop⟩
  have ha : Ideal.span {n.val * m.val} = A.extendIdeal a := by
    change _ = Ideal.map _ (_ * _)
    rw [Ideal.map_mul]
    change _ = A.extendIdeal (numeratorExterior A n) * A.extendIdeal (numeratorExterior A m)
    rw [numeratorExterior_generates A n, numeratorExterior_generates A m]
    exact (Ideal.span_singleton_mul_span_singleton n.val m.val).symm
  have hh := numeratorExterior_unique A
    (⟨n.val * m.val, mul_ne_zero n.property m.property⟩ : FixedSResidue.NonzeroSInteger A) a ha
  exact congrArg (fun b : A.Exterior => b.val) hh

def exteriorCoefficient (A : SArithmeticData F) (f : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (sigma : FixedSResidue.FullLocalCharacters A)
    (n : FixedSResidue.NonzeroSInteger A) : ℂ :=
  omega (numeratorExterior A n).val / FixedSResidue.localInverseProduct A sigma n

theorem exteriorCoefficient_mul (A : SArithmeticData F) (f : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (sigma : FixedSResidue.FullLocalCharacters A)
    (n m : FixedSResidue.NonzeroSInteger A) :
    exteriorCoefficient A f omega sigma ⟨n.val*m.val, mul_ne_zero n.property m.property⟩ =
      exteriorCoefficient A f omega sigma n * exteriorCoefficient A f omega sigma m := by
  simp only [exteriorCoefficient, numeratorExterior_mul, omega.map_mul', localInverseProduct_mul]
  exact div_mul_div_comm _ _ _ _ |>.symm

theorem exteriorCoefficient_one (A : SArithmeticData F) (f : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (sigma : FixedSResidue.FullLocalCharacters A) :
    exteriorCoefficient A f omega sigma ⟨1, one_ne_zero⟩ = 1 := by
  have hn : (numeratorExterior A ⟨1, one_ne_zero⟩).val = ⊤ := by
    let a : A.Exterior := ⟨⊤, top_ne_bot, by simp⟩
    have ha : Ideal.span {(1 : A.R)} = A.extendIdeal a := by
      simp [a, SArithmeticData.extendIdeal, Ideal.map_top]
    have hh := numeratorExterior_unique A ⟨1, one_ne_zero⟩ a ha
    exact congrArg (fun b : A.Exterior => b.val) hh
  have hfield : FixedSResidue.fieldUnit A ⟨1, one_ne_zero⟩ = 1 := by
    apply Units.ext
    rfl
  simp only [exteriorCoefficient, hn, omega.map_top', localInverseProduct_eq,
    hfield, map_one, Units.val_one, div_one]

theorem exterior_coprime_sfactor (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (hsplit : FixedSResidue.ConductorSplit A f fS qO) (a : A.Exterior) :
    a.val ⊔ fS = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (a.val ⊔ fS) hne
  have hM0 : M ≠ ⊥ := ne_bot_of_le_ne_bot a.property.1 (le_sup_left.trans hle)
  let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, hM0⟩
  have hv : v ∈ A.Sf := hsplit.2.2.2.2.1 v (le_sup_right.trans hle)
  have hc : A.cS ≤ M := by
    change A.Sf.prod (fun w => w.asIdeal) ≤ v.asIdeal
    exact (Ideal.prod_le_inf : A.Sf.prod (fun w => w.asIdeal) ≤ A.Sf.inf (fun w => w.asIdeal)).trans
      (Finset.inf_le hv)
  have htop : (⊤ : Ideal (𝓞 F)) ≤ M := by
    rw [← a.property.2]
    exact sup_le (le_sup_left.trans hle) hc
  exact hM.ne_top (top_unique htop)

theorem exterior_character_eq_zero_iff (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (hsplit : FixedSResidue.ConductorSplit A f fS qO)
    (a : A.Exterior) : omega a.val = 0 ↔ a.val ⊔ qO ≠ ⊤ := by
  rw [omega.eq_zero_iff']
  simp only [a.property.1, false_or]
  have hs : IsCoprime a.val fS := Ideal.isCoprime_iff_sup_eq.mpr (exterior_coprime_sfactor A f fS qO hsplit a)
  have he : a.val ⊔ f = ⊤ ↔ a.val ⊔ qO = ⊤ := by
    rw [hsplit.2.2.2.1]
    constructor
    · intro h
      exact top_unique (h.symm.le.trans (sup_le_sup_left Ideal.mul_le_right _))
    · intro h
      exact Ideal.isCoprime_iff_sup_eq.mp (hs.mul_right (Ideal.isCoprime_iff_sup_eq.mpr h))
  exact not_congr he

theorem exteriorCoefficient_nonunit (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (hsplit : FixedSResidue.ConductorSplit A f fS qO)
    (sigma : FixedSResidue.FullLocalCharacters A) (n : FixedSResidue.NonzeroSInteger A)
    (hn : ¬ IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO) n.val)) :
    exteriorCoefficient A f omega sigma n = 0 := by
  have hz : omega (numeratorExterior A n).val = 0 := by
    rw [exterior_character_eq_zero_iff A f fS qO omega hsplit]
    intro hc
    apply hn
    have hsup : Ideal.span {n.val} ⊔ FixedSResidue.residueModulus A qO = ⊤ := by
      have hh := congrArg (Ideal.map (algebraMap (𝓞 F) A.R)) hc
      rw [← numeratorExterior_generates A n]
      simpa only [Ideal.map_sup, Ideal.map_top, SArithmeticData.extendIdeal,
        FixedSResidue.residueModulus] using hh
    have hm := congrArg (Ideal.map (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO))) hsup
    simp only [Ideal.map_sup, Ideal.map_top, Ideal.map_quotient_self, sup_bot_eq,
      Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at hm
    exact hm
  simp [exteriorCoefficient, hz]

theorem exists_residue_character_of_coefficient (A : SArithmeticData F) (q : Ideal A.R)
    (c : A.R → ℂ) (hone : c 1 = 1) (hmul : ∀ x y, c (x*y) = c x * c y)
    (hfiber : ∀ x y, Ideal.Quotient.mk q x = Ideal.Quotient.mk q y → c x = c y)
    (hzero : ∀ x, ¬ IsUnit (Ideal.Quotient.mk q x) → c x = 0) :
    ∃ lam : FixedSResidue.ResidueCharacter A q,
      ∀ x, FixedSResidue.residueZeroExtension A q lam (Ideal.Quotient.mk q x) = c x := by
  let rep : A.R ⧸ q → A.R := fun x => (Ideal.Quotient.mk_surjective x).choose
  have hrep (x : A.R ⧸ q) : Ideal.Quotient.mk q (rep x) = x :=
    (Ideal.Quotient.mk_surjective x).choose_spec
  let chi : MulChar (A.R ⧸ q) ℂ :=
    { toFun := fun x => c (rep x)
      map_one' := by
        exact (hfiber _ 1 (by simpa using hrep 1)).trans hone
      map_mul' := by
        intro x y
        calc
          c (rep (x*y)) = c (rep x * rep y) := hfiber _ _ (by simp [hrep])
          _ = c (rep x) * c (rep y) := hmul _ _
      map_nonunit' := by
        intro x hx
        exact hzero _ (by simpa only [hrep] using hx) }
  refine ⟨chi.toUnitHom, ?_⟩
  intro x
  have he : MulChar.ofUnitHom chi.toUnitHom = chi := MulChar.equivToUnitHom.symm_apply_apply chi
  change MulChar.ofUnitHom chi.toUnitHom (Ideal.Quotient.mk q x) = c x
  rw [he]
  exact hfiber _ _ (hrep _)

theorem exists_exterior_residue_character_of_coefficient_congr
    (A : SArithmeticData F) (f fS qO : Ideal (𝓞 F))
    (omega : RayClassCharacter F f) (hsplit : FixedSResidue.ConductorSplit A f fS qO)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hcongr : ∀ n m : FixedSResidue.NonzeroSInteger A,
      Ideal.Quotient.mk (FixedSResidue.residueModulus A qO) n.val =
        Ideal.Quotient.mk (FixedSResidue.residueModulus A qO) m.val →
      exteriorCoefficient A f omega sigma n = exteriorCoefficient A f omega sigma m) :
    ∃ lam : FixedSResidue.ResidueCharacter A (FixedSResidue.residueModulus A qO),
      FixedSResidue.ExteriorDecomposition A f omega sigma (FixedSResidue.residueModulus A qO) lam := by
  let q := FixedSResidue.residueModulus A qO
  suffices hres : ∃ lam : FixedSResidue.ResidueCharacter A q,
      ∀ n : FixedSResidue.NonzeroSInteger A,
        FixedSResidue.residueZeroExtension A q lam (Ideal.Quotient.mk q n.val) =
          exteriorCoefficient A f omega sigma n by
    obtain ⟨lam, hlam⟩ := hres
    refine ⟨lam, ?_⟩
    intro a n hn
    have he := numeratorExterior_unique A n a hn
    rw [hlam]
    change omega a.val = FixedSResidue.localInverseProduct A sigma n *
      (omega (numeratorExterior A n).val / FixedSResidue.localInverseProduct A sigma n)
    rw [he]
    exact (mul_div_cancel₀ _ (localInverseProduct_ne_zero A sigma n)).symm
  by_cases htop : q = ⊤
  · have hcongrTop : ∀ n m : FixedSResidue.NonzeroSInteger A,
        exteriorCoefficient A f omega sigma n = exteriorCoefficient A f omega sigma m := by
      intro n m
      apply hcongr
      change Ideal.Quotient.mk q n.val = Ideal.Quotient.mk q m.val
      rw [htop]
      exact Subsingleton.elim _ _
    rw [htop]
    refine ⟨1, ?_⟩
    intro n
    rw [FixedSResidue.residueZeroExtension_top]
    exact ((hcongrTop n ⟨1, one_ne_zero⟩).trans (exteriorCoefficient_one A f omega sigma)).symm
  have hzero : ¬ IsUnit (Ideal.Quotient.mk q (0 : A.R)) := by
    rw [map_zero, isUnit_zero_iff]
    intro h
    apply htop
    apply (Ideal.eq_top_iff_one q).mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h.symm)
  let c : A.R → ℂ := fun x => if hx : x = 0 then 0 else
    exteriorCoefficient A f omega sigma ⟨x, hx⟩
  have hc (n : FixedSResidue.NonzeroSInteger A) : c n.val = exteriorCoefficient A f omega sigma n := by
    simp [c, n.property]
  have hc0 : c 0 = 0 := by simp [c]
  have hcunit : ∀ x, ¬ IsUnit (Ideal.Quotient.mk q x) → c x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · simpa [hx0] using hc0
    · rw [hc ⟨x, hx0⟩]
      exact exteriorCoefficient_nonunit A f fS qO omega hsplit sigma ⟨x, hx0⟩ hx
  have hcmul : ∀ x y, c (x*y) = c x * c y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx, hc0]
    by_cases hy : y = 0
    · simp [hy, hc0]
    rw [hc ⟨x*y, mul_ne_zero hx hy⟩, hc ⟨x,hx⟩, hc ⟨y,hy⟩]
    exact exteriorCoefficient_mul A f omega sigma ⟨x,hx⟩ ⟨y,hy⟩
  have hcfiber : ∀ x y, Ideal.Quotient.mk q x = Ideal.Quotient.mk q y → c x = c y := by
    intro x y hxy
    by_cases hx : x = 0
    · subst x
      rw [hc0, hcunit y (by rw [← hxy]; exact hzero)]
    by_cases hy : y = 0
    · subst y
      rw [hcunit x (by rw [hxy]; exact hzero), hc0]
    rw [hc ⟨x,hx⟩, hc ⟨y,hy⟩]
    exact hcongr ⟨x,hx⟩ ⟨y,hy⟩ hxy
  obtain ⟨lam, hlam⟩ := exists_residue_character_of_coefficient A q c
    (by rw [hc ⟨1,one_ne_zero⟩]; exact exteriorCoefficient_one A f omega sigma)
    hcmul hcfiber hcunit
  exact ⟨lam, fun n => (hlam n.val).trans (hc n)⟩

theorem numeratorExterior_eq_top_of_isUnit (A : SArithmeticData F)
    (n : FixedSResidue.NonzeroSInteger A) (hn : IsUnit n.val) :
    (numeratorExterior A n).val = ⊤ := by
  let a : A.Exterior := ⟨⊤, top_ne_bot, by simp⟩
  have ha : Ideal.span {n.val} = A.extendIdeal a := by
    simpa [a, SArithmeticData.extendIdeal, Ideal.map_top,
      Ideal.span_singleton_eq_top] using hn
  exact congrArg (fun b : A.Exterior => b.val) (numeratorExterior_unique A n a ha)

theorem exteriorCoefficient_ne_zero_of_isUnit (A : SArithmeticData F)
    (f : Ideal (𝓞 F)) (omega : RayClassCharacter F f)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (n : FixedSResidue.NonzeroSInteger A) (hn : IsUnit n.val) :
    exteriorCoefficient A f omega sigma n ≠ 0 := by
  rw [exteriorCoefficient, numeratorExterior_eq_top_of_isUnit A n hn, omega.map_top']
  exact div_ne_zero one_ne_zero (localInverseProduct_ne_zero A sigma n)

theorem exists_common_integral_numerators (A : SArithmeticData F)
    (n m : FixedSResidue.NonzeroSInteger A) :
    ∃ (d : FixedSResidue.NonzeroSInteger A) (a b : 𝓞 F),
      IsUnit d.val ∧ a ≠ 0 ∧ b ≠ 0 ∧
      algebraMap (𝓞 F) A.R a = d.val * n.val ∧
      algebraMap (𝓞 F) A.R b = d.val * m.val := by
  obtain ⟨N, a, ha⟩ := SIntegerLocalization.exists_denominator_power A.Sf n.val
  obtain ⟨M, b, hb⟩ := SIntegerLocalization.exists_denominator_power A.Sf m.val
  let t := SIntegerLocalization.denominator A.Sf
  let d : A.R := algebraMap (𝓞 F) A.R (t ^ (N + M))
  have ht : IsUnit (algebraMap (𝓞 F) A.R t) := by
    letI := SIntegerLocalization.isLocalization_away A.Sf
    exact IsLocalization.Away.algebraMap_isUnit t
  have hd : IsUnit d := by simpa only [d, map_pow] using ht.pow (N+M)
  have hd0 : d ≠ 0 := hd.ne_zero
  have har : algebraMap (𝓞 F) A.R (t^M*a) = d*n.val := by
    apply Subtype.ext
    change algebraMap (𝓞 F) F (t^M*a) = algebraMap (𝓞 F) F (t^(N+M)) * (n.val : F)
    rw [map_mul, map_pow, ha, map_pow, pow_add]
    ring
  have hbr : algebraMap (𝓞 F) A.R (t^N*b) = d*m.val := by
    apply Subtype.ext
    change algebraMap (𝓞 F) F (t^N*b) = algebraMap (𝓞 F) F (t^(N+M)) * (m.val : F)
    rw [map_mul, map_pow, hb, map_pow, pow_add]
    ring
  refine ⟨⟨d, hd0⟩, t^M*a, t^N*b, hd, ?_, ?_, har, hbr⟩
  · intro ha0
    rw [ha0, map_zero] at har
    exact mul_ne_zero hd0 n.property har.symm
  · intro hb0
    rw [hb0, map_zero] at hbr
    exact mul_ne_zero hd0 m.property hbr.symm

theorem exteriorCoefficient_congr_of_integral_congr (A : SArithmeticData F)
    (f : Ideal (𝓞 F)) (omega : RayClassCharacter F f)
    (sigma : FixedSResidue.FullLocalCharacters A) (q : Ideal A.R)
    (hcongr : ∀ (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0),
      Ideal.Quotient.mk q (algebraMap (𝓞 F) A.R a) =
        Ideal.Quotient.mk q (algebraMap (𝓞 F) A.R b) →
      exteriorCoefficient A f omega sigma
        ⟨algebraMap (𝓞 F) A.R a, (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne ha⟩ =
      exteriorCoefficient A f omega sigma
        ⟨algebraMap (𝓞 F) A.R b, (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne hb⟩) :
    ∀ n m : FixedSResidue.NonzeroSInteger A,
      Ideal.Quotient.mk q n.val = Ideal.Quotient.mk q m.val →
      exteriorCoefficient A f omega sigma n = exteriorCoefficient A f omega sigma m := by
  intro n m hnm
  obtain ⟨d, a, b, hd, ha, hb, han, hbm⟩ := exists_common_integral_numerators A n m
  have hab : Ideal.Quotient.mk q (algebraMap (𝓞 F) A.R a) =
      Ideal.Quotient.mk q (algebraMap (𝓞 F) A.R b) := by rw [han, hbm, map_mul, map_mul, hnm]
  have he := hcongr a b ha hb hab
  have hea : (⟨algebraMap (𝓞 F) A.R a,
      (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne ha⟩ : FixedSResidue.NonzeroSInteger A) =
      ⟨d.val*n.val, mul_ne_zero d.property n.property⟩ := Subtype.ext han
  have heb : (⟨algebraMap (𝓞 F) A.R b,
      (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne hb⟩ : FixedSResidue.NonzeroSInteger A) =
      ⟨d.val*m.val, mul_ne_zero d.property m.property⟩ := Subtype.ext hbm
  rw [hea, heb, exteriorCoefficient_mul, exteriorCoefficient_mul] at he
  exact mul_left_cancel₀ (exteriorCoefficient_ne_zero_of_isUnit A f omega sigma d hd) he

end

theorem exists_exterior_residue_character
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (omega : PrimitiveFrequencyCharacter F)
    (fS qO : Ideal (𝓞 F))
    (hsplit : FixedSResidue.ConductorSplit A omega.conductor fS qO)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hinfinite : ∀ w : InfinitePlace F, sigma.1 w = 1)
    (hlocal : ∀ v : {v // v ∈ A.Sf},
      ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
        delta.toMonoidHom = sigma.2 v ∧
          IsFrequencyLocalComponent F omega v.val delta) :
    ∃ lam : FixedSResidue.ResidueCharacter A (FixedSResidue.residueModulus A qO),
      FixedSResidue.ExteriorDecomposition A omega.conductor omega.character sigma
        (FixedSResidue.residueModulus A qO) lam := by
  apply exists_exterior_residue_character_of_coefficient_congr A omega.conductor fS qO
    omega.character hsplit sigma
  apply exteriorCoefficient_congr_of_integral_congr
  intro a b ha hb hab
  let n : FixedSResidue.NonzeroSInteger A :=
    ⟨algebraMap (𝓞 F) A.R a, (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne ha⟩
  let m : FixedSResidue.NonzeroSInteger A :=
    ⟨algebraMap (𝓞 F) A.R b, (FaithfulSMul.algebraMap_injective (𝓞 F) A.R).ne hb⟩
  change exteriorCoefficient A omega.conductor omega.character sigma n =
    exteriorCoefficient A omega.conductor omega.character sigma m
  by_cases hn : IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO) n.val)
  · have hm : IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO) m.val) := by
      change IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
        (algebraMap (𝓞 F) A.R b))
      rw [← hab]
      exact hn
    have habO : a - b ∈ qO :=
      (ExteriorCharacterSteps.integral_residue_congr_iff F A qO
        hsplit.2.2.1 hsplit.2.2.2.2.2 a b).mp hab
    obtain ⟨c, hc, hca, hcS, hcext⟩ :=
      ExteriorCharacterSteps.exists_exterior_crt_representative F A
        omega.conductor fS qO hsplit a
    have hcb : c - b ∈ qO := by
      simpa only [sub_add_sub_cancel] using qO.add_mem hca habO
    have hna := ExteriorCharacterSteps.integral_exterior_crt_transfer F A omega fS qO
      hsplit sigma hinfinite hlocal a c ha hc hn hca hcS hcext
      (numeratorExterior A n) (numeratorExterior_generates A n).symm
    have hmb := ExteriorCharacterSteps.integral_exterior_crt_transfer F A omega fS qO
      hsplit sigma hinfinite hlocal b c hb hc hm hcb hcS hcext
      (numeratorExterior A m) (numeratorExterior_generates A m).symm
    change omega.character (numeratorExterior A n).val =
      FixedSResidue.localInverseProduct A sigma n * omega.character (Ideal.span {c}) at hna
    change omega.character (numeratorExterior A m).val =
      FixedSResidue.localInverseProduct A sigma m * omega.character (Ideal.span {c}) at hmb
    rw [exteriorCoefficient, exteriorCoefficient, hna, hmb]
    rw [mul_div_cancel_left₀ _ (localInverseProduct_ne_zero A sigma n),
      mul_div_cancel_left₀ _ (localInverseProduct_ne_zero A sigma m)]
  · have hm : ¬ IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO) m.val) := by
      change ¬ IsUnit (Ideal.Quotient.mk (FixedSResidue.residueModulus A qO)
        (algebraMap (𝓞 F) A.R b))
      rw [← hab]
      exact hn
    rw [exteriorCoefficient_nonunit A omega.conductor fS qO omega.character hsplit sigma n hn,
      exteriorCoefficient_nonunit A omega.conductor fS qO omega.character hsplit sigma m hm]

end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

end

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.PrimitiveResidueFibers
section








section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

open scoped NumberField
open NumberField IsDedekindDomain

theorem exists_conductor_split
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) :
    ∃ fS qO : Ideal (𝓞 F), FixedSResidue.ConductorSplit A f fS qO := by
  classical

  let g : HeightOneSpectrum (𝓞 F) → Ideal (𝓞 F) := fun v => v.maxPowDividing f
  have hgfin : (Function.mulSupport g).Finite := Ideal.hasFiniteMulSupport hf
  let M : Finset (HeightOneSpectrum (𝓞 F)) := hgfin.toFinset
  have hMsupp : Function.mulSupport g ⊆ (M : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v hv; exact hgfin.mem_toFinset.mpr hv
  have hfac : ∏ v ∈ M, g v = f := by
    rw [← Ideal.finprod_heightOneSpectrum_factorization hf]
    exact (finprod_eq_prod_of_mulSupport_subset g hMsupp).symm

  let fS : Ideal (𝓞 F) := ∏ v ∈ M.filter (fun v => v ∈ A.Sf), g v
  let qO : Ideal (𝓞 F) := ∏ v ∈ M.filter (fun v => v ∉ A.Sf), g v
  have hsplit : f = fS * qO := by
    rw [← hfac]
    exact (Finset.prod_filter_mul_prod_filter_not M (fun v => v ∈ A.Sf) g).symm
  have hne : fS * qO ≠ ⊥ := by rw [← hsplit]; exact hf
  have hfS : fS ≠ ⊥ := fun h => hne (Ideal.mul_eq_bot.mpr (Or.inl h))
  have hqO : qO ≠ ⊥ := fun h => hne (Ideal.mul_eq_bot.mpr (Or.inr h))

  have hsupp : ∀ v : HeightOneSpectrum (𝓞 F), fS ≤ v.asIdeal → v ∈ A.Sf := by
    intro v hvle
    have hdvd : v.asIdeal ∣ fS := Ideal.dvd_iff_le.mpr hvle
    have hprime : Prime v.asIdeal := v.prime
    obtain ⟨v', hv'mem, hv'dvd⟩ := (Prime.dvd_finsetProd_iff hprime g).mp hdvd
    have hv'Sf : v' ∈ A.Sf := (Finset.mem_filter.mp hv'mem).2
    have hv'dvd' : v.asIdeal ∣ v'.asIdeal := by
      apply hprime.dvd_of_dvd_pow
      simpa [g, IsDedekindDomain.HeightOneSpectrum.maxPowDividing] using hv'dvd
    have hle : v'.asIdeal ≤ v.asIdeal := Ideal.dvd_iff_le.mp hv'dvd'
    have heq : v'.asIdeal = v.asIdeal := v'.isMaximal.eq_of_le v.isMaximal.ne_top hle
    have hv'v : v' = v := HeightOneSpectrum.ext heq
    rwa [hv'v] at hv'Sf

  have hqOsup : qO ⊔ A.cS = ⊤ := by
    apply Ideal.prod_sup_eq_top (I := A.cS) (s := M.filter (fun v => v ∉ A.Sf)) (J := g)
    intro v hv
    have hvnot : v ∉ A.Sf := (Finset.mem_filter.mp hv).2
    apply Ideal.sup_prod_eq_top (I := g v) (s := A.Sf) (J := fun v' => v'.asIdeal)
    intro v' hv'
    have hne' : v ≠ v' := fun h => hvnot (h ▸ hv')
    have hcop := HeightOneSpectrum.isCoprime_pow_of_ne v v' hne'
      ((Associates.mk v.asIdeal).count (Associates.mk f).factors) 1
    simpa [g, IsDedekindDomain.HeightOneSpectrum.maxPowDividing, pow_one] using
      Ideal.isCoprime_iff_sup_eq.mp hcop
  exact ⟨fS, qO, hf, hfS, hqO, hsplit, hsupp, hqOsup⟩

end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

end

section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

open scoped NumberField
open NumberField IsDedekindDomain FixedSResidue

variable {F : Type} [Field F] [NumberField F]

private theorem exponent_zero_iff (v : HeightOneSpectrum (𝓞 F))
    (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) :
    idealPrimeExponent v.asIdeal f = 0 ↔ v.asIdeal ⊔ f = ⊤ := by
  rw [idealPrimeExponent, Multiset.count_eq_zero]
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff hf]
  simp only [v.prime, true_and, Ideal.dvd_iff_le]
  constructor
  · intro h
    exact (Ideal.isMaximal_def.mp v.isMaximal).2 _ (show v.asIdeal < v.asIdeal ⊔ f from
      lt_of_le_of_ne le_sup_left (by
        intro he
        exact h (he ▸ le_sup_right)))
  · intro h hle
    have : v.asIdeal ⊔ f = v.asIdeal := sup_eq_left.mpr hle
    exact v.isPrime.ne_top (this.symm.trans h)

private theorem exponent_mul (v : HeightOneSpectrum (𝓞 F))
    (I J : Ideal (𝓞 F)) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealPrimeExponent v.asIdeal (I * J) =
      idealPrimeExponent v.asIdeal I + idealPrimeExponent v.asIdeal J := by
  simp [idealPrimeExponent, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.count_add]

private theorem cS_le_asIdeal (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∈ A.Sf) : A.cS ≤ v.asIdeal := by
  rw [SArithmeticData.cS]
  exact (Ideal.prod_le_inf : (∏ w ∈ A.Sf, w.asIdeal) ≤ A.Sf.inf (fun w => w.asIdeal)).trans
    (Finset.inf_le hv)

private theorem pow_le_of_exponent (v : HeightOneSpectrum (𝓞 F)) (I : Ideal (𝓞 F))
    (hI : I ≠ ⊥) : I ≤ v.asIdeal ^ idealPrimeExponent v.asIdeal I := by
  rw [← Ideal.dvd_iff_le]
  rw [pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors v.irreducible hI]
  simp [idealPrimeExponent]

theorem slocal_conductor_trivial_of_sprime_compatibility
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (f fS qO : Ideal (𝓞 F)) (omega : RayClassCharacter F f)
    (hsplit : FixedSResidue.ConductorSplit A f fS qO)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hinfinite : ∀ w : InfinitePlace F, sigma.1 w = 1)
    (hcompat : FixedSInjectivity.SPrimeCompatibility A f omega sigma) :
    FixedSResidue.SLocalConductorTrivial A fS sigma := by
  intro alpha n hn hfS hcS
  have halpha0 : alpha ≠ 0 := by
    intro h
    have h1 : (n.val : F) = 0 := by rw [hn, h]; simp
    exact n.property (Subtype.ext (by simpa using h1))
  have hlocal : ∀ v : {v // v ∈ A.Sf},
      CRTLocalHigherUnits F v.val (idealPrimeExponent v.val.asIdeal f)
        ((A.diagonal (fieldUnit A n)).2 v) := by
    intro v
    have hsup : Ideal.span {alpha} ⊔ v.val.asIdeal = ⊤ := by
      have hle := sup_le_sup_left (cS_le_asIdeal A v.val v.property) (Ideal.span {alpha})
      rw [hcS] at hle
      exact top_le_iff.mp hle
    have hmem : alpha ∉ v.val.asIdeal := by
      intro hmem
      have hle2 : Ideal.span {alpha} ≤ v.val.asIdeal :=
        Ideal.span_singleton_le_iff_mem _ |>.mpr hmem
      rw [sup_eq_right.mpr hle2] at hsup
      exact v.val.isPrime.ne_top hsup
    have hqO0 : idealPrimeExponent v.val.asIdeal qO = 0 := by
      rw [exponent_zero_iff v.val qO hsplit.2.2.1, sup_comm]
      have hle : qO ⊔ A.cS ≤ qO ⊔ v.val.asIdeal :=
        sup_le_sup_left (cS_le_asIdeal A v.val v.property) qO
      rw [hsplit.2.2.2.2.2] at hle
      exact top_le_iff.mp hle
    have hexp : idealPrimeExponent v.val.asIdeal f
        = idealPrimeExponent v.val.asIdeal fS := by
      rw [hsplit.2.2.2.1, exponent_mul v.val fS qO hsplit.2.1 hsplit.2.2.1, hqO0, add_zero]
    have hcong : alpha - 1 ∈ v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal f := by
      rw [hexp]
      exact pow_le_of_exponent v.val fS hsplit.2.1 hfS
    let b : v.val.adicCompletionIntegers F :=
      algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) alpha
    have hb1 : b - 1 ∈ IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers F)
        ^ idealPrimeExponent v.val.asIdeal f := by
      have h := (CRT_completed_power_mem_iff F v.val (alpha - 1)
        (idealPrimeExponent v.val.asIdeal f)).mpr hcong
      simpa [b] using h
    have hbnot : b ∉ IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers F) := by
      intro hb
      have h1 : algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) alpha ∈
          IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers F) ^ 1 := by
        simpa [b] using hb
      have h2 : alpha ∈ v.val.asIdeal ^ 1 :=
        (CRT_completed_power_mem_iff F v.val alpha 1).mp h1
      exact hmem (by simpa using h2)
    have hunit : IsUnit b := IsLocalRing.notMem_maximalIdeal.mp hbnot
    refine ⟨hunit.unit, ?_, ?_⟩
    · apply Units.ext
      rw [Units.coe_map, IsUnit.unit_spec]
      simp only [b, SArithmeticData.diagonal, MonoidHom.coe_mk, OneHom.coe_mk,
        FixedSResidue.fieldUnit, Units.val_mk0, hn]
      simp
      change ({toCompletion := ↑(WithVal.toVal (HeightOneSpectrum.valuation F v.val)
          (algebraMap (𝓞 F) F alpha))} : v.val.adicCompletion F)
        = algebraMap F (v.val.adicCompletion F) (algebraMap (𝓞 F) F alpha)
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F (v.val.adicCompletion F) alpha]
      rfl
    · simpa [IsUnit.unit_spec] using hb1
  have hinf : ∀ w : InfinitePlace F,
      ((sigma.1 w ((A.diagonal (fieldUnit A n)).1 w) : ℂ)⁻¹) = 1 := by
    intro w
    rw [hinfinite w]
    simp
  have hfin : ∀ v : {v // v ∈ A.Sf},
      ((sigma.2 v ((A.diagonal (fieldUnit A n)).2 v) : ℂ)⁻¹) = 1 := by
    intro v
    rw [(hcompat v).1 _ (hlocal v)]
    simp
  simp only [FixedSResidue.localInverseProduct, hinf, hfin, Finset.prod_const_one, mul_one]

end DedekindZetaZeroFree.Detector.ExteriorDyadic.ResidueFiberAdapter

end

section

namespace DedekindZetaZeroFree.Detector.ExteriorDyadic

noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain

theorem conductor_split_residue_modulus_bounds
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (f fS qO : Ideal (𝓞 F)) (hsplit : FixedSResidue.ConductorSplit A f fS qO) :
    FixedSResidue.residueModulus A qO ≠ ⊥ ∧
    Nonempty (Fintype (A.R ⧸ FixedSResidue.residueModulus A qO)) ∧
    Nat.card (A.R ⧸ FixedSResidue.residueModulus A qO) ≤ Ideal.absNorm f := by
  let Q : A.Exterior := ⟨qO, hsplit.2.2.1, hsplit.2.2.2.2.2⟩
  have hq : FixedSResidue.residueModulus A qO = A.extendIdeal Q := rfl
  rw [hq]
  letI := A.exteriorResidue_finite Q
  exact ⟨A.extendIdeal_ne_zero Q, ⟨Fintype.ofFinite _⟩, by
    rw [A.exteriorResidue_card Q]
    exact FixedSResidue.conductorSplit_norm_le A f fS qO hsplit⟩

open FixedSResidue FixedSInjectivity

theorem primitive_residue_fibers_of_decomposition
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (hprincipal : ExteriorPrincipalization A)
    (sigma : FullLocalCharacters A) (hSigma : HasFiniteOrder A sigma)
    (I : Type) [Fintype I] (omega : I → PrimitiveFrequencyCharacter F)
    (hdist : Pairwise (fun i j => ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j)))
    (V : ℝ) (qO fS : I → Ideal (𝓞 F))
    (hsplit : ∀ i, ConductorSplit A (omega i).conductor (fS i) (qO i))
    (hlocal : ∀ i, SPrimeCompatibility A (omega i).conductor (omega i).character sigma)
    (htrivial : ∀ i, SLocalConductorTrivial A (fS i) sigma)
    (hfinite : ∀ i, Fintype (A.R ⧸ residueModulus A (qO i)))
    (hbound : ∀ i, (Nat.card (A.R ⧸ residueModulus A (qO i)) : ℝ) ≤ V)
    (lam : ∀ i, ResidueCharacter A (residueModulus A (qO i)))
    (hbridge : ∀ i, ExteriorDecomposition A (omega i).conductor
      (omega i).character sigma (residueModulus A (qO i)) (lam i)) :
    ∃ (r : ℕ) (g : I → Fin r) (q : Fin r → Ideal A.R)
      (hfinite : ∀ j, Fintype (A.R ⧸ q j))
      (chi : ∀ j, {i : I // g i = j} → MulChar (A.R ⧸ q j) ℂ),
      Function.Injective q ∧
      (∀ j, q j ≠ ⊥) ∧
      (∀ j, (Nat.card (A.R ⧸ q j) : ℝ) ≤ V) ∧
      (∀ j, Function.Injective (chi j)) ∧
      (∀ j i, IsPrimitiveResidueCharacter (chi j i)) ∧
      (∀ j (i : {i : I // g i = j}) (a : A.Exterior)
        (m : NonzeroSInteger A), Ideal.span {m.val} = A.extendIdeal a →
          (omega i).character a.val = localInverseProduct A sigma m *
            chi j i (Ideal.Quotient.mk (q j) m.val)) := by
  have transport_bridge (i : I) (Q : Ideal (𝓞 F)) (h : qO i = Q) :
      ExteriorDecomposition A (omega i).conductor (omega i).character sigma
        (residueModulus A Q)
        (Eq.mp (congrArg (fun Q => ResidueCharacter A (residueModulus A Q)) h) (lam i)) := by
    subst Q
    exact hbridge i
  have transport_primitive (i : I) (Q : Ideal (𝓞 F)) (h : qO i = Q) :
      IsPrimitiveResidueCharacter (residueZeroExtension A (residueModulus A Q)
        (Eq.mp (congrArg (fun Q => ResidueCharacter A (residueModulus A Q)) h) (lam i))) := by
    subst Q
    exact hecke_zeroExtension_isPrimitiveResidueCharacter A (omega i).conductor
      (fS i) (qO i) (omega i).character (omega i).primitive
      (hsplit i) sigma hSigma (lam i) (hbridge i) (htrivial i)
  let Q := Set.range qO
  letI : Fintype Q := (Set.finite_range qO).fintype
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let g : I → Fin (Fintype.card Q) := fun i => e ⟨qO i, i, rfl⟩
  let qO' : Fin (Fintype.card Q) → Ideal (𝓞 F) := fun j => (e.symm j).val
  let q : Fin (Fintype.card Q) → Ideal A.R := fun j => residueModulus A (qO' j)
  have hg : ∀ i j, g i = j → qO i = qO' j := by
    intro i j hij
    have h := congrArg (fun x => (e.symm x).val) hij
    simpa [g, qO'] using h
  let lift : ∀ j, {i : I // g i = j} → ResidueCharacter A (q j) :=
    fun j i => Eq.mp (congrArg (fun Q => ResidueCharacter A (residueModulus A Q))
      (hg i.val j i.property)) (lam i.val)
  have hq : ∀ j, qO' j ≠ ⊥ ∧ qO' j ⊔ A.cS = ⊤ := by
    intro j
    obtain ⟨i, hi⟩ := (e.symm j).property
    change (e.symm j).val ≠ ⊥ ∧ (e.symm j).val ⊔ A.cS = ⊤
    rw [← hi]
    exact ⟨(hsplit i).2.2.1, (hsplit i).2.2.2.2.2⟩
  refine ⟨Fintype.card Q, g, q, ?_, (fun j i => residueZeroExtension A (q j) (lift j i)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    let i := Classical.choose (e.symm j).property
    have hi : qO i = (e.symm j).val := Classical.choose_spec (e.symm j).property
    change Fintype (A.R ⧸ residueModulus A (e.symm j).val)
    rw [← hi]
    exact hfinite i
  · intro j k hjk
    have he : qO' j = qO' k := by
      have h := congrArg (fun K : Ideal A.R => K.under (𝓞 F)) hjk
      dsimp [q, residueModulus] at h
      simpa only [SIntegerLocalization.under_map_exterior A.Sf _ (hq j).2,
        SIntegerLocalization.under_map_exterior A.Sf _ (hq k).2] using h
    exact e.symm.injective (Subtype.ext he)
  · intro j
    exact A.extendIdeal_ne_zero ⟨qO' j, hq j⟩
  · intro j
    obtain ⟨i, hi⟩ := (e.symm j).property
    change (Nat.card (A.R ⧸ residueModulus A (e.symm j).val) : ℝ) ≤ V
    rw [← hi]
    exact hbound i
  · intro j i k hik
    have hi := hg i.val j i.property
    have hk := hg k.val j k.property
    have hs := hsplit i.val
    have ht := hsplit k.val
    have hli := hlocal i.val
    have hlk := hlocal k.val
    have hp := (omega i.val).primitive
    have ht' := (omega k.val).primitive
    have hilam : lift j i = lift j k := by
      ext u
      have h := congrArg (fun c : MulChar (A.R ⧸ q j) ℂ => c (u : A.R ⧸ q j)) hik
      simpa only [residueZeroExtension_unit] using h
    have heq : (omega i.val).character.toFun = (omega k.val).character.toFun := by
      apply ideal_character_eq A hprincipal sigma hSigma
        (omega i.val).conductor (omega k.val).conductor (fS i.val) (fS k.val) (qO' j)
        (omega i.val).character (omega k.val).character hp ht'
        (hi ▸ hs) (hk ▸ ht) hli hlk (lift j i) (lift j k)
      · exact transport_bridge i.val (qO' j) hi
      · exact transport_bridge k.val (qO' j) hk
      · exact hilam
    apply Subtype.ext
    by_contra hn
    exact hdist hn (fun n => congrFun heq n)
  · intro j i
    exact transport_primitive i.val (qO' j) (hg i.val j i.property)
  · intro j i a m hm
    exact transport_bridge i.val (qO' j) (hg i.val j i.property) a m hm

theorem primitive_residue_fibers
    (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (hprincipal : FixedSInjectivity.ExteriorPrincipalization A)
    (sigma : FixedSResidue.FullLocalCharacters A)
    (hSigma : FixedSResidue.HasFiniteOrder A sigma)
    (I : Type) [Fintype I] (omega : I → PrimitiveFrequencyCharacter F)
    (hdist : Pairwise (fun i j =>
      ¬ samePrimitiveFrequencyCharacter F (omega i) (omega j)))
    (hlocal : ∀ i,
      (∀ w : InfinitePlace F, sigma.1 w = 1) ∧
        ∀ v : {v // v ∈ A.Sf},
          ∃ delta : (v.val.adicCompletion F)ˣ →ₜ* ℂˣ,
            delta.toMonoidHom = sigma.2 v ∧
              IsFrequencyLocalComponent F (omega i) v.val delta)
    (V : ℝ)
    (hconductor : ∀ i, (Ideal.absNorm (omega i).conductor : ℝ) ≤ V) :
    ∃ (r : ℕ) (g : I → Fin r) (q : Fin r → Ideal A.R)
      (hfinite : ∀ j, Fintype (A.R ⧸ q j))
      (chi : ∀ j, {i : I // g i = j} → MulChar (A.R ⧸ q j) ℂ),
      Function.Injective q ∧
      (∀ j, q j ≠ ⊥) ∧
      (∀ j, (Nat.card (A.R ⧸ q j) : ℝ) ≤ V) ∧
      (∀ j, Function.Injective (chi j)) ∧
      (∀ j i, IsPrimitiveResidueCharacter (chi j i)) ∧
      (∀ j (i : {i : I // g i = j}) (a : A.Exterior)
        (m : FixedSResidue.NonzeroSInteger A),
        Ideal.span {m.val} = A.extendIdeal a →
          (omega i).character a.val = FixedSResidue.localInverseProduct A sigma m *
            chi j i (Ideal.Quotient.mk (q j) m.val)) := by
  have hs : ∀ i, ∃ fS qO : Ideal (𝓞 F),
      ConductorSplit A (omega i).conductor fS qO := fun i =>
    ResidueFiberAdapter.exists_conductor_split F A (omega i).conductor
      (omega i).conductor_ne_zero
  choose fS qO hsplit using hs
  have hcompat : ∀ i, SPrimeCompatibility A (omega i).conductor
      (omega i).character sigma := fun i =>
    ResidueFiberAdapter.sprime_compatibility_of_frequency_local_components
      F A (omega i) sigma (hlocal i).2
  have htrivial : ∀ i, SLocalConductorTrivial A (fS i) sigma := fun i =>
    ResidueFiberAdapter.slocal_conductor_trivial_of_sprime_compatibility
      F A (omega i).conductor (fS i) (qO i) (omega i).character
      (hsplit i) sigma (hlocal i).1 (hcompat i)
  have hlam : ∀ i, ∃ lam : ResidueCharacter A (residueModulus A (qO i)),
      ExteriorDecomposition A (omega i).conductor (omega i).character sigma
        (residueModulus A (qO i)) lam := fun i =>
    ResidueFiberAdapter.exists_exterior_residue_character F A (omega i)
      (fS i) (qO i) (hsplit i) sigma (hlocal i).1 (hlocal i).2
  choose lam hbridge using hlam
  have hfinite : ∀ i, Fintype (A.R ⧸ residueModulus A (qO i)) := fun i =>
    Classical.choice (conductor_split_residue_modulus_bounds F A
      (omega i).conductor (fS i) (qO i) (hsplit i)).2.1
  have hbound : ∀ i, (Nat.card (A.R ⧸ residueModulus A (qO i)) : ℝ) ≤ V := by
    intro i
    exact (Nat.cast_le.mpr (conductor_split_residue_modulus_bounds F A
      (omega i).conductor (fS i) (qO i) (hsplit i)).2.2).trans (hconductor i)
  exact primitive_residue_fibers_of_decomposition F A hprincipal sigma hSigma
    I omega hdist V qO fS hsplit hcompat htrivial hfinite hbound lam hbridge

end
end DedekindZetaZeroFree.Detector.ExteriorDyadic

end

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.AllRowEulerFactorization
section








noncomputable section
open scoped NumberField Classical
namespace DedekindZetaZeroFree.AllRowEuler.InitialSeparation
open LocalFiniteSums

variable {F : Type} [Field F] [NumberField F]
variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}
variable {C : A.GeneralArithmeticContext σ η hS}

structure RawFrequency (A : SArithmeticData F) where
  u : A.R
  ideal : A.Exterior
  generates : A.Generates ideal u
  sixthFree : ∀ p : ExteriorPrime A, idealPrimeExponent p.val.asIdeal ideal.val < 6

namespace RawFrequency

def j (U : RawFrequency A) (p : ExteriorPrime A) : Fin 6 :=
  ⟨idealPrimeExponent p.val.asIdeal U.ideal.val, U.sixthFree p⟩

theorem exists_unitPart (C : A.GeneralArithmeticContext σ η hS)
    (U : RawFrequency A) (p : ExteriorPrime A) :
    ∃ v : A.R, U.u = generator C p ^ (U.j p).val * v ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) v) := by

  obtain ⟨r, a, hr, har, ha⟩ := C.allowed_integral U.ideal
  have hrAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (r : F) (by exact_mod_cast hr.1)) := by
    convert ha using 1
    apply Units.ext
    exact har.symm
  let V : CorrectionFactors.Frequency C := ⟨r, U.ideal, hr, hrAllowed, U.sixthFree⟩

  have hassoc : Associated r U.u := Ideal.span_singleton_eq_span_singleton.mp
    (hr.2.trans U.generates.2.symm)
  obtain ⟨eps, heps⟩ := hassoc
  obtain ⟨v, hv, hvUnit⟩ := V.exists_unitPart p
  change r = generator C p ^ (U.j p).val * v at hv
  refine ⟨(eps : A.R) * v, ?_, ?_⟩
  · rw [← heps, hv]
    ring
  · rw [map_mul]
    exact (eps.isUnit.map _).mul hvUnit

def unitPart (C : A.GeneralArithmeticContext σ η hS)
    (U : RawFrequency A) (p : ExteriorPrime A) : A.R :=
  Classical.choose (U.exists_unitPart C p)

theorem unitPart_spec (C : A.GeneralArithmeticContext σ η hS)
    (U : RawFrequency A) (p : ExteriorPrime A) :
    U.u = generator C p ^ (U.j p).val * U.unitPart C p ∧
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (U.unitPart C p)) :=
  Classical.choose_spec (U.exists_unitPart C p)

def theta (C : A.GeneralArithmeticContext σ η hS)
    (U : RawFrequency A) (p : ExteriorPrime A) : {θ : ℂ // ‖θ‖ = 1} :=
  ⟨UnitCovariance.residueCoefficient σ (primeIdeal p) (U.unitPart C p),
    UnitCovariance.residueCoefficient_norm_of_isUnit _ _ (U.unitPart_spec C p).2⟩

end RawFrequency

def plusExteriorCoefficient (σ : F →+* ℂ) (U : RawFrequency A) (I : A.Exterior) : ℂ :=
  UnitCovariance.residueCoefficient σ I U.u

def minusExteriorCoefficient (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (U : RawFrequency A) (I : A.Exterior) : ℂ :=
  η I.val * star (plusExteriorCoefficient σ U I)

def plusL (σ : F →+* ℂ) (U : RawFrequency A) (s : ℂ) : ℂ :=
  InitialSeparatedEuler.dirichletSeries (plusExteriorCoefficient σ U) s

def minusL (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (U : RawFrequency A) (s : ℂ) : ℂ :=
  InitialSeparatedEuler.dirichletSeries (minusExteriorCoefficient σ η U) s

def localCorrection (C : A.GeneralArithmeticContext σ η hS)
    (U : RawFrequency A) (p : ExteriorPrime A) (ξ w z : ℂ) : ℂ :=
  if (U.j p).val = 0 then CorrectionFactors.goodFactor C p U.u ξ w z
  else CorrectionFactors.badFactor C p (U.j p) (U.theta C p) ξ w z

def correctionProduct (C : A.GeneralArithmeticContext σ η hS)
    (U : RawFrequency A) (ξ w z : ℂ) : ℂ :=
  ∏' p : ExteriorPrime A, localCorrection C U p ξ w z

private theorem generator_quotient_norm
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A) (I : A.Exterior) :
    (FiniteTransform.exteriorNorm A.R.toSubring (D.generator I) : ℝ) =
      A.exteriorNorm I := by
  change (Nat.card (A.R ⧸ Ideal.span {D.generator I}) : ℝ) = _
  rw [(D.generates I).2, A.exteriorResidue_card]
  rfl

private theorem product_quotient_norm
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    (FiniteTransform.exteriorNorm A.R.toSubring (D.generator c.val * D.generator n ^ 3) : ℝ) =
      A.exteriorNorm c.val * A.exteriorNorm n ^ 3 := by
  let I := ExteriorIdealEuler.mul c.val (ExteriorIdealEuler.pow n 3)
  have he : Ideal.span {D.generator c.val * D.generator n ^ 3} = A.extendIdeal I := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      (D.generates c.val).2, (D.generates n).2]
    change Ideal.map (algebraMap (𝓞 F) A.R) c.val.val *
      Ideal.map (algebraMap (𝓞 F) A.R) n.val ^ 3 =
      Ideal.map (algebraMap (𝓞 F) A.R) (c.val.val * n.val ^ 3)
    rw [Ideal.map_mul, Ideal.map_pow]
  change (Nat.card (A.R ⧸ Ideal.span {D.generator c.val * D.generator n ^ 3}) : ℝ) = _
  rw [he, A.exteriorResidue_card]
  change (Ideal.absNorm (c.val.val * n.val ^ 3) : ℝ) = _
  simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
  rfl

private theorem finiteCoefficient_bound
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (G : A.GaussCorrectionOutput σ η hS)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS G)
    (c : ExteriorSquarefreeIdeal A.cS) (n s : A.Exterior) (h : A.R) :
    ‖comparisonPoissonFiniteCoefficient F A D c n s h‖ ≤
      A.exteriorNorm s * (A.exteriorNorm c.val * A.exteriorNorm n ^ 3) := by
  let a := D.generator c.val * D.generator n ^ 3
  have ha : a ≠ 0 := mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  letI := D.finiteResidue a ha
  have hb := FiniteTransform.finiteCoefficient_norm_le A.R.toSubring
    (D.generator s) a h (D.character (D.generator s)) (D.character a)
    D.additiveCharacter (fun x => by rw [hD.additive_recipe]; exact Circle.norm_coe _)
  change ‖FiniteTransform.finiteCoefficient A.R.toSubring (D.generator s) a h
    (D.character (D.generator s)) (D.character a) D.additiveCharacter‖ ≤ _
  convert hb using 1
  rw [generator_quotient_norm A D s, product_quotient_norm A D c n]

private theorem realPower_norm (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ‖comparisonRealPower q s‖ = q ^ s.re := by
  rw [comparisonRealPower, Complex.norm_exp, Real.rpow_def_of_pos hq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm]

 def fixedMajorant (A : SArithmeticData F) (ξ w z : ℂ)
    (i : CRTAbsoluteSeries.ExteriorIndex A) : ℝ :=
  A.exteriorNorm i.1.val ^ (1 / 2 - ξ.re) *
    (A.exteriorNorm i.2.1 ^ (2 - 3 * ξ.re) *
      (A.exteriorNorm i.2.2.1 ^ (1 - w.re) * A.exteriorNorm i.2.2.2 ^ (-6 * z.re)))

private theorem summand_bound
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (G : A.GaussCorrectionOutput σ η hS)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS G)
    (u : A.R) (ξ w z : ℂ) (i : CRTAbsoluteSeries.ExteriorIndex A) :
    ‖comparisonEulerPoissonSummand F A D u ξ w z i.1 i.2.1 i.2.2.1 i.2.2.2‖ ≤
      fixedMajorant A ξ w z i := by
  have hg : ‖D.gammaTwo i.1‖ ≤ 1 := by
    rw [hD.gammaTwo_recipe]
    exact NormalizedProbe.PrincipalData.norm_idealGauss_le_one A σ hS _ _ _ _
  have ht : ‖D.theta (D.generator i.1.val * D.generator i.2.1 ^ 3)‖ = 1 := by
    rw [hD.theta_recipe _ (mul_ne_zero (D.generates _).1 (pow_ne_zero _ (D.generates _).1))]
    exact Circle.norm_coe _
  have hf := finiteCoefficient_bound A D σ η hS G hD i.1 i.2.1 i.2.2.1
    (u * D.generator i.2.2.2 ^ 6)
  have he1 : (-1 / 2 - ξ).re = -1 / 2 - ξ.re := by
    norm_num [Complex.sub_re, Complex.neg_re, Complex.div_re, Complex.normSq]
  have he2 : (-1 - 3 * ξ).re = -1 - 3 * ξ.re := by
    norm_num [Complex.sub_re, Complex.neg_re, Complex.mul_re]
  have he3 : (-w).re = -w.re := Complex.neg_re w
  have he4 : (-6 * z).re = -6 * z.re := by
    norm_num [Complex.neg_re, Complex.mul_re]
  unfold comparisonEulerPoissonSummand
  simp only [norm_mul, ht, mul_one, realPower_norm _ (A.exteriorNorm_pos _),
    he1, he2, he3, he4]
  calc
    _ ≤ 1 * (A.exteriorNorm i.2.2.1 * (A.exteriorNorm i.1.val * A.exteriorNorm i.2.1 ^ 3)) *
        A.exteriorNorm i.1.val ^ (-1 / 2 - ξ.re) *
        A.exteriorNorm i.2.1 ^ (-1 - 3 * ξ.re) *
        A.exteriorNorm i.2.2.1 ^ (-w.re) * A.exteriorNorm i.2.2.2 ^ (-6 * z.re) := by
      gcongr <;> exact (Real.rpow_pos_of_pos (A.exteriorNorm_pos _) _).le
    _ = fixedMajorant A ξ w z i := by
      unfold fixedMajorant
      rw [show 1 / 2 - ξ.re = 1 + (-1 / 2 - ξ.re) by ring,
        show 2 - 3 * ξ.re = (3 : ℝ) + (-1 - 3 * ξ.re) by ring,
        show 1 - w.re = 1 + (-w.re) by ring]
      rw [Real.rpow_add (A.exteriorNorm_pos _), Real.rpow_add (A.exteriorNorm_pos _),
        Real.rpow_add (A.exteriorNorm_pos _)]
      rw [Real.rpow_one, Real.rpow_one,
        show (A.exteriorNorm i.2.1) ^ (3 : ℝ) = (A.exteriorNorm i.2.1) ^ (3 : ℕ) from
          Real.rpow_natCast _ 3]
      ring

private theorem fixedMajorant_summable
    (A : SArithmeticData F) (ξ w z : ℂ)
    (hξ : 3 / 2 < ξ.re) (hw : 2 < w.re) (hz : 1 / 6 < z.re) :
    Summable (fixedMajorant A ξ w z) := by
  have hc : Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
      A.exteriorNorm c.val ^ (1 / 2 - ξ.re)) := by
    have H := (ProbeExteriorIdealCount.ideal_norm_summable F A.cS (ξ.re - 1 / 2)
      (by linarith)).subtype (fun c : A.Exterior => Squarefree c.val)
    change Summable (fun c : ExteriorSquarefreeIdeal A.cS =>
      A.exteriorNorm c.val ^ (-(ξ.re - 1 / 2))) at H
    convert H using 1
    ext c
    congr 1
    ring
  have hn : Summable (fun n : A.Exterior => A.exteriorNorm n ^ (2 - 3 * ξ.re)) := by
    convert ProbeExteriorIdealCount.ideal_norm_summable F A.cS (3 * ξ.re - 2)
      (by linarith) using 1
    ext n
    congr 1
    ring
  have hs : Summable (fun s : A.Exterior => A.exteriorNorm s ^ (1 - w.re)) := by
    convert ProbeExteriorIdealCount.ideal_norm_summable F A.cS (w.re - 1)
      (by linarith) using 1
    ext s
    congr 1
    ring
  have hr : Summable (fun r : A.Exterior => A.exteriorNorm r ^ (-6 * z.re)) := by
    convert ProbeExteriorIdealCount.ideal_norm_summable F A.cS (6 * z.re)
      (by linarith) using 1
    ext r
    congr 1
    ring
  have hnonneg : ∀ (I : A.Exterior) (t : ℝ), 0 ≤ A.exteriorNorm I ^ t :=
    fun I t => (Real.rpow_pos_of_pos (A.exteriorNorm_pos I) t).le
  have Hsr := hs.mul_of_nonneg hr (fun s => hnonneg s _) (fun r => hnonneg r _)
  have Hnsr := hn.mul_of_nonneg Hsr (fun n => hnonneg n _)
    (fun i => mul_nonneg (hnonneg i.1 _) (hnonneg i.2 _))
  exact hc.mul_of_nonneg Hnsr (fun c => hnonneg c.val _)
    (fun i => mul_nonneg (hnonneg i.1 _)
      (mul_nonneg (hnonneg i.2.1 _) (hnonneg i.2.2 _)))

theorem comparisonSeries_summable
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (hS : A.ContainsTraceBadPlaces) (G : A.GaussCorrectionOutput σ η hS)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS G)
    (u : A.R) (ξ w z : ℂ)
    (hξ : 3 / 2 < ξ.re) (hw : 2 < w.re) (hz : 1 / 6 < z.re) :
    Summable (fun i : CRTAbsoluteSeries.ExteriorIndex A =>
      ‖comparisonEulerPoissonSummand F A D u ξ w z
        i.1 i.2.1 i.2.2.1 i.2.2.2‖) :=
  (fixedMajorant_summable A ξ w z hξ hw hz).of_nonneg_of_le
    (fun i => norm_nonneg _) (summand_bound A D σ η hS G hD u ξ w z)

private lemma plus_base_raw (U : RawFrequency A) (I : A.Exterior) :
    plusExteriorCoefficient σ U I = σ (A.sexticResidue I U.u) :=
  UnitCovariance.residueCoefficient_eq I U.u

private lemma plus_ext_mul_raw (U : RawFrequency A) (I J : A.Exterior) :
    plusExteriorCoefficient σ U (ExteriorIdealEuler.mul I J) =
      plusExteriorCoefficient σ U I * plusExteriorCoefficient σ U J := by
  simp only [plus_base_raw]
  rw [show A.sexticResidue (ExteriorIdealEuler.mul I J) U.u =
    A.sexticResidue I U.u * A.sexticResidue J U.u from
      A.sexticResidueFamily_normalized.2.2 I J _ rfl U.u, map_mul]

private lemma plus_ext_one_raw (U : RawFrequency A) :
    plusExteriorCoefficient σ U (ExteriorIdealEuler.one A.cS) = 1 := by
  rw [plus_base_raw]
  rw [show A.sexticResidue (ExteriorIdealEuler.one A.cS) U.u = 1 from
    A.residueValue_top _ _ rfl _, map_one]

private lemma plus_ext_norm_raw (U : RawFrequency A) (I : A.Exterior) :
    ‖plusExteriorCoefficient σ U I‖ ≤ 1 := by
  rw [plus_base_raw]
  by_cases hx : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) U.u)
  · change ‖σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)‖ ≤ 1
    rw [← hx.unit_spec, MulChar.ofUnitHom_coe]
    have hp := A.sexticResidueFamily_normalized.1 I hx.unit
    have hp' : σ ((A.sexticResidueFamily I hx.unit : Fˣ) : F) ^ 6 = 1 := by
      rw [← map_pow]
      simpa using congrArg (fun u : Fˣ => σ (u : F)) hp
    exact (Complex.norm_eq_one_of_pow_eq_one hp' (by decide)).le
  · change ‖σ (MulChar.ofUnitHom (A.sexticResidueFamily I) _)‖ ≤ 1
    rw [MulChar.map_nonunit _ hx, map_zero, norm_zero]
    exact zero_le_one

private lemma plus_ext_pow_raw (U : RawFrequency A) (I : A.Exterior) (k : ℕ) :
    plusExteriorCoefficient σ U (ExteriorIdealEuler.pow I k) =
      plusExteriorCoefficient σ U I ^ k := by
  induction k with
  | zero => simpa [ExteriorIdealEuler.pow, ExteriorIdealEuler.one] using plus_ext_one_raw (σ := σ) U
  | succ k ih =>
    have he : ExteriorIdealEuler.pow I (k+1) =
        ExteriorIdealEuler.mul (ExteriorIdealEuler.pow I k) I := by
      apply Subtype.ext; simp [ExteriorIdealEuler.pow, ExteriorIdealEuler.mul, pow_succ]
    rw [he, plus_ext_mul_raw, ih, pow_succ]

theorem raw_plus_isCoefficient (U : RawFrequency A) :
    ExteriorIdealEuler.IsCoefficient (plusExteriorCoefficient σ U) :=
  ⟨plus_ext_one_raw U, fun I J _ => plus_ext_mul_raw U I J,
    plus_ext_norm_raw U, fun p k => plus_ext_pow_raw U p.val k⟩

theorem raw_minus_isCoefficient (U : RawFrequency A) :
    ExteriorIdealEuler.IsCoefficient (minusExteriorCoefficient σ η U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minusExteriorCoefficient, plus_ext_one_raw]
    simp [ExteriorIdealEuler.one, RayClassCharacter.map_top']
  · intro I J h
    rw [minusExteriorCoefficient, plus_ext_mul_raw]
    simp only [minusExteriorCoefficient, ExteriorIdealEuler.mul, RayClassCharacter.map_mul',
      star_mul]
    ring
  · intro I
    rw [minusExteriorCoefficient, norm_mul, norm_star]
    exact mul_le_one₀ (RayUnitary.ray_character_norm_le_one F A.modulus A.modulus_ne_zero η I.val)
      (norm_nonneg _) (plus_ext_norm_raw U I)
  · intro p k
    have hη : η (p.val.val ^ k) = η p.val.val ^ k := by
      induction k with
      | zero => simp [RayClassCharacter.map_top']
      | succ k ih => rw [pow_succ, RayClassCharacter.map_mul', ih, pow_succ]
    rw [minusExteriorCoefficient, plus_ext_pow_raw]
    simp only [minusExteriorCoefficient, ExteriorIdealEuler.pow, hη, star_pow, mul_pow]

theorem raw_minusL_ne_zero (U : RawFrequency A) (s : ℂ) (hs : 1 < s.re) :
    minusL σ η U s ≠ 0 := by
  have h := (ExteriorIdealEuler.exterior_ideal_euler (minusExteriorCoefficient σ η U)
    (raw_minus_isCoefficient U) s hs).2.2.1
  simpa [minusL, InitialSeparatedEuler.dirichletSeries] using h

private theorem raw_good_cofinite (U : RawFrequency A) :
    ∀ᶠ p : ExteriorPrime A in Filter.cofinite, (U.j p).val = 0 := by
  apply Filter.eventually_cofinite.mpr
  have hinj : Function.Injective (fun p : ExteriorPrime A => p.val.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
  simpa [RawFrequency.j, idealPrimeExponent, Multiset.count_eq_zero] using
    (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).finite_toSet.preimage
      hinj.injOn

private theorem raw_good_unit (C : A.GeneralArithmeticContext σ η hS)
    (U : RawFrequency A) (p : ExteriorPrime A) (hp : (U.j p).val = 0) :
    IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
  have hs := U.unitPart_spec C p
  rw [hs.1, hp, pow_zero, one_mul]
  exact hs.2

private theorem raw_correction_majorant_summable (M : ℝ) :
    Summable (fun p : ExteriorPrime A =>
      M * (Q p) ^ (-(1 + 1 / 4000 : ℝ))) := by
  let i : ExteriorPrime A → {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} :=
    fun p => ⟨p.val, by
      intro hp
      have he := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
      simp only [sup_idem] at he
      exact p.val.isPrime.ne_top he⟩
  have hi : Function.Injective i := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun r : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // p ∉ A.Sf} => r.val) h
  have hs := (summable_exterior_prime_norm_rpow F A.Sf (1 + 1 / 4000) (by norm_num)).comp_injective hi
  simpa [Function.comp_def, i, Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal]
    using hs.mul_left M

theorem raw_correction_deviations_summable
    (C : A.GeneralArithmeticContext σ η hS) (U : RawFrequency A)
    (x : CorrectionFactors.Coordinates) (hx : x ∈ CorrectionFactors.Omega) :
    Summable (fun p : ExteriorPrime A =>
      ‖localCorrection C U p x.1 x.2.1 x.2.2 - 1‖) := by
  obtain ⟨M, hM, hbound⟩ := CorrectionFactors.good_correction_uniform_bound
  apply (raw_correction_majorant_summable (A := A) M).of_norm_bounded_eventually
  filter_upwards [raw_good_cofinite U] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  simpa [localCorrection, hp] using
    hbound F A σ η hS C p U.u (raw_good_unit C U p hp) x hx

theorem raw_correction_multipliable
    (C : A.GeneralArithmeticContext σ η hS) (U : RawFrequency A)
    (x : CorrectionFactors.Coordinates) (hx : x ∈ CorrectionFactors.Omega) :
    Multipliable (fun p : ExteriorPrime A =>
      localCorrection C U p x.1 x.2.1 x.2.2) := by
  simpa only [add_sub_cancel] using
    multipliable_one_add_of_summable (raw_correction_deviations_summable C U x hx)

namespace RawCRT
open IsDedekindDomain CorrectionFactors
set_option autoImplicit false

open GlobalPairCancel

private theorem raw_global_pair_cancel
    (A : SArithmeticData F) (hCl : Subsingleton (ClassGroup A.R)) (σ : F →+* ℂ)
    (η : RayClassCharacter F A.modulus) (hS : A.ContainsTraceBadPlaces)
    (G : A.GaussCorrectionOutput σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : HasArithmeticRecipes A σ hS G.B D)
    (c : ExteriorSquarefreeIdeal A.cS) (n s r Iu : A.Exterior)
    (u : A.R) (hu : A.Generates Iu u)
    (huSixthFree : ∀ v : HeightOneSpectrum (𝓞 F),
      idealPrimeExponent v.asIdeal Iu.val ≤ 5)
    (P : Finset (HeightOneSpectrum (𝓞 F)))
    (p : P → A.Exterior) (hp : ∀ v : P, (p v).val = v.val.asIdeal)
    (π : P → A.R) (hπ : ∀ v : P, A.Generates (p v) (π v))
    (aπ : P → Fˣ) (haπ : ∀ v : P, (aπ v : F) = (π v : F))
    (hπAllowed : ∀ v : P, A.IsAllowed G.B (aπ v))
    (hSupport : ∀ I ∈ ({c.val, n, s, r, Iu} : Finset A.Exterior),
      I.val = ∏ v : P, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val)
    (uPrimeFree : P → A.R)
    (hPrimeFree : ∀ v : P,
      u = π v ^ idealPrimeExponent v.val.asIdeal Iu.val * uPrimeFree v)
    (hPrimeUnit : ∀ v : P,
      IsUnit (Ideal.Quotient.mk (A.extendIdeal (p v)) (uPrimeFree v))) :
    (∀ v : P, frequencyTheta A σ (p v) (uPrimeFree v) ≠ 0 ∧
      frequencyTheta A σ (p v) (uPrimeFree v) ^ 6 = 1) ∧
    D.gammaTwo c * comparisonPoissonFiniteCoefficient F A D c n s
        (u * D.generator r ^ 6) =
      ∏ v : P,
        let e := idealPrimeExponent v.val.asIdeal c.val.val
        let l := idealPrimeExponent v.val.asIdeal n.val
        let t := e + 3 * l
        let k := idealPrimeExponent v.val.asIdeal s.val
        let j := idealPrimeExponent v.val.asIdeal Iu.val
        let m := idealPrimeExponent v.val.asIdeal r.val
        A.idealGauss σ hS (p v) (π v) (hπ v) 2 ^ e *
          frequencyTheta A σ (p v) (uPrimeFree v) ^ ((k : ℤ) - (t : ℤ)) *
          primePowerSum A D (π v) (hπ v).1 t k (j + 6 * m) := by
  refine ⟨fun v => frequencyTheta_unit A σ (p v) (uPrimeFree v) (hPrimeUnit v), ?_⟩
  classical

  letI : LinearOrder P := LinearOrder.lift' (Fintype.equivFin P)
    (Fintype.equivFin P).injective
  letI : LocallyFiniteOrderTop P := LocallyFiniteOrderTop.ofIci P
    (fun v => Finset.univ.filter (fun w => v ≤ w)) (by simp)
  letI : LocallyFiniteOrderBot P := LocallyFiniteOrderBot.ofIic P
    (fun v => Finset.univ.filter (fun w => w ≤ v)) (by simp)
  have hReplace := GaussProductCancellation.prime_product_replacement
    A hCl σ η hS G D (hD.compatible A σ hS G.B D) hD.1 c n s r u
    P p hp π hπ aπ haπ hπAllowed (by
      intro I hI
      apply hSupport I
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI ⊢
      rcases hI with hI | hI | hI | hI <;> simp [hI])
  have hRaw := GaussProductCancellation.masked_product_assembly A σ η hS G D
    hD.2.1 hD.2.2.1 c.val n s r Iu u hu P p hp π hπ aπ haπ hπAllowed
    hSupport uPrimeFree hPrimeFree hPrimeUnit
  obtain ⟨ac, hac, hcAllowed⟩ := hD.1 c.val
  have hGauss := GaussProductCancellation.gauss_product_assembly
    A hCl σ η hS G c (D.generator c.val) (D.generates c.val)
    ac hac hcAllowed P p hp π hπ aπ haπ hπAllowed
    (hSupport c.val (by simp))
  have hcop : ∀ v w : P, v ≠ w → (p v).val ⊔ (p w).val = ⊤ := by
    intro v w hvw
    rw [hp v, hp w]
    exact Ideal.isCoprime_iff_sup_eq.mp
      (HeightOneSpectrum.isCoprime_of_ne v.val w.val
        (fun h => hvw (Subtype.ext h)))
  have hCancel := actual_cross_prime_product_cancel A σ η hS G p π hπ
    aπ haπ hπAllowed hcop
    (fun v => idealPrimeExponent v.val.asIdeal c.val.val)
    (fun v => idealPrimeExponent v.val.asIdeal n.val)
    (fun v => idealPrimeExponent v.val.asIdeal s.val)
  rw [hD.2.2.2 c, hGauss, hReplace, hRaw]
  dsimp only at hCancel ⊢
  simp only [frequencyTheta, primePowerSum]
  rw [mul_mul_mul_comm]
  have hCancel' :
      (∏ v : P, ∏ w ∈ Finset.Ioi v,
        σ (A.sexticResidue (p v) (π w)) ^
          (4 * idealPrimeExponent v.val.asIdeal c.val.val *
            idealPrimeExponent w.val.asIdeal c.val.val)) *
      (∏ v : P, ∏ w ∈ ({v}ᶜ : Finset P),
        σ (A.sexticResidue (p v) (π w)) ^
          (((idealPrimeExponent v.val.asIdeal c.val.val +
              3 * idealPrimeExponent v.val.asIdeal n.val : ℕ) : ℤ) *
              idealPrimeExponent w.val.asIdeal s.val +
            (((idealPrimeExponent v.val.asIdeal c.val.val +
                3 * idealPrimeExponent v.val.asIdeal n.val : ℕ) : ℤ) -
                idealPrimeExponent v.val.asIdeal s.val) *
              (idealPrimeExponent w.val.asIdeal c.val.val +
                3 * idealPrimeExponent w.val.asIdeal n.val))) = 1 := by
    convert hCancel using 1
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    apply Finset.prod_congr
    · ext w
      simp only [Finset.mem_compl, Finset.mem_singleton]
    · intro w _
      rfl
  rw [hCancel', mul_one, ← Finset.prod_mul_distrib]
  simp only [mul_assoc]

def localCoefficient (C : A.GeneralArithmeticContext σ η hS) (U : RawFrequency A)
    (p : ExteriorPrime A) (e l k m : ℕ) : ℂ :=
  gammaTwo C p ^ e * vartheta C p ^ (e + 3 * l) *
    (U.theta C p).val ^ ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ)) *
    Ctk C p (e + 3 * l) k ((U.j p).val + 6 * m)

private theorem power_generates (p : ExteriorPrime A) (n : ℕ) :
    A.Generates (powerIdeal p n) (generator C p ^ n) := by
  refine ⟨pow_ne_zero _ (generator_generates C p).1, ?_⟩
  rw [← Ideal.span_singleton_pow, (generator_generates C p).2]
  exact (Ideal.map_pow _ _ _).symm
private theorem exponent_power (p q : ExteriorPrime A) (n : ℕ) :
    idealPrimeExponent q.val.asIdeal (powerIdeal p n).val = if q = p then n else 0 := by
  change (UniqueFactorizationMonoid.normalizedFactors (p.val.asIdeal ^ n)).count q.val.asIdeal = _
  rw [UniqueFactorizationMonoid.normalizedFactors_pow]
  simp only [UniqueFactorizationMonoid.normalizedFactors_irreducible p.val.irreducible,
    Multiset.count_nsmul, Multiset.count_singleton]
  by_cases h : q = p
  · simp [h]
  · have h' : q.val.asIdeal ≠ p.val.asIdeal := fun hh => h (Subtype.ext (HeightOneSpectrum.asIdeal_injective hh))
    simp [h, h', Ne.symm h']
private theorem power_allowed (p : ExteriorPrime A) (n : ℕ) :
    A.IsAllowed C.correction.B
      (WeightedFiniteCoefficient.fieldUnit A (generator C p ^ n) (power_generates p n).1) := by
  have he : WeightedFiniteCoefficient.fieldUnit A (generator C p ^ n) (power_generates p n).1 =
      WeightedFiniteCoefficient.fieldUnit A (generator C p) (generator_generates C p).1 ^ n := by
    apply Units.ext
    simp [WeightedFiniteCoefficient.fieldUnit]
  rw [he, SArithmeticData.IsAllowed, map_pow]
  exact C.correction.B.pow_mem (generator_allowed C p) n
private theorem local_unit_one (p : ExteriorPrime A) (n : ℕ) :
    MaskedQuotientCRT.localUnitPart C p (powerIdeal p n) (generator C p ^ n)
      (power_generates p n) = 1 := by
  apply Units.ext
  apply Subtype.ext
  rw [MaskedQuotientCRT.localUnitPart_spec]
  have hπ : (generator C p : F) ≠ 0 := by exact_mod_cast (generator_generates C p).1
  have hu : uniformizer C p ≠ 0 := (map_ne_zero (algebraMap F (LocalField p))).mpr hπ
  have hu' : algebraMap F (LocalField p) (generator C p : F) ≠ 0 := hu
  simp [MaskedQuotientCRT.primeExponent, exponent_power, uniformizer, map_pow, hπ, hu']
private theorem prime_sum_eq (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (p : ExteriorPrime A) (t k J : ℕ) :
    GlobalPairCancel.primePowerSum A D (generator C p) (generator_generates C p).1 t k J =
      Ctk C p t k J := by
  have hrec : GlobalPairCancel.HasArithmeticRecipes A σ hS C.correction.B D := by
    exact ⟨fun I => ⟨WeightedFiniteCoefficient.fieldUnit A _ (D.generates I).1,
      rfl, hD.generator_allowed I⟩, hD.character_recipe, hD.additive_recipe, hD.gammaTwo_recipe⟩
  have hc := hrec.coefficient_prime_power_crt A σ η hS C.correction.B D C
    (powerIdeal p k) (powerIdeal p t) (powerIdeal p J)
    (generator C p ^ k) (generator C p ^ t) (generator C p ^ J)
    (power_generates p k) (power_generates p t) (power_generates p J)
    (power_allowed p k) (power_allowed p t) {p}
    (fun q hq => by
      simp only [MaskedQuotientCRT.primeExponent, exponent_power, ne_eq,
        Finset.mem_singleton] at hq ⊢
      split_ifs at hq with h <;> simp_all)
    (fun q hq => by
      simp only [MaskedQuotientCRT.primeExponent, exponent_power, ne_eq,
        Finset.mem_singleton] at hq ⊢
      split_ifs at hq with h <;> simp_all)
    (fun q hq => by
      simp only [MaskedQuotientCRT.primeExponent, exponent_power, ne_eq,
        Finset.mem_singleton] at hq ⊢
      split_ifs at hq with h <;> simp_all)
  simpa [GlobalPairCancel.primePowerSum, MaskedQuotientCRT.primeExponent,
    exponent_power, local_unit_one, CompatiblePrimeRawLocal.R_one_eq_Ctk] using hc
private theorem theta_prime (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (p : ExteriorPrime A) : D.theta (D.generator (primeIdeal p)) = vartheta C p := by
  rw [hD.theta_recipe _ (D.generates _).1]
  change WeightedFiniteCoefficient.Proof.thetaHom A
    (A.correctionTheta C.correction.Λ C.correction.G C.correction.η_id)
    (WeightedFiniteCoefficient.fieldUnit A _ _) = _
  rw [WeightedFiniteCoefficient.Proof.theta_associated A _ C.correction.theta_unit
    _ _ (D.generates _).1 (generator_generates C p).1
    ((D.generates _).2.trans (generator_generates C p).2.symm)]
  rfl
private theorem theta_split (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (c n : A.Exterior) (P : Finset (ExteriorPrime A))
    (hc : ∀ p, p ∉ P → idealPrimeExponent p.val.asIdeal c.val = 0)
    (hn : ∀ p, p ∉ P → idealPrimeExponent p.val.asIdeal n.val = 0) :
    D.theta (D.generator c * D.generator n ^ 3) = ∏ p ∈ P,
      vartheta C p ^ (idealPrimeExponent p.val.asIdeal c.val +
        3 * idealPrimeExponent p.val.asIdeal n.val) := by
  have ht : D.theta (D.generator c * D.generator n ^ 3) =
      D.theta (D.generator c) * D.theta (D.generator n) ^ 3 := by
    rw [hD.theta_recipe _ (mul_ne_zero (D.generates _).1 (pow_ne_zero _ (D.generates _).1)),
      hD.theta_recipe _ (D.generates _).1, hD.theta_recipe _ (D.generates _).1]
    change WeightedFiniteCoefficient.Proof.thetaHom A _ (WeightedFiniteCoefficient.fieldUnit A _ _) =
      WeightedFiniteCoefficient.Proof.thetaHom A _ (WeightedFiniteCoefficient.fieldUnit A _ _) *
        WeightedFiniteCoefficient.Proof.thetaHom A _ (WeightedFiniteCoefficient.fieldUnit A _ _) ^ 3
    rw [WeightedFiniteCoefficient.Proof.fieldUnit_mul A _ _ (D.generates c).1
      (pow_ne_zero _ (D.generates n).1), map_mul]
    congr 1
    have he : WeightedFiniteCoefficient.fieldUnit A (D.generator n ^ 3)
        (pow_ne_zero _ (D.generates n).1) =
        WeightedFiniteCoefficient.fieldUnit A (D.generator n) (D.generates _).1 ^ 3 := by
      apply Units.ext
      simp [WeightedFiniteCoefficient.fieldUnit]
    rw [he, map_pow]
  rw [ht, WeightedFiniteCoefficient.Proof.theta_factor A D σ η hS C.correction hD c P
    (WeightedFiniteCoefficient.Proof.support_factor A c P hc),
    WeightedFiniteCoefficient.Proof.theta_factor A D σ η hS C.correction hD n P
    (WeightedFiniteCoefficient.Proof.support_factor A n P hn),
    ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  change D.theta (D.generator (primeIdeal p)) ^ _ *
    (D.theta (D.generator (primeIdeal p)) ^ _) ^ 3 = _
  rw [theta_prime D hD p, ← pow_mul, ← pow_add, Nat.mul_comm]

private theorem phase_eq (U : RawFrequency A) (p : ExteriorPrime A) :
    (U.theta C p).val = GlobalPairCancel.frequencyTheta A σ (primeIdeal p) (U.unitPart C p) := by
  exact UnitCovariance.residueCoefficient_eq _ _

theorem finite_coefficient_factorization (U : RawFrequency A)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior)
    (P : Finset (ExteriorPrime A))
    (hsupport : ∀ p : ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal c.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal n.val = 0 ∧
      idealPrimeExponent p.val.asIdeal s.val = 0 ∧
      idealPrimeExponent p.val.asIdeal r.val = 0 ∧
      idealPrimeExponent p.val.asIdeal U.ideal.val = 0) :
    D.gammaTwo c * D.theta (D.generator c.val * D.generator n ^ 3) *
      comparisonPoissonFiniteCoefficient F A D c n s (U.u * D.generator r ^ 6) =
        ∏ p ∈ P, localCoefficient C U p
          (idealPrimeExponent p.val.asIdeal c.val.val)
          (idealPrimeExponent p.val.asIdeal n.val)
          (idealPrimeExponent p.val.asIdeal s.val)
          (idealPrimeExponent p.val.asIdeal r.val) := by
  let emb : ExteriorPrime A ↪ HeightOneSpectrum (𝓞 F) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let Q := P.map emb
  let E : P ≃ Q := Finset.equivMap emb P
  let ep : Q → ExteriorPrime A := fun v => (E.symm v).val
  have hep : ∀ v : Q, (ep v).val = v.val := by
    intro v
    exact congrArg Subtype.val (E.apply_symm_apply v)
  have hrec : GlobalPairCancel.HasArithmeticRecipes A σ hS C.correction.B D := by
    exact ⟨fun I => ⟨WeightedFiniteCoefficient.fieldUnit A _ (D.generates I).1,
      rfl, hD.generator_allowed I⟩, hD.character_recipe, hD.additive_recipe, hD.gammaTwo_recipe⟩
  have hfac : ∀ I ∈ ({c.val, n, s, r, U.ideal} : Finset A.Exterior),
      I.val = ∏ v : Q, v.val.asIdeal ^ idealPrimeExponent v.val.asIdeal I.val := by
    intro I hI
    have hs : ∀ p : ExteriorPrime A, p ∉ P → idealPrimeExponent p.val.asIdeal I.val = 0 := by
      intro p hp
      have ht := hsupport p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl | rfl | rfl
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
      · exact ht.2.2.2.1
      · exact ht.2.2.2.2
    have hr := WeightedFiniteCoefficient.Proof.support_factor A I P hs
    refine hr.trans ?_
    rw [← Finset.prod_coe_sort]
    apply Fintype.prod_equiv E
    intro v
    rfl
  have hsix : ∀ v : HeightOneSpectrum (𝓞 F), idealPrimeExponent v.asIdeal U.ideal.val ≤ 5 := by
    intro v
    by_cases hz : idealPrimeExponent v.asIdeal U.ideal.val = 0
    · simp [hz]
    · have hd : v.asIdeal ∣ U.ideal.val := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.count_ne_zero.mp hz)
      have hv : v.asIdeal ⊔ A.cS = ⊤ := by
        apply top_unique
        rw [← U.ideal.property.2]
        exact sup_le_sup_right (Ideal.dvd_iff_le.mp hd) _
      have hh : idealPrimeExponent v.asIdeal U.ideal.val < 6 := U.sixthFree ⟨v, hv⟩
      omega
  have hraw := (raw_global_pair_cancel A C.classGroup_trivial σ η hS C.correction D hrec
    c n s r U.ideal U.u U.generates hsix Q
    (fun v => primeIdeal (ep v)) (fun v => congrArg HeightOneSpectrum.asIdeal (hep v))
    (fun v => generator C (ep v)) (fun v => generator_generates C (ep v))
    (fun v => WeightedFiniteCoefficient.fieldUnit A _ (generator_generates C (ep v)).1)
    (fun v => rfl) (fun v => generator_allowed C (ep v)) hfac
    (fun v => U.unitPart C (ep v))
    (fun v => by simpa only [← hep v, RawFrequency.j] using (U.unitPart_spec C (ep v)).1)
    (fun v => (U.unitPart_spec C (ep v)).2)).2
  have hrawP : D.gammaTwo c * comparisonPoissonFiniteCoefficient F A D c n s
      (U.u * D.generator r ^ 6) = ∏ p ∈ P,
      gammaTwo C p ^ idealPrimeExponent p.val.asIdeal c.val.val *
      (U.theta C p).val ^ ((idealPrimeExponent p.val.asIdeal s.val : ℤ) -
        (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val : ℕ)) *
      Ctk C p (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val)
        (idealPrimeExponent p.val.asIdeal s.val)
        (idealPrimeExponent p.val.asIdeal U.ideal.val + 6 * idealPrimeExponent p.val.asIdeal r.val) := by
    refine hraw.trans ?_
    symm
    rw [← Finset.prod_coe_sort P]
    apply Fintype.prod_equiv E
    intro v
    dsimp only
    have hEv : (E v).val = v.val.val := by
      rw [← hep (E v)]
      simp [ep]
    simp only [hEv, ep, Equiv.symm_apply_apply, prime_sum_eq D hD, phase_eq U, gammaTwo]
  rw [show D.gammaTwo c * D.theta (D.generator c.val * D.generator n ^ 3) *
      comparisonPoissonFiniteCoefficient F A D c n s (U.u * D.generator r ^ 6) =
      (D.gammaTwo c * comparisonPoissonFiniteCoefficient F A D c n s (U.u * D.generator r ^ 6)) *
        D.theta (D.generator c.val * D.generator n ^ 3) by ring,
    hrawP, theta_split D hD c.val n P (fun p hp => (hsupport p hp).1)
      (fun p hp => (hsupport p hp).2.1), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  unfold localCoefficient
  dsimp only [RawFrequency.j]
  rw [show (idealPrimeExponent p.val.asIdeal s.val : ℤ) -
      (idealPrimeExponent p.val.asIdeal c.val.val + 3 * idealPrimeExponent p.val.asIdeal n.val : ℕ) =
      (idealPrimeExponent p.val.asIdeal s.val : ℤ) -
        (idealPrimeExponent p.val.asIdeal c.val.val : ℤ) -
        3 * (idealPrimeExponent p.val.asIdeal n.val : ℤ) by push_cast; ring]
  ring

theorem norm_weights_factorization
    (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior)
    (P : Finset (ExteriorPrime A))
    (hsupport : ∀ p : ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal c.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal n.val = 0 ∧
      idealPrimeExponent p.val.asIdeal s.val = 0 ∧
      idealPrimeExponent p.val.asIdeal r.val = 0)
    (ξ w z : ℂ) :
    comparisonRealPower (A.exteriorNorm c.val) (-1 / 2 - ξ) *
      comparisonRealPower (A.exteriorNorm n) (-1 - 3 * ξ) *
      comparisonRealPower (A.exteriorNorm s) (-w) *
      comparisonRealPower (A.exteriorNorm r) (-6 * z) =
        ∏ p ∈ P, qPower p
          (-(idealPrimeExponent p.val.asIdeal c.val.val : ℂ) * (1 / 2 + ξ) -
            (idealPrimeExponent p.val.asIdeal n.val : ℂ) * (1 + 3 * ξ) -
            (idealPrimeExponent p.val.asIdeal s.val : ℂ) * w -
            6 * (idealPrimeExponent p.val.asIdeal r.val : ℂ) * z) := by
  have fc := WeightedFiniteCoefficient.Proof.support_factor A c.val P
    (fun p hp => (hsupport p hp).1)
  have fn := WeightedFiniteCoefficient.Proof.support_factor A n P
    (fun p hp => (hsupport p hp).2.1)
  have fs := WeightedFiniteCoefficient.Proof.support_factor A s P
    (fun p hp => (hsupport p hp).2.2.1)
  have fr := WeightedFiniteCoefficient.Proof.support_factor A r P
    (fun p hp => (hsupport p hp).2.2.2)
  rw [WeightedFiniteCoefficient.Proof.power_factor A c.val P fc (-1 / 2 - ξ),
    WeightedFiniteCoefficient.Proof.power_factor A n P fn (-1 - 3 * ξ),
    WeightedFiniteCoefficient.Proof.power_factor A s P fs (-w),
    WeightedFiniteCoefficient.Proof.power_factor A r P fr (-6 * z)]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  simp only [qPower, LocalFiniteSums.Q, comparisonRealPower, LocalFiniteSums.primeIdeal,
    WeightedFiniteCoefficient.primeIdeal]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem weighted_summand_factorization (U : RawFrequency A)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior)
    (P : Finset (ExteriorPrime A))
    (hsupport : ∀ p : ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal c.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal n.val = 0 ∧
      idealPrimeExponent p.val.asIdeal s.val = 0 ∧
      idealPrimeExponent p.val.asIdeal r.val = 0 ∧
      idealPrimeExponent p.val.asIdeal U.ideal.val = 0)
    (ξ w z : ℂ) :
    comparisonEulerPoissonSummand F A D U.u ξ w z c n s r =
      ∏ p ∈ P, localCoefficient C U p
        (idealPrimeExponent p.val.asIdeal c.val.val)
        (idealPrimeExponent p.val.asIdeal n.val)
        (idealPrimeExponent p.val.asIdeal s.val)
        (idealPrimeExponent p.val.asIdeal r.val) *
        qPower p
          (-(idealPrimeExponent p.val.asIdeal c.val.val : ℂ) * (1 / 2 + ξ) -
            (idealPrimeExponent p.val.asIdeal n.val : ℂ) * (1 + 3 * ξ) -
            (idealPrimeExponent p.val.asIdeal s.val : ℂ) * w -
            6 * (idealPrimeExponent p.val.asIdeal r.val : ℂ) * z) := by
  have hnorm := norm_weights_factorization c n s r P
    (fun p hp => ⟨(hsupport p hp).1, (hsupport p hp).2.1,
      (hsupport p hp).2.2.1, (hsupport p hp).2.2.2.1⟩) ξ w z
  unfold comparisonEulerPoissonSummand
  rw [finite_coefficient_factorization U D hD c n s r P hsupport]
  simpa only [← Finset.prod_mul_distrib, mul_assoc] using
    congrArg (fun v : ℂ => (∏ p ∈ P, localCoefficient C U p
      (idealPrimeExponent p.val.asIdeal c.val.val)
      (idealPrimeExponent p.val.asIdeal n.val)
      (idealPrimeExponent p.val.asIdeal s.val)
      (idealPrimeExponent p.val.asIdeal r.val)) * v) hnorm

open CRTEulerSeparation.EulerIndex

def digit (U : RawFrequency A) (ξ w z : ℂ)
    (p : LocalFiniteSums.ExteriorPrime A) (d : FinsuppEulerProduct.Digit) : ℂ :=
  if d.1 ≤ 1 then localCoefficient C U p d.1 d.2.1 d.2.2.1 d.2.2.2 *
    LocalFiniteSums.qPower p (-(d.1 : ℂ) * (1 / 2 + ξ) - (d.2.1 : ℂ) * (1 + 3 * ξ) -
      (d.2.2.1 : ℂ) * w - 6 * (d.2.2.2 : ℂ) * z) else 0

theorem digit_zero (U : RawFrequency A) (ξ w z : ℂ)
    (p : LocalFiniteSums.ExteriorPrime A) : digit (C := C) U ξ w z p 0 = 1 := by
  simp [digit, localCoefficient, LocalFiniteSums.Ctk_zero_zero, LocalFiniteSums.qPower]

theorem coefficient_index (U : RawFrequency A)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (i : CRTAbsoluteSeries.ExteriorIndex A) :
    FinsuppEulerProduct.coefficient (digit (C := C) U ξ w z) (indexEquiv A i).val =
      comparisonEulerPoissonSummand F A D U.u ξ w z i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  let d := (indexEquiv A i).val
  let P := d.support ∪ (idealEquiv A U.ideal).support
  have hs : ∀ p : LocalFiniteSums.ExteriorPrime A, p ∉ P →
      idealPrimeExponent p.val.asIdeal i.1.val.val = 0 ∧
      idealPrimeExponent p.val.asIdeal i.2.1.val = 0 ∧
      idealPrimeExponent p.val.asIdeal i.2.2.1.val = 0 ∧
      idealPrimeExponent p.val.asIdeal i.2.2.2.val = 0 ∧
      idealPrimeExponent p.val.asIdeal U.ideal.val = 0 := by
    intro p hp
    have h := Finset.notMem_union.mp hp
    have hd := Finsupp.notMem_support_iff.mp h.1
    rw [show d p = _ from indexEquiv_apply A i p] at hd
    have hz := Finsupp.notMem_support_iff.mp h.2
    rw [idealEquiv_apply] at hz
    change (_, _, _, _) = (0, 0, 0, 0) at hd
    rcases Prod.mk.inj hd with ⟨h1, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h2, hrest⟩
    rcases Prod.mk.inj hrest with ⟨h3, h4⟩
    exact ⟨h1, h2, h3, h4, hz⟩
  rw [weighted_summand_factorization U D hD i.1 i.2.1 i.2.2.1 i.2.2.2 P hs]
  have he : ∀ p, digit (C := C) U ξ w z p (d p) = localCoefficient C U p
      (idealPrimeExponent p.val.asIdeal i.1.val.val)
      (idealPrimeExponent p.val.asIdeal i.2.1.val)
      (idealPrimeExponent p.val.asIdeal i.2.2.1.val)
      (idealPrimeExponent p.val.asIdeal i.2.2.2.val) *
      LocalFiniteSums.qPower p
        (-(idealPrimeExponent p.val.asIdeal i.1.val.val : ℂ) * (1 / 2 + ξ) -
          (idealPrimeExponent p.val.asIdeal i.2.1.val : ℂ) * (1 + 3 * ξ) -
          (idealPrimeExponent p.val.asIdeal i.2.2.1.val : ℂ) * w -
          6 * (idealPrimeExponent p.val.asIdeal i.2.2.2.val : ℂ) * z) := by
    intro p
    unfold digit
    rw [if_pos ((indexEquiv A i).property p)]
    rw [show d p = _ from indexEquiv_apply A i p]
  change (∏ p ∈ d.support, digit (C := C) U ξ w z p (d p)) = _
  rw [Finset.prod_subset (Finset.subset_union_left : d.support ⊆ P) (fun p hp hpd => ?_)]
  · exact Finset.prod_congr rfl (fun p hp => he p)
  · rw [Finsupp.notMem_support_iff.mp hpd, digit_zero]

theorem coefficient_invalid (U : RawFrequency A) (ξ w z : ℂ)
    (d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit)
    (hd : ¬ ∀ p, (d p).1 ≤ 1) :
    FinsuppEulerProduct.coefficient (digit (C := C) U ξ w z) d = 0 := by
  push Not at hd
  obtain ⟨p, hp⟩ := hd
  have hps : p ∈ d.support := by
    rw [Finsupp.mem_support_iff]
    intro h
    simp [h] at hp
  exact Finset.prod_eq_zero hps (by simp [digit, not_le.mpr hp])

theorem coefficient_summable (U : RawFrequency A)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (hξ : 3 / 2 < ξ.re) (hw : 2 < w.re) (hz : 1 / 6 < z.re) :
    Summable (fun d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit =>
      ‖FinsuppEulerProduct.coefficient (digit (C := C) U ξ w z) d‖) := by
  have hsub : Summable (fun d : {d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit //
      ∀ p, (d p).1 ≤ 1} => ‖FinsuppEulerProduct.coefficient (digit (C := C) U ξ w z) d.val‖) := by
    apply (indexEquiv A).summable_iff.mp
    simpa only [Function.comp_def, coefficient_index U D hD ξ w z] using
      comparisonSeries_summable A D σ η hS C.correction hD U.u ξ w z hξ hw hz
  exact (Subtype.val_injective.summable_iff (fun d hd => by
    have hn : ¬ ∀ p, (d p).1 ≤ 1 := by
      intro h
      exact hd ⟨⟨d, h⟩, rfl⟩
    rw [coefficient_invalid (C := C) U ξ w z d hn, norm_zero])).mp hsub

theorem coefficient_tsum (U : RawFrequency A)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) :
    (∑' d : LocalFiniteSums.ExteriorPrime A →₀ FinsuppEulerProduct.Digit,
      FinsuppEulerProduct.coefficient (digit (C := C) U ξ w z) d) =
      NormalizedProbe.separatedMellinSeries A D U.u ξ w z := by
  rw [NormalizedProbe.separatedMellinSeries_eq_tsum]
  rw [← tsum_subtype_eq_of_support_subset (s := {d : LocalFiniteSums.ExteriorPrime A →₀
      FinsuppEulerProduct.Digit | ∀ p, (d p).1 ≤ 1}) (by
    intro d hd
    by_contra hn
    exact hd (coefficient_invalid (C := C) U ξ w z d hn))]
  calc
    _ = ∑' i : CRTAbsoluteSeries.ExteriorIndex A,
        FinsuppEulerProduct.coefficient (digit (C := C) U ξ w z) (indexEquiv A i).val :=
      ((indexEquiv A).tsum_eq (fun d => FinsuppEulerProduct.coefficient
        (digit (C := C) U ξ w z) d.val)).symm
    _ = _ := tsum_congr (coefficient_index U D hD ξ w z)

theorem local_tsum (U : RawFrequency A) (ξ w z : ℂ)
    (p : LocalFiniteSums.ExteriorPrime A) :
    (∑' d : FinsuppEulerProduct.Digit, digit (C := C) U ξ w z p d) =
      LocalFiniteSums.f C p (U.j p) (U.theta C p) ξ w z := by
  rw [← tsum_subtype_eq_of_support_subset (s := {d : FinsuppEulerProduct.Digit | d.1 ≤ 1})
    (by
      intro d hd
      by_contra hn
      change ¬ d.1 ≤ 1 at hn
      exact hd (by simp [digit, hn]))]
  calc
    _ = ∑' i : Fin 2 × ℕ × ℕ × ℕ, digit (C := C) U ξ w z p (localIndexEquiv i).val :=
      (localIndexEquiv.tsum_eq (fun d => digit (C := C) U ξ w z p d.val)).symm
    _ = LocalFiniteSums.f C p (U.j p) (U.theta C p) ξ w z := by
      apply tsum_congr
      intro i
      unfold digit
      rw [if_pos (localIndexEquiv i).property]
      rfl

theorem hasProd_local_series (C : A.GeneralArithmeticContext σ η hS) (U : RawFrequency A)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (ξ w z : ℂ) (hξ : 3 / 2 < ξ.re) (hw : 2 < w.re) (hz : 1 / 6 < z.re) :
    HasProd (fun p : ExteriorPrime A => f C p (U.j p) (U.theta C p) ξ w z)
      (NormalizedProbe.separatedMellinSeries A D U.u ξ w z) := by
  have h := FinsuppEulerProduct.hasProd (digit (C := C) U ξ w z)
    (digit_zero (C := C) U ξ w z) (coefficient_summable U D hD ξ w z hξ hw hz)
  simpa only [local_tsum, coefficient_tsum U D hD ξ w z] using h

end RawCRT

private theorem raw_primitive_variables_zero
    (C : A.GeneralArithmeticContext σ η hS) (U : RawFrequency A)
    (p : ExteriorPrime A) (hp : (U.j p).val ≠ 0) (ξ w : ℂ) :
    CorrectionFactors.W (σ := σ) p U.u w = 0 ∧
      CorrectionFactors.D (σ := σ) (η := η) p U.u ξ = 0 := by
  obtain ⟨r, a, hr, har, ha⟩ := C.allowed_integral U.ideal
  have hrAllowed : A.IsAllowed C.correction.B
      (Units.mk0 (r : F) (by exact_mod_cast hr.1)) := by
    convert ha using 1
    apply Units.ext
    exact har.symm
  let V : CorrectionFactors.Frequency C := ⟨r, U.ideal, hr, hrAllowed, U.sixthFree⟩
  have hassoc : Associated r U.u := Ideal.span_singleton_eq_span_singleton.mp
    (hr.2.trans U.generates.2.symm)
  obtain ⟨eps, heps⟩ := hassoc
  have hv : (V.j p).val ≠ 0 := hp
  obtain ⟨hW, hD⟩ := CorrectionFactors.primitive_variables_zero C V p hv ξ w
  have hmul : chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) =
      chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) r) *
        chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (eps : A.R)) := by
    rw [← heps, map_mul, map_mul]
  change CorrectionFactors.W (σ := σ) p r w = 0 at hW
  change CorrectionFactors.D (σ := σ) (η := η) p r ξ = 0 at hD
  constructor
  · unfold CorrectionFactors.W at *
    rw [hmul]
    calc
      _ = (chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) r) *
        qPower p (-w)) * chi (σ := σ) p
          (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (eps : A.R)) := by ring
      _ = 0 := by rw [hW, zero_mul]
  · unfold CorrectionFactors.D at *
    rw [hmul, star_mul]
    calc
      _ = (η p.val.asIdeal * star (chi (σ := σ) p
        (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) r)) * qPower p (-ξ)) *
        star (chi (σ := σ) p
          (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (eps : A.R))) := by ring
      _ = 0 := by rw [hD, zero_mul]

 def rawPrimeEquiv : ExteriorPrime A ≃ ExteriorIdealEuler.PrimeIndex A.cS where
  toFun p := ⟨primeIdeal p, p.val.prime⟩
  invFun p := ⟨⟨p.val.val, (Ideal.prime_iff_isPrime p.val.property.1).mp p.property,
    p.val.property.1⟩, p.val.property.2⟩
  left_inv p := by rfl
  right_inv p := by rfl

private lemma raw_normPower_eq (p : ExteriorPrime A) (s : ℂ) :
    (Ideal.absNorm p.val.asIdeal : ℂ) ^ s = qPower p s := by
  have hn : (0 : ℝ) < (Ideal.absNorm p.val.asIdeal : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one
      (NumberField.HeightOneSpectrum.one_lt_absNorm p.val))
  have hne : (Ideal.absNorm p.val.asIdeal : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hne]
  have hl : Complex.log (Ideal.absNorm p.val.asIdeal : ℂ) =
      (Real.log (Ideal.absNorm p.val.asIdeal : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hn.le).symm
  rw [hl]
  change Complex.exp _ = Complex.exp (s * _)
  congr 1
  simp only [Q, SArithmeticData.exteriorNorm, idealNorm, primeIdeal]
  ring

private lemma raw_term_plus (U : RawFrequency A) (p : ExteriorPrime A) (s : ℂ) :
    ExteriorIdealEuler.primeTerm (plusExteriorCoefficient σ U) s (rawPrimeEquiv p) =
      CorrectionFactors.W (σ := σ) p U.u s := by
  change plusExteriorCoefficient σ U (primeIdeal p) *
    (Ideal.absNorm p.val.asIdeal : ℂ) ^ (-s) = _
  rw [raw_normPower_eq]
  rfl

private lemma raw_term_minus (U : RawFrequency A) (p : ExteriorPrime A) (s : ℂ) :
    ExteriorIdealEuler.primeTerm (minusExteriorCoefficient σ η U) s (rawPrimeEquiv p) =
      CorrectionFactors.D (σ := σ) (η := η) p U.u s := by
  change minusExteriorCoefficient σ η U (primeIdeal p) *
    (Ideal.absNorm p.val.asIdeal : ℂ) ^ (-s) = _
  rw [raw_normPower_eq]
  rfl

private lemma raw_term_zeta (p : ExteriorPrime A) (z : ℂ) :
    ExteriorIdealEuler.primeTerm (fun _ : A.Exterior => (1 : ℂ)) (6 * z)
      (rawPrimeEquiv p) = CorrectionFactors.V p z := by
  change 1 * (Ideal.absNorm p.val.asIdeal : ℂ) ^ (-(6 * z)) = _
  rw [one_mul, raw_normPower_eq]
  unfold CorrectionFactors.V
  congr 1
  ring

theorem initial_absolute_euler
    (C : A.GeneralArithmeticContext σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (U : RawFrequency A) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    Summable (fun i : ExteriorSquarefreeIdeal A.cS × A.Exterior × A.Exterior × A.Exterior =>
      ‖comparisonEulerPoissonSummand F A D U.u ξ w z
        i.1 i.2.1 i.2.2.1 i.2.2.2‖) ∧
    Multipliable (fun p : ExteriorPrime A => localCorrection C U p ξ w z) ∧
    minusL σ η U ξ ≠ 0 ∧
    comparisonEulerPoissonSeries F A D U.u ξ w z * minusL σ η U ξ =
      InitialSeparatedEuler.zetaS A (6 * z) * plusL σ U w *
        correctionProduct C U ξ w z := by
  have hξ' : 3 / 2 < ξ.re := by rw [hξ]; norm_num
  have hw' : 2 < w.re := by rw [hw]; norm_num
  have hz' : 1 / 6 < z.re := by rw [hz]; norm_num
  have hx : (ξ, w, z) ∈ CorrectionFactors.Omega := by
    apply Or.inl
    change _ ∧ _ ∧ _
    rw [hξ, hw, hz]
    norm_num
  refine ⟨comparisonSeries_summable A D σ η hS C.correction hD U.u ξ w z
    hξ' hw' hz', raw_correction_multipliable C U (ξ, w, z) hx,
    raw_minusL_ne_zero U ξ (by rw [hξ]; norm_num), ?_⟩
  have hξ1 : 1 < ξ.re := by rw [hξ]; norm_num
  have hw1 : 1 < w.re := by rw [hw]; norm_num
  have hz1 : 1 < (6 * z).re := by norm_num [hz]
  have hm := ExteriorIdealEuler.exterior_ideal_euler _ (raw_minus_isCoefficient (σ := σ) (η := η) U) ξ hξ1
  have hp := ExteriorIdealEuler.exterior_ideal_euler _ (raw_plus_isCoefficient (σ := σ) U) w hw1
  have hzeta := ExteriorIdealEuler.exterior_ideal_euler _
    (ExteriorIdealEuler.constant_one_isCoefficient A.cS) (6 * z) hz1
  have hne : minusL σ η U ξ ≠ 0 := raw_minusL_ne_zero U ξ hξ1
  have hDen : HasProd (fun p : ExteriorPrime A =>
      1 - CorrectionFactors.D (σ := σ) (η := η) p U.u ξ) (minusL σ η U ξ)⁻¹ := by
    have h := (rawPrimeEquiv (A := A)).hasProd_iff.mpr hm.2.2.2
    simpa only [Function.comp_def, raw_term_minus, minusL,
      InitialSeparatedEuler.dirichletSeries] using h
  have hW : HasProd (fun p : ExteriorPrime A =>
      (1 - CorrectionFactors.W (σ := σ) p U.u w)⁻¹) (plusL σ U w) := by
    have h := (rawPrimeEquiv (A := A)).hasProd_iff.mpr hp.2.1
    simpa only [Function.comp_def, ExteriorIdealEuler.factor, raw_term_plus,
      plusL, InitialSeparatedEuler.dirichletSeries] using h
  have hV : HasProd (fun p : ExteriorPrime A =>
      (1 - CorrectionFactors.V p z)⁻¹) (InitialSeparatedEuler.zetaS A (6 * z)) := by
    have h := (rawPrimeEquiv (A := A)).hasProd_iff.mpr hzeta.2.1
    simpa only [Function.comp_def, ExteriorIdealEuler.factor, raw_term_zeta,
      ExteriorIdealEuler.summand, one_mul, InitialSeparatedEuler.zetaS] using h
  have hH := (raw_correction_multipliable C U (ξ, w, z) hx).hasProd
  have hprod := ((hDen.mul hV).mul hW).mul hH
  have hlocal (p : ExteriorPrime A) :
      f C p (U.j p) (U.theta C p) ξ w z =
      (1 - CorrectionFactors.D (σ := σ) (η := η) p U.u ξ) *
        (1 - CorrectionFactors.V p z)⁻¹ *
        (1 - CorrectionFactors.W (σ := σ) p U.u w)⁻¹ *
        localCorrection C U p ξ w z := by
    have hsub {a : ℂ} (ha : ‖a‖ < 1) : 1 - a ≠ 0 := by
      intro he
      have he' : a = 1 := (sub_eq_zero.mp he).symm
      simpa [he'] using ha
    have hv : 1 - CorrectionFactors.V p z ≠ 0 := by
      apply hsub
      rw [← raw_term_zeta]
      exact ExteriorIdealEuler.norm_primeTerm_lt_one _
        (ExteriorIdealEuler.constant_one_isCoefficient A.cS) (6 * z) hz1 _
    have hwne : 1 - CorrectionFactors.W (σ := σ) p U.u w ≠ 0 := by
      apply hsub
      rw [← raw_term_plus U]
      exact ExteriorIdealEuler.norm_primeTerm_lt_one _ (raw_plus_isCoefficient U) w hw1 _
    have hdne : 1 - CorrectionFactors.D (σ := σ) (η := η) p U.u ξ ≠ 0 := by
      apply hsub
      rw [← raw_term_minus U]
      exact ExteriorIdealEuler.norm_primeTerm_lt_one _ (raw_minus_isCoefficient U) ξ hξ1 _
    by_cases hj : (U.j p).val = 0
    · have hu : U.u = U.unitPart C p := by
        simpa [hj] using (U.unitPart_spec C p).1
      have hunit := raw_good_unit C U p hj
      have hθ : (U.theta C p).val = chi (σ := σ) p
          (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
        rw [hu]
        rfl
      have hf : f C p (U.j p) (U.theta C p) ξ w z =
          CorrectionFactors.goodRational C p U.u ξ w z := by
        have hformula := (good_euler_series_initial_boundary C p U.u hunit
          (U.theta C p) hθ ξ w z (by rw [hξ]) (by rw [hw]) (by rw [hz])).2
        have hj0 : U.j p = 0 := Fin.ext hj
        rw [hj0]
        simpa [CorrectionFactors.goodRational, CorrectionFactors.V,
          CorrectionFactors.W, CorrectionFactors.D, CorrectionFactors.E, hθ] using hformula
      rw [hf]
      simp only [localCorrection, hj, ↓reduceIte, CorrectionFactors.goodFactor]
      field_simp
    · obtain ⟨hW, hD⟩ := raw_primitive_variables_zero C U p hj ξ w
      simp only [localCorrection, hj, ↓reduceIte, CorrectionFactors.badFactor, hW, hD]
      field_simp
  have hseries : HasProd (fun p : ExteriorPrime A =>
      f C p (U.j p) (U.theta C p) ξ w z)
      (comparisonEulerPoissonSeries F A D U.u ξ w z) :=
    RawCRT.hasProd_local_series C U D hD ξ w z hξ' hw' hz'
  have heq := hseries.unique (hprod.congr_fun hlocal)
  rw [heq]
  change (minusL σ η U ξ)⁻¹ * InitialSeparatedEuler.zetaS A (6 * z) *
    plusL σ U w * correctionProduct C U ξ w z * minusL σ η U ξ = _
  field_simp

theorem initial_euler_quotient
    (C : A.GeneralArithmeticContext σ η hS)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : WeightedFiniteCoefficient.ArithmeticCompatibility A D σ η hS C.correction)
    (U : RawFrequency A) (ξ w z : ℂ)
    (hξ : ξ.re = 4) (hw : w.re = 4) (hz : z.re = 2) :
    comparisonEulerPoissonSeries F A D U.u ξ w z =
      InitialSeparatedEuler.zetaS A (6 * z) * plusL σ U w *
        correctionProduct C U ξ w z / minusL σ η U ξ := by
  obtain ⟨_, _, hn, he⟩ := initial_absolute_euler C D hD U ξ w z hξ hw hz
  exact (eq_div_iff hn).mpr he

end DedekindZetaZeroFree.AllRowEuler.InitialSeparation

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.MaskedPrimitiveInducers
section







namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain LocalFiniteSums
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

def rawDeletionSet {A : SArithmeticData F}
    (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :=
  (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ∪
    {v | U.ideal.val ≤ v.asIdeal}

section Raw

variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η' : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private theorem rawDeletionSet_finite
    (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    (rawDeletionSet U).Finite := by
  unfold rawDeletionSet
  apply Set.Finite.union
  · exact A.Sf.finite_toSet
  · let s : Finset (Ideal (𝓞 F)) := (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).toFinset
    have hinj : Function.Injective (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal) :=
      HeightOneSpectrum.asIdeal_injective
    have hsub : {v : HeightOneSpectrum (𝓞 F) | U.ideal.val ≤ v.asIdeal} ⊆
        (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal) ⁻¹' (↑s : Set (Ideal (𝓞 F))) := by
      intro v hv
      simp only [Set.mem_preimage, Finset.mem_coe]
      exact Multiset.mem_toFinset.mpr
        ((Ideal.mem_normalizedFactors_iff U.ideal.property.1).mpr ⟨v.isPrime, hv⟩)
    exact (s.finite_toSet.preimage hinj.injOn).subset hsub

private theorem raw_coefficients_zero_at_frequency_primes
    (C : A.GeneralArithmeticContext σ η' hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (p : ExteriorPrime A) (hp : (U.j p).val ≠ 0) :
    AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (primeIdeal p) = 0 ∧
      AllRowEuler.InitialSeparation.minusExteriorCoefficient σ η' U (primeIdeal p) = 0 := by
  letI : Nontrivial (A.R ⧸ A.extendIdeal (primeIdeal p)) :=
    Ideal.Quotient.nontrivial_iff.mpr
      (A.residue_extendIdeal_ne_top (primeIdeal p) p.val.isPrime.ne_top)
  have hg : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) (generator C p) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← (generator_generates C p).2]
    exact Ideal.mem_span_singleton_self _
  have hu : Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u = 0 := by
    rw [(AllRowEuler.InitialSeparation.RawFrequency.unitPart_spec C U p).1, map_mul, map_pow,
      hg, zero_pow hp, zero_mul]
  have hchi : chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) = 0 := by
    rw [hu, MulChar.map_zero]
  refine ⟨?_, ?_⟩
  · exact hchi
  · rw [AllRowEuler.InitialSeparation.minusExteriorCoefficient]
    rw [show AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (primeIdeal p) =
      chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) from rfl,
      hchi, star_zero, mul_zero]

private theorem raw_exterior_prime_identification
    (C : A.GeneralArithmeticContext σ η' hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ ψ : Detector.PrimitiveFrequencyCharacter F)
    (hχ : Detector.IsKummerFrequencyCharacter F A.zeta12 σ
      (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) χ)
    (hψ : Detector.conductorSupportedOn F (rawDeletionSet U) ψ)
    (htwist : ∀ J : Ideal (𝓞 F), J ≠ ⊥ →
      J ⊔ (A.modulus * χ.conductor * ψ.conductor) = ⊤ →
      ψ.character J = η' J * star (χ.character J)) :
    ∀ p : ExteriorPrime A, (U.j p).val = 0 →
      (p.val.asIdeal ⊔ χ.conductor = ⊤ ∧ p.val.asIdeal ⊔ ψ.conductor = ⊤ ∧
        p.val.asIdeal ⊔ A.modulus = ⊤) ∧
      (AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (primeIdeal p) =
        χ.character p.val.asIdeal ∧
       AllRowEuler.InitialSeparation.minusExteriorCoefficient σ η' U (primeIdeal p) =
        ψ.character p.val.asIdeal) := by
  classical
  intro p hj
  have hv : p.val ∉ A.Sf :=
    ArithmeticContext.actual_exterior_prime_outside A (primeIdeal p) p.val rfl
  have he : idealPrimeExponent p.val.asIdeal U.ideal.val = 0 := hj
  have hnot : ¬ U.ideal.val ≤ p.val.asIdeal := by
    intro hle
    have hm := (Ideal.mem_normalizedFactors_iff U.ideal.property.1).mpr
      ⟨p.val.isPrime, hle⟩
    exact (Multiset.count_eq_zero.mp he) hm
  have huval : p.val.valuation F (U.u : F) = 1 := by
    exact ArithmeticContext.actual_generator_valuation_unit A U.ideal U.u
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) U.generates rfl p.val hv hnot
  obtain ⟨hpc, j, hjval, hjchar⟩ := hχ p.val hv huval
  have hpp : p.val.asIdeal ⊔ ψ.conductor = ⊤ := by
    apply (codisjoint_iff.mp ((Ideal.isMaximal_def.mp p.val.isMaximal).not_le_iff_codisjoint.mp ?_))
    intro hle
    rcases hψ p.val hle with h | h
    · exact hv h
    · exact hnot h
  have hpm : p.val.asIdeal ⊔ A.modulus = ⊤ := by
    apply (codisjoint_iff.mp ((Ideal.isMaximal_def.mp p.val.isMaximal).not_le_iff_codisjoint.mp ?_))
    intro hle
    exact hv (A.modulus_support p.val hle)
  have htw := htwist p.val.asIdeal p.val.ne_bot (by
    rw [Ideal.sup_mul_eq_of_coprime_right hpp,
      Ideal.sup_mul_eq_of_coprime_right hpc, hpm])
  have hunit : IsUnit (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) := by
    have hs := AllRowEuler.InitialSeparation.RawFrequency.unitPart_spec C U p
    rw [hj, pow_zero, one_mul] at hs
    rw [hs.1]
    exact hs.2
  let q := Ideal.Quotient.mk (A.extendIdeal (primeIdeal p))
  let z : A.R := algebraMap (𝓞 F) A.R A.primitive_zeta12.toInteger
  have hz : (z : F) = A.zeta12 := A.primitive_zeta12.coe_toInteger
  have hred : q (z ^ (2 * j.val)) = q U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) := by
    have hlt : p.val.valuation F
        ((U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) - z ^ (2 * j.val) : A.R) : F) < 1 := by
      simpa only [Units.val_mk0, Subalgebra.coe_sub, Subalgebra.coe_pow, hz, pow_mul] using hjval
    have hzero : q (U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) - z ^ (2 * j.val)) = 0 := by
      apply (A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl).injective
      rw [map_zero]
      change (A.exteriorLocalResidueEquiv (primeIdeal p) p.val rfl)
        (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) _) = 0
      rw [A.exteriorLocalResidueEquiv_apply (primeIdeal p) p.val rfl]
      apply (IsLocalRing.residue_eq_zero_iff _).mpr
      apply (Valuation.mem_maximalIdeal_iff (p.val.adicCompletion F) Valued.v).mpr
      change Valued.v ((WithVal.toVal (p.val.valuation F)
        ((U.u ^ ((Ideal.absNorm p.val.asIdeal - 1) / 6) - z ^ (2 * j.val) : A.R) : F) :
        WithVal (p.val.valuation F)) : p.val.adicCompletion F) < 1
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    rw [map_sub, map_pow] at hzero
    exact (sub_eq_zero.mp hzero).symm
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨k, hk, hkchar, hkred⟩ :=
    A.sexticResidueFamily_normalized.2.1 (primeIdeal p) p.val rfl u
  rw [A.exteriorResidue_card, hu] at hkred
  have hkj : k = j.val :=
    (A.exterior_sextic_primitive (primeIdeal p) p.val.isPrime.ne_top).pow_inj hk j.isLt (by
      have hh := hkred.trans hred.symm
      simpa only [z, ← map_pow, pow_mul] using hh)
  have hchi : chi (σ := σ) p (q U.u) = χ.character p.val.asIdeal := by
    rw [← hu]
    simp only [chi, SArithmeticData.sexticResiduePowerChar, SArithmeticData.sexticExponent,
      show (1 : ℤ) % 6 = 1 from rfl, Int.toNat_one, pow_one, MulChar.ofUnitHom_coe,
      MonoidHom.comp_apply, Units.coe_map, hkchar, hkj, hjchar, pow_mul]
    rfl
  refine ⟨⟨hpc, hpp, hpm⟩, ?_, ?_⟩
  · exact hchi
  · rw [AllRowEuler.InitialSeparation.minusExteriorCoefficient]
    rw [show AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (primeIdeal p) =
      chi (σ := σ) p (Ideal.Quotient.mk (A.extendIdeal (primeIdeal p)) U.u) from rfl]
    rw [hchi]
    exact htw.symm

private theorem raw_multiplicative_mask_identification
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ : Detector.PrimitiveFrequencyCharacter F)
    (f : Ideal (𝓞 F) → ℂ) (hone : f ⊤ = 1)
    (hmul : ∀ I J : Ideal (𝓞 F), f (I * J) = f I * f J)
    (houtside : ∀ I : Ideal (𝓞 F), ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) → f I = 0)
    (hprime : ∀ p : ExteriorPrime A,
      f p.val.asIdeal = if (U.j p).val = 0 then χ.character p.val.asIdeal else 0) :
    ∀ I : Ideal (𝓞 F), f I = Detector.deletedPrimitiveIdealCoefficient F χ
      ((A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | U.ideal.val ≤ v.asIdeal}) I := by
  classical
  let D : Set (HeightOneSpectrum (𝓞 F)) :=
    (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∪ {v | U.ideal.val ≤ v.asIdeal}
  let g : Ideal (𝓞 F) → ℂ := Detector.deletedPrimitiveIdealCoefficient F χ D
  have hdelete (v : HeightOneSpectrum (𝓞 F)) :
      (∃ w ∈ D, v.asIdeal ≤ w.asIdeal) ↔ v ∈ D := by
    constructor
    · rintro ⟨w, hw, hvw⟩
      have he : v = w := HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le w.isPrime.ne_top hvw)
      simpa [he] using hw
    · intro hv
      exact ⟨v, hv, le_rfl⟩
  have hgprime (v : HeightOneSpectrum (𝓞 F)) :
      g v.asIdeal = if v ∈ D then 0 else χ.character v.asIdeal := by
    simp only [g, Detector.deletedPrimitiveIdealCoefficient, hdelete]
  have hexterior (v : HeightOneSpectrum (𝓞 F)) :
      v.asIdeal ⊔ A.cS = ⊤ ↔ v ∉ A.Sf := by
    constructor
    · intro h hv
      have hc : A.cS ≤ v.asIdeal :=
        v.isPrime.prod_le.mpr ⟨v, hv, le_rfl⟩
      exact v.isPrime.ne_top (top_le_iff.mp (h ▸ sup_le le_rfl hc))
    · intro hv
      by_contra hn
      have he : v.asIdeal = v.asIdeal ⊔ A.cS :=
        v.isMaximal.eq_of_le hn le_sup_left
      have hc : A.cS ≤ v.asIdeal := le_sup_right.trans_eq he.symm
      obtain ⟨w, hw, hwv⟩ := v.isPrime.prod_le.mp hc
      exact hv ((HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hwv)) ▸ hw)
  have hprimes (v : HeightOneSpectrum (𝓞 F)) : f v.asIdeal = g v.asIdeal := by
    by_cases hv : v ∈ A.Sf
    · rw [houtside v.asIdeal (by simpa [v.ne_bot] using (hexterior v).not.mpr (by simpa using hv)),
        hgprime]
      simp [D, hv]
    · let p : ExteriorPrime A := ⟨v, (hexterior v).mpr hv⟩
      have hj : (U.j p).val = 0 ↔ ¬ U.ideal.val ≤ v.asIdeal := by
        change idealPrimeExponent v.asIdeal U.ideal.val = 0 ↔ _
        rw [idealPrimeExponent, Multiset.count_eq_zero,
          Ideal.mem_normalizedFactors_iff U.ideal.property.1]
        simp [v.isPrime]
      rw [hprime p, hgprime]
      by_cases hd : U.ideal.val ≤ v.asIdeal
      · simp [D, hv, hd, hj.not.mpr (by simpa using hd)]
      · simp [D, hv, hd, hj.mpr hd, p]
  have hgmul (I J : Ideal (𝓞 F)) : g (I * J) = g I * g J := by
    have hd : (∃ v ∈ D, I * J ≤ v.asIdeal) ↔
        (∃ v ∈ D, I ≤ v.asIdeal) ∨ (∃ v ∈ D, J ≤ v.asIdeal) := by
      constructor
      · rintro ⟨v, hv, hIJ⟩
        exact (v.isPrime.mul_le.mp hIJ).elim
          (fun h => Or.inl ⟨v, hv, h⟩) (fun h => Or.inr ⟨v, hv, h⟩)
      · rintro (⟨v, hv, hI⟩ | ⟨v, hv, hJ⟩)
        · exact ⟨v, hv, Ideal.mul_le_left.trans hI⟩
        · exact ⟨v, hv, Ideal.mul_le_right.trans hJ⟩
    simp only [g, Detector.deletedPrimitiveIdealCoefficient, hd]
    split_ifs <;> simp_all [RayClassCharacter.map_mul']
  intro I
  change f I = g I
  refine WfDvdMonoid.induction_on_irreducible (motive := fun I => f I = g I) I ?_ ?_ ?_
  · have hf0 : f ⊥ = 0 := houtside ⊥ (by simp)
    change f ⊥ = g ⊥
    rw [hf0]
    simp [g, Detector.deletedPrimitiveIdealCoefficient,
      (χ.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)]
  · intro I hI
    have he : I = ⊤ := Ideal.isUnit_iff.mp hI
    subst I
    rw [hone]
    have hd : ¬ ∃ v ∈ D, (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal := by
      rintro ⟨v, _, hv⟩
      exact v.isPrime.ne_top (top_le_iff.mp hv)
    simp only [g, Detector.deletedPrimitiveIdealCoefficient, if_neg hd,
      RayClassCharacter.map_top']
  · intro J p hJ hp hInd
    let v : HeightOneSpectrum (𝓞 F) :=
      ⟨p, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp),
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).ne_zero⟩
    change f (p * J) = g (p * J)
    rw [hmul, hgmul, hInd, hprimes v]

 def rawPlusCoefficient (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I : Ideal (𝓞 F)) : ℂ :=
  if hI : I ≠ ⊥ ∧ I ⊔ A.cS = ⊤ then
    AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U ⟨I, hI⟩ else 0

 def rawMinusCoefficient (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I : Ideal (𝓞 F)) : ℂ :=
  η I * star (rawPlusCoefficient σ U I)

private theorem exterior_mul_iff (I J : Ideal (𝓞 F)) :
    (I * J ≠ ⊥ ∧ I * J ⊔ A.cS = ⊤) ↔
      (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) ∧ (J ≠ ⊥ ∧ J ⊔ A.cS = ⊤) := by
  constructor
  · intro h
    have hI : I ⊔ A.cS = ⊤ := top_unique (by
      rw [← h.2]; exact sup_le_sup_right Ideal.mul_le_left _)
    have hJ : J ⊔ A.cS = ⊤ := top_unique (by
      rw [← h.2]; exact sup_le_sup_right Ideal.mul_le_right _)
    exact ⟨⟨left_ne_zero_of_mul h.1, hI⟩, right_ne_zero_of_mul h.1, hJ⟩
  · rintro ⟨hI, hJ⟩
    refine ⟨mul_ne_zero hI.1 hJ.1, ?_⟩
    rw [Ideal.mul_sup_eq_of_coprime_left hI.2]
    exact hJ.2

private theorem raw_plus_ext_mul (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I J : A.Exterior) :
    AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U (ExteriorIdealEuler.mul I J) =
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U I *
        AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U J := by
  have hb : ∀ K : A.Exterior,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient σ U K =
        σ (A.sexticResidue K U.u) := fun K =>
    AllRowEuler.UnitCovariance.residueCoefficient_eq (σ := σ) K U.u
  rw [hb, hb, hb,
    show A.sexticResidue (ExteriorIdealEuler.mul I J) U.u =
      A.sexticResidue I U.u * A.sexticResidue J U.u from
      A.sexticResidueFamily_normalized.2.2 I J _ rfl U.u,
    map_mul]

private theorem raw_plus_mul (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I J : Ideal (𝓞 F)) :
    rawPlusCoefficient σ U (I * J) = rawPlusCoefficient σ U I * rawPlusCoefficient σ U J := by
  have he := exterior_mul_iff (A := A) I J
  unfold rawPlusCoefficient
  by_cases hI : I ≠ ⊥ ∧ I ⊔ A.cS = ⊤
  · by_cases hJ : J ≠ ⊥ ∧ J ⊔ A.cS = ⊤
    · rw [dif_pos (he.mpr ⟨hI, hJ⟩), dif_pos hI, dif_pos hJ]
      exact raw_plus_ext_mul σ U ⟨I, hI⟩ ⟨J, hJ⟩
    · rw [dif_neg (fun h => hJ (he.mp h).2), dif_pos hI, dif_neg hJ, mul_zero]
  · rw [dif_neg (fun h => hI (he.mp h).1), dif_neg hI, zero_mul]

private theorem raw_minus_mul (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) (I J : Ideal (𝓞 F)) :
    rawMinusCoefficient σ η U (I * J) =
      rawMinusCoefficient σ η U I * rawMinusCoefficient σ η U J := by
  unfold rawMinusCoefficient
  rw [raw_plus_mul, RayClassCharacter.map_mul', star_mul]
  ring

private theorem raw_plus_one (σ : F →+* ℂ)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    rawPlusCoefficient σ U ⊤ = 1 := by
  have h := (AllRowEuler.InitialSeparation.raw_plus_isCoefficient (σ := σ) U).map_one
  simpa [rawPlusCoefficient, ExteriorIdealEuler.one] using h

private theorem raw_minus_one (σ : F →+* ℂ) (η : RayClassCharacter F A.modulus)
    (U : AllRowEuler.InitialSeparation.RawFrequency A) :
    rawMinusCoefficient σ η U ⊤ = 1 := by
  unfold rawMinusCoefficient
  rw [raw_plus_one, star_one, RayClassCharacter.map_top', mul_one]

private theorem raw_plus_prime_value
    (C : A.GeneralArithmeticContext σ η' hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ ψ : Detector.PrimitiveFrequencyCharacter F)
    (hχ : Detector.IsKummerFrequencyCharacter F A.zeta12 σ
      (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) χ)
    (hψ : Detector.conductorSupportedOn F (rawDeletionSet U) ψ)
    (htwist : ∀ J : Ideal (𝓞 F), J ≠ ⊥ →
      J ⊔ (A.modulus * χ.conductor * ψ.conductor) = ⊤ →
      ψ.character J = η' J * star (χ.character J))
    (p : ExteriorPrime A) :
    rawPlusCoefficient σ U p.val.asIdeal =
      if (U.j p).val = 0 then χ.character p.val.asIdeal else 0 := by
  by_cases hp : (U.j p).val = 0
  · rw [if_pos hp]
    have h := (raw_exterior_prime_identification C U χ ψ hχ hψ htwist p hp).2.1
    unfold rawPlusCoefficient
    rw [dif_pos ⟨p.val.ne_bot, p.property⟩]
    exact h
  · rw [if_neg hp]
    have h := (raw_coefficients_zero_at_frequency_primes C U p hp).1
    unfold rawPlusCoefficient
    rw [dif_pos ⟨p.val.ne_bot, p.property⟩]
    exact h

private theorem raw_minus_prime_value
    (C : A.GeneralArithmeticContext σ η' hS)
    (U : AllRowEuler.InitialSeparation.RawFrequency A)
    (χ ψ : Detector.PrimitiveFrequencyCharacter F)
    (hχ : Detector.IsKummerFrequencyCharacter F A.zeta12 σ
      (A.Sf : Set (HeightOneSpectrum (𝓞 F)))
      (Units.mk0 (U.u : F) (by exact_mod_cast U.generates.1)) χ)
    (hψ : Detector.conductorSupportedOn F (rawDeletionSet U) ψ)
    (htwist : ∀ J : Ideal (𝓞 F), J ≠ ⊥ →
      J ⊔ (A.modulus * χ.conductor * ψ.conductor) = ⊤ →
      ψ.character J = η' J * star (χ.character J))
    (p : ExteriorPrime A) :
    rawMinusCoefficient σ η' U p.val.asIdeal =
      if (U.j p).val = 0 then ψ.character p.val.asIdeal else 0 := by
  by_cases hp : (U.j p).val = 0
  · rw [if_pos hp]
    obtain ⟨⟨hpc, hpp, hpm⟩, -, -⟩ :=
      raw_exterior_prime_identification C U χ ψ hχ hψ htwist p hp
    unfold rawMinusCoefficient
    rw [raw_plus_prime_value C U χ ψ hχ hψ htwist p, if_pos hp]
    exact (htwist p.val.asIdeal p.val.ne_bot (by
      rw [Ideal.sup_mul_eq_of_coprime_right hpp,
        Ideal.sup_mul_eq_of_coprime_right hpc, hpm])).symm
  · rw [if_neg hp]
    unfold rawMinusCoefficient
    rw [raw_plus_prime_value C U χ ψ hχ hψ htwist p, if_neg hp, star_zero, mul_zero]

end Raw

theorem actual_raw_masked_inducers
    (R : PrincipalMellin.ActualRecipe S η)
    (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
    (hC : R.probe.correction = C.correction)
    (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
    (hU : ∀ u : Frequency R, (U u).u = u.val.val) :
    ∃ (P M : Frequency R → Detector.PrimitiveFrequencyCharacter F),
      (∀ u : Frequency R, (rawDeletionSet (U u)).Finite) ∧
      (∀ (u : Frequency R) (I : R.A.Exterior),
        AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u) I =
          Detector.deletedPrimitiveIdealCoefficient F (P u) (rawDeletionSet (U u)) I.val) ∧
      (∀ (u : Frequency R) (I : R.A.Exterior),
        AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u) I =
          Detector.deletedPrimitiveIdealCoefficient F (M u) (rawDeletionSet (U u)) I.val) := by
  classical
  have key : ∀ u : Frequency R, ∃ (χ ψ : Detector.PrimitiveFrequencyCharacter F),
      (∀ I : R.A.Exterior,
        AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u) I =
          Detector.deletedPrimitiveIdealCoefficient F χ (rawDeletionSet (U u)) I.val) ∧
      (∀ I : R.A.Exterior,
        AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u) I =
          Detector.deletedPrimitiveIdealCoefficient F ψ (rawDeletionSet (U u)) I.val) := by
    intro u
    obtain ⟨χ, hχ, hχS, hχord⟩ :=
      FrequencyCharacterMasks.KummerConductors.kummer_inducer_exists R.A R.σ (U u).ideal (U u).u
        (U u).generates
    obtain ⟨ψ, htwist, hψS, hψord⟩ :=
      FrequencyCharacterMasks.KummerConductors.finite_order_twist_inducer_exists R.A R.target
        (rawDeletionSet (U u)) (Set.subset_union_left) χ hχS 6 (by decide) hχord
    refine ⟨χ, ψ, ?_, ?_⟩
    · intro I
      have hmask := raw_multiplicative_mask_identification (A := R.A) (U u) χ
        (rawPlusCoefficient R.σ (U u)) (raw_plus_one R.σ (U u))
        (raw_plus_mul R.σ (U u))
        (fun I hI => by simp only [rawPlusCoefficient]; exact dif_neg hI)
        (raw_plus_prime_value C (U u) χ ψ hχ hψS htwist)
        I.val
      have hbridge : rawPlusCoefficient R.σ (U u) I.val =
          AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u) I := by
        unfold rawPlusCoefficient
        rw [dif_pos I.property]
        exact congrArg (AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u))
          (Subtype.ext (rfl : (⟨I.val, I.property⟩ : R.A.Exterior).val = I.val))
      rw [← hbridge]
      simpa [rawDeletionSet] using hmask
    · intro I
      have hmask := raw_multiplicative_mask_identification (A := R.A) (U u) ψ
        (rawMinusCoefficient R.σ R.target (U u)) (raw_minus_one R.σ R.target (U u))
        (raw_minus_mul R.σ R.target (U u))
        (fun I hI => by
          unfold rawMinusCoefficient
          rw [show rawPlusCoefficient R.σ (U u) I = 0 from by
            unfold rawPlusCoefficient; exact dif_neg hI]
          rw [star_zero, mul_zero])
        (raw_minus_prime_value C (U u) χ ψ hχ hψS htwist)
        I.val
      have hbridge : rawMinusCoefficient R.σ R.target (U u) I.val =
          AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u) I := by
        unfold rawMinusCoefficient
        rw [show rawPlusCoefficient R.σ (U u) I.val =
          AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u) I from by
            unfold rawPlusCoefficient
            rw [dif_pos I.property]
            exact congrArg (AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u))
              (Subtype.ext (rfl : (⟨I.val, I.property⟩ : R.A.Exterior).val = I.val))]
        rfl
      rw [← hbridge]
      simpa [rawDeletionSet] using hmask
  choose P M hP hM using key
  exact ⟨P, M, fun u => rawDeletionSet_finite (U u), hP, hM⟩

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.FiniteDeletedSeriesContinuation
section








namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]

theorem deleted_exterior_series_continuation
    (A : SArithmeticData F) (ν : Detector.PrimitiveFrequencyCharacter F)
    (D : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) (hD : D.Finite)
    (hSD : (A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆ D)
    (a : A.Exterior → ℂ)
    (ha : ∀ I : A.Exterior,
      a I = Detector.deletedPrimitiveIdealCoefficient F ν D I.val) :
    ∃ l : ℂ → ℂ,
      (¬ ν.character.IsPrincipal → DifferentiableOn ℂ l {s : ℂ | 0 < s.re}) ∧
      ∀ s : ℂ, 1 < s.re → l s = InitialSeparatedEuler.dirichletSeries a s := by
  classical
  by_cases hnp : ν.character.IsPrincipal
  ·

    exact ⟨InitialSeparatedEuler.dirichletSeries a, fun h => absurd hnp h,
      fun s _ => rfl⟩
  ·

    have hF : NumberField.IsTotallyComplex F :=
      primitive12_totallyComplex F A.zeta12 A.primitive_zeta12
    let H := nonprincipalRayHeckeData F hF ν.conductor ν.conductor_ne_zero
      ν.character ν.primitive hnp
    have hLmero : MeromorphicOn H.L {s : ℂ | 0 < s.re} :=
      (H.L_holo.analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re)).meromorphicOn
    obtain ⟨hmask, -, hsum⟩ := Detector.deleted_primitive_L_continuation F ν D hD
      {s : ℂ | 0 < s.re} H.L hLmero H.series
    refine ⟨fun s => H.L s *
        Detector.finiteEulerDeletionMask F D (fun v => ν.character v.asIdeal) s,
      fun _ => H.L_holo.mul (hmask.differentiableOn.mono (Set.subset_univ _)), ?_⟩
    intro s hs

    have hzero : ∀ I : Ideal (𝓞 F), ¬ (I ≠ ⊥ ∧ I ⊔ A.cS = ⊤) →
        Detector.deletedPrimitiveIdealCoefficient F ν D I *
          (Ideal.absNorm I : ℂ) ^ (-s) = 0 := by
      intro I hn
      have hc : Detector.deletedPrimitiveIdealCoefficient F ν D I = 0 := by
        by_cases hbot : I = ⊥
        · subst hbot
          simp only [Detector.deletedPrimitiveIdealCoefficient]
          by_cases hex : ∃ v ∈ D, (⊥ : Ideal (𝓞 F)) ≤ v.asIdeal
          · simp [hex]
          · simp only [hex, if_false]
            exact (ν.character.eq_zero_iff' ⊥).mpr (Or.inl rfl)
        · have hsup : I ⊔ A.cS ≠ ⊤ := fun h => hn ⟨hbot, h⟩
          have hex : ∃ v ∈ D, I ≤ v.asIdeal := by
            have hA : ¬ ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
                v ∈ A.Sf → I ⊔ v.asIdeal = ⊤ := by
              intro hall
              exact hsup ((SArithmeticData.exterior_iff A ⟨I, hbot⟩).mpr hall)
            push Not at hA
            obtain ⟨v, hvS, hvv⟩ := hA
            have heq : v.asIdeal = I ⊔ v.asIdeal :=
              v.isMaximal.eq_of_le hvv le_sup_right
            exact ⟨v, hSD (by simpa using hvS), le_sup_left.trans heq.symm.le⟩
          simp only [Detector.deletedPrimitiveIdealCoefficient]
          simp [hex]
      rw [hc, zero_mul]
    have hsupport : Function.support (fun I : Ideal (𝓞 F) =>
        Detector.deletedPrimitiveIdealCoefficient F ν D I *
          (Ideal.absNorm I : ℂ) ^ (-s)) ⊆
        {I : Ideal (𝓞 F) | I ≠ ⊥ ∧ I ⊔ A.cS = ⊤} := by
      intro I hI
      by_contra hn
      exact hI (hzero I hn)
    show H.L s * Detector.finiteEulerDeletionMask F D
        (fun v => ν.character v.asIdeal) s =
      InitialSeparatedEuler.dirichletSeries a s
    rw [← (hsum s hs).tsum_eq]
    rw [InitialSeparatedEuler.dirichletSeries]
    rw [← tsum_subtype_eq_of_support_subset hsupport]
    apply tsum_congr
    intro I
    simp only [ExteriorIdealEuler.summand]
    rw [ha I]

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.NonprincipalMaskedRowInducers
section







section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows
noncomputable section
open scoped Classical NumberField
open IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem exteriorPrime_notMem_Sf {A : SArithmeticData F}
    (p : LocalFiniteSums.ExteriorPrime A) : p.val ∉ A.Sf := by
  intro hp
  have h := (A.exterior_iff ⟨p.val.asIdeal, p.val.ne_bot⟩).mp p.property p.val hp
  exact p.val.isMaximal.ne_top (by simpa using h)

 def boundIdealRaw (A : SArithmeticData F)
    (p : ThetaBranch.ExteriorPrime A) (n : ℕ) : Ideal A.R where
  carrier := {a | p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change p.val.valuation F ((a : F) + (b : F)) ≤ _
    exact (ValuationClass.map_add_le_max _ _ _).trans (max_le ha hb)
  smul_mem' := by
    intro a b hb
    change p.val.valuation F ((a : F) * (b : F)) ≤ _
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (a.property p.val p.property) zero_le).trans (by simpa using hb)

private theorem order_eq_exponent (A : SArithmeticData F) (r : A.R)
    (I : A.Exterior) (hgen : A.Generates I r) (p : ThetaBranch.ExteriorPrime A) :
    ThetaBranch.order p.val (Units.mk0 (r : F) (by exact_mod_cast hgen.1)) =
      (idealPrimeExponent p.val.asIdeal I.val : ℤ) := by
  classical
  let n := idealPrimeExponent p.val.asIdeal I.val
  have hdvd (k : ℕ) : p.val.asIdeal ^ k ∣ I.val ↔ k ≤ n := by
    rw [pow_dvd_iff_le_emultiplicity,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors p.val.irreducible I.property.1]
    simp [n, idealPrimeExponent]
  have hIn : I.val ≤ p.val.asIdeal ^ n := Ideal.dvd_iff_le.mp ((hdvd n).mpr le_rfl)
  have hnot : ¬ I.val ≤ p.val.asIdeal ^ (n + 1) := by
    rw [← Ideal.dvd_iff_le, hdvd]; omega
  have hmap : A.extendIdeal I ≤ boundIdealRaw A p n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change p.val.valuation F (a : F) ≤ WithZero.exp (-(n : ℤ))
    rw [p.val.valuation_of_algebraMap]
    exact (p.val.intValuation_le_pow_iff_mem a n).mpr (hIn ha)
  have hrv : p.val.valuation F (r : F) ≤ WithZero.exp (-(n : ℤ)) := by
    apply hmap
    rw [← hgen.2]
    exact Ideal.subset_span (Set.mem_singleton r)
  obtain ⟨a, ha, han⟩ : ∃ a : 𝓞 F, a ∈ I.val ∧ a ∉ p.val.asIdeal ^ (n + 1) := by
    contrapose! hnot
    exact hnot
  have ham : algebraMap (𝓞 F) A.R a ∈ Ideal.span ({r} : Set A.R) := by
    rw [hgen.2]
    exact Ideal.mem_map_of_mem _ ha
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ham
  have hav : p.val.valuation F (a : F) ≤ p.val.valuation F (r : F) := by
    have hh := congrArg (fun t : A.R => (t : F)) hy
    change (a : F) = (r : F) * (y : F) at hh
    rw [hh, map_mul]
    exact (mul_le_mul_of_nonneg_left (y.property p.val p.property) zero_le).trans (by simp)
  have hrv' : ¬ p.val.valuation F (r : F) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    intro h
    apply han
    apply (p.val.intValuation_le_pow_iff_mem a (n + 1)).mp
    rw [← p.val.valuation_of_algebraMap (K := F)]
    exact hav.trans h
  have hnz : p.val.valuation F (r : F) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hgen.1 : (r : F) ≠ 0)
  rw [← WithZero.exp_log hnz, WithZero.exp_le_exp] at hrv hrv'
  change -WithZero.log (p.val.valuation F (r : F)) = (n : ℤ)
  push_cast at hrv'
  omega

 def recipeArithmeticContext (R : PrincipalMellin.ActualRecipe S η) :
    R.A.GeneralArithmeticContext R.σ R.target R.traceBad := by
  let A := R.A
  let D := R.probe.correction
  letI : Subsingleton (ClassGroup A.R) := R.classKilled
  have hl := ArithmeticContext.actual_hilbert_lagrangian_properties
    A R.classKilled D.H D.B D.H_actual D.B_complement
  exact {
    principal := A.principalIdealRing_of_classGroup_subsingleton R.classKilled
    classGroup_trivial := R.classKilled
    fractional_principal := fun I hI => exists_unit_of_isPrincipal I
      (ClassGroup.isPrincipal_coeSubmodule_of_isUnit I hI) hI.ne_zero
    unit_injective := A.unitQuotientClass_injective R.classKilled
    unit_image := A.unitQuotientClass_range
    correction := D
    units_lagrangian := hl.1
    primary_two := hl.2.1
    primary_three := hl.2.2
    reciprocity := ArithmeticContext.actual_hilbert_sextic_reciprocity
      A D.H D.B D.H_actual D.B_complement
    allowed_integral := fun I =>
      A.exists_allowed_integral_generator R.classKilled D.H D.B D.B_complement I
    allowed_unique := fun I a b ha hb =>
      A.allowed_generator_unique_mod_sixth R.classKilled D.H D.B D.B_complement I a b ha hb
    normOne_compact := ArithmeticContext.normOne_sixth_unit_quotient_compact A
    prime_target := fun I v hIv p hp a ha hap x hx =>
      D.prime_theta I v hIv p hp a ha hap x hx }

theorem actual_context_and_raw_frequencies
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
      (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A),
      R.probe.correction = C.correction ∧
      ∀ u : Frequency R, (U u).u = u.val.val := by
  classical
  have hU : ∀ u : Frequency R, ∃ U : AllRowEuler.InitialSeparation.RawFrequency R.A,
      U.u = u.val.val := by
    intro u
    let r : R.A.R := u.val.val
    have hr : r ≠ 0 := u.val.property
    let I : R.A.Exterior :=
      R.A.exteriorIdealEquiv.symm ⟨Ideal.span {r}, by simpa using hr⟩
    have hIgen : R.A.Generates I r := by
      refine ⟨hr, ?_⟩
      rw [← R.A.exteriorIdealEquiv_apply]
      exact (congrArg Subtype.val (R.A.exteriorIdealEquiv.apply_symm_apply
        ⟨Ideal.span {r}, by simpa using hr⟩)).symm
    refine ⟨⟨r, I, hIgen, ?_⟩, rfl⟩
    intro p
    have hpS : p.val ∉ R.A.Sf := exteriorPrime_notMem_Sf p
    have hrow : ThetaReflectionData.rowUnit R.A u.val =
        Units.mk0 (r : F) (by exact_mod_cast hIgen.1) := Units.ext rfl
    have h6 := (R.probe.frequencies.sixthFree u.val u.property ⟨p.val, hpS⟩).2
    rw [hrow, order_eq_exponent R.A r I hIgen ⟨p.val, hpS⟩] at h6
    simp only [Subtype.coe_mk] at h6
    omega
  choose U hUeq using hU
  exact ⟨recipeArithmeticContext R, U, rfl, hUeq⟩

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

open IsDedekindDomain

 def valuationIdeal (A : SArithmeticData F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ A.Sf) : Ideal A.R where
  carrier := {r | v.valuation F (r : F) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change v.valuation F ((x : F) + (y : F)) < 1
    exact (ValuationClass.map_add_le_max _ _ _).trans_lt (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    change v.valuation F ((x : F) * (y : F)) < 1
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (x.property v hv) zero_le).trans_lt (by simpa using hy)

private lemma residueCoefficient_eq_one (A : SArithmeticData F) (σ : F →+* ℂ)
    (I : A.Exterior) (x : A.R)
    (h : AllRowEuler.UnitCovariance.residueCoefficient σ I x = 1) :
    A.sexticResidue I x = 1 := by
  have h2 := AllRowEuler.UnitCovariance.residueCoefficient_eq (A := A) (σ := σ) I x
  rw [h2] at h
  exact σ.injective (by simpa using h)

private lemma coprime_conductor_cofinite (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v.asIdeal ⊔ m = ⊤ := by
  apply Filter.eventually_cofinite.mpr
  apply (Ideal.finite_factors hm).subset
  intro v hv
  simp only [Set.mem_setOf_eq] at hv ⊢
  apply Ideal.dvd_iff_le.mpr
  have hvmax : v.asIdeal.IsMaximal := v.isMaximal
  exact (hvmax.eq_of_le hv (show v.asIdeal ≤ v.asIdeal ⊔ m from le_sup_left)).symm ▸
    (show m ≤ v.asIdeal ⊔ m from le_sup_right)

private lemma sexticResidue_one_valuation (A : SArithmeticData F)
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) (x : A.R)
    (h : A.sexticResidue (ThetaBranch.primeIdeal A ⟨v, hv⟩) x = 1) :
    v.valuation F ((x : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - 1) < 1 := by
  set I := ThetaBranch.primeIdeal A ⟨v, hv⟩ with hIdef
  have hIval : I.val = v.asIdeal := rfl
  have h' : MulChar.ofUnitHom (A.sexticResidueFamily I)
      (Ideal.Quotient.mk (A.extendIdeal I) x) = 1 := h
  have hunit : IsUnit (Ideal.Quotient.mk (A.extendIdeal I) x) := by
    by_contra hx
    rw [MulChar.map_nonunit _ hx] at h'
    exact one_ne_zero h'.symm
  let q : (A.R ⧸ A.extendIdeal I)ˣ := hunit.unit
  have hq : ((A.sexticResidueFamily I) q : F) = 1 := by
    have hq' := h'
    rw [← hunit.unit_spec] at hq'
    rw [MulChar.ofUnitHom_coe] at hq'
    exact hq'
  obtain ⟨j, hj, he, hr⟩ := A.sexticResidueFamily_normalized.2.1 I v hIval q
  have hz : A.zeta12 ^ (2 * j) = 1 := by rw [← he, hq]
  have hz2 : IsPrimitiveRoot (A.zeta12 ^ 2) 6 :=
    A.primitive_zeta12.pow (by decide) (by decide : 12 = 2 * 6)
  have hj0 : j = 0 := by
    have h6 : 6 ∣ j := by
      apply (hz2.pow_eq_one_iff_dvd j).mp
      simpa [pow_mul] using hz
    omega
  have hcard : Nat.card (A.R ⧸ A.extendIdeal I) = Ideal.absNorm v.asIdeal := by
    rw [A.exteriorResidue_card I, hIval]
  have hq1 : q ^ ((Ideal.absNorm v.asIdeal - 1) / 6) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, ← hcard]
    rw [hj0] at hr
    simp only [mul_zero, pow_zero, map_one] at hr
    exact hr.symm
  have hmk : Ideal.Quotient.mk (A.extendIdeal I)
      (x ^ ((Ideal.absNorm v.asIdeal - 1) / 6)) = 1 := by
    have h1 := congrArg Units.val hq1
    rw [Units.val_pow_eq_pow_val, hunit.unit_spec, ← map_pow] at h1
    exact h1
  have hmem : x ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - 1 ∈ A.extendIdeal I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [RingHom.map_sub, hmk, RingHom.map_one, sub_self]
  have hmap : A.extendIdeal I ≤ valuationIdeal A v hv := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change v.valuation F (((algebraMap (𝓞 F) A.R) a : A.R) : F) < 1
    have hcoe : (((algebraMap (𝓞 F) A.R) a : A.R) : F) = algebraMap (𝓞 F) F a := rfl
    rw [hcoe]
    exact (v.valuation_lt_one_iff_mem (K := F) a).mpr (hIval ▸ ha)
  have hval2 : v.valuation F
      ((x ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - 1 : A.R) : F) < 1 :=
    hmap hmem
  simpa [map_sub, map_pow] using hval2

private lemma eventually_coefficient_of_principal
    (R : PrincipalMellin.ActualRecipe S η)
    (U : AllRowEuler.InitialSeparation.RawFrequency R.A)
    (ν : Detector.PrimitiveFrequencyCharacter F) (hν : ν.character.IsPrincipal)
    (hcoeff : ∀ I : R.A.Exterior,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ U I =
        Detector.deletedPrimitiveIdealCoefficient F ν (rawDeletionSet U) I.val) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ (hv : v ∉ R.A.Sf),
        AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ U
          (ThetaBranch.primeIdeal R.A ⟨v, hv⟩) = 1 := by
  have hSf : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ∉ R.A.Sf :=
    Filter.eventually_cofinite.mpr (by simpa using R.A.Sf.finite_toSet)
  have hcop : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.asIdeal ⊔ U.ideal.val = ⊤ :=
    coprime_conductor_cofinite U.ideal.val U.ideal.property.1
  have hcopc : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.asIdeal ⊔ ν.conductor = ⊤ :=
    coprime_conductor_cofinite ν.conductor ν.conductor_ne_zero
  filter_upwards [hSf, hcop, hcopc] with v hvSf h1 h2
  intro hv
  have hdel : Detector.deletedPrimitiveIdealCoefficient F ν (rawDeletionSet U) v.asIdeal =
      ν.character v.asIdeal := by
    unfold Detector.deletedPrimitiveIdealCoefficient
    rw [if_neg]
    rintro ⟨w, hw, hle⟩
    simp only [rawDeletionSet, Set.mem_union, Set.mem_setOf_eq] at hw
    have hwv : w = v :=
      (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isMaximal.ne_top hle)).symm
    rw [hwv] at hw
    rcases hw with hwSf | hwU
    · exact hvSf hwSf
    · have hsup : v.asIdeal ⊔ U.ideal.val = v.asIdeal := sup_eq_left.mpr hwU
      rw [h1] at hsup
      exact v.isMaximal.ne_top hsup.symm
  rw [hcoeff (ThetaBranch.primeIdeal R.A ⟨v, hv⟩)]
  rw [show (ThetaBranch.primeIdeal R.A ⟨v, hv⟩).val = v.asIdeal from rfl, hdel]
  exact hν v.asIdeal v.ne_bot h2

private lemma eventually_coefficient_of_principal_target
    (R : PrincipalMellin.ActualRecipe S η)
    (U : AllRowEuler.InitialSeparation.RawFrequency R.A)
    (ν : Detector.PrimitiveFrequencyCharacter F) (hν : ν.character.IsPrincipal)
    (hcoeff : ∀ I : R.A.Exterior,
      AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
        Detector.deletedPrimitiveIdealCoefficient F ν (rawDeletionSet U) I.val) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ (hv : v ∉ R.A.Sf),
        AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ U
          (ThetaBranch.primeIdeal R.A ⟨v, hv⟩) = 1 := by
  have hSf : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ∉ R.A.Sf :=
    Filter.eventually_cofinite.mpr (by simpa using R.A.Sf.finite_toSet)
  have hcop : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.asIdeal ⊔ U.ideal.val = ⊤ :=
    coprime_conductor_cofinite U.ideal.val U.ideal.property.1
  have hcopc : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.asIdeal ⊔ ν.conductor = ⊤ :=
    coprime_conductor_cofinite ν.conductor ν.conductor_ne_zero
  filter_upwards [hSf, hcop, hcopc] with v hvSf h1 h2
  intro hv
  have hdel : Detector.deletedPrimitiveIdealCoefficient F ν (rawDeletionSet U) v.asIdeal =
      ν.character v.asIdeal := by
    unfold Detector.deletedPrimitiveIdealCoefficient
    rw [if_neg]
    rintro ⟨w, hw, hle⟩
    simp only [rawDeletionSet, Set.mem_union, Set.mem_setOf_eq] at hw
    have hwv : w = v :=
      (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isMaximal.ne_top hle)).symm
    rw [hwv] at hw
    rcases hw with hwSf | hwU
    · exact hvSf hwSf
    · have hsup : v.asIdeal ⊔ U.ideal.val = v.asIdeal := sup_eq_left.mpr hwU
      rw [h1] at hsup
      exact v.isMaximal.ne_top hsup.symm
  have hmod' : ¬ R.A.modulus ≤ v.asIdeal := fun hle => hvSf (R.A.modulus_support v hle)
  have hmod : v.asIdeal ⊔ R.A.modulus = ⊤ :=
    v.isMaximal.out.2 _ (lt_of_le_of_ne le_sup_left (fun h => hmod' (h ▸ le_sup_right)))
  have htarget : R.target v.asIdeal = 1 := R.probe.principal v.asIdeal v.ne_bot hmod
  have hmain : R.target v.asIdeal *
      star (AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ U
        (ThetaBranch.primeIdeal R.A ⟨v, hv⟩)) = 1 := by
    have hthis := hcoeff (ThetaBranch.primeIdeal R.A ⟨v, hv⟩)
    simp only [AllRowEuler.InitialSeparation.minusExteriorCoefficient] at hthis
    rw [show (ThetaBranch.primeIdeal R.A ⟨v, hv⟩).val = v.asIdeal from rfl, hdel,
      hν v.asIdeal v.ne_bot h2] at hthis
    exact hthis
  rw [htarget, one_mul] at hmain
  simpa using congrArg star hmain

private lemma nonprincipal_of_eventually
    (R : PrincipalMellin.ActualRecipe S η)
    (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A)
    (hU : U.u = u.val.val) (hu : u ≠ principalFrequency R)
    (hev : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ (hv : v ∉ R.A.Sf),
        AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ U
          (ThetaBranch.primeIdeal R.A ⟨v, hv⟩) = 1) : False := by
  have hSf : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, v ∉ R.A.Sf :=
    Filter.eventually_cofinite.mpr (by simpa using R.A.Sf.finite_toSet)
  have hev3 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      v.valuation F ((U.u : F) ^ ((Ideal.absNorm v.asIdeal - 1) / 6) - 1) < 1 := by
    filter_upwards [hSf, hev] with v hvSf hv
    have h1 : R.A.sexticResidue (ThetaBranch.primeIdeal R.A ⟨v, hvSf⟩) U.u = 1 :=
      residueCoefficient_eq_one R.A R.σ (ThetaBranch.primeIdeal R.A ⟨v, hvSf⟩) U.u (hv hvSf)
    exact sexticResidue_one_valuation R.A v hvSf U.u h1
  have hne : (U.u : F) ≠ 0 := fun h => U.generates.1 (ZeroMemClass.coe_eq_zero.mp h)
  obtain ⟨x, hx⟩ := Detector.FrequencyDetection.global_power_of_cofinite_residue (6 : ℕ+)
    R.A.primitive_sixth_root (Units.mk0 (U.u : F) hne) (by
      filter_upwards [hev3] with v hv
      simpa using hv)
  have hx6 : (x : F) ^ 6 = (U.u : F) := by
    have hh := congrArg Units.val hx
    simpa using hh
  have hbrow : Units.mk0 (U.u : F) hne = ThetaReflectionData.rowUnit R.A u.val := by
    apply Units.ext
    simp only [Units.val_mk0, ThetaReflectionData.rowUnit]
    rw [hU]
  have hxU : x ∈ R.A.U := by
    intro v hv
    have hord : ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val) =
        6 * ThetaBranch.order v x := by
      rw [← hbrow, show Units.mk0 (U.u : F) hne = x ^ 6 from hx.symm]
      unfold ThetaBranch.order
      rw [Units.val_pow_eq_pow_val, map_pow, WithZero.log_pow]
      ring
    have h0 : 0 ≤ ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val) := by
      simpa using (R.probe.frequencies.sixthFree u.val u.property ⟨v, hv⟩).1
    have hlt : ThetaBranch.order v (ThetaReflectionData.rowUnit R.A u.val) < 6 := by
      simpa using (R.probe.frequencies.sixthFree u.val u.property ⟨v, hv⟩).2
    have hox : ThetaBranch.order v x = 0 := by omega
    have hlog : WithZero.log (v.valuation F (x : F)) = 0 := by
      have hh := hox
      unfold ThetaBranch.order at hh
      linarith
    have hxn : v.valuation F (x : F) ≠ 0 := (map_ne_zero (v.valuation F)).mpr x.ne_zero
    rw [← WithZero.exp_log hxn, hlog, WithZero.exp_zero]
  let x0 : R.A.U := ⟨x, hxU⟩
  let I0 : R.A.Exterior := ExteriorIdealEuler.one R.A.cS
  obtain ⟨r, hgenr, hgencoe⟩ := R.probe.allowed.generates I0
  have hrunit : IsUnit r := by
    rw [← Ideal.span_singleton_eq_top]
    rw [hgenr.2]
    simp [SArithmeticData.extendIdeal, I0, ExteriorIdealEuler.one, Ideal.map_top]
  let gU : R.A.U := R.A.unitEquiv.symm hrunit.unit
  have hgU : ((gU : R.A.U) : Fˣ) = R.probe.allowed.generator I0 := by
    apply Units.ext
    rw [hgencoe]
    simp [gU, SArithmeticData.unitEquiv, Set.unitEquivUnitsInteger]
  obtain ⟨w, hw, huniqw⟩ := R.probe.frequencies.factorization u.val
  have hpv : ThetaReflectionData.rowUnit R.A (principalFrequency R).val = 1 := by
    apply Units.ext
    simp [ThetaReflectionData.rowUnit, principalFrequency]
  have hA : ∃ γ : R.A.U, ThetaReflectionData.rowUnit R.A u.val =
      ThetaReflectionData.rowUnit R.A (principalFrequency R).val *
        R.probe.allowed.generator I0 ^ 6 * γ.val ^ 6 := by
    refine ⟨x0 * gU⁻¹, ?_⟩
    have hcoe : (((x0 * gU⁻¹ : R.A.U)) : Fˣ) = x * ((gU : R.A.U) : Fˣ)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rfl
    rw [hpv, hcoe, hgU, hbrow.symm, ← show x ^ 6 = Units.mk0 (U.u : F) hne from hx]
    rw [one_mul, mul_pow, inv_pow, ← mul_assoc,
      mul_comm (R.probe.allowed.generator I0 ^ 6) (x ^ 6), mul_assoc, mul_inv_cancel, mul_one]
  have hB : ∃ γ : R.A.U, ThetaReflectionData.rowUnit R.A u.val =
      ThetaReflectionData.rowUnit R.A u.val *
        R.probe.allowed.generator I0 ^ 6 * γ.val ^ 6 := by
    refine ⟨gU⁻¹, ?_⟩
    have hcoe : (((gU⁻¹ : R.A.U)) : Fˣ) = ((gU : R.A.U) : Fˣ)⁻¹ := by
      simp only [Subgroup.coe_inv]
    rw [hcoe, hgU, inv_pow, mul_assoc, mul_inv_cancel, mul_one]
  have h1 := huniqw (u, I0) hB
  have h2 := huniqw (principalFrequency R, I0) hA
  have heq : u = principalFrequency R := congrArg Prod.fst (h1.trans h2.symm)
  exact hu heq

theorem actual_raw_inducers_nonprincipal
    (R : PrincipalMellin.ActualRecipe S η)
    (u : Frequency R) (U : AllRowEuler.InitialSeparation.RawFrequency R.A)
    (hU : U.u = u.val.val) (hu : u ≠ principalFrequency R)
    (P M : Detector.PrimitiveFrequencyCharacter F)
    (hP : ∀ I : R.A.Exterior,
      AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ U I =
        Detector.deletedPrimitiveIdealCoefficient F P (rawDeletionSet U) I.val)
    (hM : ∀ I : R.A.Exterior,
      AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target U I =
        Detector.deletedPrimitiveIdealCoefficient F M (rawDeletionSet U) I.val) :
    ¬ P.character.IsPrincipal ∧ ¬ M.character.IsPrincipal := by
  refine ⟨fun hp => ?_, fun hm => ?_⟩
  · exact nonprincipal_of_eventually R u U hU hu
      (eventually_coefficient_of_principal R U P hp hP)
  · exact nonprincipal_of_eventually R u U hU hu
      (eventually_coefficient_of_principal_target R U M hm hM)

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation.RawHeckeRows

end

section

namespace DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation
noncomputable section
open scoped Classical NumberField
variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

theorem actual_raw_hecke_rows
    (R : PrincipalMellin.ActualRecipe S η) :
    ∃ (C : R.A.GeneralArithmeticContext R.σ R.target R.traceBad)
      (U : Frequency R → AllRowEuler.InitialSeparation.RawFrequency R.A)
      (plus minus : Frequency R → ℂ → ℂ),
      R.probe.correction = C.correction ∧
      (∀ u : Frequency R, (U u).u = u.val.val) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R →
        DifferentiableOn ℂ (plus u) {s : ℂ | 0 < s.re}) ∧
      (∀ u : Frequency R, u ≠ principalFrequency R →
        DifferentiableOn ℂ (minus u) {s : ℂ | 0 < s.re}) ∧
      (∀ (u : Frequency R) (s : ℂ), 1 < s.re →
        plus u s = AllRowEuler.InitialSeparation.plusL R.σ (U u) s) ∧
      (∀ (u : Frequency R) (s : ℂ), 1 < s.re →
        minus u s = AllRowEuler.InitialSeparation.minusL R.σ R.target (U u) s) := by
  obtain ⟨C, U, hC, hU⟩ := RawHeckeRows.actual_context_and_raw_frequencies R
  obtain ⟨P, M, hfinite, hP, hM⟩ :=
    RawHeckeRows.actual_raw_masked_inducers R C hC U hU
  have hSD (u : Frequency R) :
      (R.A.Sf : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) ⊆
        RawHeckeRows.rawDeletionSet (U u) :=
    Set.subset_union_left
  have hplus (u : Frequency R) :=
    RawHeckeRows.deleted_exterior_series_continuation R.A (P u)
      (RawHeckeRows.rawDeletionSet (U u)) (hfinite u) (hSD u)
      (AllRowEuler.InitialSeparation.plusExteriorCoefficient R.σ (U u)) (hP u)
  have hminus (u : Frequency R) :=
    RawHeckeRows.deleted_exterior_series_continuation R.A (M u)
      (RawHeckeRows.rawDeletionSet (U u)) (hfinite u) (hSD u)
      (AllRowEuler.InitialSeparation.minusExteriorCoefficient R.σ R.target (U u)) (hM u)
  choose plus hpDiff hpEq using hplus
  choose minus hmDiff hmEq using hminus
  refine ⟨C, U, plus, minus, hC, hU, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact hpDiff u (RawHeckeRows.actual_raw_inducers_nonprincipal
      R u (U u) (hU u) hu (P u) (M u) (hP u) (hM u)).1
  · intro u hu
    exact hmDiff u (RawHeckeRows.actual_raw_inducers_nonprincipal
      R u (U u) (hU u) hu (P u) (M u) (hP u) (hM u)).2
  · intro u s hs
    exact hpEq u s hs
  · intro u s hs
    exact hmEq u s hs

end
end DedekindZetaZeroFree.PrincipalMellinComparison.NonprincipalContinuation

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.RegularizationStripGrowth
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField

theorem heckeNonprincipalRegularization_quadratic_strip_growth
    (Q : ℝ) (hQ : 0 < Q) (r : ℕ) (a b : ℝ) (hab : a ≤ b)
    (Λ : ℂ → ℂ)
    (hΛ : ∃ C : ℝ, ∀ s : ℂ, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ 2)) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ (s : ℂ), a ≤ s.re → s.re ≤ b →
        ‖(Q : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r * Λ s‖ ≤
          M * Real.exp (B * (1 + |s.im|) ^ 2) := by
  obtain ⟨C, hC⟩ := hΛ
  obtain ⟨GC, _hGCpos, hGC⟩ := gammaC_inverse_strip_exp_bound a b hab
  set m : ℝ := max |a| |b| with hm
  have hm0 : 0 ≤ m := by
    rw [hm]; exact le_trans (abs_nonneg a) (le_max_left _ _)
  set Qb : ℝ := max (Q ^ (-a / 2)) (Q ^ (-b / 2)) with hQb
  have hQb0 : 0 ≤ Qb := by
    rw [hQb]; exact le_trans (Real.rpow_nonneg hQ.le _) (le_max_left _ _)
  refine ⟨Qb * GC ^ r * max C 1, 2 * (m ^ 2 + 1) + r * Real.pi, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · intro s ha hb

    have hQnorm : ‖(Q : ℂ) ^ (-s / 2)‖ ≤ Qb := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ]
      have hre : (-s / 2).re = -s.re / 2 := by simp
      rw [hre, hQb]
      rcases le_or_gt 1 Q with h1 | h1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hQ h1.le (by linarith))
          (le_max_right _ _)

    have hGnorm : ‖((Complex.Gammaℂ s)⁻¹) ^ r‖ ≤
        GC ^ r * Real.exp (r * Real.pi * |s.im|) := by
      rw [norm_pow]
      calc ‖(Complex.Gammaℂ s)⁻¹‖ ^ r ≤ (GC * Real.exp (Real.pi * |s.im|)) ^ r :=
            pow_le_pow_left₀ (norm_nonneg _) (hGC s ⟨ha, hb⟩) r
        _ = GC ^ r * Real.exp (Real.pi * |s.im|) ^ r := by rw [mul_pow]
        _ = GC ^ r * Real.exp (r * (Real.pi * |s.im|)) := by
              rw [Real.exp_nat_mul]
        _ = GC ^ r * Real.exp (r * Real.pi * |s.im|) := by ring_nf
    have hLam : ‖Λ s‖ ≤ max C 1 * Real.exp (‖s‖ ^ 2) :=
      (hC s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

    have hre_le : |s.re| ≤ m := by
      rw [hm]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -|a| ≤ s.re := le_trans (neg_abs_le a) ha
        have h2 : -(max |a| |b|) ≤ -|a| := neg_le_neg (le_max_left _ _)
        linarith
      · exact le_trans hb (le_trans (le_abs_self b) (le_max_right _ _))

    have hsq : ‖s‖ ^ 2 ≤ 2 * (m ^ 2 + 1) * (1 + |s.im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : s.re ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs s.re]
        exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have h2 : s.im ^ 2 ≤ (1 + |s.im|) ^ 2 := by
        rw [← sq_abs s.im]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg s.im]) 2
      have h3 : (1 : ℝ) ≤ (1 + |s.im|) ^ 2 := by
        nlinarith [abs_nonneg s.im]
      nlinarith [h1, h2, h3, hm0]

    have hA : r * Real.pi * |s.im| ≤ r * Real.pi * (1 + |s.im|) ^ 2 := by
      have h : |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    calc ‖(Q : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r * Λ s‖
        = ‖(Q : ℂ) ^ (-s / 2)‖ * ‖((Complex.Gammaℂ s)⁻¹) ^ r‖ * ‖Λ s‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ Qb * (GC ^ r * Real.exp (r * Real.pi * |s.im|)) *
            (max C 1 * Real.exp (‖s‖ ^ 2)) := by
          gcongr
      _ = Qb * GC ^ r * max C 1 *
            Real.exp (r * Real.pi * |s.im| + ‖s‖ ^ 2) := by
          rw [Real.exp_add]; ring
      _ ≤ Qb * GC ^ r * max C 1 *
            Real.exp ((2 * (m ^ 2 + 1) + r * Real.pi) * (1 + |s.im|) ^ 2) := by
          gcongr
          nlinarith [hA, hsq]

theorem heckePrincipalRegularization_quadratic_strip_growth
    (Q : ℝ) (hQ : 0 < Q) (r : ℕ) (hr : 1 ≤ r)
    (a b : ℝ) (hab : a ≤ b) (E : ℂ → ℂ)
    (hE : ∃ C : ℝ, ∀ s : ℂ, ‖E s‖ ≤ C * Real.exp (‖s‖ ^ 2)) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ (s : ℂ), a ≤ s.re → s.re ≤ b →
        ‖(Q : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
            (Complex.Gammaℂ (s + 1))⁻¹ * ((Complex.Gammaℂ s)⁻¹) ^ (r - 1) * E s‖ ≤
          M * Real.exp (B * (1 + |s.im|) ^ 2) := by
  obtain ⟨C, hC⟩ := hE
  obtain ⟨GC, _hGCpos, hGC⟩ := gammaC_inverse_strip_exp_bound a b hab
  obtain ⟨GC1, _hGC1pos, hGC1⟩ :=
    gammaC_inverse_strip_exp_bound (a + 1) (b + 1) (by linarith)
  set m : ℝ := max |a| |b| with hm
  have hm0 : 0 ≤ m := by
    rw [hm]; exact le_trans (abs_nonneg a) (le_max_left _ _)
  set Qb : ℝ := max (Q ^ (-a / 2)) (Q ^ (-b / 2)) with hQb
  have hQb0 : 0 ≤ Qb := by
    rw [hQb]; exact le_trans (Real.rpow_nonneg hQ.le _) (le_max_left _ _)
  refine ⟨Qb * (2 * Real.pi)⁻¹ * GC1 * GC ^ (r - 1) * max C 1,
    2 * (m ^ 2 + 1) + r * Real.pi, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · intro s ha hb
    set eA : ℝ := Real.exp (Real.pi * |s.im|) with heA
    set eB : ℝ := Real.exp (((r - 1 : ℕ) : ℝ) * Real.pi * |s.im|) with heB
    set eD : ℝ := Real.exp (‖s‖ ^ 2) with heD
    set eT : ℝ := Real.exp ((2 * (m ^ 2 + 1) + r * Real.pi) * (1 + |s.im|) ^ 2) with heT
    have hQnorm : ‖(Q : ℂ) ^ (-s / 2)‖ ≤ Qb := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ]
      have hre : (-s / 2).re = -s.re / 2 := by simp
      rw [hre, hQb]
      rcases le_or_gt 1 Q with h1 | h1
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_ge hQ h1.le (by linarith))
          (le_max_right _ _)
    have hconst : ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

    have hG1norm : ‖(Complex.Gammaℂ (s + 1))⁻¹‖ ≤ GC1 * eA := by
      have hs1 : a + 1 ≤ (s + 1).re ∧ (s + 1).re ≤ b + 1 := by
        simp only [Complex.add_re, Complex.one_re]
        constructor <;> linarith
      have h := hGC1 (s + 1) hs1
      rw [heA]
      simpa using h
    have hGnorm : ‖((Complex.Gammaℂ s)⁻¹) ^ (r - 1)‖ ≤ GC ^ (r - 1) * eB := by
      rw [norm_pow, heB]
      calc ‖(Complex.Gammaℂ s)⁻¹‖ ^ (r - 1) ≤
            (GC * Real.exp (Real.pi * |s.im|)) ^ (r - 1) :=
            pow_le_pow_left₀ (norm_nonneg _) (hGC s ⟨ha, hb⟩) (r - 1)
        _ = GC ^ (r - 1) * Real.exp (Real.pi * |s.im|) ^ (r - 1) := by rw [mul_pow]
        _ = GC ^ (r - 1) * Real.exp (((r - 1 : ℕ) : ℝ) * (Real.pi * |s.im|)) := by
              rw [Real.exp_nat_mul]
        _ = GC ^ (r - 1) * Real.exp (((r - 1 : ℕ) : ℝ) * Real.pi * |s.im|) := by ring_nf
    have hLam : ‖E s‖ ≤ max C 1 * eD := by
      rw [heD]
      exact (hC s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hre_le : |s.re| ≤ m := by
      rw [hm]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : -|a| ≤ s.re := le_trans (neg_abs_le a) ha
        have h2 : -(max |a| |b|) ≤ -|a| := neg_le_neg (le_max_left _ _)
        linarith
      · exact le_trans hb (le_trans (le_abs_self b) (le_max_right _ _))
    have hsq : ‖s‖ ^ 2 ≤ 2 * (m ^ 2 + 1) * (1 + |s.im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : s.re ^ 2 ≤ m ^ 2 := by
        rw [← sq_abs s.re]
        exact pow_le_pow_left₀ (abs_nonneg _) hre_le 2
      have h2 : s.im ^ 2 ≤ (1 + |s.im|) ^ 2 := by
        rw [← sq_abs s.im]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg s.im]) 2
      have h3 : (1 : ℝ) ≤ (1 + |s.im|) ^ 2 := by
        nlinarith [abs_nonneg s.im]
      nlinarith [h1, h2, h3, hm0]
    have hA : r * Real.pi * |s.im| ≤ r * Real.pi * (1 + |s.im|) ^ 2 := by
      have h : |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
      exact mul_le_mul_of_nonneg_left h (by positivity)

    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub hr]; norm_num
    have hexp : eA * eB * eD ≤ eT := by
      rw [heA, heB, heD, heT, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hcast]
      nlinarith [hA, hsq]
    calc ‖(Q : ℂ) ^ (-s / 2) * (((2 * Real.pi : ℝ) : ℂ))⁻¹ *
            (Complex.Gammaℂ (s + 1))⁻¹ * ((Complex.Gammaℂ s)⁻¹) ^ (r - 1) * E s‖
        = ‖(Q : ℂ) ^ (-s / 2)‖ * ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹‖ *
            ‖(Complex.Gammaℂ (s + 1))⁻¹‖ * ‖((Complex.Gammaℂ s)⁻¹) ^ (r - 1)‖ * ‖E s‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul]
      _ ≤ Qb * (2 * Real.pi)⁻¹ * (GC1 * eA) * (GC ^ (r - 1) * eB) * (max C 1 * eD) := by
          rw [hconst]
          gcongr
      _ = (Qb * (2 * Real.pi)⁻¹ * GC1 * GC ^ (r - 1) * max C 1) * (eA * eB * eD) := by
          ring
      _ ≤ (Qb * (2 * Real.pi)⁻¹ * GC1 * GC ^ (r - 1) * max C 1) * eT :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Qb * (2 * Real.pi)⁻¹ * GC1 * GC ^ (r - 1) * max C 1) *
            Real.exp ((2 * (m ^ 2 + 1) + r * Real.pi) * (1 + |s.im|) ^ 2) := by
          rw [heT]

theorem nonprincipalHeckeEntireContinuation_quadratic_strip_growth
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (D : NonprincipalRayHeckeData F 𝔪 η) (a b : ℝ) (hab : a ≤ b) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ (s : ℂ), a ≤ s.re → s.re ≤ b →
        ‖nonprincipalHeckeEntireContinuation F 𝔪 η D s‖ ≤
          M * Real.exp (B * (1 + |s.im|) ^ 2) := by
  have hQ : 0 < heckeConductorScale F 𝔪 :=
    lt_of_lt_of_le zero_lt_one (one_le_heckeConductorScale F 𝔪 hm)
  have hΛ : ∃ C : ℝ, ∀ s : ℂ, ‖D.Λ s‖ ≤ C * Real.exp (‖s‖ ^ 2) := by
    obtain ⟨C, hC⟩ := D.order_bound 1 (by norm_num)
    refine ⟨C, fun s => ?_⟩
    have h := hC s
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  simpa only [nonprincipalHeckeEntireContinuation, heckeReciprocalCompletionFactor]
    using heckeNonprincipalRegularization_quadratic_strip_growth (heckeConductorScale F 𝔪) hQ
      (NumberField.InfinitePlace.nrComplexPlaces F) a b hab D.Λ hΛ

theorem principalHeckeEntireRegularization_quadratic_strip_growth
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
    (D : PrincipalRayHeckeData F 𝔪 η) (a b : ℝ) (hab : a ≤ b) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ (s : ℂ), a ≤ s.re → s.re ≤ b →
        ‖principalHeckeEntireRegularization F 𝔪 η D s‖ ≤
          M * Real.exp (B * (1 + |s.im|) ^ 2) := by
  have hQ : 0 < heckeConductorScale F 𝔪 :=
    lt_of_lt_of_le zero_lt_one (one_le_heckeConductorScale F 𝔪 hm)
  have hr : 1 ≤ NumberField.InfinitePlace.nrComplexPlaces F :=
    one_le_nrComplexPlaces_of_totallyComplex F hF
  have hE : ∃ C : ℝ, ∀ s : ℂ, ‖D.E s‖ ≤ C * Real.exp (‖s‖ ^ 2) := by
    obtain ⟨C, hC⟩ := D.order_bound 1 (by norm_num)
    refine ⟨C, fun s => ?_⟩
    have h := hC s
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  simpa only [principalHeckeEntireRegularization]
    using heckePrincipalRegularization_quadratic_strip_growth (heckeConductorScale F 𝔪) hQ
      (NumberField.InfinitePlace.nrComplexPlaces F) hr a b hab D.E hE

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.UniformRegularizationBoundaryBounds
section








namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField

private lemma principal_E_reflection (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (η : RayClassCharacter F m) (D : PrincipalRayHeckeData F m η) :
    ∀ s, D.E s = D.E (1-s) := by
  have he : ∀ s : ℂ, 0 < s.re → s ≠ 1 → D.E s = s*(s-1)*D.Λ s := by
    intro s hs hs1
    rw [D.E_eq s hs, D.regularized s hs hs1, D.completed s hs hs1]
    ring
  have hf : Differentiable ℂ (fun s : ℂ => D.E (1-s)) :=
    D.E_entire.comp ((differentiable_const (1 : ℂ)).sub differentiable_id)
  have eqn := (D.E_entire.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hf.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ (1/2 : ℂ))
  have hn : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ nhds (1/2 : ℂ) := by
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    · norm_num
  have hh : D.E =ᶠ[nhds (1/2 : ℂ)] (fun s => D.E (1-s)) := by
    filter_upwards [hn] with s hs
    have hs0 : s ≠ 0 := by intro h; subst s; simp at hs
    have hs1 : s ≠ 1 := by intro h; subst s; simp at hs
    have ht : 0 < (1-s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith [hs.2]
    have ht1 : 1-s ≠ 1 := by
      intro h
      apply hs0
      linear_combination -h
    rw [he s hs.1 hs1, he (1-s) ht ht1, D.reflection s hs0 hs1]
    ring
  intro s
  exact eqn hh (Set.mem_univ s)

private lemma principal_prefactor (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (s : ℂ) :
    s * ((heckeConductorScale F m : ℂ) ^ (-s / 2) *
      (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ *
      ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1)) =
    heckeReciprocalCompletionFactor F m s := by
  have hr := one_le_nrComplexPlaces_of_totallyComplex F hF
  have hg : (Complex.Gammaℂ s)⁻¹ =
      s * (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s+1))⁻¹ := by
    simp only [Complex.Gammaℂ_def, mul_inv_rev]
    rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s]
    have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hc : (2 * (Real.pi : ℂ)) ^ (-(s+1)) =
        (2 * (Real.pi : ℂ)) ^ (-s) * (2 * (Real.pi : ℂ))⁻¹ := by
      rw [show -(s+1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hp]
      simp only [Complex.cpow_neg_one, mul_inv_rev]
    rw [hc]
    push_cast
    field_simp
  unfold heckeReciprocalCompletionFactor
  conv_rhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  rw [hg]
  ring

private lemma completion_ratio_norm (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (δ : ℝ) (s : ℂ) (hs : s.re = -δ) :
    ‖heckeReciprocalCompletionFactor F m s * heckeCompletionFactor F m (1-s)‖ =
      heckeConductorScale F m ^ ((1:ℝ)/2+δ) *
      ‖Complex.Gammaℂ (1-s) * (Complex.Gammaℂ s)⁻¹‖ ^
        NumberField.InfinitePlace.nrComplexPlaces F := by
  have hQ : 0 < heckeConductorScale F m := lt_of_lt_of_le zero_lt_one (one_le_heckeConductorScale F m hm)
  have hc : (((|NumberField.discr F| : ℤ) : ℂ) * (Ideal.absNorm m : ℂ)) =
      (heckeConductorScale F m : ℂ) := by unfold heckeConductorScale; rw [Complex.ofReal_mul]; norm_cast
  unfold heckeReciprocalCompletionFactor heckeCompletionFactor
  rw [hc]
  simp only [norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hQ]
  rw [show (-s/2).re = δ/2 by simp [hs],
    show ((1-s)/2).re = (1+δ)/2 by simp [hs]]
  rw [show (1:ℝ)/2+δ = δ/2 + (1+δ)/2 by ring, Real.rpow_add hQ, mul_pow]
  ring

private lemma nonprincipal_left_formula (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m)
    (D : NonprincipalRayHeckeData F m η) (δ : ℝ) (hδ : 0 < δ)
    (s : ℂ) (hs : s.re = -δ) :
    nonprincipalHeckeEntireContinuation F m η D s =
      D.W * (heckeReciprocalCompletionFactor F m s * heckeCompletionFactor F m (1-s)) *
        (∑' I : Ideal (𝓞 F), (starRingEnd ℂ) (η I) * (Ideal.absNorm I : ℂ) ^ (-(1-s))) := by
  have ht : 1 < (1-s).re := by simp [hs]; linarith
  have hd := (conjugateHeckeDirichlet_right_edge F (1+δ) (by linarith) m hm η (1-s) (by simp [hs])).1.hasSum
  have he := hd.mul_left (heckeCompletionFactor F m (1-s))
  have hx := (D.dual_series (1-s) ht).unique he
  rw [nonprincipalHeckeEntireContinuation, D.reflection, hx]
  ring

private lemma principal_left_formula (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F))
    (η : RayClassCharacter F m) (D : PrincipalRayHeckeData F m η)
    (δ : ℝ) (hδ : 0 < δ) (s : ℂ) (hs : s.re = -δ) :
    principalHeckeEntireRegularization F m η D s =
      (s-1) * (heckeReciprocalCompletionFactor F m s * heckeCompletionFactor F m (1-s)) * D.L (1-s) := by
  have ht : 0 < (1-s).re := by simp [hs]; linarith
  have ht1 : 1-s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    simp [hs] at hr
    linarith
  rw [principalHeckeEntireRegularization, principal_E_reflection F m η D s,
    D.E_eq (1-s) ht, D.regularized (1-s) ht ht1]
  have hp := principal_prefactor F hF m s
  linear_combination (s-1) * heckeCompletionFactor F m (1-s) * D.L (1-s) * hp

private lemma left_ratio_bound (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hb : ∀ s : ℂ, s.re = -δ → ‖Complex.Gammaℂ (1-s) * (Complex.Gammaℂ s)⁻¹‖ ≤ K*(2+|s.im|)^2)
    (s : ℂ) (hs : s.re = -δ) :
    ‖heckeReciprocalCompletionFactor F m s * heckeCompletionFactor F m (1-s)‖ ≤
      ((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) * K ^ NumberField.InfinitePlace.nrComplexPlaces F *
      (Ideal.absNorm m : ℝ) ^ ((1:ℝ)/2+δ) * (2+|s.im|) ^ (2*NumberField.InfinitePlace.nrComplexPlaces F) := by
  rw [completion_ratio_norm F m hm δ s hs]
  have hA : 0 ≤ ((|NumberField.discr F| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg (NumberField.discr F)
  rw [heckeConductorScale, Real.mul_rpow hA (Nat.cast_nonneg _)]
  have hx := pow_le_pow_left₀ (norm_nonneg _) (hb s hs) (NumberField.InfinitePlace.nrComplexPlaces F)
  calc
    _ ≤ (((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) * (Ideal.absNorm m : ℝ) ^ ((1:ℝ)/2+δ)) *
          (K*(2+|s.im|)^2)^NumberField.InfinitePlace.nrComplexPlaces F :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

private lemma principal_strip_bound (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (η : RayClassCharacter F (⊤ : Ideal (𝓞 F)))
    (D : PrincipalRayHeckeData F ⊤ η) (δ : ℝ) (hδ : 0 < δ)
    (s : ℂ) (hs : 1+δ ≤ s.re) (hs4 : s.re ≤ 4) :
    ‖principalHeckeEntireRegularization F ⊤ η D s‖ ≤ 4*idealAbsoluteSum F (1+δ)*(2+|s.im|) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; subst s; simp at hs; linarith
  rw [principalHeckeEntireRegularization_eq F hF ⊤ top_ne_bot η D s hs0 hs1, norm_mul]
  have hb := heckeDirichlet_hasSum_norm_le F (1+δ) (by linarith) ⊤ top_ne_bot η s hs (D.L s)
    (D.series s (by linarith))
  have hn : ‖s-1‖ ≤ 4*(2+|s.im|) := by
    calc
      _ ≤ |(s-1).re|+|(s-1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
        rw [abs_of_nonneg (by linarith : 0 ≤ s.re-1)]
        nlinarith [abs_nonneg s.im]
  calc
    _ ≤ (4*(2+|s.im|))*idealAbsoluteSum F (1+δ) :=
      mul_le_mul hn hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma nonprincipal_strip_bound (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F) (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (η : RayClassCharacter F m) (D : NonprincipalRayHeckeData F m η)
    (δ : ℝ) (hδ : 0 < δ) (s : ℂ) (hs : 1+δ ≤ s.re) :
    ‖nonprincipalHeckeEntireContinuation F m η D s‖ ≤ idealAbsoluteSum F (1+δ) := by
  rw [nonprincipalHeckeEntireContinuation_eq F hF m hm η D s (by linarith)]
  exact heckeDirichlet_hasSum_norm_le F (1+δ) (by linarith) m hm η s hs (D.L s)
    (D.series s (by linarith))

private lemma nonprincipal_left_bound (F : Type) [Field F] [NumberField F]
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (η : RayClassCharacter F m)
    (D : NonprincipalRayHeckeData F m η) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hb : ∀ s : ℂ, s.re = -δ → ‖Complex.Gammaℂ (1-s) * (Complex.Gammaℂ s)⁻¹‖ ≤ K*(2+|s.im|)^2)
    (s : ℂ) (hs : s.re = -δ) :
    ‖nonprincipalHeckeEntireContinuation F m η D s‖ ≤
      (((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) * K ^ NumberField.InfinitePlace.nrComplexPlaces F *
      idealAbsoluteSum F (1+δ)) *
      (Ideal.absNorm m : ℝ) ^ ((1:ℝ)/2+δ) * (2+|s.im|) ^ (2*NumberField.InfinitePlace.nrComplexPlaces F) := by
  rw [nonprincipal_left_formula F m hm η D δ hδ s hs, norm_mul, norm_mul, D.root_norm, one_mul]
  have hd := (conjugateHeckeDirichlet_right_edge F (1+δ) (by linarith) m hm η (1-s) (by simp [hs])).2
  have hx := left_ratio_bound F m hm δ K hδ hK hb s hs
  calc
    _ ≤ _ * idealAbsoluteSum F (1+δ) := mul_le_mul hx hd (norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma principal_left_bound (F : Type) [Field F] [NumberField F]
    (hF : NumberField.IsTotallyComplex F)
    (η : RayClassCharacter F (⊤ : Ideal (𝓞 F))) (D : PrincipalRayHeckeData F ⊤ η)
    (δ K : ℝ) (hδ : 0 < δ) (hδu : δ ≤ 1/10) (hK : 0 ≤ K)
    (hb : ∀ s : ℂ, s.re = -δ → ‖Complex.Gammaℂ (1-s) * (Complex.Gammaℂ s)⁻¹‖ ≤ K*(2+|s.im|)^2)
    (s : ℂ) (hs : s.re = -δ) :
    ‖principalHeckeEntireRegularization F ⊤ η D s‖ ≤
      (((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) * K ^ NumberField.InfinitePlace.nrComplexPlaces F *
      idealAbsoluteSum F (1+δ)) * (2+|s.im|) ^ (2*NumberField.InfinitePlace.nrComplexPlaces F+1) := by
  rw [principal_left_formula F hF ⊤ η D δ hδ s hs, norm_mul, norm_mul]
  have hx := left_ratio_bound F ⊤ top_ne_bot δ K hδ hK hb s hs
  simp only [Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, mul_one] at hx
  have hd := heckeDirichlet_hasSum_norm_le F (1+δ) (by linarith) ⊤ top_ne_bot η (1-s)
    (by simp [hs]) (D.L (1-s)) (D.series (1-s) (by simp [hs]; linarith))
  have hn : ‖s-1‖ ≤ 2+|s.im| := by
    calc
      _ ≤ |(s-1).re|+|(s-1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, hs]
        rw [abs_of_nonpos (by linarith : -δ-1 ≤ 0)]
        linarith
  calc
    _ ≤ ((2+|s.im|)*(_))*idealAbsoluteSum F (1+δ) :=
      mul_le_mul (mul_le_mul hn hx (norm_nonneg _) (by positivity)) hd (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem heckeEntireRegularizations_uniform_boundaries
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (δ : ℝ) (hδ : 0 < δ) (hδ_upper : δ ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥) (η : RayClassCharacter F 𝔪)
          (hprim : η.IsPrimitive) (hnp : ¬ η.IsPrincipal)
          (D : NonprincipalRayHeckeData F 𝔪 η),
        (∀ (s : ℂ), (s.re = -δ ∨ s.re = 1 + δ) →
          ‖nonprincipalHeckeEntireContinuation F 𝔪 η D s‖ ≤
            C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) *
              (2 + |s.im|) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces F + 1)) ∧
        (∀ (s : ℂ), 1 + δ ≤ s.re → s.re ≤ 4 →
          ‖nonprincipalHeckeEntireContinuation F 𝔪 η D s‖ ≤
            idealAbsoluteSum F (1 + δ))) ∧
      (∀ (η : RayClassCharacter F (⊤ : Ideal (𝓞 F)))
          (hprim : η.IsPrimitive) (hp : η.IsPrincipal)
          (D : PrincipalRayHeckeData F ⊤ η),
        (∀ (s : ℂ), (s.re = -δ ∨ s.re = 1 + δ) →
          ‖principalHeckeEntireRegularization F ⊤ η D s‖ ≤
            C * (2 + |s.im|) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces F + 1)) ∧
        (∀ (s : ℂ), 1 + δ ≤ s.re → s.re ≤ 4 →
          ‖principalHeckeEntireRegularization F ⊤ η D s‖ ≤
            4 * idealAbsoluteSum F (1 + δ) * (2 + |s.im|))) := by
  obtain ⟨K, hK, hb⟩ := gammaC_reflected_ratio_left_bound δ hδ hδ_upper
  let B := idealAbsoluteSum F (1+δ)
  have hB : 0 < B := (idealAbsoluteSum_converges F (1+δ) (by linarith)).2.2.1
  let A := (((|NumberField.discr F| : ℤ) : ℝ) ^ ((1:ℝ)/2+δ) *
    K ^ NumberField.InfinitePlace.nrComplexPlaces F * B)
  let C := max A (4*B)
  have hC4 : 4*B ≤ C := le_max_right _ _
  have hCA : A ≤ C := le_max_left _ _
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 4*B) hC4
  have hBC : B ≤ C := (by linarith : B ≤ 4*B).trans hC4
  have hH (s : ℂ) : 1 ≤ 2+|s.im| := by linarith [abs_nonneg s.im]
  have hHpow (s : ℂ) : 1 ≤ (2+|s.im|)^(2*NumberField.InfinitePlace.nrComplexPlaces F+1) :=
    one_le_pow₀ (hH s)
  have hHinc (s : ℂ) : (2+|s.im|)^(2*NumberField.InfinitePlace.nrComplexPlaces F) ≤
      (2+|s.im|)^(2*NumberField.InfinitePlace.nrComplexPlaces F+1) := by
    exact pow_le_pow_right₀ (hH s) (Nat.le_succ _)
  have hHbase (s : ℂ) : 2+|s.im| ≤ (2+|s.im|)^(2*NumberField.InfinitePlace.nrComplexPlaces F+1) := by
    simpa using pow_le_pow_right₀ (hH s) (by omega : 1 ≤ 2*NumberField.InfinitePlace.nrComplexPlaces F+1)
  refine ⟨C, hC, ?_, ?_⟩
  · intro m hm η hprim hnp D
    have hM : 1 ≤ (1+(Ideal.absNorm m : ℝ)) ^ ((1:ℝ)/2+δ) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (Ideal.absNorm m) (α := ℝ)]) (by linarith)
    refine ⟨?_, fun s hs _ => nonprincipal_strip_bound F hF m hm η D δ hδ s hs⟩
    intro s hs
    rcases hs with hs | hs
    · have hx := nonprincipal_left_bound F m hm η D δ K hδ hK.le hb s hs
      change ‖nonprincipalHeckeEntireContinuation F m η D s‖ ≤ A * _ * _ at hx
      have hMp : (Ideal.absNorm m : ℝ)^((1:ℝ)/2+δ) ≤
          (1+(Ideal.absNorm m : ℝ))^((1:ℝ)/2+δ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by linarith)
      exact hx.trans (mul_le_mul
        (mul_le_mul hCA hMp (by positivity) hC.le) (hHinc s) (by positivity) (by positivity))
    · have hx := nonprincipal_strip_bound F hF m hm η D δ hδ s hs.ge
      change ‖nonprincipalHeckeEntireContinuation F m η D s‖ ≤ B at hx
      calc
        _ ≤ C := hx.trans hBC
        _ ≤ C * (1+(Ideal.absNorm m : ℝ))^((1:ℝ)/2+δ) := le_mul_of_one_le_right hC.le hM
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (hHpow s)
  · intro η hprim hp D
    refine ⟨?_, principal_strip_bound F hF η D δ hδ⟩
    intro s hs
    rcases hs with hs | hs
    · exact (principal_left_bound F hF η D δ K hδ hδ_upper hK.le hb s hs).trans
        (mul_le_mul_of_nonneg_right hCA (by positivity))
    · have hx := principal_strip_bound F hF η D δ hδ s hs.ge (by linarith)
      exact hx.trans (mul_le_mul hC4 (hHbase s) (by positivity) hC.le)

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.UniformWeakConvexity
section








namespace DedekindZetaZeroFree

open scoped NumberField

noncomputable section

private theorem primitive_principal_modulus_top
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F))
    (η : RayClassCharacter F 𝔪) (hprim : η.IsPrimitive) (hp : η.IsPrincipal) : 𝔪 = ⊤ := by
  by_contra hm
  obtain ⟨α, hα, _, _, hcop, hne⟩ := hprim ⊤ (lt_top_iff_ne_top.mpr hm)
  exact hne (hp _ (Ideal.span_singleton_eq_bot.not.mpr hα) hcop)

private theorem order_product_growth
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10)
    (f g : ℂ → ℂ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∃ C : ℝ, ∀ s : ℂ, ‖f s‖ ≤ C * Real.exp (‖s‖ ^ (2 : ℝ)))
    (hg : ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ →
      ‖g s‖ ≤ A * Real.exp (B * |s.im|)) :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
      ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
        ‖g s * f s‖ ≤ M * Real.exp (K * (1 + |s.im|) ^ 2) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨A * max C 0, B + 4, by positivity, by positivity, ?_⟩
  intro s hs
  have hn : ‖s‖ ≤ 2 * (1 + |s.im|) := by
    have hre : |s.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    nlinarith [Complex.norm_le_abs_re_add_abs_im s, abs_nonneg s.im]
  have hn2 : ‖s‖ ^ (2 : ℝ) ≤ 4 * (1 + |s.im|) ^ 2 := by
    rw [Real.rpow_two]
    nlinarith [norm_nonneg s, abs_nonneg s.im]
  have ht2 : |s.im| ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
  calc
    ‖g s * f s‖ = ‖g s‖ * ‖f s‖ := norm_mul _ _
    _ ≤ (A * Real.exp (B * |s.im|)) * (max C 0 * Real.exp (‖s‖ ^ (2 : ℝ))) := by
      apply mul_le_mul (hg s ⟨hs.1.le, hs.2.le⟩)
      · exact (hC s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · exact norm_nonneg _
      · positivity
    _ = (A * max C 0) * Real.exp (B * |s.im| + ‖s‖ ^ (2 : ℝ)) := by rw [Real.exp_add]; ring
    _ ≤ (A * max C 0) * Real.exp ((B + 4) * (1 + |s.im|) ^ 2) := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left ht2 hB]

private theorem reciprocal_strip_bound
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ →
        ‖heckeReciprocalCompletionFactor F 𝔪 s‖ ≤ A * Real.exp (B * |s.im|) := by
  obtain ⟨G, hG, hGs⟩ := gammaC_inverse_strip_exp_bound (-δ) (1 + δ) (by linarith)
  let q := heckeConductorScale F 𝔪
  let r := NumberField.InfinitePlace.nrComplexPlaces F
  have hq : 1 ≤ q := one_le_heckeConductorScale F 𝔪 hm
  refine ⟨q ^ (δ / 2) * G ^ r, r * Real.pi, by positivity, by positivity, ?_⟩
  intro s hs
  have hpow : ‖(q : ℂ) ^ (-s / 2)‖ ≤ q ^ (δ / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < q)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    simp only [Complex.div_ofNat_re, Complex.neg_re]
    linarith [hs.1]
  change ‖(q : ℂ) ^ (-s / 2) * ((Complex.Gammaℂ s)⁻¹) ^ r‖ ≤ _
  rw [norm_mul, norm_pow]
  calc
    ‖(q : ℂ) ^ (-s / 2)‖ * ‖(Complex.Gammaℂ s)⁻¹‖ ^ r
        ≤ q ^ (δ / 2) * (G * Real.exp (Real.pi * |s.im|)) ^ r := by
          gcongr
          exact hGs s hs
    _ = q ^ (δ / 2) * G ^ r * Real.exp ((r * Real.pi) * |s.im|) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      rw [show (r : ℝ) * (Real.pi * |s.im|) = (r * Real.pi) * |s.im| by ring]
      ring

private theorem principal_prefactor_strip_bound
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ →
        ‖(heckeConductorScale F 𝔪 : ℂ) ^ (-s / 2) *
          (((2 * Real.pi : ℝ) : ℂ))⁻¹ * (Complex.Gammaℂ (s + 1))⁻¹ *
          ((Complex.Gammaℂ s)⁻¹) ^ (NumberField.InfinitePlace.nrComplexPlaces F - 1)‖
          ≤ A * Real.exp (B * |s.im|) := by
  obtain ⟨G, hG, hGs⟩ := gammaC_inverse_strip_exp_bound (-δ) (1 + δ) (by linarith)
  obtain ⟨J, hJ, hJs⟩ := gammaC_inverse_strip_exp_bound (1 - δ) (2 + δ) (by linarith)
  let q := heckeConductorScale F 𝔪
  let r := NumberField.InfinitePlace.nrComplexPlaces F - 1
  have hq : 1 ≤ q := one_le_heckeConductorScale F 𝔪 hm
  refine ⟨q ^ (δ / 2) * (2 * Real.pi)⁻¹ * J * G ^ r,
    (r + 1) * Real.pi, by positivity, by positivity, ?_⟩
  intro s hs
  have hpow : ‖(q : ℂ) ^ (-s / 2)‖ ≤ q ^ (δ / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < q)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    simp only [Complex.div_ofNat_re, Complex.neg_re]
    linarith [hs.1]
  have hshift : ‖(Complex.Gammaℂ (s + 1))⁻¹‖ ≤ J * Real.exp (Real.pi * |s.im|) := by
    simpa only [Complex.add_im, Complex.one_im, add_zero] using
      hJs (s + 1) ⟨by simpa using (show 1 - δ ≤ s.re + 1 by linarith [hs.1]),
        by simpa using (show s.re + 1 ≤ 2 + δ by linarith [hs.2])⟩
  have hnorm : ‖(((2 * Real.pi : ℝ) : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hnorm]
  calc
    _ ≤ q ^ (δ / 2) * (2 * Real.pi)⁻¹ * (J * Real.exp (Real.pi * |s.im|)) *
        (G * Real.exp (Real.pi * |s.im|)) ^ r := by
      gcongr
      exact hGs s hs
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have he : Real.exp (Real.pi * |s.im|) * Real.exp (r * (Real.pi * |s.im|)) =
          Real.exp ((r + 1) * Real.pi * |s.im|) := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ = (q ^ (δ / 2) * (2 * Real.pi)⁻¹ * J * G ^ r) *
            (Real.exp (Real.pi * |s.im|) * Real.exp (r * (Real.pi * |s.im|))) := by ring
        _ = _ := by rw [he]

private theorem nonprincipal_strip_growth
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (D : NonprincipalRayHeckeData F 𝔪 η)
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
        ‖nonprincipalHeckeEntireContinuation F 𝔪 η D s‖ ≤
          M * Real.exp (B * (1 + |s.im|) ^ 2) := by
  obtain ⟨A, B, hA, hB, hg⟩ := reciprocal_strip_bound F 𝔪 hm δ hδ
  exact order_product_growth δ hδ hδle D.Λ (heckeReciprocalCompletionFactor F 𝔪)
    A B hA hB (by convert D.order_bound 1 zero_lt_one using 1 <;> norm_num) hg

private theorem principal_strip_growth
    (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) (hm : 𝔪 ≠ ⊥)
    (η : RayClassCharacter F 𝔪) (D : PrincipalRayHeckeData F 𝔪 η)
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
        ‖principalHeckeEntireRegularization F 𝔪 η D s‖ ≤
          M * Real.exp (B * (1 + |s.im|) ^ 2) := by
  obtain ⟨A, B, hA, hB, hg⟩ := principal_prefactor_strip_bound F 𝔪 hm δ hδ
  exact order_product_growth δ hδ hδle D.E _ A B hA hB
    (by convert D.order_bound 1 zero_lt_one using 1 <;> norm_num) hg

private theorem norm_le_detector_strip
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10)
    (k : ℕ) (hk : 1 ≤ k) (H J : ℝ) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hgr : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
        ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hb : ∀ s : ℂ, (s.re = -δ ∨ s.re = 1 + δ) → ‖f s‖ ≤ H * (2 + |s.im|) ^ k)
    (hr : ∀ s : ℂ, 1 + δ ≤ s.re → s.re ≤ 4 → ‖f s‖ ≤ J * (2 + |s.im|)) :
    ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
      ‖f s‖ ≤ (6 ^ k * H + J) * (2 + |s.im|) ^ k := by
  intro s hs hs4
  by_cases hsright : 1 + δ ≤ s.re
  · have ht : 1 ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
    have htk : 2 + |s.im| ≤ (2 + |s.im|) ^ k := by
      simpa using (pow_le_pow_right₀ ht hk : (2 + |s.im|) ^ 1 ≤ (2 + |s.im|) ^ k)
    calc
      ‖f s‖ ≤ J * (2 + |s.im|) := hr s hsright hs4
      _ ≤ J * (2 + |s.im|) ^ k := mul_le_mul_of_nonneg_left htk hJ
      _ ≤ (6 ^ k * H + J) * (2 + |s.im|) ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_add_of_nonneg_left (by positivity)
  · have hstrip : -δ ≤ s.re ∧ s.re ≤ 1 + δ := ⟨by linarith, (lt_of_not_ge hsright).le⟩
    have hPL := norm_le_on_closed_strip_of_polynomial_boundary δ hδ hδle k H hH f
      hf.diffContOnCl hgr hb s hstrip
    exact hPL.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ) (by positivity))

private theorem coherent_data_bound
    (F : Type) [Field F] [NumberField F] (hF : NumberField.IsTotallyComplex F)
    (δ : ℝ) (hδ : 0 < δ) (hδle : δ ≤ 1 / 10) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ → ∀ (η : RayClassCharacter F 𝔪),
        η.IsPrimitive → ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
        ( (¬ η.IsPrincipal → ∀ D : NonprincipalRayHeckeData F 𝔪 η,
            ‖D.L s‖ ≤ C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) *
              (2 + |s.im|) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces F + 1)) ∧
          (η.IsPrincipal → ∀ D : PrincipalRayHeckeData F 𝔪 η,
            ‖D.R s‖ ≤ C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) *
              (2 + |s.im|) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces F + 1))) := by
  obtain ⟨C, hC, hnp, hp⟩ := heckeEntireRegularizations_uniform_boundaries F hF δ hδ hδle
  let k := 2 * NumberField.InfinitePlace.nrComplexPlaces F + 1
  let J := 4 * idealAbsoluteSum F (1 + δ)
  have hJ : 0 < J := by
    dsimp [J]
    exact mul_pos (by norm_num) (idealAbsoluteSum_converges F (1 + δ) (by linarith)).2.2.1
  refine ⟨6 ^ k * C + J, by positivity, ?_⟩
  intro 𝔪 hm η hprim s hs hs4
  have hp0 : 0 ≤ (1 : ℝ) / 2 + δ := by linarith
  have hfactor : 1 ≤ (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) :=
    Real.one_le_rpow (by have := Nat.cast_nonneg (α := ℝ) (Ideal.absNorm 𝔪); linarith) hp0
  have hcoeff : 6 ^ k * (C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ)) + J ≤
      (6 ^ k * C + J) * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) := by
    nlinarith [mul_le_mul_of_nonneg_left hfactor hJ.le]
  constructor
  · intro hn D
    obtain ⟨hb, hr⟩ := hnp 𝔪 hm η hprim hn D
    have h := norm_le_detector_strip δ hδ hδle k (by dsimp [k]; omega)
      (C * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ)) J (by positivity) hJ.le
      (nonprincipalHeckeEntireContinuation F 𝔪 η D)
      (nonprincipalHeckeEntireContinuation_differentiable F hF 𝔪 hm η D)
      (nonprincipal_strip_growth F 𝔪 hm η D δ hδ hδle) (by simpa [k] using hb) ?_ s hs hs4
    · rw [nonprincipalHeckeEntireContinuation_eq F hF 𝔪 hm η D s (by linarith)] at h
      exact h.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    · intro z hz hz4
      have hb := hr z hz hz4
      have : idealAbsoluteSum F (1 + δ) ≤ J * (2 + |z.im|) := by
        dsimp [J]
        nlinarith [abs_nonneg z.im,
          (idealAbsoluteSum_converges F (1 + δ) (by linarith)).2.2.1]
      exact hb.trans this
  · intro hprincipal D
    have htop := primitive_principal_modulus_top F 𝔪 η hprim hprincipal
    subst 𝔪
    obtain ⟨hb, hr⟩ := hp η hprim hprincipal D
    have h := norm_le_detector_strip δ hδ hδle k (by dsimp [k]; omega)
      C J hC.le hJ.le (principalHeckeEntireRegularization F ⊤ η D)
      (principalHeckeEntireRegularization_differentiable F hF ⊤ hm η D)
      (principal_strip_growth F ⊤ hm η D δ hδ hδle) (by simpa [k] using hb)
      (by simpa [J] using hr) s hs hs4
    rw [principalHeckeEntireRegularization_eq_bridge F hF ⊤ hm η D s (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hfactor) (by positivity))

theorem detector_convexity_bridge
    (F : Type) [Field F] [NumberField F]
    (htc : NumberField.IsTotallyComplex F) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ A_F : ℝ, 0 ≤ A_F ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (U : ℝ), 2 ≤ U →
        ∀ (𝔪 : Ideal (𝓞 F)), 𝔪 ≠ ⊥ →
        ∀ (ω : RayClassCharacter F 𝔪), ω.IsPrimitive →
          (Ideal.absNorm 𝔪 : ℝ) ≤ C₀ * U →
          ∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
            ( (¬ ω.IsPrincipal → ∀ D : NonprincipalRayHeckeData F 𝔪 ω,
                ‖D.L s‖ ≤ C * U ^ (1 / 2 + ε) * (2 + |s.im|) ^ A_F) ∧
              (ω.IsPrincipal → ∀ D : PrincipalRayHeckeData F 𝔪 ω,
                ‖D.R s‖ ≤ C * U ^ (1 / 2 + ε) * (2 + |s.im|) ^ A_F) ) := by
  let k := 2 * NumberField.InfinitePlace.nrComplexPlaces F + 1
  refine ⟨k, by positivity, ?_⟩
  intro ε hε
  let δ := min ε (1 / 10)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδle : δ ≤ 1 / 10 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  obtain ⟨B, hB, hbound⟩ := coherent_data_bound F htc δ hδ hδle
  refine ⟨B * (1 + C₀) ^ ((1 : ℝ) / 2 + δ), by positivity, ?_⟩
  intro U hU 𝔪 hm ω hprim hnorm s hs hs4
  have hU1 : 1 ≤ U := by linarith
  have hUp : 0 < U := by linarith
  have hbase : 1 + (Ideal.absNorm 𝔪 : ℝ) ≤ (1 + C₀) * U := by nlinarith
  have hconductor : B * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) ≤
      (B * (1 + C₀) ^ ((1 : ℝ) / 2 + δ)) * U ^ ((1 : ℝ) / 2 + ε) := by
    calc
      _ ≤ B * ((1 + C₀) * U) ^ ((1 : ℝ) / 2 + δ) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = (B * (1 + C₀) ^ ((1 : ℝ) / 2 + δ)) * U ^ ((1 : ℝ) / 2 + δ) := by
        rw [Real.mul_rpow (by positivity) hUp.le]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hU1 (by linarith)
  have hh : B * (1 + (Ideal.absNorm 𝔪 : ℝ)) ^ ((1 : ℝ) / 2 + δ) *
      (2 + |s.im|) ^ k ≤
        (B * (1 + C₀) ^ ((1 : ℝ) / 2 + δ)) * U ^ ((1 : ℝ) / 2 + ε) *
          (2 + |s.im|) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right hconductor (by positivity)
  obtain ⟨hnp, hp⟩ := hbound 𝔪 hm ω hprim s hs hs4
  exact ⟨fun hn D => (hnp hn D).trans hh, fun hn D => (hp hn D).trans hh⟩

end
end DedekindZetaZeroFree

end
