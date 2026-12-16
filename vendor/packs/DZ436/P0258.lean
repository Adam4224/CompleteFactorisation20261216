-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0247
public import DZ436.P0257
public import DZ436.P0255

@[expose] public section

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.TameCubicShellIntegrals
section







namespace DedekindZetaZeroFree.KPTameGauss

variable {k : Type*} [Field k] [Fintype k]

noncomputable def cubicGaussSum (κ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (j : ZMod 3) : ℂ :=
  FiniteGauss.gaussPower κ ψ j.val

theorem cubicGaussSum_zero (κ : MulChar k ℂ) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    cubicGaussSum κ ψ 0 = -1 := by
  simpa [cubicGaussSum, FiniteGauss.gaussPower] using gaussSum_one_left hψ

section LocalShell

open ValuativeRel MeasureTheory
open scoped Valued ENNReal

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

noncomputable def residueShellIntegrand (κ : MulChar 𝓀[K] ℂ)
    (ψ : AddChar K ℂ) (π : 𝒪[K]) (j : ZMod 3) (x : K) : ℂ := by
  classical
  exact if hx : x ∈ (𝒪[K] : Subring K) then
    κ (IsLocalRing.residue 𝒪[K] ⟨x, hx⟩) ^ j.val * ψ (x / (π : K))
  else 0

def integerUnitShell (K : Type*) [Field K] [ValuativeRel K] : Set K :=
  {x | ∃ u : 𝒪[K], (u : K) = x ∧ IsUnit u}

theorem exists_residue_addChar (π : 𝒪[K]) (hπ : Irreducible π)
    (ψ : AddChar K ℂ) (hψcont : Continuous ψ)
    (hO : ∀ u : 𝒪[K], ψ (u : K) = 1)
    (hexact : ∃ u : 𝒪[K], ψ ((u : K) / (π : K)) ≠ 1) :
    ∃! ψbar : AddChar 𝓀[K] ℂ,
      ψbar ≠ 1 ∧ ∀ u : 𝒪[K],
        ψbar (IsLocalRing.residue 𝒪[K] u) = ψ ((u : K) / (π : K)) := by
  classical
  have hπ0 : (π : K) ≠ 0 := by
    exact_mod_cast hπ.ne_zero
  let r := IsLocalRing.residue 𝒪[K]
  have hfiber (u v : 𝒪[K]) (h : r u = r v) :
      ψ ((u : K) / (π : K)) = ψ ((v : K) / (π : K)) := by
    have hm : u - v ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      simpa only [map_sub, sub_eq_zero] using h
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    obtain ⟨w, hw⟩ := hm
    have he : (u : K) / (π : K) = (v : K) / (π : K) + (w : K) := by
      have H : (u : K) - (v : K) = (π : K) * (w : K) := by
        exact_mod_cast hw
      field_simp
      linear_combination H
    rw [he, ψ.map_add_eq_mul, hO, mul_one]
  let s : 𝓀[K] → 𝒪[K] := fun x => (IsLocalRing.residue_surjective x).choose
  have hs (x : 𝓀[K]) : r (s x) = x := (IsLocalRing.residue_surjective x).choose_spec
  let χ : AddChar 𝓀[K] ℂ :=
    { toFun := fun x => ψ ((s x : K) / (π : K))
      map_zero_eq_one' := by
        rw [hfiber (s 0) 0 (by simpa using hs 0)]
        simp
      map_add_eq_mul' := by
        intro x y
        rw [hfiber (s (x + y)) (s x + s y) (by simp [hs]), Subring.coe_add,
          add_div, ψ.map_add_eq_mul] }
  have hχ (u : 𝒪[K]) : χ (r u) = ψ ((u : K) / (π : K)) :=
    hfiber _ _ (hs _)
  refine ⟨χ, ⟨?_, hχ⟩, ?_⟩
  · obtain ⟨u, hu⟩ := hexact
    intro h
    have H := hχ u
    rw [h, AddChar.one_apply] at H
    exact hu H.symm
  · intro χ' hχ'
    apply AddChar.ext
    intro x
    obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective x
    exact (hχ'.2 u).trans (hχ u).symm

theorem additive_haar_shell_integral [Fintype 𝓀[K]]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (hμ : μ (𝒪[K] : Set K) = 1)
    (π : 𝒪[K]) (hπ : Irreducible π)
    (κ : MulChar 𝓀[K] ℂ) (ψ : AddChar K ℂ) (hψcont : Continuous ψ)
    (ψbar : AddChar 𝓀[K] ℂ)
    (hbar : ∀ u : 𝒪[K],
      ψbar (IsLocalRing.residue 𝒪[K] u) = ψ ((u : K) / (π : K)))
    (j : ZMod 3) :
    (∫ x in integerUnitShell K, residueShellIntegrand κ ψ π j x ∂μ) =
      cubicGaussSum κ ψbar j / (Fintype.card 𝓀[K] : ℂ) := by
  classical
  let R := (valuation K).integer
  let k := IsLocalRing.ResidueField R
  let r : R →+* k := IsLocalRing.residue R
  letI : Fintype k := ‹Fintype 𝓀[K]›
  letI : MeasurableSpace k := ⊤
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hR : MeasurableSet (R : Set K) := (Valued.isClosed_integer K).measurableSet
  let ν : Measure R := μ.comap R.subtype
  haveI : ν.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap μ
    (f := R.subtype.toAddMonoidHom) (MeasurableEmbedding.subtype_coe hR)
  have hr : Measurable r := by
    apply measurable_to_countable
    intro y
    have he : r ⁻¹' {r y} = (fun u : R => u - y) ⁻¹' (IsLocalRing.maximalIdeal R : Set R) := by
      ext u
      change r u = r y ↔ u - y ∈ IsLocalRing.maximalIdeal R
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    rw [he]
    exact (IsNoetherianRing.isClosed_ideal _).measurableSet.preimage (by fun_prop)
  let ρ : Measure k := ν.map r
  haveI : ρ.IsAddLeftInvariant := isAddLeftInvariant_map r.toAddMonoidHom.toAddHom hr
    IsLocalRing.residue_surjective
  have hmass : ρ Set.univ = 1 := by
    rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ]
    calc
      ν Set.univ = μ (Subtype.val '' (Set.univ : Set R)) := by
        exact comap_subtype_coe_apply hR μ Set.univ
      _ = μ (R : Set K) := by congr 1; ext x; simp
      _ = 1 := hμ
  haveI : IsFiniteMeasure ρ := ⟨by rw [hmass]; exact ENNReal.one_lt_top⟩
  have hsingle (x : k) : ρ {x} = ρ {0} := by
    have he : (fun y : k => -x + y) ⁻¹' {0} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h
      · linear_combination h
      · rw [h]; simp
    rw [← he, measure_preimage_add]
  have hsinglemass : (Fintype.card k : ℝ≥0∞) * ρ {0} = 1 := by
    have H := sum_measure_singleton (μ := ρ) (s := Finset.univ)
    simp only [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    simpa [hmass] using H
  have hreal (x : k) : ρ.real {x} = 1 / (Fintype.card k : ℝ) := by
    have H := congrArg ENNReal.toReal hsinglemass
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at H
    change (ρ {x}).toReal = _
    rw [hsingle]
    exact (eq_div_iff (by exact_mod_cast Fintype.card_pos.ne')).mpr (by simpa [mul_comm] using H)
  let f : k → ℂ := fun x => (κ ^ j.val) x * ψbar x
  have hi : (∫ u : R, f (r u) ∂ν) = cubicGaussSum κ ψbar j / (Fintype.card k : ℂ) := by
    rw [← integral_map hr.aemeasurable ((measurable_of_countable f).aestronglyMeasurable),
      integral_fintype Integrable.of_finite]
    change (∑ x : k, ρ.real {x} • f x) = _
    simp only [hreal, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    simp only [one_div, ← Finset.mul_sum, ← div_eq_inv_mul]
    rw [← Finset.sum_div]
    rfl
  have hzero : f 0 = 0 := by simp [f, MulChar.map_zero]
  have hs : integerUnitShell K = R.subtype '' {u : R | IsUnit u} := by
    ext x
    simp [integerUnitShell, R, and_comm]
  have hS : MeasurableSet (integerUnitShell K) := by
    rw [hs]
    apply (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr
    have he : {u : R | IsUnit u} = (r ⁻¹' {0})ᶜ := by
      ext u
      simpa only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] using
          (IsLocalRing.residue_ne_zero_iff_isUnit u).symm
    rw [he]
    exact (hr (measurableSet_singleton _)).compl
  have he : (integerUnitShell K).indicator (residueShellIntegrand κ ψ π j) =
      (R : Set K).indicator (fun x => if hx : x ∈ (R : Set K) then f (r ⟨x,hx⟩) else 0) := by
    funext x
    by_cases hx : x ∈ (R : Set K)
    · let u : R := ⟨x,hx⟩
      by_cases hu : IsUnit u
      · have hxs : x ∈ integerUnitShell K := ⟨u,rfl,hu⟩
        simp only [Set.indicator_of_mem hxs, Set.indicator_of_mem hx, dif_pos hx]
        simp only [residueShellIntegrand, show x ∈ ((valuation K).integer : Subring K) from hx,
          dif_pos, f]
        change κ (r u) ^ j.val * ψ ((u : K) / (π : K)) = (κ ^ j.val) (r u) * ψbar (r u)
        have hp := MulChar.pow_apply_coe κ j.val (hu.map r).unit
        simpa only [IsUnit.unit_spec] using congrArg₂ (fun a b : ℂ => a * b) hp.symm (hbar u).symm
      · have hxs : x ∉ integerUnitShell K := by
          rintro ⟨v,hv,hvu⟩
          have : v = u := Subtype.ext hv
          exact hu (this ▸ hvu)
        have hz : r u = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hu
        simp only [Set.indicator_of_notMem hxs, Set.indicator_of_mem hx, dif_pos hx]
        change 0 = f (r u)
        rw [hz,hzero]
    · have hxs : x ∉ integerUnitShell K := by
        rintro ⟨v,rfl,-⟩
        exact hx v.property
      simp [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]
  rw [← integral_indicator hS, he, integral_indicator hR, ← integral_subtype_comap hR]
  convert hi using 1
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [dif_pos x.property]
  rfl

end LocalShell

end DedekindZetaZeroFree.KPTameGauss

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.NonarchimedeanScaling
section







noncomputable section
open MeasureTheory
open scoped ValuativeRel Classical ENNReal Pointwise

namespace DedekindZetaZeroFree.NonarchimedeanHaarScaling

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

theorem residue_index_measure (μ : Measure K) [μ.IsAddHaarMeasure] :
    (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) : ℝ≥0∞) *
      μ ((ValuativeRel.valuation K).integer.subtype ''
        (IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation K).integer :
          Set ↥(ValuativeRel.valuation K).integer)) =
      μ ((ValuativeRel.valuation K).integer : Set K) := by
  classical
  let R := (ValuativeRel.valuation K).integer
  let κ := IsLocalRing.ResidueField R
  let r : R →+* κ := IsLocalRing.residue R
  letI : Fintype κ := Fintype.ofFinite κ
  letI : MeasurableSpace κ := ⊤
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hR : MeasurableSet (R : Set K) := (Valued.isClosed_integer K).measurableSet
  let ν : Measure R := μ.comap R.subtype
  haveI : ν.IsAddLeftInvariant := Measure.IsAddLeftInvariant.comap μ
    (f := R.subtype.toAddMonoidHom) (MeasurableEmbedding.subtype_coe hR)
  have hr : Measurable r := by
    apply measurable_to_countable
    intro y
    have he : r ⁻¹' {r y} =
        (fun u : R => u - y) ⁻¹' (IsLocalRing.maximalIdeal R : Set R) := by
      ext u
      change r u = r y ↔ u - y ∈ IsLocalRing.maximalIdeal R
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    rw [he]
    exact (IsNoetherianRing.isClosed_ideal _).measurableSet.preimage (by fun_prop)
  let ρ : Measure κ := ν.map r
  haveI : ρ.IsAddLeftInvariant := isAddLeftInvariant_map r.toAddMonoidHom.toAddHom hr
    IsLocalRing.residue_surjective
  have hmass : ρ Set.univ = μ (R : Set K) := by
    rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ]
    calc
      ν Set.univ = μ (Subtype.val '' (Set.univ : Set R)) := by
        exact comap_subtype_coe_apply hR μ Set.univ
      _ = μ (R : Set K) := by congr 1; ext x; simp
  have hsingle (x : κ) : ρ {x} = ρ {0} := by
    have he : (fun y : κ => -x + y) ⁻¹' {0} = {x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h
      · linear_combination h
      · rw [h]; simp
    rw [← he, measure_preimage_add]
  have hsum : (Fintype.card κ : ℝ≥0∞) * ρ {0} = ρ Set.univ := by
    have H := sum_measure_singleton (μ := ρ) (s := Finset.univ)
    simp only [hsingle, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    simpa using H
  have hzero : ρ {0} = μ (R.subtype '' (IsLocalRing.maximalIdeal R : Set R)) := by
    rw [Measure.map_apply hr (MeasurableSet.singleton 0)]
    have hset : r ⁻¹' {0} = (IsLocalRing.maximalIdeal R : Set R) := by
      ext x
      exact IsLocalRing.residue_eq_zero_iff x
    rw [hset]
    exact comap_subtype_coe_apply hR μ _
  simpa only [Nat.card_eq_fintype_card, hzero, hmass] using hsum

theorem uniformizer_image_integerRing
    (π : ↥(ValuativeRel.valuation K).integer) (hπ : Irreducible π) :
    (fun x : K => (π : K) * x) '' ((ValuativeRel.valuation K).integer : Set K) =
      (ValuativeRel.valuation K).integer.subtype ''
        (IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation K).integer :
          Set ↥(ValuativeRel.valuation K).integer) := by
  let R := (ValuativeRel.valuation K).integer
  change (fun x : K => (π : K) * x) '' (R : Set K) =
    R.subtype '' (IsLocalRing.maximalIdeal R : Set R)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨π * (⟨y, hy⟩ : R), ?_, rfl⟩
    rw [hπ.maximalIdeal_eq]
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · rintro ⟨y, hy, rfl⟩
    rw [hπ.maximalIdeal_eq] at hy
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, z.property, rfl⟩

theorem uniformizer_image_measure (μ : Measure K) [μ.IsAddHaarMeasure]
    (π : ↥(ValuativeRel.valuation K).integer) (hπ : Irreducible π) :
    μ ((fun x : K => (π : K) * x) '' ((ValuativeRel.valuation K).integer : Set K)) =
      μ ((ValuativeRel.valuation K).integer : Set K) /
        (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) : ℝ≥0∞) := by
  rw [uniformizer_image_integerRing K π hπ]
  apply (ENNReal.eq_div_iff ?_ (ENNReal.natCast_ne_top _)).mpr
  · exact residue_index_measure K μ
  · exact_mod_cast Nat.card_pos (α := IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer).ne'

private lemma pseudo : TopologicalSpace.PseudoMetrizableSpace K := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
  { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI : NormedField K := Valued.toNormedField K (ValuativeRel.ValueGroupWithZero K)
  infer_instance
private lemma sigma : SigmaCompactSpace K := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  apply SigmaCompactSpace_iff_exists_compact_covering.mpr
  refine ⟨fun n => {x | ValuativeRel.valuation K x ≤ e.symm (WithZero.exp (n : ℤ))}, fun n => IsNonarchimedeanLocalField.isCompact_closedBall K _, ?_⟩
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x = 0
  · subst x; simp
  have hv : e (ValuativeRel.valuation K x) ≠ 0 := by simpa [e] using hx
  let l := WithZero.log (e (ValuativeRel.valuation K x))
  refine Set.mem_iUnion.mpr ⟨l.toNat, ?_⟩
  change ValuativeRel.valuation K x ≤ e.symm (WithZero.exp (l.toNat : ℤ))
  rw [← e.toOrderIso.le_iff_le]
  change e (ValuativeRel.valuation K x) ≤ e (e.symm (WithZero.exp (l.toNat : ℤ)))
  rw [e.apply_symm_apply, ← WithZero.exp_log hv, WithZero.exp_le_exp]
  change l ≤ (l.toNat : ℤ)
  omega
 abbrev q := Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer)
private lemma q_pos : (0 : ℝ) < q K := by exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer))
private lemma q_gt : (1 : ℝ) < q K := by
  letI := Fintype.ofFinite (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer)
  exact_mod_cast (show 1 < q K from by simpa only [q, Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer))
private lemma apos {x : K} (hx : x ≠ 0) : 0 < KPCubicHaar.abs K x := by
  simp only [KPCubicHaar.abs, if_neg hx]
  exact zpow_pos (q_pos K) _
private lemma amul (x y : K) : KPCubicHaar.abs K (x*y) = KPCubicHaar.abs K x * KPCubicHaar.abs K y := by
  by_cases hx : x = 0
  · subst x; simp [KPCubicHaar.abs]
  by_cases hy : y = 0
  · subst y; simp [KPCubicHaar.abs]
  have hvx : ValuativeRel.valuation K x ≠ 0 := by simpa using hx
  have hvy : ValuativeRel.valuation K y ≠ 0 := by simpa using hy
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (ValuativeRel.valuation K x) ≠ 0 := by simpa [e] using hvx
  have hey : e (ValuativeRel.valuation K y) ≠ 0 := by simpa [e] using hvy
  simp only [KPCubicHaar.abs, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), _root_.map_mul]
  rw [WithZero.log_mul hex hey, zpow_add₀]
  exact (q_pos K).ne'
private lemma ale {x y : K} (hy : y ≠ 0) :
    KPCubicHaar.abs K x ≤ KPCubicHaar.abs K y ↔ ValuativeRel.valuation K x ≤ ValuativeRel.valuation K y := by
  by_cases hx : x = 0
  · subst x; simp only [KPCubicHaar.abs, if_pos rfl, map_zero]; exact iff_of_true (le_of_lt (apos K hy)) bot_le
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (ValuativeRel.valuation K x) ≠ 0 := by simpa [e] using hx
  have hey : e (ValuativeRel.valuation K y) ≠ 0 := by simpa [e] using hy
  simp only [KPCubicHaar.abs, if_neg hx, if_neg hy]
  change (q K : ℝ) ^ WithZero.log (e (ValuativeRel.valuation K x)) ≤ (q K : ℝ) ^ WithZero.log (e (ValuativeRel.valuation K y)) ↔ _
  rw [zpow_le_zpow_iff_right₀ (q_gt K)]
  change WithZero.log (e (ValuativeRel.valuation K x)) ≤ WithZero.log (e (ValuativeRel.valuation K y)) ↔ _
  rw [← e.toOrderIso.le_iff_le]
  change WithZero.log (e (ValuativeRel.valuation K x)) ≤ WithZero.log (e (ValuativeRel.valuation K y)) ↔ e (ValuativeRel.valuation K x) ≤ e (ValuativeRel.valuation K y)
  conv_rhs => rw [← WithZero.exp_log hex, ← WithZero.exp_log hey]
  exact WithZero.exp_le_exp.symm
private lemma ainv (x : K) : KPCubicHaar.abs K x⁻¹ = (KPCubicHaar.abs K x)⁻¹ := by
  by_cases hx : x = 0
  · subst x; simp [KPCubicHaar.abs]
  simp only [KPCubicHaar.abs, if_neg hx, if_neg (inv_ne_zero hx), map_inv₀, WithZero.log_inv, zpow_neg]
private lemma azpow (d : Kˣ) (k : ℤ) : KPCubicHaar.abs K (↑(d ^ k) : K) = KPCubicHaar.abs K (d : K) ^ k := by
  induction k using Int.induction_on with
  | zero => simp [KPCubicHaar.abs]
  | succ k ih => rw [zpow_add_one, Units.val_mul, amul, ih, zpow_add_one₀ (apos K d.ne_zero).ne']
  | pred k ih => rw [zpow_sub_one, Units.val_mul, amul, ih, Units.val_inv_eq_inv_val, ainv, zpow_sub_one₀ (apos K d.ne_zero).ne']
private lemma ball_image (d : Kˣ) :
    d • ((ValuativeRel.valuation K).integer : Set K) = {x | KPCubicHaar.abs K x ≤ KPCubicHaar.abs K (d : K)} := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply (ale K d.ne_zero).mpr
    change ValuativeRel.valuation K ((d : K) * y) ≤ _
    rw [_root_.map_mul]
    exact mul_le_of_le_one_right zero_le hy
  · intro hx
    refine ⟨(d : K)⁻¹ * x, ?_, ?_⟩
    · change ValuativeRel.valuation K ((d : K)⁻¹ * x) ≤ 1
      rw [_root_.map_mul, map_inv₀]
      exact (inv_mul_le_iff₀ (bot_lt_iff_ne_bot.mpr ((Valuation.ne_zero_iff _).mpr d.ne_zero))).mpr (by simpa using (ale K d.ne_zero).mp hx)
    · change (d : K) * ((d : K)⁻¹ * x) = x
      field_simp
private lemma exists_pi : ∃ π : ↥(ValuativeRel.valuation K).integer, Irreducible π ∧ KPCubicHaar.abs K (π : K) = (q K : ℝ) ^ (-1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (e.symm (WithZero.exp (-1 : ℤ)))
  have he : e (ValuativeRel.valuation K x) = WithZero.exp (-1 : ℤ) := by rw [hx]; simp
  have hx0 : x ≠ 0 := by intro H; rw [H, map_zero, map_zero] at he; exact (WithZero.exp_ne_zero he.symm)
  have hxle : ValuativeRel.valuation K x ≤ 1 := by
    apply e.toOrderIso.le_iff_le.mp
    change e (ValuativeRel.valuation K x) ≤ e 1
    rw [he, map_one, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp.mpr (by decide)
  let π : ↥(ValuativeRel.valuation K).integer := ⟨x, hxle⟩
  have hspan : IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation K).integer = Ideal.span {π} := by
    ext y
    change y ∈ IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation K).integer ↔ y ∈ (Ideal.span {π} : Set ↥(ValuativeRel.valuation K).integer)
    rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe]
    change ¬IsUnit y ↔ ValuativeRel.valuation K (y : K) ≤ ValuativeRel.valuation K x
    rw [Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rw [← e.toOrderIso.lt_iff_lt, ← e.toOrderIso.le_iff_le]
    change e (ValuativeRel.valuation K (y : K)) < e 1 ↔ e (ValuativeRel.valuation K (y : K)) ≤ e (ValuativeRel.valuation K x)
    rw [map_one, he]
    by_cases hy : e (ValuativeRel.valuation K (y : K)) = 0
    · rw [hy]; simp
    · rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp, WithZero.exp_le_exp]
      omega
  refine ⟨π, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π ?_ hspan, ?_⟩
  · intro H; apply hx0; exact congrArg Subtype.val H
  · change KPCubicHaar.abs K x = _
    simp only [KPCubicHaar.abs, if_neg hx0]
    change (q K : ℝ) ^ WithZero.log (e (ValuativeRel.valuation K x)) = _
    rw [he, WithZero.log_exp]
private lemma mass_scale (μ : Measure K) [μ.IsAddHaarMeasure] (d : Kˣ) :
    μ {x | KPCubicHaar.abs K x ≤ KPCubicHaar.abs K (d : K)} = (distribHaarChar K d : ℝ≥0∞) * μ ((ValuativeRel.valuation K).integer : Set K) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have h := Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen (DomMulAct.mk d • μ) μ (Valued.isOpen_integer K)
  rw [addHaarScalarFactor_smul_eq_distribHaarChar μ d] at h
  simp only [Measure.domSMul_apply, Equiv.symm_apply_apply, ENNReal.smul_def, smul_eq_mul] at h
  change μ (d • ((ValuativeRel.valuation K).integer : Set K)) = (distribHaarChar K d : ℝ≥0∞) * μ ((ValuativeRel.valuation K).integer : Set K) at h
  rw [ball_image K] at h
  exact h
private lemma mass_pos (μ : Measure K) [μ.IsAddHaarMeasure] :
    0 < μ.real ((ValuativeRel.valuation K).integer : Set K) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  exact ENNReal.toReal_pos ((Valued.isOpen_integer K).measure_ne_zero μ ⟨0, by simp⟩) (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
private lemma pi_char (μ : Measure K) [μ.IsAddHaarMeasure]
    (π : ↥(ValuativeRel.valuation K).integer) (hπ : Irreducible π) :
    (distribHaarChar K (Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)) : ℝ) = (q K : ℝ)⁻¹ := by
  let d : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  have h := uniformizer_image_measure K μ π hπ
  have hset : (fun x : K => (π : K) * x) '' ((ValuativeRel.valuation K).integer : Set K) = d • ((ValuativeRel.valuation K).integer : Set K) := rfl
  rw [hset, ball_image K, mass_scale K] at h
  have ht := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_div, ENNReal.toReal_natCast] at ht
  change (distribHaarChar K d : ℝ) * μ.real ((ValuativeRel.valuation K).integer : Set K) = μ.real ((ValuativeRel.valuation K).integer : Set K) / (q K : ℝ) at ht
  apply mul_right_cancel₀ (mass_pos K μ).ne'
  simpa [div_eq_mul_inv, mul_comm] using ht
lemma char_abs (μ : Measure K) [μ.IsAddHaarMeasure] (c : Kˣ) :
    (distribHaarChar K c : ℝ) = KPCubicHaar.abs K (c : K) := by
  obtain ⟨π, hπ, ha⟩ := exists_pi K
  let d : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  have hd : KPCubicHaar.abs K (d : K) = (q K : ℝ) ^ (-1 : ℤ) := ha
  have hc := pi_char K μ π hπ
  let k := -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (c : K)))
  have hca : KPCubicHaar.abs K (c : K) = (q K : ℝ) ^ (-k) := by simp only [KPCubicHaar.abs, if_neg c.ne_zero, k, neg_neg]; rfl
  have hdk : KPCubicHaar.abs K (↑(d ^ k) : K) = (q K : ℝ) ^ (-k) := by rw [azpow K, hd, ← zpow_mul]; simp
  have hm := congrArg ENNReal.toReal (mass_scale K μ c)
  have hn := congrArg ENNReal.toReal (mass_scale K μ (d ^ k))
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at hm hn
  rw [hca] at hm
  rw [hdk, _root_.map_zpow, NNReal.coe_zpow, hc, ← zpow_neg_one, ← zpow_mul, neg_one_mul] at hn
  have H := hm.symm.trans hn
  have H' := mul_right_cancel₀ (mass_pos K μ).ne' H
  rw [hca]
  exact H'

theorem map_mul (μ : Measure K) [μ.IsAddHaarMeasure] (c : K) (hc : c ≠ 0) :
    Measure.map (fun x : K => c * x) μ =
      (ENNReal.ofReal (KPCubicHaar.abs K c))⁻¹ • μ := by
  let d := Units.mk0 c hc
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI := pseudo K
  letI := sigma K
  haveI : MeasureTheory.Measure.Regular μ := inferInstance
  haveI : MeasureTheory.Measure.Regular (DomMulAct.mk d⁻¹ • μ) := inferInstance
  have h := Measure.isAddLeftInvariant_eq_smul_of_regular (DomMulAct.mk d⁻¹ • μ) μ
  rw [addHaarScalarFactor_smul_eq_distribHaarChar μ] at h
  have hchar : (distribHaarChar K d : ℝ≥0∞) = ENNReal.ofReal (KPCubicHaar.abs K c) := by
    change (distribHaarChar K d : ℝ≥0∞) = ENNReal.ofReal (KPCubicHaar.abs K (d : K))
    rw [← char_abs K μ d, ENNReal.ofReal_coe_nnreal]
  rw [(distribHaarChar K).map_inv] at h
  have hmap : DomMulAct.mk d⁻¹ • μ = Measure.map (fun x : K => c * x) μ := rfl
  rw [hmap] at h
  ext s
  rw [h]
  simp only [Measure.smul_apply, NNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (ne_of_gt distribHaarChar_pos), hchar]

theorem closedBall_measure (μ : Measure K) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ {x : K | KPCubicHaar.abs K x ≤
        (Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) : ℝ) ^ k} =
      ENNReal.ofReal
        ((Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) : ℝ) ^ k) *
          μ ((ValuativeRel.valuation K).integer : Set K) := by
  obtain ⟨π, hπ, ha⟩ := exists_pi K
  let d : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  have hd : KPCubicHaar.abs K (d : K) = (q K : ℝ) ^ (-1 : ℤ) := ha
  have hdk : KPCubicHaar.abs K (↑(d ^ (-k)) : K) = (q K : ℝ) ^ k := by
    rw [azpow K, hd, ← zpow_mul]; simp
  have h := mass_scale K μ (d ^ (-k))
  have hchar : (distribHaarChar K (d ^ (-k)) : ℝ≥0∞) = ENNReal.ofReal ((q K : ℝ) ^ k) := by
    rw [← hdk, ← char_abs K μ (d ^ (-k)), ENNReal.ofReal_coe_nnreal]
  rwa [hdk, hchar] at h

end DedekindZetaZeroFree.NonarchimedeanHaarScaling

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.CubicBeta.JointStripIntegrability
section







namespace DedekindZetaZeroFree.KPRamifiedBetaConductorSeries

open scoped Classical

open scoped ValuativeRel Topology
open MeasureTheory ValuativeRel

theorem character_norm_on_units
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (u : (𝒪[K])ˣ) :
    ‖(χ (Units.map (𝒪[K]).subtype.toMonoidHom u) : ℂ)‖ = 1 := by
  rw [hχ]
  exact Complex.norm_eq_one_of_mem_rootsOfUnity (ξ u).property

theorem character_norm_uniformizer_unit
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (π : Kˣ) (b : ℂˣ) (hb : χ π = b) (j : ℤ) (u : (𝒪[K])ˣ) :
    ‖(χ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) : ℂ)‖ =
      ‖(b : ℂ)‖ ^ j := by
  rw [map_mul, map_zpow, hb, Units.val_mul, Units.val_zpow_eq_zpow_val,
    norm_mul, character_norm_on_units K ξ χ hχ u, mul_one, norm_zpow]

open scoped WithZeroTopology in

theorem normalizedAbs_continuousAt_ne_zero
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) (hx : x ≠ 0) :
    ContinuousAt (fun y : K => if y = 0 then (0 : ℝ) else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K y))) x := by
  have hv : ValuativeRel.valuation K x ≠ 0 :=
    (Valuation.ne_zero_iff (ValuativeRel.valuation K)).mpr hx
  have he : ∀ᶠ y in 𝓝 x, ValuativeRel.valuation K y = ValuativeRel.valuation K x :=
    (WithZeroTopology.tendsto_of_ne_zero hv).mp
      (IsValuativeTopology.continuous_valuation.continuousAt :
        ContinuousAt (ValuativeRel.valuation K) x)
  apply (continuousAt_const (y := (CubicUnitCharacters.residueCard K : ℝ) ^
    WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (ValuativeRel.valuation K x)))).congr
  filter_upwards [he] with y hy
  have hy0 : y ≠ 0 := by
    intro hy0
    have := hy
    simp [hy0] at this
    exact hv this.symm
  simp only [if_neg hx, if_neg hy0, hy]

theorem normalizedAbs_measurable
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] :
    Measurable (fun y : K => if y = 0 then (0 : ℝ) else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K y))) := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  apply ContinuousOn.measurable_of_countable_compl (s := ({0} : Set K)ᶜ)
  · intro x hx
    exact (normalizedAbs_continuousAt_ne_zero K x (by simpa using hx)).continuousWithinAt
  · simp

theorem multiplicative_density_measurable
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] :
    Measurable (fun y : K => ENNReal.ofReal ((if y = 0 then (0 : ℝ) else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K y)))⁻¹)) := by
  exact (normalizedAbs_measurable K).inv.ennreal_ofReal

theorem character_norm_on_valuation_shell
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (π : Kˣ) (b : ℂˣ) (hb : χ π = b) (j : ℤ) (x : Kˣ)
    (hx : valuation K (x : K) = valuation K ((π ^ j : Kˣ) : K)) :
    ‖(χ x : ℂ)‖ = ‖(b : ℂ)‖ ^ j := by
  let y : Kˣ := x / π ^ j
  have hy : valuation K (y : K) = 1 := by
    dsimp [y]
    rw [Units.val_div_eq_div_val, map_div₀, hx]
    exact div_self ((Valuation.ne_zero_iff (valuation K)).mpr (Units.ne_zero _))
  let z : 𝒪[K] := ⟨(y : K), by simpa [Valuation.mem_integer_iff, hy]⟩
  have hz : IsUnit z := by
    apply (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mpr
    exact hy
  obtain ⟨u, hu⟩ := hz
  have heu : Units.map (𝒪[K]).subtype.toMonoidHom u = y := by
    apply Units.ext
    exact congrArg (fun a : 𝒪[K] => (a : K)) hu
  have he : x = π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u := by
    rw [heu]
    dsimp [y]
    rw [mul_comm, div_mul_cancel]
  rw [he]
  exact character_norm_uniformizer_unit K ξ χ hχ π b hb j u

theorem integrand_continuousOn
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K x))
    ContinuousOn (fun x : K ↦ if hx : x = 0 then (0 : ℂ) else
      (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s))
      ({0, 1} : Set K)ᶜ := by
  dsimp only
  let A : K → ℝ := fun x ↦ if x = 0 then 0 else
    (CubicUnitCharacters.residueCard K : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x))
  intro x hx
  have ⟨hx0, hx1⟩ : x ≠ 0 ∧ x ≠ 1 := by
    simpa only [Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] using hx
  have hχc : ContinuousOn (fun x : K ↦ if hx : x = 0 then (0 : ℂ) else
      (χ (Units.mk0 x hx) : ℂ)) ({0} : Set K)ᶜ := by
    have he : ({0} : Set K)ᶜ = {x : K | x ≠ 0} := by ext; simp
    rw [he, continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun x : {x : K // x ≠ 0} ↦
        (χ ((unitsHomeomorphNeZero (G₀ := K)).symm x) : ℂ)) :=
      Units.continuous_val.comp (χ.continuous.comp (unitsHomeomorphNeZero (G₀ := K)).symm.continuous)
    apply hc.congr
    intro a
    have ha : (a : K) ≠ 0 := a.property
    change (χ ((unitsHomeomorphNeZero (G₀ := K)).symm a) : ℂ) =
      if h : (a : K) = 0 then 0 else (χ (Units.mk0 (a : K) h) : ℂ)
    rw [dif_neg ha]
    apply congrArg (fun t : Kˣ => ((χ t : ℂˣ) : ℂ))
    apply Units.ext
    exact congrArg Subtype.val ((unitsHomeomorphNeZero (G₀ := K)).apply_symm_apply a)
  have hAc : ContinuousAt A (1 - x) :=
    normalizedAbs_continuousAt_ne_zero K (1 - x) (sub_ne_zero.mpr hx1.symm)
  have hApos : 0 < A (1 - x) := by
    dsimp [A]
    rw [if_neg (sub_ne_zero.mpr hx1.symm)]
    apply zpow_pos
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K])).trans_le' (by decide)
  have hc : ContinuousWithinAt (fun y : K => (A (1-y) : ℂ) ^ (-s)) ({0, 1} : Set K)ᶜ x := by
    apply ((Complex.continuous_ofReal.continuousAt.comp
      (hAc.comp (continuousAt_const.sub continuousAt_id))).cpow continuousAt_const ?_).continuousWithinAt
    exact Complex.ofReal_mem_slitPlane.mpr hApos
  have hh := (hχc x (by simpa using hx0)).mono (show ({0, 1} : Set K)ᶜ ⊆ {0}ᶜ by
    simp only [Set.subset_def, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]; tauto) |>.mul hc
  have heq : (fun y : K => (if hy : y = 0 then (0 : ℂ) else
      (χ (Units.mk0 y hy) : ℂ)) * (A (1-y) : ℂ)^(-s)) =
      (fun y : K => if hy : y = 0 then (0 : ℂ) else
        (χ (Units.mk0 y hy) : ℂ) * (A (1-y) : ℂ)^(-s)) := by
    funext y
    by_cases hy : y = 0 <;> simp [hy]
  change ContinuousWithinAt (fun y : K => if hy : y = 0 then (0 : ℂ) else
        (χ (Units.mk0 y hy) : ℂ) * (A (1-y) : ℂ)^(-s)) ({0, 1} : Set K)ᶜ x
  rw [← heq]
  exact hh

theorem normalizedAbs_pos
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) (hx : x ≠ 0) :
    0 < (if x = 0 then (0 : ℝ) else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x))) := by
  rw [if_neg hx]
  apply zpow_pos
  exact_mod_cast (Finite.one_lt_card (α := 𝓀[K])).trans_le' (by decide)

theorem integrand_measurable
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K x))
    Measurable (fun x : K ↦ if hx : x = 0 then (0 : ℂ) else
      (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s)) := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  apply ContinuousOn.measurable_of_countable_compl (s := ({0, 1} : Set K)ᶜ)
  · exact integrand_continuousOn K χ s
  · simp

theorem integrableOn_shell_union_of_bounds
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : AEStronglyMeasurable f μ)
    (shell : ℕ → Set X) (hm : ∀ j, MeasurableSet (shell j))
    (hfinite : ∀ j, μ (shell j) ≠ ⊤)
    (bound : ℕ → ℝ) (hbound : ∀ j, 0 ≤ bound j)
    (hdom : ∀ j, ∀ x ∈ shell j, ‖f x‖ ≤ bound j)
    (hsum : Summable (fun j => μ.real (shell j) * bound j)) :
    IntegrableOn f (⋃ j, shell j) μ := by
  have hi : ∀ j, IntegrableOn f (shell j) μ := by
    intro j
    apply (integrableOn_const (hfinite j) (C := bound j)).mono'
      (hf.restrict)
    exact (ae_restrict_mem (hm j)).mono (fun x hx => hdom j x hx)
  apply integrableOn_iUnion_of_summable_integral_norm hi
  apply Summable.of_nonneg_of_le (fun j => integral_nonneg (fun x => norm_nonneg _))
    (fun j => ?_) hsum
  calc
    (∫ x in shell j, ‖f x‖ ∂μ) ≤ ∫ _ in shell j, bound j ∂μ :=
      integral_mono_ae (hi j).norm (integrableOn_const (hfinite j))
        ((ae_restrict_mem (hm j)).mono (fun x hx => hdom j x hx))
    _ = μ.real (shell j) * bound j := by simp

theorem uniformizer_value_exponent
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (uniformizer K) =
      WithZero.exp (-1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  change e (uniformizer K) = _
  apply le_antisymm
  · have hlt : e (uniformizer K) < 1 := by
      simpa using e.strictMono (uniformizer_lt_one (R := K))
    have hlog : WithZero.log (e (uniformizer K)) < (0 : ℤ) :=
      (WithZero.log_lt_iff_lt_exp (by simp [e, uniformizer_ne_zero])).mpr
        (by simpa using hlt)
    apply WithZero.le_exp_of_log_le
    omega
  · have hsmall : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlt : e.symm (WithZero.exp (-1 : ℤ)) < 1 := by
      simpa using e.symm.strictMono hsmall
    have hle := le_uniformizer_iff.mpr hlt
    simpa using e.strictMono.monotone hle

theorem character_norm_on_log_shell
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (b : ℂˣ) (hb : χ π = b) (x : Kˣ) (k : ℤ)
    (hx : WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (x : K))) = k) :
    ‖(χ x : ℂ)‖ = ‖(b : ℂ)‖ ^ (-k) := by
  apply character_norm_on_valuation_shell K ξ χ hχ π b hb (-k) x
  apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hπ]
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (x : K)) =
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (uniformizer K)) ^ (-k)
  rw [uniformizer_value_exponent]
  rw [← WithZero.exp_log (show IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
    (valuation K (x : K)) ≠ 0 by simp), hx,
    ← WithZero.exp_log (show WithZero.exp (-1 : ℤ) ^ (-k) ≠ 0 by simp),
    WithZero.log_zpow, WithZero.log_exp]
  simp

theorem character_norm_on_abs_shell
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (b : ℂˣ) (hb : χ π = b) (x : K) (hx0 : x ≠ 0) (k : ℤ)
    (hx : (if x = 0 then (0 : ℝ) else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K x))) = (CubicUnitCharacters.residueCard K : ℝ) ^ k) :
    ‖(χ (Units.mk0 x hx0) : ℂ)‖ = ‖(b : ℂ)‖ ^ (-k) := by
  apply character_norm_on_log_shell K ξ χ hχ π hπ b hb (Units.mk0 x hx0) k
  rw [if_neg hx0] at hx
  exact (zpow_right_strictMono₀ (show (1 : ℝ) < CubicUnitCharacters.residueCard K by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K])))).injective hx

theorem normalized_shell_mass_bound
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (k : ℤ) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K x))
    μ {x | A x = (CubicUnitCharacters.residueCard K : ℝ) ^ k} ≠ ⊤ ∧
      μ.real {x | A x = (CubicUnitCharacters.residueCard K : ℝ) ^ k} ≤
        (CubicUnitCharacters.residueCard K : ℝ) ^ k * μ.real (𝒪[K] : Set K) := by
  dsimp only
  let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K x))
  let q : ℝ := CubicUnitCharacters.residueCard K
  have hmass : μ {x | A x ≤ q ^ k} = ENNReal.ofReal (q ^ k) * μ (𝒪[K] : Set K) :=
    NonarchimedeanHaarScaling.closedBall_measure K μ k
  have hO : μ (𝒪[K] : Set K) ≠ ⊤ := by
    exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
  have hfinite : μ {x | A x ≤ q ^ k} ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hO
  have hsub : {x | A x = q ^ k} ⊆ {x | A x ≤ q ^ k} :=
    fun x hx => le_of_eq hx
  refine ⟨ne_top_of_le_ne_top hfinite (measure_mono hsub), ?_⟩
  calc
    μ.real {x | A x = q ^ k} ≤ μ.real {x | A x ≤ q ^ k} := measureReal_mono hsub hfinite
    _ = q ^ k * μ.real (𝒪[K] : Set K) := by
      rw [Measure.real, hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
      · rfl
      · have hq : 1 < q := by
          dsimp [q, CubicUnitCharacters.residueCard]
          exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
        exact (zpow_pos (lt_trans zero_lt_one hq) k).le

theorem weighted_integrand_norm
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (χ : Kˣ →ₜ* ℂˣ)
    (s : ℂ) (hs : 0 < s.re) (x : K) (hx : x ≠ 0) :
    let A : K → ℝ := fun y ↦ if y = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K y))
    let I : K → ℂ := fun y ↦ if hy : y = 0 then 0 else
      (χ (Units.mk0 y hy) : ℂ) * (A (1-y) : ℂ) ^ (-s)
    ‖(A x)⁻¹ • I x‖ =
      (A x)⁻¹ * ‖(χ (Units.mk0 x hx) : ℂ)‖ * (A (1-x)).rpow (-s.re) := by
  dsimp only
  let A : K → ℝ := fun y ↦ if y = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (valuation K y))
  have hA : ∀ y, 0 ≤ A y := by
    intro y
    dsimp [A]
    split_ifs
    · exact le_rfl
    · exact (zpow_pos (show (0 : ℝ) < CubicUnitCharacters.residueCard K by
        exact_mod_cast (Finite.one_lt_card (α := 𝓀[K])).trans_le' (by decide)) _).le
  change ‖(A x)⁻¹ • (if hy : x = 0 then 0 else
    (χ (Units.mk0 x hy) : ℂ) * (A (1-x) : ℂ)^(-s))‖ = _
  rw [dif_neg hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hA x)),
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_nonneg (hA (1-x))
      (show (-s).re ≠ 0 by simp; linarith)]
  simp only [Complex.neg_re]
  exact (mul_assoc _ _ _).symm

theorem multiplicative_shell_mass_le
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (k : ℤ) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x))
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))
    ν {x | A x = (CubicUnitCharacters.residueCard K : ℝ) ^ k} ≤
      μ ((ValuativeRel.valuation K).integer : Set K) := by
  dsimp only
  let A : K → ℝ := fun x ↦ if x = 0 then 0 else
    (CubicUnitCharacters.residueCard K : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (ValuativeRel.valuation K x))
  let r : ℝ := (CubicUnitCharacters.residueCard K : ℝ) ^ k
  have hr : 0 < r := by
    apply zpow_pos
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K])).trans_le' (by decide)
  have hA : Measurable A := normalizedAbs_measurable K
  have hs : MeasurableSet {x | A x = r} := hA (measurableSet_singleton r)
  change (μ.withDensity (fun x => ENNReal.ofReal ((A x)⁻¹))) {x | A x = r} ≤ _
  rw [withDensity_apply _ hs]
  have heq : (∫⁻ x in {x | A x = r}, ENNReal.ofReal ((A x)⁻¹) ∂μ) =
      ENNReal.ofReal r⁻¹ * μ {x | A x = r} := by
    calc
      _ = ∫⁻ x in {x | A x = r}, ENNReal.ofReal r⁻¹ ∂μ := by
        apply setLIntegral_congr_fun hs
        intro x hx
        dsimp only
        rw [show A x = r from hx]
      _ = _ := by simp
  rw [heq]
  have hm : μ {x | A x = r} ≤ ENNReal.ofReal r * μ ((ValuativeRel.valuation K).integer : Set K) := by
    calc
      _ ≤ μ {x | A x ≤ r} := measure_mono (by intro x hx; exact hx.le)
      _ = _ := NonarchimedeanHaarScaling.closedBall_measure K μ k
  calc
    _ ≤ ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r * μ ((ValuativeRel.valuation K).integer : Set K)) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hr,
        ENNReal.inv_mul_cancel (by exact (ENNReal.ofReal_pos.mpr hr).ne') ENNReal.ofReal_ne_top, one_mul]

private theorem abs_lt_valuation
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x y : K} (hy : y ≠ 0) :
    KPCubicHaar.abs K x < KPCubicHaar.abs K y ↔ valuation K x < valuation K y := by
  have hq : (1 : ℝ) < CubicUnitCharacters.residueCard K := by
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
  by_cases hx : x = 0
  · subst x
    apply iff_of_true
    · change (if (0 : K) = 0 then (0 : ℝ) else _) <
        (if y = 0 then (0 : ℝ) else (CubicUnitCharacters.residueCard K : ℝ) ^ _)
      rw [if_pos rfl]
      exact normalizedAbs_pos K y hy
    · exact ((Valuation.ne_zero_iff _).mpr hy).bot_lt
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (valuation K x) ≠ 0 := by simp [e, hx]
  have hey : e (valuation K y) ≠ 0 := by simp [e, hy]
  change (if x = 0 then (0 : ℝ) else _ ^ WithZero.log (e (valuation K x))) <
    (if y = 0 then (0 : ℝ) else _ ^ WithZero.log (e (valuation K y))) ↔ _
  rw [if_neg hx, if_neg hy]
  change (CubicUnitCharacters.residueCard K : ℝ) ^ _ <
    (CubicUnitCharacters.residueCard K : ℝ) ^ _ ↔ _
  rw [zpow_lt_zpow_iff_right₀ hq]
  rw [← e.toOrderIso.lt_iff_lt]
  change WithZero.log (e (valuation K x)) < WithZero.log (e (valuation K y)) ↔
    e (valuation K x) < e (valuation K y)
  conv_rhs => rw [← WithZero.exp_log hex, ← WithZero.exp_log hey]
  exact WithZero.exp_lt_exp.symm

private theorem abs_eq_of_val_eq
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {x y : K}
    (h : valuation K x = valuation K y) : KPCubicHaar.abs K x = KPCubicHaar.abs K y := by
  have he : x = 0 ↔ y = 0 := by
    rw [← (Valuation.zero_iff (valuation K)), ← (Valuation.zero_iff (valuation K)), h]
  simp only [KPCubicHaar.abs, he, h]

private theorem shell_geometric_integrable
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : AEStronglyMeasurable f μ)
    (S : ℕ → Set X) (hm : ∀ j, MeasurableSet (S j))
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (M t : ℝ) (hM : 0 ≤ M)
    (ht : 0 ≤ t) (ht1 : t < 1)
    (hmass : ∀ j, μ (S j) ≠ ⊤ ∧ μ.real (S j) ≤ r j * M)
    (hbound : ∀ j, ∀ x ∈ S j, ‖f x‖ ≤ t ^ j / r j) :
    IntegrableOn f (⋃ j, S j) μ := by
  apply integrableOn_shell_union_of_bounds μ f hf S hm (fun j => (hmass j).1)
    (fun j => t ^ j / r j) (fun j => div_nonneg (pow_nonneg ht _) (hr j).le) hbound
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (measureReal_nonneg)
      (div_nonneg (pow_nonneg ht _) (hr j).le))
    (fun j => ?_) ((summable_geometric_of_lt_one ht ht1).mul_left M)
  calc
    μ.real (S j) * (t ^ j / r j) ≤ (r j * M) * (t ^ j / r j) := by
      exact mul_le_mul_of_nonneg_right (hmass j).2
        (div_nonneg (pow_nonneg ht _) (hr j).le)
    _ = M * t ^ j := by field_simp [(hr j).ne']

theorem integrable_in_joint_strip
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (π : Kˣ) (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K)
    (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (b : ℂˣ) (hb : χ π = b)
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hbs : (CubicUnitCharacters.residueCard K : ℝ).rpow (-s.re) < ‖(b : ℂ)‖)
    (hb1 : ‖(b : ℂ)‖ < 1) :
    let A : K → ℝ := fun x ↦ if x = 0 then 0 else
      (CubicUnitCharacters.residueCard K : ℝ) ^
        WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
          (ValuativeRel.valuation K x))
    let I : K → ℂ := fun x ↦ if hx : x = 0 then 0 else
      (χ (Units.mk0 x hx) : ℂ) * (A (1 - x) : ℂ) ^ (-s)
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal ((A x)⁻¹))
    Integrable I ν := by
  dsimp only
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let A : K → ℝ := KPCubicHaar.abs K
  let I : K → ℂ := fun x => if hx : x = 0 then 0 else
    (χ (Units.mk0 x hx) : ℂ) * (A (1-x) : ℂ) ^ (-s)
  let W : K → ℂ := fun x => (A x)⁻¹ • I x
  let q : ℝ := CubicUnitCharacters.residueCard K
  let B : ℝ := ‖(b : ℂ)‖
  let M : ℝ := μ.real (𝒪[K] : Set K)
  have hq : 1 < q := by
    dsimp [q, CubicUnitCharacters.residueCard]
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hB : 0 < B := norm_pos_iff.mpr (Units.ne_zero b)
  have hA : Measurable A := normalizedAbs_measurable K
  have hA0 : A 0 = 0 := by simp [A, KPCubicHaar.abs]
  have hA1 : A 1 = 1 := by simp [A, KPCubicHaar.abs]
  have hAp : ∀ x, 0 ≤ A x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hA0]
    · exact (normalizedAbs_pos K x hx).le
  have hW : AEStronglyMeasurable W μ :=
    (hA.inv.smul (integrand_measurable K χ s)).aestronglyMeasurable
  have hnorm (x : K) (hx : x ≠ 0) :
      ‖W x‖ = (A x)⁻¹ * ‖(χ (Units.mk0 x hx) : ℂ)‖ * (A (1-x)).rpow (-s.re) :=
    weighted_integrand_norm K χ s hs0 x hx
  have hchar (x : K) (hx : x ≠ 0) (k : ℤ) (hk : A x = q ^ k) :
      ‖(χ (Units.mk0 x hx) : ℂ)‖ = B ^ (-k) :=
    character_norm_on_abs_shell K ξ χ hχ π hπ b hb x hx k hk
  let S₀ : ℕ → Set K := fun n => {x | A x = q ^ (-(n : ℤ)) ∧ A (1-x) = 1}
  let Sinf : ℕ → Set K := fun n => {x | A x = q ^ (n : ℤ) ∧ A (1-x) = A x}
  let S₁ : ℕ → Set K := fun n => {x | A (1-x) = q ^ (-(n : ℤ)) ∧ A x = 1}
  have hm₀ (n) : MeasurableSet (S₀ n) :=
    (hA (measurableSet_singleton _)).inter
      ((hA.comp ((continuous_const.sub continuous_id).measurable)) (measurableSet_singleton _))
  have hmInf (n) : MeasurableSet (Sinf n) :=
    (hA (measurableSet_singleton _)).inter
      (measurableSet_eq_fun (hA.comp ((continuous_const.sub continuous_id).measurable)) hA)
  have hm₁ (n) : MeasurableSet (S₁ n) :=
    ((hA.comp ((continuous_const.sub continuous_id).measurable)) (measurableSet_singleton _)).inter
      (hA (measurableSet_singleton _))
  have mass (k : ℤ) (S : Set K) (hS : S ⊆ {x | A x = q ^ k}) :
      μ S ≠ ⊤ ∧ μ.real S ≤ q ^ k * M := by
    obtain ⟨hf, hb⟩ := normalized_shell_mass_bound K μ k
    exact ⟨ne_top_of_le_ne_top hf (measure_mono hS),
      (measureReal_mono hS hf).trans hb⟩
  have mass₁ (n : ℕ) : μ (S₁ n) ≠ ⊤ ∧ μ.real (S₁ n) ≤ q ^ (-(n : ℤ)) * M := by
    let T : Set K := {x | A x = q ^ (-(n : ℤ))}
    have hT : MeasurableSet T := hA (measurableSet_singleton _)
    have he : μ ((fun x : K => x-1) ⁻¹' T) = μ T :=
      by simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right μ (-1)).measure_preimage hT.nullMeasurableSet
    have hsub : S₁ n ⊆ (fun x : K => x-1) ⁻¹' T := by
      intro x hx
      change A (x-1) = _
      rw [show A (x-1) = A (1-x) from abs_eq_of_val_eq K ((valuation K).map_sub_swap x 1)]
      exact hx.1
    obtain ⟨hf, hb⟩ := normalized_shell_mass_bound K μ (-(n : ℤ))
    have hfinite : μ ((fun x : K => x-1) ⁻¹' T) ≠ ⊤ := by rw [he]; exact hf
    refine ⟨ne_top_of_le_ne_top hfinite (measure_mono hsub), ?_⟩
    apply (measureReal_mono hsub hfinite).trans
    change (μ ((fun x : K => x-1) ⁻¹' T)).toReal ≤ _
    rw [he]
    exact hb
  have hi₀ : IntegrableOn W (⋃ n, S₀ n) μ := by
    apply shell_geometric_integrable μ W hW S₀ hm₀
      (fun n => q ^ (-(n : ℤ))) (fun n => zpow_pos hq0 _) M B
      measureReal_nonneg hB.le hb1
      (fun n => mass _ _ (fun x hx => hx.1))
    intro n x hx
    have hx0 : x ≠ 0 := by intro he; have hz := hx.1; rw [he, hA0] at hz; exact (zpow_ne_zero _ hq0.ne') hz.symm
    rw [hnorm x hx0, hchar x hx0 _ hx.1, hx.1, hx.2]
    simp only [neg_neg, zpow_natCast, Real.one_rpow, mul_one]
    exact le_of_eq (by simp [div_eq_mul_inv, mul_comm])
  have hiInf : IntegrableOn W (⋃ n, Sinf n) μ := by
    apply shell_geometric_integrable μ W hW Sinf hmInf
      (fun n => q ^ (n : ℤ)) (fun n => zpow_pos hq0 _) M (q.rpow (-s.re) / B)
      measureReal_nonneg (div_nonneg (Real.rpow_nonneg hq0.le _) hB.le)
      ((div_lt_one hB).mpr hbs)
      (fun n => mass _ _ (fun x hx => hx.1))
    intro n x hx
    have hx0 : x ≠ 0 := by intro he; have hz := hx.1; rw [he, hA0] at hz; exact (zpow_ne_zero _ hq0.ne') hz.symm
    rw [hnorm x hx0, hchar x hx0 _ hx.1, hx.2, hx.1]
    have hr : (q ^ (n : ℤ)).rpow (-s.re) = (q.rpow (-s.re)) ^ (n : ℤ) :=
      (Real.rpow_zpow_comm hq0.le (-s.re) (n : ℤ)).symm
    rw [hr, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, div_pow]
    exact le_of_eq (by simp only [div_eq_mul_inv]; ring)
  have hi₁ : IntegrableOn W (⋃ n, S₁ n) μ := by
    apply shell_geometric_integrable μ W hW S₁ hm₁
      (fun n => q ^ (-(n : ℤ))) (fun n => zpow_pos hq0 _) M (q.rpow (s.re-1))
      measureReal_nonneg (Real.rpow_nonneg hq0.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)) mass₁
    intro n x hx
    have hx0 : x ≠ 0 := by intro he; simpa [he, hA0] using hx.2
    have hc : ‖(χ (Units.mk0 x hx0) : ℂ)‖ = 1 := by
      simpa using hchar x hx0 0 (by simpa using hx.2)
    rw [hnorm x hx0, hc, hx.2, hx.1]
    simp only [inv_one, one_mul]
    have hr : (q ^ (-(n : ℤ))).rpow (-s.re) = (q.rpow (-s.re)) ^ (-(n : ℤ)) :=
      (Real.rpow_zpow_comm hq0.le (-s.re) (-(n : ℤ))).symm
    rw [hr, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have he : q.rpow (s.re - 1) / q⁻¹ = (q.rpow (-s.re))⁻¹ := by
      have hn : q.rpow (-s.re) = (q.rpow s.re)⁻¹ := Real.rpow_neg hq0.le s.re
      have hs : q.rpow (s.re-1) = q.rpow s.re / q := Real.rpow_sub_one hq0.ne' s.re
      rw [hn, hs, inv_inv]
      field_simp
    rw [← inv_pow q, ← div_pow, he, inv_pow]
  have hi : IntegrableOn W ((⋃ n, S₀ n) ∪ (⋃ n, Sinf n) ∪ (⋃ n, S₁ n)) μ :=
    (integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨hi₀, hiInf⟩, hi₁⟩)
  have hcover : ∀ x, x ≠ 0 → x ≠ 1 →
      x ∈ ((⋃ n, S₀ n) ∪ (⋃ n, Sinf n) ∪ (⋃ n, S₁ n)) := by
    intro x hx0 hx1
    have hex (y : K) (hy : y ≠ 0) : ∃ k : ℤ, A y = q ^ k := by
      exact ⟨WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
        (valuation K y)), by change (if y = 0 then (0 : ℝ) else _) = _; rw [if_neg hy]; rfl⟩
    have low (y : K) (hy : y ≠ 0) (hyl : A y ≤ 1) :
        ∃ n : ℕ, A y = q ^ (-(n : ℤ)) := by
      obtain ⟨k, hk⟩ := hex y hy
      have hk0 : k ≤ 0 := by
        apply (zpow_right_strictMono₀ hq).le_iff_le.mp
        simpa only [zpow_zero] using hk.symm ▸ hyl
      refine ⟨(-k).toNat, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
      exact hk
    rcases lt_trichotomy (A x) 1 with hlt | heq | hgt
    · have hv : valuation K x < valuation K 1 :=
        (abs_lt_valuation K one_ne_zero).mp (by change A x < A 1; rw [hA1]; exact hlt)
      have hother : A (1-x) = 1 := by
        rw [show A (1-x) = A 1 from
          abs_eq_of_val_eq K ((valuation K).map_sub_eq_of_lt_left hv), hA1]
      obtain ⟨n, hn⟩ := low x hx0 hlt.le
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨n, ⟨hn, hother⟩⟩))
    · have hother : A (1-x) ≤ 1 := by
        by_contra hn
        have hv : valuation K 1 < valuation K (1-x) :=
          (abs_lt_valuation K (sub_ne_zero.mpr hx1.symm)).mp
            (by change A 1 < A (1-x); rw [hA1]; exact lt_of_not_ge hn)
        have he : A (1-(1-x)) = A (1-x) :=
          abs_eq_of_val_eq K ((valuation K).map_sub_eq_of_lt_right hv)
        have he' : A (1-x) = 1 := by simpa only [sub_sub_cancel, heq] using he.symm
        exact hn he'.le
      obtain ⟨n, hn⟩ := low (1-x) (sub_ne_zero.mpr hx1.symm) hother
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨hn, heq⟩⟩)
    · have hv : valuation K 1 < valuation K x :=
        (abs_lt_valuation K hx0).mp (by change A 1 < A x; rw [hA1]; exact hgt)
      have hother : A (1-x) = A x :=
        abs_eq_of_val_eq K ((valuation K).map_sub_eq_of_lt_right hv)
      obtain ⟨k, hk⟩ := hex x hx0
      have hk0 : 0 ≤ k := by
        apply (zpow_right_strictMono₀ hq).le_iff_le.mp
        simpa only [zpow_zero] using hk ▸ hgt.le
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k.toNat, ?_⟩))
      exact ⟨by rw [Int.toNat_of_nonneg hk0]; exact hk, hother⟩
  have hWI : Integrable W μ := hi.integrable_of_forall_notMem_eq_zero (by
    intro x hx
    by_cases hx0 : x = 0
    · simp [W, I, hx0]
    by_cases hx1 : x = 1
    · subst x
      have hsne : s ≠ 0 := by intro he; simp [he] at hs0
      simp [W, I, A, KPCubicHaar.abs, Complex.zero_cpow (neg_ne_zero.mpr hsne), hsne]
    · exact False.elim (hx (hcover x hx0 hx1)))
  apply (integrable_withDensity_iff_integrable_smul' (multiplicative_density_measurable K)
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))).mpr
  convert hWI using 1
  funext x
  change (ENNReal.ofReal ((A x)⁻¹)).toReal • I x = (A x)⁻¹ • I x
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hAp x))]

end DedekindZetaZeroFree.KPRamifiedBetaConductorSeries

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.CubicCharacterExpansion
section







section

namespace DedekindZetaZeroFree.KPCubicFamilyResolution

open scoped ValuativeRel
open ValuativeRel

 noncomputable def exponent (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Kˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (-WithZero.log
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x)))
  map_one' := by simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [Units.val_mul, map_mul]
    rw [WithZero.log_mul (by simp) (by simp)]
    simp [add_comm]

private lemma exponent_eq_one_iff (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    exponent K x = 1 ↔ valuation K (x : K) = 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  change Multiplicative.ofAdd (-WithZero.log (e (valuation K (x : K)))) = 1 ↔ _
  constructor
  · intro h
    have hlog : WithZero.log (e (valuation K (x : K))) = 0 := by
      have := congrArg Multiplicative.toAdd h
      simpa using this
    have he : e (valuation K (x : K)) = 1 := by
      rw [← WithZero.exp_log (show e (valuation K (x : K)) ≠ 0 by simp [e]), hlog]
      exact WithZero.exp_zero
    exact e.injective (by simpa using he)
  · intro h
    simp [h]

private lemma exponent_uniformizer (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (π : Kˣ)
    (hπ : valuation K (π : K) = uniformizer K) :
    exponent K π = Multiplicative.ofAdd 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have he : e (uniformizer K) = WithZero.exp (-1) := by
    apply le_antisymm
    · have hlt : e (uniformizer K) < 1 := by
        simpa using e.strictMono (uniformizer_lt_one (R := K))
      have hlog : WithZero.log (e (uniformizer K)) < (0 : ℤ) :=
        (WithZero.log_lt_iff_lt_exp (by simp [e, uniformizer_ne_zero])).mpr
          (by simpa using hlt)
      apply WithZero.le_exp_of_log_le
      omega
    · have hsmall : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      have hlt : e.symm (WithZero.exp (-1 : ℤ)) < 1 := by
        simpa using e.symm.strictMono hsmall
      have hle := le_uniformizer_iff.mpr hlt
      simpa using e.strictMono.monotone hle
  change Multiplicative.ofAdd (-WithZero.log (e (valuation K (π : K)))) = _
  rw [hπ, he, WithZero.log_exp]
  rfl

 noncomputable def coordinateMap (K : Type*) [Field K] [ValuativeRel K]
    (π : Kˣ) : Multiplicative ℤ × (𝒪[K])ˣ →* Kˣ where
  toFun p := π ^ p.1.toAdd * Units.map (𝒪[K]).subtype.toMonoidHom p.2
  map_one' := by simp
  map_mul' p q := by
    dsimp
    rw [zpow_add, map_mul]
    ac_rfl

private lemma coordinateMap_bijective (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (π : Kˣ)
    (hπ : valuation K (π : K) = uniformizer K) :
    Function.Bijective (coordinateMap K π) := by
  let m := Units.map (𝒪[K]).subtype.toMonoidHom
  have hm (u : (𝒪[K])ˣ) : exponent K (m u) = 1 := by
    apply (exponent_eq_one_iff K _).mpr
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mp u.isUnit
  have hν (p : Multiplicative ℤ × (𝒪[K])ˣ) :
      exponent K (coordinateMap K π p) = p.1 := by
    change exponent K (π ^ p.1.toAdd * m p.2) = _
    rw [map_mul, map_zpow, exponent_uniformizer K π hπ, hm, mul_one]
    apply Multiplicative.toAdd.injective
    change p.1.toAdd * 1 = p.1.toAdd
    simp
  constructor
  · intro p q hpq
    have h1 : p.1 = q.1 := by simpa only [hν] using congrArg (exponent K) hpq
    apply Prod.ext h1
    have hu : m p.2 = m q.2 := by
      apply mul_left_cancel (a := π ^ p.1.toAdd)
      simpa only [coordinateMap, MonoidHom.coe_mk, OneHom.coe_mk, h1] using hpq
    apply Units.ext
    apply Subtype.ext
    exact congrArg Units.val hu
  · intro x
    let n := exponent K x
    let y := π ^ (-n.toAdd) * x
    have hy : exponent K y = 1 := by
      dsimp [y]
      rw [map_mul, map_zpow, exponent_uniformizer K π hπ]
      change Multiplicative.ofAdd (-n.toAdd * 1 + n.toAdd) = 1
      simp
    have hv := (exponent_eq_one_iff K y).mp hy
    let a : 𝒪[K] := ⟨(y : K), hv.le⟩
    have ha : IsUnit a := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation K))).mpr hv
    obtain ⟨u, hu⟩ := ha
    have hum : m u = y := by
      apply Units.ext
      exact congrArg Subtype.val hu
    refine ⟨(n, u), ?_⟩
    change π ^ n.toAdd * m u = x
    rw [hum]
    dsimp [y]
    rw [← mul_assoc, ← zpow_add]
    simp

private lemma cube_coordinate_iff (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (π : Kˣ)
    (hπ : valuation K (π : K) = uniformizer K) (j : ℤ) (u : (𝒪[K])ˣ) :
    π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u ∈
      (powMonoidHom (α := Kˣ) 3).range ↔
      (3 : ℤ) ∣ j ∧ u ∈ KPCubicUnitIndices.cubeUnits K := by
  let f := coordinateMap K π
  have hf := coordinateMap_bijective K π hπ
  change f (Multiplicative.ofAdd j, u) ∈ (powMonoidHom (α := Kˣ) 3).range ↔ _
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨p, rfl⟩ := hf.2 y
    have hp : p ^ 3 = (Multiplicative.ofAdd j, u) :=
      hf.1 ((map_pow f p 3).trans hy)
    have hj := congrArg (fun q : Multiplicative ℤ × (𝒪[K])ˣ => q.1.toAdd) hp
    have hu := congrArg Prod.snd hp
    refine ⟨?_, p.2, hu⟩
    change (3 : ℤ) ∣ j
    change 3 * p.1.toAdd = j at hj
    rw [← hj]
    exact dvd_mul_right _ _
  · rintro ⟨⟨n, hn⟩, w, hw⟩
    refine ⟨f (Multiplicative.ofAdd n, w), ?_⟩
    change f (Multiplicative.ofAdd n, w) ^ 3 = _
    rw [← map_pow]
    apply congrArg f
    apply Prod.ext
    · apply Multiplicative.toAdd.injective
      exact hn.symm
    · exact hw

open scoped Classical in

theorem cubic_family_resolution
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (t z : ℂˣ) (hz : z ^ 3 = t) (Ω : Kˣ → ℂ)
    (hΩ : ∀ (j : ℤ) (u : (𝒪[K])ˣ),
      Ω (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) = ((t ^ j : ℂˣ) : ℂ))
    (χ : CubicUnitCharacters.Character K → CubicCharacters.Mu3 → (Kˣ →ₜ* ℂˣ))
    (hχ : ∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3)
      (j : ℤ) (u : (𝒪[K])ˣ),
      χ ξ ζ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) =
        ((ζ : ℂˣ) * z) ^ j * (ξ u : ℂˣ))
    (hsum : ∀ (j : ℤ) (u : (𝒪[K])ˣ),
      (1 / 3 : ℂ) * (∑ᶠ ξ : CubicUnitCharacters.Character K,
        ∑ᶠ ζ : CubicCharacters.Mu3,
          (χ ξ ζ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) : ℂ)) =
        if (3 : ℤ) ∣ j ∧ u ∈ KPCubicUnitIndices.cubeUnits K then
          (((powMonoidHom (α := Kˣ) 3).range.index : ℂ) / 3) * ((z ^ j : ℂˣ) : ℂ)
        else 0) :
    (∀ y : Kˣ, Ω y = (χ 1 1 (y ^ 3) : ℂ)) ∧
    (∀ v : Kˣ,
      (1 / 3 : ℂ) * (∑ᶠ ξ : CubicUnitCharacters.Character K,
        ∑ᶠ ζ : CubicCharacters.Mu3, (χ ξ ζ v : ℂ)) =
      (((powMonoidHom (α := Kˣ) 3).range.index : ℂ) / 3) *
        Set.indicator ((powMonoidHom (α := Kˣ) 3).range : Set Kˣ)
          (fun v : Kˣ => (χ 1 1 v : ℂ)) v) := by
  classical
  have hf := coordinateMap_bijective K π hπ
  have hone (j : ℤ) (u : (𝒪[K])ˣ) :
      χ 1 1 (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) = z ^ j := by
    simpa using hχ 1 1 j u
  constructor
  · intro y
    obtain ⟨⟨n, u⟩, rfl⟩ := hf.2 y
    change Ω (π ^ n.toAdd * Units.map (𝒪[K]).subtype.toMonoidHom u) = _
    rw [hΩ]
    have hc : (coordinateMap K π (n, u)) ^ 3 =
        π ^ (n.toAdd * 3) * Units.map (𝒪[K]).subtype.toMonoidHom (u ^ 3) := by
      simp only [coordinateMap, MonoidHom.coe_mk, OneHom.coe_mk, mul_pow, map_pow]
      rw [← zpow_natCast, ← zpow_mul]
      rfl
    rw [hc, hone]
    congr 1
    rw [← hz, ← zpow_natCast, ← zpow_mul]
    congr 1
    omega
  · intro v
    obtain ⟨⟨n, u⟩, rfl⟩ := hf.2 v
    change (1 / 3 : ℂ) * (∑ᶠ ξ : CubicUnitCharacters.Character K,
      ∑ᶠ ζ : CubicCharacters.Mu3,
        (χ ξ ζ (π ^ n.toAdd * Units.map (𝒪[K]).subtype.toMonoidHom u) : ℂ)) = _
    dsimp only [coordinateMap, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hsum]
    by_cases h : (3 : ℤ) ∣ n.toAdd ∧ u ∈ KPCubicUnitIndices.cubeUnits K
    · have hv := (cube_coordinate_iff K π hπ n.toAdd u).mpr h
      rw [if_pos h, Set.indicator_of_mem hv]
      rw [hone]
    · have hv := mt (cube_coordinate_iff K π hπ n.toAdd u).mp h
      rw [if_neg h, Set.indicator_of_notMem hv, mul_zero]

end DedekindZetaZeroFree.KPCubicFamilyResolution

end

section

namespace DedekindZetaZeroFree.KPCubicFamilyResolution

open scoped ValuativeRel
open MeasureTheory ValuativeRel

theorem integrate_cube_resolution
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (κ : 𝒪[K]) (hκ : IsPrimitiveRoot κ 3)
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (I J : Type*) [Finite I] [Finite J]
    (χ : I → J → (Kˣ →ₜ* ℂˣ)) (ψ : Kˣ →ₜ* ℂˣ)
    (Ω : Kˣ → ℂ) (hΩ : ∀ y : Kˣ, Ω y = (ψ (y ^ 3) : ℂ))
    (a : ℂ)
    (hresolution : ∀ v : Kˣ,
      a * (∑ᶠ i : I, ∑ᶠ j : J, (χ i j v : ℂ)) =
        (((powMonoidHom (α := Kˣ) 3).range.index : ℂ) / 3) *
          Set.indicator ((powMonoidHom (α := Kˣ) 3).range : Set Kˣ)
            (fun v : Kˣ => (ψ v : ℂ)) v)
    (F : Kˣ → ℂ)
    (hF : Integrable (fun y : Kˣ => Ω y * F (y ^ 3))
      (KPCubicHaar.multiplicativeHaar K dx))
    (hχF : ∀ (i : I) (j : J),
      Integrable (fun v : Kˣ => (χ i j v : ℂ) * F v)
        (KPCubicHaar.multiplicativeHaar K dx)) :
    (∫ y : Kˣ, Ω y * F (y ^ 3) ∂KPCubicHaar.multiplicativeHaar K dx) =
      a * ∑ᶠ i : I, ∑ᶠ j : J,
        ∫ v : Kˣ, (χ i j v : ℂ) * F v ∂KPCubicHaar.multiplicativeHaar K dx := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [@BorelSpace.measurable_eq K _ _ _,
      Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  let μ := KPCubicHaar.multiplicativeHaar K dx
  let H := (powMonoidHom (α := Kˣ) 3).range
  let c : ℂ := (H.index : ℂ) / 3
  haveI : H.FiniteIndex := KPCubicHaar.fieldCubes_finiteIndex K
  have hc : c ≠ 0 := div_ne_zero (by
    exact_mod_cast (Subgroup.FiniteIndex.index_ne_zero (H := H))) (by norm_num)
  simp only [finsum_eq_sum_of_fintype] at hresolution ⊢
  have hcont : Continuous (fun v : Kˣ => a * ∑ i : I, ∑ j : J, (χ i j v : ℂ)) := by
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => Units.continuous_val.comp (χ i j).continuous)
  have hH : MeasurableSet (H : Set Kˣ) := by
    have he : (H : Set Kˣ) = {v : Kˣ | a * ∑ i : I, ∑ j : J, (χ i j v : ℂ) ≠ 0} := by
      ext v
      change v ∈ H ↔ a * ∑ i : I, ∑ j : J, (χ i j v : ℂ) ≠ 0
      rw [hresolution v]
      change v ∈ H ↔ c * Set.indicator (H : Set Kˣ) (fun v => (ψ v : ℂ)) v ≠ 0
      by_cases hv : v ∈ H
      · simp [Set.indicator_of_mem hv, hv, hc, Units.ne_zero]
      · simp [Set.indicator_of_notMem hv, hv]
    rw [he]
    exact (isClosed_singleton.preimage hcont).measurableSet.compl
  let G : Kˣ → ℂ := fun v => a * ∑ i : I, ∑ j : J, (χ i j v : ℂ) * F v
  have hG : Integrable G μ := by
    exact (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hχF i j).const_mul a
  have hGeq : ∀ v, G v = c * Set.indicator (H : Set Kˣ)
      (fun v => (ψ v : ℂ) * F v) v := by
    intro v
    have hh := congrArg (fun z : ℂ => z * F v) (hresolution v)
    simpa [G, c, H, Finset.sum_mul, mul_assoc, Set.indicator_mul_left] using hh
  have hmap : Measure.map (fun y : Kˣ => y ^ 3) μ =
      ENNReal.ofReal ((H.index : ℝ) / 3) • μ.restrict (H : Set Kˣ) :=
    KPCubicHaarTransport.cube_pushforward K κ hκ dx
  have hsub : (∫ y : Kˣ, G (y ^ 3) ∂μ) = c * ∫ v : Kˣ in (H : Set Kˣ), G v ∂μ := by
    have hmeas : AEStronglyMeasurable G (Measure.map (fun y : Kˣ => y ^ 3) μ) := by
      rw [hmap]
      exact hG.aestronglyMeasurable.restrict.smul_measure _
    rw [← integral_map (continuous_pow 3).measurable.aemeasurable hmeas,
      hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, c]
  have hcomp : ∀ y : Kˣ, G (y ^ 3) = c * (Ω y * F (y ^ 3)) := by
    intro y
    rw [hGeq, Set.indicator_of_mem, hΩ y]
    exact ⟨y, rfl⟩
  have hrestrict : (∫ v : Kˣ in (H : Set Kˣ), G v ∂μ) = ∫ v : Kˣ, G v ∂μ := by
    rw [← integral_indicator hH]
    apply integral_congr_ae
    filter_upwards [] with v
    by_cases hv : v ∈ H
    · simp [hv]
    · simp [hv, hGeq v, Set.indicator_of_notMem hv]
  simp_rw [hcomp] at hsub
  rw [integral_const_mul, hrestrict] at hsub
  have hh := (mul_left_cancel₀ hc hsub)
  rw [hh, integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hχF i j))]
  congr 1
  funext i
  exact integral_finsetSum _ (fun j _ => hχF i j)

end DedekindZetaZeroFree.KPCubicFamilyResolution

end

section

namespace DedekindZetaZeroFree.KPCubicFamilyResolution

open MeasureTheory

noncomputable section

open scoped ValuativeRel
open ValuativeRel

private lemma units_borel (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] :
    BorelSpace Kˣ := by
  constructor
  unfold Units.instMeasurableSpace
  rw [‹BorelSpace K›.measurable_eq, ← borel_comap]
  rw [← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]

private theorem cube_proper (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    IsProperMap (fun x : Kˣ => x ^ 3) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  letI := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  haveI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hp : IsProperMap (fun x : K => x ^ 3) := by
    convert (Polynomial.X ^ 3 : Polynomial K).isProperMap_eval (by simp) using 1
    funext x
    simp
  have hprod : IsProperMap (fun p : K × Kᵐᵒᵖ => (p.1 ^ 3, p.2 ^ 3)) := hp.prodMap (by
    simpa only [MulOpposite.op_pow] using
      (MulOpposite.opHomeomorph.isProperMap.comp hp).comp
        MulOpposite.opHomeomorph.symm.isProperMap)
  have hcomm : (fun p : K × Kᵐᵒᵖ => (p.1 ^ 3, p.2 ^ 3)) ∘ Units.embedProduct K =
      Units.embedProduct K ∘ (fun x : Kˣ => x ^ 3) := by
    funext x; ext <;> simp [Units.embedProduct]
  apply isProperMap_of_comp_of_inj (by fun_prop) Units.continuous_embedProduct
    (by rw [← hcomm]; exact hprod.comp Units.isClosedEmbedding_embedProduct.isProperMap)
  exact Units.embedProduct_injective K

theorem compact_test_integrability
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (ψ : Kˣ →ₜ* ℂˣ) (Ω : Kˣ → ℂ)
    (hΩ : ∀ y : Kˣ, Ω y = (ψ (y ^ 3) : ℂ))
    (F : Kˣ → ℂ) (hF : IsLocallyConstant F) (hFc : HasCompactSupport F) :
    Integrable (fun y : Kˣ => Ω y * F (y ^ 3))
      (KPCubicHaar.multiplicativeHaar K dx) ∧
    (∀ χ : Kˣ →ₜ* ℂˣ, Integrable (fun v : Kˣ => (χ v : ℂ) * F v)
      (KPCubicHaar.multiplicativeHaar K dx)) := by
  classical
  letI : BorelSpace Kˣ := units_borel K
  let m := dx.real (KPCubicUnitIndices.Integers K : Set K)
  have hfinite : dx (KPCubicUnitIndices.Integers K : Set K) ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
  have hm : 0 < m :=
    ENNReal.toReal_pos
      ((ValuativeRel.valuation K).isOpen_integer.measure_ne_zero dx ⟨0, by simp⟩) hfinite
  have hvol : dx (KPCubicUnitIndices.Integers K : Set K) = ENNReal.ofReal m :=
    (ENNReal.ofReal_toReal hfinite).symm
  haveI : IsFiniteMeasureOnCompacts (KPCubicHaar.multiplicativeHaar K dx) :=
    (KPCubicHaarTransport.haar_structure_and_unit_mass K dx m hm hvol).1.toIsFiniteMeasureOnCompacts
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun v : Kˣ => (ψ v : ℂ) * F v) :=
      (Units.continuous_val.comp ψ.continuous).mul hF.continuous
    have hcs : HasCompactSupport (fun v : Kˣ => (ψ v : ℂ) * F v) := hFc.mul_left
    have hcs2 : HasCompactSupport
        ((fun v : Kˣ => (ψ v : ℂ) * F v) ∘ fun y : Kˣ => y ^ 3) := by
      rw [hasCompactSupport_def]
      refine IsCompact.of_isClosed_subset ((cube_proper K).isCompact_preimage hcs.isCompact)
        (isClosed_tsupport _) ?_
      exact tsupport_comp_subset_preimage _ (continuous_id.pow 3)
    have hint : Integrable (fun y : Kˣ => (ψ (y ^ 3) : ℂ) * F (y ^ 3))
        (KPCubicHaar.multiplicativeHaar K dx) :=
      (hcont.comp (continuous_id.pow 3)).integrable_of_hasCompactSupport hcs2
    refine hint.congr ?_
    filter_upwards with y
    simp only [Function.comp_apply, hΩ y]
  · intro χ
    exact ((Units.continuous_val.comp χ.continuous).mul hF.continuous).integrable_of_hasCompactSupport
      hFc.mul_left

end

end DedekindZetaZeroFree.KPCubicFamilyResolution

end

section

namespace DedekindZetaZeroFree.KPCubicFamilyResolution

open scoped ValuativeRel
open MeasureTheory ValuativeRel

theorem integrable_cube_pullback
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (κ : 𝒪[K]) (hκ : IsPrimitiveRoot κ 3)
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (G : Kˣ → ℂ) (hG : Integrable G (KPCubicHaar.multiplicativeHaar K dx)) :
    Integrable (fun y : Kˣ => G (y ^ 3))
      (KPCubicHaar.multiplicativeHaar K dx) := by
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [@BorelSpace.measurable_eq K _ _ _,
      Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  have hμ : KPCubicHaarTransport.haar K dx = KPCubicHaar.multiplicativeHaar K dx := rfl
  have hmap := KPCubicHaarTransport.cube_pushforward K κ hκ dx
  rw [hμ] at hmap
  have hfin : ENNReal.ofReal
      (((powMonoidHom (α := Kˣ) 3).range.index : ℝ) / 3) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 : Integrable G (ENNReal.ofReal
        (((powMonoidHom (α := Kˣ) 3).range.index : ℝ) / 3) •
      (KPCubicHaar.multiplicativeHaar K dx).restrict
        ((powMonoidHom (α := Kˣ) 3).range : Set Kˣ)) :=
    (hG.mono_measure (Measure.restrict_le_self)).smul_measure hfin
  rw [← hmap] at h1
  exact h1.comp_measurable (continuous_id.pow 3).measurable

end DedekindZetaZeroFree.KPCubicFamilyResolution

end

section

namespace DedekindZetaZeroFree
namespace KPCubicExpansion

open ValuativeRel

noncomputable def valuationExponent (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (y : Kˣ) : ℤ :=
  -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
    (valuation K (y : K)))

noncomputable def omega (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (t : ℂˣ) (y : Kˣ) : ℂ :=
  ((t ^ valuationExponent K y : ℂˣ) : ℂ)

noncomputable def betaFunction (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (s : ℂ) (v : Kˣ) : ℂ := by
  classical
  exact if v = 1 then 0 else (KPCubicHaar.abs K (1 - (v : K)) : ℂ) ^ (-s)

open scoped WithZero

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

lemma valuationExponent_mul (y z : Kˣ) :
    valuationExponent K (y * z) = valuationExponent K y + valuationExponent K z := by
  have hy : ValuativeRel.valuation K ((y : K)) ≠ 0 :=
    (Valuation.ne_zero_iff (ValuativeRel.valuation K)).mpr (Units.ne_zero y)
  have hz : ValuativeRel.valuation K ((z : K)) ≠ 0 :=
    (Valuation.ne_zero_iff (ValuativeRel.valuation K)).mpr (Units.ne_zero z)
  have hiy : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (ValuativeRel.valuation K (y : K)) ≠ 0 := fun h =>
    hy ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
      (h.trans (map_zero (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).symm))
  have hiz : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (ValuativeRel.valuation K (z : K)) ≠ 0 := fun h =>
    hz ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
      (h.trans (map_zero (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)).symm))
  simp only [valuationExponent, Units.val_mul, map_mul,
    map_mul (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)]
  rw [WithZero.log_mul hiy hiz]
  ring

lemma valueGroupWithZeroIsoInt_uniformizer :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.uniformizer K) =
      WithZero.exp (-1 : ℤ) := by
  set iso := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K with hiso
  have hu : ValuativeRel.uniformizer K ≠ 0 := ValuativeRel.uniformizer_ne_zero
  have hne : iso (ValuativeRel.uniformizer K) ≠ 0 := fun h =>
    hu (iso.injective (h.trans (map_zero iso).symm))
  have hlt : iso (ValuativeRel.uniformizer K) < 1 := by
    rw [← map_one iso]
    exact (map_lt_map_iff iso).mpr ValuativeRel.uniformizer_lt_one
  have hexp1 : WithZero.exp (-1 : ℤ) < (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by norm_num)
  have h1 : WithZero.exp (-1 : ℤ) ≤ iso (ValuativeRel.uniformizer K) := by
    have hsym : iso.symm (WithZero.exp (-1 : ℤ)) < (1 : ValuativeRel.ValueGroupWithZero K) := by
      have h := (map_lt_map_iff iso.symm).mpr hexp1
      rwa [map_one iso.symm] at h
    have hthis : iso.symm (WithZero.exp (-1 : ℤ)) ≤ ValuativeRel.uniformizer K :=
      ValuativeRel.le_uniformizer_iff.mpr hsym
    have h := (map_le_map_iff iso).mpr hthis
    rwa [OrderMonoidIso.apply_symm_apply] at h
  have h2 : iso (ValuativeRel.uniformizer K) ≤ WithZero.exp (-1 : ℤ) := by
    have hk : (iso (ValuativeRel.uniformizer K)).log < 0 := by
      refine (WithZero.exp_lt_exp (a := (iso (ValuativeRel.uniformizer K)).log)
        (b := 0)).mp ?_
      rw [WithZero.exp_log hne, WithZero.exp_zero]
      exact hlt
    rw [← WithZero.exp_log hne]
    exact WithZero.exp_le_exp.mpr (by omega)
  exact le_antisymm h2 h1

lemma valuationExponent_uniformizer (π : Kˣ)
    (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K) :
    valuationExponent K π = 1 := by
  simp only [valuationExponent, hπ, valueGroupWithZeroIsoInt_uniformizer, WithZero.log_exp]
  norm_num

lemma valuationExponent_unit (u : (𝒪[K])ˣ) :
    valuationExponent K (Units.map (𝒪[K]).subtype.toMonoidHom u) = 0 := by
  have hcoe : ((Units.map (𝒪[K]).subtype.toMonoidHom u : Kˣ) : K) = ((u : 𝒪[K]) : K) := rfl
  have hv : ValuativeRel.valuation K ((u : 𝒪[K]) : K) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation K))).mp u.isUnit
  rw [valuationExponent, hcoe, hv, map_one, WithZero.log_one, neg_zero]

lemma sum_mu3_zpow (j : ℤ) :
    (∑ᶠ ζ : CubicCharacters.Mu3, ((ζ : ℂˣ) ^ j : ℂ)) =
      if (3 : ℤ) ∣ j then 3 else 0 := by
  classical
  haveI : Fintype CubicCharacters.Mu3 := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  by_cases h : (3 : ℤ) ∣ j
  · rw [if_pos h]
    have h1 : ∀ ζ : CubicCharacters.Mu3, ((ζ : ℂˣ) ^ j : ℂ) = 1 := by
      intro ζ
      have h3 : (((ζ : ℂˣ) : ℂ)) ^ (3 : ℤ) = 1 := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
          ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2, Units.val_one]
      obtain ⟨k, hk⟩ := h
      rw [hk, zpow_mul]
      simp only [h3, one_zpow]
    rw [Finset.sum_congr rfl fun ζ _ => h1 ζ, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity 3]
    norm_num
  · rw [if_neg h]
    have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
      Complex.isPrimitiveRoot_exp 3 (by norm_num)
    let ζ₀ : CubicCharacters.Mu3 := hprim.toRootsOfUnity
    have hωj : (ζ₀ : ℂˣ) ^ j ≠ 1 := by
      intro hc
      refine h ((hprim.zpow_eq_one_iff_dvd j).mp ?_)
      have hval : (((ζ₀ : ℂˣ)) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
        simp [ζ₀, IsPrimitiveRoot.toRootsOfUnity, rootsOfUnity.mkOfPowEq, Units.val_mk0]
      rw [← hval, ← Units.val_zpow_eq_zpow_val, hc, Units.val_one]
    set S : ℂ := ∑ ζ : CubicCharacters.Mu3, ((ζ : ℂˣ) ^ j : ℂ) with hS
    have hre : (∑ ζ : CubicCharacters.Mu3, (((ζ₀ * ζ : CubicCharacters.Mu3) : ℂˣ) ^ j : ℂ)) = S :=
      Fintype.sum_equiv (Equiv.mulLeft ζ₀)
        (fun ζ : CubicCharacters.Mu3 => (((ζ₀ * ζ : CubicCharacters.Mu3) : ℂˣ) ^ j : ℂ))
        (fun ζ : CubicCharacters.Mu3 => ((ζ : ℂˣ) ^ j : ℂ)) (fun ζ => rfl)
    have hre' : (∑ ζ : CubicCharacters.Mu3, (((ζ₀ : ℂˣ) ^ j : ℂ) * ((ζ : ℂˣ) ^ j : ℂ))) = S := by
      rw [← hre]
      exact Finset.sum_congr rfl fun ζ _ => by
        simp only [Subgroup.coe_mul, mul_zpow, Units.val_mul]
    rw [← Finset.mul_sum] at hre'
    have hzero : ((((ζ₀ : ℂˣ) ^ j : ℂ) - 1) * S = 0) := by
      rw [sub_mul, one_mul, hre']; ring
    rcases mul_eq_zero.mp hzero with hc | hc
    · exact absurd (sub_eq_zero.mp hc)
        fun hh => hωj (Units.ext (by rw [Units.val_zpow_eq_zpow_val]; exact hh))
    · exact hc

section ValuationAndCharacterSum

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

lemma valuationExponent_zpow (x : Kˣ) (j : ℤ) : valuationExponent K (x^j) = j * valuationExponent K x := by
  simp [valuationExponent, Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow, mul_neg]

lemma omega_cube (t z : ℂˣ) (hz : z^3 = t) (y : Kˣ) :
    omega K t y = omega K z (y^3) := by
  unfold omega
  rw [← zpow_natCast y 3, valuationExponent_zpow, ← hz, ← zpow_natCast z 3, ← zpow_mul]

lemma omega_uniformizer_unit (t : ℂˣ) (π : Kˣ)
    (hπ : valuation K (π : K) = uniformizer K) (j : ℤ) (u : (𝒪[K])ˣ) :
    omega K t (π^j * Units.map (𝒪[K]).subtype.toMonoidHom u) = ((t^j : ℂˣ) : ℂ) := by
  rw [omega, valuationExponent_mul, valuationExponent_zpow, valuationExponent_uniformizer π hπ, valuationExponent_unit]
  simp

lemma omega_mul (t : ℂˣ) (x y : Kˣ) : omega K t (x*y) = omega K t x * omega K t y := by
  simp [omega, valuationExponent_mul, zpow_add]

lemma sum_cubic_character_values_uniformizer_unit [Finite (CubicUnitCharacters.Character K)] (z : ℂˣ) (j : ℤ) (u : (𝒪[K])ˣ) :
    (∑ᶠ ξ : CubicUnitCharacters.Character K, ∑ᶠ ζ : CubicCharacters.Mu3,
      ((((ζ : ℂˣ) * z)^j * (ξ u : ℂˣ) : ℂˣ) : ℂ)) =
      if (3 : ℤ) ∣ j then
        3 * ((z^j : ℂˣ) : ℂ) * ∑ᶠ ξ : CubicUnitCharacters.Character K, ((ξ u : ℂˣ) : ℂ)
      else 0 := by
  classical
  letI : Fintype (CubicUnitCharacters.Character K) := Fintype.ofFinite _
  letI : Fintype CubicCharacters.Mu3 := Fintype.ofFinite _
  have hξ (ξ : CubicUnitCharacters.Character K) :
      (∑ ζ : CubicCharacters.Mu3, ((((ζ : ℂˣ) * z)^j * (ξ u : ℂˣ) : ℂˣ) : ℂ)) =
      (if (3 : ℤ) ∣ j then 3 else 0) * ((z^j : ℂˣ) : ℂ) * ((ξ u : ℂˣ) : ℂ) := by
    simp only [mul_zpow, Units.val_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    simp only [Units.val_zpow_eq_zpow_val]
    rw [← finsum_eq_sum_of_fintype, sum_mu3_zpow]
  simp only [finsum_eq_sum_of_fintype]
  simp_rw [hξ]
  rw [← Finset.mul_sum]
  split_ifs <;> simp

theorem exists_cubic_character_family
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K) (z : ℂˣ) :
    ∃ χ : CubicUnitCharacters.Character K → CubicCharacters.Mu3 → (Kˣ →ₜ* ℂˣ),
      ∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3)
          (j : ℤ) (u : (𝒪[K])ˣ),
        χ ξ ζ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) =
          ((ζ : ℂˣ) * z) ^ j * (ξ u : ℂˣ) := by
  classical
  have he (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3) :=
    KPRamifiedBetaConductorSeries.exists_character_extension K π hπ ξ ((ζ : ℂˣ) * z)
  choose χ hu hp using he
  refine ⟨χ, ?_⟩
  intro ξ ζ j u
  rw [map_mul, map_zpow, hp, hu]

theorem isOpen_unit_cubes [CharZero K] : IsOpen (KPCubicUnitIndices.cubeUnits K : Set (𝒪[K])ˣ) := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  haveI : T2Space K := inferInstance
  haveI := KPCubicHaar.cubeUnits_finiteIndex (K := K)
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  have he : (KPCubicUnitIndices.cubeUnits K : Set (𝒪[K])ˣ) =
      (fun u : (𝒪[K])ˣ => u ^ 3) '' Set.univ := by
    ext u
    simp [KPCubicUnitIndices.cubeUnits, MonoidHom.mem_range]
  rw [he]
  exact (isCompact_univ.image (continuous_id.pow 3)).isClosed

section UnitDual
variable [CharZero K]

noncomputable def unitCubicDualEquiv : CubicUnitCharacters.Character K ≃
    (((𝒪[K])ˣ ⧸ KPCubicUnitIndices.cubeUnits K) →* ℂˣ) := by
  let H := KPCubicUnitIndices.cubeUnits K
  letI : DiscreteTopology ((𝒪[K])ˣ ⧸ H) := QuotientGroup.discreteTopology (isOpen_unit_cubes K)
  refine {
    toFun := fun χ => QuotientGroup.lift H
      ((rootsOfUnity 3 ℂ).subtype.comp χ.toMonoidHom) ?_
    invFun := fun f => ⟨(f.comp (QuotientGroup.mk' H)).codRestrict
      (rootsOfUnity 3 ℂ) ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro x ⟨y, rfl⟩
    change (χ (y^3) : ℂˣ) = 1
    rw [map_pow, Subgroup.coe_pow]
    exact (mem_rootsOfUnity 3 _).mp (χ y).property
  · intro x
    rw [mem_rootsOfUnity, ← map_pow]
    change f ((QuotientGroup.mk' H) (x^3)) = 1
    have hp : (QuotientGroup.mk' H) (x^3) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
    rw [hp, map_one]
  · apply Continuous.subtype_mk
    exact (continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk
  · intro χ
    ext x
    rfl
  · intro f
    apply MonoidHom.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
    rfl

theorem card_unit_cubic_characters :
    Nat.card (CubicUnitCharacters.Character K) = (KPCubicUnitIndices.cubeUnits K).index := by
  let H := KPCubicUnitIndices.cubeUnits K
  haveI : H.FiniteIndex := KPCubicHaar.cubeUnits_finiteIndex (K := K)
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent ((𝒪[K])ˣ ⧸ H)) :=
    HasEnoughRootsOfUnity.of_dvd ℂ (show Monoid.exponent ((𝒪[K])ˣ ⧸ H) ∣ 3 from
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩))
  have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity ((𝒪[K])ˣ ⧸ H) ℂ
  exact (Nat.card_congr (unitCubicDualEquiv K)).trans hc
open scoped Classical in

theorem sum_unit_cubic_characters (u : (𝒪[K])ˣ) :
    (∑ᶠ ξ : CubicUnitCharacters.Character K, ((ξ u : ℂˣ) : ℂ)) =
      if u ∈ KPCubicUnitIndices.cubeUnits K then
        ((KPCubicUnitIndices.cubeUnits K).index : ℂ) else 0 := by
  classical
  let H := KPCubicUnitIndices.cubeUnits K
  haveI : H.FiniteIndex := KPCubicHaar.cubeUnits_finiteIndex (K := K)
  let Q := (𝒪[K])ˣ ⧸ H
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) :=
    HasEnoughRootsOfUnity.of_dvd ℂ (show Monoid.exponent Q ∣ 3 from
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩))
  haveI : Finite (Q →* ℂˣ) := inferInstance
  haveI : Finite (CubicUnitCharacters.Character K) :=
    Finite.of_equiv (Q →* ℂˣ) (unitCubicDualEquiv K).symm
  letI : Fintype (CubicUnitCharacters.Character K) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  by_cases hu : u ∈ H
  · rw [if_pos hu]
    have h1 (ξ : CubicUnitCharacters.Character K) : ((ξ u : ℂˣ) : ℂ) = 1 := by
      obtain ⟨y, rfl⟩ := hu
      change ((ξ (y^3) : ℂˣ) : ℂ) = 1
      rw [map_pow, Subgroup.coe_pow, (mem_rootsOfUnity 3 _).mp (ξ y).property]
      rfl
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, card_unit_cubic_characters]
  · rw [if_neg hu]
    have hq : (QuotientGroup.mk' H) u ≠ 1 := by
      intro h
      exact hu ((QuotientGroup.eq_one_iff u).mp h)
    obtain ⟨f, hf⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ hq
    let ξ₀ := (unitCubicDualEquiv K).symm f
    have hξ : ((ξ₀ u : ℂˣ) : ℂ) ≠ 1 := by
      intro hh
      apply hf
      apply Units.ext
      exact hh
    set S : ℂ := ∑ ξ : CubicUnitCharacters.Character K, ((ξ u : ℂˣ) : ℂ) with hS
    have he : (∑ ξ : CubicUnitCharacters.Character K, (((ξ₀ * ξ) u : ℂˣ) : ℂ)) = S :=
      Fintype.sum_equiv (Equiv.mulLeft ξ₀) _ _ (fun ξ => rfl)
    have he' : ((ξ₀ u : ℂˣ) : ℂ) * S = S := by
      conv_lhs => rw [hS, Finset.mul_sum]
      rw [← he]
      apply Finset.sum_congr rfl
      intro ξ _
      rfl
    have hz : (((ξ₀ u : ℂˣ) : ℂ) - 1) * S = 0 := by
      rw [sub_mul, he', one_mul, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hξ)

open scoped Classical in

theorem sum_cubic_character_values_exact
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (z : ℂˣ) (j : ℤ) (u : (𝒪[K])ˣ) :
    (1 / 3 : ℂ) * (∑ᶠ ξ : CubicUnitCharacters.Character K, ∑ᶠ ζ : CubicCharacters.Mu3,
      ((((ζ : ℂˣ) * z)^j * (ξ u : ℂˣ) : ℂˣ) : ℂ)) =
      if (3 : ℤ) ∣ j ∧ u ∈ KPCubicUnitIndices.cubeUnits K then
        (((powMonoidHom (α := Kˣ) 3).range.index : ℂ) / 3) * ((z^j : ℂˣ) : ℂ)
      else 0 := by
  haveI := KPCubicHaar.cubeUnits_finiteIndex (K := K)
  haveI : Finite (CubicUnitCharacters.Character K) := Nat.finite_of_card_ne_zero (by
    rw [card_unit_cubic_characters]
    exact Subgroup.index_ne_zero_of_finite)
  rw [sum_cubic_character_values_uniformizer_unit, sum_unit_cubic_characters]
  have hi := KPCubicHaarTransport.field_cube_index K
  have hi' : ((powMonoidHom (α := Kˣ) 3).range.index : ℂ) =
      3 * ((KPCubicUnitIndices.cubeUnits K).index : ℂ) := by exact_mod_cast hi
  rw [hi']
  split_ifs <;> simp_all <;> ring

end UnitDual

end ValuationAndCharacterSum

section BetaIntegrability

open MeasureTheory

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

local instance : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [@BorelSpace.measurable_eq K _ _ _,
    Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩

theorem integrable_character_beta
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (π : Kˣ) (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K)
    (ξ : CubicUnitCharacters.Character K) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ u : (𝒪[K])ˣ,
      χ (Units.map (𝒪[K]).subtype.toMonoidHom u) = (ξ u : ℂˣ))
    (b : ℂˣ) (hb : χ π = b)
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hbs : (CubicUnitCharacters.residueCard K : ℝ).rpow (-s.re) < ‖(b : ℂ)‖)
    (hb1 : ‖(b : ℂ)‖ < 1) :
    Integrable (fun v : Kˣ => (χ v : ℂ) * betaFunction K s v)
      (KPCubicHaar.multiplicativeHaar K dx) := by
  classical
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  let A := KPCubicHaar.abs K
  let I : K → ℂ := fun x => if hx : x = 0 then 0 else
    (χ (Units.mk0 x hx) : ℂ) * (A (1-x) : ℂ) ^ (-s)
  have hi : Integrable I (dx.withDensity (fun x => ENNReal.ofReal ((A x)⁻¹))) :=
    KPRamifiedBetaConductorSeries.integrable_in_joint_strip K dx π hπ ξ χ hχ b hb s hs0 hs1 hbs hb1
  have he : MeasurableEmbedding (fun v : Kˣ => (v : K)) :=
    Units.isEmbedding_val₀.measurableEmbedding (by
      have hr : Set.range (Units.val : Kˣ → K) = {0}ᶜ := by
        ext x
        simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
      rw [hr]
      exact isOpen_compl_singleton.measurableSet)
  have hc := he.integrableOn_range_iff_comap.mp hi.integrableOn
  have heq : (fun v : Kˣ => (χ v : ℂ) * betaFunction K s v) =
      I ∘ (fun v : Kˣ => (v : K)) := by
    ext v
    have hs : -s ≠ 0 := neg_ne_zero.mpr (fun h => by simp [h] at hs0)
    simp only [Function.comp_apply, I, Units.ne_zero, dite_false]
    have hv : Units.mk0 (v : K) (Units.ne_zero v) = v := Units.ext rfl
    rw [hv]
    by_cases hv1 : v = 1
    · subst v
      simp [betaFunction, A, KPCubicHaar.abs, Complex.zero_cpow hs]
    · simp [betaFunction, hv1, A]
  rw [heq]
  exact hc

theorem family_beta_integrable
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (π : Kˣ) (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K)
    (z : ℂˣ)
    (χ : CubicUnitCharacters.Character K → CubicCharacters.Mu3 → (Kˣ →ₜ* ℂˣ))
    (hχ : ∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3)
      (j : ℤ) (u : (𝒪[K])ˣ),
      χ ξ ζ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) =
        ((ζ : ℂˣ) * z) ^ j * (ξ u : ℂˣ))
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hbs : (CubicUnitCharacters.residueCard K : ℝ).rpow (-s.re) < ‖(z : ℂ)‖)
    (hb1 : ‖(z : ℂ)‖ < 1) :
    ∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3),
      Integrable (fun v : Kˣ => (χ ξ ζ v : ℂ) * betaFunction K s v)
        (KPCubicHaar.multiplicativeHaar K dx) := by
  intro ξ ζ
  have hn : ‖(((ζ : ℂˣ) * z : ℂˣ) : ℂ)‖ = ‖(z : ℂ)‖ := by
    rw [Units.val_mul, norm_mul]
    have hpow : (((ζ : ℂˣ) : ℂ)) ^ 3 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg Units.val ((mem_rootsOfUnity 3 _).mp ζ.property)
    have hnorm : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := by
      exact Complex.norm_eq_one_of_pow_eq_one hpow (by norm_num)
    rw [hnorm, one_mul]
  apply integrable_character_beta K dx π hπ ξ (χ ξ ζ)
    (fun u => by simpa using hχ ξ ζ 0 u) ((ζ : ℂˣ) * z)
    (by simpa using hχ ξ ζ 1 1) s hs0 hs1
  · rwa [hn]
  · rwa [hn]

end BetaIntegrability

end KPCubicExpansion

open scoped ValuativeRel
open MeasureTheory ValuativeRel KPCubicExpansion

theorem kp_rankone_cubic_character_expansion
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (κ : 𝒪[K]) (hκ : IsPrimitiveRoot κ 3)
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (π : Kˣ) (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K)
    (t z : ℂˣ) (hz : z ^ 3 = t) :
    Finite (CubicUnitCharacters.Character K) ∧
    ∃ χ : CubicUnitCharacters.Character K → CubicCharacters.Mu3 → (Kˣ →ₜ* ℂˣ),
      (∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3)
          (j : ℤ) (u : (𝒪[K])ˣ),
        χ ξ ζ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) =
          ((ζ : ℂˣ) * z) ^ j * (ξ u : ℂˣ)) ∧
      (∀ (F : Kˣ → ℂ), IsLocallyConstant F → HasCompactSupport F →
        (∫ y : Kˣ, omega K t y * F (y ^ 3) ∂KPCubicHaar.multiplicativeHaar K dx) =
          (1 / 3 : ℂ) * ∑ᶠ ξ : CubicUnitCharacters.Character K,
            ∑ᶠ ζ : CubicCharacters.Mu3,
              ∫ v : Kˣ, (χ ξ ζ v : ℂ) * F v ∂KPCubicHaar.multiplicativeHaar K dx) ∧
      (∀ (F : Kˣ → ℂ),
        Integrable (fun y : Kˣ => omega K t y * F (y ^ 3))
          (KPCubicHaar.multiplicativeHaar K dx) →
        (∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3),
          Integrable (fun v : Kˣ => (χ ξ ζ v : ℂ) * F v)
            (KPCubicHaar.multiplicativeHaar K dx)) →
        (∫ y : Kˣ, omega K t y * F (y ^ 3) ∂KPCubicHaar.multiplicativeHaar K dx) =
          (1 / 3 : ℂ) * ∑ᶠ ξ : CubicUnitCharacters.Character K,
            ∑ᶠ ζ : CubicCharacters.Mu3,
              ∫ v : Kˣ, (χ ξ ζ v : ℂ) * F v ∂KPCubicHaar.multiplicativeHaar K dx) ∧
      (∀ (s : ℂ), 0 < s.re → s.re < 1 →
        (CubicUnitCharacters.residueCard K : ℝ).rpow (-s.re) < ‖(z : ℂ)‖ →
        ‖(z : ℂ)‖ < 1 →
        Integrable (fun y : Kˣ => omega K t y * betaFunction K s (y ^ 3))
          (KPCubicHaar.multiplicativeHaar K dx) ∧
        (∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3),
          Integrable (fun v : Kˣ => (χ ξ ζ v : ℂ) * betaFunction K s v)
            (KPCubicHaar.multiplicativeHaar K dx)) ∧
        (∫ y : Kˣ, omega K t y * betaFunction K s (y ^ 3)
            ∂KPCubicHaar.multiplicativeHaar K dx) =
          (1 / 3 : ℂ) * ∑ᶠ ξ : CubicUnitCharacters.Character K,
            ∑ᶠ ζ : CubicCharacters.Mu3,
              ∫ v : Kˣ, (χ ξ ζ v : ℂ) * betaFunction K s v
                ∂KPCubicHaar.multiplicativeHaar K dx) := by
  classical
  haveI := KPCubicHaar.cubeUnits_finiteIndex (K := K)
  haveI : Finite (CubicUnitCharacters.Character K) := Nat.finite_of_card_ne_zero (by
    rw [card_unit_cubic_characters]
    exact Subgroup.index_ne_zero_of_finite)
  obtain ⟨χ, hχ⟩ := exists_cubic_character_family K π hπ z
  have hsum (j : ℤ) (u : (𝒪[K])ˣ) :=
    sum_cubic_character_values_exact K z j u
  have hsumχ (j : ℤ) (u : (𝒪[K])ˣ) :
      (1 / 3 : ℂ) * (∑ᶠ ξ : CubicUnitCharacters.Character K,
        ∑ᶠ ζ : CubicCharacters.Mu3,
          (χ ξ ζ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) : ℂ)) =
        if (3 : ℤ) ∣ j ∧ u ∈ KPCubicUnitIndices.cubeUnits K then
          (((powMonoidHom (α := Kˣ) 3).range.index : ℂ) / 3) * ((z ^ j : ℂˣ) : ℂ)
        else 0 := by
    simpa only [hχ] using hsum j u
  obtain ⟨hdesc, hresolution⟩ := KPCubicFamilyResolution.cubic_family_resolution
    K π hπ t z hz (omega K t) (omega_uniformizer_unit K t π hπ) χ hχ hsumχ
  have habs (F : Kˣ → ℂ)
      (hF : Integrable (fun y : Kˣ => omega K t y * F (y ^ 3))
        (KPCubicHaar.multiplicativeHaar K dx))
      (hχF : ∀ (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3),
        Integrable (fun v : Kˣ => (χ ξ ζ v : ℂ) * F v)
          (KPCubicHaar.multiplicativeHaar K dx)) :=
    KPCubicFamilyResolution.integrate_cube_resolution K κ hκ dx
      (CubicUnitCharacters.Character K) CubicCharacters.Mu3 χ (χ 1 1)
      (omega K t) hdesc (1 / 3 : ℂ) hresolution F hF hχF
  refine ⟨inferInstance, χ, hχ, ?_, habs, ?_⟩
  · intro F hF hFc
    obtain ⟨hpull, htwists⟩ := KPCubicFamilyResolution.compact_test_integrability
      K dx (χ 1 1) (omega K t) hdesc F hF hFc
    exact habs F hpull (fun ξ ζ => htwists (χ ξ ζ))
  · intro s hs0 hs1 hz0 hz1
    have htwists := family_beta_integrable K dx π hπ z χ hχ s hs0 hs1 hz0 hz1
    have hpull : Integrable
        (fun y : Kˣ => omega K t y * betaFunction K s (y ^ 3))
        (KPCubicHaar.multiplicativeHaar K dx) := by
      simpa only [hdesc] using KPCubicFamilyResolution.integrable_cube_pullback
        K κ hκ dx (fun v : Kˣ => (χ 1 1 v : ℂ) * betaFunction K s v) (htwists 1 1)
    exact ⟨hpull, htwists, habs (betaFunction K s) hpull htwists⟩

end DedekindZetaZeroFree

end

end
