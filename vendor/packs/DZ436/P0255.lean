-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib
public import DZ436.P0240
public import DZ436.P0252
public import DZ436.P0254
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DZ436.P0249
public import DZ436.P0248

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ResidueFieldScaling
section






noncomputable section
open MeasureTheory
open scoped ValuativeRel Classical ENNReal Pointwise

namespace DedekindZetaZeroFree.IntrinsicHaarScaling

def residueCard (K : Type*) [Field K] [ValuativeRel K] : ℕ :=
  Nat.card (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer)

def abs (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℝ :=
  if x = 0 then 0 else
    (residueCard K : ℝ) ^ WithZero.log
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K x))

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
private lemma apos {x : K} (hx : x ≠ 0) : 0 < abs K x := by
  simp only [abs, if_neg hx]
  exact zpow_pos (q_pos K) _
private lemma amul (x y : K) : abs K (x*y) = abs K x * abs K y := by
  by_cases hx : x = 0
  · subst x; simp [abs]
  by_cases hy : y = 0
  · subst y; simp [abs]
  have hvx : ValuativeRel.valuation K x ≠ 0 := by simpa using hx
  have hvy : ValuativeRel.valuation K y ≠ 0 := by simpa using hy
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (ValuativeRel.valuation K x) ≠ 0 := by simpa [e] using hvx
  have hey : e (ValuativeRel.valuation K y) ≠ 0 := by simpa [e] using hvy
  simp only [abs, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), _root_.map_mul]
  rw [WithZero.log_mul hex hey, zpow_add₀]
  exact (q_pos K).ne'
private lemma ale {x y : K} (hy : y ≠ 0) :
    abs K x ≤ abs K y ↔ ValuativeRel.valuation K x ≤ ValuativeRel.valuation K y := by
  by_cases hx : x = 0
  · subst x; simp only [abs, if_pos rfl, map_zero]; exact iff_of_true (le_of_lt (apos K hy)) bot_le
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (ValuativeRel.valuation K x) ≠ 0 := by simpa [e] using hx
  have hey : e (ValuativeRel.valuation K y) ≠ 0 := by simpa [e] using hy
  simp only [abs, if_neg hx, if_neg hy]
  change (q K : ℝ) ^ WithZero.log (e (ValuativeRel.valuation K x)) ≤ (q K : ℝ) ^ WithZero.log (e (ValuativeRel.valuation K y)) ↔ _
  rw [zpow_le_zpow_iff_right₀ (q_gt K)]
  change WithZero.log (e (ValuativeRel.valuation K x)) ≤ WithZero.log (e (ValuativeRel.valuation K y)) ↔ _
  rw [← e.toOrderIso.le_iff_le]
  change WithZero.log (e (ValuativeRel.valuation K x)) ≤ WithZero.log (e (ValuativeRel.valuation K y)) ↔ e (ValuativeRel.valuation K x) ≤ e (ValuativeRel.valuation K y)
  conv_rhs => rw [← WithZero.exp_log hex, ← WithZero.exp_log hey]
  exact WithZero.exp_le_exp.symm
private lemma ainv (x : K) : abs K x⁻¹ = (abs K x)⁻¹ := by
  by_cases hx : x = 0
  · subst x; simp [abs]
  simp only [abs, if_neg hx, if_neg (inv_ne_zero hx), map_inv₀, WithZero.log_inv, zpow_neg]
private lemma azpow (d : Kˣ) (k : ℤ) : abs K (↑(d ^ k) : K) = abs K (d : K) ^ k := by
  induction k using Int.induction_on with
  | zero => simp [abs]
  | succ k ih => rw [zpow_add_one, Units.val_mul, amul, ih, zpow_add_one₀ (apos K d.ne_zero).ne']
  | pred k ih => rw [zpow_sub_one, Units.val_mul, amul, ih, Units.val_inv_eq_inv_val, ainv, zpow_sub_one₀ (apos K d.ne_zero).ne']
private lemma ball_image (d : Kˣ) :
    d • ((ValuativeRel.valuation K).integer : Set K) = {x | abs K x ≤ abs K (d : K)} := by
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
private lemma exists_pi : ∃ π : ↥(ValuativeRel.valuation K).integer, Irreducible π ∧ abs K (π : K) = (q K : ℝ) ^ (-1 : ℤ) := by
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
  · change abs K x = _
    simp only [abs, if_neg hx0]
    change (q K : ℝ) ^ WithZero.log (e (ValuativeRel.valuation K x)) = _
    rw [he, WithZero.log_exp]
private lemma mass_scale (μ : Measure K) [μ.IsAddHaarMeasure] (d : Kˣ) :
    μ {x | abs K x ≤ abs K (d : K)} = (distribHaarChar K d : ℝ≥0∞) * μ ((ValuativeRel.valuation K).integer : Set K) := by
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
private lemma char_abs (μ : Measure K) [μ.IsAddHaarMeasure] (c : Kˣ) :
    (distribHaarChar K c : ℝ) = abs K (c : K) := by
  obtain ⟨π, hπ, ha⟩ := exists_pi K
  let d : Kˣ := Units.mk0 (π : K) (by exact_mod_cast hπ.ne_zero)
  have hd : abs K (d : K) = (q K : ℝ) ^ (-1 : ℤ) := ha
  have hc := pi_char K μ π hπ
  let k := -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (c : K)))
  have hca : abs K (c : K) = (q K : ℝ) ^ (-k) := by simp only [abs, if_neg c.ne_zero, k, neg_neg]; rfl
  have hdk : abs K (↑(d ^ k) : K) = (q K : ℝ) ^ (-k) := by rw [azpow K, hd, ← zpow_mul]; simp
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
      (ENNReal.ofReal (abs K c))⁻¹ • μ := by
  let d := Units.mk0 c hc
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI := pseudo K
  letI := sigma K
  haveI : MeasureTheory.Measure.Regular μ := inferInstance
  haveI : MeasureTheory.Measure.Regular (DomMulAct.mk d⁻¹ • μ) := inferInstance
  have h := Measure.isAddLeftInvariant_eq_smul_of_regular (DomMulAct.mk d⁻¹ • μ) μ
  rw [addHaarScalarFactor_smul_eq_distribHaarChar μ] at h
  have hchar : (distribHaarChar K d : ℝ≥0∞) = ENNReal.ofReal (abs K c) := by
    change (distribHaarChar K d : ℝ≥0∞) = ENNReal.ofReal (abs K (d : K))
    rw [← char_abs K μ d, ENNReal.ofReal_coe_nnreal]
  rw [(distribHaarChar K).map_inv] at h
  have hmap : DomMulAct.mk d⁻¹ • μ = Measure.map (fun x : K => c * x) μ := rfl
  rw [hmap] at h
  ext s
  rw [h]
  simp only [Measure.smul_apply, NNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (ne_of_gt distribHaarChar_pos), hchar]

end DedekindZetaZeroFree.IntrinsicHaarScaling

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CubicPowerPushforward
section








section
namespace DedekindZetaZeroFree.KPCubicHaarTransport
noncomputable section
open MeasureTheory ValuativeRel KPCubicUnitIndices
open scoped Classical ENNReal Topology WithZeroTopology
private lemma units_borel (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := by
  constructor
  unfold Units.instMeasurableSpace
  rw [‹BorelSpace K›.measurable_eq, ← borel_comap]
  rw [← (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced]
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
private lemma abs_pos {x : K} (hx : x ≠ 0) : 0 < abs K x := by
  have hq : (0 : ℝ) < residueCard K := by exact_mod_cast (two_le_residueCard K).trans_lt' (by decide)
  simp only [abs, if_neg hx]
  exact zpow_pos hq _
private lemma abs_mul (x y : K) : abs K (x * y) = abs K x * abs K y := by
  by_cases hx : x = 0
  · subst x; simp [abs]
  by_cases hy : y = 0
  · subst y; simp [abs]
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (valuation K x) ≠ 0 := by simpa [e] using hx
  have hey : e (valuation K y) ≠ 0 := by simpa [e] using hy
  simp only [abs, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), _root_.map_mul]
  rw [WithZero.log_mul hex hey, zpow_add₀]
  exact_mod_cast (show residueCard K ≠ 0 from by have := two_le_residueCard K; omega)

private lemma density_measurable : Measurable (fun x : K => ENNReal.ofReal ((abs K x)⁻¹)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  apply Measurable.ennreal_ofReal
  apply Measurable.inv
  apply ContinuousOn.measurable_of_countable_compl (s := ({0} : Set K)ᶜ)
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx0 : x ≠ 0 := by simpa using hx
    have hv : valuation K x ≠ 0 := by simpa using hx0
    have he : ∀ᶠ y in 𝓝 x, valuation K y = valuation K x :=
      (WithZeroTopology.tendsto_of_ne_zero hv).mp
        (IsValuativeTopology.continuous_valuation.continuousAt : ContinuousAt (valuation K) x)
    apply (continuousAt_const (y := abs K x)).congr
    filter_upwards [he] with y hy
    have hy0 : y ≠ 0 := by intro h; simp [h] at hy; exact hv hy.symm
    simp [abs, hx0, hy0, hy]
  · simp
private lemma unit_abs (u : Kˣ) (hu : (u : K) ∈ Integers K)
    (hi : ((u⁻¹ : Kˣ) : K) ∈ Integers K) : abs K (u : K) = 1 := by
  have hv : valuation K (u : K) = 1 := by
    apply le_antisymm hu
    have ht : valuation K ((u⁻¹ : Kˣ) : K) = (valuation K (u : K))⁻¹ := by simp
    change valuation K ((u⁻¹ : Kˣ) : K) ≤ 1 at hi
    rw [ht] at hi
    exact (inv_le_one₀ (bot_lt_iff_ne_bot.mpr ((Valuation.ne_zero_iff _).mpr u.ne_zero))).mp hi
  simp [abs, u.ne_zero, hv]
private lemma haar_left (dx : Measure K) [dx.IsAddHaarMeasure]
    (hscale : ∀ (c : K) (hc : c ≠ 0), Measure.map (fun x : K => c * x) dx =
      (ENNReal.ofReal (abs K c))⁻¹ • dx) : (haar K dx).IsMulLeftInvariant := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI := units_borel K
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  let D := fun x : K => ENNReal.ofReal ((abs K x)⁻¹)
  have hD : Measurable D := density_measurable K
  constructor
  intro g
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change (dx.withDensity D).comap Units.val ((fun x => g * x) ⁻¹' s) =
    (dx.withDensity D).comap Units.val s
  rw [ev.comap_apply, ev.comap_apply]
  have hpre : Units.val '' ((fun x => g * x) ⁻¹' s) =
      (fun x : K => (g : K) * x) ⁻¹' (Units.val '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨g * u, hu, by simp⟩
    · rintro ⟨u, hu, he⟩
      refine ⟨g⁻¹ * u, ?_, ?_⟩
      · simpa using hu
      · change ((g⁻¹ * u : Kˣ) : K) = x
        simp only [Units.val_mul]
        rw [he]; simp
  rw [hpre, withDensity_apply _ (by exact (ev.measurableSet_image.mpr hs).preimage (by fun_prop)),
    withDensity_apply _ (ev.measurableSet_image.mpr hs)]
  have hscale : Measure.map (fun x : K => (g : K) * x) dx =
      (ENNReal.ofReal (abs K (g : K)))⁻¹ • dx :=
    hscale (g : K) g.ne_zero
  have hmul (x : K) : D ((g : K) * x) = (ENNReal.ofReal (abs K (g : K)))⁻¹ * D x := by
    dsimp [D]
    have ha : abs K ((g : K) * x) = abs K (g : K) * abs K x := abs_mul K _ _
    have hp : 0 < abs K (g : K) := abs_pos K g.ne_zero
    rw [ha, mul_inv, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
      ENNReal.ofReal_inv_of_pos hp]
  have hm := setLIntegral_map (μ := dx) (g := fun x : K => (g : K) * x)
    (s := Units.val '' s) (ev.measurableSet_image.mpr hs) hD (by fun_prop)
  rw [hscale, Measure.restrict_smul, lintegral_smul_measure] at hm
  simp only [ENNReal.smul_def, smul_eq_mul] at hm
  simp_rw [hmul] at hm
  rw [lintegral_const_mul _ hD] at hm
  have hp : 0 < abs K (g : K) := abs_pos K g.ne_zero
  exact (ENNReal.mul_right_inj (by simp) (by simp [hp])).mp hm.symm
private lemma unit_mass (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx (Integers K : Set K) = ENNReal.ofReal m)
    (hres : (residueCard K : ℝ≥0∞) * dx ((Integers K).subtype ''
      (IsLocalRing.maximalIdeal (Integers K) : Set (Integers K))) = dx (Integers K : Set K)) :
    haar K dx {x : Kˣ | (x : K) ∈ Integers K ∧ ((x⁻¹ : Kˣ) : K) ∈ Integers K} =
      ENNReal.ofReal (m * (1 - (residueCard K : ℝ)⁻¹)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI := units_borel K
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := K)).measurableEmbedding
  let R := Integers K
  let U : Set Kˣ := {x | (x : K) ∈ R ∧ ((x⁻¹ : Kˣ) : K) ∈ R}
  let P : Set K := R.subtype '' (IsLocalRing.maximalIdeal R : Set R)
  have hU : IsOpen U := (Valued.isOpen_integer K).preimage Units.continuous_val |>.inter
    ((Valued.isOpen_integer K).preimage Units.continuous_coe_inv)
  have hP : MeasurableSet P := by
    have hi : MeasurableSet (IsLocalRing.maximalIdeal R : Set R) :=
      (IsNoetherianRing.isClosed_ideal (IsLocalRing.maximalIdeal R)).measurableSet
    exact (MeasurableEmbedding.subtype_coe (Valued.isClosed_integer K).measurableSet).measurableSet_image.mpr hi
  have hset : Units.val '' U = (R : Set K) \ P := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hu.1, ?_⟩
      rintro ⟨y, hy, he⟩
      have hval : valuation K (y : K) = 1 := by
        change (y : K) = (u : K) at he
        rw [he]
        have ha := unit_abs K u hu.1 hu.2
        have ht : valuation K (u : K) = 1 := by
          apply le_antisymm hu.1
          have hi := hu.2
          change valuation K ((u⁻¹ : Kˣ) : K) ≤ 1 at hi
          rw [Units.val_inv_eq_inv_val, map_inv₀] at hi
          exact (inv_le_one₀ (bot_lt_iff_ne_bot.mpr ((Valuation.ne_zero_iff _).mpr u.ne_zero))).mp hi
        exact ht
      have hi : IsUnit y := (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mpr hval
      exact ((IsLocalRing.mem_maximalIdeal y).mp hy) hi
    · rintro ⟨hx, hxp⟩
      have hu : IsUnit (⟨x, hx⟩ : R) := by
        by_contra hn
        apply hxp
        exact ⟨⟨x, hx⟩, (IsLocalRing.mem_maximalIdeal _).mpr hn, rfl⟩
      obtain ⟨u, hu⟩ := hu
      refine ⟨Units.map R.subtype.toMonoidHom u, ⟨?_, ?_⟩, ?_⟩
      · exact u.val.property
      · exact u.inv.property
      · exact congrArg Subtype.val hu
  change (dx.withDensity (fun x => ENNReal.ofReal ((abs K x)⁻¹))).comap Units.val U = _
  rw [ev.comap_apply, withDensity_apply _ (ev.measurableSet_image.mpr hU.measurableSet)]
  have hd : Set.EqOn (fun x : K => ENNReal.ofReal ((abs K x)⁻¹)) (fun _ => 1) (Units.val '' U) := by
    rintro x ⟨u, hu, rfl⟩
    simp [unit_abs K u hu.1 hu.2]
  rw [setLIntegral_congr_fun (ev.measurableSet_image.mpr hU.measurableSet) hd]
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hsub : P ⊆ (R : Set K) := by rintro x ⟨y, hy, rfl⟩; exact y.property
  rw [hset, measure_sdiff hsub hP.nullMeasurableSet (measure_ne_top_of_subset hsub (by rw [hvol]; simp))]
  change (residueCard K : ℝ≥0∞) * dx P = dx (R : Set K) at hres
  have hq : (0 : ℝ) < residueCard K := by exact_mod_cast (two_le_residueCard K).trans_lt' (by decide)
  have hq1 : (1 : ℝ) ≤ residueCard K := by exact_mod_cast (two_le_residueCard K).trans' (by decide)
  have hp : dx P = ENNReal.ofReal (m * (residueCard K : ℝ)⁻¹) := by
    have hc : (residueCard K : ℝ≥0∞) = ENNReal.ofReal (residueCard K : ℝ) := by simp
    apply (ENNReal.mul_right_inj (a := (residueCard K : ℝ≥0∞)) (by exact_mod_cast hq.ne') (by simp)).mp
    rw [hres, hvol, ENNReal.ofReal_mul hm.le,
      ENNReal.ofReal_inv_of_pos hq, ← hc, mul_comm (ENNReal.ofReal m),
      ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hq.ne') (by simp), one_mul]
  rw [hp, hvol, ← ENNReal.ofReal_sub]
  · congr 1; ring
  · positivity
private theorem haar_of_scaling_and_residue
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx (Integers K : Set K) = ENNReal.ofReal m)
    (hscale : ∀ (c : K) (hc : c ≠ 0), Measure.map (fun x : K => c * x) dx =
      (ENNReal.ofReal (abs K c))⁻¹ • dx)
    (hres : (residueCard K : ℝ≥0∞) * dx ((Integers K).subtype ''
      (IsLocalRing.maximalIdeal (Integers K) : Set (Integers K))) = dx (Integers K : Set K)) :
    (haar K dx).IsHaarMeasure ∧
    haar K dx {x : Kˣ | (x : K) ∈ Integers K ∧ ((x⁻¹ : Kˣ) : K) ∈ Integers K} =
      ENNReal.ofReal (m * (1 - (residueCard K : ℝ)⁻¹)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  letI := units_borel K
  letI := haar_left K dx hscale
  have hmass := unit_mass K dx m hm hvol hres
  refine ⟨?_, hmass⟩
  let U : Set Kˣ := {x | (x : K) ∈ Integers K ∧ ((x⁻¹ : Kˣ) : K) ∈ Integers K}
  have hU : IsOpen U := (Valued.isOpen_integer K).preimage Units.continuous_val |>.inter
    ((Valued.isOpen_integer K).preimage Units.continuous_coe_inv)
  have hcomp : IsCompact U := by
    exact Submonoid.units_isCompact (S := (Integers K).toSubmonoid)
      (IsNonarchimedeanLocalField.isCompact_closedBall K 1)
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior (haar K dx) U hcomp
    (by rw [hU.interior_eq]; exact ⟨1, by simp [U]⟩)
  · rw [hmass]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    have hq : (1 : ℝ) < residueCard K := by exact_mod_cast two_le_residueCard K
    exact mul_pos hm (sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hq))
  · rw [hmass]; simp

theorem haar_structure_and_unit_mass
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx (Integers K : Set K) = ENNReal.ofReal m) :
    (haar K dx).IsHaarMeasure ∧
    haar K dx {x : Kˣ | (x : K) ∈ Integers K ∧ ((x⁻¹ : Kˣ) : K) ∈ Integers K} =
      ENNReal.ofReal (m * (1 - (residueCard K : ℝ)⁻¹)) := by
  apply haar_of_scaling_and_residue K dx m hm hvol
  · intro c hc
    exact IntrinsicHaarScaling.map_mul K dx c hc
  · exact IntrinsicHaarScaling.residue_index_measure K dx

end
end DedekindZetaZeroFree.KPCubicHaarTransport

end

section
namespace DedekindZetaZeroFree.KPCubicHaarTransport
noncomputable section
open MeasureTheory KPCubicUnitIndices ValuativeRel Filter Topology
open scoped ENNReal

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private theorem secondCountable : SecondCountableTopology K := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 letI : (Valued.v (R := K)).RankOne :=
  { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := IsRankLeOne.nonempty.some.strictMono.comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
 letI := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
 haveI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
 infer_instance
private theorem cube_proper : IsProperMap (fun x : Kˣ => x^3) := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 letI : (Valued.v (R := K)).RankOne :=
  { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := IsRankLeOne.nonempty.some.strictMono.comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
 letI := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
 haveI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
 have hp : IsProperMap (fun x : K => x^3) := by
   convert (Polynomial.X ^ 3 : Polynomial K).isProperMap_eval (by simp) using 1
   funext x
   simp
 have hprod : IsProperMap (fun p : K × Kᵐᵒᵖ => (p.1^3, p.2^3)) := hp.prodMap (by
   simpa only [MulOpposite.op_pow] using
     (MulOpposite.opHomeomorph.isProperMap.comp hp).comp MulOpposite.opHomeomorph.symm.isProperMap)
 have hcomm : (fun p : K × Kᵐᵒᵖ => (p.1^3, p.2^3)) ∘ Units.embedProduct K =
     Units.embedProduct K ∘ (fun x : Kˣ => x^3) := by funext x; ext <;> simp [Units.embedProduct]
 apply isProperMap_of_comp_of_inj (by fun_prop) Units.continuous_embedProduct
   (by rw [← hcomm]; exact hprod.comp Units.isClosedEmbedding_embedProduct.isProperMap)
 exact Units.embedProduct_injective K

 def unitGroup : Subgroup Kˣ := (valuation K).integer.toSubmonoid.units
private theorem unitGroup_open : IsOpen (unitGroup K : Set Kˣ) := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 exact Submonoid.isOpen_units (Valued.isOpen_integer K)
private theorem unitGroup_compact : IsCompact (unitGroup K : Set Kˣ) := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 exact Submonoid.units_isCompact (IsNonarchimedeanLocalField.isCompact_closedBall K 1)
private theorem cube_preimage_units : (fun x : Kˣ => x^3) ⁻¹' (unitGroup K : Set Kˣ) = unitGroup K := by
 ext x
 change (x^3 : Kˣ) ∈ (unitGroup K : Set Kˣ) ↔ x ∈ (unitGroup K : Set Kˣ)
 change (valuation K ((x^3 : Kˣ) : K) ≤ 1 ∧ valuation K (((x^3)⁻¹ : Kˣ) : K) ≤ 1) ↔
   (valuation K (x : K) ≤ 1 ∧ valuation K ((x⁻¹ : Kˣ) : K) ≤ 1)
 rw [← inv_pow]
 simp only [Units.val_pow_eq_pow_val, map_pow]
 constructor
 · rintro ⟨h, h'⟩
   exact ⟨(pow_le_one_iff_of_nonneg zero_le (by decide)).mp h,
     (pow_le_one_iff_of_nonneg zero_le (by decide)).mp h'⟩
 · rintro ⟨h, h'⟩
   exact ⟨pow_le_one₀ zero_le h, pow_le_one₀ zero_le h'⟩
private theorem cube_unit_index :
 (powMonoidHom (α := Kˣ) 3).range.relIndex (unitGroup K) = (KPCubicUnitIndices.cubeUnits K).index := by
 let O := KPCubicUnitIndices.Integers K
 let f : Oˣ →* Kˣ := Units.map O.subtype.toMonoidHom
 have hrange : f.range = unitGroup K := by
   ext x
   constructor
   · rintro ⟨u, rfl⟩
     exact ⟨u.val.property, u.inv.property⟩
   · rintro ⟨hx, hy⟩
     refine ⟨⟨⟨x.val, hx⟩, ⟨(x⁻¹).val, hy⟩, ?_, ?_⟩, ?_⟩
     · ext; exact x.mul_inv
     · ext; exact x.inv_mul
     · exact Units.ext rfl
 have hcomap : (powMonoidHom (α := Kˣ) 3).range.comap f = KPCubicUnitIndices.cubeUnits K := by
   ext u
   change (∃ t : Kˣ, t^3 = f u) ↔ ∃ t : Oˣ, t^3 = u
   constructor
   · rintro ⟨t, ht⟩
     have hvu : valuation K ((f u : Kˣ) : K) = 1 :=
       (Valuation.integer.integers (valuation K)).one_of_isUnit u.isUnit
     have hvt : valuation K (t : K) = 1 := by
       have hp : valuation K (t : K)^3 = 1 := by
         rw [← map_pow, ← Units.val_pow_eq_pow_val, ht, hvu]
       exact (pow_eq_one_iff_of_nonneg zero_le (by decide)).mp hp
     let tO : O := ⟨(t : K), hvt.le⟩
     have hunit : IsUnit tO := (Valuation.integer.integers (valuation K)).isUnit_of_one' hvt
     have hft : f hunit.unit = t := by apply Units.ext; change ((hunit.unit : O) : K) = _; rw [hunit.unit_spec]
     have hf : Function.Injective f := Units.map_injective Subtype.val_injective
     refine ⟨hunit.unit, hf ?_⟩
     rw [map_pow, hft, ht]
   · rintro ⟨t, rfl⟩
     exact ⟨f t, (map_pow f t 3).symm⟩
 rw [← hrange, ← Subgroup.index_comap, hcomap]

private theorem haar_isHaar (dx : Measure K) [dx.IsAddHaarMeasure] : (haar K dx).IsHaarMeasure := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 have hc : IsCompact (KPCubicUnitIndices.Integers K : Set K) :=
   IsNonarchimedeanLocalField.isCompact_closedBall K 1
 have ho : IsOpen (KPCubicUnitIndices.Integers K : Set K) := Valued.isOpen_integer K
 have hp : 0 < dx (KPCubicUnitIndices.Integers K : Set K) :=
   ho.measure_pos (μ := dx) ⟨0, by simp⟩
 exact (haar_structure_and_unit_mass K dx _
   (ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne) (ENNReal.ofReal_toReal hc.measure_lt_top.ne).symm).1

theorem cube_pushforward
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (ζ : Integers K) (hζ : IsPrimitiveRoot ζ 3)
    (dx : Measure K) [dx.IsAddHaarMeasure] :
    Measure.map (fun y : Kˣ => y ^ 3) (haar K dx) =
      ENNReal.ofReal (((powMonoidHom (α := Kˣ) 3).range.index : ℝ) / 3) •
        (haar K dx).restrict ((powMonoidHom (α := Kˣ) 3).range : Set Kˣ) := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 letI := secondCountable K
 haveI : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
 haveI : BorelSpace Kˣ := by
   constructor
   change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
   calc
     _ = MeasurableSpace.comap Units.val (borel K) := congrArg (MeasurableSpace.comap Units.val) (@BorelSpace.measurable_eq K _ _ _)
     _ = borel Kˣ := by
       have hh := @borel_comap Kˣ K Units.val ‹TopologicalSpace K›
       have ht := (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced
       exact ht ▸ hh.symm
 let μ := haar K dx
 letI : μ.IsHaarMeasure := haar_isHaar K dx
 let f := powMonoidHom (α := Kˣ) 3
 let H := f.range
 haveI : H.FiniteIndex := by
   haveI : Finite (Kˣ ⧸ H) := ClassFieldTheory.powerClassGroup_finite K ⟨3, by decide⟩ (by norm_num)
   exact Subgroup.finiteIndex_of_finite_quotient
 have hf : Continuous f := continuous_id.pow 3
 have hp : IsProperMap f := cube_proper K
 have hHc : IsClosed (H : Set Kˣ) := hp.isClosed_range
 have hHo : IsOpen (H : Set Kˣ) := H.isOpen_of_isClosed_of_finiteIndex hHc
 haveI : LocallyCompactSpace H := hHo.locallyCompactSpace
 haveI : SecondCountableTopology H := (hHo.isOpenEmbedding_subtypeVal).isEmbedding.secondCountableTopology
 let ν := μ.comap H.subtype
 have hi : IsOpenEmbedding H.subtype := hHo.isOpenEmbedding_subtypeVal
 haveI : ν.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) μ hi
 let g := f.rangeRestrict
 have hg : Continuous g := hf.subtype_mk _
 have hgp : IsProperMap g := isProperMap_of_comp_of_inj hg continuous_subtype_val hp Subtype.val_injective
 let ρ := μ.map g
 haveI : ρ.IsHaarMeasure := Measure.isHaarMeasure_map μ g hg f.rangeRestrict_surjective
   (isProperMap_iff_tendsto_cocompact.mp hgp).2
 let c := Measure.haarScalarFactor ρ ν
 have heq : ρ = c • ν := Measure.isMulLeftInvariant_eq_smul ρ ν
 let U := unitGroup K
 have hUo : IsOpen (U : Set Kˣ) := unitGroup_open K
 have hUc : IsCompact (U : Set Kˣ) := unitGroup_compact K
 let W : Set H := H.subtype ⁻¹' (U : Set Kˣ)
 have hρW : ρ W = μ U := by
   change μ.map g W = μ U
   rw [Measure.map_apply hg.measurable (show MeasurableSet W from (hUo.preimage continuous_subtype_val).measurableSet)]
   change μ ((fun y : Kˣ => y^3) ⁻¹' U) = μ U
   rw [cube_preimage_units K]
 have hνW : ν W = μ ((U : Set Kˣ) ∩ H) := by
   rw [hi.measurableEmbedding.comap_apply]
   congr 1
   ext x; simp [W, Subgroup.coe_subtype]
 let V := H.comap U.subtype
 let τ := μ.comap U.subtype
 have hu : IsOpenEmbedding U.subtype := hUo.isOpenEmbedding_subtypeVal
 haveI : τ.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) μ hu
 haveI : V.FiniteIndex := inferInstance
 have hVm : MeasurableSet (V : Set U) := hHc.measurableSet.preimage hu.continuous.measurable
 have hind : (V.index : ENNReal) * μ ((U : Set Kˣ) ∩ H) = μ U := by
   have hh := MeasureTheory.Subgroup.index_mul_measure V hVm τ
   rw [hu.measurableEmbedding.comap_apply, hu.measurableEmbedding.comap_apply] at hh
   have hset : U.subtype '' (V : Set U) = (U : Set Kˣ) ∩ H := by
     ext x
     simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, V, Subgroup.mem_comap]
     constructor
     · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
     · rintro ⟨hx, hy⟩; exact ⟨⟨x, hx⟩, hy, rfl⟩
   have huniv : U.subtype '' (Set.univ : Set U) = (U : Set Kˣ) := by ext x; simp
   simpa only [hset, huniv] using hh
 have hind' : (V.index : ENNReal) * ν W = μ U := by rw [hνW]; exact hind
 have hmass : c • ν W = μ U := by rw [← Measure.smul_apply, ← heq]; exact hρW
 have hWpos : ν W ≠ 0 := by
   apply ne_of_gt
   apply (hUo.preimage continuous_subtype_val).measure_pos (μ := ν)
   exact ⟨1, U.one_mem⟩
 have hWfinite : ν W ≠ ∞ := by
   rw [hνW]
   exact (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hUc.measure_lt_top).ne
 have hc : (c : ENNReal) = V.index := by
   apply (ENNReal.mul_right_inj hWpos hWfinite).mp
   simpa only [mul_comm, NNReal.smul_def, ENNReal.smul_def, smul_eq_mul] using hmass.trans hind'.symm
 have hidx : V.index = (KPCubicUnitIndices.cubeUnits K).index := by
   rw [Subgroup.index_comap]
   simpa [V, U, H, f] using cube_unit_index K
 have hscalar : (c : ENNReal) = ENNReal.ofReal ((H.index : ℝ)/3) := by
   rw [hc, hidx]
   have hh := field_cube_index K
   change (KPCubicUnitIndices.cubeUnits K).index = ENNReal.ofReal (((f.range.index : ℕ) : ℝ) / 3)
   rw [hh]
   simp
 have hmap := congrArg (Measure.map H.subtype) heq
 rw [Measure.map_map hi.continuous.measurable hg.measurable,
   Measure.map_smul _ hi.continuous.measurable.aemeasurable,
   hi.measurableEmbedding.map_comap] at hmap
 have he : c • μ.restrict (H : Set Kˣ) = (c : ENNReal) • μ.restrict (H : Set Kˣ) := by ext s hs; simp
 have hr : Set.range H.subtype = (H : Set Kˣ) := by ext x; simp
 rw [hr, he, hscalar] at hmap
 exact hmap

end
end DedekindZetaZeroFree.KPCubicHaarTransport

end

section

namespace DedekindZetaZeroFree
namespace KPCubicHaar

noncomputable section
open MeasureTheory ValuativeRel KPCubicUnitIndices

def abs (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℝ := by
  classical
  exact if x = 0 then 0 else
    (KPCubicUnitIndices.residueCard K : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x))

def ball (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (y : K) (r : ℝ) : Set K :=
  {x | abs K (x - y) < r}

def multiplicativeHaar (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) : Measure Kˣ :=
  Measure.comap (fun x : Kˣ => (x : K))
    (dx.withDensity (fun x => ENNReal.ofReal ((abs K x)⁻¹)))

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]

@[simp] theorem abs_zero : abs K 0 = 0 := by simp [abs]
@[simp] theorem abs_one : abs K 1 = 1 := by simp [abs]
theorem abs_pos {x : K} (hx : x ≠ 0) : 0 < abs K x := by
  have hq : (0 : ℝ) < residueCard K := by exact_mod_cast (two_le_residueCard K).trans_lt' (by decide)
  simp only [abs, if_neg hx]
  exact zpow_pos hq _

@[simp] theorem abs_mul (x y : K) : abs K (x*y) = abs K x * abs K y := by
  by_cases hx : x = 0
  · subst x; simp
  by_cases hy : y = 0
  · subst y; simp
  have hvx : valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvy : valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (valuation K x) ≠ 0 := by simpa [e] using hvx
  have hey : e (valuation K y) ≠ 0 := by simpa [e] using hvy
  simp only [abs, if_neg hx, if_neg hy, if_neg (mul_ne_zero hx hy), map_mul]
  rw [WithZero.log_mul hex hey, zpow_add₀]
  exact_mod_cast (show residueCard K ≠ 0 from by have := two_le_residueCard K; omega)
@[simp] theorem abs_inv (x : K) : abs K x⁻¹ = (abs K x)⁻¹ := by
  by_cases hx : x = 0
  · subst x; simp
  simp only [abs, if_neg hx, if_neg (inv_ne_zero hx), map_inv₀, WithZero.log_inv, zpow_neg]
@[simp] theorem abs_pow (x : K) (n : ℕ) : abs K (x ^ n) = abs K x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, abs_mul, ih, pow_succ]
theorem abs_lt_iff {x y : K} (hy : y ≠ 0) :
    abs K x < abs K y ↔ valuation K x < valuation K y := by
  by_cases hx : x = 0
  · subst x
    simp only [abs_zero, map_zero]
    exact iff_of_true (abs_pos K hy) ((Valuation.ne_zero_iff _).mpr hy).bot_lt
  have hvx : valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hvy : valuation K y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hex : e (valuation K x) ≠ 0 := by simpa [e] using hvx
  have hey : e (valuation K y) ≠ 0 := by simpa [e] using hvy
  have hq : (1 : ℝ) < residueCard K := by exact_mod_cast (two_le_residueCard K)
  simp only [abs, if_neg hx, if_neg hy, zpow_lt_zpow_iff_right₀ hq]
  change WithZero.log (e (valuation K x)) < WithZero.log (e (valuation K y)) ↔ _
  rw [← e.toOrderIso.lt_iff_lt]
  change WithZero.log (e (valuation K x)) < WithZero.log (e (valuation K y)) ↔
    e (valuation K x) < e (valuation K y)
  conv_rhs => rw [← WithZero.exp_log hex, ← WithZero.exp_log hey]
  exact WithZero.exp_lt_exp.symm

theorem ball_nonzero_constant_abs (y : K) (hy : y ≠ 0) :
    ∀ x ∈ ball K y (abs K y), x ≠ 0 ∧ abs K x = abs K y := by
  intro x hx
  have hlt : valuation K (x-y) < valuation K y := (abs_lt_iff K hy).mp hx
  have hval : valuation K x = valuation K y := by
    simpa only [sub_add_cancel] using (valuation K).map_add_eq_of_lt_right hlt
  have hne : x ≠ 0 := by
    intro hzero
    have : valuation K y = 0 := by simpa [hzero] using hval.symm
    exact ((Valuation.ne_zero_iff _).mpr hy) this
  refine ⟨hne, ?_⟩
  simp only [abs, if_neg hne, if_neg hy, hval]

theorem ball_abs_isOpen (y : K) (hy : y ≠ 0) : IsOpen (ball K y (abs K y)) := by
  have hset : ball K y (abs K y) =
      (fun x : K => x-y) ⁻¹' {x | (valuation K).restrict x < (valuation K).restrict y} := by
    ext x
    change abs K (x-y) < abs K y ↔ _
    rw [abs_lt_iff K hy]
    exact (valuation K).restrict_lt_iff.symm
  rw [hset]
  exact ((valuation K).isOpen_ball _).preimage (continuous_id.sub continuous_const)
theorem abs_units_locallyConstant : IsLocallyConstant (fun x : Kˣ => abs K (x : K)) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Units.val ⁻¹' ball K (x : K) (abs K (x : K)),
    (ball_abs_isOpen K (x : K) x.ne_zero).preimage Units.continuous_val, ?_, ?_⟩
  · change abs K ((x : K) - (x : K)) < abs K (x : K)
    simpa using abs_pos K x.ne_zero
  · intro y hy
    exact (ball_nonzero_constant_abs K (x : K) x.ne_zero (y : K) hy).2

theorem fieldCubes_finiteIndex :
    (powMonoidHom (α := Kˣ) 3).range.FiniteIndex := by
  haveI : Finite (Kˣ ⧸ (powMonoidHom 3).range) :=
    ClassFieldTheory.powerClassGroup_finite K ⟨3, by decide⟩ (by norm_num)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem cubeUnits_eq_comap : cubeUnits K =
    (powMonoidHom (α := Kˣ) 3).range.comap (Units.map (Integers K).subtype.toMonoidHom) := by
  let f : (Integers K)ˣ →* Kˣ := Units.map (Integers K).subtype.toMonoidHom
  have hf : Function.Injective f := Units.map_injective Subtype.val_injective
  ext u
  change (∃ t : (Integers K)ˣ, t ^ 3 = u) ↔ ∃ t : Kˣ, t ^ 3 = f u
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨f t, (map_pow f t 3).symm⟩
  · rintro ⟨t, ht⟩
    have hvu : valuation K ((f u : Kˣ) : K) = 1 :=
      (Valuation.integer.integers (valuation K)).one_of_isUnit u.isUnit
    have hvt : valuation K (t : K) = 1 := by
      have hp : valuation K (t : K) ^ 3 = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, ht, hvu]
      exact (pow_eq_one_iff_of_nonneg zero_le (by decide)).mp hp
    let tO : Integers K := ⟨(t : K), hvt.le⟩
    have hunit : IsUnit tO :=
      (Valuation.integer.integers (valuation K)).isUnit_of_one' hvt
    have hft : f hunit.unit = t := by
      apply Units.ext
      change (↑(hunit.unit : Integers K) : K) = (t : K)
      rw [hunit.unit_spec]
    refine ⟨hunit.unit, hf ?_⟩
    rw [map_pow, hft, ht]

theorem cubeUnits_finiteIndex : (cubeUnits K).FiniteIndex := by
  haveI := fieldCubes_finiteIndex K
  rw [cubeUnits_eq_comap]
  infer_instance

theorem cubeKernel_eq_rootsOfUnity :
    (powMonoidHom (α := Kˣ) 3).ker = rootsOfUnity 3 K := by
  ext x
  simp [MonoidHom.mem_ker, rootsOfUnity, powMonoidHom_apply]

theorem card_cubeRoots (ζ : Integers K) (hζ : IsPrimitiveRoot ζ 3) :
    Nat.card (rootsOfUnity 3 K) = 3 := by
  have hzK : IsPrimitiveRoot (ζ : K) 3 :=
    hζ.map_of_injective (f := (valuation K).integer.subtype) Subtype.val_injective
  exact hzK.card_rootsOfUnity

open scoped WithZero in

theorem abs_uniformizer (π : K) (hπ : valuation K π = ValuativeRel.uniformizer K) :
    abs K π = (residueCard K : ℝ)⁻¹ := by
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact (ValuativeRel.uniformizer_pos (R := K)).ne' hπ.symm
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hu_ne : ValuativeRel.uniformizer K ≠ 0 := (ValuativeRel.uniformizer_pos (R := K)).ne'
  have hx_ne : e (ValuativeRel.uniformizer K) ≠ 0 := by simpa [e] using hu_ne
  have hx_lt : e (ValuativeRel.uniformizer K) < 1 := by
    rw [← map_one e]
    exact e.toOrderIso.lt_iff_lt.mpr (ValuativeRel.uniformizer_lt_one (R := K))
  have hlog : WithZero.log (e (ValuativeRel.uniformizer K)) = -1 := by
    refine le_antisymm ?_ ?_
    · have h : WithZero.log (e (ValuativeRel.uniformizer K)) < 0 := by
        have hh := hx_lt
        rw [← WithZero.exp_log hx_ne] at hh
        exact WithZero.exp_lt_one_iff.mp hh
      omega
    · rw [WithZero.le_log_iff_exp_le hx_ne]
      have h2 : e.symm (WithZero.exp (-1 : ℤ)) ≤ ValuativeRel.uniformizer K := by
        refine ValuativeRel.le_uniformizer_iff.mpr ?_
        rw [← map_one e.symm]
        exact e.symm.toOrderIso.lt_iff_lt.mpr
          (WithZero.exp_lt_one_iff.mpr (by norm_num : (-1 : ℤ) < 0))
      rw [← e.apply_symm_apply (WithZero.exp (-1 : ℤ))]
      exact e.toOrderIso.le_iff_le.mpr h2
  rw [abs, if_neg hπ0, hπ, hlog, zpow_neg_one]

end
end KPCubicHaar

open MeasureTheory KPCubicHaar KPCubicUnitIndices

theorem kp_rankone_cubic_haar_power
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ζ : Integers K) (hζ : IsPrimitiveRoot ζ 3) :
    (powMonoidHom (α := Kˣ) 3).ker = rootsOfUnity 3 K ∧
    Nat.card (rootsOfUnity 3 K) = 3 ∧
    (cubeUnits K).FiniteIndex ∧
    (powMonoidHom (α := Kˣ) 3).range.FiniteIndex ∧
    ((cubeUnits K).index : ℝ) = 3 / abs K (3 : K) ∧
    ((powMonoidHom (α := Kˣ) 3).range.index : ℝ) = 9 / abs K (3 : K) := by
  refine ⟨cubeKernel_eq_rootsOfUnity K, card_cubeRoots K ζ hζ,
    cubeUnits_finiteIndex K, fieldCubes_finiteIndex K, ?_, ?_⟩
  · exact KPCubicHaarTransport.unit_cube_index K ζ hζ
  · rw [KPCubicHaarTransport.field_cube_index K, Nat.cast_mul, Nat.cast_ofNat]
    rw [show ((cubeUnits K).index : ℝ) = 3 / abs K (3 : K) from
      KPCubicHaarTransport.unit_cube_index K ζ hζ]
    ring

theorem kp_rankone_cubic_haar_power_measure
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx (Integers K : Set K) = ENNReal.ofReal m) :
    (multiplicativeHaar K dx).IsHaarMeasure ∧
    multiplicativeHaar K dx {x : Kˣ | (x : K) ∈ Integers K ∧ ((x⁻¹ : Kˣ) : K) ∈ Integers K} =
      ENNReal.ofReal (m * (1 - (residueCard K : ℝ)⁻¹)) := by
  exact KPCubicHaarTransport.haar_structure_and_unit_mass K dx m hm hvol

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalFieldUnitMass
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeBaseMassSteps
open MeasureTheory ValuativeRel
open scoped Classical ENNReal
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

theorem normalized_unit_complement_mass (μ : Measure K) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation K).integer : Set K) = 1) :
    μ.real (((valuation K).integer : Set K) \ ((valuation K).integer.subtype ''
      (IsLocalRing.maximalIdeal (valuation K).integer : Set (valuation K).integer))) =
      1 - (IntrinsicHaarScaling.residueCard K : ℝ)⁻¹ := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  let R := (valuation K).integer
  let p : Set K := R.subtype '' (IsLocalRing.maximalIdeal R : Set R)
  have hp : p ⊆ (R : Set K) := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hclosed : IsClosed p := by
    apply (IsNonarchimedeanLocalField.isCompact_closedBall K 1).isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
    exact IsNoetherianRing.isClosed_ideal (IsLocalRing.maximalIdeal R)
  have hm : (IntrinsicHaarScaling.residueCard K : ℝ≥0∞) * μ p = 1 := by
    simpa [R, p, IntrinsicHaarScaling.residueCard, hμ] using
      IntrinsicHaarScaling.residue_index_measure K μ
  have hpvol : μ p = (IntrinsicHaarScaling.residueCard K : ℝ≥0∞)⁻¹ := by
    rw [← one_div]
    apply (ENNReal.eq_div_iff ?_ (ENNReal.natCast_ne_top _)).mpr
    · simpa using hm
    · exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField R)).ne'
  rw [measureReal_sdiff hp hclosed.measurableSet (by simpa [R, hμ]), measureReal_def,
    show μ (R : Set K) = 1 from hμ, ENNReal.toReal_one]
  change 1 - (μ p).toReal = _
  rw [hpvol, ENNReal.toReal_inv, ENNReal.toReal_natCast]
end DedekindZetaZeroFree.KPTameTransposeBaseMassSteps

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.OpenCellKernelData
section








open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
namespace DedekindZetaZeroFree.KPRankOneBruhatKernelTransport
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPRankOneShellContinuation
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
abbrev LocalField := q.adicCompletion F
abbrev Cover := KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)
abbrev RawCover := KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q)

instance coverTopology : TopologicalSpace (Cover F ζ hζ q) :=
  KPPGLLocalCover.finiteTopology F ζ hζ q
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)

instance coverTopologicalGroup : IsTopologicalGroup (Cover F ζ hζ q) :=
  (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.1

def signedWeylRaw : RawCover F ζ hζ q :=
  KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) (-1) *
    KPStandardLocalRootLifts.W F ζ hζ (Sum.inr q)

def signedWeyl : Cover F ζ hζ q :=
  KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) (signedWeylRaw F ζ hζ q)

def nLift (s : LocalField F q) : Cover F ζ hζ q :=
  KPPGLLocalCover.N F ζ hζ (Sum.inr q) s

def hLift (v : (LocalField F q)ˣ) : Cover F ζ hζ q :=
  KPPGLLocalCover.A F ζ hζ (Sum.inr q) (v ^ 2)

variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

structure Binding
    (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
    (P : Polarization T) where
  projection_eq : ∀ g : RawCover F ζ hζ q,
    A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) =
      Matrix.ProjGenLinGroup.mk g.g
  weyl_eq : A.liftedW = signedWeyl F ζ hζ q
  upper_eq : ∀ s : LocalField F q,
    (A.upperRoot (Multiplicative.ofAdd s) : Cover F ζ hζ q) = nLift F ζ hζ q s
  rootTorus : (LocalField F q)ˣ → H
  torus_eq : ∀ v, (A.torus (rootTorus v) : Cover F ζ hζ q) = hLift F ζ hζ q v
  coordinate_eq : ∀ v, A.coordinate (rootTorus v) = v ^ 2
  centralTorus : rootsOfUnity 3 F → H
  central_eq : ∀ e, (A.torus (centralTorus e) : Cover F ζ hζ q) =
    KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e
  central_coordinate : ∀ e, A.coordinate (centralTorus e) = 1
  eta : rootsOfUnity 3 F →* ℂˣ
  eta_injective : Function.Injective eta
  genuine : ∀ (ε : Sign) e (V : InducedModule P),
    (borelAction A P ε) (A.torus (centralTorus e)) V = (eta e : ℂ) • V

variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)

def openCoordinate (s : LocalField F q) : Cover F ζ hζ q :=
  (signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q s

def IsOpenCellSection (ε : Sign) (z : ℂ) (f : sectionSpace A P ε z) : Prop :=
  HasCompactSupport (fun s : LocalField F q => f.val (openCoordinate F ζ hζ q s)) ∧
    ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (s : LocalField F q), g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q s) →
      f.val g = 0

end
end DedekindZetaZeroFree.KPRankOneBruhatKernelTransport

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.Archimedean.TraceNormalization
section






noncomputable section
open scoped Classical FourierTransform SchwartzMap
open MeasureTheory NumberField

namespace DedekindZetaZeroFree
namespace PoissonArch

variable (F : Type) [Field F] [NumberField F]

abbrev Space := NumberField.mixedEmbedding.euclidean.mixedSpace F

def tracePairing (x y : Space F) : ℝ :=
  let x' := NumberField.mixedEmbedding.euclidean.toMixed F x
  let y' := NumberField.mixedEmbedding.euclidean.toMixed F y
  (∑ v, x'.1 v * y'.1 v) + 2 * ∑ v, (x'.2 v * y'.2 v).re

def traceAdapter : Space F ≃L[ℝ] Space F :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).trans
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr
      (ContinuousLinearEquiv.piCongrRight fun _ =>
        Units.mk0 (2 : ℝ) (by norm_num) • Complex.conjCLE)) |>.trans
    (NumberField.mixedEmbedding.euclidean.toMixed F).symm

def haarScalar : ℝ := (2 : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces F

def traceMeasure : Measure (Space F) := ENNReal.ofReal (haarScalar F) • volume

def traceFourier (f : Space F → ℂ) (y : Space F) : ℂ :=
  ∫ x, f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (tracePairing F x y : ℂ))
    ∂traceMeasure F

def fieldMul (a : F) (x : Space F) : Space F :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm
    (NumberField.mixedEmbedding F a * NumberField.mixedEmbedding.euclidean.toMixed F x)

def fieldModule (a : F) : ℝ :=
  (∏ v : {v : NumberField.InfinitePlace F // v.IsReal},
    |(NumberField.mixedEmbedding F a).1 v|) *
  ∏ v : {v : NumberField.InfinitePlace F // v.IsComplex},
    Complex.normSq ((NumberField.mixedEmbedding F a).2 v)

theorem traceAdapter_coordinates (y : Space F) :
    (NumberField.mixedEmbedding.euclidean.toMixed F (traceAdapter F y)).1 =
      (NumberField.mixedEmbedding.euclidean.toMixed F y).1 ∧
    (NumberField.mixedEmbedding.euclidean.toMixed F (traceAdapter F y)).2 =
      fun v => (2 : ℝ) • star ((NumberField.mixedEmbedding.euclidean.toMixed F y).2 v) := by
  simp [traceAdapter, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply]
  ext v
  simp [ContinuousLinearEquiv.piCongrRight_apply, ContinuousLinearEquiv.smul_apply]

theorem tracePairing_eq_inner (x y : Space F) :
    tracePairing F x y = inner ℝ x (traceAdapter F y) := by
  have h₁ := (traceAdapter_coordinates F y).1
  have h₂ := (traceAdapter_coordinates F y).2
  simp only [WithLp.prod_inner_apply, PiLp.inner_apply, Real.inner_apply]
  change tracePairing F x y =
    (∑ v, (NumberField.mixedEmbedding.euclidean.toMixed F x).1 v *
      (NumberField.mixedEmbedding.euclidean.toMixed F (traceAdapter F y)).1 v) +
    ∑ v, inner ℝ ((NumberField.mixedEmbedding.euclidean.toMixed F x).2 v)
      ((NumberField.mixedEmbedding.euclidean.toMixed F (traceAdapter F y)).2 v)
  simp only [tracePairing, h₁, h₂, inner_smul_right, Complex.inner,
    RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.star_def, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  ring

theorem haarScalar_pos : 0 < haarScalar F := by
  exact pow_pos (by norm_num) _

theorem traceFourier_eq_euclidean (f : 𝓢(Space F, ℂ)) (y : Space F) :
    traceFourier F f y = (haarScalar F : ℂ) * (𝓕 f) (traceAdapter F y) := by
  rw [traceFourier, traceMeasure, integral_smul_measure, ENNReal.toReal_ofReal
    (le_of_lt (haarScalar_pos F))]
  change (haarScalar F : ℂ) * _ = _
  congr 1
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp only [Circle.smul_def, Real.fourierChar_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [tracePairing_eq_inner]
  simp only [innerₗ_apply_apply, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  rw [mul_comm (f x)]
  congr 2 <;> ring

theorem traceFourier_schwartz (f : 𝓢(Space F, ℂ)) :
    ∃ g : 𝓢(Space F, ℂ), ∀ y, g y = traceFourier F f y := by
  refine ⟨(haarScalar F : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (traceAdapter F) (𝓕 f), ?_⟩
  intro y
  simpa using (traceFourier_eq_euclidean F f y).symm

private theorem integral_comp_equiv (A : Space F ≃L[ℝ] Space F)
    (g : Space F → ℂ) :
    (∫ x, g (A x)) = |(LinearMap.det A.toLinearMap)⁻¹| • ∫ x, g x := by
  have hdet : LinearMap.det A.toLinearMap ≠ 0 :=
    (A.toLinearEquiv.isUnit_det').ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Space F)) hdet
  have hi := integral_map_equiv (μ := (volume : Measure (Space F))) A.toHomeomorph.toMeasurableEquiv g
  rw [show Measure.map A.toHomeomorph.toMeasurableEquiv volume =
    Measure.map A.toLinearMap volume from rfl, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hi
  exact hi.symm

def fieldEquiv (a : Fˣ) : Space F ≃L[ℝ] Space F :=
  ((NumberField.mixedEmbedding.euclidean.toMixed F).trans
    ((ContinuousLinearEquiv.piCongrRight fun v : {v : NumberField.InfinitePlace F // v.IsReal} =>
      ContinuousLinearEquiv.unitsEquivAut ℝ (a.map (v.val.embedding_of_isReal v.prop))).prodCongr
      (ContinuousLinearEquiv.piCongrRight fun v : {v : NumberField.InfinitePlace F // v.IsComplex} =>
        (ContinuousLinearEquiv.unitsEquivAut ℂ (a.map v.val.embedding)).restrictScalars ℝ))).trans
    (NumberField.mixedEmbedding.euclidean.toMixed F).symm

private theorem fieldEquiv_apply (a : Fˣ) (x : Space F) :
    fieldEquiv F a x = fieldMul F (a : F) x := by
  apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  simp only [fieldEquiv, fieldMul, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.prodCongr_apply]
  ext v <;> simp [ContinuousLinearEquiv.piCongrRight_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]

private theorem complex_mul_det (z : ℂ) :
    LinearMap.det ((LinearMap.mulLeft ℂ z).restrictScalars ℝ) = Complex.normSq z := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Matrix.det_fin_two, Complex.normSq_apply, LinearMap.restrictScalars_apply,
    LinearMap.mulLeft_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring

private theorem fieldEquiv_abs_det (a : Fˣ) :
    |LinearMap.det (fieldEquiv F a).toLinearMap| = fieldModule F (a : F) := by
  let R : {v : NumberField.InfinitePlace F // v.IsReal} → ℝ →ₗ[ℝ] ℝ :=
    fun v => LinearMap.mulLeft ℝ ((NumberField.mixedEmbedding F (a : F)).1 v)
  let C : {v : NumberField.InfinitePlace F // v.IsComplex} → ℂ →ₗ[ℝ] ℂ :=
    fun v => (LinearMap.mulLeft ℂ ((NumberField.mixedEmbedding F (a : F)).2 v)).restrictScalars ℝ
  have he : (fieldEquiv F a).toLinearMap =
    (NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearMap.comp
      (((LinearMap.pi fun v => (R v).comp (LinearMap.proj v)).prodMap
        (LinearMap.pi fun v => (C v).comp (LinearMap.proj v))).comp
          (NumberField.mixedEmbedding.euclidean.toMixed F).toLinearMap) := by
    ext x
    apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
    change (NumberField.mixedEmbedding.euclidean.toMixed F) (fieldEquiv F a x) = _
    rw [fieldEquiv_apply]
    simp only [fieldMul, LinearMap.prodMap_apply, ContinuousLinearEquiv.coe_coe,
      LinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    ext v <;> simp [R, C, mul_comm]
  rw [he, ContinuousLinearEquiv.toLinearEquiv_symm]
  have hd := LinearMap.det_conj
    ((LinearMap.pi fun v => (R v).comp (LinearMap.proj v)).prodMap
      (LinearMap.pi fun v => (C v).comp (LinearMap.proj v)))
    (NumberField.mixedEmbedding.euclidean.toMixed F).toLinearEquiv.symm
  simp only [LinearEquiv.symm_symm] at hd
  rw [hd, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, abs_mul]
  simp only [R, C, LinearMap.det_mulLeft, complex_mul_det, Finset.abs_prod,
    abs_of_nonneg (Finset.prod_nonneg fun v _ => Complex.normSq_nonneg _), fieldModule]

private theorem fieldPairing_scale (a : Fˣ) (x y : Space F) :
    tracePairing F (fieldEquiv F a x) (fieldMul F ((a⁻¹ : Fˣ) : F) y) =
      tracePairing F x y := by
  have hh : NumberField.mixedEmbedding F (a : F) *
      NumberField.mixedEmbedding F ((a⁻¹ : Fˣ) : F) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [fieldEquiv_apply, tracePairing, fieldMul,
    ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro v hv
    have h := congrArg (fun z => z.1 v) hh
    simp only [Prod.fst_mul, Pi.mul_apply, Prod.fst_one, Pi.one_apply] at h ⊢
    rw [mul_mul_mul_comm, h, one_mul]
  · congr 1
    apply Finset.sum_congr rfl
    intro v hv
    have h := congrArg (fun z => z.2 v) hh
    simp only [Prod.snd_mul, Pi.mul_apply, Prod.snd_one, Pi.one_apply] at h ⊢
    rw [mul_mul_mul_comm, h, one_mul]

theorem traceFourier_field_scale (f : 𝓢(Space F, ℂ)) (a : Fˣ) (y : Space F) :
    traceFourier F (fun x => f (fieldMul F (a : F) x)) y =
      ((fieldModule F (a : F))⁻¹ : ℂ) *
        traceFourier F f (fieldMul F ((a⁻¹ : Fˣ) : F) y) := by
  have h := integral_comp_equiv F (fieldEquiv F a)
    (fun x => f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      (tracePairing F x (fieldMul F ((a⁻¹ : Fˣ) : F) y) : ℂ)))
  simp only [fieldPairing_scale, abs_inv, fieldEquiv_abs_det] at h
  simp only [fieldEquiv_apply] at h
  unfold traceFourier traceMeasure
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt (haarScalar_pos F))]
  rw [h]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  ring

end PoissonArch
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.FractionalIdealTraceDual
section






noncomputable section
open scoped Classical nonZeroDivisors
open NumberField

namespace DedekindZetaZeroFree
namespace PoissonArch

variable (F : Type) [Field F] [NumberField F]

abbrev NonzeroFractionalIdeal := (FractionalIdeal (RingOfIntegers F)⁰ F)ˣ

def minkowskiEmbedding : F →+ Space F :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm.toAddMonoidHom.comp
    (NumberField.mixedEmbedding F).toAddMonoidHom

def idealLattice (I : NonzeroFractionalIdeal F) : Submodule ℤ (Space F) :=
  ZLattice.comap ℝ (NumberField.mixedEmbedding.idealLattice F I)
    (NumberField.mixedEmbedding.euclidean.toMixed F).toLinearMap

instance idealLattice_discrete (I : NonzeroFractionalIdeal F) :
    DiscreteTopology (idealLattice F I) := by
  unfold idealLattice
  infer_instance

instance idealLattice_isZLattice (I : NonzeroFractionalIdeal F) :
    IsZLattice ℝ (idealLattice F I) := by
  unfold idealLattice
  infer_instance

theorem mem_idealLattice (I : NonzeroFractionalIdeal F) (y : Space F) :
    y ∈ idealLattice F I ↔
      ∃ x : F, x ∈ (I : FractionalIdeal (RingOfIntegers F)⁰ F) ∧
        minkowskiEmbedding F x = y := by
  change NumberField.mixedEmbedding.euclidean.toMixed F y ∈
    NumberField.mixedEmbedding.idealLattice F I ↔ _
  rw [NumberField.mixedEmbedding.mem_idealLattice]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  exact ((NumberField.mixedEmbedding.euclidean.toMixed F).symm_apply_eq).symm

def codifferentIdeal : NonzeroFractionalIdeal F :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (RingOfIntegers F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

theorem codifferentIdeal_eq_inv_different :
    (codifferentIdeal F : FractionalIdeal (RingOfIntegers F)⁰ F) =
      (differentIdeal ℤ (RingOfIntegers F) :
        FractionalIdeal (RingOfIntegers F)⁰ F)⁻¹ := by
  rw [coeIdeal_differentIdeal ℤ ℚ F]
  simp [codifferentIdeal]

def idealTraceDual (I : NonzeroFractionalIdeal F) : Set (Space F) :=
  {y | ∀ x : F, x ∈ (I : FractionalIdeal (RingOfIntegers F)⁰ F) →
    tracePairing F (minkowskiEmbedding F x) y ∈ Set.range (fun n : ℤ => (n : ℝ))}

private theorem trace_embedding (x z : F) :
    tracePairing F (minkowskiEmbedding F x) (minkowskiEmbedding F z) =
      (Algebra.trace ℚ F (x * z) : ℝ) := by
  have ht := trace_eq_sum_embeddings (K := ℚ) (L := F) ℂ (x := x * z)
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ => φ (x*z))
    (fun σ => σ (x*z)) (fun φ => rfl)] at ht
  rw [← Fintype.sum_equiv (mixedEmbedding.indexEquiv F)
    (fun i => mixedEmbedding.indexEquiv F i (x*z)) (fun φ => φ (x*z))
    (fun i => rfl)] at ht
  have ht' := congrArg Complex.re ht
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    mixedEmbedding.indexEquiv_apply_isReal, mixedEmbedding.indexEquiv_apply_isComplex_fst,
    mixedEmbedding.indexEquiv_apply_isComplex_snd, map_mul, ComplexEmbedding.conjugate_coe_eq,
    map_sum, Complex.add_re, Complex.conj_re, Complex.ratCast_re] at ht'
  have hr (w : {w : InfinitePlace F // w.IsReal}) (a : F) :
      (w.val.embedding a).re = InfinitePlace.embedding_of_isReal w.prop a ∧
      (w.val.embedding a).im = 0 := by
    constructor
    · exact (congrArg Complex.re (InfinitePlace.embedding_of_isReal_apply w.prop a)).symm
    · simpa only [Complex.ofReal_im] using
        (congrArg Complex.im (InfinitePlace.embedding_of_isReal_apply w.prop a)).symm
  simpa [tracePairing, minkowskiEmbedding, AddMonoidHom.comp_apply,
    mixedEmbedding, (hr _ _).1, (hr _ _).2,
    Finset.sum_add_distrib, ← two_mul, Finset.mul_sum] using ht'.symm
private theorem trace_dual_rational (I : NonzeroFractionalIdeal F) (y : Space F)
    (hy : y ∈ idealTraceDual F I) : ∃ z : F, minkowskiEmbedding F z = y := by
  let b := basisOfFractionalIdeal F I
  have hb (i : Module.Free.ChooseBasisIndex ℤ I) : b i ∈ (I : FractionalIdeal (RingOfIntegers F)⁰ F) := by
    apply (mem_span_basisOfFractionalIdeal (K := F)).mp
    exact Submodule.subset_span ⟨i, rfl⟩
  choose n hn using fun i => hy (b i) (hb i)
  let z : F := ∑ i, (n i : ℚ) • b.traceDual i
  refine ⟨z, (traceAdapter F).injective ?_⟩
  let B := (mixedEmbedding.fractionalIdealLatticeBasis F I).map
    (mixedEmbedding.euclidean.toMixed F).symm.toLinearEquiv
  apply InnerProductSpace.ext_inner_left_basis B
  intro i
  simp only [B, Module.Basis.map_apply, mixedEmbedding.fractionalIdealLatticeBasis_apply]
  change inner ℝ (minkowskiEmbedding F (b i)) (traceAdapter F (minkowskiEmbedding F z)) =
    inner ℝ (minkowskiEmbedding F (b i)) (traceAdapter F y)
  rw [← tracePairing_eq_inner, ← tracePairing_eq_inner, trace_embedding]
  rw [← hn i]
  dsimp [z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    b.trace_mul_traceDual, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Rat.cast_intCast]
private theorem trace_integral_iff (q : ℚ) :
    (q : ℝ) ∈ Set.range (fun n : ℤ => (n : ℝ)) ↔
      q ∈ (algebraMap ℤ ℚ).range := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change (n : ℚ) = q
    change (n : ℝ) = (q : ℝ) at hn
    exact_mod_cast hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change (n : ℚ) = q at hn
    change (n : ℝ) = (q : ℝ)
    exact_mod_cast hn

theorem idealTraceDual_eq (I : NonzeroFractionalIdeal F) :
    idealTraceDual F I = (idealLattice F (codifferentIdeal F * I⁻¹) : Set (Space F)) := by
  have hc : ((codifferentIdeal F * I⁻¹ : NonzeroFractionalIdeal F) :
      FractionalIdeal (RingOfIntegers F)⁰ F) = FractionalIdeal.dual ℤ ℚ I := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, codifferentIdeal, Units.val_mk0]
    exact (FractionalIdeal.dual_eq_mul_inv ℤ ℚ (I : FractionalIdeal (RingOfIntegers F)⁰ F)).symm
  ext y
  rw [SetLike.mem_coe, mem_idealLattice]
  simp only [hc]
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := trace_dual_rational F I y hy
    refine ⟨z, ?_, rfl⟩
    rw [FractionalIdeal.mem_dual (Units.ne_zero I)]
    intro x hx
    rw [Algebra.traceForm_apply, mul_comm, ← trace_integral_iff]
    rw [← trace_embedding]
    exact hy x hx
  · rintro ⟨z, hz, rfl⟩
    rw [FractionalIdeal.mem_dual (Units.ne_zero I)] at hz
    intro x hx
    rw [trace_embedding, trace_integral_iff, mul_comm]
    exact hz x hx

end PoissonArch
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.ArchimedeanAdditiveCharacters
section







noncomputable section
open scoped Classical
namespace DedekindZetaZeroFree.PoissonArch
variable (F : Type) [Field F] [NumberField F]
def infiniteAdeleCoordinates : NumberField.InfiniteAdeleRing F ≃+ Space F :=
  (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toAddEquiv.trans
    (NumberField.mixedEmbedding.euclidean.toMixed F).symm.toLinearEquiv.toAddEquiv

instance infiniteAdeleRealModule : Module ℝ (NumberField.InfiniteAdeleRing F) :=
  (infiniteAdeleCoordinates F).module ℝ

def infiniteAdeleMixedHomeomorph :
    NumberField.InfiniteAdeleRing F ≃ₜ NumberField.mixedEmbedding.mixedSpace F :=
  (Homeomorph.piEquivPiSubtypeProd (fun v : NumberField.InfinitePlace F => v.IsReal)
    (fun v => v.Completion)).trans
    (Homeomorph.prodCongr
      (Homeomorph.piCongrRight fun v =>
        (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph)
      ((Homeomorph.piCongrRight fun v =>
        (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph).trans
        (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
          (Equiv.subtypeEquivRight fun _ =>
            NumberField.InfinitePlace.not_isReal_iff_isComplex))))

def infiniteAdeleToSpace : NumberField.InfiniteAdeleRing F ≃L[ℝ] Space F :=
  { (infiniteAdeleCoordinates F).linearEquiv ℝ with
    continuous_toFun :=
      (NumberField.mixedEmbedding.euclidean.toMixed F).symm.continuous.comp
        (infiniteAdeleMixedHomeomorph F).continuous
    continuous_invFun :=
      (infiniteAdeleMixedHomeomorph F).symm.continuous.comp
        (NumberField.mixedEmbedding.euclidean.toMixed F).continuous }

theorem infiniteAdeleToSpace_coordinates (x : NumberField.InfiniteAdeleRing F) :
    NumberField.mixedEmbedding.euclidean.toMixed F (infiniteAdeleToSpace F x) =
      NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F x := by
  change (NumberField.mixedEmbedding.euclidean.toMixed F)
    ((NumberField.mixedEmbedding.euclidean.toMixed F).symm
      (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F x)) = _
  exact (NumberField.mixedEmbedding.euclidean.toMixed F).apply_symm_apply _
end DedekindZetaZeroFree.PoissonArch

namespace DedekindZetaZeroFree

private theorem arch_character_inner
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (χ : AddChar E Circle) (hχ : Continuous χ) :
    ∃! z : E, ∀ x : E, χ x = Real.fourierChar (inner ℝ x z) := by
  obtain ⟨g, ⟨hg0, hgexp⟩, hguniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨χ, hχ⟩ 0 0 (by simp)
  have hgexp' (x : E) : Circle.exp (g x) = χ x := congr_fun hgexp x
  have hgadd (x y : E) : g (x + y) = g x + g y := by
    let H : C(E, ℝ) := ⟨fun t => g (x + t) - g x, by fun_prop⟩
    have hH : H = g := hguniq H ⟨by simp [H], ?_⟩
    · have := DFunLike.congr_fun hH y
      dsimp [H] at this
      linarith
    · funext t
      dsimp [H]
      rw [Circle.exp_sub, hgexp', hgexp', χ.map_add_eq_mul]
      simp
  let G : E →+ ℝ := { toFun := g, map_zero' := hg0, map_add' := hgadd }
  let L : E →L[ℝ] ℝ :=
    { toFun := fun x => g x / (2 * Real.pi)
      map_add' := by intro x y; simp [hgadd, add_div]
      map_smul' := by
        intro r x
        have h := map_real_smul G g.continuous r x
        change g (r • x) = r * g x at h
        simp [h, mul_div_assoc]
      cont := by fun_prop }
  let z := (InnerProductSpace.toDual ℝ E).symm L
  have hz (x : E) : inner ℝ x z = L x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨z, ?_, ?_⟩
  · intro x
    rw [hz, Real.fourierChar_apply', ← hgexp']
    congr 1
    dsimp [L]
    field_simp
  · intro w hw
    let H : C(E, ℝ) := ⟨fun x => 2 * Real.pi * inner ℝ x w, by fun_prop⟩
    have hH : H = g := hguniq H ⟨by simp [H], ?_⟩
    · apply (InnerProductSpace.toDual ℝ E).injective
      ext x
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm x w, real_inner_comm x z, hz]
      have hx := DFunLike.congr_fun hH x
      dsimp [H, L] at hx ⊢
      apply (eq_div_iff (by positivity : 2 * Real.pi ≠ 0)).2
      simpa [mul_comm] using hx
    · funext x
      exact (hw x).symm

theorem kp_additive_arch_character
    (F : Type) [Field F] [NumberField F]
    (χ : AddChar (PoissonArch.Space F) Circle) (hχ : Continuous χ) :
    ∃! y : PoissonArch.Space F, ∀ x : PoissonArch.Space F,
      χ x = Real.fourierChar (PoissonArch.tracePairing F x y) := by
  obtain ⟨z, hz, huniq⟩ := arch_character_inner (PoissonArch.Space F) χ hχ
  refine ⟨(PoissonArch.traceAdapter F).symm z, ?_, ?_⟩
  · intro x
    simpa [PoissonArch.tracePairing_eq_inner] using hz x
  · intro y hy
    apply (PoissonArch.traceAdapter F).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact huniq _ (by simpa [PoissonArch.tracePairing_eq_inner] using hy)

theorem kp_additive_infinite_adele_character
    (F : Type) [Field F] [NumberField F]
    (χ : AddChar (NumberField.InfiniteAdeleRing F) Circle) (hχ : Continuous χ) :
    ∃! y : NumberField.InfiniteAdeleRing F, ∀ x : NumberField.InfiniteAdeleRing F,
      χ x = Real.fourierChar (PoissonArch.tracePairing F
        (PoissonArch.infiniteAdeleToSpace F x) (PoissonArch.infiniteAdeleToSpace F y)) := by
  let e := PoissonArch.infiniteAdeleToSpace F
  let ψ := χ.compAddMonoidHom e.symm.toLinearEquiv.toAddMonoidHom
  have hψ : Continuous ψ := hχ.comp e.symm.continuous
  obtain ⟨z, hz, huniq⟩ := kp_additive_arch_character F ψ hψ
  refine ⟨e.symm z, ?_, ?_⟩
  · intro x
    simpa [ψ, e] using hz (e x)
  · intro y hy
    apply e.injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    apply huniq
    intro x
    simpa [ψ, e] using hy (e.symm x)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.ArchimedeanTraceClassification
section







noncomputable section
open scoped Classical InnerProductSpace
open Additive Multiplicative
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPArchTrace

variable (F : Type) [Field F] [NumberField F]

abbrev FractionalOIdeal := FractionalIdeal (nonZeroDivisors (RingOfIntegers F)) F

def embedding (a : F) : PoissonArch.Space F :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm (NumberField.mixedEmbedding F a)

def inverseDifferent : FractionalOIdeal F :=
  (↑(differentIdeal ℤ (RingOfIntegers F)) : FractionalOIdeal F)⁻¹

theorem character_parameter_mem_inverseDifferent
    (I : FractionalOIdeal F) (hI : I ≠ 0)
    (χ : AddChar (PoissonArch.Space F) Circle) (hχ : Continuous χ)
    (y : PoissonArch.Space F)
    (hy : ∀ x, χ x = Circle.exp (2 * Real.pi * PoissonArch.tracePairing F x y))
    (hIχ : ∀ a : F, a ∈ I → χ (embedding F a) = 1) :
    y ∈ embedding F '' (↑(inverseDifferent F * I⁻¹) : Set F) := by
  let J : PoissonArch.NonzeroFractionalIdeal F := Units.mk0 I hI
  have hydual : y ∈ PoissonArch.idealTraceDual F J := by
    intro a ha
    have hexp : Circle.exp (2 * Real.pi * PoissonArch.tracePairing F
        (PoissonArch.minkowskiEmbedding F a) y) = 1 := by
      exact (hy (embedding F a)).symm.trans (hIχ a ha)
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hexp
    refine ⟨n, ?_⟩
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    apply (mul_left_cancel₀ hpi)
    simpa [mul_comm] using hn.symm
  rw [PoissonArch.idealTraceDual_eq] at hydual
  obtain ⟨a, ha, rfl⟩ := (PoissonArch.mem_idealLattice F _ y).mp hydual
  refine ⟨a, ?_, rfl⟩
  change a ∈ inverseDifferent F * I⁻¹
  simpa only [Units.val_mul, Units.val_inv_eq_inv_val,
    PoissonArch.codifferentIdeal_eq_inv_different, J, Units.val_mk0,
    inverseDifferent] using ha

def infiniteToSpace (x : InfiniteAdeleRing F) : PoissonArch.Space F :=
  (NumberField.mixedEmbedding.euclidean.toMixed F).symm
    (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F x)

private theorem infiniteToSpace_eq (x : InfiniteAdeleRing F) :
    infiniteToSpace F x = PoissonArch.infiniteAdeleToSpace F x := by
  apply (NumberField.mixedEmbedding.euclidean.toMixed F).injective
  rw [PoissonArch.infiniteAdeleToSpace_coordinates]
  exact (NumberField.mixedEmbedding.euclidean.toMixed F).apply_symm_apply _

def infiniteTracePairing (x y : InfiniteAdeleRing F) : ℝ :=
  PoissonArch.tracePairing F (infiniteToSpace F x) (infiniteToSpace F y)

theorem infinite_character_classification
    (χ : AddChar (InfiniteAdeleRing F) Circle) (hχ : Continuous χ) :
    ∃! y : InfiniteAdeleRing F,
      ∀ x, χ x = Circle.exp (2 * Real.pi * infiniteTracePairing F x y) := by
  simpa only [Real.fourierChar_apply', infiniteTracePairing, infiniteToSpace_eq] using
    kp_additive_infinite_adele_character F χ hχ

theorem infinite_character_parameter_mem_inverseDifferent
    (I : FractionalOIdeal F) (hI : I ≠ 0)
    (χ : AddChar (InfiniteAdeleRing F) Circle) (hχ : Continuous χ)
    (y : InfiniteAdeleRing F)
    (hy : ∀ x, χ x = Circle.exp (2 * Real.pi * infiniteTracePairing F x y))
    (hIχ : ∀ a : F, a ∈ I → χ (algebraMap F (InfiniteAdeleRing F) a) = 1) :
    y ∈ (algebraMap F (InfiniteAdeleRing F)) ''
      (↑(inverseDifferent F * I⁻¹) : Set F) := by
  let e := PoissonArch.infiniteAdeleToSpace F
  let ψ := χ.compAddMonoidHom e.symm.toLinearEquiv.toAddMonoidHom
  have hψ : Continuous ψ := hχ.comp e.symm.continuous
  have hdiag (a : F) : e (algebraMap F (InfiniteAdeleRing F) a) = embedding F a := by
    rw [← infiniteToSpace_eq]
    unfold infiniteToSpace embedding
    rw [NumberField.InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have hψy : ∀ x, ψ x = Circle.exp (2 * Real.pi * PoissonArch.tracePairing F x (e y)) := by
    intro x
    change χ (e.symm x) = _
    simpa only [infiniteTracePairing, infiniteToSpace_eq, e,
      ContinuousLinearEquiv.apply_symm_apply] using hy (e.symm x)
  have hψI : ∀ a : F, a ∈ I → ψ (embedding F a) = 1 := by
    intro a ha
    change χ (e.symm (embedding F a)) = 1
    rw [← hdiag, ContinuousLinearEquiv.symm_apply_apply]
    exact hIχ a ha
  obtain ⟨a, ha, hea⟩ := character_parameter_mem_inverseDifferent F I hI ψ hψ (e y) hψy hψI
  refine ⟨a, ha, ?_⟩
  apply e.injective
  exact (hdiag a).trans hea

end DedekindZetaZeroFree.KPArchTrace

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.PrincipalAdeleDiscreteness
section







noncomputable section

namespace DedekindZetaZeroFree.KPAdelicDiagonal

open NumberField
open KPAdelicTopology

variable (F : Type) [Field F] [NumberField F]

abbrev principalSubgroup : AddSubgroup (Adeles F) :=
  AdeleRing.principalSubgroup (RingOfIntegers F) F

def diagonalAddEquiv : F ≃+ principalSubgroup F :=
  AddMonoidHom.ofInjective
    (f := (algebraMap F (Adeles F)).toAddMonoidHom)
    (AdeleRing.algebraMap_injective (RingOfIntegers F) F)

theorem exists_open_diag_preimage_zero :
    ∃ U : Set (Adeles F), IsOpen U ∧ (0 : Adeles F) ∈ U ∧
      (algebraMap F (Adeles F)) ⁻¹' U = ({0} : Set F) := by
  classical
  let L := mixedEmbedding.integerLattice F
  obtain ⟨W, hW, hWL⟩ :=
    (isOpen_induced_iff.mp (isOpen_discrete ({0} : Set L)))
  have hW0 : (0 : mixedEmbedding.mixedSpace F) ∈ W := by
    have h : (0 : L) ∈ Subtype.val ⁻¹' W := by
      rw [hWL]
      exact Set.mem_singleton 0
    exact h
  have hc : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
        (continuous_apply v.1)
    · apply continuous_pi
      intro v
      exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply v.1)
  let U : Set (Adeles F) :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace F ⁻¹' W) ×ˢ
      (integralAdeles F : Set (FiniteAdeles F))
  refine ⟨U, (hW.preimage hc).prod (integralAdeles_isOpen F), ?_, ?_⟩
  · constructor
    · change InfiniteAdeleRing.ringEquiv_mixedSpace F 0 ∈ W
      simpa only [map_zero] using hW0
    · exact (integralAdeles F).zero_mem
  · ext x
    constructor
    · intro hx
      have hfinite : ∀ v : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers F),
          v.valuation F x ≤ 1 := by
        intro v
        have hv := hx.2 v
        change (x : v.adicCompletion F) ∈ v.adicCompletionIntegers F at hv
        simpa only [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
          IsDedekindDomain.HeightOneSpectrum.adicCompletion.valued_coe] using hv
      obtain ⟨r, hr⟩ :=
        IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x hfinite
      have hL : mixedEmbedding F x ∈ L := by
        exact ⟨r, congrArg (mixedEmbedding F) hr⟩
      have hsmall : mixedEmbedding F x ∈ W := by
        rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        exact hx.1
      have hz : (⟨mixedEmbedding F x, hL⟩ : L) = 0 := by
        have hm : (⟨mixedEmbedding F x, hL⟩ : L) ∈ Subtype.val ⁻¹' W := hsmall
        rwa [hWL, Set.mem_singleton_iff] at hm
      apply Set.mem_singleton_iff.mpr
      apply NumberField.mixedEmbedding_injective
      simpa using congrArg Subtype.val hz
    · intro hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      simp only [Set.mem_preimage, map_zero]
      constructor
      · change InfiniteAdeleRing.ringEquiv_mixedSpace F 0 ∈ W
        simpa only [map_zero] using hW0
      · exact (integralAdeles F).zero_mem

theorem principalSubgroup_discrete : DiscreteTopology (principalSubgroup F) := by
  obtain ⟨U, hU, hU0, hdiag⟩ := exists_open_diag_preimage_zero F
  apply discreteTopology_of_isOpen_singleton_zero
  have heq : (Subtype.val : principalSubgroup F → Adeles F) ⁻¹' U = {0} := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx⟩ := a.property
      have hx0 : x = 0 := by
        have hm : x ∈ (algebraMap F (Adeles F)) ⁻¹' U := by
          change algebraMap F (Adeles F) x ∈ U
          rwa [hx]
        rwa [hdiag, Set.mem_singleton_iff] at hm
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      change (a : Adeles F) = 0
      simpa only [hx0, map_zero] using hx.symm
    · intro ha
      rcases Set.mem_singleton_iff.mp ha with rfl
      exact hU0
  rw [← heq]
  exact hU.preimage continuous_subtype_val

theorem principalSubgroup_isClosed :
    IsClosed (principalSubgroup F : Set (Adeles F)) := by
  letI := principalSubgroup_discrete F
  exact AddSubgroup.isClosed_of_discreteTopology

end DedekindZetaZeroFree.KPAdelicDiagonal

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.ArchimedeanIdealCovolume
section






noncomputable section
open scoped Classical nonZeroDivisors
open NumberField MeasureTheory

namespace DedekindZetaZeroFree
namespace PoissonArch

variable (F : Type) [Field F] [NumberField F]

instance traceMeasure_isAddHaarMeasure : (traceMeasure F).IsAddHaarMeasure := by
  unfold traceMeasure
  apply Measure.IsAddHaarMeasure.smul volume
  · apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    unfold haarScalar
    positivity
  · exact ENNReal.ofReal_ne_top

def covolume (I : NonzeroFractionalIdeal F) : ℝ :=
  ZLattice.covolume (idealLattice F I) (traceMeasure F)

theorem traceMeasure_map_toMixed :
    Measure.map (NumberField.mixedEmbedding.euclidean.toMixed F) (traceMeasure F) =
      ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F) •
        (volume : Measure (NumberField.mixedEmbedding.mixedSpace F)) := by
  rw [traceMeasure, Measure.map_smul]
  · rw [(NumberField.mixedEmbedding.euclidean.volumePreserving_toMixed F).map_eq]
    rfl
  · exact (NumberField.mixedEmbedding.euclidean.toMixed F).continuous.measurable.aemeasurable

theorem euclidean_covolume_eq (I : NonzeroFractionalIdeal F) :
    ZLattice.covolume (idealLattice F I) =
      (FractionalIdeal.absNorm (I : FractionalIdeal (RingOfIntegers F)⁰ F) : ℝ) *
        (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(NumberField.discr F : ℝ)| := by
  rw [idealLattice, ZLattice.covolume_comap _ _ _
    (NumberField.mixedEmbedding.euclidean.volumePreserving_toMixed F)]
  exact NumberField.mixedEmbedding.covolume_idealLattice F I

theorem covolume_eq_haarScalar_mul_euclidean (I : NonzeroFractionalIdeal F) :
    covolume F I = haarScalar F * ZLattice.covolume (idealLattice F I) := by
  let b := Module.Free.chooseBasis ℤ (idealLattice F I)
  rw [covolume, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain b (traceMeasure F)),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZLattice.isAddFundamentalDomain b volume)]
  simp only [Measure.real, traceMeasure, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by unfold haarScalar; positivity)]

theorem covolume_eq_sqrt_discr_mul_absNorm (I : NonzeroFractionalIdeal F) :
    covolume F I = Real.sqrt |(NumberField.discr F : ℝ)| *
      (FractionalIdeal.absNorm (I : FractionalIdeal (RingOfIntegers F)⁰ F) : ℝ) := by
  rw [covolume_eq_haarScalar_mul_euclidean, euclidean_covolume_eq, haarScalar]
  have h : (2 : ℝ) ^ InfinitePlace.nrComplexPlaces F *
      (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces F = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F *
        (2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces F) *
        Real.sqrt |(NumberField.discr F : ℝ)| *
        (FractionalIdeal.absNorm (I : FractionalIdeal (RingOfIntegers F)⁰ F) : ℝ) := by ring
    _ = _ := by rw [h, one_mul]

end PoissonArch
end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.ArchimedeanAdditiveHaarScaling
section







namespace DedekindZetaZeroFree.TateSLocalMeasurability
noncomputable section
open scoped Classical NumberField
open NumberField MeasureTheory

variable (F : Type) [Field F] [NumberField F]

local instance archMeasurable : MeasurableSpace (InfiniteAdeleRing F) := borel _
local instance archBorel : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩

private theorem norm_arch_mixed (F : Type) [Field F] [NumberField F]
    (z : InfiniteAdeleRing F) :
    ‖z‖ = (∏ v : {v : InfinitePlace F // v.IsReal},
      |(InfiniteAdeleRing.ringEquiv_mixedSpace F z).1 v|) *
      ∏ v : {v : InfinitePlace F // v.IsComplex},
        Complex.normSq ((InfiniteAdeleRing.ringEquiv_mixedSpace F z).2 v) := by
  classical
  rw [InfiniteAdeleRing.norm_def]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace F => v.IsReal)
    (fun v => ‖z v‖ ^ v.mult)]
  congr 1
  · apply Finset.prod_congr rfl; intro v _
    rw [v.2.mult_eq_one, pow_one]
    change ‖z v.1‖ = |NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2 (z v.1)|
    simpa only [dist_zero_right, map_zero, Real.norm_eq_abs] using
      ((NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).dist_eq
        (z v.1) 0).symm
  · let equiv : {v : InfinitePlace F // ¬ v.IsReal} ≃
        {v : InfinitePlace F // v.IsComplex} :=
      Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex
    apply Fintype.prod_equiv equiv
    intro v
    have hv := InfinitePlace.not_isReal_iff_isComplex.mp v.2
    rw [hv.mult_eq_two, Complex.normSq_eq_norm_sq]
    change ‖z v.1‖ ^ 2 = ‖NumberField.InfinitePlace.Completion.extensionEmbedding v.1 (z v.1)‖ ^ 2
    congr 1
    simpa only [dist_zero_right, map_zero] using
      ((NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v.1).dist_eq
        (z v.1) 0).symm

def localArchEquiv (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) : PoissonArch.Space F ≃L[ℝ] PoissonArch.Space F :=
  let w : (mixedEmbedding.mixedSpace F)ˣ :=
    Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace F).toMonoidHom d
  ((mixedEmbedding.euclidean.toMixed F).trans
    ((ContinuousLinearEquiv.piCongrRight fun v : {v : InfinitePlace F // v.IsReal} =>
      ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.map (Pi.evalRingHom _ v).toMonoidHom
          (Units.map (RingHom.fst _ _).toMonoidHom w))).prodCongr
      (ContinuousLinearEquiv.piCongrRight fun v : {v : InfinitePlace F // v.IsComplex} =>
        (ContinuousLinearEquiv.unitsEquivAut ℂ
          (Units.map (Pi.evalRingHom _ v).toMonoidHom
            (Units.map (RingHom.snd _ _).toMonoidHom w))).restrictScalars ℝ))).trans
    (mixedEmbedding.euclidean.toMixed F).symm

private theorem localArchEquiv_apply (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) (x : PoissonArch.Space F) :
    localArchEquiv F d x = PoissonArch.infiniteAdeleToSpace F
      (d.val * (PoissonArch.infiniteAdeleToSpace F).symm x) := by
  apply (mixedEmbedding.euclidean.toMixed F).injective
  simp only [localArchEquiv, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.prodCongr_apply,
    PoissonArch.infiniteAdeleToSpace_coordinates, map_mul]
  have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
    ((PoissonArch.infiniteAdeleToSpace F).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hx
  rw [← hx]
  ext v <;> simp [ContinuousLinearEquiv.piCongrRight_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm] <;> exact Or.inl rfl

private theorem localArchEquiv_abs_det (F : Type) [Field F] [NumberField F]
    (d : (InfiniteAdeleRing F)ˣ) :
    |LinearMap.det (localArchEquiv F d).toLinearMap| = ‖d.val‖ := by
  let z := InfiniteAdeleRing.ringEquiv_mixedSpace F d.val
  let R : {v : InfinitePlace F // v.IsReal} → ℝ →ₗ[ℝ] ℝ :=
    fun v => LinearMap.mulLeft ℝ (z.1 v)
  let C : {v : InfinitePlace F // v.IsComplex} → ℂ →ₗ[ℝ] ℂ :=
    fun v => (LinearMap.mulLeft ℂ (z.2 v)).restrictScalars ℝ
  have he : (localArchEquiv F d).toLinearMap =
    (mixedEmbedding.euclidean.toMixed F).symm.toLinearMap.comp
      (((LinearMap.pi fun v => (R v).comp (LinearMap.proj v)).prodMap
        (LinearMap.pi fun v => (C v).comp (LinearMap.proj v))).comp
          (mixedEmbedding.euclidean.toMixed F).toLinearMap) := by
    ext x
    apply (mixedEmbedding.euclidean.toMixed F).injective
    change (mixedEmbedding.euclidean.toMixed F) (localArchEquiv F d x) = _
    rw [localArchEquiv_apply]
    simp only [PoissonArch.infiniteAdeleToSpace_coordinates, map_mul,
      LinearMap.prodMap_apply, ContinuousLinearEquiv.coe_coe,
      LinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    have hx := PoissonArch.infiniteAdeleToSpace_coordinates F
      ((PoissonArch.infiniteAdeleToSpace F).symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hx
    rw [← hx]
    ext v <;> simp [R, C, z, mul_comm]
  rw [he, ContinuousLinearEquiv.toLinearEquiv_symm]
  have hd := LinearMap.det_conj
    ((LinearMap.pi fun v => (R v).comp (LinearMap.proj v)).prodMap
      (LinearMap.pi fun v => (C v).comp (LinearMap.proj v)))
    (mixedEmbedding.euclidean.toMixed F).toLinearEquiv.symm
  simp only [LinearEquiv.symm_symm] at hd
  rw [hd, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, abs_mul]
  have hc (c : ℂ) : LinearMap.det ((LinearMap.mulLeft ℂ c).restrictScalars ℝ) =
      Complex.normSq c := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_mulLeft, Algebra.norm_complex_apply]
  simp only [R, C, LinearMap.det_mulLeft, hc, Finset.abs_prod,
    abs_of_nonneg (Finset.prod_nonneg fun v _ => Complex.normSq_nonneg _)]
  exact (norm_arch_mixed F d.val).symm

theorem archimedean_map_mul (g : (InfiniteAdeleRing F)ˣ) :
    Measure.map (fun x : InfiniteAdeleRing F => g.val * x)
        (Measure.map (PoissonArch.infiniteAdeleToSpace F).symm
          (PoissonArch.traceMeasure F)) =
      (ENNReal.ofReal ‖g.val‖)⁻¹ •
        Measure.map (PoissonArch.infiniteAdeleToSpace F).symm
          (PoissonArch.traceMeasure F) := by
  let e := PoissonArch.infiniteAdeleToSpace F
  let A := localArchEquiv F g
  let μ := PoissonArch.traceMeasure F
  have hmm : Measurable (fun x : InfiniteAdeleRing F => g.val * x) :=
    (continuous_const.mul continuous_id).measurable
  have hes : Measurable (e.symm : PoissonArch.Space F → InfiniteAdeleRing F) :=
    e.symm.continuous.measurable
  have hAmeas : Measurable (A : PoissonArch.Space F → PoissonArch.Space F) :=
    A.continuous.measurable
  have hA : (fun x : InfiniteAdeleRing F => g.val * x) ∘
        (e.symm : PoissonArch.Space F → InfiniteAdeleRing F) =
      (e.symm : PoissonArch.Space F → InfiniteAdeleRing F) ∘
        (A : PoissonArch.Space F → PoissonArch.Space F) := by
    funext x
    simp only [Function.comp_apply]
    rw [show A x = e (g.val * e.symm x) from localArchEquiv_apply F g x]
    simp
  have hdetabs : |LinearMap.det A.toLinearMap| = ‖g.val‖ := localArchEquiv_abs_det F g
  have hmap : Measure.map (A : PoissonArch.Space F → PoissonArch.Space F) μ =
      (ENNReal.ofReal ‖g.val‖)⁻¹ • μ := by
    have hdet : LinearMap.det A.toLinearMap ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
    have hpos : 0 < ‖g.val‖ := by
      rw [InfiniteAdeleRing.norm_def]
      refine Finset.prod_pos fun v _ => pow_pos ?_ _
      exact norm_pos_iff.mpr (Pi.isUnit_iff.mp g.isUnit v).ne_zero
    have hcoe : Measure.map (A : PoissonArch.Space F → PoissonArch.Space F) μ =
        Measure.map (A.toLinearMap) μ := rfl
    rw [hcoe, h, abs_inv, hdetabs, ENNReal.ofReal_inv_of_pos hpos]
  calc
    Measure.map (fun x : InfiniteAdeleRing F => g.val * x)
        (Measure.map e.symm μ)
      = Measure.map ((fun x : InfiniteAdeleRing F => g.val * x) ∘ e.symm) μ := by
          rw [Measure.map_map hmm hes]
    _ = Measure.map (e.symm ∘ A) μ := by rw [hA]
    _ = Measure.map e.symm (Measure.map A μ) := by rw [Measure.map_map hes hAmeas]
    _ = Measure.map e.symm ((ENNReal.ofReal ‖g.val‖)⁻¹ • μ) := by rw [hmap]
    _ = (ENNReal.ofReal ‖g.val‖)⁻¹ • Measure.map e.symm μ := by
          rw [Measure.map_smul _ hes.aemeasurable]

end
end DedekindZetaZeroFree.TateSLocalMeasurability

end
