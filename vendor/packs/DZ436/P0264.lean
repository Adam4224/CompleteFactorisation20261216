-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0243
public import DZ436.P0253
public import DZ436.P0256
public import DZ436.P0238
public import DZ436.P0228
public import DZ436.P0247
public import DZ436.P0255
public import DZ436.P0252

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Characters.LocalAdditiveCharacterSmoothness
section







noncomputable section
open scoped NumberField Topology
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPJacquetCharacter

variable (F : Type) [Field F] [NumberField F]
variable (v : HeightOneSpectrum (𝓞 F))

abbrev AdditiveCharacter := AddChar (v.adicCompletion F) ℂˣ

private theorem character_norm_le_one (ψ : AdditiveCharacter F v)
    (hψ : Continuous ψ) (x : v.adicCompletion F) : ‖(ψ x : ℂ)‖ ≤ 1 := by
  have hc := (isCompact_closedBall (0 : v.adicCompletion F) ‖x‖).image
    (Units.continuous_val.comp hψ)
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hc.isBounded
  by_contra h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (lt_of_not_ge h)
  have hx : n • x ∈ Metric.closedBall (0 : v.adicCompletion F) ‖x‖ := by
    simp only [Metric.mem_closedBall, dist_zero_right, nsmul_eq_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg x)
      (IsUltrametricDist.norm_natCast_le_one _ n)
  have hb := hC (Set.mem_image_of_mem (fun y => (ψ y : ℂ)) hx)
  have hpow : ‖(ψ x : ℂ)‖ ^ n ≤ C := by
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    simpa only [AddChar.map_nsmul_eq_pow, Units.val_pow_eq_pow_val, norm_pow] using hb
  exact (not_lt_of_ge hpow) hn

theorem character_unitary (ψ : AdditiveCharacter F v) (hψ : Continuous ψ)
    (x : v.adicCompletion F) : ‖(ψ x : ℂ)‖ = 1 := by
  apply le_antisymm (character_norm_le_one F v ψ hψ x)
  have hi := character_norm_le_one F v ψ hψ (-x)
  rw [AddChar.map_neg_eq_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
  have hp : 0 < ‖(ψ x : ℂ)‖ := norm_pos_iff.mpr (ψ x).ne_zero
  exact (inv_le_one₀ hp).mp hi

def circleCharacter (ψ : AdditiveCharacter F v) (hψ : Continuous ψ) :
    AddChar (v.adicCompletion F) Circle where
  toFun x := ⟨(ψ x : ℂ), by
    exact mem_sphere_zero_iff_norm.2 (character_unitary F v ψ hψ x)⟩
  map_zero_eq_one' := by
    apply Circle.ext
    simp
  map_add_eq_mul' x y := by
    apply Circle.ext
    change (ψ (x + y) : ℂ) = (ψ x : ℂ) * (ψ y : ℂ)
    simp [AddChar.map_add_eq_mul]

@[simp] theorem circleCharacter_coe (ψ : AdditiveCharacter F v) (hψ : Continuous ψ)
    (x : v.adicCompletion F) : (circleCharacter F v ψ hψ x : ℂ) = (ψ x : ℂ) := rfl

theorem continuous_circleCharacter (ψ : AdditiveCharacter F v) (hψ : Continuous ψ) :
    Continuous (circleCharacter F v ψ hψ) := by
  exact (Units.continuous_val.comp hψ).subtype_mk _

theorem character_trivial_near_zero (ψ : AdditiveCharacter F v) (hψ : Continuous ψ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : v.adicCompletion F, ‖x‖ < r → ψ x = 1 := by
  obtain ⟨r, hr, hb⟩ := KPFiniteLocal.character_trivial_near_zero
    (circleCharacter F v ψ hψ) (continuous_circleCharacter F v ψ hψ)
  refine ⟨r, hr, fun x hx => ?_⟩
  apply Units.ext
  simpa using congrArg (fun z : Circle => (z : ℂ)) (hb x hx)

theorem character_locallyConstant (ψ : AdditiveCharacter F v) (hψ : Continuous ψ) :
    IsLocallyConstant ψ := by
  obtain ⟨r, hr, hb⟩ := character_trivial_near_zero F v ψ hψ
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hsub : ψ (y - x) = 1 := hb (y - x) (by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy)
  rw [AddChar.map_sub_eq_div, div_eq_one] at hsub
  exact hsub

end DedekindZetaZeroFree.KPJacquetCharacter

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.LocalCosetExpansions
section







noncomputable section

namespace DedekindZetaZeroFree.KPJacquetStepFunction

open MeasureTheory
open scoped Topology

def CcLC (K E : Type*) [TopologicalSpace K] [AddCommGroup E] [Module ℂ E] :
    Submodule ℂ (LocallyConstant K E) where
  carrier := {φ | HasCompactSupport (φ : K → E)}
  zero_mem' := HasCompactSupport.zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c φ hf => hf.smul_left (f := fun _ => c)

def value {K E : Type*} [TopologicalSpace K] [AddCommGroup E] [Module ℂ E]
    (φ : CcLC K E) (x : K) : E := φ.val x

def additiveCoset {K : Type*} [AddCommGroup K] (H : AddSubgroup K) (a : K) : Set K :=
  {x | x - a ∈ H}

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private theorem small_level (O : Set K) (hO : O ∈ nhds (0 : K)) :
    ∃ J : AddSubgroup K, IsOpen (J : Set K) ∧ IsCompact (J : Set K) ∧
      (J : Set K) ⊆ O := by
  obtain ⟨γ, _, hγ⟩ := (IsValuativeTopology.hasBasis_nhds_zero K).mem_iff.mp hO
  obtain ⟨t, ht0, ht⟩ := Valuation.IsNontrivial.exists_lt_one
    (v := ValuativeRel.valuation K)
  let β := (γ : ValuativeRel.ValueGroupWithZero K) * ValuativeRel.valuation K t
  have hβ0 : β ≠ 0 := mul_ne_zero (Units.ne_zero γ) (by simpa using ht0)
  have hβγ : β < (γ : ValuativeRel.ValueGroupWithZero K) := by
    simpa [β] using mul_lt_mul_of_pos_left ht (pos_iff_ne_zero.mpr (Units.ne_zero γ))
  let J := (ValuativeRel.valuation K).leAddSubgroup β
  have hJopen : IsOpen (J : Set K) := by
    obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective β
    change IsOpen {x | ValuativeRel.valuation K x ≤ β}
    rw [← ha]
    simp_rw [← (ValuativeRel.valuation K).restrict_le_iff]
    apply Valuation.isOpen_closedBall
    simpa [← ha] using hβ0
  exact ⟨J, hJopen, IsNonarchimedeanLocalField.isCompact_closedBall K β,
    fun j hj => hγ (hj.trans_lt hβγ)⟩

theorem exists_compactOpen_translation_level (φ : CcLC K E)
    (U : AddSubgroup K) (hUopen : IsOpen (U : Set K))
    (hUcompact : IsCompact (U : Set K)) :
    ∃ H : AddSubgroup K, H ≤ U ∧ IsOpen (H : Set K) ∧
      IsCompact (H : Set K) ∧
      ∀ x : K, ∀ h ∈ H, value φ (x + h) = value φ x := by
  classical
  have hb (x : K) : ∃ B : AddSubgroup K, IsOpen (B : Set K) ∧
      ∀ y, y - x ∈ B → value φ y = value φ x := by
    have hn : {h : K | value φ (x + h) = value φ x} ∈ nhds 0 := by
      have ht : Filter.Tendsto (fun h : K => x + h) (nhds 0) (nhds x) := by
        simpa only [add_zero, id_eq] using
          (tendsto_const_nhds : Filter.Tendsto (fun _ : K => x) (nhds 0) (nhds x)).add
            (Filter.tendsto_id : Filter.Tendsto (fun h : K => h) (nhds 0) (nhds 0))
      exact ht.eventually (φ.val.isLocallyConstant.eventually_eq x)
    obtain ⟨B, hBo, _, hB⟩ := small_level _ hn
    exact ⟨B, hBo, fun y hy => by simpa using hB hy⟩
  choose B hBo hB using hb
  have hc (x : K) : IsOpen (additiveCoset (B x) x) :=
    (hBo x).preimage (continuous_id.sub continuous_const)
  obtain ⟨t, ht⟩ := φ.property.elim_finite_subcover
    (fun x => additiveCoset (B x) x) hc (fun x _ =>
      Set.mem_iUnion.mpr ⟨x, by simp [additiveCoset]⟩)
  let O : Set K := (U : Set K) ∩ ⋂ x ∈ t, (B x : Set K)
  have hOo : IsOpen O := hUopen.inter (isOpen_biInter_finset fun x _ => hBo x)
  have hO0 : (0 : K) ∈ O := by simp [O]
  obtain ⟨H, hHo, hHc, hHO⟩ := small_level O (hOo.mem_nhds hO0)
  have hlev (x : K) (hx : x ∈ tsupport (φ.val : K → E)) (h : K) (hh : h ∈ H) :
      value φ (x + h) = value φ x := by
    obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hha : h ∈ B a := Set.mem_iInter₂.mp (hHO hh).2 a hat
    have hxa' : x - a ∈ B a := hxa
    have hxh : (x + h) - a ∈ B a := by
      simpa only [add_sub_right_comm] using (B a).add_mem hxa' hha
    exact (hB a _ hxh).trans (hB a _ hxa').symm
  refine ⟨H, fun h hh => (hHO hh).1, hHo, hHc, ?_⟩
  intro x h hh
  by_cases hx : x ∈ tsupport (φ.val : K → E)
  · exact hlev x hx h hh
  by_cases hxh : x + h ∈ tsupport (φ.val : K → E)
  · simpa using (hlev (x + h) hxh (-h) (H.neg_mem hh)).symm
  · have hx0 := image_eq_zero_of_notMem_tsupport hx
    have hxh0 := image_eq_zero_of_notMem_tsupport hxh
    exact hxh0.trans hx0.symm

theorem finite_coset_expansion (φ : CcLC K E) (H : AddSubgroup K)
    (hHopen : IsOpen (H : Set K)) (hHcompact : IsCompact (H : Set K))
    (hφ : ∀ x : K, ∀ h ∈ H, value φ (x + h) = value φ x) :
    ∃ (n : ℕ) (a : Fin n → K) (e : Fin n → E),
      Function.Injective (fun i => QuotientAddGroup.mk' H (a i)) ∧
      (∀ x : K, value φ x =
        ∑ i : Fin n, (additiveCoset H (a i)).indicator (fun _ => e i) x) := by
  classical
  letI : DiscreteTopology (K ⧸ H) := QuotientAddGroup.discreteTopology hHopen
  let S : Set (K ⧸ H) := QuotientAddGroup.mk' H '' tsupport (φ.val : K → E)
  have hS : S.Finite := (φ.property.image QuotientAddGroup.continuous_mk).finite_of_discrete
  letI : Fintype S := hS.fintype
  let a : S → K := fun q => Quotient.out q.val
  have ha (q : S) : QuotientAddGroup.mk' H (a q) = q.val := Quotient.out_eq q.val
  have hmem (q : S) (x : K) : x ∈ additiveCoset H (a q) ↔
      QuotientAddGroup.mk' H x = q.val := by
    change x - a q ∈ H ↔ _
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    change QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H (a q) ↔ _
    rw [ha]
  have hv (q : S) (x : K) (hx : x ∈ additiveCoset H (a q)) :
      value φ x = value φ (a q) := by
    simpa using hφ (a q) (x - a q) hx
  have hex (x : K) : value φ x =
      ∑ q : S, (additiveCoset H (a q)).indicator (fun _ => value φ (a q)) x := by
    by_cases hx : QuotientAddGroup.mk' H x ∈ S
    · let q : S := ⟨QuotientAddGroup.mk' H x, hx⟩
      rw [Finset.sum_eq_single q]
      · rw [Set.indicator_of_mem ((hmem q x).mpr rfl)]
        exact hv q x ((hmem q x).mpr rfl)
      · intro b _ hb
        apply Set.indicator_of_notMem
        intro hm
        apply hb
        apply Subtype.ext
        exact ((hmem b x).mp hm).symm
      · simp
    · have hx0 : value φ x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hm
        exact hx ⟨x, hm, rfl⟩
      rw [hx0]
      symm
      apply Finset.sum_eq_zero
      intro q _
      apply Set.indicator_of_notMem
      intro hm
      exact hx (((hmem q x).mp hm).symm ▸ q.property)
  let r : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, a ∘ r, (fun q => value φ (a q)) ∘ r, ?_, ?_⟩
  · intro i j hij
    apply r.injective
    apply Subtype.ext
    simpa only [Function.comp_apply, ha] using hij
  · intro x
    rw [hex]
    exact (r.sum_comp (fun q =>
      (additiveCoset H (a q)).indicator (fun _ => value φ (a q)) x)).symm

private theorem compact_character_unitary
    (U : AddSubgroup K) (hUc : IsCompact (U : Set K))
    (ψ : Multiplicative K →* ℂˣ) (hψ : Continuous ψ) (u : K) (hu : u ∈ U) :
    ‖(ψ (Multiplicative.ofAdd u) : ℂ)‖ = 1 := by
  have hc : Continuous (fun x : K => (ψ (Multiplicative.ofAdd x) : ℂ)) :=
    Units.continuous_val.comp (hψ.comp continuous_ofAdd)
  obtain ⟨C, hC⟩ := (hUc.image hc).isBounded.exists_norm_le
  have hle (x : K) (hx : x ∈ U) : ‖(ψ (Multiplicative.ofAdd x) : ℂ)‖ ≤ 1 := by
    by_contra hn
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (lt_of_not_ge hn)
    have hb := hC _ ⟨n • x, U.nsmul_mem hx n, rfl⟩
    have hp : ψ (Multiplicative.ofAdd (n • x)) = ψ (Multiplicative.ofAdd x) ^ n := by
      rw [ofAdd_nsmul, map_pow]
    change ‖(ψ (Multiplicative.ofAdd (n • x)) : ℂ)‖ ≤ C at hb
    rw [hp, Units.val_pow_eq_pow_val, norm_pow] at hb
    exact (not_lt_of_ge hb) hn
  have hi := hle (-u) (U.neg_mem hu)
  have hp : ψ (Multiplicative.ofAdd (-u)) = (ψ (Multiplicative.ofAdd u))⁻¹ := by
    rw [ofAdd_neg, map_inv]
  rw [hp, Units.val_inv_eq_inv_val, norm_inv] at hi
  have hn : 0 < ‖(ψ (Multiplicative.ofAdd u) : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  exact le_antisymm (hle u hu) ((inv_le_one₀ hn).mp hi)

theorem exists_character_adapted_expansion (φ : CcLC K E)
    (U : AddSubgroup K) (hUopen : IsOpen (U : Set K))
    (hUcompact : IsCompact (U : Set K))
    (ψ : Multiplicative K →* ℂˣ) (hψ : Continuous ψ) :
    ∃ H : AddSubgroup K, H ≤ U ∧ IsOpen (H : Set K) ∧
      IsCompact (H : Set K) ∧
      (∀ h ∈ H, ψ (Multiplicative.ofAdd h) = 1) ∧
      (∀ x : K, ∀ h ∈ H, value φ (x + h) = value φ x) ∧
      ∃ (n : ℕ) (a : Fin n → K) (e : Fin n → E),
        Function.Injective (fun i => QuotientAddGroup.mk' H (a i)) ∧
        (∀ x : K, value φ x =
          ∑ i : Fin n, (additiveCoset H (a i)).indicator (fun _ => e i) x) := by
  classical
  let c : U → Circle := fun u => ⟨(ψ (Multiplicative.ofAdd (u : K)) : ℂ),
    mem_sphere_zero_iff_norm.mpr (compact_character_unitary U hUcompact ψ hψ u u.property)⟩
  have hc : Continuous c :=
    ((Units.continuous_val.comp (hψ.comp continuous_ofAdd)).comp continuous_subtype_val).subtype_mk _
  have hc0 : c 0 = 1 := by
    apply Subtype.ext
    simp [c]
  have hn : c ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ nhds (0 : U) := by
    apply hc.continuousAt.preimage_mem_nhds
    apply (Circle.isOpen_centeredArc _).mem_nhds
    rw [hc0, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  rw [nhds_subtype] at hn
  obtain ⟨O, hO, hOc⟩ := Filter.mem_comap.mp hn
  obtain ⟨J, hJo, hJc, hJO⟩ := small_level ((U : Set K) ∩ O)
    (Filter.inter_mem (hUopen.mem_nhds U.zero_mem) hO)
  have hJU : J ≤ U := fun j hj => (hJO hj).1
  have hψJ (j : K) (hj : j ∈ J) : ψ (Multiplicative.ofAdd j) = 1 := by
    have he : c ⟨j, hJU hj⟩ = 1 := by
      apply Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two
      intro n hn
      have hnj := J.nsmul_mem hj n
      have hh := hOc (show (⟨n • j, hJU hnj⟩ : U) ∈ Subtype.val ⁻¹' O from (hJO hnj).2)
      have hp : c ⟨n • j, hJU hnj⟩ = c ⟨j, hJU hj⟩ ^ n := by
        apply Subtype.ext
        change (ψ (Multiplicative.ofAdd (n • j)) : ℂ) =
          (ψ (Multiplicative.ofAdd j) : ℂ) ^ n
        rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
      change c ⟨n • j, hJU hnj⟩ ∈ Circle.centeredArc (Real.pi / 2) at hh
      rwa [hp] at hh
    apply Units.ext
    exact congrArg (fun z : Circle => (z : ℂ)) he
  obtain ⟨H, hHJ, hHo, hHc, hφH⟩ := exists_compactOpen_translation_level φ J hJo hJc
  exact ⟨H, hHJ.trans hJU, hHo, hHc, fun h hh => hψJ h (hHJ hh), hφH,
    finite_coset_expansion φ H hHo hHc hφH⟩

variable [MeasurableSpace K] [BorelSpace K]

theorem compactOpen_volume_pos_lt_top (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (hHopen : IsOpen (H : Set K))
    (hHcompact : IsCompact (H : Set K)) :
    0 < μ (H : Set K) ∧ μ (H : Set K) < ⊤ := by
  exact ⟨hHopen.measure_pos μ ⟨0, H.zero_mem⟩, hHcompact.measure_lt_top⟩

end LocalField

section Integrability

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

theorem integrable (φ : CcLC K E) (μ : Measure K) [μ.IsAddHaarMeasure] :
    Integrable (value φ) μ := by
  exact φ.val.continuous.integrable_of_hasCompactSupport φ.property

theorem integrable_inverse_character_smul (φ : CcLC K E)
    (ψ : Multiplicative K →* ℂˣ) (hψ : Continuous ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] :
    Integrable (fun x => ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹) • value φ x) μ := by
  have hc : Continuous (fun x : K => ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹)) := by
    simpa only [Function.comp_def, Pi.inv_apply, Units.val_inv_eq_inv_val] using
      ((Units.continuous_val.comp (hψ.inv)).comp continuous_ofAdd)
  exact (hc.smul φ.val.continuous).integrable_of_hasCompactSupport
    (φ.property.smul_left (f := fun x => ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹)))

end Integrability

end DedekindZetaZeroFree.KPJacquetStepFunction

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.TestFunctionCoinvariantsAndIntegration
section






noncomputable section

set_option maxHeartbeats 400000

namespace DedekindZetaZeroFree.KPJacquetOpenTestFunction

open MeasureTheory KPJacquetStepFunction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def translation (y : K) : CcLC K E →ₗ[ℂ] CcLC K E where
  toFun φ := ⟨LocallyConstant.comap ⟨fun x => x + y, continuous_id.add continuous_const⟩ φ.val,
    by exact φ.property.comp_homeomorph (Homeomorph.addRight y)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] theorem value_translation (y : K) (φ : CcLC K E) (x : K) :
    value (translation y φ) x = value φ (x + y) := rfl

def translationRepresentation : Representation ℂ (Multiplicative K) (CcLC K E) where
  toFun y := translation (Multiplicative.toAdd y)
  map_one' := by
    ext φ x
    simp [translation, LocallyConstant.comap]
  map_mul' := by
    intro x y
    ext φ z
    simp [translation, LocallyConstant.comap, add_assoc, add_comm, add_left_comm]

def translationRelations (ψ : Multiplicative K →* ℂˣ) : Submodule ℂ (CcLC K E) :=
  rootRelationSpan translationRepresentation (MonoidHom.id (Multiplicative K)) ψ

theorem translationRelations_eq_span (ψ : Multiplicative K →* ℂˣ) :
    translationRelations (E := E) ψ = Submodule.span ℂ
      (Set.range fun p : K × CcLC K E =>
        translation p.1 p.2 - (ψ (Multiplicative.ofAdd p.1) : ℂ) • p.2) := by
  unfold translationRelations rootRelationSpan
  apply congrArg (Submodule.span ℂ)
  ext f
  constructor
  · rintro ⟨⟨y, φ⟩, rfl⟩
    exact ⟨(Multiplicative.toAdd y, φ), rfl⟩
  · rintro ⟨⟨y, φ⟩, rfl⟩
    exact ⟨(Multiplicative.ofAdd y, φ), rfl⟩

abbrev TranslationCoinvariants (ψ : Multiplicative K →* ℂˣ) :=
  RootCoinvariants (translationRepresentation (K := K) (E := E))
    (MonoidHom.id (Multiplicative K)) ψ

abbrev OrdinaryTranslationCoinvariants (K E : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [AddCommGroup E] [Module ℂ E] :=
  TranslationCoinvariants (E := E) (1 : Multiplicative K →* ℂˣ)

def coinvariantsMk (ψ : Multiplicative K →* ℂˣ) :
    CcLC K E →ₗ[ℂ] TranslationCoinvariants (E := E) ψ :=
  rootCoinvariantsMk (translationRepresentation (K := K) (E := E))
    (MonoidHom.id (Multiplicative K)) ψ

def compactOpenBump (H : AddSubgroup K) (hHopen : IsOpen (H : Set K))
    (hHcompact : IsCompact (H : Set K)) (e : E) : CcLC K E :=
  ⟨(LocallyConstant.const K e).indicator ⟨H.isClosed_of_isOpen hHopen, hHopen⟩, by
    apply HasCompactSupport.of_support_subset_isCompact hHcompact
    intro x hx
    by_contra hn
    exact hx (Set.indicator_of_notMem hn _)⟩

@[simp] theorem value_compactOpenBump (H : AddSubgroup K)
    (hHopen : IsOpen (H : Set K)) (hHcompact : IsCompact (H : Set K))
    (e : E) (x : K) :
    value (compactOpenBump H hHopen hHcompact e) x =
      (H : Set K).indicator (fun _ => e) x := rfl

section Integration

variable [MeasurableSpace K] [BorelSpace K]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

def characterIntegral (ψ : Multiplicative K →* ℂˣ) (hψ : Continuous ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] : CcLC K V →ₗ[ℂ] V where
  toFun φ := ∫ x, ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹) • value φ x ∂μ
  map_add' := by
    intro φ η
    change (∫ x, _ • (value φ x + value η x) ∂μ) = _
    simp_rw [smul_add]
    exact integral_add (integrable_inverse_character_smul φ ψ hψ μ)
      (integrable_inverse_character_smul η ψ hψ μ)
  map_smul' := by
    intro c φ
    change (∫ x, _ • (c • value φ x) ∂μ) = _
    simp_rw [smul_comm _ c]
    exact integral_smul c _

@[simp] theorem characterIntegral_apply (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure] (φ : CcLC K V) :
    characterIntegral ψ hψ μ φ =
      ∫ x, ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹) • value φ x ∂μ := rfl

private theorem integral_bump (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (ho : IsOpen (H : Set K)) (hc : IsCompact (H : Set K))
    (e : V) : (∫ x, value (compactOpenBump H ho hc e) x ∂μ) =
      (μ.real (H : Set K) : ℂ) • e := by
  rw [show value (compactOpenBump H ho hc e) = (H : Set K).indicator (fun _ => e) from rfl,
    integral_indicator ho.measurableSet, setIntegral_const]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

private theorem integral_coset (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (ho : IsOpen (H : Set K)) (hc : IsCompact (H : Set K))
    (a : K) (e : V) :
    (∫ x, (additiveCoset H a).indicator (fun _ => e) x ∂μ) =
      (μ.real (H : Set K) : ℂ) • e := by
  have he : (additiveCoset H a).indicator (fun _ => e) =
      fun x => value (compactOpenBump H ho hc e) (x + -a) := by
    classical
    ext x
    change (if x - a ∈ H then e else 0) = (if x + -a ∈ H then e else 0)
    rw [sub_eq_add_neg]
  rw [he, integral_add_right_eq_self, integral_bump]

private theorem integrable_coset (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (ho : IsOpen (H : Set K)) (hc : IsCompact (H : Set K))
    (a : K) (e : V) :
    Integrable ((additiveCoset H a).indicator (fun _ => e)) μ := by
  have he : (additiveCoset H a).indicator (fun _ => e) =
      value (translation (-a) (compactOpenBump H ho hc e)) := by
    classical
    ext x
    change (if x - a ∈ H then e else 0) = (if x + -a ∈ H then e else 0)
    rw [sub_eq_add_neg]
  rw [he]
  exact KPJacquetStepFunction.integrable _ μ

theorem characterIntegral_finite_coset_expansion
    (ψ : Multiplicative K →* ℂˣ) (hψ : Continuous ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] (φ : CcLC K V)
    (H : AddSubgroup K) (hHopen : IsOpen (H : Set K))
    (hHcompact : IsCompact (H : Set K))
    (hHψ : ∀ h ∈ H, ψ (Multiplicative.ofAdd h) = 1)
    (n : ℕ) (a : Fin n → K) (e : Fin n → V)
    (hφ : ∀ x : K, value φ x =
      ∑ i : Fin n, (additiveCoset H (a i)).indicator (fun _ => e i) x) :
    characterIntegral ψ hψ μ φ = (μ.real (H : Set K) : ℂ) •
      ∑ i : Fin n, ((ψ (Multiplicative.ofAdd (a i)) : ℂ)⁻¹) • e i := by
  classical
  have ht (b : K) (v : V) (x : K) :
      ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹) •
        (additiveCoset H b).indicator (fun _ => v) x =
      (additiveCoset H b).indicator (fun _ =>
        ((ψ (Multiplicative.ofAdd b) : ℂ)⁻¹) • v) x := by
    by_cases hx : x ∈ additiveCoset H b
    · have hp : ψ (Multiplicative.ofAdd x) = ψ (Multiplicative.ofAdd b) := by
        have hm := hHψ (x - b) hx
        have he : x = (x - b) + b := sub_add_cancel x b |>.symm
        rw [he, ofAdd_add, map_mul, hm, one_mul]
      simp [Set.indicator_of_mem hx, hp]
    · simp [Set.indicator_of_notMem hx]
  simp only [characterIntegral_apply, hφ, Finset.smul_sum, ht]
  rw [integral_finsetSum _ (fun i _ => integrable_coset μ H hHopen hHcompact _ _)]
  simp only [integral_coset μ H hHopen hHcompact, Finset.smul_sum]

theorem characterIntegral_translation (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure]
    (y : K) (φ : CcLC K V) :
    characterIntegral ψ hψ μ (translation y φ) =
      (ψ (Multiplicative.ofAdd y) : ℂ) • characterIntegral ψ hψ μ φ := by
  have hp (x : K) :
      ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹) • value φ (x + y) =
      (ψ (Multiplicative.ofAdd y) : ℂ) •
        (((ψ (Multiplicative.ofAdd (x + y)) : ℂ)⁻¹) • value φ (x + y)) := by
    have hm : (ψ (Multiplicative.ofAdd (x + y)) : ℂ) =
        (ψ (Multiplicative.ofAdd x) : ℂ) * (ψ (Multiplicative.ofAdd y) : ℂ) := by
      rw [ofAdd_add, map_mul, Units.val_mul]
    rw [hm, smul_smul]
    congr 1
    field_simp
  simp only [characterIntegral_apply, value_translation, hp]
  rw [integral_smul]
  congr 1
  exact integral_add_right_eq_self
    (fun x => ((ψ (Multiplicative.ofAdd x) : ℂ)⁻¹) • value φ x) y

def normalizedBump (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (hHopen : IsOpen (H : Set K))
    (hHcompact : IsCompact (H : Set K)) (e : V) : CcLC K V :=
  (μ.real (H : Set K) : ℂ)⁻¹ • compactOpenBump H hHopen hHcompact e

@[simp] theorem value_normalizedBump (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (hHopen : IsOpen (H : Set K))
    (hHcompact : IsCompact (H : Set K)) (e : V) (x : K) :
    value (normalizedBump μ H hHopen hHcompact e) x =
      (μ.real (H : Set K) : ℂ)⁻¹ • (H : Set K).indicator (fun _ => e) x := by
  rfl

private theorem volume_ne_zero (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (ho : IsOpen (H : Set K)) (hc : IsCompact (H : Set K)) :
    (μ.real (H : Set K) : ℂ) ≠ 0 := by
  obtain ⟨hp, hf⟩ := compactOpen_volume_pos_lt_top μ H ho hc
  exact_mod_cast (ENNReal.toReal_pos hp.ne' hf.ne).ne'

private theorem default_level :
    ∃ U : AddSubgroup K, IsOpen (U : Set K) ∧ IsCompact (U : Set K) := by
  let U := (ValuativeRel.valuation K).leAddSubgroup 1
  refine ⟨U, ?_, IsNonarchimedeanLocalField.isCompact_closedBall K 1⟩
  change IsOpen {x | ValuativeRel.valuation K x ≤ 1}
  simpa only [Valuation.restrict_le_one_iff] using Valuation.isOpen_closedBall (v := ValuativeRel.valuation K) (r := 1) one_ne_zero

theorem characterIntegral_normalizedBump (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure]
    (H : AddSubgroup K) (hHopen : IsOpen (H : Set K))
    (hHcompact : IsCompact (H : Set K))
    (hHψ : ∀ h ∈ H, ψ (Multiplicative.ofAdd h) = 1) (e : V) :
    characterIntegral ψ hψ μ (normalizedBump μ H hHopen hHcompact e) = e := by
  have hb : characterIntegral ψ hψ μ (compactOpenBump H hHopen hHcompact e) =
      (μ.real (H : Set K) : ℂ) • e := by
    simpa [additiveCoset] using characterIntegral_finite_coset_expansion ψ hψ μ
      (compactOpenBump H hHopen hHcompact e) H hHopen hHcompact hHψ
      1 (fun _ => 0) (fun _ => e) (by intro x; simp [value_compactOpenBump, additiveCoset])
  rw [normalizedBump, map_smul, hb, smul_smul,
    inv_mul_cancel₀ (volume_ne_zero μ H hHopen hHcompact), one_smul]

theorem characterIntegral_surjective (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure] :
    Function.Surjective (characterIntegral (V := V) ψ hψ μ) := by
  obtain ⟨U, ho, hc⟩ := default_level (K := K)
  obtain ⟨H, _, hHo, hHc, hHψ, _⟩ :=
    exists_character_adapted_expansion (0 : CcLC K V) U ho hc ψ hψ
  intro e
  exact ⟨normalizedBump μ H hHo hHc e,
    characterIntegral_normalizedBump ψ hψ μ H hHo hHc hHψ e⟩

 def bumpMap (H : AddSubgroup K) (ho : IsOpen (H : Set K))
    (hc : IsCompact (H : Set K)) : V →ₗ[ℂ] CcLC K V where
  toFun := compactOpenBump H ho hc
  map_add' := by
    intro e f
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    change (H : Set K).indicator (fun _ => e + f) x =
      (H : Set K).indicator (fun _ => e) x + (H : Set K).indicator (fun _ => f) x
    by_cases hx : x ∈ H <;> simp [Set.indicator, hx]
  map_smul' := by
    intro c e
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    change (H : Set K).indicator (fun _ => c • e) x =
      c • (H : Set K).indicator (fun _ => e) x
    by_cases hx : x ∈ H <;> simp [Set.indicator, hx]

private theorem class_expansion (ψ : Multiplicative K →* ℂˣ)
    (φ : CcLC K V) (H : AddSubgroup K)
    (ho : IsOpen (H : Set K)) (hc : IsCompact (H : Set K))
    (n : ℕ) (a : Fin n → K) (e : Fin n → V)
    (he : ∀ x, value φ x =
      ∑ i : Fin n, (additiveCoset H (a i)).indicator (fun _ => e i) x) :
    coinvariantsMk ψ φ = coinvariantsMk ψ
      (compactOpenBump H ho hc (∑ i : Fin n, ((ψ (Multiplicative.ofAdd (a i)) : ℂ)⁻¹) • e i)) := by
  classical
  have hφ : φ = ∑ i : Fin n, translation (-a i) (compactOpenBump H ho hc (e i)) := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    change value φ x = _
    rw [he]
    rw [Submodule.coe_sum]
    have hs := map_sum (LocallyConstant.coeFnAddMonoidHom (X := K) (Y := V))
      (fun i : Fin n => (translation (-a i) (compactOpenBump H ho hc (e i))).val) Finset.univ
    have hsx := congrFun hs x
    simp only [LocallyConstant.coeFnAddMonoidHom_apply, Finset.sum_apply] at hsx
    change (∑ i : Fin n, (additiveCoset H (a i)).indicator (fun _ => e i) x) = _
    rw [hsx]
    change (∑ i : Fin n, (additiveCoset H (a i)).indicator (fun _ => e i) x) =
      ∑ i : Fin n, value (translation (-a i) (compactOpenBump H ho hc (e i))) x
    apply Finset.sum_congr rfl
    intro i _
    change (if x - a i ∈ H then e i else 0) = (if x + -a i ∈ H then e i else 0)
    rw [sub_eq_add_neg]
  have hq (i : Fin n) :
      coinvariantsMk ψ (translation (-a i) (compactOpenBump H ho hc (e i))) =
      ((ψ (Multiplicative.ofAdd (a i)) : ℂ)⁻¹) •
        coinvariantsMk ψ (compactOpenBump H ho hc (e i)) := by
    have hh := rootCoinvariantsMk_equivariant (translationRepresentation (K := K) (E := V))
        (MonoidHom.id (Multiplicative K)) ψ (Multiplicative.ofAdd (-a i))
        (compactOpenBump H ho hc (e i))
    change coinvariantsMk ψ (translation (-a i) (compactOpenBump H ho hc (e i))) =
      (ψ (Multiplicative.ofAdd (-a i)) : ℂ) •
        coinvariantsMk ψ (compactOpenBump H ho hc (e i)) at hh
    rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val] at hh
    exact hh
  rw [hφ, map_sum]
  simp_rw [hq]
  have hm := map_sum ((coinvariantsMk ψ).comp (bumpMap (V := V) H ho hc))
    (fun i : Fin n => ((ψ (Multiplicative.ofAdd (a i)) : ℂ)⁻¹) • e i) Finset.univ
  change coinvariantsMk ψ (compactOpenBump H ho hc _) =
    ∑ i : Fin n, coinvariantsMk ψ ((bumpMap H ho hc)
      (((ψ (Multiplicative.ofAdd (a i)) : ℂ)⁻¹) • e i)) at hm
  simp only [map_smul] at hm
  exact hm.symm

theorem characterIntegral_ker (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure] :
    LinearMap.ker (characterIntegral (V := V) ψ hψ μ) =
      translationRelations (E := V) ψ := by
  apply le_antisymm
  · intro φ hφ
    obtain ⟨U, ho, hc⟩ := default_level (K := K)
    obtain ⟨H, _, hHo, hHc, hHψ, _, n, a, e, _, he⟩ :=
      exists_character_adapted_expansion φ U ho hc ψ hψ
    have hi := characterIntegral_finite_coset_expansion ψ hψ μ φ H hHo hHc hHψ n a e he
    have hz : (∑ i : Fin n, ((ψ (Multiplicative.ofAdd (a i)) : ℂ)⁻¹) • e i) = 0 := by
      have h0 : characterIntegral ψ hψ μ φ = 0 := hφ
      rw [h0] at hi
      exact (smul_eq_zero.mp hi.symm).resolve_left (volume_ne_zero μ H hHo hHc)
    have hq := class_expansion ψ φ H hHo hHc n a e he
    rw [hz] at hq
    have hb : compactOpenBump H hHo hHc (0 : V) = 0 := (bumpMap H hHo hHc).map_zero
    rw [hb, map_zero] at hq
    change φ ∈ rootRelationSpan (translationRepresentation (K := K) (E := V))
      (MonoidHom.id (Multiplicative K)) ψ
    rw [← rootCoinvariantsMk_ker, LinearMap.mem_ker]
    exact hq
  · rw [translationRelations_eq_span, Submodule.span_le]
    rintro _ ⟨⟨y, φ⟩, rfl⟩
    change characterIntegral ψ hψ μ
      (translation y φ - (ψ (Multiplicative.ofAdd y) : ℂ) • φ) = 0
    rw [map_sub, map_smul, characterIntegral_translation, sub_self]

def coinvariantsIntegral (ψ : Multiplicative K →* ℂˣ) (hψ : Continuous ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] :
    TranslationCoinvariants (E := V) ψ →ₗ[ℂ] V :=
  rootCoinvariantsLift (translationRepresentation (K := K) (E := V))
    (MonoidHom.id (Multiplicative K)) ψ
    ⟨characterIntegral ψ hψ μ, by
      intro t φ
      exact characterIntegral_translation ψ hψ μ (Multiplicative.toAdd t) φ⟩

@[simp] theorem coinvariantsIntegral_mk (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure] (φ : CcLC K V) :
    coinvariantsIntegral ψ hψ μ (coinvariantsMk ψ φ) = characterIntegral ψ hψ μ φ := rfl

theorem coinvariantsIntegral_bijective (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure] :
    Function.Bijective (coinvariantsIntegral (V := V) ψ hψ μ) := by
  constructor
  · intro x y hxy
    obtain ⟨φ, rfl⟩ := rootCoinvariantsMk_surjective
      (translationRepresentation (K := K) (E := V)) (MonoidHom.id _) ψ x
    obtain ⟨η, rfl⟩ := rootCoinvariantsMk_surjective
      (translationRepresentation (K := K) (E := V)) (MonoidHom.id _) ψ y
    have hm : φ - η ∈ LinearMap.ker (characterIntegral ψ hψ μ) := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    rw [characterIntegral_ker, translationRelations, ← rootCoinvariantsMk_ker,
      LinearMap.mem_ker, map_sub] at hm
    exact sub_eq_zero.mp hm
  · intro e
    obtain ⟨φ, hφ⟩ := characterIntegral_surjective ψ hψ μ e
    exact ⟨coinvariantsMk ψ φ, hφ⟩

def coinvariantsEquiv (ψ : Multiplicative K →* ℂˣ) (hψ : Continuous ψ)
    (μ : Measure K) [μ.IsAddHaarMeasure] :
    TranslationCoinvariants (E := V) ψ ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (coinvariantsIntegral ψ hψ μ)
    (coinvariantsIntegral_bijective ψ hψ μ)

@[simp] theorem coinvariantsEquiv_mk (ψ : Multiplicative K →* ℂˣ)
    (hψ : Continuous ψ) (μ : Measure K) [μ.IsAddHaarMeasure] (φ : CcLC K V) :
    coinvariantsEquiv ψ hψ μ (coinvariantsMk ψ φ) = characterIntegral ψ hψ μ φ := rfl

def ordinaryIntegral (μ : Measure K) [μ.IsAddHaarMeasure] : CcLC K V →ₗ[ℂ] V :=
  characterIntegral 1 (by fun_prop) μ

@[simp] theorem ordinaryIntegral_apply (μ : Measure K) [μ.IsAddHaarMeasure]
    (φ : CcLC K V) : ordinaryIntegral μ φ = ∫ x, value φ x ∂μ := by
  simp [ordinaryIntegral, characterIntegral_apply]

def localAbs (a : Kˣ) : ℝ :=
  (addEquivAddHaarChar (ContinuousAddEquiv.mulLeft a) : ℝ)

def dilateWith (a : Kˣ) (A : V →ₗ[ℂ] V) (φ : CcLC K V) : CcLC K V :=
  ⟨LocallyConstant.map A (LocallyConstant.comap
      ⟨fun x => (↑a : K)⁻¹ * x, continuous_const.mul continuous_id⟩ φ.val), by
    exact (φ.property.comp_homeomorph
      (Homeomorph.mulLeft₀ (↑a : K)⁻¹ (inv_ne_zero (Units.ne_zero a)))).comp_left A.map_zero⟩

@[simp] theorem value_dilateWith (a : Kˣ) (A : V →ₗ[ℂ] V)
    (φ : CcLC K V) (x : K) :
    value (dilateWith a A φ) x = A (value φ ((↑a : K)⁻¹ * x)) := rfl

theorem ordinaryIntegral_dilateWith (μ : Measure K) [μ.IsAddHaarMeasure]
    (a : Kˣ) (A : V →ₗ[ℂ] V) (φ : CcLC K V) :
    ordinaryIntegral μ (dilateWith a A φ) =
      (localAbs a : ℂ) • A (ordinaryIntegral μ φ) := by
  letI : SecondCountableTopology K := by
    letI := IsTopologicalAddGroup.rightUniformSpace K
    letI := isUniformAddGroup_of_addCommGroup (G := K)
    letI : (Valued.v (R := K)).RankOne :=
      { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K).comp
          MonoidWithZeroHom.ValueGroup₀.embedding
        strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
          MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
    open scoped Valued in
      haveI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
      exact inferInstance
  let T := ContinuousAddEquiv.mulLeft a
  let m := addEquivAddHaarChar T
  have hm := addEquivAddHaarChar_smul_map μ T.symm
  rw [addEquivAddHaarChar_symm] at hm
  have hmap : μ.map T.symm = m • μ := by
    have hh := congrArg (fun ν : Measure K => m • ν) hm
    simpa [m, smul_smul, mul_inv_cancel₀ (addEquivAddHaarChar_pos T).ne'] using hh
  have hi : (∫ x, value φ ((↑a : K)⁻¹ * x) ∂μ) =
      (localAbs a : ℂ) • ordinaryIntegral μ φ := by
    have hh := integral_map_equiv (μ := μ) T.symm.toMeasurableEquiv (value φ)
    have he : ⇑T.symm.toMeasurableEquiv = fun x : K => (↑a : K)⁻¹ * x := by
      ext x
      change (ContinuousAddEquiv.mulLeft a).symm x = (↑a : K)⁻¹ * x
      apply (ContinuousAddEquiv.mulLeft a).injective
      simp [mul_assoc, Units.ne_zero a]
    rw [he] at hh
    have heT : ⇑T.symm = fun x : K => (↑a : K)⁻¹ * x := he
    rw [heT] at hmap
    rw [← hh, hmap, integral_smul_nnreal_measure, ordinaryIntegral_apply]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [ordinaryIntegral_apply]
  change (∫ x, A (value φ ((↑a : K)⁻¹ * x)) ∂μ) = _
  have hiφ : Integrable (fun x => value φ ((↑a : K)⁻¹ * x)) μ := by
    exact KPJacquetStepFunction.integrable (dilateWith a (LinearMap.id) φ) μ
  change (∫ x, (LinearMap.toContinuousLinearMap A)
    (value φ ((↑a : K)⁻¹ * x)) ∂μ) = _
  rw [ContinuousLinearMap.integral_comp_comm _ hiφ, hi]
  exact (LinearMap.toContinuousLinearMap A).map_smul _ _

end Integration

end DedekindZetaZeroFree.KPJacquetOpenTestFunction

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.SupportedPrincipalFactorization
section







set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped NumberField WithZero nonZeroDivisors

set_option maxHeartbeats 800000
noncomputable section

namespace DedekindZetaZeroFree.SUnitFactorProof
variable (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
 abbrev extHom : FractionalIdeal (𝓞 F)⁰ F →+* FractionalIdeal A.R⁰ F :=
  FractionalIdeal.extendedHom (K := F) F A.R
private lemma map_id : IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 F) A.R) = RingHom.id F := by
  apply IsLocalization.ringHom_ext (𝓞 F)⁰
  ext a
  simp [IsFractionRing.map, IsLocalization.map_eq, IsScalarTower.algebraMap_apply]
private lemma ext_coe (I : FractionalIdeal (𝓞 F)⁰ F) :
    (extHom F A I : Submodule A.R F) = Submodule.span A.R (I : Set F) := by
  simp only [extHom, FractionalIdeal.extendedHom, FractionalIdeal.extendedHom'_apply,
    FractionalIdeal.coe_extended_eq_span]
  change Submodule.span A.R ((IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 F) A.R)) '' (I : Set F)) = _
  rw [map_id]
  simp
private lemma member_bound (J : FractionalIdealGroup F) (v : HeightOneSpectrum (𝓞 F))
    (y : F) (hy : y ∈ (J : FractionalIdeal (𝓞 F)⁰ F)) :
    v.valuation F y ≤ WithZero.exp (-FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F)) := by
  by_cases hy0 : y = 0
  · simp [hy0]
  let x : Fˣ := Units.mk0 y hy0
  have hc := FractionalIdeal.count_mono F v
    (I := FractionalIdeal.spanSingleton (𝓞 F)⁰ y)
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy0)
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr hy)
  have hp := IdeleGroup.count_toPrincipalIdeal x v
  simp only [coe_toPrincipalIdeal, x, Units.val_mk0] at hp
  rw [hp] at hc
  have hv0 : v.valuation F y ≠ 0 := (v.valuation F).ne_zero_iff.mpr hy0
  rw [← WithZero.exp_log hv0, WithZero.exp_le_exp]
  omega
private lemma extended_bound (J : FractionalIdealGroup F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ A.Sf) (y : F) (hy : y ∈ extHom F A (J : FractionalIdeal (𝓞 F)⁰ F)) :
    v.valuation F y ≤ WithZero.exp (-FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F)) := by
  change y ∈ (extHom F A (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule A.R F) at hy
  rw [ext_coe] at hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact member_bound F J v y hy
  | zero => simp
  | add y z _ _ hy hz => exact ((v.valuation F).map_add y z).trans (max_le hy hz)
  | smul r y _ hy =>
    change v.valuation F ((r : F) * y) ≤ _
    rw [map_mul]
    have hr : v.valuation F (r : F) ≤ 1 :=
      Set.integer_valuation_le_one (R := 𝓞 F) (A.Sf : Set (HeightOneSpectrum (𝓞 F))) F r (v := v) hv
    have hm := mul_le_mul_of_nonneg_right hr (show 0 ≤ v.valuation F y from zero_le)
    exact hm.trans (by simpa using hy)
private lemma count_le_extended (J : FractionalIdealGroup F) (v : HeightOneSpectrum (𝓞 F))
    (hv : v ∉ A.Sf) (x : Fˣ) (hx : (x : F) ∈ extHom F A (J : FractionalIdeal (𝓞 F)⁰ F)) :
    FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) ≤
      FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F x : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := extended_bound F A J v hv x hx
  rw [IdeleGroup.count_toPrincipalIdeal]
  have hv0 : v.valuation F (x : F) ≠ 0 := (v.valuation F).ne_zero_iff.mpr x.ne_zero
  rw [← WithZero.exp_log hv0, WithZero.exp_le_exp] at h
  omega
private lemma exists_generator (hCl : Subsingleton (ClassGroup A.R)) (J : FractionalIdealGroup F) :
    ∃ x : Fˣ, extHom F A (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton A.R⁰ (x : F) := by
  letI := hCl
  have hu : IsUnit (extHom F A (J : FractionalIdeal (𝓞 F)⁰ F)) :=
    J.isUnit.map (extHom F A).toMonoidHom
  exact exists_unit_of_isPrincipal _
    (ClassGroup.isPrincipal_coeSubmodule_of_isUnit _ hu) hu.ne_zero
private lemma count_eq (J : FractionalIdealGroup F) (x : Fˣ)
    (hx : extHom F A (J : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton A.R⁰ (x : F))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ A.Sf) :
    FractionalIdeal.count F v (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.count F v (toPrincipalIdeal (𝓞 F) F x : FractionalIdeal (𝓞 F)⁰ F) := by
  apply le_antisymm
  · apply count_le_extended F A J v hv x
    rw [hx]
    exact FractionalIdeal.mem_spanSingleton_self _ _
  · have hxi : extHom F A (J⁻¹ : FractionalIdealGroup F) = FractionalIdeal.spanSingleton A.R⁰ ((x⁻¹ : Fˣ) : F) := by
      have hui : IsUnit (FractionalIdeal.spanSingleton A.R⁰ (x : F)) := by
        rw [← hx]
        exact J.isUnit.map (extHom F A).toMonoidHom
      apply hui.mul_left_cancel
      rw [← hx, ← map_mul]
      simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
      rw [hx, FractionalIdeal.spanSingleton_mul_spanSingleton]
      simp
    have h := count_le_extended F A J⁻¹ v hv x⁻¹ (by rw [hxi]; exact FractionalIdeal.mem_spanSingleton_self _ _)
    simp only [Units.val_inv_eq_inv_val, map_inv, FractionalIdeal.count_inv] at h
    omega
private lemma exists_factor (hCl : Subsingleton (ClassGroup A.R)) (a : IdeleGroup F) :
    ∃ (u : IdeleGroup F) (x : Fˣ),
      u ∈ IdeleGroup.supportedAt (K := F) (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∧
      a = u * IdeleGroup.principalIdele F x := by
  let J := IdeleGroup.fractionalIdeal a
  obtain ⟨x, hx⟩ := exists_generator F A hCl J
  refine ⟨a * (IdeleGroup.principalIdele F x)⁻¹, x, ?_, by simp⟩
  rw [IdeleGroup.mem_supportedAt_iff]
  intro v hv
  apply (FiniteIdeleGroup.localOrder_eq_zero_iff v _).mp
  have hc := count_eq F A J x hx v hv
  have hp := congrArg (fun I : FractionalIdealGroup F => FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F)) (IdeleGroup.fractionalIdeal_principalIdele x)
  rw [← hp] at hc
  change FractionalIdeal.count F v (((FractionalIdealGroup.factorization (K := F)) (FiniteIdeleGroup.valuationVector a.2)) : FractionalIdeal (𝓞 F)⁰ F) =
    FractionalIdeal.count F v (((FractionalIdealGroup.factorization (K := F)) (FiniteIdeleGroup.valuationVector (IdeleGroup.principalIdele F x).2)) : FractionalIdeal (𝓞 F)⁰ F) at hc
  rw [FractionalIdealGroup.count_factorization, FractionalIdealGroup.count_factorization,
    FiniteIdeleGroup.valuationVector_apply, FiniteIdeleGroup.valuationVector_apply] at hc
  change (FiniteIdeleGroup.localOrder v (a.2 v * ((IdeleGroup.principalIdele F x).2 v)⁻¹)).toAdd = 0
  rw [map_mul, map_inv]
  change (FiniteIdeleGroup.localOrder v (a.2 v)).toAdd -
    (FiniteIdeleGroup.localOrder v ((IdeleGroup.principalIdele F x).2 v)).toAdd = 0
  exact sub_eq_zero.mpr hc
end DedekindZetaZeroFree.SUnitFactorProof

namespace DedekindZetaZeroFree

theorem supportedAt_sup_principalSubgroup_eq_top_of_classGroup_subsingleton
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) :
    IdeleGroup.supportedAt (K := F) (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ⊔
      IdeleGroup.principalSubgroup F = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨u, x, hu, hux⟩ := SUnitFactorProof.exists_factor F A hCl a
  rw [hux]
  exact Subgroup.mul_mem_sup hu ⟨x, rfl⟩

theorem exists_supportedAt_mul_principalIdele_of_classGroup_subsingleton
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (a : IdeleGroup F) :
    ∃ (u : IdeleGroup F) (x : Fˣ),
      u ∈ IdeleGroup.supportedAt (K := F) (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ∧
      a = u * IdeleGroup.principalIdele F x := by
  exact SUnitFactorProof.exists_factor F A hCl a

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Units.SupportedIdeles.Topology
section







open scoped NumberField
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SupportedChartTopology
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem continuous_norm (A : SArithmeticData F) : Continuous A.norm := by
  unfold SArithmeticData.norm
  fun_prop

theorem isClosed_G1 (A : SArithmeticData F) : IsClosed (A.G1 : Set A.G) :=
  isClosed_eq (continuous_norm A) continuous_const

theorem locallyCompact_G1 (A : SArithmeticData F) : LocallyCompactSpace A.G1 := by
  have : LocallyCompactSpace A.G := by infer_instance
  exact (isClosed_G1 A).locallyCompactSpace

theorem hausdorff_G1 (A : SArithmeticData F) : T2Space A.G1 := by infer_instance

theorem topologicalGroup_G1 (A : SArithmeticData F) : IsTopologicalGroup A.G1 := by
  infer_instance

theorem compact_exterior (S : Finset (HeightOneSpectrum (𝓞 F))) :
    CompactSpace ((v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) →
      (v.val.adicCompletionIntegers F).units) := by
  letI (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ S}) :
      CompactSpace (v.val.adicCompletionIntegers F).units :=
    isCompact_iff_compactSpace.mp (isCompact_finiteLocalUnits F v.val)
  infer_instance
end
end DedekindZetaZeroFree.SupportedChartTopology

end

-- Begin source: DedekindZetaZeroFree.Adeles.Units.SupportedIdeles.Coordinates
section






open scoped NumberField NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SupportedChartDefinitions

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

def H : Subgroup (IdeleGroup.normOneSubgroup (K := F)) :=
  (IdeleGroup.supportedAt (K := F) (A.Sf : Set (HeightOneSpectrum (𝓞 F)))).subgroupOf
    (IdeleGroup.normOneSubgroup (K := F))

abbrev C :=
  (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ A.Sf}) →
    (v.val.adicCompletionIntegers F).units

def sCoordinatesRaw (a : IdeleGroup F) : A.G :=
  (fun w => ContinuousMulEquiv.piUnits a.1 w,
   fun v => a.2 v.val)

def exteriorCoordinates (a : (SupportedChartDefinitions.H A)) : (SupportedChartDefinitions.C A) :=
  fun v => ⟨a.1.1.2 v.val,
    (IdeleGroup.mem_supportedAt_iff
      (A.Sf : Set (HeightOneSpectrum (𝓞 F))) a.1.1).mp a.2 v.val v.prop⟩

end
end SupportedChartDefinitions
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Units.SupportedIdeles.Norm
section






open scoped NumberField NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SupportedChartNorm
open SupportedChartDefinitions
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem local_norm (v : HeightOneSpectrum (𝓞 F)) (x : (v.adicCompletion F)ˣ) :
    ‖(x : v.adicCompletion F)‖ =
      ((FiniteIdeleGroup.primeNorm v : ℝ≥0) : ℝ) ^
        (-(FiniteIdeleGroup.localOrder v x).toAdd) := by
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp [FiniteIdeleGroup.localOrder_apply, FiniteIdeleGroup.primeNorm]

theorem finite_norm (S : Finset (HeightOneSpectrum (𝓞 F))) (a : FiniteIdeleGroup F)
    (ha : a ∈ FiniteIdeleGroup.supportedAt (K := F) (S : Set _)) :
    (∏ v : {v // v ∈ S}, ‖(a v.val : v.val.adicCompletion F)‖) =
      (((FiniteIdeleGroup.absoluteNorm a : ℝ≥0) : ℝ))⁻¹ := by
  classical
  have hs : (FiniteIdeleGroup.valuationVector a).toAdd.support ⊆ S := by
    intro v hv
    by_contra h
    exact (Finsupp.mem_support_iff.mp hv)
      ((FiniteIdeleGroup.localOrder_eq_zero_iff v (a v)).mpr (ha v h))
  rw [FiniteIdeleGroup.absoluteNorm_apply, Finsupp.prod]
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, NNReal.coe_prod, NNReal.coe_zpow]
  simp_rw [local_norm, zpow_neg]
  rw [← Finset.prod_subtype S (p := fun v => v ∈ S) (by simp)
    (fun v => (((FiniteIdeleGroup.primeNorm v : ℝ≥0) : ℝ) ^
      (FiniteIdeleGroup.localOrder v (a v)).toAdd)⁻¹)]
  rw [Finset.prod_inv_distrib]
  congr 1
  symm
  apply Finset.prod_subset hs
  intro v hv hvs
  simp [Finsupp.notMem_support_iff.mp hvs, FiniteIdeleGroup.valuationVector_apply]

theorem archimedean_norm (A : SArithmeticData F) (a : InfiniteIdeleGroup F) :
    (∏ w : InfinitePlace F, ‖(ContinuousMulEquiv.piUnits a w : w.Completion)‖ ^ 2) =
      ((InfiniteIdeleGroup.archimedeanNorm a : ℝ≥0) : ℝ) := by
  simp only [InfiniteIdeleGroup.archimedeanNorm_apply, Units.coe_prod,
    Units.val_pow_eq_pow_val, nnnormUnitHom_val, NNReal.coe_prod, NNReal.coe_pow, coe_nnnorm]
  apply Finset.prod_congr rfl
  intro w _
  rw [InfinitePlace.mult, if_neg (InfinitePlace.not_isReal_iff_isComplex.mpr (A.complex_place w))]
  rfl

theorem supported_norm (A : SArithmeticData F) (a : IdeleGroup F)
    (ha : a ∈ IdeleGroup.supportedAt (K := F) (A.Sf : Set _)) :
    A.norm (SupportedChartDefinitions.sCoordinatesRaw A a) = (((IdeleGroup.absoluteNorm a : ℝ≥0) : ℝ))⁻¹ := by
  change (∏ w : InfinitePlace F, ‖(ContinuousMulEquiv.piUnits a.1 w : w.Completion)‖ ^ 2) *
    (∏ v : {v // v ∈ A.Sf}, ‖(a.2 v.val : v.val.adicCompletion F)‖) = _
  rw [archimedean_norm A, finite_norm A.Sf a.2 ha, IdeleGroup.absoluteNorm_apply]
  simp [mul_comm]
end
end DedekindZetaZeroFree.SupportedChartNorm

end

-- Begin source: DedekindZetaZeroFree.Adeles.Units.SupportedIdeles.CoordinateHomeomorphism
section






open scoped NumberField NNReal RestrictedProduct Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SupportedChartConstruction
open SupportedChartDefinitions
noncomputable section
variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

 def finiteAssembly (x : A.G × (SupportedChartDefinitions.C A)) :
    Πʳ v : HeightOneSpectrum (𝓞 F),
      [(v.adicCompletion F)ˣ, (v.adicCompletionIntegers F).units]_[Filter.principal (A.Sf : Set _)ᶜ] :=
  ⟨fun v => if hv : v ∈ A.Sf then x.1.2 ⟨v, hv⟩ else x.2 ⟨v, hv⟩,
    by intro v hv; change v ∉ A.Sf at hv; dsimp; rw [dif_neg hv]; exact (x.2 ⟨v, hv⟩).property⟩

 theorem outside_cofinite : Filter.cofinite ≤ Filter.principal ((A.Sf : Set (HeightOneSpectrum (𝓞 F)))ᶜ) := by
  exact Filter.le_principal_iff.mpr (A.Sf.eventually_cofinite_notMem)

def assembly (x : A.G × (SupportedChartDefinitions.C A)) : IdeleGroup F :=
  (ContinuousMulEquiv.piUnits.symm x.1.1,
    RestrictedProduct.inclusion _ _ (outside_cofinite A) (finiteAssembly A x))

theorem assembly_apply (x : A.G × (SupportedChartDefinitions.C A)) (v : HeightOneSpectrum (𝓞 F)) :
    (assembly A x).2 v =
      (if hv : v ∈ A.Sf then x.1.2 ⟨v, hv⟩ else x.2 ⟨v, hv⟩ : (v.adicCompletion F)ˣ) := rfl

theorem assembly_supported (x : A.G × (SupportedChartDefinitions.C A)) :
    assembly A x ∈ IdeleGroup.supportedAt (K := F) (A.Sf : Set _) := by
  intro v hv
  change (assembly A x).2 v ∈ _
  rw [assembly_apply, dif_neg (show v ∉ A.Sf from hv)]
  exact (x.2 ⟨v, hv⟩).property

theorem coordinates_assembly (x : A.G × (SupportedChartDefinitions.C A)) : SupportedChartDefinitions.sCoordinatesRaw A (assembly A x) = x.1 := by
  classical
  apply Prod.ext
  · exact ContinuousMulEquiv.piUnits.apply_symm_apply _
  · funext v
    change (assembly A x).2 v.val = x.1.2 v
    rw [assembly_apply, dif_pos v.property]

theorem continuous_assembly : Continuous (assembly A) := by
  apply Continuous.prodMk
  · exact ContinuousMulEquiv.piUnits.symm.continuous.comp (continuous_fst.fst)
  · apply (RestrictedProduct.continuous_inclusion (outside_cofinite A)).comp
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro v
    by_cases hv : v ∈ A.Sf
    · simp only [Function.comp_def, finiteAssembly, RestrictedProduct.mk_apply, dif_pos hv]
      fun_prop
    · simp only [Function.comp_def, finiteAssembly, RestrictedProduct.mk_apply, dif_neg hv]
      fun_prop

def forward (a : (SupportedChartDefinitions.H A)) : A.G1 × (SupportedChartDefinitions.C A) :=
  (⟨SupportedChartDefinitions.sCoordinatesRaw A a.1.1, by
    change A.norm (SupportedChartDefinitions.sCoordinatesRaw A a.1.1) = 1
    rw [SupportedChartNorm.supported_norm A a.1.1 a.2]
    have hn : IdeleGroup.absoluteNorm a.1.1 = 1 := a.1.property
    simp [hn]⟩, SupportedChartDefinitions.exteriorCoordinates A a)

def backward (x : A.G1 × (SupportedChartDefinitions.C A)) : (SupportedChartDefinitions.H A) :=
  ⟨⟨assembly A (x.1.val, x.2), by
    change IdeleGroup.absoluteNorm (assembly A (x.1.val, x.2)) = 1
    apply Units.ext
    apply NNReal.eq
    have hn := SupportedChartNorm.supported_norm A (assembly A (x.1.val, x.2))
      (assembly_supported A _)
    rw [coordinates_assembly] at hn
    have hx : A.norm x.1.val = 1 := x.1.property
    rw [hx] at hn
    exact inv_eq_one.mp hn.symm⟩, assembly_supported A _⟩

theorem forward_backward (x : A.G1 × (SupportedChartDefinitions.C A)) : forward A (backward A x) = x := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    exact coordinates_assembly A _
  · funext v
    apply Subtype.ext
    change (assembly A (x.1.val, x.2)).2 v.val = (x.2 v).val
    rw [assembly_apply, dif_neg v.property]

theorem backward_forward (a : (SupportedChartDefinitions.H A)) : backward A (forward A a) = a := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact ContinuousMulEquiv.piUnits.symm_apply_apply _
  · apply RestrictedProduct.ext
    intro v
    change (if h : v ∈ A.Sf then a.1.1.2 v else a.1.1.2 v) = _
    split <;> rfl

theorem continuous_forward : Continuous (forward A) := by
  have hc : Continuous (fun a : (SupportedChartDefinitions.H A) => a.1.1) := continuous_subtype_val.comp continuous_subtype_val
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact ContinuousMulEquiv.piUnits.continuous.comp hc.fst
    · apply continuous_pi
      intro v
      exact (RestrictedProduct.continuous_eval v.val).comp
        hc.snd
  · apply continuous_pi
    intro v
    apply Continuous.subtype_mk
    exact (RestrictedProduct.continuous_eval v.val).comp
      hc.snd

theorem continuous_backward : Continuous (backward A) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_assembly A).comp (continuous_fst.subtype_val.prodMk continuous_snd)

def chart : (SupportedChartDefinitions.H A) ≃ₜ* (A.G1 × (SupportedChartDefinitions.C A)) where
  toFun := forward A
  invFun := backward A
  left_inv := backward_forward A
  right_inv := forward_backward A
  map_mul' a b := by
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · funext w; exact (InfiniteIdeleGroup.component w).map_mul _ _
      · funext v; rfl
    · funext v; apply Subtype.ext; rfl
  continuous_toFun := continuous_forward A
  continuous_invFun := continuous_backward A
end
end DedekindZetaZeroFree.SupportedChartConstruction

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.SupportedNormOneCoordinates
section






open scoped NumberField NNReal
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

def H : Subgroup (IdeleGroup.normOneSubgroup (K := F)) :=
  (IdeleGroup.supportedAt (K := F) (A.Sf : Set (HeightOneSpectrum (𝓞 F)))).subgroupOf
    (IdeleGroup.normOneSubgroup (K := F))

abbrev C :=
  (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ A.Sf}) →
    (v.val.adicCompletionIntegers F).units

def sCoordinatesRaw (a : IdeleGroup F) : A.G :=
  (fun w => ContinuousMulEquiv.piUnits a.1 w,
   fun v => a.2 v.val)

theorem sCoordinatesRaw_norm (a : IdeleGroup F)
    (ha : a ∈ IdeleGroup.supportedAt (K := F)
      (A.Sf : Set (HeightOneSpectrum (𝓞 F)))) :
    A.norm (A.sCoordinatesRaw a) =
      (((IdeleGroup.absoluteNorm a : ℝ≥0) : ℝ))⁻¹ :=
  SupportedChartNorm.supported_norm A a ha

def exteriorCoordinates (a : A.H) : A.C :=
  fun v => ⟨a.1.1.2 v.val,
    (IdeleGroup.mem_supportedAt_iff
      (A.Sf : Set (HeightOneSpectrum (𝓞 F))) a.1.1).mp a.2 v.val v.prop⟩

theorem exists_supportedChart :
    ∃ e : A.H ≃ₜ* (A.G1 × A.C),
      ∀ a : A.H, (e a).1.val = A.sCoordinatesRaw a.1.1 ∧
        (e a).2 = A.exteriorCoordinates a := by
  exact ⟨SupportedChartConstruction.chart A, fun _ => ⟨rfl, rfl⟩⟩

theorem isOpen_H : IsOpen (A.H : Set (IdeleGroup.normOneSubgroup (K := F))) := by
  exact (IdeleGroup.isOpen_supportedAt A.Sf).preimage continuous_subtype_val

instance compactSpace_C : CompactSpace A.C :=
  SupportedChartTopology.compact_exterior A.Sf

instance locallyCompactSpace_G1 : LocallyCompactSpace A.G1 :=
  SupportedChartTopology.locallyCompact_G1 A

instance t2Space_G1 : T2Space A.G1 :=
  SupportedChartTopology.hausdorff_G1 A

instance commGroup_G1 : CommGroup A.G1 := inferInstance

instance isTopologicalGroup_G1 : IsTopologicalGroup A.G1 :=
  SupportedChartTopology.topologicalGroup_G1 A

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.SupportedPrincipalIntersection
section






open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

def principalNormOne (_A : SArithmeticData F) : Fˣ →* IdeleGroup.normOneSubgroup (K := F) :=
  (IdeleGroup.principalIdele F).codRestrict _ fun x =>
    IdeleGroup.absoluteNorm_principalIdele x

theorem principal_mem_supported_iff (x : Fˣ) :
    IdeleGroup.principalIdele F x ∈ IdeleGroup.supportedAt (K := F)
      (A.Sf : Set (HeightOneSpectrum (𝓞 F))) ↔ x ∈ A.U := by
  rw [IdeleGroup.mem_supportedAt_iff]
  change (∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf → _) ↔
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ A.Sf → v.valuation F (x : F) = 1
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
  change Valued.v (algebraMap F (v.adicCompletion F) (x : F)) = 1 ↔ _
  rw [v.algebraMap_adicCompletion (K := F), Function.comp_apply,
    Algebra.algebraMap_self_apply, v.valuedAdicCompletion_eq_valuation']

theorem principal_mem_H_iff (x : Fˣ) :
    A.principalNormOne x ∈ A.H ↔ x ∈ A.U := by
  exact A.principal_mem_supported_iff x

def principalSupported : A.U →* A.H :=
  (A.principalNormOne.comp A.U.subtype).codRestrict _ fun u =>
    (A.principal_mem_H_iff u.val).2 u.prop

theorem diagonal_norm_one (u : A.U) : A.norm (A.diagonal u.val) = 1 := by
  have h := A.sCoordinatesRaw_norm (IdeleGroup.principalIdele F u.val)
    ((A.principal_mem_supported_iff u.val).2 u.prop)
  change A.norm (A.diagonal u.val) = _ at h
  rw [IdeleGroup.absoluteNorm_principalIdele] at h
  simpa only [Units.val_one, NNReal.coe_one, inv_one] using h

def diagonalS : A.U →* A.G1 :=
  (A.diagonal.comp A.U.subtype).codRestrict _ fun u => A.diagonal_norm_one u

def exteriorDiagonal : A.U →* A.C where
  toFun u := A.exteriorCoordinates (A.principalSupported u)
  map_one' := by
    ext v
    simp [exteriorCoordinates]
  map_mul' u v := by
    ext w
    simp [exteriorCoordinates]

def unitGraph : A.U →* (A.G1 × A.C) := A.diagonalS.prod A.exteriorDiagonal

def Lambda : Subgroup (A.G1 × A.C) := A.unitGraph.range

def L : Subgroup A.G1 := A.diagonalS.range

theorem Gamma1_eq_sixthPower_image :
    A.Gamma1 = A.unitSixthPowers.map A.diagonalS := by
  ext g
  change g.val ∈ (A.U.map (powMonoidHom 6)).map A.diagonal ↔
    g ∈ A.unitSixthPowers.map A.diagonalS
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨x, ⟨u, hu, hux⟩, hxg⟩
    let u' : A.U := ⟨u, hu⟩
    refine ⟨u' ^ 6, ?_, ?_⟩
    · exact ⟨u', rfl⟩
    · apply Subtype.ext
      change A.diagonal (u ^ 6) = g.val
      exact (congrArg A.diagonal hux).trans hxg
  · rintro ⟨u, ⟨v, hv⟩, hug⟩
    refine ⟨u.val, ⟨v.val, v.prop, ?_⟩, ?_⟩
    · exact congrArg Subtype.val hv
    · exact congrArg Subtype.val hug

theorem Gamma1_le_L : A.Gamma1 ≤ A.L := by
  rw [A.Gamma1_eq_sixthPower_image]
  exact Subgroup.map_le_range _ _

def principalIntersection : Subgroup A.H :=
  (IdeleGroup.principalSubgroup F).comap
    ((IdeleGroup.normOneSubgroup (K := F)).subtype.comp A.H.subtype)

theorem principalIntersection_eq_range :
    A.principalIntersection = A.principalSupported.range := by
  ext a
  change a.val.val ∈ (IdeleGroup.principalIdele F).range ↔
    a ∈ A.principalSupported.range
  constructor
  · rintro ⟨x, hx⟩
    have hxH : A.principalNormOne x ∈ A.H := by
      change IdeleGroup.principalIdele F x ∈ IdeleGroup.supportedAt (K := F) _
      rw [hx]
      exact a.prop
    refine ⟨⟨x, (A.principal_mem_H_iff x).1 hxH⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hx
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, rfl⟩

theorem supportedChart_principal
    (e : A.H ≃ₜ* (A.G1 × A.C))
    (he : ∀ a : A.H, (e a).1.val = A.sCoordinatesRaw a.1.1 ∧
      (e a).2 = A.exteriorCoordinates a) (u : A.U) :
    e (A.principalSupported u) = A.unitGraph u := by
  apply Prod.ext
  · apply Subtype.ext
    exact (he (A.principalSupported u)).1
  · exact (he (A.principalSupported u)).2

theorem principalIntersection_map_supportedChart
    (e : A.H ≃ₜ* (A.G1 × A.C))
    (he : ∀ a : A.H, (e a).1.val = A.sCoordinatesRaw a.1.1 ∧
      (e a).2 = A.exteriorCoordinates a) :
    A.principalIntersection.map e.toMonoidHom = A.Lambda := by
  rw [A.principalIntersection_eq_range]
  change A.principalSupported.range.map e.toMonoidHom = A.unitGraph.range
  rw [MonoidHom.map_range]
  congr 1
  apply MonoidHom.ext
  intro u
  exact A.supportedChart_principal e he u

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.NormOneSixthUnitCompactness
section







open scoped NumberField Classical
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.ArithmeticContext
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Pointwise
private theorem compact_reps_open {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H P : Subgroup G) (ho : IsOpen (H : Set G))
    (K : Set G) (hc : IsCompact K) (hrep : ∀ g : G, ∃ k ∈ K, g / k ∈ P) :
    ∃ C : Set H, IsCompact C ∧ ∀ h : H, ∃ c ∈ C, h.val / c.val ∈ P := by
  classical
  let J := H ⊔ P
  have hJo : IsOpen (J : Set G) := Subgroup.isOpen_mono (show H ≤ J from le_sup_left) ho
  let K0 := K ∩ (J : Set G)
  have hK0 : IsCompact K0 := hc.inter_right (J.isClosed_of_isOpen hJo)
  let V : P → Set G := fun p => (fun x : G => p.val * x) '' (H : Set G)
  have hVo : ∀ p, IsOpen (V p) := fun p => (Homeomorph.mulLeft p.val).isOpenMap _ ho
  have hcover : K0 ⊆ ⋃ p, V p := by
    intro k hk
    obtain ⟨h, hh, p, hp, he⟩ := Subgroup.mem_sup.mp hk.2
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩, h, hh, by simpa [mul_comm] using he⟩
  obtain ⟨t, ht⟩ := hK0.elim_finite_subcover V hVo hcover
  let D : P → Set G := fun p => (fun x : G => p.val⁻¹ * x) '' (K0 ∩ V p)
  have hDc : ∀ p, IsCompact (D p) := by
    intro p
    apply IsCompact.image _ (continuous_const_mul _)
    apply hK0.inter_right
    exact (Homeomorph.mulLeft p.val).isClosedMap _ (H.isClosed_of_isOpen ho)
  let B := ⋃ p ∈ t, D p
  have hBc : IsCompact B := t.isCompact_biUnion (fun p _ => hDc p)
  have hBH : B ⊆ (H : Set G) := by
    intro b hb
    rcases Set.mem_iUnion.mp hb with ⟨p, hb⟩
    rcases Set.mem_iUnion.mp hb with ⟨_, hb⟩
    rcases hb with ⟨k, ⟨_, hk⟩, rfl⟩
    rcases hk with ⟨h, hh, rfl⟩
    simpa using hh
  let C : Set H := Subtype.val ⁻¹' B
  have hCc : IsCompact C := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    simpa [C, Set.image_preimage_eq_inter_range, Set.inter_eq_left.mpr hBH] using hBc
  refine ⟨C, hCc, ?_⟩
  intro h
  obtain ⟨k, hk, hpk⟩ := hrep h.val
  have hkJ : k ∈ J := by
    have hx := J.div_mem ((show H ≤ J from le_sup_left) h.prop)
      ((show P ≤ J from le_sup_right) hpk)
    simpa using hx
  rcases Set.mem_iUnion.mp (ht ⟨hk,hkJ⟩) with ⟨p, hp⟩
  rcases Set.mem_iUnion.mp hp with ⟨hpt, hkp⟩
  let b := p.val⁻¹ * k
  have hbB : b ∈ B := Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpt, k, ⟨⟨hk,hkJ⟩, hkp⟩, rfl⟩⟩
  refine ⟨⟨b, hBH hbB⟩, hbB, ?_⟩
  have := P.mul_mem hpk p.prop
  simpa [b, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this

variable {F : Type} [Field F] [NumberField F]

theorem normOne_sixth_unit_quotient_compact (A : SArithmeticData F) :
    CompactSpace (A.G1 ⧸ A.Gamma1) := by
  classical
  let N := IdeleGroup.normOneSubgroup (K := F)
  let P := (IdeleGroup.principalSubgroup F).subgroupOf N
  let K : Set N := Subtype.val ⁻¹' IdeleGroup.compactNormOneClassCover
  have hK : IsCompact K := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [Set.image_preimage_eq_of_subset]
    · exact IdeleGroup.isCompact_compactNormOneClassCover
    · intro k hk
      exact ⟨⟨k, IdeleGroup.compactNormOneClassCover_subset_normOne hk⟩, rfl⟩
  have hrep : ∀ g : N, ∃ k ∈ K, g / k ∈ P := by
    intro g
    have hg : QuotientGroup.mk' (IdeleGroup.principalSubgroup F) g.val ∈
        IdeleClassGroup.normOneSubgroup (K := F) :=
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff g.val).2 g.prop
    change QuotientGroup.mk' (IdeleGroup.principalSubgroup F) g.val ∈
      (IdeleClassGroup.normOneSubgroup (K := F) : Set (IdeleClassGroup F)) at hg
    rw [← IdeleClassGroup.image_compactNormOneClassCover] at hg
    obtain ⟨k, hk, he⟩ := hg
    refine ⟨⟨k, IdeleGroup.compactNormOneClassCover_subset_normOne hk⟩, hk, ?_⟩
    change g.val / k ∈ IdeleGroup.principalSubgroup F
    exact QuotientGroup.eq_iff_div_mem.mp he.symm
  obtain ⟨C, hC, hCrep⟩ := compact_reps_open A.H P A.isOpen_H K hK hrep
  obtain ⟨e, he⟩ := A.exists_supportedChart
  let f : A.H →* A.G1 := (MonoidHom.fst A.G1 A.C).comp e.toMonoidHom
  have hf : Continuous f := continuous_fst.comp e.continuous
  let D := f '' C
  have hD : IsCompact D := hC.image hf
  have hDrep : ∀ g : A.G1, ∃ d ∈ D, g / d ∈ A.L := by
    intro g
    let h := e.symm (g, 1)
    obtain ⟨c, hc, hpc⟩ := hCrep h
    have hpc' : h / c ∈ A.principalIntersection := hpc
    rw [A.principalIntersection_eq_range] at hpc'
    obtain ⟨u, hu⟩ := hpc'
    have hu' : f (h / c) = A.diagonalS u := by
      rw [← hu]
      exact congrArg Prod.fst (A.supportedChart_principal e he u)
    refine ⟨f c, ⟨c, hc, rfl⟩, u, ?_⟩
    have hf_h : f h = g := by
      change (e (e.symm (g, 1))).1 = g
      rw [e.apply_symm_apply]
    rw [map_div, hf_h] at hu'
    exact hu'.symm
  letI := SArithmeticData.sunitSixthPowerQuotient_finite F A
  letI : Finite A.UnitQuotient := Finite.of_equiv (PowerQuotient A.Rˣ 6)
    (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv A.U A.Rˣ 6 A.unitEquiv).symm.toEquiv
  let r : A.UnitQuotient → A.U := Quotient.out
  let B : Set A.G1 := ⋃ q : A.UnitQuotient,
    (fun d : A.G1 => d * A.diagonalS (r q)) '' D
  have hB : IsCompact B := isCompact_iUnion fun q =>
    hD.image (continuous_mul_const _)
  have hsurj : QuotientGroup.mk' A.Gamma1 '' B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective A.Gamma1 x
    obtain ⟨d, hd, u, hu⟩ := hDrep g
    let q : A.UnitQuotient := QuotientGroup.mk' A.unitSixthPowers u
    have hq : u / r q ∈ A.unitSixthPowers := by
      apply QuotientGroup.eq_iff_div_mem.mp
      exact (Quotient.out_eq q).symm
    have hgam : A.diagonalS (u / r q) ∈ A.Gamma1 := by
      rw [A.Gamma1_eq_sixthPower_image]
      exact ⟨u / r q, hq, rfl⟩
    refine ⟨d * A.diagonalS (r q), Set.mem_iUnion.mpr ⟨q, d, hd, rfl⟩, ?_⟩
    apply QuotientGroup.eq_iff_div_mem.mpr
    have hgu : g = d * A.diagonalS u := by
      have := congrArg (fun z : A.G1 => d * z) hu
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this.symm
    rw [hgu]
    simpa [map_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      A.Gamma1.inv_mem hgam
  apply isCompact_univ_iff.mp
  rw [← hsurj]
  exact hB.image QuotientGroup.continuous_mk

end
end DedekindZetaZeroFree.ArithmeticContext

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.SixthPowerUnitDiscreteness
section






namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

private theorem principalIntersection_closed :
    IsClosed (A.principalIntersection : Set A.H) :=
  (IdeleGroup.principalSubgroup_isClosed (K := F)).preimage
    (continuous_subtype_val.comp continuous_subtype_val)

private theorem principalIntersection_discrete :
    IsDiscrete (A.principalIntersection : Set A.H) := by
  have hd : IsDiscrete (IdeleGroup.principalSubgroup F : Set (IdeleGroup F)) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  exact hd.preimage
    (continuous_subtype_val.comp continuous_subtype_val).continuousOn
    (Subtype.val_injective.comp Subtype.val_injective)

private theorem Lambda_closed_discrete :
    IsClosed (A.Lambda : Set (A.G1 × A.C)) ∧
      IsDiscrete (A.Lambda : Set (A.G1 × A.C)) := by
  obtain ⟨e, he⟩ := A.exists_supportedChart
  have hset : e '' (A.principalIntersection : Set A.H) =
      (A.Lambda : Set (A.G1 × A.C)) := by
    rw [← A.principalIntersection_map_supportedChart e he]
    rfl
  constructor
  · rw [← hset]
    exact e.toHomeomorph.isClosedMap _ (principalIntersection_closed A)
  · rw [← hset]
    exact (principalIntersection_discrete A).image e.toHomeomorph.isInducing

 theorem finite_L_inter_compact (K : Set A.G1) (hK : IsCompact K) :
    Set.Finite {l : A.L | (l : A.G1) ∈ K} := by
  obtain ⟨hc, hd⟩ := Lambda_closed_discrete A
  have hfin : Set.Finite ((K ×ˢ Set.univ) ∩ (A.Lambda : Set (A.G1 × A.C))) :=
    ((hK.prod isCompact_univ).inter_right hc).finite (hd.mono Set.inter_subset_right)
  have him : Set.Finite (K ∩ (A.L : Set A.G1)) := by
    apply (hfin.image Prod.fst).subset
    rintro l ⟨hlK, hlL⟩
    obtain ⟨u, rfl⟩ := hlL
    refine ⟨A.unitGraph u, ⟨⟨hlK, Set.mem_univ _⟩, ?_⟩, rfl⟩
    exact ⟨u, rfl⟩
  exact (him.preimage (f := fun l : A.L => (l : A.G1))
    Subtype.val_injective.injOn).subset (fun l hl => ⟨hl, l.prop⟩)

instance discreteTopology_L : DiscreteTopology A.L := by
  apply continuous_subtype_val.discrete_of_tendsto_cofinite_cocompact
  exact tendsto_cofinite_cocompact_iff.mpr (finite_L_inter_compact A)

instance discreteTopology_Gamma1 : DiscreteTopology A.Gamma1 := by
  letI : DiscreteTopology (A.L : Set A.G1) := A.discreteTopology_L
  exact (Topology.IsEmbedding.inclusion A.Gamma1_le_L).discreteTopology

instance countable_Gamma1 : Countable A.Gamma1 := by
  letI : Countable F := (Module.finBasis ℚ F).repr.injective.countable
  letI : Countable Fˣ := Units.val_injective.countable
  letI : Countable A.L := (Set.countable_range A.diagonalS).to_subtype
  exact (Set.inclusion_injective A.Gamma1_le_L).countable

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.NormOneSUnitCompactness
section






open scoped NumberField
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree
namespace SArithmeticData

noncomputable section

variable {F : Type} [Field F] [NumberField F] (A : SArithmeticData F)

def normOneClassQuotient (_A : SArithmeticData F) :
    IdeleGroup.normOneSubgroup (K := F) →*
      IdeleClassGroup.normOneSubgroup (K := F) :=
  ((QuotientGroup.mk' (IdeleGroup.principalSubgroup F)).comp
    (IdeleGroup.normOneSubgroup (K := F)).subtype).codRestrict _ fun a =>
      (IdeleClassGroup.mk_mem_normOneSubgroup_iff a.val).2 a.prop

def supportedClassMap : A.H →* IdeleClassGroup.normOneSubgroup (K := F) :=
  A.normOneClassQuotient.comp A.H.subtype

def J : Subgroup (IdeleClassGroup.normOneSubgroup (K := F)) :=
  A.supportedClassMap.range

def supportedClassRestriction : A.H →* A.J :=
  A.supportedClassMap.rangeRestrict

private theorem continuous_normOneClassQuotient : Continuous A.normOneClassQuotient := by
  exact (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _

private theorem isOpenMap_normOneClassQuotient : IsOpenMap A.normOneClassQuotient := by
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup F)
  let T : Set (IdeleClassGroup F) := IdeleClassGroup.normOneSubgroup (K := F)
  have h : (IdeleGroup.normOneSubgroup (K := F) : Set (IdeleGroup F)) = q ⁻¹' T := by
    ext a
    exact (IdeleClassGroup.mk_mem_normOneSubgroup_iff a).symm
  exact ((QuotientGroup.isOpenMap_coe (N := IdeleGroup.principalSubgroup F)).restrictPreimage T).comp
    (Homeomorph.setCongr h).isOpenMap

private theorem isOpenMap_supportedClassMap : IsOpenMap A.supportedClassMap := by
  exact (isOpenMap_normOneClassQuotient A).domRestrict A.isOpen_H

theorem isOpen_J :
    IsOpen (A.J : Set (IdeleClassGroup.normOneSubgroup (K := F))) := by
  change IsOpen (Set.range A.supportedClassMap)
  simpa only [Set.image_univ] using isOpenMap_supportedClassMap A Set.univ isOpen_univ

theorem isClosed_J :
    IsClosed (A.J : Set (IdeleClassGroup.normOneSubgroup (K := F))) := by
  exact A.J.isClosed_of_isOpen A.isOpen_J

theorem continuous_supportedClassRestriction :
    Continuous A.supportedClassRestriction := by
  exact ((continuous_normOneClassQuotient A).comp continuous_subtype_val).subtype_mk _

theorem isOpenMap_supportedClassRestriction :
    IsOpenMap A.supportedClassRestriction := by
  exact (isOpenMap_supportedClassMap A).codRestrict _

theorem surjective_supportedClassRestriction :
    Function.Surjective A.supportedClassRestriction := by
  exact A.supportedClassMap.rangeRestrict_surjective

theorem ker_supportedClassRestriction :
    A.supportedClassRestriction.ker = A.principalIntersection := by
  ext h
  change A.supportedClassRestriction h = 1 ↔ h.1.1 ∈ IdeleGroup.principalSubgroup F
  rw [← Subtype.val_inj]
  change A.supportedClassMap h = 1 ↔ _
  rw [← Subtype.val_inj]
  exact QuotientGroup.eq_one_iff h.1.1

theorem exists_supportedClassQuotientHomeomorph :
    ∃ e : (A.H ⧸ A.principalIntersection) ≃ₜ* A.J,
      ∀ h : A.H, e (QuotientGroup.mk' A.principalIntersection h) =
        A.supportedClassRestriction h := by
  let e : (A.H ⧸ A.principalIntersection) ≃* A.J :=
    (QuotientGroup.quotientMulEquivOfEq A.ker_supportedClassRestriction.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective A.supportedClassRestriction
        A.surjective_supportedClassRestriction)
  have he (h : A.H) : e (QuotientGroup.mk' A.principalIntersection h) =
      A.supportedClassRestriction h := rfl
  have hc : Continuous e := by
    apply (QuotientGroup.isOpenQuotientMap_mk (N := A.principalIntersection)).continuous_comp_iff.mp
    exact A.continuous_supportedClassRestriction
  have ho : IsOpenMap e := by
    apply IsOpenMap.of_comp QuotientGroup.continuous_mk
      (QuotientGroup.mk'_surjective A.principalIntersection)
    exact A.isOpenMap_supportedClassRestriction
  exact ⟨{ e with
    continuous_toFun := hc
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen hc ho).continuous_invFun }, he⟩

theorem sCoordinatesRaw_H_norm (h : A.H) :
    A.norm (A.sCoordinatesRaw h.1.1) = 1 := by
  rw [A.sCoordinatesRaw_norm h.1.1 h.2]
  have hn : IdeleGroup.absoluteNorm h.1.1 = 1 := h.1.2
  simp [hn]

def sCoordinates : A.H →* A.G1 where
  toFun h := ⟨A.sCoordinatesRaw h.1.1, A.sCoordinatesRaw_H_norm h⟩
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · funext w
      exact congrFun (map_one ContinuousMulEquiv.piUnits) w
    · rfl
  map_mul' h k := by
    apply Subtype.ext
    apply Prod.ext
    · funext w
      exact congrFun (map_mul ContinuousMulEquiv.piUnits h.1.1.1 k.1.1.1) w
    · rfl

theorem exists_supportedUnitQuotientProjection :
    ∃ p : (A.H ⧸ A.principalIntersection) →* (A.G1 ⧸ A.L),
      Continuous p ∧ Function.Surjective p ∧
        ∀ h : A.H, p (QuotientGroup.mk' A.principalIntersection h) =
          QuotientGroup.mk' A.L (A.sCoordinates h) := by
  obtain ⟨e, he⟩ := A.exists_supportedChart
  have hs (h : A.H) : A.sCoordinates h = (e h).1 := by
    apply Subtype.ext
    exact (he h).1.symm
  have hc : Continuous A.sCoordinates := by
    convert continuous_fst.comp e.continuous using 1
    funext h
    exact hs h
  have hsur : Function.Surjective A.sCoordinates := by
    intro g
    refine ⟨e.symm (g, 1), ?_⟩
    rw [hs, e.apply_symm_apply]
  have hsub : A.principalIntersection ≤ A.L.comap A.sCoordinates := by
    rw [A.principalIntersection_eq_range]
    rintro h ⟨u, rfl⟩
    change A.sCoordinates (A.principalSupported u) ∈ A.diagonalS.range
    refine ⟨u, ?_⟩
    apply Subtype.ext
    rfl
  let p := QuotientGroup.map A.principalIntersection A.L A.sCoordinates hsub
  refine ⟨p, ?_, ?_, fun h => rfl⟩
  · apply (QuotientGroup.isOpenQuotientMap_mk (N := A.principalIntersection)).continuous_comp_iff.mp
    exact QuotientGroup.continuous_mk.comp hc
  · exact QuotientGroup.map_surjective_of_surjective A.principalIntersection A.L
      A.sCoordinates ((QuotientGroup.mk'_surjective A.L).comp hsur) hsub

instance compactSpace_J : CompactSpace A.J := by
  exact isCompact_iff_compactSpace.mp A.isClosed_J.isCompact

instance compactSpace_supportedPrincipalQuotient :
    CompactSpace (A.H ⧸ A.principalIntersection) := by
  obtain ⟨e, he⟩ := A.exists_supportedClassQuotientHomeomorph
  exact e.toHomeomorph.symm.compactSpace

instance compactSpace_LQuotient : CompactSpace (A.G1 ⧸ A.L) := by
  obtain ⟨p, hc, hs, hp⟩ := A.exists_supportedUnitQuotientProjection
  exact hs.compactSpace hc

end
end SArithmeticData
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.RationalMatrices
section







noncomputable section
namespace DedekindZetaZeroFree.ActualQuotientTopology.Arithmetic
open Topology
open scoped NumberField Classical

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev RawCover := KPAdelicCoverRestrictedProduct.CubicPGL2Adelic F ζ hζ
abbrev rawRationalSubgroup : Subgroup (RawCover F ζ hζ) :=
  (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ).range

abbrev RawArchGroup := NumberField.InfinitePlace F → Matrix.ProjGenLinGroup (Fin 2) ℂ

def rawGLArchProjection : KPAdelicCoverRestrictedProduct.AdelicGL2 F →* RawArchGroup F where
  toFun g w := Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.map
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
        (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w))) g)
  map_one' := by ext w; simp
  map_mul' := by intro g h; ext w; simp

 theorem rawScalars_le_arch_kernel :
    KPAdelicCoverRestrictedProduct.scalarSubgroup F ≤ (rawGLArchProjection F ζ hζ).ker := by
  rintro g ⟨u, rfl⟩
  ext w
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u)) = 1
  rw [Matrix.GeneralLinearGroup.map_scalar, Matrix.ProjGenLinGroup.mk_scalar]

def rawArchProjection : RawCover F ζ hζ →* RawArchGroup F :=
  (QuotientGroup.lift (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
    (rawGLArchProjection F ζ hζ) (rawScalars_le_arch_kernel F ζ hζ)).comp
      (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ)

 def adjHom {R : Type*} [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* Equiv.Perm (Matrix (Fin 2) (Fin 2) R) :=
  (MulAction.toPermHom (ConjAct (Matrix.GeneralLinearGroup (Fin 2) R)) _).comp
    ConjAct.toConjAct.toMonoidHom

private theorem adjHom_apply {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (m : Matrix (Fin 2) (Fin 2) R) :
    adjHom g m = g.val * m * g.inv := rfl

 theorem adjHom_scalar {R : Type*} [CommRing R] (u : Rˣ) :
    adjHom (Matrix.GeneralLinearGroup.scalar (Fin 2) u) = 1 := by
  apply Equiv.ext
  intro m
  change (Matrix.scalar (Fin 2) u.val * m) *
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u).inv = m
  rw [Matrix.scalar_comm _ (fun _ => Commute.all _ _), mul_assoc]
  simpa using congrArg (fun n : Matrix (Fin 2) (Fin 2) R => m * n)
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u).val_inv

 def adelicAdj : KPAdelicCoverRestrictedProduct.AdelicPGL2 F →*
    Equiv.Perm (Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) :=
  QuotientGroup.lift _ adjHom (by
    rintro g ⟨u, rfl⟩
    exact adjHom_scalar u)

private theorem scalar_of_adj_singles {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (hg : ∀ i j, adjHom g (Matrix.single i j 1) = Matrix.single i j 1) :
    g ∈ (Matrix.GeneralLinearGroup.scalar (Fin 2)).range := by
  rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar,
    Matrix.mem_range_scalar_iff_commute_single']
  intro i j
  have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) R => m * g.val) (hg i j)
  rw [adjHom_apply, mul_assoc, g.inv_val, mul_one] at h
  exact h.symm

private theorem adelicAdj_continuous (i j k l : Fin 2) :
    Continuous (fun x : KPAdelicCoverRestrictedProduct.AdelicPGL2 F =>
      adelicAdj F x (Matrix.single i j 1) k l) := by
  apply (QuotientGroup.isQuotientMap_mk
    (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).continuous_iff.mpr
  change Continuous (fun g : KPAdelicCoverRestrictedProduct.AdelicGL2 F =>
    (g.val * Matrix.single i j 1 * g.inv :
      Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) k l)
  exact (continuous_apply l).comp ((continuous_apply k).comp
    ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_coe_inv))

private theorem map_scalar_detect {R S : Type*} [Field R] [CommRing S] [Nontrivial S]
    (f : R →+* S) (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (hg : Matrix.GeneralLinearGroup.map f g ∈
      (Matrix.GeneralLinearGroup.scalar (Fin 2)).range) :
    g ∈ (Matrix.GeneralLinearGroup.scalar (Fin 2)).range := by
  obtain ⟨u, hu⟩ := hg
  have he (i j : Fin 2) : f (g i j) =
      (Matrix.GeneralLinearGroup.scalar (Fin 2) u) i j :=
    congrArg (fun m : Matrix.GeneralLinearGroup (Fin 2) S => m i j) hu.symm
  have h00 : f (g 0 0) = (u : S) := by simpa using he 0 0
  have hn : g 0 0 ≠ 0 := by
    intro h
    exact u.ne_zero (by simpa [h] using h00.symm)
  refine ⟨Units.mk0 (g 0 0) hn, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  apply f.injective
  by_cases hij : i = j
  · subst j
    simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar,
      Matrix.diagonal, h00] using (he i i).symm
  · simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar,
      Matrix.diagonal, hij] using (he i j).symm

private theorem rational_adj_formula (g : KubotaRankTwo.GL2 F) (i j k l : Fin 2) :
    adelicAdj F (KPRationalAdelicSplitting.rationalPGLBase F
      (KPRationalAdelicSplitting.rationalPGLQuotient F g)) (Matrix.single i j 1) k l =
    algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F)
      (adjHom g (Matrix.single i j 1) k l) := by
  change (adjHom (Matrix.GeneralLinearGroup.map
    (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F)) g)) _ k l = _
  change ((g.val.map (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F))) *
    Matrix.single i j 1 * g.inv.map (algebraMap F
      (KPAdelicCoverRestrictedProduct.Adeles F)) :
      Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) k l = _
  rw [← map_one (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F)),
    ← Matrix.map_single, ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

private theorem rational_arch_injective :
    Function.Injective ((rawArchProjection F ζ hζ).comp
      (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ)) := by
  apply (((rawArchProjection F ζ hζ).comp
    (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ)).ker_eq_bot_iff).mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 1
  induction x using QuotientGroup.induction_on with
  | H g =>
    apply (QuotientGroup.eq_one_iff _).mpr
    have w : NumberField.InfinitePlace F := Classical.choice inferInstance
    have hw := congrArg (fun a : RawArchGroup F => a w) hx
    have hf : Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map
        (((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
          (KPHilbert.infinite_isComplex F ζ hζ w)).toRingHom.comp
          (KPAdelicCoverRestrictedProduct.adeleEval F (Sum.inl w))).comp
          (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F))) g) = 1 := by
      change Matrix.ProjGenLinGroup.mk _ = 1 at hw
      change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map _
        (KPAdelicCoverRestrictedProduct.projection F ζ hζ
          (KPAdelicCoverRestrictedProduct.rationalSection F ζ hζ g))) = 1 at hw
      rw [KPAdelicCoverRestrictedProduct.projection_rationalSection] at hw
      simpa [KPAdelicCoverRestrictedProduct.rationalBase,
        Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply] using hw
    apply map_scalar_detect (S := ℂ) _ g
    rwa [Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.center_eq_range_scalar] at hf

private theorem rational_discrete :
    DiscreteTopology (rawRationalSubgroup F ζ hζ) := by
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hc := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.2.continuous
  obtain ⟨U, hU, hU0, hdiag⟩ := KPAdelicDiagonal.exists_open_diag_preimage_zero F
  let f := fun (i j k l : Fin 2) (γ : rawRationalSubgroup F ζ hζ) =>
    adelicAdj F (KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ γ)
      (Matrix.single i j 1) k l - (Matrix.single i j 1 :
        Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) k l
  have hcont (i j k l : Fin 2) : Continuous (f i j k l) :=
    ((adelicAdj_continuous F i j k l).comp
      (hc.comp continuous_subtype_val)).sub continuous_const
  let V : Set (rawRationalSubgroup F ζ hζ) :=
    ⋂ i, ⋂ j, ⋂ k, ⋂ l, (f i j k l) ⁻¹' U
  have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun l => hU.preimage (hcont i j k l)
  have he : V = {1} := by
    ext γ
    simp only [V, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hγ
      obtain ⟨x, hx⟩ := γ.property
      have hxV (i j k l : Fin 2) :
          adelicAdj F (KPRationalAdelicSplitting.rationalPGLBase F x)
            (Matrix.single i j 1) k l - (Matrix.single i j 1 :
              Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) k l ∈ U := by
        have hh := hγ i j k l
        dsimp [f] at hh
        rw [← hx] at hh
        have hh' := congrArg (fun t => t x)
          (KPRationalAdelicSplitting.rationalPGL_splitting F ζ hζ).2
        simp only [MonoidHom.comp_apply] at hh'
        rw [hh'] at hh
        exact hh
      have hx1 : x = 1 := by
        induction x using QuotientGroup.induction_on with
        | H g =>
          apply (QuotientGroup.eq_one_iff _).mpr
          apply scalar_of_adj_singles g
          intro i j
          ext k l
          have hh := hxV i j k l
          change adelicAdj F (KPRationalAdelicSplitting.rationalPGLBase F
            (KPRationalAdelicSplitting.rationalPGLQuotient F g))
            (Matrix.single i j 1) k l - _ ∈ U at hh
          rw [rational_adj_formula] at hh
          have hs : (Matrix.single i j 1 :
              Matrix (Fin 2) (Fin 2) (KPAdelicCoverRestrictedProduct.Adeles F)) k l =
              algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F)
                ((Matrix.single i j 1 : Matrix (Fin 2) (Fin 2) F) k l) := by
            have hm := Matrix.map_single i j (1 : F)
              (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F))
            simpa using congrArg (fun m => m k l) hm.symm
          rw [hs, ← map_sub] at hh
          have hz : adjHom g (Matrix.single i j 1) k l -
              (Matrix.single i j 1 : Matrix (Fin 2) (Fin 2) F) k l = 0 := by
            have hm : adjHom g (Matrix.single i j 1) k l -
                (Matrix.single i j 1 : Matrix (Fin 2) (Fin 2) F) k l ∈
                (algebraMap F (KPAdelicCoverRestrictedProduct.Adeles F)) ⁻¹' U := hh
            rw [hdiag] at hm
            exact hm
          exact sub_eq_zero.mp hz
      apply Subtype.ext
      simpa [hx1] using hx.symm
    · rintro rfl i j k l
      simpa [f] using hU0
  apply discreteTopology_of_isOpen_singleton_one
  rwa [he] at hV

theorem rawRational_arithmetic_certificate :
    IsClosed (rawRationalSubgroup F ζ hζ : Set (RawCover F ζ hζ)) ∧
      IsDiscrete (rawRationalSubgroup F ζ hζ : Set (RawCover F ζ hζ)) ∧
      Function.Injective ((rawArchProjection F ζ hζ).comp
        (rawRationalSubgroup F ζ hζ).subtype) := by
  letI := rational_discrete F ζ hζ
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).1
  letI := (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  refine ⟨Subgroup.isClosed_of_discreteTopology,
    isDiscrete_iff_discreteTopology.mpr inferInstance, ?_⟩
  intro x y hxy
  obtain ⟨a, ha⟩ := x.property
  obtain ⟨b, hb⟩ := y.property
  apply Subtype.ext
  have hab : a = b := rational_arch_injective F ζ hζ (by
    change rawArchProjection F ζ hζ
      (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ a) =
      rawArchProjection F ζ hζ
        (KPRationalAdelicSplitting.rationalPGLHom F ζ hζ b)
    rw [ha, hb]
    exact hxy)
  rw [← ha, ← hb, hab]

end DedekindZetaZeroFree.ActualQuotientTopology.Arithmetic

end

end
