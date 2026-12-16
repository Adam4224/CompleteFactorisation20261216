-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Torsion
public import OneNormKW.NumberTheory.NumberField.Cyclotomic.KroneckerWeberPrereqs

/-! Cyclic two-power Kronecker–Weber, extracted from Xavier Roblot's Mathlib PR 46376 at ed1c90c391b345b5a5e010f3e0be3c7804c4d3b2. -/
@[expose] public section

open NumberField Ideal Polynomial Pointwise IntermediateField Module IsCyclotomicExtension
  nonZeroDivisors IsDedekindDomain FractionalIdeal

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

section Ramification

/-- Tame Abhyankar: for a Galois `K/ℚ`, Galois intermediate fields `E`, `F` with `E ⊔ F = ⊤`, and
a prime `p ∤ [K:ℚ]`, the ramification index of `p` in `K` is the lcm of its ramification indices in
`E` and `F`. -/
theorem ramificationIdxIn_sup_eq_lcm {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {E F : IntermediateField ℚ K} [IsGalois ℚ E] [IsGalois ℚ F] (hEF : E ⊔ F = ⊤)
    (htame : ¬ p ∣ finrank ℚ K) :
    (span {(p : ℤ)}).ramificationIdxIn (𝓞 K) =
      Nat.lcm ((span {(p : ℤ)}).ramificationIdxIn (𝓞 E))
        ((span {(p : ℤ)}).ramificationIdxIn (𝓞 F)) := by
  obtain ⟨𝔓, _, h𝔓⟩ : ∃ 𝔓 : Ideal (𝓞 K), 𝔓.IsMaximal ∧ 𝔓.LiesOver (span {(p : ℤ)}) :=
    exists_maximal_ideal_liesOver_of_isIntegral (span {(p : ℤ)})
  have : IsCyclic (inertia Gal(K/ℚ) 𝔓) := by
    have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
    apply isCyclic_inertia'
    rw [card_inertia_notMem_iff, ← over_def _ (span {(p : ℤ)}), absNorm_eq_natCard,
      Int.card_ideal_quot, ← ramificationIdxIn_eq_ramificationIdx (span {(p : ℤ)}) _ Gal(K/ℚ)]
    contrapose htame
    exact htame.trans <| RingOfIntegers.rank K ▸ ramificationIdxIn_dvd_finrank _ _ Gal(K/ℚ)
  have : E.fixingSubgroup.subgroupOf (inertia Gal(K/ℚ) 𝔓) ⊓
      F.fixingSubgroup.subgroupOf (inertia Gal(K/ℚ) 𝔓) = ⊥ := by
    rw [← Subgroup.subgroupOf_inf, ← fixingSubgroup_sup, hEF, fixingSubgroup_top,
      Subgroup.bot_subgroupOf]
  rw [← card_inertia_eq_ramificationIdxIn (G := Gal(K/ℚ)) _ 𝔓,
    ← Subgroup.lcm_index_eq_card_of_isCyclic_of_inf_eq_bot this]
  congr
  · rw [Subgroup.index_eq_iff_card_mul_eq_card,
      Nat.card_congr (E.fixingSubgroup.subgroupOfEquivComm (inertia Gal(K/ℚ) 𝔓)).toEquiv,
      subgroupOf_inertia, card_inertia_eq_ramificationIdxIn (under (𝓞 E) 𝔓),
      card_inertia_eq_ramificationIdxIn (span {(p : ℤ)}), mul_comm,
      ramificationIdxIn_mul_ramificationIdxIn _ Gal(E/ℚ) _ Gal(K/ℚ) Gal(K/E)]
  · rw [Subgroup.index_eq_iff_card_mul_eq_card,
      Nat.card_congr (F.fixingSubgroup.subgroupOfEquivComm (inertia Gal(K/ℚ) 𝔓)).toEquiv,
      subgroupOf_inertia, card_inertia_eq_ramificationIdxIn (under (𝓞 F) 𝔓),
      card_inertia_eq_ramificationIdxIn (span {(p : ℤ)}), mul_comm,
      ramificationIdxIn_mul_ramificationIdxIn _ Gal(F/ℚ) _ Gal(K/ℚ) Gal(K/F)]

section

variable {q : ℕ} [hq : Fact q.Prime] (hqp : q ≠ p) {L : Type*} [Field L] [NumberField L]
  [IsAbelianGalois ℚ L] {K E : IntermediateField ℚ L} [IsGalois ℚ K] [IsGalois ℚ E]
  [IsCyclotomicExtension {q} ℚ E] {m : ℕ} (hK : finrank ℚ K = p ^ m) (htop : K ⊔ E = ⊤)
  (htame : ¬ q ∣ finrank ℚ L) (𝔔 : Ideal (𝓞 L)) [𝔔.IsMaximal] [h𝔔 : 𝔔.LiesOver (span {(q : ℤ)})]

include hqp hK htop htame

/-- In an abelian `L/ℚ` with `E = ℚ(ζ_q) ⊆ L` and `K ⊆ L` of degree `p ^ m` such that `K ⊔ E = ⊤`, a
tame prime `q` has ramification index `q - 1` in `L`, and the prime of `E` below a prime `𝔔 ∣ q`
of `𝓞 L` has ramification index `1` in `L`. -/
lemma ramificationIdx_eq_of_sup_eq_top :
    (span {(q : ℤ)}).ramificationIdxIn (𝓞 L) = q - 1 ∧
      (under (𝓞 E) 𝔔).ramificationIdxIn (𝓞 L) = 1 := by
  suffices (span {(q : ℤ)}).ramificationIdxIn (𝓞 L) = q - 1 by
    refine ⟨this, ?_⟩
    rw [← mul_right_inj' (ramificationIdxIn_ne_zero Gal(E/ℚ) (p := span {(q : ℤ)}) (B := 𝓞 E)),
      ramificationIdxIn_mul_ramificationIdxIn _ Gal(E/ℚ) _ Gal(L/ℚ) Gal(L/E), this,
      Rat.ramificationIdxIn_eq_of_prime q, mul_one]
  have : FaithfulSMul Gal(K/ℚ) (𝓞 K) := IsGaloisGroup.faithful ℤ
  have := ramificationIdxIn_sup_eq_lcm htop htame
  rwa [Rat.ramificationIdxIn_eq_of_prime q E, Nat.lcm_eq_right] at this
  rw [← card_inertia_eq_ramificationIdxIn (span {(q : ℤ)}) (under (𝓞 K) 𝔔) (G := Gal(K/ℚ))]
  have := card_inertia_dvd_card_sub_one' (G := Gal(K/ℚ)) (S := 𝓞 K) (R := ℤ) (under (𝓞 K) 𝔔) ?_
  · rwa [under_under, ← (liesOver_iff _ _).mp h𝔔, Int.card_ideal_quot] at this
  rw [card_inertia_eq_ramificationIdxIn (span {(q : ℤ)})]
  rw [← Int.cast_natCast, Int.cast_mem_ideal_iff, under_under, ← (liesOver_iff _ _).mp h𝔔,
    absNorm_eq_natCard, Int.card_ideal_quot, Int.natCast_dvd_natCast]
  refine fun h ↦ hqp ?_
  have := h.trans <| ramificationIdxIn_dvd_finrank (span {(q : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [RingOfIntegers.rank, hK] at this
  exact Nat.prime_eq_prime_of_dvd_pow hq.out hp.out this

/-- In an abelian `L/ℚ` with `E = ℚ(ζ_q) ⊆ L` and `K ⊆ L` of degree `p ^ m` such that `K ⊔ E = ⊤`,
the inertia group of a tame prime `𝔔 ∣ q` of `𝓞 L` is a complement of `Gal(L/E)`. -/
lemma inertia_isComplement_fixingSubgroup :
    Subgroup.IsComplement' (Ideal.inertia Gal(L/ℚ) 𝔔) E.fixingSubgroup := by
  obtain ⟨_, _⟩ := ramificationIdx_eq_of_sup_eq_top hqp hK htop htame 𝔔
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
  · rwa [IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank ℚ E L,
      IsGalois.card_fixingSubgroup_eq_finrank, mul_left_inj' finrank_pos.ne',
      Rat.finrank q, Nat.totient_prime hq.out, card_inertia_eq_ramificationIdxIn (span {(q : ℤ)})]
  · rw [disjoint_iff]
    apply Subgroup.eq_bot_of_card_eq
    let H := Ideal.inertia Gal(L/ℚ) 𝔔
    let J := E.fixingSubgroup
    change Nat.card ↥(H ⊓ J) = 1
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ J ≤ J)).toEquiv,
      Subgroup.inf_subgroupOf_right]
    change Nat.card ((Ideal.inertia Gal(L/ℚ) 𝔔).subgroupOf E.fixingSubgroup) = 1
    rwa [subgroupOf_inertia, card_inertia_eq_ramificationIdxIn (under (𝓞 E) 𝔔)]

end

set_option backward.isDefEq.respectTransparency false in
/-- Ramification reduction inside `L = K ⊔ ℚ(ζ_q)`: there is a cyclic `F ≤ L` of `p`-power degree,
unramified at `q` and at every prime where `K` is unramified, with `F ⊔ ℚ(ζ_q) = ⊤`. -/
lemma kw_ramification_reduction_of_sup_eq_top {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) {L : Type*}
    [Field L] [NumberField L] [IsAbelianGalois ℚ L] {K E : IntermediateField ℚ L} [IsGalois ℚ K]
    [IsCyclic Gal(K/ℚ)] [IsGalois ℚ E] [IsCyclotomicExtension {q} ℚ E] {m : ℕ}
    (hK : finrank ℚ K = p ^ m) (htop : K ⊔ E = ⊤) :
    ∃ F : IntermediateField ℚ L, IsGalois ℚ F ∧ IsCyclic Gal(F/ℚ) ∧ (∃ k, finrank ℚ F = p ^ k) ∧
      Algebra.IsUnramifiedIn (𝓞 F) (span {(q : ℤ)}) ∧
        (∀ q' : ℕ, q'.Prime → Algebra.IsUnramifiedIn (𝓞 K) (span {(q' : ℤ)}) →
          Algebra.IsUnramifiedIn (𝓞 F) (span {(q' : ℤ)})) ∧ F ⊔ E = ⊤ := by
  have : Fact q.Prime := ⟨hq⟩
  have htame : ¬ q ∣ finrank ℚ L := fun h ↦ by
    have := h.trans <| finrank_top' (F := ℚ) (E := L) ▸ (htop ▸ finrank_sup_dvd_mul_of_isGalois K E)
    rw [hK, Rat.finrank q, Nat.totient_prime hq] at this
    obtain h | h := hq.dvd_mul.mp this
    · exact hqp <| Nat.prime_eq_prime_of_dvd_pow hq hp.out h
    · grind [Nat.dvd_sub_self_left.mp h, hq.one_lt]
  obtain ⟨𝔔, _, _⟩ : ∃ 𝔔 : Ideal (𝓞 L), 𝔔.IsMaximal ∧ 𝔔.LiesOver (span {(q : ℤ)}) :=
    exists_maximal_ideal_liesOver_of_isIntegral (span {(q : ℤ)})
  obtain ⟨h₁, ⟨e⟩⟩ := IsGaloisGroup.fixedPoints_sup_eq_top_of_isComplement _ _ _ <|
    inertia_isComplement_fixingSubgroup hqp hK htop htame 𝔔
  let f := (restrictRestrictAlgEquivMapHom ℚ K E L).comp
    (((IsGalois.normalAutEquivQuotient (Ideal.inertia Gal(L/ℚ) 𝔔)).symm.trans e).trans
        (fixingSubgroupEquiv E)).toMonoidHom
  have hf : Function.Injective f := (restrictRestrictAlgEquivMapHom_injective _ _ htop).comp
    (((IsGalois.normalAutEquivQuotient (Ideal.inertia Gal(L/ℚ) 𝔔)).symm.trans e).trans
      (fixingSubgroupEquiv E)).injective
  have hdvd : finrank ℚ (fixedField (Ideal.inertia Gal(L/ℚ) 𝔔)) ∣ finrank ℚ K := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Subgroup.card_dvd_of_injective _ hf
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (hK ▸ hdvd)
  let F := fixedField (Ideal.inertia Gal(L/ℚ) 𝔔)
  have : IsGaloisGroup ((inertia Gal(L/ℚ) 𝔔)) F L := .of_fixedPoints_eq Gal(L/ℚ) ℚ L _ F rfl
  refine ⟨F, IsGalois.of_fixedField_normal_subgroup _, isCyclic_of_injective f hf, ⟨k, hk⟩, ?_,
      fun r hr hKr ↦ ?_, h₁⟩
  · exact Ideal.IsInertiaRing.isUnramifiedIn Gal(L/ℚ) 𝔔
  · have : Fact r.Prime := ⟨hr⟩
    obtain rfl | hrq := eq_or_ne q r
    · exact Ideal.IsInertiaRing.isUnramifiedIn Gal(L/ℚ) 𝔔
    · refine Algebra.IsUnramifiedIn.tower_bot <|
        isUnramifiedIn_sup' _ _ htop (by simpa using NeZero.ne _) hKr ?_
      exact isUnramifiedIn_of_isCyclotomicExtension r <|
        (Nat.prime_dvd_prime_iff_eq hr hq).not.mpr hrq.symm

end Ramification

section Subfields

variable {A : Type*} [Field A] [CharZero A]

local instance {K : IntermediateField ℚ A} (E : IntermediateField ℚ K) [NumberField E] :
    NumberField (lift E) :=
  .of_ringEquiv _ _ (liftAlgEquiv E).toRingEquiv

local instance {K : IntermediateField ℚ A} (E : IntermediateField ℚ K) [IsGalois ℚ E] :
    IsGalois ℚ (lift E) :=
  .of_algEquiv (liftAlgEquiv E)

local instance {K : IntermediateField ℚ A} (E : IntermediateField ℚ K) [IsAbelianGalois ℚ E] :
    IsAbelianGalois ℚ (lift E) :=
  .of_algHom (liftAlgEquiv E).symm.toAlgHom

local instance {K : IntermediateField ℚ A} (E : IntermediateField ℚ K) [IsCyclic Gal(E/ℚ)] :
    IsCyclic Gal(lift E/ℚ) :=
  isCyclic_of_surjective (AlgEquiv.autCongr (liftAlgEquiv E)).toMonoidHom
    (AlgEquiv.autCongr _).surjective

local instance {K : IntermediateField ℚ A} (E : IntermediateField ℚ K) [IsTotallyReal E] :
    IsTotallyReal (lift E) :=
  .ofRingEquiv (liftAlgEquiv E).toRingEquiv

local instance {F E : IntermediateField ℚ A} (h : F ≤ E) [NumberField F] :
    NumberField (restrict h) :=
  .of_ringEquiv _ _ (restrictAlgEquiv h).toRingEquiv

local instance {F E : IntermediateField ℚ A} (h : F ≤ E) [IsGalois ℚ F] :
    IsGalois ℚ (restrict h) :=
  .of_algEquiv (restrictAlgEquiv h)

local instance {F E : IntermediateField ℚ A} (h : F ≤ E) [IsAbelianGalois ℚ F] :
    IsAbelianGalois ℚ (restrict h) :=
  .of_algHom (restrictAlgEquiv h).symm.toAlgHom

local instance {F E : IntermediateField ℚ A} (h : F ≤ E) [IsCyclic Gal(F/ℚ)] :
    IsCyclic Gal(restrict h/ℚ) :=
  isCyclic_of_surjective (AlgEquiv.autCongr (restrictAlgEquiv h)).toMonoidHom
    (AlgEquiv.autCongr _).surjective

local instance {F E : IntermediateField ℚ A} (h : F ≤ E) [IsTotallyReal F] :
    IsTotallyReal (restrict h) :=
  .ofRingEquiv (restrictAlgEquiv h).toRingEquiv

/-- For a family `Qζ` of cyclotomic fields, `Qζ (lcm a b) = Qζ a ⊔ Qζ b` when `a, b ≠ 0`. -/
theorem cyclotomic_lcm (Qζ : ℕ → IntermediateField ℚ A) [∀ n, IsCyclotomicExtension {n} ℚ (Qζ n)]
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Qζ (a.lcm b) = Qζ a ⊔ Qζ b := by
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have := isCyclotomicExtension_lcm_sup ℚ A a b (Qζ a) (Qζ b)
  exact isCyclotomicExtension_eq {a.lcm b} ℚ A _ _

omit hp in
/-- Let `C/ℚ` be abelian and unramified outside `p`, and `H` a subgroup of `Gal(C/ℚ)` of index
`p ^ m`. Then the fixed field of `H`, seen in `A`, is a Galois extension of `ℚ` of degree `p ^ m`,
unramified outside `p`. -/
lemma fixedField_spec_of_index_eq_prime_pow {C : IntermediateField ℚ A} [NumberField C]
    [IsAbelianGalois ℚ C] (hCram : UnramifiedOutside C p) {m : ℕ} (H : Subgroup Gal(C/ℚ))
    (hindex : H.index = p ^ m) :
    finrank ℚ (lift (fixedField H)) = p ^ m ∧ IsGalois ℚ (lift (fixedField H)) ∧
      UnramifiedOutside (lift (fixedField H)) p := by
  let F := fixedField H
  refine ⟨?_, inferInstance, ?_⟩
  · rwa [finrank_lift, finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
  · let : Algebra (lift F) C := (inclusion (lift_le _)).toRingHom.toAlgebra
    exact UnramifiedOutside.tower_bot p hCram

/-- A subfield of degree `p` of an abelian extension of `ℚ` is a number field, Galois over `ℚ`, with
cyclic Galois group. -/
lemma numberField_isGalois_isCyclic_of_finrank_eq {L F : IntermediateField ℚ A}
    [IsAbelianGalois ℚ L] (hFL : F ≤ L) (hF : finrank ℚ F = p) :
    NumberField F ∧ IsGalois ℚ F ∧ IsCyclic Gal(F/ℚ) := by
  have : FiniteDimensional ℚ F := Module.finite_of_finrank_pos (hF ▸ hp.out.pos)
  have : IsGalois ℚ F := IsGalois.of_algEquiv (restrictAlgEquiv hFL).symm
  exact ⟨{}, this, isCyclic_of_prime_card (p := p) (by rw [IsGalois.card_aut_eq_finrank, hF])⟩

/-- Two abelian extensions `K₁`, `K₂` of `ℚ` of the same degree `p ^ m`, both unramified outside
`p`, are equal if the compositum `K₁ ⊔ K₂` has only one subfield of degree `p`. (The hypothesis
`huniq` asks this only for subfields unramified outside `p`, which all degree `p` subfields of
`K₁ ⊔ K₂` are.) -/
lemma kw_eq_of_unique_prime_subfield {K₁ K₂ : IntermediateField ℚ A} [NumberField K₁]
    [IsAbelianGalois ℚ K₁] [NumberField K₂] [IsAbelianGalois ℚ K₂] {m : ℕ}
    (hK₁ : finrank ℚ K₁ = p ^ m) (hK₂ : finrank ℚ K₂ = p ^ m) (hK₁ram : UnramifiedOutside K₁ p)
    (hK₂ram : UnramifiedOutside K₂ p)
    (huniq : ∀ (F₁ F₂ : IntermediateField ℚ A) [NumberField F₁] [IsGalois ℚ F₁] [NumberField F₂]
      [IsGalois ℚ F₂], F₁ ≤ K₁ ⊔ K₂ → F₂ ≤ K₁ ⊔ K₂ → finrank ℚ F₁ = p → finrank ℚ F₂ = p →
      UnramifiedOutside F₁ p → UnramifiedOutside F₂ p → F₁ = F₂) :
    K₁ = K₂ := by
  let L := K₁ ⊔ K₂
  let K₁' : IntermediateField ℚ L := restrict le_sup_left
  let K₂' : IntermediateField ℚ L := restrict le_sup_right
  convert_to K₁' = K₂'
  · rw [← lift_inj, lift_restrict, lift_restrict]
  suffices IsCyclic Gal(L/ℚ) by
    rw [← IsGalois.fixingSubgroup_inj, IsCyclic.subgroup_eq_iff_index_eq,
      ← finrank_eq_fixingSubgroup_index, ← finrank_eq_fixingSubgroup_index, finrank_restrict,
      finrank_restrict, hK₁, hK₂]
  have hP : IsPGroup p Gal(L/ℚ) := by
    have := finrank_sup_dvd_mul_of_isGalois K₁ K₂
    rw [hK₁, hK₂, ← pow_add, ← IsGalois.card_aut_eq_finrank] at this
    refine isPGroup_iff_card_dvd_pow.mpr ⟨m + m, this⟩
  have hLram : UnramifiedOutside L p := unramifiedOutside_sup p K₁ K₂ hK₁ram hK₂ram
  by_contra hCL
  obtain ⟨H₁, H₂, h, Hi₁, Hi₂⟩ := (IsPGroup.not_isCyclic_iff_exists_ne_index_eq_prime hP).mp hCL
  refine h ?_
  rw [← IsGalois.fixedField_inj, ← lift_inj]
  have hF₁ : finrank ℚ (lift (fixedField H₁)) = p := by
    rwa [finrank_lift, finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
  have hF₂ : finrank ℚ (lift (fixedField H₂)) = p := by
    rwa [finrank_lift, finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
  obtain ⟨_, _, -⟩ := numberField_isGalois_isCyclic_of_finrank_eq (lift_le _) hF₁
  obtain ⟨_, _, -⟩ := numberField_isGalois_isCyclic_of_finrank_eq (lift_le _) hF₂
  refine huniq (lift (fixedField H₁)) (lift (fixedField H₂)) (lift_le _) (lift_le _) hF₁ hF₂ ?_ ?_
  · let : Algebra (lift (fixedField H₁)) L := (inclusion (lift_le _)).toRingHom.toAlgebra
    exact UnramifiedOutside.tower_bot p hLram
  · let : Algebra (lift (fixedField H₂)) L := (inclusion (lift_le _)).toRingHom.toAlgebra
    exact UnramifiedOutside.tower_bot p hLram

/-- A totally real quadratic field unramified outside `2` has discriminant `8`, that is, it is
`ℚ(√2)`. -/
theorem kw_2_quadratic_real_discr {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (hK : finrank ℚ K = 2) (hKram : UnramifiedOutside K 2) : discr K = 8 := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  obtain ⟨k, hk⟩ : ∃ k, (discr K).natAbs = 2 ^ k := by
    refine ⟨(discr K).natAbs.primeFactorsList.length,
      Nat.eq_prime_pow_of_unique_prime_dvd (by simpa using discr_ne_zero _) fun hp hpd ↦ ?_⟩
    contrapose hpd
    rw [← Int.natCast_dvd, not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)]
    exact hKram _ hp hpd
  replace hk := congr_arg ((↑) : ℕ → ℤ) hk
  rw [Int.natAbs_of_nonneg (QuadraticField.discr_pos K).le, Nat.cast_pow, Nat.cast_ofNat] at hk
  have hD := Int.isFundamentalDiscr_iff_forall_prime.mp
    (QuadraticField.isFundamentalDiscr_discr K)
  match k with
  | 0 => simpa [hk] using QuadraticField.discr_ne_one K
  | 1 => grind
  | 2 => exact (hD.2 2 Nat.prime_two ⟨1, by lia, by lia⟩).elim
  | 3 => simpa using hk
  | n + 4 => exact (hD.2 2 Nat.prime_two ⟨2 ^ (n + 2), by lia, by lia⟩).elim

/-- Two totally real quadratic extensions of `ℚ` unramified outside `2` are equal (both are
`ℚ(√2)`). -/
theorem prop_kw_2_quadratic_real_unique {K₁ K₂ : IntermediateField ℚ A} [NumberField K₁]
    [IsTotallyReal K₁] [NumberField K₂] [IsTotallyReal K₂] (hK₁ : finrank ℚ K₁ = 2)
    (hK₂ : finrank ℚ K₂ = 2) (hK₁ram : UnramifiedOutside K₁ 2) (hK₂ram : UnramifiedOutside K₂ 2) :
    K₁ = K₂ := by
  have : Algebra.IsQuadraticExtension ℚ K₁ := ⟨hK₁⟩
  have : Algebra.IsQuadraticExtension ℚ K₂ := ⟨hK₂⟩
  obtain ⟨e⟩ := (QuadraticField.nonempty_algEquiv_iff_discr_eq K₁ K₂).mpr <| by
    rw [kw_2_quadratic_real_discr hK₁ hK₁ram, kw_2_quadratic_real_discr hK₂ hK₂ram]
  rw [← lift_top _ K₂, ← e.fieldRange_eq_top, lift, AlgHom.map_fieldRange,
    AlgHom.fieldRange_of_normal]

/-- An abelian CM field `C` has a totally real abelian subfield `F` (its maximal real subfield)
with `[C : ℚ] = 2 [F : ℚ]`. -/
lemma exists_maximalReal (C : IntermediateField ℚ A) [NumberField C] [IsCMField C]
    [IsAbelianGalois ℚ C] :
    ∃ (F : IntermediateField ℚ A) (_ : NumberField F) (_ : IsTotallyReal F)
      (_ : IsAbelianGalois ℚ F), F ≤ C ∧ finrank ℚ C = 2 * finrank ℚ F := by
  let H := Subgroup.zpowers (IsCMField.ratComplexConj C)
  let F := lift (fixedField H)
  have hFC : finrank ℚ C = 2 * finrank ℚ F := by
    rw [IsCMField.finrank_eq_two_mul C, finrank_lift,
      ← IsCMField.toSubfield_fixedField_ratComplexConj C]
    rfl
  exact ⟨F, inferInstance, inferInstance, inferInstance, lift_le _, hFC⟩

section CyclotomicFamily

variable (Qζ : ℕ → IntermediateField ℚ A) [∀ n, IsCyclotomicExtension {n} ℚ (Qζ n)]

/-- If `K` is the compositum of finitely many subfields, each contained in a cyclotomic field, then
`K` is contained in a cyclotomic field. -/
lemma kw_reduce_to_prime_power_aux {K : IntermediateField ℚ A} [NumberField K] [IsAbelianGalois ℚ K]
    {ι : Type*} (S : Finset ι) (C : ι → IntermediateField ℚ A) (hC : ∀ i, ∃ n, n ≠ 0 ∧ C i ≤ Qζ n)
    (h : K = ⨆ i ∈ S, C i) :
    ∃ n, n ≠ 0 ∧ K ≤ Qζ n := by
  classical
  induction S using Finset.induction generalizing K with
  | empty => exact ⟨1, one_ne_zero, by simp [h]⟩
  | insert i S hi h_ind =>
    let : Algebra ↑(⨆ i ∈ S, C i) K :=
      (inclusion (h ▸ iSup_le_iSup_of_subset (Finset.subset_insert _ _))).toRingHom.toAlgebra
    have : NumberField ↑(⨆ i ∈ S, C i) := NumberField.of_tower ℚ K _
    have : IsAbelianGalois ℚ ↑(⨆ i ∈ S, C i) := IsAbelianGalois.tower_bot ℚ _ K
    obtain ⟨m, hm₀, hm₁⟩ := h_ind rfl
    obtain ⟨n, hn₀, hn₁⟩ := hC i
    refine ⟨n.lcm m, Nat.lcm_ne_zero hn₀ hm₀, ?_⟩
    rw [h, Finset.iSup_insert, cyclotomic_lcm Qζ hn₀ hm₀]
    exact sup_le_sup hn₁ hm₁

variable [∀ n, NumberField (Qζ n)] [∀ n, IsAbelianGalois ℚ (Qζ n)]

/-- Ramification reduction: given `K/ℚ` cyclic of degree `p ^ m` with `q ≠ p` ramified, there is a
cyclic `F/ℚ` of `p`-power degree, unramified at `q` and at every prime where `K` is unramified,
such that `K ⊔ ℚ(ζ_q) = F ⊔ ℚ(ζ_q)`. -/
lemma kw_ramification_reduction {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) {K : IntermediateField ℚ A}
    [NumberField K] [IsGalois ℚ K] [IsCyclic Gal(K/ℚ)] (hK : ∃ k, finrank ℚ K = p ^ k) :
    ∃ (F : IntermediateField ℚ A) (_ : NumberField F),
      IsGalois ℚ F ∧ IsCyclic Gal(F/ℚ) ∧ (∃ k, finrank ℚ F = p ^ k) ∧
      Algebra.IsUnramifiedIn (𝓞 F) (span {(q : ℤ)}) ∧
      (∀ q' : ℕ, q'.Prime → Algebra.IsUnramifiedIn (𝓞 K) (span {(q' : ℤ)}) →
        Algebra.IsUnramifiedIn (𝓞 F) (span {(q' : ℤ)})) ∧ K ⊔ Qζ q = F ⊔ Qζ q := by
  let L := K ⊔ (Qζ q)
  obtain ⟨k, hK⟩ := hK
  have : IsAbelianGalois ℚ L := by
    have : IsAbelianGalois ℚ K := .of_isCyclic ℚ ↥K
    exact IsAbelianGalois.sup _ _
  let K₀ : IntermediateField ℚ L := restrict le_sup_left
  let E₀ : IntermediateField ℚ L := restrict le_sup_right
  have htop : K₀ ⊔ E₀ = ⊤ := by
    rw [← lift_inj, lift_sup, lift_restrict, lift_restrict, lift_top]
  have : IsCyclotomicExtension {q} ℚ E₀ := .equiv _ ℚ (Qζ q) (restrictAlgEquiv le_sup_right)
  obtain ⟨F₀, _, _, _, h₂, h₃, h₄⟩ := kw_ramification_reduction_of_sup_eq_top hq hqp
    (by rwa [finrank_restrict]) htop
  refine ⟨lift F₀, inferInstance, inferInstance, inferInstance, by simpa [finrank_lift], ?_,
    fun r hr hr' ↦ ?_, ?_⟩
  · exact Algebra.IsUnramifiedIn.of_algEquiv
      (RingOfIntegers.mapIntAlgEquiv (liftAlgEquiv F₀).toRingEquiv) h₂
  · exact Algebra.IsUnramifiedIn.of_algEquiv
      (RingOfIntegers.mapIntAlgEquiv (liftAlgEquiv F₀).toRingEquiv) <|
      h₃ r hr <| Algebra.IsUnramifiedIn.of_algEquiv
      (RingOfIntegers.mapIntAlgEquiv (restrictAlgEquiv le_sup_left).toRingEquiv) hr'
  · have := congr_arg lift <| htop.trans h₄.symm
    rwa [lift_sup, lift_sup, lift_restrict, lift_restrict] at this

/-- Iterating the ramification reduction over the finitely many primes `q ≠ p` ramified in `K`,
one obtains a cyclic `F/ℚ` of `p`-power degree, unramified outside `p`, with
`K ⊔ Qζ n = F ⊔ Qζ n` for some `n ≠ 0` (so `K` is cyclotomic iff `F` is). -/
lemma kw_reduce_to_unramified_outside_p {K : IntermediateField ℚ A} [NumberField K] [IsGalois ℚ K]
    [IsCyclic Gal(K/ℚ)] (hK : ∃ k, finrank ℚ K = p ^ k) :
    ∃ (F : IntermediateField ℚ A) (_ : NumberField F) (_ : IsGalois ℚ F) (_ : IsCyclic Gal(F/ℚ)),
      (∃ k, finrank ℚ F = p ^ k) ∧
      (∀ q : ℕ, q.Prime → q ≠ p → Algebra.IsUnramifiedIn (𝓞 F) (span {(q : ℤ)})) ∧
      ∃ n, n ≠ 0 ∧ K ⊔ Qζ n = F ⊔ Qζ n := by
  have hfin (E : IntermediateField ℚ A) [NumberField E] :
      {q : ℕ | q.Prime ∧ q ≠ p ∧ ¬ Algebra.IsUnramifiedIn (𝓞 E) (span {(q : ℤ)})}.Finite := by
    refine (Nat.primeFactors (discr E).natAbs).finite_toSet.subset fun q ⟨hq, hqp, hram⟩ ↦ ?_
    rwa [SetLike.mem_coe, Nat.mem_primeFactors_of_ne_zero, and_iff_right hq,
      ← Int.natCast_dvd, ← not_not (a := (q : ℤ) ∣ discr E),
      not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) (Nat.prime_iff_prime_int.mp hq)]
    simpa using discr_ne_zero _
  induction h : {q | q.Prime ∧ q ≠ p ∧ ¬ Algebra.IsUnramifiedIn (𝓞 K) (span {(q : ℤ)})}.ncard
      using Nat.strong_induction_on generalizing K with
  | _ N h_ind =>
    obtain hS | ⟨r, hr, hrp, hrram⟩ := Set.eq_empty_or_nonempty
      {q : ℕ | q.Prime ∧ q ≠ p ∧ ¬ Algebra.IsUnramifiedIn (𝓞 K) (span {(q : ℤ)})}
    · refine ⟨K, inferInstance, inferInstance, inferInstance, hK,
          fun q hq hqp ↦ ?_, 1, one_ne_zero, rfl⟩
      contrapose! hS
      exact ⟨q, hq, hqp, hS⟩
    · obtain ⟨E, _, _, _, hE, hEr, hEram, hKE⟩ := kw_ramification_reduction Qζ hr hrp hK
      have hlt : {q | q.Prime ∧ q ≠ p ∧
          ¬ Algebra.IsUnramifiedIn (𝓞 E) (span {(q : ℤ)})}.ncard < N :=
        h ▸ Set.ncard_lt_ncard ⟨by grind, by aesop⟩ (hfin K)
      obtain ⟨F, _, _, _, hF, hFram, n, hn, hEF⟩ := h_ind _ hlt hE rfl
      refine ⟨F, ‹_›, ‹_›, ‹_›, hF, hFram, r.lcm n, Nat.lcm_ne_zero hr.ne_zero hn, ?_⟩
      rw [cyclotomic_lcm Qζ hr.ne_zero hn, ← sup_assoc, hKE, sup_assoc, sup_comm (Qζ r),
        ← sup_assoc, hEF, sup_assoc]

/-- Every totally real abelian extension of `ℚ` of degree `2 ^ m` unramified outside `2` is
cyclotomic: it is contained in `ℚ(ζ_{2 ^ (m + 2)})`. -/
theorem prop_kw_2_power' {m : ℕ} {K : IntermediateField ℚ A} [NumberField K] [IsAbelianGalois ℚ K]
    [IsTotallyReal K] (hK : finrank ℚ K = 2 ^ m) (hKram : UnramifiedOutside K 2) :
    K ≤ Qζ (2 ^ (m + 2)) := by
  let C := Qζ (2 ^ (m + 2))
  have : IsCMField C := Rat.isCMField C (S := {(2 ^ (m + 2) :)}) ⟨_, rfl, by grind⟩
  obtain ⟨F, _, _, _, hFC, hdeg⟩ := exists_maximalReal C
  have hF : finrank ℚ F = 2 ^ m := by
    rw [Rat.finrank (2 ^ (m + 2)), Nat.totient_prime_pow Nat.prime_two (by norm_num),
      Nat.add_one_sub_one, Nat.add_one_sub_one, mul_one, pow_succ, mul_comm] at hdeg
    exact (Nat.eq_of_mul_eq_mul_left zero_lt_two hdeg).symm
  have hFram : UnramifiedOutside F 2 := by
    let : Algebra F C := (inclusion hFC).toRingHom.toAlgebra
    exact UnramifiedOutside.tower_bot 2 (UnramifiedOutside.of_isCyclotomicExtension 2 (m + 2) C)
  suffices K = F by
    rw [this]
    exact hFC
  have : IsTotallyReal ↑(K ⊔ F) := by
    let M := K ⊔ F
    let K' := K.restrict (show K ≤ M from le_sup_left)
    let F' := F.restrict (show F ≤ M from le_sup_right)
    have : IsTotallyReal K' := .ofRingEquiv
      (restrictAlgEquiv (show K ≤ M from le_sup_left)).toRingEquiv
    have : IsTotallyReal F' := .ofRingEquiv
      (restrictAlgEquiv (show F ≤ M from le_sup_right)).toRingEquiv
    have htop : K' ⊔ F' = ⊤ := by
      rw [← lift_inj, lift_sup, lift_restrict, lift_restrict, lift_top]
    have hreal : IsTotallyReal ↑(K' ⊔ F') := by
      change IsTotallyReal ↑(K' ⊔ F').toSubfield
      rw [sup_toSubfield]
      exact isTotallyReal_sup
    exact (htop ▸ hreal).ofRingEquiv (topEquiv (F := ℚ) (E := ↥M)).toRingEquiv
  exact kw_eq_of_unique_prime_subfield hK hF hKram hFram
    fun F₁ F₂ _ _ _ _ hF₁ hF₂ hrF₁ hrF₂ hF₁ram hF₂ram ↦ by
      have : IsTotallyReal F₁ := by
        let : Algebra F₁ ↑(K ⊔ F) := (inclusion hF₁).toRingHom.toAlgebra
        exact IsTotallyReal.of_algebra F₁ ↑(K ⊔ F)
      have : IsTotallyReal F₂ := by
        let : Algebra F₂ ↑(K ⊔ F) := (inclusion hF₂).toRingHom.toAlgebra
        exact IsTotallyReal.of_algebra F₂ ↑(K ⊔ F)
      exact prop_kw_2_quadratic_real_unique hrF₁ hrF₂ hF₁ram hF₂ram

/-- Every abelian extension of `ℚ` of degree `2 ^ m` unramified outside `2` is cyclotomic: it is
contained in `ℚ(ζ_{2 ^ (m + 2)})`. -/
theorem prop_kw_2_power {m : ℕ} {K : IntermediateField ℚ A} [NumberField K] [IsAbelianGalois ℚ K]
    (hK : finrank ℚ K = 2 ^ m) (hKram : UnramifiedOutside K 2) :
    K ≤ Qζ (2 ^ (m + 2)) := by
  by_cases hreal : IsTotallyReal K
  · exact prop_kw_2_power' Qζ hK hKram
  have : IsTotallyComplex (Qζ 4) := Rat.isTotallyComplex _ (by norm_num : 2 < 4)
  let F := K ⊔ (Qζ 4)
  suffices F ≤ Qζ (2 ^ (m + 2)) from le_trans le_sup_left this
  have : IsTotallyComplex F := by
    let : Algebra (Qζ 4) F := (inclusion le_sup_right).toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra (Qζ 4) F
  obtain ⟨F', _, hF'₀, _, hF'₁, hF'₂⟩ := exists_maximalReal F
  suffices F' ≤ Qζ (2 ^ (m + 2)) by
    have hFF' : F' ⊔ Qζ 4 = F := by
      have : Nat.Prime (relfinrank F' F) := by
        have := finrank_bot_mul_relfinrank hF'₁
        rw [hF'₂, mul_comm, mul_left_inj' finrank_pos.ne'] at this
        exact this ▸ Nat.prime_two
      refine (eq_or_eq_of_relfinrank_prime (M := F' ⊔ Qζ 4) le_sup_left
          (sup_le hF'₁ le_sup_right) this).resolve_left fun h ↦ ?_
      let : Algebra (Qζ 4) ↑(F' ⊔ Qζ 4) := (inclusion le_sup_right).toRingHom.toAlgebra
      have : IsTotallyComplex (Qζ 4) := Rat.isTotallyComplex _ (by norm_num : 2 < 4)
      have : IsTotallyComplex F' := h ▸ isTotallyComplex_of_algebra (Qζ 4) _
      obtain ⟨w⟩ : Nonempty (InfinitePlace F') := inferInstance
      exact InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)
        (IsTotallyReal.isReal w)
    rw [← hFF', sup_le_iff]
    refine ⟨this, isCyclotomicExtension_le_of_dvd ℚ A 4 (2 ^ (m + 2)) _ _ (by lia)⟩
  obtain ⟨k, hk₁, hk₂⟩ : ∃ k ≤ m, finrank ℚ F' = 2 ^ k := by
    have : finrank ℚ F ∣ 2 ^ (m + 1) := by
      calc
        _ ∣ finrank ℚ K * finrank ℚ (Qζ 4) := finrank_sup_dvd_mul_of_isGalois K (Qζ 4)
        _ = 2 ^ m * Nat.totient (2 ^ 2) := by rw [hK, Rat.finrank 4 (Qζ 4), show 4 = 2 ^ 2 by rfl]
        _ = 2 ^ (m + 1) := by
          rw [Nat.totient_prime_pow Nat.prime_two zero_lt_two]
          ring
    rw [hF'₂, pow_succ', Nat.mul_dvd_mul_iff_left zero_lt_two] at this
    exact (Nat.dvd_prime_pow Nat.prime_two).mp <| this
  have : Qζ (2 ^ (k + 2)) ≤ Qζ (2 ^ (m + 2)) := by
    refine isCyclotomicExtension_le_of_dvd ℚ _ (2 ^ (k + 2)) (2 ^ (m + 2)) _ _ ?_
    exact (Nat.pow_dvd_pow_iff_le_right one_lt_two).mpr (by lia)
  refine le_trans (prop_kw_2_power' (K := F') Qζ hk₂ ?_) this
  let : Algebra F' F := (inclusion hF'₁).toRingHom.toAlgebra
  exact UnramifiedOutside.tower_bot 2 (L := F) <|
    unramifiedOutside_sup _ _ _ hKram <| UnramifiedOutside.of_isCyclotomicExtension 2 2 _

/-- Every cyclic extension of `ℚ` of degree `2 ^ m` is contained in a cyclotomic field `ℚ(ζ_n)`
for some nonzero `n`. -/
theorem kw_cyclic_two_pow_le_cyclotomic {K : IntermediateField ℚ A} [NumberField K] [IsGalois ℚ K]
    [IsCyclic Gal(K/ℚ)] {m : ℕ} (hK : finrank ℚ K = 2 ^ m) :
    ∃ n, n ≠ 0 ∧ K ≤ Qζ n := by
  obtain ⟨F, _, _, _, ⟨k, hF⟩, hFram, n, hn, hKF⟩ := kw_reduce_to_unramified_outside_p Qζ ⟨m, hK⟩
  have : IsAbelianGalois ℚ F := .of_isCyclic ℚ F
  refine ⟨Nat.lcm (2 ^ (k + 2)) n, Nat.lcm_ne_zero (NeZero.ne _) hn, ?_⟩
  calc
    K ≤ K ⊔ Qζ n := le_sup_left
    _ = F ⊔ Qζ n := hKF
    _ ≤ Qζ (2 ^ (k + 2)) ⊔ Qζ n := sup_le_sup_right (prop_kw_2_power Qζ hF hFram) _
    _ = Qζ (Nat.lcm (2 ^ (k + 2)) n) := (cyclotomic_lcm Qζ (NeZero.ne _) hn).symm

end CyclotomicFamily

end Subfields
