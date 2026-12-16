-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0083
public import DZ436.P0093
public import DZ436.P0096
public import DZ436.P0072
public import DZ436.P0058
public import Mathlib.FieldTheory.Normal.Closure
public import DZ436.P0105
public import DZ436.P0112
public import DZ436.P0053
public import DZ436.P0116
public import ClassFieldTheory.AlgebraicNumberTheory.Ramification.FiniteRamifiedPrimes
public import DZ436.P0060

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.CyclicPrimeSubextension
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The prime-degree subextension of a cyclic prime-power extension

This file constructs a prime-degree intermediate field.
For a nontrivial cyclic Galois extension whose group has order
`p ^ exponent`, the index-`p` subgroup constructed in
`SplittingGroupTheory` is sent through the finite Galois
correspondence.  Its fixed field is an actual cyclic Galois extension
of the base of degree `p`.

The finite-place decomposition group in that subextension is obtained
by restricting the decomposition group of `L / K`.  Thus complete
splitting descends to the prime-degree subextension, and nonsplitting
there ascends to `L`.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification

section ValuationRestriction

variable {F E : Type}
    [Field F] [Field E] [Algebra F E]

/-- Restrict an actual extension of an absolute value to an
intermediate field. -/
def restrictAbsoluteValueExtensionToIntermediate
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E) :
    AbsoluteValueExtension vF M where
  val :=
    w.1.comp (f := M.val.toRingHom)
      M.val.injective
  property x := by
    change w.1 (algebraMap F E x) = vF x
    exact w.2 x

@[simp]
theorem restrictAbsoluteValueExtensionToIntermediate_apply
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E)
    (x : M) :
    (restrictAbsoluteValueExtensionToIntermediate
      vF w M).1 x = w.1 x :=
  rfl

/-- Regard the original extension as an extension of its restriction
to an intermediate field. -/
def absoluteValueExtensionOverIntermediate
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E) :
    AbsoluteValueExtension
      (restrictAbsoluteValueExtensionToIntermediate
        vF w M).1 E where
  val := w.1
  property _ := rfl

/-- Restriction of an extension of a nontrivial absolute value remains
nontrivial. -/
theorem restrictAbsoluteValueExtensionToIntermediate_isNontrivial
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w : AbsoluteValueExtension vF E)
    (M : IntermediateField F E) :
    (restrictAbsoluteValueExtensionToIntermediate
      vF w M).1.IsNontrivial := by
  rcases hvF with ⟨a, ha, hva⟩
  refine
    ⟨algebraMap F M a,
      (map_ne_zero (algebraMap F M)).2 ha, ?_⟩
  simpa only
    [(restrictAbsoluteValueExtensionToIntermediate
      vF w M).2 a] using hva

/-- For a normal subextension represented by a field type, its
decomposition group is the restriction image of the decomposition
group upstairs.

The reverse inclusion uses valuation-extension counting over the subextension: a
lift of a valuation-preserving automorphism is corrected by an
automorphism fixing that field. -/
theorem absoluteValueDecompositionGroup_map_restrictNormalHom
    {M : Type*}
    [Field M] [Algebra F M] [Algebra M E]
    [IsScalarTower F M E]
    [IsGalois F E]
    [Normal F M]
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w : AbsoluteValueExtension vF E) :
    (absoluteValueDecompositionGroup F w.1).map
        (AlgEquiv.restrictNormalHom
          (F := F) (K₁ := E) M) =
      absoluteValueDecompositionGroup F
        (w.1.comp (f := algebraMap M E)
          (algebraMap M E).injective) := by
  let : IsGalois M E :=
    IsGalois.tower_top_of_isGalois F M E
  let vM : AbsoluteValueExtension vF M :=
    { val :=
        w.1.comp (f := algebraMap M E)
          (algebraMap M E).injective
      property := by
        intro x
        change
          w.1 (algebraMap M E (algebraMap F M x)) =
            vF x
        rw [← IsScalarTower.algebraMap_apply F M E]
        exact w.2 x }
  let q :=
    AlgEquiv.restrictNormalHom
      (F := F) (K₁ := E) M
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    change
      ∀ x : E,
        w.1 (σ x) < 1 ↔ w.1 x < 1
      at hσ
    change
      ∀ x : M,
        vM.1 ((q σ) x) < 1 ↔
          vM.1 x < 1
    intro x
    have hleft :
        vM.1 ((q σ) x) =
          w.1 (σ (algebraMap M E x)) := by
      change
        w.1 (algebraMap M E ((q σ) x)) =
          w.1 (σ (algebraMap M E x))
      exact congrArg w.1
        (AlgEquiv.restrictNormal_commutes
          σ M x)
    have hright :
        vM.1 x = w.1 (algebraMap M E x) :=
      rfl
    rw [hleft, hright]
    exact hσ (algebraMap M E x)
  · intro hτ
    obtain ⟨σ : E ≃ₐ[F] E, hσ⟩ :=
      (AlgEquiv.restrictNormalHom_surjective
        (F := F) (K₁ := M) (E := E)) τ
    have hτext :
        absoluteValueExtensionConjugate
            vF vM τ = vM :=
      (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
        vF hvF vM τ).mp hτ
    let wSigma :
        AbsoluteValueExtension vM.1 E :=
      { val :=
          absoluteValueConjugate w.1 σ
        property := by
          intro x
          calc
            w.1 (σ (algebraMap M E x)) =
                vM.1 ((q σ) x) := by
              change
                w.1 (σ (algebraMap M E x)) =
                  w.1 (algebraMap M E ((q σ) x))
              exact congrArg w.1
                (AlgEquiv.restrictNormal_commutes
                  σ M x).symm
            _ = vM.1 (τ x) := by
              rw [hσ]
            _ = vM.1 x := by
              have hx :=
                congrArg
                  (fun e :
                    AbsoluteValueExtension vF M =>
                      e.1 x)
                  hτext
              exact hx }
    let wOverM : AbsoluteValueExtension vM.1 E :=
      { val := w.1
        property := by
          intro x
          rfl }
    let hvM : vM.1.IsNontrivial := by
      rcases hvF with ⟨a, ha, hva⟩
      refine
        ⟨algebraMap F M a,
          (map_ne_zero (algebraMap F M)).2 ha, ?_⟩
      simpa only [vM.2 a] using hva
    obtain ⟨ηM, hηM⟩ :=
      absoluteValueConjugacy vM.1 hvM
        wOverM wSigma
    let η : E ≃ₐ[F] E :=
      ηM.restrictScalars F
    have hqη : q η = 1 := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap M E).injective
      calc
        algebraMap M E ((q η) x) =
            η (algebraMap M E x) :=
          AlgEquiv.restrictNormal_commutes
            η M x
        _ = algebraMap M E x :=
          ηM.commutes x
    let δ : E ≃ₐ[F] E :=
      σ * η⁻¹
    have hδ :
        δ ∈ absoluteValueDecompositionGroup F w.1 := by
      change
        ∀ x : E,
          w.1 (δ x) < 1 ↔
            w.1 x < 1
      intro x
      have hx :=
        congrArg
          (fun e : AbsoluteValueExtension vM.1 E =>
            e.1 (ηM⁻¹ x))
          hηM
      change
        w.1 (σ (ηM⁻¹ x)) =
          w.1 (ηM (ηM⁻¹ x))
        at hx
      have hvalue :
          w.1 (δ x) = w.1 x := by
        simpa [δ, η] using hx
      rw [hvalue]
    refine ⟨δ, hδ, ?_⟩
    change q δ = τ
    rw [show δ = σ * η⁻¹ from rfl,
      map_mul, map_inv, hqη, inv_one,
      mul_one, hσ]

end ValuationRestriction

section DecompositionGroupChoice

variable {F L : Type*}
    [Field F] [Field L] [Algebra F L]

/-- Decomposition groups depend only on the valuation class. -/
theorem absoluteValueDecompositionGroup_eq_of_absoluteValue_isEquiv
    (w w' : AbsoluteValue L ℝ)
    (hww' : w.IsEquiv w') :
    absoluteValueDecompositionGroup F w =
      absoluteValueDecompositionGroup F w' := by
  have hlt : ∀ x : L, w x < 1 ↔ w' x < 1 :=
    AbsoluteValue.isEquiv_iff_lt_one_iff.mp hww'
  ext σ
  simp only [mem_absoluteValueDecompositionGroup_iff]
  constructor
  · intro hσ x
    exact
      (hlt (σ x)).symm.trans
        ((hσ x).trans (hlt x))
  · intro hσ x
    exact
      (hlt (σ x)).trans
        ((hσ x).trans (hlt x).symm)

/-- In an abelian Galois extension, conjugating an exact extension does
not change its decomposition subgroup. -/
theorem absoluteValueDecompositionGroup_conjugate_eq_of_isMulCommutative
    [IsMulCommutative (L ≃ₐ[F] L)]
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF L)
    (ρ : L ≃ₐ[F] L) :
    absoluteValueDecompositionGroup F
        (absoluteValueExtensionConjugate
          vF w ρ).1 =
      absoluteValueDecompositionGroup F w.1 := by
  ext τ
  change
    (∀ x : L,
      w.1 (ρ (τ x)) < 1 ↔ w.1 (ρ x) < 1) ↔
      ∀ x : L, w.1 (τ x) < 1 ↔ w.1 x < 1
  constructor
  · intro hτ x
    have hx := hτ (ρ⁻¹ x)
    have hleft :
        ρ (τ (ρ⁻¹ x)) = τ x := by
      calc
        ρ (τ (ρ⁻¹ x)) =
            τ (ρ (ρ⁻¹ x)) := by
          change
            (ρ * τ) (ρ⁻¹ x) =
              (τ * ρ) (ρ⁻¹ x)
          rw [mul_comm]
        _ = τ x := by simp
    have hright : ρ (ρ⁻¹ x) = x := by simp
    rwa [hleft, hright] at hx
  · intro hτ x
    have hx := hτ (ρ x)
    have hcomm :
        ρ (τ x) = τ (ρ x) := by
      change (ρ * τ) x = (τ * ρ) x
      rw [mul_comm]
    rwa [hcomm]

/-- In an abelian Galois extension the decomposition subgroup is
independent of the exact extension above the base place. -/
theorem absoluteValueDecompositionGroup_eq_of_exactExtensions_of_isMulCommutative
    [IsGalois F L]
    [IsMulCommutative (L ≃ₐ[F] L)]
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w w' : AbsoluteValueExtension vF L) :
    absoluteValueDecompositionGroup F w.1 =
      absoluteValueDecompositionGroup F w'.1 := by
  obtain ⟨ρ, hρ⟩ :=
    absoluteValueConjugacy vF hvF w w'
  rw [hρ,
    absoluteValueDecompositionGroup_conjugate_eq_of_isMulCommutative
      (F := F) vF w ρ]

end DecompositionGroupChoice

section ValuationRestriction

variable {F E : Type}
    [Field F] [Field E] [Algebra F E]

/-- Triviality of a decomposition group is preserved when the chosen
extension is conjugated. -/
theorem absoluteValueDecompositionGroup_conjugate_eq_bot
    (vF : AbsoluteValue F ℝ)
    (w : AbsoluteValueExtension vF E)
    (ρ : E ≃ₐ[F] E)
    (hbot :
      absoluteValueDecompositionGroup F w.1 = ⊥) :
    absoluteValueDecompositionGroup F
        (absoluteValueExtensionConjugate
          vF w ρ).1 = ⊥ := by
  apply le_bot_iff.mp
  intro τ hτ
  rw [Subgroup.mem_bot]
  change
    ∀ x : E,
      w.1 (ρ (τ x)) < 1 ↔
        w.1 (ρ x) < 1
    at hτ
  let δ : E ≃ₐ[F] E :=
    ρ * τ * ρ⁻¹
  have hδ :
      δ ∈ absoluteValueDecompositionGroup F w.1 := by
    change
      ∀ x : E,
        w.1 (δ x) < 1 ↔
          w.1 x < 1
    intro x
    simpa [δ] using hτ (ρ⁻¹ x)
  have hδOne : δ = 1 :=
    Subgroup.mem_bot.mp (hbot ▸ hδ)
  have hconj :=
    congrArg (fun z : E ≃ₐ[F] E =>
      ρ⁻¹ * z * ρ) hδOne
  simpa [δ, mul_assoc] using hconj

/-- For a Galois extension, triviality of the decomposition group is
independent of the chosen extension of the base absolute value. -/
theorem absoluteValueDecompositionGroup_eq_bot_independent_extension
    [IsGalois F E]
    (vF : AbsoluteValue F ℝ)
    (hvF : vF.IsNontrivial)
    (w w' : AbsoluteValueExtension vF E)
    (hbot :
      absoluteValueDecompositionGroup F w.1 = ⊥) :
    absoluteValueDecompositionGroup F w'.1 = ⊥ := by
  obtain ⟨ρ, hρ⟩ :=
    absoluteValueConjugacy vF hvF w w'
  rw [hρ]
  exact
    absoluteValueDecompositionGroup_conjugate_eq_bot
      vF w ρ hbot

end ValuationRestriction

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)]

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- A cyclic group of nonzero prime-power order has an actual normal
subgroup of index `p`. -/
theorem exists_index_prime_normal_subgroup
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    ∃ P : Subgroup (L ≃ₐ[K] L),
      P.index = p ∧
      P.Normal ∧
      Nat.card ((L ≃ₐ[K] L) ⧸ P) = p := by
  have hgroupCard :
      1 < Nat.card (L ≃ₐ[K] L) := by
    rw [hcard]
    exact
      one_lt_pow₀ hp.one_lt hexponent.ne'
  let : Nontrivial (L ≃ₐ[K] L) :=
    Finite.one_lt_card_iff_nontrivial.mp
      hgroupCard
  obtain
      ⟨P, _hbot, hPindex, hPnormal,
        hPquotient⟩ :=
    cyclic_exists_normal_index_prime_supergroup
      hp hexponent hcard
      (⊥ : Subgroup (L ≃ₐ[K] L))
      bot_ne_top
  exact
    ⟨P, hPindex, hPnormal, hPquotient⟩

/-- The chosen index-`p` subgroup of the global cyclic Galois group. -/
noncomputable def cyclicPrimeIndexSubgroup
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    Subgroup (L ≃ₐ[K] L) :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose

omit [NumberField K] [NumberField L] [IsGalois K L] in
theorem cyclicPrimeIndexSubgroup_index
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    (cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard).index = p :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose_spec.1

omit [NumberField K] [NumberField L] [IsGalois K L] in
theorem cyclicPrimeIndexSubgroup_normal
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    (cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard).Normal :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose_spec.2.1

omit [NumberField K] [NumberField L] [IsGalois K L] in
theorem cyclicPrimeIndexSubgroup_quotient_card
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    Nat.card
        ((L ≃ₐ[K] L) ⧸
          cyclicPrimeIndexSubgroup
            (K := K) (L := L)
            hp hexponent hcard) =
      p :=
  (exists_index_prime_normal_subgroup
    (K := K) (L := L)
    hp hexponent hcard).choose_spec.2.2

/-- The actual degree-`p` intermediate field in the cyclic prime-power reduction. -/
noncomputable def cyclicPrimeSubextension
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    IntermediateField K L :=
  IntermediateField.fixedField
    (cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard)

omit [NumberField K] [NumberField L] in
/-- The constructed intermediate extension is Galois over `K`. -/
noncomputable instance cyclicPrimeSubextension_isGalois
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    IsGalois K
      (cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard) := by
  unfold cyclicPrimeSubextension
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  infer_instance

omit [NumberField K] [NumberField L] in
/-- The constructed intermediate extension has degree exactly `p`. -/
theorem cyclicPrimeSubextension_finrank
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    Module.finrank K
        (cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) =
      p := by
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  calc
    Module.finrank K M =
        Nat.card (M ≃ₐ[K] M) :=
      (IsGalois.card_aut_eq_finrank K M).symm
    _ = Nat.card ((L ≃ₐ[K] L) ⧸ P) :=
      Nat.card_congr
        (IsGalois.normalAutEquivQuotient P).symm.toEquiv
    _ = p :=
      cyclicPrimeIndexSubgroup_quotient_card
        (K := K) (L := L)
        hp hexponent hcard

omit [NumberField K] [NumberField L] in
/-- The Galois group of the constructed degree-`p` extension is
cyclic. -/
theorem cyclicPrimeSubextension_isCyclic
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent) :
    IsCyclic
      (cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard ≃ₐ[K]
        cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) := by
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  have hquotient :
      IsCyclic ((L ≃ₐ[K] L) ⧸ P) :=
    isCyclic_of_surjective
      (QuotientGroup.mk' P)
      (QuotientGroup.mk'_surjective P)
  exact
    (IsGalois.normalAutEquivQuotient P).isCyclic.mp
      hquotient

/-- The decomposition subgroup in the constructed subextension,
obtained by restricting the decomposition subgroup in `L / K`. -/
noncomputable def cyclicPrimeSubextensionDecompositionGroup
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup
      (cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard ≃ₐ[K]
        cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) := by
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  letI : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  exact
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).map
        (AlgEquiv.restrictNormalHom M)

omit [NumberField L] in
/-- The restricted decomposition group agrees with the quotient
decomposition group transported by the fixed-field Galois
correspondence. -/
theorem cyclicPrimeSubextensionDecompositionGroup_eq_quotient_image
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K)) :
    cyclicPrimeSubextensionDecompositionGroup
        (K := K) (L := L)
        hp hexponent hcard v =
      (finitePlaceDecompositionGroupInQuotient
        (K := K) (L := L) v
        (cyclicPrimeIndexSubgroup
          (K := K) (L := L)
          hp hexponent hcard)).map
        (IsGalois.normalAutEquivQuotient
          (cyclicPrimeIndexSubgroup
            (K := K) (L := L)
            hp hexponent hcard)).toMonoidHom := by
  let P :=
    cyclicPrimeIndexSubgroup
      (K := K) (L := L)
      hp hexponent hcard
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : P.Normal :=
    cyclicPrimeIndexSubgroup_normal
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  change
    (finitePlaceDecompositionGroup
      (K := K) (L := L) v).map
        (AlgEquiv.restrictNormalHom M) =
      ((finitePlaceDecompositionGroup
        (K := K) (L := L) v).map
          (QuotientGroup.mk' P)).map
        (IsGalois.normalAutEquivQuotient P).toMonoidHom
  rw [Subgroup.map_map]
  congr 1

omit [NumberField L] in
/-- Complete splitting in `L` implies complete splitting in the
constructed prime-degree subextension. -/
theorem finitePlaceSplitsCompletely_in_cyclicPrimeSubextension
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    cyclicPrimeSubextensionDecompositionGroup
        (K := K) (L := L)
        hp hexponent hcard v = ⊥ := by
  unfold
    cyclicPrimeSubextensionDecompositionGroup
  rw [show
      finitePlaceDecompositionGroup
          (K := K) (L := L) v = ⊥
      from hsplit]
  exact Subgroup.map_bot _

omit [NumberField L] in
/-- Complete splitting in `L` implies complete splitting, in the
standard chosen-extension sense, in the actual fixed intermediate
field. -/
theorem finitePlaceSplitsCompletely_in_cyclicPrimeSubextension_actual
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L) v) :
    FinitePlaceSplitsCompletely
      (K := K)
      (L := cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard) v := by
  let M :=
    cyclicPrimeSubextension
      (K := K) (L := L)
      hp hexponent hcard
  let : IsGalois K M :=
    cyclicPrimeSubextension_isGalois
      (K := K) (L := L)
      hp hexponent hcard
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let w :=
    chosenFinitePlaceExtension (L := L) v
  let wM :=
    restrictAbsoluteValueExtensionToIntermediate
      vK w M
  have hwBot :
      absoluteValueDecompositionGroup K w.1 = ⊥ :=
    hsplit
  have hwMbot :
      absoluteValueDecompositionGroup K wM.1 = ⊥ := by
    change
      absoluteValueDecompositionGroup K
        (w.1.comp (f := algebraMap M L)
          (algebraMap M L).injective) = ⊥
    rw [← absoluteValueDecompositionGroup_map_restrictNormalHom
      (M := M) vK hvK w]
    rw [hwBot]
    exact Subgroup.map_bot _
  change
    absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension
        (L := M) v).1 = ⊥
  exact
    absoluteValueDecompositionGroup_eq_bot_independent_extension
      vK hvK wM
      (chosenFinitePlaceExtension (L := M) v)
      hwMbot

omit [NumberField L] in
/-- Contrapositive in the standard chosen-extension sense: a place
nonsplit in the constructed degree-`p` field is nonsplit in `L`. -/
theorem finitePlace_not_splitsCompletely_of_not_in_cyclicPrimeSubextension_actual
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hnonsplit :
      ¬ FinitePlaceSplitsCompletely
        (K := K)
        (L := cyclicPrimeSubextension
          (K := K) (L := L)
          hp hexponent hcard) v) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  intro hsplit
  exact
    hnonsplit
      (finitePlaceSplitsCompletely_in_cyclicPrimeSubextension_actual
        (K := K) (L := L)
        hp hexponent hcard v hsplit)

omit [NumberField L] in
/-- Contrapositive form: a finite place nonsplit in the prime-degree
subextension is already nonsplit in `L`. -/
theorem finitePlace_not_splitsCompletely_of_not_in_cyclicPrimeSubextension
    {p exponent : ℕ}
    (hp : p.Prime)
    (hexponent : 0 < exponent)
    (hcard :
      Nat.card (L ≃ₐ[K] L) =
        p ^ exponent)
    (v : HeightOneSpectrum (𝓞 K))
    (hnonsplit :
      cyclicPrimeSubextensionDecompositionGroup
          (K := K) (L := L)
          hp hexponent hcard v ≠ ⊥) :
    ¬ FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  intro hsplit
  exact
    hnonsplit
      (finitePlaceSplitsCompletely_in_cyclicPrimeSubextension
        (K := K) (L := L)
        hp hexponent hcard v hsplit)

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.FinitePlaceIdeal
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite-place splitting through prime ideals

For a finite Galois extension of number fields, an exact extension of a
normalized finite absolute value and its centre prime ideal have the same
decomposition group.  This file makes that comparison independent of the
chosen extension and records the finiteness of the fibres of contraction.
These are the place-theoretic ingredients used in the cyclic prime-power and
normal-closure splitting reductions.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The decomposition group of an exact finite-place extension is the
stabilizer of its centre prime. -/
theorem absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    letI := finitePlaceMulAction K L
    absoluteValueDecompositionGroup K w.1 =
      MulAction.stabilizer (L ≃ₐ[K] L)
        (finitePlaceExtensionCentre (K := K) (L := L) v w) := by
  let := finitePlaceMulAction K L
  ext σ
  rw [mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      (HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v) w σ]
  simp only [MulAction.mem_stabilizer_iff]
  change
    absoluteValueExtensionConjugate
        (HeightOneSpectrum.adicAbv K v) w σ = w ↔
      finitePlaceEquiv K L σ
          (finitePlaceExtensionCentre (K := K) (L := L) v w) =
        finitePlaceExtensionCentre (K := K) (L := L) v w
  constructor
  · intro h
    have hc := congrArg
      (finitePlaceExtensionCentre (K := K) (L := L) v) h
    rw [finitePlaceExtensionCentre_conjugate] at hc
    calc
      finitePlaceEquiv K L σ
          (finitePlaceExtensionCentre (K := K) (L := L) v w) =
          finitePlaceEquiv K L σ
            (finitePlaceEquiv K L σ⁻¹
              (finitePlaceExtensionCentre (K := K) (L := L) v w)) :=
        congrArg (finitePlaceEquiv K L σ) hc.symm
      _ = finitePlaceExtensionCentre (K := K) (L := L) v w := by
        rw [← finitePlaceEquiv_mul]
        simp
  · intro h
    apply finitePlaceExtensionCentre_injective
      (K := K) (L := L) v
    rw [finitePlaceExtensionCentre_conjugate]
    calc
      finitePlaceEquiv K L σ⁻¹
          (finitePlaceExtensionCentre (K := K) (L := L) v w) =
          finitePlaceEquiv K L σ⁻¹
            (finitePlaceEquiv K L σ
              (finitePlaceExtensionCentre (K := K) (L := L) v w)) :=
        congrArg (finitePlaceEquiv K L σ⁻¹) h.symm
      _ = finitePlaceExtensionCentre (K := K) (L := L) v w := by
        rw [← finitePlaceEquiv_mul]
        simp

omit [FiniteDimensional K L] in
/-- Complete splitting can be tested at the centre of any exact extension
of the normalized absolute value. -/
theorem finitePlaceSplitsCompletely_iff_centre_stabilizer_eq_bot
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) L) :
    FinitePlaceSplitsCompletely (K := K) (L := L) v ↔
      letI := finitePlaceMulAction K L
      MulAction.stabilizer (L ≃ₐ[K] L)
        (finitePlaceExtensionCentre (K := K) (L := L) v w) = ⊥ := by
  let := finitePlaceMulAction K L
  unfold FinitePlaceSplitsCompletely finitePlaceDecompositionGroup
  constructor
  · intro h
    have hw :
        absoluteValueDecompositionGroup K w.1 = ⊥ :=
      absoluteValueDecompositionGroup_eq_bot_independent_extension
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v)
        (chosenFinitePlaceExtension (L := L) v) w h
    rwa [absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
      (K := K) (L := L) v w] at hw
  · intro h
    have hw :
        absoluteValueDecompositionGroup K w.1 = ⊥ := by
      rwa [absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
        (K := K) (L := L) v w]
    exact
      absoluteValueDecompositionGroup_eq_bot_independent_extension
        (HeightOneSpectrum.adicAbv K v)
        (RayClass.adicAbv_isNontrivial v)
        w (chosenFinitePlaceExtension (L := L) v) hw

/-- Complete splitting can equivalently be tested at any finite place
above the base place. -/
theorem finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : finitePlaceBelow (K := K) W = v) :
    FinitePlaceSplitsCompletely (K := K) (L := L) v ↔
      letI := finitePlaceMulAction K L
      MulAction.stabilizer (L ≃ₐ[K] L) W = ⊥ := by
  let := finitePlaceMulAction K L
  let Wv :
      {W : HeightOneSpectrum (𝓞 L) //
        finitePlaceBelow (K := K) W = v} :=
    ⟨W, hW⟩
  let w :=
    (finitePlaceExtensionEquivAbove (K := K) (L := L) v).symm Wv
  have hw :
      finitePlaceExtensionCentre (K := K) (L := L) v w = W := by
    have happ :=
      (finitePlaceExtensionEquivAbove (K := K) (L := L) v).apply_symm_apply Wv
    exact congrArg Subtype.val happ
  rw [finitePlaceSplitsCompletely_iff_centre_stabilizer_eq_bot
    (K := K) (L := L) v w, hw]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- There are finitely many finite places of `L` above a fixed finite
place of `K`. -/
theorem finite_finitePlaceBelow_fibre
    (v : HeightOneSpectrum (𝓞 K)) :
    Set.Finite
      {W : HeightOneSpectrum (𝓞 L) |
        finitePlaceBelow (K := K) W = v} := by
  apply Set.Finite.of_finite_image
  · apply
      (Algebra.QuasiFinite.finite_primesOver
        (R := 𝓞 K) (S := 𝓞 L) v.asIdeal).subset
    rintro I ⟨W, hW, rfl⟩
    exact
      ⟨W.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hW).symm⟩⟩
  · intro W₁ _ W₂ _ h
    apply HeightOneSpectrum.ext
    exact h

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The inverse image of a finite set of base finite places under
contraction is finite. -/
theorem Set.Finite.preimage_finitePlaceBelow
    {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) :
    {W : HeightOneSpectrum (𝓞 L) |
      finitePlaceBelow (K := K) W ∈ S}.Finite := by
  show
    ((finitePlaceBelow (K := K)) ⁻¹' S).Finite
  exact hS.preimage'
    (fun v _ => finite_finitePlaceBelow_fibre
      (K := K) (L := L) v)

section IntermediateField

variable {M : Type}
    [Field M] [NumberField M]
    [Algebra K M] [Algebra M L]
    [IsScalarTower K M L]
    [IsGalois M L]

omit [NumberField K] [NumberField M] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L] [IsGalois M L] in
/-- Restricting the scalars of a Galois automorphism does not change
its action on the finite primes of the top field. -/
theorem finitePlaceEquiv_restrictAutomorphismScalars
    (σ : L ≃ₐ[M] L)
    (W : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv K L
        (RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := K) (M := M) σ) W =
      finitePlaceEquiv M L σ W := by
  apply HeightOneSpectrum.ext
  ext x
  rfl

/-- If a finite place splits completely in `L / K`, then every finite
place of an intermediate field above it splits completely in `L / M`.
The relation "above" is expressed canonically by ideal contraction,
so no comparison of differently normalized absolute values is needed. -/
theorem finitePlaceSplitsCompletely_over_intermediate_of_below
    (v' : HeightOneSpectrum (𝓞 M))
    (hsplit :
      FinitePlaceSplitsCompletely
        (K := K) (L := L)
        (finitePlaceBelow (K := K) v')) :
    FinitePlaceSplitsCompletely
      (K := M) (L := L) v' := by
  let w :=
    chosenFinitePlaceExtension (L := L) v'
  let W :=
    finitePlaceExtensionCentre
      (K := M) (L := L) v' w
  have hWM :
      finitePlaceBelow (K := M) W = v' :=
    finitePlaceBelow_finitePlaceExtensionCentre
      (K := M) (L := L) v' w
  have hWK :
      finitePlaceBelow (K := K) W =
        finitePlaceBelow (K := K) v' := by
    rw [← finitePlaceBelow_finitePlaceBelow
      (K := K) (M := M) (L := L) W, hWM]
  let := finitePlaceMulAction K L
  have hKbot :
      MulAction.stabilizer (L ≃ₐ[K] L) W = ⊥ :=
    (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := K) (L := L)
      (finitePlaceBelow (K := K) v') W hWK).mp hsplit
  let := finitePlaceMulAction M L
  apply
    (finitePlaceSplitsCompletely_iff_stabilizer_eq_bot
      (K := M) (L := L) v' W hWM).mpr
  apply le_bot_iff.mp
  intro σ hσ
  rw [Subgroup.mem_bot]
  let ρ : L ≃ₐ[K] L :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := K) (M := M) σ
  have hρ :
      ρ ∈ MulAction.stabilizer (L ≃ₐ[K] L) W := by
    simp only [MulAction.mem_stabilizer_iff] at hσ ⊢
    change finitePlaceEquiv M L σ W = W at hσ
    change finitePlaceEquiv K L ρ W = W
    unfold ρ
    rw [finitePlaceEquiv_restrictAutomorphismScalars
      (K := K) (M := M) (L := L)]
    exact hσ
  have hρOne : ρ = 1 :=
    Subgroup.mem_bot.mp (hKbot ▸ hρ)
  ext x
  have hx := DFunLike.congr_fun hρOne x
  change σ x = x
  change σ x = x at hx
  exact hx

/-- Finiteness of the nonsplitting finite places ascends from `K` to
an intermediate field `M`. -/
theorem finite_nonsplittingPlaces_over_intermediate
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletely
          (K := K) (L := L) v}.Finite) :
    {v' : HeightOneSpectrum (𝓞 M) |
      ¬ FinitePlaceSplitsCompletely
        (K := M) (L := L) v'}.Finite := by
  apply
    (Set.Finite.preimage_finitePlaceBelow
      (K := K) (L := M) hfinite).subset
  intro v' hv'
  change
    ¬ FinitePlaceSplitsCompletely
      (K := K) (L := L)
      (finitePlaceBelow (K := K) v')
  intro hsplit
  exact hv'
    (finitePlaceSplitsCompletely_over_intermediate_of_below
      (K := K) (M := M) (L := L) v' hsplit)

end IntermediateField

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitKummerPrimeSelection.FinitePlaceDecomposition
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Finite-place decomposition groups in Galois towers

This file relates relative and absolute finite-place decomposition groups and
proves cyclicity for the decomposition group at a chosen unramified place.
The results are independent of the S-unit Kummer construction.
-/

open scoped NumberField Classical IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

/-- Full relative decomposition above `q` puts every
`M`-automorphism inside the global chosen decomposition group below
`q`. -/
theorem
    restrictAutomorphismScalars_mem_finitePlaceDecompositionGroup_of_relative_eq_top
    {F M L : Type}
    [Field F] [NumberField F]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra F M] [Algebra M L] [Algebra F L]
    [IsScalarTower F M L]
    [FiniteDimensional F L]
    [FiniteDimensional M L]
    [IsGalois F L] [IsGalois M L]
    [IsMulCommutative (L ≃ₐ[F] L)]
    (p : HeightOneSpectrum (𝓞 F))
    (q : HeightOneSpectrum (𝓞 M))
    (hq :
      _root_.finitePlaceBelow (K := F) q = p)
    (hfull :
      _root_.finitePlaceDecompositionGroup
          (K := M) (L := L) q =
        ⊤)
    (tau : L ≃ₐ[M] L) :
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
          (K := F) (M := M) tau ∈
      _root_.finitePlaceDecompositionGroup
        (K := F) (L := L) p := by
  let wM :=
    _root_.chosenFinitePlaceExtension
      (L := L) q
  let W :=
    _root_.finitePlaceExtensionCentre
      (K := M) (L := L) q wM
  have hWM :
      _root_.finitePlaceBelow (K := M) W =
        q :=
    _root_.finitePlaceBelow_finitePlaceExtensionCentre
      (K := M) (L := L) q wM
  have hWF :
      _root_.finitePlaceBelow (K := F) W =
        p := by
    rw [
      ← _root_.finitePlaceBelow_finitePlaceBelow
        (K := F) (M := M) (L := L) W,
      hWM, hq]
  let Wp :
      {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := F) W = p} :=
    ⟨W, hWF⟩
  let wF :=
    (_root_.finitePlaceExtensionEquivAbove
      (K := F) (L := L) p).symm Wp
  have hwFcentre :
      _root_.finitePlaceExtensionCentre
          (K := F) (L := L) p wF =
        W := by
    have hh :=
      (_root_.finitePlaceExtensionEquivAbove
        (K := F) (L := L) p).apply_symm_apply Wp
    simpa only [wF, Wp, finitePlaceExtensionEquivAbove_coe] using
      congrArg
        (fun T :
          {W : HeightOneSpectrum (𝓞 L) //
            _root_.finitePlaceBelow (K := F) W = p} =>
          (T : HeightOneSpectrum (𝓞 L))) hh
  have hequiv : wM.1.IsEquiv wF.1 := by
    apply
      _root_.finitePlaceExtensions_isEquiv_of_centres_eq
        (F := M) (M := F) q p wM wF
    simpa [W] using hwFcentre.symm
  have hDvalue :
      HilbertRamification.absoluteValueDecompositionGroup
          F wM.1 =
        HilbertRamification.absoluteValueDecompositionGroup
          F wF.1 :=
    absoluteValueDecompositionGroup_eq_of_absoluteValue_isEquiv
      wM.1 wF.1 hequiv
  have hDchosen :
      HilbertRamification.absoluteValueDecompositionGroup
          F wF.1 =
        HilbertRamification.absoluteValueDecompositionGroup
          F
          (_root_.chosenFinitePlaceExtension
            (L := L) p).1 :=
    absoluteValueDecompositionGroup_eq_of_exactExtensions_of_isMulCommutative
      (HeightOneSpectrum.adicAbv F p)
      (RayClass.adicAbv_isNontrivial p)
      wF
      (_root_.chosenFinitePlaceExtension
        (L := L) p)
  have htauM :
      tau ∈
        HilbertRamification.absoluteValueDecompositionGroup
          M wM.1 := by
    change
      tau ∈
        _root_.finitePlaceDecompositionGroup
          (K := M) (L := L) q
    rw [hfull]
    exact Subgroup.mem_top tau
  let rho :=
    RamificationTheory.HilbertRamification.ValuationSubring.restrictAutomorphismScalars
      (K := F) (M := M) tau
  have hrho :
      rho ∈
        HilbertRamification.absoluteValueDecompositionGroup
          F wM.1 := by
    exact
      (HilbertRamification.decompositionGroupRestriction_mem_absoluteValueDecompositionGroup_restrictScalars_iff
          (K := F) (M := M) wM.1 tau).mpr htauM
  change
    rho ∈
      HilbertRamification.absoluteValueDecompositionGroup
        F
        (_root_.chosenFinitePlaceExtension
          (L := L) p).1
  rw [← hDchosen, ← hDvalue]
  exact hrho

/-- An unramified chosen finite-place decomposition group is cyclic. -/
theorem finitePlaceDecompositionGroup_isCyclic_of_chosenUnramified
    {F L : Type}
    [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (v : HeightOneSpectrum (𝓞 F))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := F) (L := L) v) :
    IsCyclic
      (_root_.finitePlaceDecompositionGroup
        (K := F) (L := L) v) := by
  let Fv :=
    _root_.ChosenFinitePlaceBaseCompletion
      (K := F) v
  let Lv :=
    _root_.ChosenFinitePlaceLocalizedCompletion
      (K := F) (L := L) v
  let :
      LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        Fv Lv := by
    simpa [Fv, Lv, _root_.ChosenFinitePlaceIsUnramified] using hunram
  let eLocal :
      _root_.finitePlaceDecompositionGroup
          (K := F) (L := L) v ≃*
        (Lv ≃ₐ[Fv] Lv) :=
    HilbertRamification.decompositionGroupEquivAlgebraicLocalizationAut
        (HeightOneSpectrum.adicAbv F v)
        (RayClass.adicAbv_isNontrivial v)
        (_root_.chosenFinitePlaceExtension
          (L := L) v)
  exact
    eLocal.isCyclic.mpr
      (LocalFieldTheory.isCyclic_galoisGroup_of_unramifiedValuation
        Fv Lv)

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Ramification.Splitting.NormalClosure
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Complete splitting and normal closures

This file formalizes the normal-closure reduction for complete splitting.
For a finite Galois extension `M / K`, an intermediate field `L`, a
nontrivial absolute value `v` of `K`, and an extension `w` to `M`, put

* `G = Gal(M / K)`,
* `H = Gal(M / L)`, and
* `D = D(w / v)`.

Restriction of the conjugates of `w` gives an equivalence

`H \ G / D ≃ { extensions of v to L }`.

Thus the intrinsic complete-splitting condition for the possibly
non-Galois extension `L / K` is exactly the equality between the number
of double cosets and the number of left cosets.  If `M` is generated by
the `K`-conjugates of `L`, then `H` has trivial normal core.
`SplittingGroupTheory` consequently forces `D = 1`, so the place splits
completely already in `M`.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification

section AbsoluteValueExtensions

variable {K M : Type}
    [Field K] [Field M] [Algebra K M]

/-- Extend an actual extension of `v` from an intermediate field to the
ambient finite Galois extension.  The source is the absolute-value
extension theorem, applied to the algebraic extension `M / L`. -/
noncomputable def extendAbsoluteValueExtensionFromIntermediate
    [FiniteDimensional K M]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (L : IntermediateField K M)
    (u : AbsoluteValueExtension vK L) :
    AbsoluteValueExtension vK M := by
  let : Module.IsTorsionFree L
      (absoluteValueExtension_algebraicCompletionClosure u.1) :=
    DivisionSemiring.to_moduleIsTorsionFree
  let hu : u.1.IsNontrivial :=
    u.isNontrivial hvK
  let wL : AbsoluteValueExtension u.1 M :=
    pullbackAbsoluteValueExtension
      u.1 hu IsAlgClosed.lift
  exact
    { val := wL.1
      property := by
        intro x
        rw [IsScalarTower.algebraMap_apply K L M,
          wL.2, u.2] }

@[simp]
theorem extendAbsoluteValueExtensionFromIntermediate_apply
    [FiniteDimensional K M]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (L : IntermediateField K M)
    (u : AbsoluteValueExtension vK L)
    (x : L) :
    (extendAbsoluteValueExtensionFromIntermediate
      vK hvK L u).1 x = u.1 x := by
  let : Module.IsTorsionFree L
      (absoluteValueExtension_algebraicCompletionClosure u.1) :=
    DivisionSemiring.to_moduleIsTorsionFree
  change
    (pullbackAbsoluteValueExtension
      u.1 (u.isNontrivial hvK)
        IsAlgClosed.lift).1
      (algebraMap L M x) = u.1 x
  exact
    (pullbackAbsoluteValueExtension
      u.1 (u.isNontrivial hvK)
        IsAlgClosed.lift).2 x

variable (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (w : AbsoluteValueExtension vK M)
    (L : IntermediateField K M)

local notation "G" => M ≃ₐ[K] M
local notation "H" => L.fixingSubgroup
local notation "D" => absoluteValueDecompositionGroup K w.val

/-- The extension of `v` to `L` attached to a representative of
`H \ G / D`.  Inversion changes the natural `D \ G / H` convention for
the right action `w ↦ w ∘ σ` into the convention used for the normal-closure reduction. -/
noncomputable def doubleCosetExtension :
    DoubleCoset.Quotient (H : Set G) D →
      AbsoluteValueExtension vK L :=
  Quotient.lift
    (fun g : G ↦
      restrictAbsoluteValueExtensionToIntermediate
        vK
        (absoluteValueExtensionConjugate
          vK w g⁻¹)
        L)
    (by
      intro g r hgr
      change
        DoubleCoset.setoid (H : Set G) (D : Set G) g r
        at hgr
      rw [DoubleCoset.rel_iff] at hgr
      obtain ⟨h, hh, d, hd, rfl⟩ := hgr
      apply Subtype.ext
      ext x
      change
        w.1 (g⁻¹ (x : M)) =
          w.1 (d⁻¹ (g⁻¹ (h⁻¹ (x : M))))
      have hhInv : h⁻¹ ∈ H :=
        L.fixingSubgroup.inv_mem hh
      have hfix : h⁻¹ (x : M) = (x : M) :=
        hhInv x
      rw [hfix]
      have hdInv : d⁻¹ ∈ D :=
        (absoluteValueDecompositionGroup K w.val).inv_mem hd
      have hdEq :=
        (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
          vK hvK w d⁻¹).mp hdInv
      have hvalue :=
        congrArg
          (fun z : AbsoluteValueExtension vK M ↦
            z.1 (g⁻¹ (x : M)))
          hdEq
      exact hvalue.symm)

@[simp]
theorem doubleCosetExtension_mk
    (g : G) :
    doubleCosetExtension vK hvK w L
        (DoubleCoset.mk H D g) =
      restrictAbsoluteValueExtensionToIntermediate
        vK
        (absoluteValueExtensionConjugate
          vK w g⁻¹)
        L :=
  rfl

/-- Every extension of `v` to the intermediate field occurs by
restricting a conjugate of `w`. -/
theorem doubleCosetExtension_surjective
    [FiniteDimensional K M] [IsGalois K M] :
    Function.Surjective
      (doubleCosetExtension vK hvK w L) := by
  intro u
  let w' : AbsoluteValueExtension vK M :=
    extendAbsoluteValueExtensionFromIntermediate
      vK hvK L u
  obtain ⟨g : G, hg⟩ :=
    absoluteValueConjugacy vK hvK w w'
  refine
    ⟨DoubleCoset.mk H D g⁻¹, ?_⟩
  rw [doubleCosetExtension_mk]
  apply Subtype.ext
  ext x
  change w.1 (g (x : M)) = u.1 x
  have hvalue :=
    congrArg
      (fun z : AbsoluteValueExtension vK M ↦
        z.1 (x : M))
      hg
  change w'.1 (x : M) = w.1 (g (x : M))
    at hvalue
  rw [← hvalue]
  exact
    extendAbsoluteValueExtensionFromIntermediate_apply
      vK hvK L u x

/-- Equality after restriction to `L` is precisely equality of the
corresponding double cosets. The proof applies valuation-extension counting over
`L` and then reads the resulting `L`-automorphism as an element of
`H = Gal(M / L)`. -/
theorem doubleCosetExtension_injective
    [IsGalois K M] :
    Function.Injective
      (doubleCosetExtension vK hvK w L) := by
  intro q r hqr
  let g : G := q.out
  let s : G := r.out
  have hrestr :
      restrictAbsoluteValueExtensionToIntermediate
          vK
          (absoluteValueExtensionConjugate
            vK w g⁻¹)
          L =
        restrictAbsoluteValueExtensionToIntermediate
          vK
          (absoluteValueExtensionConjugate
            vK w s⁻¹)
          L := by
    calc
      _ = doubleCosetExtension vK hvK w L q := by
        rw [← DoubleCoset.out_eq' q]
        exact
          (doubleCosetExtension_mk
            vK hvK w L g).symm
      _ = doubleCosetExtension vK hvK w L r :=
        hqr
      _ = _ := by
        rw [← DoubleCoset.out_eq' r]
        exact
          doubleCosetExtension_mk
            vK hvK w L s
  let u :
      AbsoluteValueExtension vK L :=
    restrictAbsoluteValueExtensionToIntermediate
      vK
      (absoluteValueExtensionConjugate
        vK w g⁻¹)
      L
  let wG : AbsoluteValueExtension u.1 M :=
    absoluteValueExtensionOverIntermediate
      vK
      (absoluteValueExtensionConjugate
        vK w g⁻¹)
      L
  let wS : AbsoluteValueExtension u.1 M :=
    { val :=
        (absoluteValueExtensionConjugate
          vK w s⁻¹).1
      property := by
        intro x
        have hx :=
          congrArg
            (fun z : AbsoluteValueExtension vK L ↦
              z.1 x)
            hrestr
        change
          w.1 (s⁻¹ (x : M)) =
            w.1 (g⁻¹ (x : M))
        exact hx.symm }
  let hu : u.1.IsNontrivial :=
    u.isNontrivial hvK
  obtain ⟨η : M ≃ₐ[L] M, hη⟩ :=
    absoluteValueConjugacy u.1 hu wG wS
  let h : G :=
    η.restrictScalars K
  have hh : h ∈ H := by
    intro x
    exact η.commutes x
  let d : G :=
    s⁻¹ * h⁻¹ * g
  have hdEq :
      absoluteValueExtensionConjugate
          vK w d = w := by
    apply Subtype.ext
    ext x
    have hx :=
      congrArg
        (fun z : AbsoluteValueExtension u.1 M ↦
          z.1 (η⁻¹ (g x)))
        hη
    change
      w.1 (s⁻¹ (η⁻¹ (g x))) =
        w.1 (g⁻¹ (η (η⁻¹ (g x))))
      at hx
    change
      w.1 (s⁻¹ (η⁻¹ (g x))) = w.1 x
    simpa using hx
  have hd : d ∈ D :=
    (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      vK hvK w d).mpr hdEq
  rw [← DoubleCoset.out_eq' q,
    ← DoubleCoset.out_eq' r,
    DoubleCoset.eq]
  refine
    ⟨h⁻¹, L.fixingSubgroup.inv_mem hh,
      d⁻¹,
      (absoluteValueDecompositionGroup K w.val).inv_mem hd,
      ?_⟩
  simp [d, g, s, mul_assoc]

/-- The place-counting equivalence in the orientation needed for the
normal-closure reduction. -/
noncomputable def doubleCosetExtensionEquiv
    [FiniteDimensional K M] [IsGalois K M] :
    DoubleCoset.Quotient (H : Set G) D ≃
      AbsoluteValueExtension vK L :=
  Equiv.ofBijective
    (doubleCosetExtension vK hvK w L)
    ⟨doubleCosetExtension_injective
        vK hvK w L,
      doubleCosetExtension_surjective
        vK hvK w L⟩

end AbsoluteValueExtensions

section CompleteSplitting

variable {K E : Type}
    [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E]

/-- Intrinsic complete splitting for an arbitrary finite extension:
the number of actual extensions of the absolute value is the full
degree.  Unlike a decomposition-group definition, this remains correct
when `E / K` is not Galois. -/
def AbsoluteValueSplitsCompletelyInExtension
    (vK : AbsoluteValue K ℝ) : Prop :=
  Nat.card (AbsoluteValueExtension vK E) =
    Module.finrank K E

variable [NumberField K]

/-- Intrinsic complete splitting of a finite place in a possibly
non-Galois finite extension. -/
def FinitePlaceSplitsCompletelyInExtension
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  AbsoluteValueSplitsCompletelyInExtension
    (E := E)
    (NumberField.HeightOneSpectrum.adicAbv K v)

end CompleteSplitting

section DoubleCosetCount

variable {K M : Type}
    [Field K] [Field M] [Algebra K M]
    [IsGalois K M]

local notation "G" => M ≃ₐ[K] M

/-- The left-coset space `H \ G = H \ G / 1` has cardinality
`[L : K]` for `H = Gal(M / L)`. -/
theorem leftCosetDoubleCoset_card_eq_finrank
    (L : IntermediateField K M) :
    Nat.card
        (DoubleCoset.Quotient
          (L.fixingSubgroup : Set G)
          (⊥ : Subgroup G)) =
      Module.finrank K L := by
  calc
    Nat.card
        (DoubleCoset.Quotient
          (L.fixingSubgroup : Set G)
          (⊥ : Subgroup G)) =
        Nat.card
          (Quotient
            (QuotientGroup.rightRel
              L.fixingSubgroup)) := by
      rw [DoubleCoset.right_bot_eq_right_quot]
    _ = Nat.card (G ⧸ L.fixingSubgroup) :=
      Nat.card_congr
        (QuotientGroup.quotientRightRelEquivQuotientLeftRel
          L.fixingSubgroup)
    _ = L.fixingSubgroup.index :=
      L.fixingSubgroup.index_eq_card.symm
    _ = Module.finrank K L :=
      (IntermediateField.finrank_eq_fixingSubgroup_index
        (F := K) (E' := M) L).symm

variable [FiniteDimensional K M]

variable (vK : AbsoluteValue K ℝ)
    (w : AbsoluteValueExtension vK M)
    (L : IntermediateField K M)

/-- Place counting plus the definition of complete
splitting: `v` splits completely in `L` exactly when the double-coset
count equals the left-coset count. -/
theorem absoluteValueSplitsCompletelyInExtension_iff_doubleCoset_card_eq
    (hvK : vK.IsNontrivial) :
    AbsoluteValueSplitsCompletelyInExtension
        (E := L) vK ↔
      Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set G)
            (absoluteValueDecompositionGroup K w.1)) =
        Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set G)
            (⊥ : Subgroup G)) := by
  unfold AbsoluteValueSplitsCompletelyInExtension
  rw [Nat.card_congr
      (doubleCosetExtensionEquiv
        vK hvK w L),
    leftCosetDoubleCoset_card_eq_finrank]

/-- The actual decomposition group is trivial as soon as an
intermediate field with core-free fixing subgroup is completely split.
This is the reusable source-producing form of the normal-closure
normal-closure splitting argument. -/
theorem absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInIntermediate
    (hvK : vK.IsNontrivial)
    (hcore :
      L.fixingSubgroup.normalCore = ⊥)
    (hsplit :
      AbsoluteValueSplitsCompletelyInExtension
        (E := L) vK) :
    absoluteValueDecompositionGroup K w.1 = ⊥ := by
  have hcard :=
    (absoluteValueSplitsCompletelyInExtension_iff_doubleCoset_card_eq
      vK w L hvK).mp hsplit
  exact
    (doubleCoset_card_eq_leftCoset_iff_of_normalCore_eq_bot
      L.fixingSubgroup
      (absoluteValueDecompositionGroup K w.1)
      hcore).mp hcard

/-- Fixed-field spelling of the preceding source theorem.  This is the
literal `L = M^H` formulation used in the normal-closure reduction. -/
theorem absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInFixedField
    (hvK : vK.IsNontrivial)
    (H : Subgroup G)
    (hcore : H.normalCore = ⊥)
    (hsplit :
      AbsoluteValueSplitsCompletelyInExtension
        (E := IntermediateField.fixedField H) vK) :
    absoluteValueDecompositionGroup K w.1 = ⊥ := by
  apply
    absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInIntermediate
      vK w (IntermediateField.fixedField H)
      hvK
  · simpa only
      [IntermediateField.fixingSubgroup_fixedField H]
      using hcore
  · exact hsplit

end DoubleCosetCount

section NormalClosure

variable {K M : Type}
    [Field K] [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]

/-- If the conjugates of `L` generate the ambient Galois extension,
then `Gal(M / L)` is core-free.  This derives the group-theoretic
normal-closure condition from the actual field-theoretic normal
closure, rather than taking it as an additional hypothesis. -/
theorem fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
    (L : IntermediateField K M)
    (hclosure :
      IntermediateField.normalClosure K L M = ⊤) :
    L.fixingSubgroup.normalCore = ⊥ := by
  let N : Subgroup (M ≃ₐ[K] M) :=
    L.fixingSubgroup.normalCore
  let : N.Normal :=
    L.fixingSubgroup.normalCore_normal
  have hLle :
      L ≤ IntermediateField.fixedField N := by
    rw [← IsGalois.fixedField_fixingSubgroup L]
    exact
      IntermediateField.fixedField_le
        L.fixingSubgroup.normalCore_le
  let :
      IsGalois K (IntermediateField.fixedField N) :=
    IsGalois.of_fixedField_normal_subgroup N
  have hclosureLe :
      IntermediateField.normalClosure K L M ≤
        IntermediateField.fixedField N :=
    (IntermediateField.normalClosure_le_iff_of_normal).2
      hLle
  have htop :
      IntermediateField.fixedField N = ⊤ :=
    top_unique (hclosure ▸ hclosureLe)
  change N = ⊥
  rw [← IntermediateField.fixingSubgroup_fixedField N,
    htop, IntermediateField.fixingSubgroup_top]

/-- Class-valued normal-closure form of the preceding theorem. -/
theorem fixingSubgroup_normalCore_eq_bot_of_isNormalClosure
    (L : IntermediateField K M)
    [IsNormalClosure K L M] :
    L.fixingSubgroup.normalCore = ⊥ := by
  apply
    fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
      L
  exact
    (Algebra.IsAlgebraic.isNormalClosure_iff.mp
      (show IsNormalClosure K L M from inferInstance)).2

end NormalClosure

section FinitePlaces

variable {K M : Type}
    [Field K] [NumberField K]
    [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]

local notation "G" => M ≃ₐ[K] M

/-- The double-coset criterion for an actual finite place and
the decomposition group attached to the standard chosen extension to
`M`. -/
theorem finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
    (L : IntermediateField K M)
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v ↔
      Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set G)
            (finitePlaceDecompositionGroup
              (K := K) (L := M) v)) =
        Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set G)
            (⊥ : Subgroup G)) := by
  exact
    absoluteValueSplitsCompletelyInExtension_iff_doubleCoset_card_eq
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenFinitePlaceExtension (L := M) v)
      L
      (RayClass.adicAbv_isNontrivial v)

/-- Literal fixed-field form: if `H` is core-free and the finite place
splits completely in `M^H`, then it splits completely in `M`. -/
theorem finitePlaceSplitsCompletely_in_ambient_of_fixedField
    (H : Subgroup G)
    (hcore : H.normalCore = ⊥)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K)
        (E := IntermediateField.fixedField H) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := M) v := by
  exact
    absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInFixedField
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenFinitePlaceExtension (L := M) v)
      (RayClass.adicAbv_isNontrivial v)
      H hcore hsplit

/-- Source-producing normal-closure reduction for a finite place.

The hypothesis says that `M` is generated by the `K`-conjugates of
`L`.  Complete splitting in the possibly non-Galois intermediate
extension gives the double-coset cardinality equality, the normal
closure makes the fixing subgroup core-free, and the actual chosen
decomposition group in `M / K` is therefore trivial. -/
theorem finitePlaceSplitsCompletely_in_normalClosure
    (L : IntermediateField K M)
    (hclosure :
      IntermediateField.normalClosure K L M = ⊤)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := M) v := by
  apply
    absoluteValueDecompositionGroup_eq_bot_of_splitsCompletelyInIntermediate
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (chosenFinitePlaceExtension (L := M) v)
      L
      (RayClass.adicAbv_isNontrivial v)
      (fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
        L hclosure)
  exact hsplit

/-- Complete splitting ascends to an ambient field carrying the actual
`IsNormalClosure` instance. -/
theorem finitePlaceSplitsCompletely_in_isNormalClosure
    (L : IntermediateField K M)
    [IsNormalClosure K L M]
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := M) v := by
  apply
    finitePlaceSplitsCompletely_in_normalClosure
      L
      ((Algebra.IsAlgebraic.isNormalClosure_iff.mp
        (show IsNormalClosure K L M from
          inferInstance)).2)
      v
  exact hsplit

/-- The same result displayed together with the intermediate
double-coset equality that drives the proof. -/
theorem finitePlace_normalClosure_doubleCoset_source
    (L : IntermediateField K M)
    (hclosure :
      IntermediateField.normalClosure K L M = ⊤)
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := L) v) :
    (Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set G)
            (finitePlaceDecompositionGroup
              (K := K) (L := M) v)) =
        Nat.card
          (DoubleCoset.Quotient
            (L.fixingSubgroup : Set G)
            (⊥ : Subgroup G))) ∧
      FinitePlaceSplitsCompletely
        (K := K) (L := M) v := by
  exact
    ⟨(finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
        L v).mp hsplit,
      finitePlaceSplitsCompletely_in_normalClosure
        L hclosure v hsplit⟩

end FinitePlaces

section SplittingTransport

variable
    {K E E' : Type}
    [Field K]
    [Field E] [Algebra K E]
    [Field E'] [Algebra K E']

/-- Transport extensions of an absolute value through an algebra
equivalence of finite extensions. -/
noncomputable def absoluteValueExtensionEquivOfAlgEquiv
    (v : AbsoluteValue K ℝ)
    (e : E ≃ₐ[K] E') :
    AbsoluteValueExtension v E ≃
      AbsoluteValueExtension v E' where
  toFun w :=
    { val :=
        w.1.comp (f := e.symm.toRingHom)
          e.symm.injective
      property := by
        intro x
        change w.1 (e.symm (algebraMap K E' x)) = v x
        rw [e.symm.commutes]
        exact w.2 x }
  invFun w :=
    { val :=
        w.1.comp (f := e.toRingHom)
          e.injective
      property := by
        intro x
        change w.1 (e (algebraMap K E x)) = v x
        rw [e.commutes]
        exact w.2 x }
  left_inv w := by
    apply Subtype.ext
    ext x
    change w.1 (e.symm (e x)) = w.1 x
    rw [e.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    ext x
    change w.1 (e (e.symm x)) = w.1 x
    rw [e.apply_symm_apply]

variable [FiniteDimensional K E]
    [FiniteDimensional K E']

omit [FiniteDimensional K E] [FiniteDimensional K E'] in
/-- Intrinsic complete splitting is invariant under replacing the
extension by an isomorphic `K`-algebra. -/
theorem absoluteValueSplitsCompletelyInExtension_algEquiv
    (v : AbsoluteValue K ℝ)
    (e : E ≃ₐ[K] E') :
    AbsoluteValueSplitsCompletelyInExtension
        (E := E) v ↔
      AbsoluteValueSplitsCompletelyInExtension
        (E := E') v := by
  unfold AbsoluteValueSplitsCompletelyInExtension
  rw [Nat.card_congr
      (absoluteValueExtensionEquivOfAlgEquiv v e),
    e.toLinearEquiv.finrank_eq]

variable [NumberField K]

omit [FiniteDimensional K E] [FiniteDimensional K E'] in
/-- Finite-place complete splitting is invariant under a
`K`-algebra equivalence. -/
theorem finitePlaceSplitsCompletelyInExtension_algEquiv
    (e : E ≃ₐ[K] E')
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E) v ↔
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E') v :=
  absoluteValueSplitsCompletelyInExtension_algEquiv
    (NumberField.HeightOneSpectrum.adicAbv K v) e

end SplittingTransport

section GaloisSplittingBridge

variable
    {K E : Type}
    [Field K] [NumberField K]
    [Field E] [Algebra K E]
    [FiniteDimensional K E]
    [IsGalois K E]

/-- For a finite Galois extension, complete splitting defined by the
chosen decomposition group is equivalent to intrinsic complete
splitting by the number of extensions of the place. -/
theorem finitePlaceSplitsCompletely_iff_inExtension
    (v : HeightOneSpectrum (𝓞 K)) :
    FinitePlaceSplitsCompletely
        (K := K) (L := E) v ↔
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E) v := by
  let T : IntermediateField K E := ⊤
  let e : T ≃ₐ[K] E := by
    simpa only [T] using
      (IntermediateField.topEquiv :
        (⊤ : IntermediateField K E) ≃ₐ[K] E)
  have htransport :
      FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := T) v ↔
        FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := E) v :=
    finitePlaceSplitsCompletelyInExtension_algEquiv e v
  constructor
  · intro hsplit
    apply htransport.mp
    apply
      (finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
        (K := K) (M := E) T v).2
    rw [hsplit]
  · intro hsplit
    have hcard :=
      (finitePlaceSplitsCompletelyInExtension_iff_doubleCoset_card_eq
        (K := K) (M := E) T v).mp
        (htransport.mpr hsplit)
    change
      finitePlaceDecompositionGroup
          (K := K) (L := E) v =
        ⊥
    exact
      (doubleCoset_card_eq_leftCoset_iff_of_normalCore_eq_bot
        T.fixingSubgroup
        (finitePlaceDecompositionGroup
          (K := K) (L := E) v)
        (by
          simpa only
            [T, IntermediateField.fixingSubgroup_top]
            using
              (Subgroup.normalCore_eq_self
                (⊥ : Subgroup (E ≃ₐ[K] E))))).mp hcard

end GaloisSplittingBridge

section SplittingThroughRestriction

variable
    {K E N : Type}
    [Field K] [NumberField K]
    [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    [Field N] [Algebra K N] [Algebra E N]
    [IsScalarTower K E N]
    [FiniteDimensional K N] [IsGalois K N]

omit [FiniteDimensional K N] in
/-- If the decomposition group upstairs acts trivially on a normal
subextension, then the finite place splits completely in that
subextension. -/
theorem
    finitePlaceSplitsCompletely_of_decompositionGroup_le_restrictNormalHom_ker
    (v : HeightOneSpectrum (𝓞 K))
    (h :
      finitePlaceDecompositionGroup (K := K) (L := N) v ≤
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := N) (E := E)).ker) :
    FinitePlaceSplitsCompletely (K := K) (L := E) v := by
  let M : IntermediateField K N :=
    (IsScalarTower.toAlgHom K E N).fieldRange
  let e : E ≃ₐ[K] M :=
    (IsScalarTower.toAlgHom K E N).equivFieldRange
  let : FiniteDimensional K M :=
    e.toLinearEquiv.finiteDimensional
  let : IsGalois K M :=
    IsGalois.of_algEquiv e
  let vK :=
    NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let wN :=
    chosenFinitePlaceExtension (L := N) v
  let wM :=
    restrictAbsoluteValueExtensionToIntermediate
      vK wN M
  have hFix :
      finitePlaceDecompositionGroup (K := K) (L := N) v ≤
        M.fixingSubgroup := by
    intro sigma hsigma
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    rcases hy with ⟨x, rfl⟩
    have hsigmaKer :
        AlgEquiv.restrictNormalHom
            (F := K) (K₁ := N) (E := E) sigma =
          1 :=
      MonoidHom.mem_ker.mp (h hsigma)
    have hx :
        sigma.restrictNormal E x = x := by
      change
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := N) (E := E) sigma) x =
            (1 : Gal(E/K)) x
      rw [hsigmaKer]
    calc
      sigma (algebraMap E N x) =
          algebraMap E N (sigma.restrictNormal E x) :=
        (AlgEquiv.restrictNormal_commutes sigma E x).symm
      _ = algebraMap E N x :=
        congrArg (algebraMap E N) hx
  have hMap :
      (finitePlaceDecompositionGroup
          (K := K) (L := N) v).map
          (AlgEquiv.restrictNormalHom
            (F := K) (K₁ := N) M) =
        ⊥ := by
    rw [Subgroup.map_eq_bot_iff,
      IntermediateField.restrictNormalHom_ker]
    exact hFix
  have hwMbot :
      absoluteValueDecompositionGroup K wM.1 = ⊥ := by
    change
      absoluteValueDecompositionGroup K
        (wN.1.comp (f := algebraMap M N)
          (algebraMap M N).injective) = ⊥
    rw [← absoluteValueDecompositionGroup_map_restrictNormalHom
      (M := M) vK hvK wN]
    exact hMap
  have hM :
      FinitePlaceSplitsCompletely
        (K := K) (L := M) v := by
    change
      absoluteValueDecompositionGroup K
          (chosenFinitePlaceExtension (L := M) v).1 =
        ⊥
    exact
      absoluteValueDecompositionGroup_eq_bot_independent_extension
        vK hvK wM
        (chosenFinitePlaceExtension (L := M) v)
        hwMbot
  have hMIntrinsic :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := M) v :=
    (finitePlaceSplitsCompletely_iff_inExtension
      (K := K) (E := M) v).mp hM
  have hEIntrinsic :
      FinitePlaceSplitsCompletelyInExtension
        (K := K) (E := E) v :=
    (finitePlaceSplitsCompletelyInExtension_algEquiv e v).mpr
      hMIntrinsic
  exact
    (finitePlaceSplitsCompletely_iff_inExtension
      (K := K) (E := E) v).mpr hEIntrinsic

end SplittingThroughRestriction

section FiniteNormalClosure

variable
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The fixing subgroup of the distinguished copy of `L` is
core-free in the Galois group of its finite normal closure. -/
theorem finiteNormalClosureOriginalField_fixingSubgroup_normalCore :
    (finiteNormalClosureOriginalField K L).fixingSubgroup.normalCore =
      ⊥ := by
  exact
    fixingSubgroup_normalCore_eq_bot_of_normalClosure_eq_top
      (finiteNormalClosureOriginalField K L)
      (finiteNormalClosureOriginalField_normalClosure_eq_top K L)

/-- Complete splitting in the original extension forces complete
splitting in its finite normal closure. -/
theorem finitePlaceSplitsCompletely_in_finiteNormalClosure
    (v : HeightOneSpectrum (𝓞 K))
    (hsplit :
      FinitePlaceSplitsCompletelyInExtension
        (K := K)
        (E := finiteNormalClosureOriginalField K L) v) :
    FinitePlaceSplitsCompletely
      (K := K) (L := finiteNormalClosure K L) v := by
  exact
    finitePlaceSplitsCompletely_in_normalClosure
      (finiteNormalClosureOriginalField K L)
      (finiteNormalClosureOriginalField_normalClosure_eq_top K L)
      v hsplit

/-- If only finitely many finite places fail to split completely in
`L`, the same is true in the finite normal closure. -/
theorem finite_nonSplittingPlaces_finiteNormalClosure
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K)
          (E := finiteNormalClosureOriginalField K L) v}.Finite) :
    {v : HeightOneSpectrum (𝓞 K) |
      ¬ FinitePlaceSplitsCompletely
        (K := K) (L := finiteNormalClosure K L) v}.Finite := by
  apply hfinite.subset
  intro v hv hsplit
  exact hv
    (finitePlaceSplitsCompletely_in_finiteNormalClosure
      K L v hsplit)

/-- Finiteness of the nonsplitting set in the original field
transports to its distinguished copy in the finite normal closure. -/
theorem finite_nonSplittingPlaces_originalField
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := L) v}.Finite) :
    {v : HeightOneSpectrum (𝓞 K) |
      ¬ FinitePlaceSplitsCompletelyInExtension
        (K := K)
        (E := finiteNormalClosureOriginalField K L) v}.Finite := by
  simpa only [
    finitePlaceSplitsCompletelyInExtension_algEquiv
      (finiteNormalClosureOriginalFieldEquiv K L)] using hfinite

/-- Finiteness of the nonsplitting set in `L / K` implies finiteness
of the nonsplitting set in its finite normal closure. -/
theorem finite_nonSplittingPlaces_normalClosure_of_original
    (hfinite :
      {v : HeightOneSpectrum (𝓞 K) |
        ¬ FinitePlaceSplitsCompletelyInExtension
          (K := K) (E := L) v}.Finite) :
    {v : HeightOneSpectrum (𝓞 K) |
      ¬ FinitePlaceSplitsCompletely
        (K := K) (L := finiteNormalClosure K L) v}.Finite :=
  finite_nonSplittingPlaces_finiteNormalClosure K L
    (finite_nonSplittingPlaces_originalField K L hfinite)

end FiniteNormalClosure

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SupportedBridge
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-!
# A sufficiently large unramified support for the idele-class calculation

This file constructs the finite set used in the idele-class Herbrand calculation.  It
contains the contractions of a sufficiently large set of places of `L`
and every finite place of `K` at which some place of `L` ramifies.

It also compares the concrete tensor-coordinate supported subgroup of
relative ideles with the ordinary supported idele subgroup of `L`.
-/

open scoped Classical NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section


variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The finite set of places of `L` lying above a finite set of places
of `K`. -/
noncomputable def finitePlacesAbove
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 L)) :=
  (Set.Finite.preimage_finitePlaceBelow
    (K := K) (L := L) S.finite_toSet).toFinset

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem mem_finitePlacesAbove_iff
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (W : HeightOneSpectrum (𝓞 L)) :
    W ∈ finitePlacesAbove (K := K) (L := L) S ↔
      finitePlaceBelow (K := K) W ∈ S := by
  simp [finitePlacesAbove]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Galois conjugation does not change the place lying below a finite
place of the extension field. -/
@[simp]
theorem finitePlaceBelow_finitePlaceEquiv
    (σ : L ≃ₐ[K] L)
    (W : HeightOneSpectrum (𝓞 L)) :
    finitePlaceBelow (K := K) (finitePlaceEquiv K L σ W) =
      finitePlaceBelow (K := K) W := by
  apply HeightOneSpectrum.ext
  rw [finitePlaceBelow_asIdeal, finitePlaceBelow_asIdeal,
    finitePlaceEquiv_asIdeal]
  ext x
  rw [Ideal.mem_under, Ideal.mem_under]
  have hfix :
      NumberField.RingOfIntegers.mapAlgEquiv σ
          (algebraMap (𝓞 K) (𝓞 L) x) =
        algebraMap (𝓞 K) (𝓞 L) x := by
    apply NumberField.RingOfIntegers.ext
    exact σ.commutes (x : K)
  conv_lhs => rw [← hfix]
  exact
    (Ideal.apply_mem_of_equiv_iff
      (I := W.asIdeal)
      (f :=
        (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv)
      (x := algebraMap (𝓞 K) (𝓞 L) x))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The full set of extension places above a base support is stable
under the concrete Galois action. -/
theorem finitePlacesAbove_isGaloisStable
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsGaloisStableFinitePlaces K L
      (finitePlacesAbove (K := K) (L := L) S) := by
  intro σ W
  simp only [mem_finitePlacesAbove_iff]
  change
    finitePlaceBelow (K := K) W ∈ S ↔
      finitePlaceBelow (K := K)
        (finitePlaceEquiv K L σ W) ∈ S
  rw [finitePlaceBelow_finitePlaceEquiv]

omit [IsGalois K L] in
/-- Scalar extension carries the concrete supported
relative ideles exactly to the ordinary ideles supported at all places
above the same base support. -/
theorem relativeIdeleBaseChange_mem_supportedAt_iff
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : RelativeIdeleGroup K L) :
    z ∈ relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S ↔
      relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z ∈
        IdeleGroup.supportedAt (K := L)
          (finitePlacesAbove (K := K) (L := L) S : Set _) := by
  rw [mem_relativeIdeleLocalTensorDecompositionSupportedSubgroup_iff,
    IdeleGroup.mem_supportedAt_iff]
  constructor
  · intro hz W hW
    have hbelow :
        finitePlaceBelow (K := K) W ∉ S := by
      intro hmem
      exact hW ((mem_finitePlacesAbove_iff
        (K := K) (L := L) S W).2 hmem)
    have hlocal :=
      (relativeLocalTensorDecompositionIntegralUnitAt_iff_aboveAdic
        (K := K) (L := L)
        (finitePlaceBelow (K := K) W)
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W) z)).1
        (hz (finitePlaceBelow (K := K) W) hbelow) ⟨W, rfl⟩
    rw [relativeIdeleBaseChangeMulEquiv_finite,
      relativeFiniteIdeleToFiniteIdele_apply,
      relativeFiniteTensorPiMulEquiv_apply]
    exact hlocal
  · intro hz w hw
    apply
      (relativeLocalTensorDecompositionIntegralUnitAt_iff_aboveAdic
        (K := K) (L := L) w
        (RelativeIdeleGroup.finiteComponent
          (K := K) (L := L) w z)).2
    intro W
    rcases W with ⟨W, hWbelow⟩
    subst w
    have hW :
        W ∉ (finitePlacesAbove (K := K) (L := L) S :
          Set (HeightOneSpectrum (𝓞 L))) := by
      intro hmem
      exact hw ((mem_finitePlacesAbove_iff
        (K := K) (L := L) S W).1 hmem)
    have hlocal := hz W hW
    rw [relativeIdeleBaseChangeMulEquiv_finite,
      relativeFiniteIdeleToFiniteIdele_apply,
      relativeFiniteTensorPiMulEquiv_apply] at hlocal
    exact hlocal

omit [IsGalois K L] in
/-- Subgroup-level form of
`relativeIdeleBaseChange_mem_supportedAt_iff`. -/
theorem relativeIdeleLocalTensorDecompositionSupportedSubgroup_map_baseChange
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (relativeIdeleLocalTensorDecompositionSupportedSubgroup
        (K := K) (L := L) S).map
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).toMonoidHom =
      IdeleGroup.supportedAt (K := L)
        (finitePlacesAbove (K := K) (L := L) S : Set _) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact
      (relativeIdeleBaseChange_mem_supportedAt_iff
        (K := K) (L := L) S z).1 hz
  · intro hy
    refine ⟨(relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)).symm y, ?_, ?_⟩
    · apply
        (relativeIdeleBaseChange_mem_supportedAt_iff
          (K := K) (L := L) S _).2
      simpa using hy
    · exact
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).apply_symm_apply y

omit [IsGalois K L] in
/-- If the supported ordinary ideles and principal ideles generate
`I_L`, then their relative counterparts generate the full relative
idele group. -/
theorem relativeIdeleSupported_sup_principal_eq_top
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hOrdinary :
      IdeleGroup.supportedAt (K := L)
          (finitePlacesAbove (K := K) (L := L) S : Set _) ⊔
        IdeleGroup.principalSubgroup L = ⊤) :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S ⊔
        RelativeIdeleGroup.principalSubgroup K L =
  ⊤ := by
  apply
    Subgroup.map_injective
      (f :=
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).toMonoidHom)
      (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L)).injective
  rw [Subgroup.map_sup,
    relativeIdeleLocalTensorDecompositionSupportedSubgroup_map_baseChange,
    relativeIdelePrincipalSubgroup_map_baseChange,
    hOrdinary,
    Subgroup.map_top_of_surjective
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).toMonoidHom
      (relativeIdeleBaseChangeMulEquiv
        (K := K) (L := L)).surjective]

/-- A diagonal idele is supported at `T` exactly when its defining
field unit is a `T`-unit. -/
theorem principalIdele_mem_supportedAt_iff_sUnit
    (T : Finset (HeightOneSpectrum (𝓞 L)))
    (x : Lˣ) :
    IdeleGroup.principalIdele L x ∈
        IdeleGroup.supportedAt (K := L) (T : Set _) ↔
      x ∈ SUnitGroup (K := L) T := by
  rw [IdeleGroup.mem_supportedAt_iff, mem_SUnitGroup_iff]
  constructor
  · intro hx W hW
    have hunit := hx W (by simpa using hW)
    rw [
      HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
        at hunit
    change
      Valued.v
          (((IdeleGroup.finiteComponent W
            (IdeleGroup.principalIdele L x) :
              (W.adicCompletion L)ˣ) :
            W.adicCompletion L)) = 1 at hunit
    rw [IdeleGroup.finiteComponent_principalIdele,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hunit
    exact hunit
  · intro hx W hW
    rw [
      HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    change
      Valued.v
          (((IdeleGroup.finiteComponent W
            (IdeleGroup.principalIdele L x) :
              (W.adicCompletion L)ˣ) :
            W.adicCompletion L)) = 1
    rw [IdeleGroup.finiteComponent_principalIdele,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hx W (by simpa using hW)

/-- The diagonal map from extension-field `S`-units into the
intersection of the relative principal and supported subgroups. -/
noncomputable def sUnitToRelativePrincipalSupportedIntersection
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S) →*
      (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) where
  toFun x := by
    have hOrdinary :
        IdeleGroup.principalIdele L (x : Lˣ) ∈
          IdeleGroup.supportedAt (K := L)
            (finitePlacesAbove (K := K) (L := L) S : Set _) :=
      (principalIdele_mem_supportedAt_iff_sUnit
        (L := L)
        (finitePlacesAbove (K := K) (L := L) S)
        (x : Lˣ)).2 x.property
    have hRelative :
        RelativeIdeleGroup.principalIdele K L (x : Lˣ) ∈
          relativeIdeleLocalTensorDecompositionSupportedSubgroup
            (K := K) (L := L) S := by
      apply
        (relativeIdeleBaseChange_mem_supportedAt_iff
          (K := K) (L := L) S _).2
      simpa using hOrdinary
    exact
      ⟨⟨RelativeIdeleGroup.principalIdele K L (x : Lˣ),
          hRelative⟩,
        ⟨(x : Lˣ), rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    simp

/-- The intersection of the relative principal ideles with the
relative `S`-idele subgroup is precisely the ordinary group of
`S`-units of `L`. -/
noncomputable def sUnitEquivRelativePrincipalSupportedIntersection
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S) ≃*
      (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S) :=
  MulEquiv.ofBijective
    (sUnitToRelativePrincipalSupportedIntersection
      (K := K) (L := L) S)
    ⟨by
      intro x y hxy
      apply Subtype.ext
      apply IdeleGroup.principalIdele_injective L
      have hRelative :=
        congrArg
          (fun z :
            (RelativeIdeleGroup.principalSubgroup K L).subgroupOf
              (relativeIdeleLocalTensorDecompositionSupportedSubgroup
                (K := K) (L := L) S) =>
            ((z :
                relativeIdeleLocalTensorDecompositionSupportedSubgroup
                  (K := K) (L := L) S) :
              RelativeIdeleGroup K L))
          hxy
      change
        RelativeIdeleGroup.principalIdele K L (x : Lˣ) =
          RelativeIdeleGroup.principalIdele K L (y : Lˣ)
        at hRelative
      have hOrdinary :=
        congrArg
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L))
          hRelative
      simpa using hOrdinary,
    by
      intro y
      obtain ⟨x, hx⟩ := y.property
      have hRelative :
          RelativeIdeleGroup.principalIdele K L x ∈
            relativeIdeleLocalTensorDecompositionSupportedSubgroup
              (K := K) (L := L) S := by
        rw [hx]
        exact y.1.property
      have hOrdinary :=
        (relativeIdeleBaseChange_mem_supportedAt_iff
          (K := K) (L := L) S
          (RelativeIdeleGroup.principalIdele K L x)).1 hRelative
      have hxS :
          x ∈ SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S) := by
        apply
          (principalIdele_mem_supportedAt_iff_sUnit
            (L := L)
            (finitePlacesAbove (K := K) (L := L) S) x).1
        simpa using hOrdinary
      refine ⟨⟨x, hxS⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hx⟩

/-- The restricted Galois action on the intersection of the relative
principal and supported subgroups. -/
@[reducible]
noncomputable def relativePrincipalSupportedIntersectionAction
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MulDistribMulAction (L ≃ₐ[K] L)
      ((RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S)) := by
  letI :=
    relativeIdeleLocalTensorDecompositionSupportedSubgroupAction
      (K := K) (L := L) S
  exact
    CyclicCohomology.stableSubgroupMulDistribMulAction
      ((RelativeIdeleGroup.principalSubgroup K L).subgroupOf
        (relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L) S))
      (by
        intro σ z hz
        change
          (((σ • z :
              relativeIdeleLocalTensorDecompositionSupportedSubgroup
                (K := K) (L := L) S) :
            RelativeIdeleGroup K L)) ∈
              RelativeIdeleGroup.principalSubgroup K L
        rw [
          relativeIdeleLocalTensorDecompositionSupportedSubgroupAction_coe]
        obtain ⟨x, hx⟩ := hz
        refine
          ⟨Units.map σ.toRingEquiv.toMonoidHom x, ?_⟩
        calc
          RelativeIdeleGroup.principalIdele K L
              (Units.map σ.toRingEquiv.toMonoidHom x) =
              σ • RelativeIdeleGroup.principalIdele K L x :=
            (RelativeIdeleGroup.smul_principalIdele
              K L σ x).symm
          _ = σ • (z : RelativeIdeleGroup K L) :=
            congrArg (fun a : RelativeIdeleGroup K L => σ • a) hx)

omit [IsGalois K L] in
/-- The `S`-unit description of the principal-supported intersection
is equivariant for the genuine Galois actions. -/
theorem
    sUnitEquivRelativePrincipalSupportedIntersection_smul
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L)
    (x :
      SUnitGroup (K := L)
        (finitePlacesAbove (K := K) (L := L) S)) :
    letI :=
      sUnitMulDistribMulAction K L
        (finitePlacesAbove (K := K) (L := L) S)
        (finitePlacesAbove_isGaloisStable
          (K := K) (L := L) S)
    letI :=
      relativePrincipalSupportedIntersectionAction
        (K := K) (L := L) S
    sUnitEquivRelativePrincipalSupportedIntersection
        (K := K) (L := L) S (σ • x) =
      σ •
        sUnitEquivRelativePrincipalSupportedIntersection
          (K := K) (L := L) S x := by
  let :=
    sUnitMulDistribMulAction K L
      (finitePlacesAbove (K := K) (L := L) S)
      (finitePlacesAbove_isGaloisStable
        (K := K) (L := L) S)
  let :=
    relativePrincipalSupportedIntersectionAction
      (K := K) (L := L) S
  apply Subtype.ext
  apply Subtype.ext
  change
    RelativeIdeleGroup.principalIdele K L
        (((σ • x :
          SUnitGroup (K := L)
            (finitePlacesAbove (K := K) (L := L) S)) :
          Lˣ)) =
      σ • RelativeIdeleGroup.principalIdele K L (x : Lˣ)
  rw [sUnit_smul_coe]
  exact
    (RelativeIdeleGroup.smul_principalIdele
      K L σ (x : Lˣ)).symm

/-- The finite base places at which at least one extension prime is
ramified. -/
noncomputable def ramifiedBaseFinitePlaces :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)).toFinset

omit [FiniteDimensional K L] [IsGalois K L] in
@[simp]
theorem mem_ramifiedBaseFinitePlaces_iff
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ ramifiedBaseFinitePlaces (K := K) (L := L) ↔
      ∃ W : HeightOneSpectrum (𝓞 L),
        W.asIdeal.LiesOver v.asIdeal ∧
          ¬ Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
  simp [ramifiedBaseFinitePlaces]

/-- The idele-class Herbrand support: contractions of a sufficiently large support
for `I_L`, together with every ramified base finite place. -/
noncomputable def ideleClassHerbrandSupport :
    Finset (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact
    (IdeleGroup.sufficientlyLargeFiniteSet (K := L)).image
        (finitePlaceBelow (K := K)) ∪
      ramifiedBaseFinitePlaces (K := K) (L := L)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Every place in the sufficiently large support of `L` lies above
the chosen base support. -/
theorem sufficientlyLargeFiniteSet_subset_finitePlacesAbove_support :
    (IdeleGroup.sufficientlyLargeFiniteSet (K := L) :
        Set (HeightOneSpectrum (𝓞 L))) ⊆
      ((finitePlacesAbove
          (K := K) (L := L)
          (ideleClassHerbrandSupport (K := K) (L := L)) :
            Finset (HeightOneSpectrum (𝓞 L))) :
        Set (HeightOneSpectrum (𝓞 L))) := by
  intro W hW
  change W ∈ finitePlacesAbove
    (K := K) (L := L)
    (ideleClassHerbrandSupport (K := K) (L := L))
  rw [mem_finitePlacesAbove_iff]
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨W, hW, rfl⟩

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The ordinary ideles supported above the chosen base support,
together with principal ideles, generate all of `I_L`. -/
theorem supportedAboveHerbrandSupport_sup_principal_eq_top :
    IdeleGroup.supportedAt (K := L)
        (finitePlacesAbove
          (K := K) (L := L)
          (ideleClassHerbrandSupport (K := K) (L := L)) : Set _) ⊔
      IdeleGroup.principalSubgroup L = ⊤ := by
  apply top_unique
  rw [← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
    (K := L)]
  exact sup_le_sup
    (IdeleGroup.supportedAt_mono
      (sufficientlyLargeFiniteSet_subset_finitePlacesAbove_support
      (K := K) (L := L)))
    le_rfl

omit [IsGalois K L] in
/-- The relative ideles supported at the Herbrand support, together
with the relative principal ideles, generate the full relative idele
group. -/
theorem relativeSupportedAboveHerbrandSupport_sup_principal_eq_top :
    relativeIdeleLocalTensorDecompositionSupportedSubgroup
          (K := K) (L := L)
          (ideleClassHerbrandSupport (K := K) (L := L)) ⊔
        RelativeIdeleGroup.principalSubgroup K L =
      ⊤ :=
  relativeIdeleSupported_sup_principal_eq_top
    (K := K) (L := L)
    (ideleClassHerbrandSupport (K := K) (L := L))
    (supportedAboveHerbrandSupport_sup_principal_eq_top
      (K := K) (L := L))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Outside the chosen base support, every finite place of `L` is
algebraically unramified over `K`. -/
theorem isUnramifiedAt_of_notMem_ideleClassHerbrandSupport
    (v : HeightOneSpectrum (𝓞 K))
    (hv :
      v ∉ ideleClassHerbrandSupport (K := K) (L := L))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : finitePlaceBelow (K := K) W = v) :
    Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
  classical
  by_contra hram
  apply hv
  apply Finset.mem_union_right
  rw [mem_ramifiedBaseFinitePlaces_iff]
  refine ⟨W, ?_, hram⟩
  exact ⟨(congrArg HeightOneSpectrum.asIdeal hW).symm⟩

end

end
