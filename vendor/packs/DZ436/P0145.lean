-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0117
public import DZ436.P0080
public import DZ436.P0142
public import DZ436.P0119
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import DZ436.P0112
public import DZ436.P0062
public import DZ436.P0124
public import Mathlib.FieldTheory.IsSepClosed
public import DZ436.P0138
public import DZ436.P0053
public import DZ436.P0111
public import DZ436.P0116
public import DZ436.P0144
public import DZ436.P0131
public import DZ436.P0049
public import DZ436.P0038
public import GaloisCohomology.Cyclic.Herbrand.HerbrandLowDegree.TateComparison

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SupportedIdelePowerLocalUnitQuotient
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Supported idele power-local-unit quotient

This module restricts the power-local-unit subgroup to ideles supported at
the prescribed finite places and identifies the resulting quotient with the
product of its archimedean and finite local power-class groups.
-/

open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type*} [Field K] [NumberField K]

 noncomputable def quotientEquivOfSurjectiveWithKernel
    {G H : Type*} [Group G] [Group H]
    (f : G →* H)
    (N : Subgroup G) [N.Normal]
    (hf : Function.Surjective f)
    (hker : f.ker = N) :
    G ⧸ N ≃* H :=
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

/-- The power/local-unit subgroup `h(S,T)`, regarded inside
`I_K^{S ∪ T}`. -/
def supportedIdelePowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :=
  (idelePowerLocalUnitSubgroup (K := K) n S T).comap
    (IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))).subtype

/-- Membership in `h(S,T)` automatically supplies the restricted-product
condition defining `I_K^{S ∪ T}`. -/
theorem idelePowerLocalUnitSubgroup_le_supportedAt
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
  intro a ha
  rw [IdeleGroup.mem_supportedAt_iff]
  intro v hv
  apply
    ((mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S T a).mp ha).2.2 v
  simpa using hv

/-- Reduction modulo local `n`-th powers at all infinite places and at the
finite places in `S`.  The coordinates in `T` and the integral coordinates
away from `S ∪ T` disappear in the supported-idele index calculation. -/
def supportedIdelePowerClassMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) →*
      ((
        ∀ w : InfinitePlace K,
          w.Completionˣ ⧸
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range) ×
        (∀ v : ↥S,
          (v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)) where
  toFun a :=
    (fun w =>
      QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          w.Completionˣ →* w.Completionˣ).range
        (IdeleGroup.infiniteComponent w a.1),
     fun v =>
      QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          (v.1.adicCompletion K)ˣ →*
            (v.1.adicCompletion K)ˣ).range
        (IdeleGroup.finiteComponent v.1 a.1))
  map_one' := by
    apply Prod.ext
    · funext w
      apply (QuotientGroup.eq_one_iff _).mpr
      apply
        (MonoidHom.mem_range
          (G := w.Completionˣ)).mpr
      refine ⟨1, ?_⟩
      rw [powMonoidHom_apply, one_pow]
      exact (IdeleGroup.infiniteComponent w).map_one.symm
    · funext v
      simp
  map_mul' a b := by
    apply Prod.ext
    · funext w
      change
        QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range
            (IdeleGroup.infiniteComponent w (a.1 * b.1)) =
          QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                w.Completionˣ →* w.Completionˣ).range
              (IdeleGroup.infiniteComponent w a.1) *
            QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                w.Completionˣ →* w.Completionˣ).range
              (IdeleGroup.infiniteComponent w b.1)
      rw [map_mul, map_mul]
    · funext v
      simp

/-- The kernel of the local-power class map is precisely `h(S,T)` inside
`I_K^{S ∪ T}`. -/
theorem supportedIdelePowerClassMap_ker
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (supportedIdelePowerClassMap (K := K) n S T).ker =
      supportedIdelePowerLocalUnitSubgroup (K := K) n S T := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro ha
    rw [supportedIdelePowerLocalUnitSubgroup,
      Subgroup.mem_comap,
      mem_idelePowerLocalUnitSubgroup_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro w
      have hw := congrArg (fun q => q.1 w) ha
      rw [Prod.fst_one, Pi.one_apply] at hw
      exact (QuotientGroup.eq_one_iff _).mp hw
    · intro v hv
      let vS : ↥S := ⟨v, hv⟩
      have hvq := congrArg (fun q => q.2 vS) ha
      rw [Prod.snd_one, Pi.one_apply] at hvq
      exact (QuotientGroup.eq_one_iff _).mp hvq
    · intro v hv
      have hv' :
          v ∉ (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
        simpa using hv
      exact
        (IdeleGroup.mem_supportedAt_iff
          (K := K)
          (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) a.1).mp
            a.2 v hv'
  · intro ha
    rw [supportedIdelePowerLocalUnitSubgroup,
      Subgroup.mem_comap,
      mem_idelePowerLocalUnitSubgroup_iff] at ha
    apply Prod.ext
    · funext w
      exact (QuotientGroup.eq_one_iff _).mpr (ha.1 w)
    · funext v
      exact (QuotientGroup.eq_one_iff _).mpr
        (ha.2.1 v.1 v.2)

/-- The local-power class map is onto: choose representatives independently
at the finitely many constrained finite places and at all archimedean
places, then extend the finite family by `1`. -/
theorem supportedIdelePowerClassMap_surjective
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective
      (supportedIdelePowerClassMap (K := K) n S T) := by
  intro q
  choose aInf hInf using fun w : InfinitePlace K =>
    QuotientGroup.mk_surjective (q.1 w)
  choose aS hS using fun v : ↥S =>
    QuotientGroup.mk_surjective (q.2 v)
  let alpha : IdeleGroup K :=
    (ContinuousMulEquiv.piUnits.symm aInf,
      IdeleGroup.finiteIdeleOfFinset S aS)
  have hAlpha :
      alpha ∈
        IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
    rw [IdeleGroup.mem_supportedAt_iff]
    intro v hv
    have hvS : v ∉ S := by
      intro hvS
      apply hv
      exact Or.inl hvS
    change
      IdeleGroup.finiteIdeleOfFinset S aS v ∈
        (v.adicCompletionIntegers K).units
    rw [IdeleGroup.finiteIdeleOfFinset_apply_notMem S aS v hvS]
    exact Subgroup.one_mem _
  refine ⟨⟨alpha, hAlpha⟩, ?_⟩
  apply Prod.ext
  · funext w
    calc
      QuotientGroup.mk'
          (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range
          (IdeleGroup.infiniteComponent w alpha) =
          QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range
            (aInf w) := by
        apply congrArg
        change
          ContinuousMulEquiv.piUnits
              (ContinuousMulEquiv.piUnits.symm aInf) w =
            aInf w
        exact congrFun
          (ContinuousMulEquiv.piUnits.apply_symm_apply aInf) w
      _ = q.1 w := hInf w
  · funext v
    calc
      QuotientGroup.mk'
          (powMonoidHom (n : ℕ) :
            (v.1.adicCompletion K)ˣ →*
              (v.1.adicCompletion K)ˣ).range
          (IdeleGroup.finiteComponent v.1 alpha) =
          QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range
            (aS v) := by
        apply congrArg
        exact IdeleGroup.finiteIdeleOfFinset_apply_mem S aS v
      _ = q.2 v := hS v

/-- The algebraic supported-idele index decomposition:

`I_K^{S ∪ T} / h(S,T)` is the product of the local `n`-power class
groups at all infinite places and at the finite places in `S`. -/
noncomputable def supportedIdeleQuotientEquivLocalPowerClasses
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⧸
        supportedIdelePowerLocalUnitSubgroup (K := K) n S T ≃*
      ((
        ∀ w : InfinitePlace K,
          w.Completionˣ ⧸
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range) ×
        (∀ v : ↥S,
          (v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)) :=
  quotientEquivOfSurjectiveWithKernel
    (H :=
      ((
        ∀ w : InfinitePlace K,
          w.Completionˣ ⧸
            (powMonoidHom (n : ℕ) :
              w.Completionˣ →* w.Completionˣ).range) ×
        (∀ v : ↥S,
          (v.1.adicCompletion K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (v.1.adicCompletion K)ˣ →*
                (v.1.adicCompletion K)ˣ).range)))
    (supportedIdelePowerClassMap (K := K) n S T)
    (supportedIdelePowerLocalUnitSubgroup (K := K) n S T)
    (supportedIdelePowerClassMap_surjective (K := K) n S T)
    (supportedIdelePowerClassMap_ker (K := K) n S T)

/-- Cardinal form of the supported-idele index decomposition.  The subsequent
local power-index and product-formula calculation evaluates the right-hand
side. -/
theorem card_supportedIdeleQuotient_eq_localPowerClasses
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) =
      Nat.card
        ((
          ∀ w : InfinitePlace K,
            w.Completionˣ ⧸
              (powMonoidHom (n : ℕ) :
                w.Completionˣ →* w.Completionˣ).range) ×
          (∀ v : ↥S,
            (v.1.adicCompletion K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (v.1.adicCompletion K)ˣ →*
                  (v.1.adicCompletion K)ˣ).range)) :=
  Nat.card_congr
    (supportedIdeleQuotientEquivLocalPowerClasses
      (K := K) n S T).toEquiv


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedIdeleIndex
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Supported idele power quotient

This file expresses the supported idele quotient as the product of its local
archimedean and finite-place power indices and evaluates its cardinality.
-/

open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- The middle term in the supported exact sequence, evaluated as the
product of its actual local power indices.  The archimedean factors are
the sign indices, while each finite factor is the finite local
power index.  The following product-formula step evaluates the remaining
finite defect product. -/
theorem card_supportedIdeleQuotient_eq_localPowerIndexProduct
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) =
      (∏ w : InfinitePlace K,
          if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
        ∏ v : ↥S,
          (n : ℕ) *
            ((n : ℕ) *
              finitePlaceNthPowerDefect (K := K) n v.1) := by
  classical
  rw [
    card_supportedIdeleQuotient_eq_localPowerClasses
      (K := K) n S T,
    Nat.card_prod,
    Nat.card_pi,
    Nat.card_pi]
  congr 1
  · apply Finset.prod_congr rfl
    intro w _
    exact card_infinitePlace_nthPowerQuotient (K := K) n w
  · apply Finset.prod_congr rfl
    intro v _
    exact
      card_finitePlace_nthPowerQuotient_eq_defect
        (K := K) n hmu v.1

/-- The finite-place product-formula calculation, stated directly for
the prime-ideal factors of the principal ideal `(n)`.
The hypothesis says exactly that `S` contains every finite place
dividing `n`; places added to `S` contribute the factor `1`. -/
theorem prod_absNorm_maxPowDividing_natCast
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣ Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S) :
    (∏ v : ↥S,
        Ideal.absNorm
          (v.1.maxPowDividing
            (Ideal.span {((n : ℕ) : 𝓞 K)}))) =
      (n : ℕ) ^ Module.finrank ℚ K := by
  classical
  let I : Ideal (𝓞 K) :=
    Ideal.span {((n : ℕ) : 𝓞 K)}
  have hI : I ≠ 0 := by
    simp [I, n.ne_zero]
  let f : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun v => Ideal.absNorm (v.maxPowDividing I)
  have hsupport : Function.mulSupport f ⊆ (S : Set _) := by
    intro v hv
    apply hS v
    have hcount :
        (Associates.mk v.asIdeal).count
            (Associates.mk I).factors ≠ 0 := by
      intro hzero
      apply hv
      simp [f, IsDedekindDomain.HeightOneSpectrum.maxPowDividing,
        hzero]
    exact
      (Associates.count_ne_zero_iff_dvd
        hI v.irreducible).mp hcount
  have hmap :
      Ideal.absNorm
          (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            v.maxPowDividing I) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          Ideal.absNorm (v.maxPowDividing I) :=
    Ideal.absNorm.map_finprod
      (Ideal.hasFiniteMulSupport hI)
  calc
    (∏ v : ↥S,
        Ideal.absNorm
          (v.1.maxPowDividing
            (Ideal.span {((n : ℕ) : 𝓞 K)}))) =
        ∏ v ∈ S, f v := by
      simpa [f, I] using Finset.prod_coe_sort S f
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K), f v :=
      (finprod_eq_prod_of_mulSupport_subset f hsupport).symm
    _ =
        Ideal.absNorm
          (∏ᶠ v : HeightOneSpectrum (𝓞 K),
            v.maxPowDividing I) := hmap.symm
    _ = Ideal.absNorm I := by
      rw [Ideal.finprod_heightOneSpectrum_factorization hI]
    _ = (n : ℕ) ^ Module.finrank ℚ K := by
      change
        Ideal.absNorm
            (Ideal.span {(((n : ℕ) : ℕ) : 𝓞 K)}) =
          (n : ℕ) ^ Module.finrank ℚ K
      rw [Ideal.absNorm_span_natCast,
        NumberField.RingOfIntegers.rank]

/-- Product of the actual finite-place power defects. -/
theorem prod_finitePlaceNthPowerDefect
    (n : ℕ+)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S) :
    (∏ v : ↥S,
        finitePlaceNthPowerDefect
          (K := K) n v.1) =
      (n : ℕ) ^ Module.finrank ℚ K := by
  calc
    (∏ v : ↥S,
        finitePlaceNthPowerDefect
          (K := K) n v.1) =
        ∏ v : ↥S,
          Ideal.absNorm
            (v.1.maxPowDividing
              (Ideal.span
                {((n : ℕ) : 𝓞 K)})) := by
      apply Finset.prod_congr rfl
      intro v _
      exact
        finitePlaceNthPowerDefect_eq_absNorm_maxPowDividing
          (K := K) n v.1
    _ = _ :=
      prod_absNorm_maxPowDividing_natCast
        (K := K) n S hS

/-- The product of the archimedean local power indices.  Only real
places and an even exponent contribute a factor `2`. -/
theorem prod_infinitePlace_nthPowerIndex
    (n : ℕ+) :
    (∏ w : InfinitePlace K,
        if w.IsReal ∧ Even (n : ℕ) then 2 else 1) =
      if Even (n : ℕ) then
        2 ^ InfinitePlace.nrRealPlaces K
      else 1 := by
  classical
  by_cases hn : Even (n : ℕ)
  · rw [ite_eq_left hn]
    rw [InfinitePlace.prod_eq_prod_mul_prod]
    simp only [hn, and_true]
    have hr :
        (∏ w : {w : InfinitePlace K // w.IsReal},
            if w.1.IsReal then 2 else 1) =
          ∏ _w : {w : InfinitePlace K // w.IsReal}, 2 := by
      apply Finset.prod_congr rfl
      intro w _
      rw [ite_eq_left w.2]
    have hc :
        (∏ w : {w : InfinitePlace K // w.IsComplex},
            if w.1.IsReal then 2 else 1) =
          ∏ _w : {w : InfinitePlace K // w.IsComplex}, 1 := by
      apply Finset.prod_congr rfl
      intro w _
      rw [ite_eq_right
        (InfinitePlace.not_isReal_iff_isComplex.mpr w.2)]
    rw [hr, hc]
    simp [InfinitePlace.nrRealPlaces]
  · simp [hn]

/-- The archimedean signature calculation used together with the finite
product formula.  If `K` contains a primitive `n`-th root with `n > 2`,
it has no real places; the remaining cases are `n = 1, 2`. -/
theorem prod_infinitePlace_nthPowerIndex_mul_natDegree
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (∏ w : InfinitePlace K,
        if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
        (n : ℕ) ^ Module.finrank ℚ K =
      (n : ℕ) ^
        (2 * Fintype.card (InfinitePlace K)) := by
  classical
  have harch :=
    prod_infinitePlace_nthPowerIndex (K := K) n
  obtain ⟨ζ, hζ⟩ := hmu
  have hζprim : IsPrimitiveRoot ζ (n : ℕ) :=
    (mem_primitiveRoots n.pos).mp hζ
  have hsignature :=
    InfinitePlace.card_add_two_mul_card_eq_rank K
  have hplaces :=
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  by_cases hlarge : 2 < (n : ℕ)
  · have hreal :
        InfinitePlace.nrRealPlaces K = 0 :=
      InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
        hlarge hζprim
    rw [hreal, zero_add] at hsignature hplaces
    have hdegree :
        Module.finrank ℚ K =
          2 * Fintype.card (InfinitePlace K) := by
      omega
    rw [harch, hreal, hdegree]
    simp
  · have hnle : (n : ℕ) ≤ 2 :=
      Nat.le_of_not_gt hlarge
    have hnpos : 0 < (n : ℕ) := n.pos
    have hone_or_two :
        (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by
      omega
    rcases hone_or_two with hone | htwo
    · have hn : n = (1 : ℕ+) := Subtype.ext hone
      subst n
      rw [harch]
      simp
    · have hn : n = (2 : ℕ+) := Subtype.ext htwo
      subst n
      rw [harch]
      rw [ite_eq_left (by decide :
        Even (((2 : ℕ+) : ℕ)))]
      change
        2 ^ InfinitePlace.nrRealPlaces K *
            2 ^ Module.finrank ℚ K =
          2 ^ (2 * Fintype.card (InfinitePlace K))
      rw [← pow_add]
      congr 1
      omega

/-- The middle term of the supported exact sequence has cardinality
`n^(2s)`, where `s` is the number of infinite places plus the number of
finite places in `S`. -/
theorem card_supportedIdeleQuotient_eq_power_two_totalPlaceCard
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S) :
    Nat.card
        (IdeleGroup.supportedAt
              (K := K)
              (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup
            (K := K) n S T) =
      (n : ℕ) ^
        (2 * totalPlaceCard (K := K) S) := by
  have hfinite :
      (∏ v : ↥S,
          (n : ℕ) *
            ((n : ℕ) *
              finitePlaceNthPowerDefect
                (K := K) n v.1)) =
        (n : ℕ) ^ (2 * S.card) *
          (n : ℕ) ^ Module.finrank ℚ K := by
    calc
      (∏ v : ↥S,
          (n : ℕ) *
            ((n : ℕ) *
              finitePlaceNthPowerDefect
                (K := K) n v.1)) =
          ∏ v : ↥S,
            (n : ℕ) ^ 2 *
              finitePlaceNthPowerDefect
                (K := K) n v.1 := by
        apply Finset.prod_congr rfl
        intro v _
        ring
      _ =
          (∏ _v : ↥S, (n : ℕ) ^ 2) *
            ∏ v : ↥S,
              finitePlaceNthPowerDefect
                (K := K) n v.1 := by
        rw [Finset.prod_mul_distrib]
      _ = _ := by
        rw [
          prod_finitePlaceNthPowerDefect
            (K := K) n S hS]
        simp [pow_mul]
  rw [
    card_supportedIdeleQuotient_eq_localPowerIndexProduct
      (K := K) n hmu S T,
    hfinite]
  calc
    ((∏ w : InfinitePlace K,
        if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
          ((n : ℕ) ^ (2 * S.card) *
            (n : ℕ) ^ Module.finrank ℚ K)) =
        ((∏ w : InfinitePlace K,
            if w.IsReal ∧ Even (n : ℕ) then 2 else 1) *
          (n : ℕ) ^ Module.finrank ℚ K) *
            (n : ℕ) ^ (2 * S.card) := by
      ac_rfl
    _ =
        (n : ℕ) ^
            (2 * Fintype.card (InfinitePlace K)) *
          (n : ℕ) ^ (2 * S.card) := by
      rw [
        prod_infinitePlace_nthPowerIndex_mul_natDegree
          (K := K) n hmu]
    _ =
        (n : ℕ) ^
          (2 * totalPlaceCard (K := K) S) := by
      rw [← pow_add]
      congr 1
      unfold totalPlaceCard
      omega


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.SupportedPrincipalQuotient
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
# Supported principal ideles and the idele-class quotient

This file identifies supported principal ideles with the corresponding
`S`-unit group and derives the exact-sequence cardinal identities.
-/

open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- Principal ideles lying in `I_K^{S ∪ T}`, expressed as a subgroup of
the supported idele group. -/
def supportedPrincipalIdeleSubgroup
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :=
  (IdeleGroup.principalSubgroup K).comap
    (IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))).subtype

/-- The diagonal map identifies the `(S ∪ T)`-units with the principal
ideles lying in `I_K^{S ∪ T}`. -/
noncomputable def sUnitEquivSupportedPrincipalIdeleSubgroup
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) (S ∪ T) ≃*
      supportedPrincipalIdeleSubgroup (K := K) S T := by
  let f :
      SUnitGroup (K := K) (S ∪ T) →*
        supportedPrincipalIdeleSubgroup (K := K) S T :=
    { toFun := fun x => by
        have hsupp :
            IdeleGroup.principalIdele K (x : Kˣ) ∈
              IdeleGroup.supportedAt
                (K := K)
                (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
          simpa only [Finset.coe_union] using
            (_root_.principalIdele_mem_supportedAt_iff_sUnit
              (L := K) (S ∪ T) (x : Kˣ)).2 x.property
        refine ⟨⟨IdeleGroup.principalIdele K (x : Kˣ), hsupp⟩, ?_⟩
        exact ⟨(x : Kˣ), rfl⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        simp
      map_mul' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        simp }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply IdeleGroup.principalIdele_injective K
    have h :=
      congrArg
        (fun z :
          supportedPrincipalIdeleSubgroup (K := K) S T =>
            ((z :
                IdeleGroup.supportedAt
                  (K := K)
                  (S ∪ T :
                    Set (HeightOneSpectrum (𝓞 K)))) :
              IdeleGroup K))
        hxy
    exact h
  · intro y
    obtain ⟨x, hx⟩ := y.property
    have hsupp :
        IdeleGroup.principalIdele K x ∈
          IdeleGroup.supportedAt
            (K := K)
            (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) := by
      rw [hx]
      exact y.1.property
    have hxS : x ∈ SUnitGroup (K := K) (S ∪ T) := by
      apply
        (_root_.principalIdele_mem_supportedAt_iff_sUnit
          (L := K) (S ∪ T) x).1
      simpa only [Finset.coe_union] using hsupp
    refine ⟨⟨x, hxS⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hx

/-- The supported-principal-idele equivalence has underlying idele equal
to the principal idele of the original `S`-unit. -/
@[simp]
theorem sUnitEquivSupportedPrincipalIdeleSubgroup_coe
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (x : SUnitGroup (K := K) (S ∪ T)) :
    (((sUnitEquivSupportedPrincipalIdeleSubgroup
          (K := K) S T x :
        supportedPrincipalIdeleSubgroup (K := K) S T) :
      IdeleGroup.supportedAt
        (K := K)
        (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :
      IdeleGroup K) =
        IdeleGroup.principalIdele K (x : Kˣ) :=
  rfl

/-- Under the preceding diagonal equivalence, this is the subgroup of
`(S ∪ T)`-units whose principal ideles belong to `h(S,T)`. -/
def sUnitPrincipalIdelePowerSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (SUnitGroup (K := K) (S ∪ T)) :=
  (principalIdelePowerLocalUnitSubgroup (K := K) n S T).comap
    (SUnitGroup (K := K) (S ∪ T)).subtype

/-- The diagonal equivalence carries the principal part of `h(S,T)`
to the intersection of `h(S,T)` with the supported principal ideles. -/
theorem sUnitPrincipalIdelePowerSubgroup_map
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (sUnitPrincipalIdelePowerSubgroup (K := K) n S T).map
        (sUnitEquivSupportedPrincipalIdeleSubgroup
          (K := K) S T).toMonoidHom =
      (supportedIdelePowerLocalUnitSubgroup
        (K := K) n S T).subgroupOf
          (supportedPrincipalIdeleSubgroup (K := K) S T) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' :
      IdeleGroup.principalIdele K (y : Kˣ) ∈
        idelePowerLocalUnitSubgroup (K := K) n S T := by
      exact hy
    show
      (((sUnitEquivSupportedPrincipalIdeleSubgroup
            (K := K) S T y :
          supportedPrincipalIdeleSubgroup (K := K) S T) :
        IdeleGroup.supportedAt
          (K := K)
          (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :
        IdeleGroup K) ∈
          idelePowerLocalUnitSubgroup (K := K) n S T
    rw [sUnitEquivSupportedPrincipalIdeleSubgroup_coe]
    exact hy'
  · intro hx
    let e :=
      sUnitEquivSupportedPrincipalIdeleSubgroup
        (K := K) S T
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    have hx' :
        e (e.symm x) ∈
          (supportedIdelePowerLocalUnitSubgroup
            (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T) := by
      rw [e.apply_symm_apply]
      exact hx
    change
      IdeleGroup.principalIdele K ((e.symm x : _) : Kˣ) ∈
        idelePowerLocalUnitSubgroup (K := K) n S T
    have hxIdele :
        (((e (e.symm x) :
              supportedPrincipalIdeleSubgroup (K := K) S T) :
            IdeleGroup.supportedAt
              (K := K)
              (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :
          IdeleGroup K) ∈
            idelePowerLocalUnitSubgroup (K := K) n S T := by
      exact hx'
    rw [sUnitEquivSupportedPrincipalIdeleSubgroup_coe] at hxIdele
    exact hxIdele

/-- The left term in the supported exact sequence, expressed as the
actual quotient of `(S ∪ T)`-units satisfying the principal
`h(S,T)`-condition. -/
noncomputable def
    sUnitPrincipalIdelePowerQuotientEquivSupportedPrincipalQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    SUnitGroup (K := K) (S ∪ T) ⧸
        sUnitPrincipalIdelePowerSubgroup (K := K) n S T ≃*
      supportedPrincipalIdeleSubgroup (K := K) S T ⧸
        (supportedIdelePowerLocalUnitSubgroup
          (K := K) n S T).subgroupOf
            (supportedPrincipalIdeleSubgroup (K := K) S T) :=
  QuotientGroup.congr
    (sUnitPrincipalIdelePowerSubgroup (K := K) n S T)
    ((supportedIdelePowerLocalUnitSubgroup
      (K := K) n S T).subgroupOf
        (supportedPrincipalIdeleSubgroup (K := K) S T))
    (sUnitEquivSupportedPrincipalIdeleSubgroup
      (K := K) S T)
    (sUnitPrincipalIdelePowerSubgroup_map
      (K := K) n S T)

/-- Cardinal form of the diagonal identification of the left term in
the supported exact sequence. -/
theorem card_supportedPrincipalQuotient_eq_sUnitPrincipalQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
        (supportedPrincipalIdeleSubgroup (K := K) S T ⧸
          (supportedIdelePowerLocalUnitSubgroup
            (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T)) =
      Nat.card
        (SUnitGroup (K := K) (S ∪ T) ⧸
          sUnitPrincipalIdelePowerSubgroup (K := K) n S T) :=
  Nat.card_congr
    (sUnitPrincipalIdelePowerQuotientEquivSupportedPrincipalQuotient
      (K := K) n S T).symm.toEquiv

/-- The denominator in the supported realization of
`C_K/C_K(S,T)`: it is generated by `h(S,T)` and the principal ideles
which are supported at `S ∪ T`. -/
def supportedIdeleClassPowerDenominator
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))) :=
  supportedIdelePowerLocalUnitSubgroup (K := K) n S T ⊔
    supportedPrincipalIdeleSubgroup (K := K) S T

section SupportedClassQuotient

local instance supportedClassQuotient_isMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The natural map from supported ideles to
`C_K/C_K(S,T)`. -/
def supportedIdeleToClassPowerQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) →*
      IdeleClassPowerLocalUnitQuotient (K := K) n S T :=
  (QuotientGroup.mk'
      (ideleClassPowerLocalUnitSubgroup (K := K) n S T)).comp
    ((QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)).comp
      (IdeleGroup.supportedAt
        (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))).subtype)

/-- The kernel of the supported class-quotient map is precisely the
subgroup generated by `h(S,T)` and the supported principal ideles. -/
theorem supportedIdeleToClassPowerQuotient_ker
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    (supportedIdeleToClassPowerQuotient
      (K := K) n S T).ker =
      supportedIdeleClassPowerDenominator (K := K) n S T := by
  let U :=
    IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))
  let H :=
    supportedIdelePowerLocalUnitSubgroup (K := K) n S T
  let P := supportedPrincipalIdeleSubgroup (K := K) S T
  ext x
  rw [MonoidHom.mem_ker]
  change
    QuotientGroup.mk'
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) (x : IdeleGroup K)) = 1 ↔
      x ∈ H ⊔ P
  constructor
  · intro hx
    have hxClass :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (x : IdeleGroup K) ∈
          ideleClassPowerLocalUnitSubgroup (K := K) n S T :=
      (QuotientGroup.eq_one_iff _).mp hx
    rcases hxClass with ⟨h, hh, heq⟩
    have hhU :
        h ∈ U :=
      idelePowerLocalUnitSubgroup_le_supportedAt
        (K := K) n S T hh
    let hU : U := ⟨h, hhU⟩
    have hpDiv :
        (x : IdeleGroup K) / h ∈
          IdeleGroup.principalSubgroup K := by
      have hpInv :
          h / (x : IdeleGroup K) ∈
            IdeleGroup.principalSubgroup K :=
        (QuotientGroup.eq_iff_div_mem).mp heq
      simpa [div_eq_mul_inv, mul_comm] using
        (IdeleGroup.principalSubgroup K).inv_mem hpInv
    let pU : U := x / hU
    have hpU : pU ∈ P := by
      exact hpDiv
    apply Subgroup.mem_sup.mpr
    refine ⟨hU, hh, pU, hpU, ?_⟩
    simp [pU]
  · intro hx
    apply (QuotientGroup.eq_one_iff _).mpr
    rcases Subgroup.mem_sup.mp hx with
      ⟨h, hh, p, hp, rfl⟩
    have hhClass :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (h : IdeleGroup K) ∈
          ideleClassPowerLocalUnitSubgroup (K := K) n S T := by
      exact ⟨(h : IdeleGroup K), hh, rfl⟩
    have hpOne :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (p : IdeleGroup K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hp
    have hmul :
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            ((h * p : U) : IdeleGroup K) =
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (h : IdeleGroup K) *
            QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (p : IdeleGroup K) := by
      simp
    rw [hmul, hpOne]
    exact
      (ideleClassPowerLocalUnitSubgroup (K := K) n S T).mul_mem
        hhClass
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T).one_mem

/-- If `S ∪ T` is sufficiently large, every class modulo `C_K(S,T)`
has a supported representative. -/
theorem supportedIdeleToClassPowerQuotient_surjective
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Function.Surjective
      (supportedIdeleToClassPowerQuotient
        (K := K) n S T) := by
  intro q
  refine q.inductionOn' ?_
  intro c
  refine c.inductionOn' ?_
  intro a
  have ha :
      a ∈
        IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⊔
            IdeleGroup.principalSubgroup K := by
    rw [hLarge]
    exact Subgroup.mem_top a
  rcases Subgroup.mem_sup.mp ha with
    ⟨u, hu, p, hp, hup⟩
  refine ⟨⟨u, hu⟩, ?_⟩
  change
    QuotientGroup.mk'
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) u) =
      QuotientGroup.mk'
        (ideleClassPowerLocalUnitSubgroup (K := K) n S T)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)
  rw [← hup, map_mul]
  have hpOne :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) p = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hp
  rw [hpOne]
  simp

/-- Supported realization of the idele-class index quotient. -/
noncomputable def
    supportedIdeleClassPowerQuotientEquiv
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    IdeleGroup.supportedAt
          (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⧸
        supportedIdeleClassPowerDenominator (K := K) n S T ≃*
      IdeleClassPowerLocalUnitQuotient (K := K) n S T :=
  (QuotientGroup.quotientMulEquivOfEq
      (supportedIdeleToClassPowerQuotient_ker
        (K := K) n S T).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (supportedIdeleToClassPowerQuotient
        (K := K) n S T)
      (supportedIdeleToClassPowerQuotient_surjective
        (K := K) n S T hLarge))

/-- Cardinal form of the supported realization of
`[C_K:C_K(S,T)]`. -/
theorem card_ideleClassPowerLocalUnitQuotient_eq_supported
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
        (IdeleClassPowerLocalUnitQuotient (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdeleClassPowerDenominator (K := K) n S T) :=
  Nat.card_congr
    (supportedIdeleClassPowerQuotientEquiv
      (K := K) n S T hLarge).symm.toEquiv

end SupportedClassQuotient

/-- The cardinal identity furnished by the supported exact sequence:

`1 → (I_K^{S∪T} ∩ Kˣ)/(h(S,T) ∩ Kˣ)
   → I_K^{S∪T}/h(S,T)
   → I_K^{S∪T}Kˣ/h(S,T)Kˣ → 1`.

The first factor is written intrinsically as the relative index of
`h(S,T)` in the supported principal ideles. -/
theorem card_supportedPrincipalQuotient_mul_card_supportedClassQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Nat.card
          (supportedPrincipalIdeleSubgroup (K := K) S T ⧸
            (supportedIdelePowerLocalUnitSubgroup (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T)) *
        Nat.card
          (IdeleGroup.supportedAt
                (K := K) (S ∪ T :
                  Set (HeightOneSpectrum (𝓞 K))) ⧸
            supportedIdeleClassPowerDenominator (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) := by
  let U :=
    IdeleGroup.supportedAt
      (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K)))
  let H :=
    supportedIdelePowerLocalUnitSubgroup (K := K) n S T
  let P := supportedPrincipalIdeleSubgroup (K := K) S T
  change
    (H.subgroupOf P).index * (H ⊔ P).index = H.index
  have h :=
    Subgroup.relIndex_mul_index
      (H := H) (K := H ⊔ P) le_sup_left
  rw [Subgroup.relIndex_sup_left P H] at h
  exact h

/-- The exact-sequence cardinal identity with the right-hand term
identified with the actual idele-class quotient `C_K/C_K(S,T)`. -/
theorem card_supportedPrincipalQuotient_mul_card_ideleClassQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
          (supportedPrincipalIdeleSubgroup (K := K) S T ⧸
            (supportedIdelePowerLocalUnitSubgroup (K := K) n S T).subgroupOf
              (supportedPrincipalIdeleSubgroup (K := K) S T)) *
        Nat.card
          (IdeleClassPowerLocalUnitQuotient (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) := by
  rw [
    card_ideleClassPowerLocalUnitQuotient_eq_supported
      (K := K) n S T hLarge]
  exact
    card_supportedPrincipalQuotient_mul_card_supportedClassQuotient
      (K := K) n S T

/-- The exact-sequence identity in intrinsic `S`-unit notation. -/
theorem card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hLarge :
      IdeleGroup.supportedAt
            (K := K) (S ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
          (SUnitGroup (K := K) (S ∪ T) ⧸
            sUnitPrincipalIdelePowerSubgroup (K := K) n S T) *
        Nat.card
          (IdeleClassPowerLocalUnitQuotient (K := K) n S T) =
      Nat.card
        (IdeleGroup.supportedAt
              (K := K) (S ∪ T :
                Set (HeightOneSpectrum (𝓞 K))) ⧸
          supportedIdelePowerLocalUnitSubgroup (K := K) n S T) := by
  rw [
    ← card_supportedPrincipalQuotient_eq_sUnitPrincipalQuotient
      (K := K) n S T]
  exact
    card_supportedPrincipalQuotient_mul_card_ideleClassQuotient
      (K := K) n S T hLarge


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.PrimePowerKummerIndex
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
# Prime-power Kummer norm index

This file combines the supported local index, principal-ideles exact sequence,
and norm containment to prove the prime-power Kummer norm-index theorem.
-/

open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- The actual exact-sequence product after evaluating the middle local
power quotient as `n^(2s)`. -/
theorem card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient_eq_power_two_totalPlaceCard
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hS :
      ∀ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          v ∈ S)
    (hLarge :
      IdeleGroup.supportedAt
            (K := K)
            (S ∪ T :
              Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤) :
    Nat.card
          (SUnitGroup (K := K) (S ∪ T) ⧸
            sUnitPrincipalIdelePowerSubgroup
              (K := K) n S T) *
        Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S T) =
      (n : ℕ) ^
        (2 * totalPlaceCard (K := K) S) := by
  rw [
    card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient
      (K := K) n S T hLarge,
    card_supportedIdeleQuotient_eq_power_two_totalPlaceCard
      (K := K) n hmu S T hS]

/-- The class-quotient calculation for the Kummer-selected prime set.
The localization equality identifies the left term of the exact sequence
with the canonical `n`-th-power quotient of the `(S' ∪ T)`-unit group;
all support and divisibility hypotheses are derived from the prescribed
seed `S`. -/
theorem
    card_ideleClassPowerLocalUnitQuotient_eq_finrank_sUnitKummerPrimeSet
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    [IsMulCommutative Gal(E/K)]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (r : ℕ)
    (eG :
      Gal(E/K) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let hnK : ((n : ℕ) : K) ≠ 0 := by
      exact_mod_cast n.ne_zero
    let nUnit : Kˣ :=
      Units.mk0 ((n : ℕ) : K) hnK
    let S₀ :=
      (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
        chosenUnitFiniteSupport (K := K) nUnit
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' T) =
      Module.finrank K E := by
  classical
  dsimp only
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ :=
    Units.mk0 ((n : ℕ) : K) hnK
  let S₀ :=
    (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
      chosenUnitFiniteSupport (K := K) nUnit
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S₀
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S₀
  let hST : Disjoint S' T :=
    (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S₀).symm
  change
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' T) =
      Module.finrank K E
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have hr :
      r ≤ totalPlaceCard (K := K) S' := by
    simpa only [S'] using
      galoisRank_le_totalPlaceCard_enlargedS
        (K := K) (Omega := Omega) E n hnOne hmu
        r eG S₀
  have hTcard :
      T.card =
        totalPlaceCard (K := K) S' - r := by
    simpa only [T, S', sUnitKummerPrimeCount] using
      sUnitKummerPrimeSet_card
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
  have hDoubleSub :
      2 * totalPlaceCard (K := K) S' - r =
        totalPlaceCard (K := K) S' +
          (totalPlaceCard (K := K) S' - r) := by
    rw [two_mul]
    exact Nat.add_sub_assoc hr _
  have hTotal :
      totalPlaceCard (K := K) (S' ∪ T) =
        2 * totalPlaceCard (K := K) S' - r := by
    change
      Fintype.card (InfinitePlace K) + (S' ∪ T).card =
        2 * totalPlaceCard (K := K) S' - r
    rw [Finset.card_union_of_disjoint hST, hTcard, hDoubleSub]
    unfold totalPlaceCard
    simp only [Nat.add_assoc]
  have hPrincipal :=
    principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowersInField_sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  dsimp only at hPrincipal
  change
    principalIdelePowerLocalUnitSubgroup
        (K := K) n S' T =
      sUnitNthPowersInField
        (K := K) n (S' ∪ T) at hPrincipal
  have hDen :
      sUnitPrincipalIdelePowerSubgroup
          (K := K) n S' T =
        (powMonoidHom (n : ℕ) :
          SUnitGroup (K := K) (S' ∪ T) →*
            SUnitGroup (K := K) (S' ∪ T)).range := by
    rw [sUnitPrincipalIdelePowerSubgroup, hPrincipal,
      sUnitNthPowersInField]
    exact
      Subgroup.comap_map_eq_self_of_injective
        (SUnitGroup
          (K := K) (S' ∪ T)).subtype_injective _
  have hLeft :
      Nat.card
          (SUnitGroup (K := K) (S' ∪ T) ⧸
            sUnitPrincipalIdelePowerSubgroup
              (K := K) n S' T) =
        (n : ℕ) ^
          (2 * totalPlaceCard (K := K) S' - r) := by
    rw [hDen,
      card_sUnit_nthPowerQuotient
        (K := K) (S' ∪ T) n hmu,
      hTotal]
  have hDiv :
      ∀ w : HeightOneSpectrum (𝓞 K),
        w.asIdeal ∣
            Ideal.span {((n : ℕ) : 𝓞 K)} →
          w ∈ S' := by
    intro w hwDvd
    have hnValLt :
        w.valuation K ((n : ℕ) : K) < 1 := by
      simpa using
        (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_dvd
          (K := K) w ((n : ℕ) : 𝓞 K)).2 hwDvd
    have hwSupport :
        w ∈ chosenUnitFiniteSupport (K := K) nUnit := by
      by_contra hwNotSupport
      have hnUnitVal :
          w.valuation K (nUnit : K) = 1 :=
        (mem_SUnitGroup_iff
          (K := K)
          (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
            (mem_sUnitGroup_chosenUnitFiniteSupport
              (K := K) nUnit)
            w hwNotSupport
      have hnValEq :
          w.valuation K ((n : ℕ) : K) = 1 := by
        change w.valuation K ((n : ℕ) : K) = 1 at hnUnitVal
        exact hnUnitVal
      exact (ne_of_lt hnValLt) hnValEq
    exact
      subset_enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀
        (Finset.mem_union_right _ hwSupport)
  have hCanonical :
      (IdeleGroup.sufficientlyLargeFiniteSet (K := K) :
          Set (HeightOneSpectrum (𝓞 K))) ⊆
        (S₀ : Set (HeightOneSpectrum (𝓞 K))) := by
    intro w hw
    exact
      Finset.mem_union_left _
        (Finset.mem_union_right _ hw)
  have hS₀ :
      IdeleGroup.supportedAt
            (K := K) (S₀ : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    apply top_unique
    rw [
      ← IdeleGroup.supportedAt_sup_principalSubgroup_eq_top
        (K := K)]
    exact
      sup_le_sup
        (IdeleGroup.supportedAt_mono
          (K := K) hCanonical)
        le_rfl
  have hLargeS' :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sup_principalSubgroup_eq_top_of_enlargeByRadicalSupport
        (K := K) (L := E) n hmu S₀ hS₀
  have hLarge :
      IdeleGroup.supportedAt
            (K := K)
            (S' ∪ T : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    apply top_unique
    rw [← hLargeS']
    exact
      sup_le_sup
          (IdeleGroup.supportedAt_mono
            (K := K) (by
              intro w hw
              exact Or.inl hw))
        le_rfl
  have hProduct :=
    card_sUnitPrincipalQuotient_mul_card_ideleClassQuotient_eq_power_two_totalPlaceCard
      (K := K) n hmu S' T hDiv hLarge
  rw [hLeft] at hProduct
  have hr2 :
      r ≤ 2 * totalPlaceCard (K := K) S' := by
    omega
  have hPow :
      (n : ℕ) ^
          (2 * totalPlaceCard (K := K) S') =
        (n : ℕ) ^
            (2 * totalPlaceCard (K := K) S' - r) *
          (n : ℕ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr2]
  have hClassCard :
      Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' T) =
        (n : ℕ) ^ r := by
    exact
      Nat.eq_of_mul_eq_mul_left
        (pow_pos n.pos
          (2 * totalPlaceCard (K := K) S' - r))
        (hProduct.trans hPow)
  calc
    Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' T) =
        (n : ℕ) ^ r :=
      hClassCard
    _ = Nat.card Gal(E/K) := by
      symm
      rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
      simp
    _ = Module.finrank K E :=
      IsGalois.card_aut_eq_finrank K E

/-- Separable-closure realization of the norm-index calculation for a
prime-power Kummer extension presented as an intermediate field.  This
form is useful when the extension is already constructed inside a fixed
separable closure. -/
theorem
    ideleClassNorm_index_eq_finrank_primePowerKummer_intermediateField
    {Omega : Type} [Field Omega] [Algebra K Omega]
    [IsSepClosure K Omega]
    (E : IntermediateField K Omega)
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (eG :
      Gal(E/K) ≃*
        (Fin 1 → Multiplicative (ZMod (n : ℕ)))) :
    letI : NumberField E :=
      NumberField.of_module_finite K E
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index =
      Module.finrank K E := by
  classical
  let _ : NumberField E :=
    NumberField.of_module_finite K E
  let eCyclic :
      Gal(E/K) ≃* Multiplicative (ZMod (n : ℕ)) :=
    eG.trans
      (MulEquiv.piUnique
        (fun _ : Fin 1 =>
          Multiplicative (ZMod (n : ℕ))))
  let : IsCyclic Gal(E/K) :=
    eCyclic.isCyclic.mpr inferInstance
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    _root_.ideleClassHerbrandSupport
      (K := K) (L := E)
  let hnK : ((n : ℕ) : K) ≠ 0 := by
    exact_mod_cast n.ne_zero
  let nUnit : Kˣ :=
    Units.mk0 ((n : ℕ) : K) hnK
  let S₀ :=
    (S ∪ IdeleGroup.sufficientlyLargeFiniteSet (K := K)) ∪
      chosenUnitFiniteSupport (K := K) nUnit
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S₀
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn 1 eG S₀
  have hClassCard :=
    card_ideleClassPowerLocalUnitQuotient_eq_finrank_sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn 1 eG S
  dsimp only at hClassCard
  change
    Nat.card
        (IdeleClassPowerLocalUnitQuotient
          (K := K) n S' T) =
      Module.finrank K E at hClassCard
  have hT :
      ∀ w, w ∈ T →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := E) w := by
    intro w hw
    apply
      finitePlaceSplitsCompletely_of_mem_sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn 1 eG S₀ w
    simpa only [T] using hw
  have hAway :
      ∀ w, w ∉ S' ∪ T →
        _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := E) w := by
    intro w hwAway
    apply
      _root_.GlobalClassFieldTheory.Cohomology.chosenFinitePlaceIsUnramified_of_notMem_ideleClassHerbrandSupport
    intro hwSupport
    have hwS : w ∈ S := by
      simpa only [S] using hwSupport
    have hwS₀ : w ∈ S₀ :=
      Finset.mem_union_left _
        (Finset.mem_union_left _ hwS)
    have hwS' : w ∈ S' :=
      subset_enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S₀ hwS₀
    exact hwAway (Finset.mem_union_left T hwS')
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have harch :
      Even (n : ℕ) ∨
        ∀ w : InfinitePlace K, ¬ w.IsReal := by
    by_cases hnEven : Even (n : ℕ)
    · exact Or.inl hnEven
    · refine Or.inr ?_
      have hnNeTwo : (n : ℕ) ≠ 2 := by
        intro hnTwo
        apply hnEven
        rw [hnTwo]
        decide
      have hnLarge : 2 < (n : ℕ) := by
        omega
      obtain ⟨ζ, hζ⟩ := hmu
      have hζPrim : IsPrimitiveRoot ζ (n : ℕ) :=
        (mem_primitiveRoots n.pos).mp hζ
      have hRealZero :
          InfinitePlace.nrRealPlaces K = 0 :=
        InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
          hnLarge hζPrim
      intro w hwReal
      have hRealPos :
          0 < InfinitePlace.nrRealPlaces K :=
        Fintype.card_pos_iff.mpr ⟨⟨w, hwReal⟩⟩
      omega
  have hSub :
      ideleClassPowerLocalUnitSubgroup
          (K := K) n S' T ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range :=
    ideleClassPowerLocalUnitSubgroup_le_ideleClassNorm_range
      (K := K) (L := E) n 1 eG S' T
      harch hT hAway
  have hPowerIndex :
      (ideleClassPowerLocalUnitSubgroup
          (K := K) n S' T).index =
        Module.finrank K E := by
    rw [Subgroup.index_eq_card]
    change
      Nat.card
          (IdeleClassPowerLocalUnitQuotient
            (K := K) n S' T) =
        Module.finrank K E
    exact hClassCard
  have hIndexDvd :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index ∣
        (ideleClassPowerLocalUnitSubgroup
          (K := K) n S' T).index :=
    Subgroup.index_dvd_of_le hSub
  have hDvd :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index ∣
        Module.finrank K E := by
    simpa only [hPowerIndex] using hIndexDvd
  have hUpper :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index ≤
        Module.finrank K E :=
    Nat.le_of_dvd Module.finrank_pos hDvd
  obtain ⟨sigma, hsigma⟩ :=
    IsCyclic.exists_generator (α := Gal(E/K))
  have hLower :
      Module.finrank K E ≤
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index :=
    Cohomology.finrank_le_ideleClassNorm_index
      (K := K) (L := E) sigma hsigma
  exact le_antisymm hUpper hLower

/-- The norm subgroup has index `[E : K]` for an arbitrary prime-power
Kummer extension.  The proof realizes `E` as its field range in a fixed
separable closure, applies the intermediate-field calculation there,
and transports both the norm index and the degree back across the
resulting `K`-algebra equivalence. -/
theorem ideleClassNorm_index_eq_finrank_primePowerKummer
    {E : Type} [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (p v : ℕ) (hp : p.Prime) (hv : 0 < v)
    (hn : (n : ℕ) = p ^ v)
    (eG :
      Gal(E/K) ≃*
        (Fin 1 → Multiplicative (ZMod (n : ℕ)))) :
    letI : NumberField E :=
      NumberField.of_module_finite K E
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index =
      Module.finrank K E := by
  classical
  let : NumberField E :=
    NumberField.of_module_finite K E
  let i : E →ₐ[K] SeparableClosure K :=
    IsSepClosed.lift
  let R : IntermediateField K (SeparableClosure K) :=
    AlgHom.fieldRange i
  let e : E ≃ₐ[K] R :=
    AlgHom.equivFieldRange i
  let _ : FiniteDimensional K R :=
    e.toLinearEquiv.finiteDimensional
  let _ : IsGalois K R :=
    IsGalois.of_algEquiv e
  let _ : NumberField R :=
    NumberField.of_module_finite K R
  let _ : (RelativeIdeleGroup.principalSubgroup K R).Normal :=
    ⟨fun n hn g => by
      have hconj : g * n * g⁻¹ = n := by
        rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hconj]⟩
  let _ : Group (RelativeIdeleGroup.ClassGroup K R) :=
    QuotientGroup.Quotient.group
      (RelativeIdeleGroup.principalSubgroup K R)
  let eG' :
      Gal(R/K) ≃*
        (Fin 1 → Multiplicative (ZMod (n : ℕ))) :=
    (AlgEquiv.autCongr e).symm.trans eG
  have hR :=
    ideleClassNorm_index_eq_finrank_primePowerKummer_intermediateField
      (K := K) (Omega := SeparableClosure K) R n hmu
      p v hp hv hn eG'
  calc
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K E).range.index =
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K R).range.index :=
      (ideleClassNorm_index_algEquiv
        (K := K) e).symm
    _ = Module.finrank K R := hR
    _ = Module.finrank K E :=
      e.toLinearEquiv.finrank_eq.symm


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.CyclicIdeleClassNormIndex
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
# The global class-field axiom

This file proves the cyclic idele-class norm-index formula.  The first
input is the `H⁻¹` calculation for the principal-idele term in

`1 → Lˣ → I_L → C_L → 1`.

For a cyclic extension this term vanishes by Hilbert 90.  The result below
is transported through the actual low-degree Tate comparison and then
through the equivariant identification of `Lˣ` with the subgroup of
principal relative ideles.
-/

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

open CyclicCohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand

/-- Every degree-zero Tate class is annihilated by the order of the
acting group.  For a fixed representative `a`, its group norm is
`a ^ |G|`.  This exponent observation drives the prime-degree descent
step. -/
theorem herbrandH0_pow_card_eq_one
    {G A : Type}
    [Group G] [Fintype G]
    [CommGroup A] [MulDistribMulAction G A]
    (q : HerbrandH0 G A) :
    q ^ Fintype.card G = 1 := by
  refine HerbrandH0.inductionOn
    (motive := fun q : HerbrandH0 G A =>
      q ^ Fintype.card G = 1)
    q ?_
  intro a
  rw [← map_pow, HerbrandH0.mk_eq_one_iff]
  refine ⟨(a : A), ?_⟩
  change (∏ g : G, g • (a : A)) =
    (a : A) ^ Fintype.card G
  calc
    (∏ g : G, g • (a : A)) =
        ∏ _g : G, (a : A) := by
      apply Finset.prod_congr rfl
      intro g _hg
      exact a.property g
    _ = (a : A) ^ Fintype.card G := by
      rw [Finset.prod_const, Finset.card_univ]

/-- Specialization of the exponent calculation to the actual relative
idele class group. -/
theorem ideleClassHerbrandH0_pow_finrank_eq_one
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (q :
      letI :=
        RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
      HerbrandH0 (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    q ^ Module.finrank K L = 1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  rw [← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card]
  exact herbrandH0_pow_card_eq_one q

section NormQuotientCommutativity

local instance cyclicNormBase_isMulCommutative
    (A : Type) [Field A] [NumberField A] :
    IsMulCommutative (IdeleClassGroup A) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The concrete class-norm quotient `C_K / N C_L` has exponent dividing
`[L:K]`. -/
theorem ideleClassNormQuotient_pow_finrank_eq_one
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (q : RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) :
    q ^ Module.finrank K L = 1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let e :=
    RelativeIdeleGroup.Cohomology.ideleClassHerbrandH0EquivNormQuotient K L
  have h :=
    ideleClassHerbrandH0_pow_finrank_eq_one K L (e.symm q)
  simpa only [map_pow, e.apply_symm_apply, map_one] using
    congrArg e h

/-- If a commutative group has exponent dividing `p`, then every
`d`-power map with `d` coprime to `p` is injective.  In the prime-degree
argument, `p` is the extension degree and `d` is the roots-of-unity
base-change degree. -/
theorem pow_injective_of_exponent_of_coprime
    {A : Type} [CommGroup A]
    (p d : ℕ)
    (hexponent : ∀ x : A, x ^ p = 1)
    (hcoprime : d.Coprime p) :
    Function.Injective (fun x : A => x ^ d) := by
  intro x y hxy
  change x ^ d = y ^ d at hxy
  have hdpow : (x * y⁻¹) ^ d = 1 := by
    calc
      (x * y⁻¹) ^ d = x ^ d * (y ^ d)⁻¹ := by
        rw [mul_pow, inv_pow]
      _ = 1 := by rw [hxy, mul_inv_cancel]
  have horder_d : orderOf (x * y⁻¹) ∣ d :=
    orderOf_dvd_of_pow_eq_one hdpow
  have horder_p : orderOf (x * y⁻¹) ∣ p :=
    orderOf_dvd_of_pow_eq_one (hexponent (x * y⁻¹))
  have horder_gcd :
      orderOf (x * y⁻¹) ∣ Nat.gcd d p :=
    Nat.dvd_gcd horder_d horder_p
  rw [hcoprime.gcd_eq_one] at horder_gcd
  have hxy_one : x * y⁻¹ = 1 :=
    orderOf_eq_one_iff.mp (Nat.dvd_one.mp horder_gcd)
  exact mul_inv_eq_one.mp hxy_one

/-- On the actual class-norm quotient, every power coprime to the
extension degree is injective. -/
theorem ideleClassNormQuotient_pow_injective_of_coprime
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (d : ℕ)
    (hd : d.Coprime (Module.finrank K L)) :
    Function.Injective
      (fun q : RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L => q ^ d) := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let e :=
    RelativeIdeleGroup.Cohomology.ideleClassHerbrandH0EquivNormQuotient K L
  have hpow :
      Function.Injective
        (fun x : HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup.ClassGroup K L) =>
          x ^ d) :=
    pow_injective_of_exponent_of_coprime
      (A := HerbrandH0 (L ≃ₐ[K] L) (RelativeIdeleGroup.ClassGroup K L))
      (Module.finrank K L) d
      (ideleClassHerbrandH0_pow_finrank_eq_one K L) hd
  intro x y hxy
  apply e.symm.injective
  apply hpow
  exact
    ((map_pow e.symm x d).symm.trans (congrArg e.symm hxy)).trans
      (map_pow e.symm y d)

/-- Source-producing form of the roots-of-unity base-change step.  For a
pushout square `N = M ⊗[K] L`, if `[M:K]` is coprime
to `[L:K]`, the induced map

`C_K / N_{L/K}C_L → C_M / N_{N/M}C_N`

is injective.  The target is expressed in the fixed-bottom-field tower
model, so no unproved identification `𝔸_K ⊗_K M ≃ 𝔸_M` is assumed. -/
theorem pushoutNormQuotientMap_injective_of_coprime
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K L]
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    Function.Injective
      (pushoutNormQuotientMap K M L N) :=
  pushoutNormQuotientMap_injective_of_pow_injective
    K M L N
    (ideleClassNormQuotient_pow_injective_of_coprime
      K L (Module.finrank K M) hcoprime)

section IntermediateNormQuotientCommutativity

local instance cyclicNormRelative_isMulCommutative
    (A B : Type) [Field A] [NumberField A] [Field B] [Algebra A B] :
    IsMulCommutative (RelativeIdeleGroup.ClassGroup A B) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The pushout map with its target changed from the fixed-bottom tower
presentation to the actual norm quotient `C_M / N_{N/M} C_N`.

Only the Galois hypothesis on the auxiliary extension `M/K` is needed
for this last comparison. -/
noncomputable def actualPushoutNormQuotientMap
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K M] :
    RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L →
      RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N :=
  fun q =>
    intermediateClassNormQuotientBaseChangeMulEquiv
      K M N (pushoutNormQuotientMap K M L N q)

/-- The actual pushout norm-quotient map sends a quotient representative
to the corresponding base-changed representative. -/
@[simp]
theorem actualPushoutNormQuotientMap_mk
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K M]
    (c : IdeleClassGroup K) :
    actualPushoutNormQuotientMap K M L N
        (QuotientGroup.mk'
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range c) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.Cohomology.ideleClassNorm M N).range
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)
          (RelativeIdeleGroup.classInclusion K M c)) := by
  change
    intermediateClassNormQuotientBaseChangeMulEquiv
        K M N
        (pushoutNormQuotientMap K M L N
          (QuotientGroup.mk'
            (RelativeIdeleGroup.classNorm K L).range c)) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.classNorm M N).range
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M)
          (RelativeIdeleGroup.classInclusion K M c))
  rw [pushoutNormQuotientMap_mk,
    intermediateClassNormQuotientBaseChangeMulEquiv_mk]

/-- Actual-target form of the injective roots-of-unity base-change
step. -/
theorem actualPushoutNormQuotientMap_injective_of_coprime
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K L] [IsGalois K M]
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    Function.Injective
      (actualPushoutNormQuotientMap K M L N) := by
  intro x y hxy
  apply
    pushoutNormQuotientMap_injective_of_coprime
      K M L N hcoprime
  apply
    (intermediateClassNormQuotientBaseChangeMulEquiv K M N).injective
  exact hxy

/-- Cardinal consequence with the actual `N/M` norm quotient as
target. -/
theorem ideleClassNormQuotient_card_le_actualPushout
    (K M L N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra K L]
    [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    [Algebra.IsPushout K M L N]
    [FiniteDimensional K M] [FiniteDimensional K L]
    [FiniteDimensional M N] [FiniteDimensional L N]
    [IsGalois K L] [IsGalois K M]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N)]
    (hcoprime :
      (Module.finrank K M).Coprime
        (Module.finrank K L)) :
    Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
      Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) :=
  Nat.card_le_card_of_injective
    (actualPushoutNormQuotientMap K M L N)
    (actualPushoutNormQuotientMap_injective_of_coprime
      K M L N hcoprime)

/-- Prime-degree upper bound.  After adjoining the `p`-th roots of unity,
the prime-power Kummer calculation gives norm index `p` for the concrete
cyclotomic pushout.  Coprimality of the cyclotomic degree then makes the
actual pushout map on norm quotients injective. -/
theorem ideleClassNorm_index_le_prime_of_finrank_eq
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank K L = p) :
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index ≤ p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let M := KummerTheory.PrimeCyclotomicBase K p
  let N := KummerTheory.PrimeCyclotomicPushout K L p
  let : Field N :=
    KummerTheory.primeCyclotomicPushoutField
      K L p hp hdegree
  let : Algebra L N :=
    Algebra.TensorProduct.rightAlgebra
  let : Algebra M N :=
    KummerTheory.primeCyclotomicPushoutAlgebra
      K L p hp hdegree
  let : FiniteDimensional M N :=
    Module.Finite.of_restrictScalars_finite K M N
  let : FiniteDimensional L N :=
    Module.Finite.of_restrictScalars_finite K L N
  let : NumberField N :=
    KummerTheory.primeCyclotomicPushout_numberField
      K L p hp hdegree
  let : IsGalois M N :=
    KummerTheory.primeCyclotomicPushout_isGalois
      K L p hp hdegree
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hTargetIndex :
      (RelativeIdeleGroup.Cohomology.ideleClassNorm M N).range.index = p := by
    calc
      (RelativeIdeleGroup.Cohomology.ideleClassNorm M N).range.index =
          Module.finrank M N := by
        simpa only [M, N, n] using
          (ideleClassNorm_index_eq_finrank_primePowerKummer
            (K := M) (E := N) n
            (KummerTheory.primeCyclotomicBase_primitiveRoots_nonempty
              (K := K) p hp)
            p 1 hp (by omega) (by simp [n])
            (KummerTheory.primeCyclotomicPushoutGalEquivPiZMod
              K L p hp hdegree))
      _ = p :=
        KummerTheory.primeCyclotomicPushout_finrank
          K L p hp hdegree
  have hTargetCard :
      Nat.card
          (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) =
        p := by
    rw [← Subgroup.index_eq_card]
    exact hTargetIndex
  let :
      Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) :=
    Nat.finite_of_card_ne_zero (by
      rw [hTargetCard]
      exact hp.ne_zero)
  rw [Subgroup.index_eq_card]
  calc
    Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
        Nat.card
          (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M N) :=
      ideleClassNormQuotient_card_le_actualPushout
        K M L N
        (KummerTheory.primeCyclotomicBase_finrank_coprime
          (K := K) (L := L) p hp hdegree)
    _ = p := hTargetCard

/-- Actual tower form of the cardinal bound:

`#(C_K / N_{L/K}C_L) ≤
  #(C_M / N_{L/M}C_L) · #(C_K / N_{M/K}C_M)`. -/
theorem ideleClassNormQuotient_card_le_actual_tower_mul
    (K M L : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)] :
    Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
      Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) *
        Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) := by
  let : Finite (RelativeIdeleGroup.ClassNormQuotient M L) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)
    infer_instance
  let : Finite (RelativeIdeleGroup.ClassNormQuotient K M) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)
    infer_instance
  change
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) ≤
      Nat.card (RelativeIdeleGroup.ClassNormQuotient M L) *
        Nat.card (RelativeIdeleGroup.ClassNormQuotient K M)
  let e :=
    intermediateClassNormQuotientBaseChangeMulEquiv
      K M L
  let :
      Finite
        (IntermediateClassNormQuotient K M L) :=
    Finite.of_injective e e.injective
  calc
    Nat.card (RelativeIdeleGroup.ClassNormQuotient K L) ≤
        Nat.card
            (IntermediateClassNormQuotient K M L) *
          Nat.card
            (RelativeIdeleGroup.ClassNormQuotient K M) :=
      ideleClassNormQuotient_card_le_mul K M L
    _ =
        Nat.card (RelativeIdeleGroup.ClassNormQuotient M L) *
          Nat.card
            (RelativeIdeleGroup.ClassNormQuotient K M) := by
      rw [Nat.card_congr e.toEquiv]

end IntermediateNormQuotientCommutativity

/-- Relative-coordinate source for the norm-index calculation. -/
theorem relativeIdeleClassNorm_index_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index =
      Module.finrank K L := by
  classical
  induction hfinrank : Module.finrank K L using
      Nat.strong_induction_on generalizing K L with
  | ind degree ih =>
    by_cases hdegreeOne : Module.finrank K L = 1
    · have hsurjective :
          Function.Surjective
            (RelativeIdeleGroup.Cohomology.ideleClassNorm K L) := by
        intro c
        refine
          ⟨RelativeIdeleGroup.classInclusion K L c, ?_⟩
        calc
          RelativeIdeleGroup.Cohomology.ideleClassNorm K L
                (RelativeIdeleGroup.classInclusion K L c) =
              c ^ Module.finrank K L :=
            ideleClassNorm_classInclusion K L c
          _ = c := by rw [hdegreeOne, pow_one]
      have hRange :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range = ⊤ :=
        MonoidHom.range_eq_top.mpr hsurjective
      rw [hRange, Subgroup.index_top, ← hfinrank, hdegreeOne]
    · have hdegreeLarge :
          1 < Module.finrank K L := by
        have hpositive : 0 < Module.finrank K L :=
          Module.finrank_pos
        omega
      let p :=
        cyclicDegreePrime
          (K := K) (L := L) hdegreeLarge
      let M :=
        cyclicPrimeDegreeIntermediate
          (K := K) (L := L) hdegreeLarge
      let : IsGalois K M :=
        cyclicPrimeDegreeIntermediate_isGalois
          (K := K) (L := L) hdegreeLarge
      let : IsGalois M L :=
        cyclicPrimeDegreeIntermediate_top_isGalois
          (K := K) (L := L) hdegreeLarge
      let : IsCyclic (M ≃ₐ[K] M) :=
        cyclicPrimeDegreeIntermediate_base_isCyclic
          (K := K) (L := L) hdegreeLarge
      let : IsCyclic (L ≃ₐ[M] L) :=
        cyclicPrimeDegreeIntermediate_top_isCyclic
          (K := K) (L := L) hdegreeLarge
      let : NumberField M :=
        NumberField.of_module_finite K M
      have hp : p.Prime := by
        simpa only [p] using
          cyclicDegreePrime_prime
            (K := K) (L := L) hdegreeLarge
      have hBaseDegree :
          Module.finrank K M = p := by
        simpa only [M, p] using
          cyclicPrimeDegreeIntermediate_finrank
            (K := K) (L := L) hdegreeLarge
      have hTopDegree :
          Module.finrank M L =
            Module.finrank K L / p := by
        simpa only [M, p] using
          cyclicPrimeDegreeIntermediate_top_finrank
            (K := K) (L := L) hdegreeLarge
      have hTopLt :
          Module.finrank M L <
            Module.finrank K L := by
        rw [hTopDegree]
        exact
          Nat.div_lt_self Module.finrank_pos hp.one_lt
      have hTopLtDegree :
          Module.finrank M L < degree := by
        exact hTopLt.trans_eq hfinrank
      have hTopIndex :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm M L).range.index =
            Module.finrank M L :=
        ih (Module.finrank M L) hTopLtDegree M L rfl
      have hBaseUpper :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index ≤
            Module.finrank K M := by
        rw [hBaseDegree]
        exact
          ideleClassNorm_index_le_prime_of_finrank_eq
            K M p hp hBaseDegree
      obtain ⟨sigmaM, hsigmaM⟩ :=
        IsCyclic.exists_generator (α := M ≃ₐ[K] M)
      have hBaseLower :
          Module.finrank K M ≤
            (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index :=
        _root_.GlobalClassFieldTheory.Cohomology.finrank_le_ideleClassNorm_index
          (K := K) (L := M) sigmaM hsigmaM
      have hBaseIndex :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index =
            Module.finrank K M :=
        le_antisymm hBaseUpper hBaseLower
      have hTopCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) =
            Module.finrank M L := by
        rw [← Subgroup.index_eq_card]
        exact hTopIndex
      have hBaseCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) =
            Module.finrank K M := by
        rw [← Subgroup.index_eq_card]
        exact hBaseIndex
      let :
          Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) :=
        Nat.finite_of_card_ne_zero (by
          rw [hTopCard]
          exact Nat.ne_of_gt Module.finrank_pos)
      let :
          Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
        Nat.finite_of_card_ne_zero (by
          rw [hBaseCard]
          exact Nat.ne_of_gt Module.finrank_pos)
      have hUpperCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
            Module.finrank K L := by
        calc
          Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
              Nat.card
                  (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) *
                Nat.card
                  (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
            ideleClassNormQuotient_card_le_actual_tower_mul
              K M L
          _ =
              Module.finrank M L *
                Module.finrank K M := by
            rw [hTopCard, hBaseCard]
          _ = Module.finrank K L := by
            rw [Nat.mul_comm,
              Module.finrank_mul_finrank K M L]
      have hUpper :
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index ≤
            Module.finrank K L := by
        rw [Subgroup.index_eq_card]
        exact hUpperCard
      obtain ⟨sigma, hsigma⟩ :=
        IsCyclic.exists_generator (α := L ≃ₐ[K] L)
      have hLower :
          Module.finrank K L ≤
            (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index :=
        _root_.GlobalClassFieldTheory.Cohomology.finrank_le_ideleClassNorm_index
          (K := K) (L := L) sigma hsigma
      exact (le_antisymm hUpper hLower).trans hfinrank

/-- The ordinary idele-class norm has index equal to the degree for every
finite cyclic extension. -/
theorem ideleClassNorm_index_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] :
    (_root_.ideleClassNorm K L).range.index =
      Module.finrank K L := by
  rw [ordinaryIdeleClassNorm_range_eq_relative]
  exact
    relativeIdeleClassNorm_index_eq_finrank_cyclic K L

/-- Finiteness propagation through the actual tower norm-quotient
sequence. -/
theorem relativeIdeleClassNormQuotient_finite_of_actual_tower
    (K M L : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    [IsGalois K M]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)]
    [Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)] :
    Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) := by
  let : IsMulCommutative (RelativeIdeleGroup.ClassGroup K M) :=
    ⟨⟨fun a b => mul_comm a b⟩⟩
  let : Finite (RelativeIdeleGroup.ClassNormQuotient M L) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L)
    infer_instance
  let : Finite (RelativeIdeleGroup.ClassNormQuotient K M) := by
    change
      Finite
        (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M)
    infer_instance
  change Finite (RelativeIdeleGroup.ClassNormQuotient K L)
  let e :=
    intermediateClassNormQuotientBaseChangeMulEquiv
      K M L
  let :
      Finite
        (IntermediateClassNormQuotient K M L) :=
    Finite.of_injective e e.injective
  let f :=
    intermediateToCompositeNormQuotient K M L
  let g :=
    compositeToBaseNormQuotient K M L
  let :
      Fintype
        (IntermediateClassNormQuotient K M L) :=
    Fintype.ofFinite _
  let :
      Fintype (RelativeIdeleGroup.ClassNormQuotient K M) :=
    Fintype.ofFinite _
  let :
      Fintype
        (TowerCompositeClassNormQuotient K M L) :=
    Group.fintypeOfKerEqRange f g
      (_root_.intermediateToCompositeNormQuotient_range_eq_ker
        K M L).symm
  exact
    Finite.of_equiv
      (TowerCompositeClassNormQuotient K M L)
      (towerCompositeClassNormQuotientEquiv
        K M L).toEquiv

/-- The relative-coordinate presentation of the idele-class norm quotient
is finite and has cardinality at most
the extension degree for every finite abelian Galois extension. -/
theorem
    relativeIdeleClassNormQuotient_finite_and_card_le_finrank_abelian
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ∧
      Nat.card (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
        Module.finrank K L := by
  classical
  induction hfinrank : Module.finrank K L using
      Nat.strong_induction_on generalizing K L with
  | ind degree ih =>
    by_cases hdegreeOne : Module.finrank K L = 1
    · have hAutCard :
          Nat.card (L ≃ₐ[K] L) = 1 := by
        rw [IsGalois.card_aut_eq_finrank K L, hdegreeOne]
      let : Subsingleton (L ≃ₐ[K] L) :=
        (Nat.card_eq_one_iff_unique.mp hAutCard).1
      let : IsCyclic (L ≃ₐ[K] L) := inferInstance
      have hCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) =
            1 := by
        rw [← Subgroup.index_eq_card,
          relativeIdeleClassNorm_index_eq_finrank_cyclic K L,
          hdegreeOne]
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) :=
        Nat.finite_of_card_ne_zero (by
          rw [hCard]
          exact one_ne_zero)
      exact
        ⟨inferInstance, by
          rw [hCard, ← hfinrank, hdegreeOne]⟩
    · have hdegreeLarge :
          1 < Module.finrank K L := by
        have hpositive : 0 < Module.finrank K L :=
          Module.finrank_pos
        omega
      let M :=
        primeOrderFixedField
          (K := K) (L := L) hdegreeLarge
      let : NumberField M :=
        NumberField.of_module_finite K M
      let : IsAbelianGalois K M := inferInstance
      let : IsAbelianGalois M L := inferInstance
      let : IsCyclic (L ≃ₐ[M] L) :=
        primeOrderFixedField_isCyclic
          (K := K) (L := L) hdegreeLarge
      have hp :
          (fixedFieldPrime
            (K := K) (L := L) hdegreeLarge).Prime :=
        fixedFieldPrime_prime
          (K := K) (L := L) hdegreeLarge
      have hTopDegree :
          Module.finrank M L =
            fixedFieldPrime
              (K := K) (L := L) hdegreeLarge := by
        simpa only [M] using
          (primeOrderFixedField_finrank
            (K := K) (L := L) hdegreeLarge)
      have hTopLarge :
          1 < Module.finrank M L := by
        rw [hTopDegree]
        exact hp.one_lt
      have hBaseLt :
          Module.finrank K M < Module.finrank K L := by
        calc
          Module.finrank K M <
              Module.finrank K M * Module.finrank M L :=
            (Nat.lt_mul_iff_one_lt_right
              Module.finrank_pos).2 hTopLarge
          _ = Module.finrank K L :=
            Module.finrank_mul_finrank K M L
      have hBaseLtDegree :
          Module.finrank K M < degree :=
        hBaseLt.trans_eq hfinrank
      have hBaseData :
          Finite (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) ∧
            Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) ≤
              Module.finrank K M :=
        ih (Module.finrank K M) hBaseLtDegree K M rfl
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
        hBaseData.1
      have hTopCard :
          Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) =
            Module.finrank M L := by
        rw [← Subgroup.index_eq_card]
        exact relativeIdeleClassNorm_index_eq_finrank_cyclic M L
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) :=
        Nat.finite_of_card_ne_zero (by
          rw [hTopCard]
          exact Nat.ne_of_gt Module.finrank_pos)
      let :
          Finite
            (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) :=
        relativeIdeleClassNormQuotient_finite_of_actual_tower
          K M L
      refine ⟨inferInstance, ?_⟩
      calc
        Nat.card
              (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K L) ≤
            Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient M L) *
              Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) :=
          ideleClassNormQuotient_card_le_actual_tower_mul
            K M L
        _ =
            Module.finrank M L *
              Nat.card
                (RelativeIdeleGroup.Cohomology.IdeleClassNormQuotient K M) := by
          rw [hTopCard]
        _ ≤ Module.finrank M L * Module.finrank K M :=
          Nat.mul_le_mul_left _ hBaseData.2
        _ = Module.finrank K L := by
          rw [Nat.mul_comm,
            Module.finrank_mul_finrank K M L]
        _ = degree := hfinrank

/-- Finiteness of the actual ordinary idele-class norm quotient of a finite
abelian Galois extension. -/
theorem ideleClassNormQuotient_finite_abelian
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    Finite
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) := by
  rw [ordinaryIdeleClassNorm_range_eq_relative]
  exact
    (relativeIdeleClassNormQuotient_finite_and_card_le_finrank_abelian
      K L).1

/-- Degree upper bound for the cardinality of the actual ordinary
idele-class norm quotient of a finite abelian Galois
extension. -/
theorem ideleClassNormQuotient_card_le_finrank_abelian
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≤
      Module.finrank K L := by
  rw [ordinaryIdeleClassNorm_range_eq_relative]
  exact
    (relativeIdeleClassNormQuotient_finite_and_card_le_finrank_abelian
      K L).2

/-- The cardinalities of the actual Herbrand models of the low Tate groups
for a finite cyclic extension.  The canonical Herbrand support
gives the Herbrand quotient `|G|`; the norm-index theorem supplies the
matching upper bound for `H⁰`, so the standard low-degree cardinal lemma
forces `H⁻¹` to have one element. -/
theorem ideleClass_lowDegree_card_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (sigma : L ≃ₐ[K] L)
    (hsigma :
      ∀ tau : L ≃ₐ[K] L,
        tau ∈ Subgroup.zpowers sigma) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Nat.card
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) =
        Module.finrank K L ∧
      Nat.card
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L) sigma) =
        1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  let : IsCyclic (L ≃ₐ[K] L) :=
    ⟨⟨sigma, hsigma⟩⟩
  obtain ⟨hC, hCvalue⟩ :=
    _root_.GlobalClassFieldTheory.Cohomology.ideleClass_herbrandQuotient_eq_card_of_supported_local_calculation
      (K := K) (L := L)
      (_root_.ideleClassHerbrandSupport
        (K := K) (L := L))
      sigma hsigma
      (_root_.relativeSupportedAboveHerbrandSupport_sup_principal_eq_top
        (K := K) (L := L))
      (_root_.GlobalClassFieldTheory.Cohomology.chosenFinitePlaceIsUnramified_of_notMem_ideleClassHerbrandSupport
        (K := K) (L := L))
  let :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) :=
    hC.1
  let :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) sigma) :=
    hC.2
  have hQuotient :
      herbrandQuotient
          (G := L ≃ₐ[K] L)
          (A := RelativeIdeleGroup.ClassGroup K L)
          sigma =
        (Module.finrank K L : ℚ) := by
    simpa only [Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank K L] using
      hCvalue
  have hH0 :
      Nat.card
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) =
        Module.finrank K L := by
    calc
      Nat.card
            (HerbrandH0 (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) =
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range.index :=
        (RelativeIdeleGroup.Cohomology.ideleClassNorm_index_eq_herbrandH0_card
          K L).symm
      _ = Module.finrank K L :=
        relativeIdeleClassNorm_index_eq_finrank_cyclic K L
  exact
    CyclicCohomology.lowDegree_card_eq_of_herbrandQuotient_eq_nat_of_le
      sigma (Module.finrank K L) Module.finrank_pos
      hQuotient hH0.le

/-- Finiteness and cardinalities of the actual low-degree Tate cohomology
groups of the relative idele class representation. -/
theorem ideleClass_tate_lowDegree_finite_card_eq_finrank_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (sigma : L ≃ₐ[K] L)
    (hsigma :
      ∀ tau : L ≃ₐ[K] L,
        tau ∈ Subgroup.zpowers sigma) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) 0) ∧
      Finite
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) (-1)) ∧
      Nat.card
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) 0) =
        Module.finrank K L ∧
      Nat.card
          (tateCohomology
            (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
              (RelativeIdeleGroup.ClassGroup K L)) (-1)) =
        1 := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  have hHerbrand :=
    ideleClass_lowDegree_card_eq_finrank_cyclic
      K L sigma hsigma
  let :
      Finite
        (HerbrandH0 (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hHerbrand.1]
      exact Nat.ne_of_gt Module.finrank_pos)
  let :
      Finite
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L) sigma) :=
    Nat.finite_of_card_ne_zero (by
      rw [hHerbrand.2]
      exact one_ne_zero)
  let e0 :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) 0 ≃
        Additive
          (HerbrandH0 (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) :=
    (tateH0IsoHerbrandH0
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)).toLinearEquiv.toEquiv
  let em :
      tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1) ≃
        Additive
          (HerbrandHMinusOne (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L) sigma) :=
    (tateHMinusOneIsoHerbrandHMinusOne
      (G := L ≃ₐ[K] L)
      (A := RelativeIdeleGroup.ClassGroup K L)
      sigma hsigma).toLinearEquiv.toEquiv
  let :
      Finite
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) 0) :=
    Finite.of_injective e0 e0.injective
  let :
      Finite
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1)) :=
    Finite.of_injective em em.injective
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · calc
      Nat.card
            (tateCohomology
              (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L)) 0) =
          Nat.card
            (Additive
              (HerbrandH0 (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L))) :=
        Nat.card_congr e0
      _ = Module.finrank K L := by
        change
          Nat.card
              (HerbrandH0 (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L)) =
            Module.finrank K L
        exact hHerbrand.1
  · calc
      Nat.card
            (tateCohomology
              (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L)) (-1)) =
          Nat.card
            (Additive
              (HerbrandHMinusOne (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L) sigma)) :=
        Nat.card_congr em
      _ = 1 := by
        change
          Nat.card
              (HerbrandHMinusOne (L ≃ₐ[K] L)
                (RelativeIdeleGroup.ClassGroup K L) sigma) =
            1
        exact hHerbrand.2

/-- The degree-minus-one vanishing conclusion in the exact multiplicative
form consumed by the Hasse norm principle. -/
theorem ideleClass_tateHMinusOne_subsingleton_cyclic
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (sigma : L ≃ₐ[K] L)
    (hsigma :
      ∀ tau : L ≃ₐ[K] L,
        tau ∈ Subgroup.zpowers sigma) :
    letI :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
    Subsingleton
      (Multiplicative
        (tateCohomology
          (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
            (RelativeIdeleGroup.ClassGroup K L)) (-1))) := by
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction K L
  have h :=
    ideleClass_tate_lowDegree_finite_card_eq_finrank_cyclic
      K L sigma hsigma
  change
    Subsingleton
      (tateCohomology
        (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
          (RelativeIdeleGroup.ClassGroup K L)) (-1))
  exact (Nat.card_eq_one_iff_unique.mp h.2.2.2).1

/-- Hilbert 90 makes the actual multiplicative `H⁻¹(G,Lˣ)` a
subsingleton for a supplied cyclic generator. -/
theorem fieldUnitsHerbrandHMinusOne_subsingleton
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    Subsingleton (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let e :=
    LocalClassFieldTheory.herbrandHminusOneEquivUnitsTateHminusOne
      K L σ hσ
  constructor
  intro x y
  apply e.injective
  have hTateSubsingleton :
      Subsingleton
        (tateCohomology
          (Rep.ofAlgebraAutOnUnits K L) (-1)) :=
    (Nat.card_eq_one_iff_unique.mp
      (LocalClassFieldTheory.unitsTateHminusOne_card_eq_one
        K L σ hσ)).1
  exact hTateSubsingleton.elim (e x) (e y)

/-- Cardinal form of the Hilbert-90 calculation. -/
theorem fieldUnitsHerbrandHMinusOne_card_eq_one
    (K L : Type)
    [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    Nat.card (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) = 1 := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :
      Subsingleton
        (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) :=
    fieldUnitsHerbrandHMinusOne_subsingleton K L σ hσ
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance, ⟨1⟩⟩

/-- Transport Hilbert 90 from field units to the actual subgroup of
principal relative ideles. -/
theorem principalIdelesHerbrandHMinusOne_subsingleton
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    Subsingleton
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ) := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let e :=
    fieldUnitsHerbrandHMinusOneEquivPrincipalIdeles
      K L σ
  let :
      Subsingleton
        (HerbrandHMinusOne (L ≃ₐ[K] L) Lˣ σ) :=
    fieldUnitsHerbrandHMinusOne_subsingleton K L σ hσ
  constructor
  intro x y
  apply e.symm.injective
  exact Subsingleton.elim (e.symm x) (e.symm y)

/-- Cardinal form for the principal-idele term in the class-group exact
sequence. -/
theorem principalIdelesHerbrandHMinusOne_card_eq_one
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) :
    letI :=
      RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
    letI :=
      RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
    Nat.card
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (RelativeIdeleGroup.principalSubgroup K L) σ) = 1 := by
  let :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.relativeIdeleMulDistribMulAction K L
  let :=
    RelativeIdeleGroup.Cohomology.principalIdeleMulDistribMulAction K L
  let :
      Subsingleton
        (HerbrandHMinusOne (L ≃ₐ[K] L)
          (RelativeIdeleGroup.principalSubgroup K L) σ) :=
    principalIdelesHerbrandHMinusOne_subsingleton K L σ hσ
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance, ⟨1⟩⟩

end NormQuotientCommutativity

end GlobalClassFieldTheory.ClassFieldAxiom

end

end
