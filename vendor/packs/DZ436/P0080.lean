-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0073
public import DZ436.P0053
public import DZ436.P0062
public import DZ436.P0012
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.Ring.Compact
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.Ideal
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Ideals prime to a ray-class modulus

This file defines the subgroup of fractional ideals prime to a modulus,
connects it with the corresponding finite-idele higher-unit conditions, and
develops the approximation maps used in ray-class ideal constructions.
-/

open scoped NumberField WithZero Classical
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace RayClass

/-- Fractional ideals having valuation zero at every finite prime in the
support of the modulus. -/
def primeToModulusIdeals (m : Modulus K) :
    Subgroup (FractionalIdealGroup K) where
  carrier := {I | ∀ v, v ∈ m.finitePart.support →
    FractionalIdeal.count K v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0}
  one_mem' v _ := FractionalIdeal.count_one K v
  mul_mem' {I J} hI hJ v hv := by
    rw [Units.val_mul,
      FractionalIdeal.count_mul K v (Units.ne_zero I) (Units.ne_zero J),
      hI v hv, hJ v hv, add_zero]
  inv_mem' {I} hI v hv := by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv K v,
      hI v hv, neg_zero]

@[simp]
theorem mem_primeToModulusIdeals_iff
    (m : Modulus K) (I : FractionalIdealGroup K) :
    I ∈ primeToModulusIdeals m ↔
      ∀ v, v ∈ m.finitePart.support →
        FractionalIdeal.count K v
          (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 :=
  Iff.rfl

/-- A finite prime outside the support of `m`, regarded as an element of
the group of fractional ideals prime to `m`. -/
def primeToModulusIdeal
    (m : Modulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    primeToModulusIdeals m :=
  ⟨FractionalIdealGroup.prime v, by
    intro w hw
    have hwv : w ≠ v := by
      intro h
      exact hv (h ▸ hw)
    change
      FractionalIdeal.count K w
          (v.asIdeal :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
        0
    exact
      FractionalIdeal.count_maximal_coprime
        K w hwv.symm⟩

/-- Coercing a prime outside the modulus support recovers its prime
fractional ideal. -/
@[simp]
theorem primeToModulusIdeal_coe
    (m : Modulus K)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    (primeToModulusIdeal m v hv :
        FractionalIdealGroup K) =
      FractionalIdealGroup.prime v :=
  rfl

/-- Finite ideles satisfying the higher-unit condition at every prime in
the support of the modulus. -/
def finitePrimeToModulusSubgroup (m : Modulus K) :
    Subgroup (FiniteIdeleGroup K) where
  carrier := {a | ∀ v, v ∈ m.finitePart.support →
    a v ∈ localHigherUnitGroup v (m.finitePart v)}
  one_mem' v _ := (localHigherUnitGroup v (m.finitePart v)).one_mem
  mul_mem' ha hb v hv :=
    (localHigherUnitGroup v (m.finitePart v)).mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv :=
    (localHigherUnitGroup v (m.finitePart v)).inv_mem (ha v hv)

/-- Ideles satisfying the infinite positivity and finite higher-unit
conditions of a modulus. -/
def idelePrimeToModulusSubgroup (m : Modulus K) :
    Subgroup (IdeleGroup K) :=
  m.infiniteCongruenceSubgroup.prod
    (finitePrimeToModulusSubgroup m)

theorem localHigherUnitGroup_le_integralUnits
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    localHigherUnitGroup v n ≤
      (v.adicCompletionIntegers K).units := by
  intro x hx
  rw [mem_localHigherUnitGroup_iff] at hx
  obtain ⟨y, rfl, _⟩ := hx
  exact y.property

theorem fractionalIdeal_mem_primeToModulusIdeals
    (m : Modulus K) (a : IdeleGroup K)
    (ha : a ∈ idelePrimeToModulusSubgroup m) :
    IdeleGroup.fractionalIdeal a ∈ primeToModulusIdeals m := by
  intro v hv
  change FractionalIdeal.count K v
      (((FractionalIdealGroup.factorization (K := K))
        (FiniteIdeleGroup.valuationVector a.2) :
          FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0
  rw [FractionalIdealGroup.count_factorization,
    FiniteIdeleGroup.valuationVector_apply]
  apply (FiniteIdeleGroup.localOrder_eq_zero_iff v (a.2 v)).2
  exact localHigherUnitGroup_le_integralUnits v (m.finitePart v) (ha.2 v hv)

/-- The fractional-ideal map restricted to ideles prime to a modulus. -/
def primeToIdealMap (m : Modulus K) :
    idelePrimeToModulusSubgroup m →*
      primeToModulusIdeals m where
  toFun a :=
    ⟨IdeleGroup.fractionalIdeal a,
      fractionalIdeal_mem_primeToModulusIdeals m a a.property⟩
  map_one' := by
    apply Subtype.ext
    exact map_one _
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul _ _ _

/-- A finite idele with a prescribed valuation vector away from the
support of a modulus and value one on its support. -/
def valuationVectorSectionPrimeTo
    (m : Modulus K)
  (e : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    FiniteIdeleGroup K :=
  ⟨fun v =>
      if v ∈ m.finitePart.support then 1
      else FiniteIdeleGroup.chosenLocalOrderSection v (e v), by
    filter_upwards
      [m.finitePart.support.eventually_cofinite_notMem,
        e.support.eventually_cofinite_notMem] with v hvm he
    simp only [hvm, ↓reduceIte]
    apply (FiniteIdeleGroup.localOrder_eq_zero_iff v _).1
    rw [FiniteIdeleGroup.localOrder_chosenLocalOrderSection,
      Finsupp.notMem_support_iff.mp he]⟩

theorem valuationVector_valuationVectorSectionPrimeTo
    (m : Modulus K)
    (e : HeightOneSpectrum (𝓞 K) →₀ ℤ)
    (he : ∀ v, v ∈ m.finitePart.support → e v = 0) :
    FiniteIdeleGroup.valuationVector
        (valuationVectorSectionPrimeTo m e) =
      Multiplicative.ofAdd e := by
  apply Multiplicative.ext
  ext v
  rw [FiniteIdeleGroup.valuationVector_apply]
  by_cases hv : v ∈ m.finitePart.support
  · change
      (FiniteIdeleGroup.localOrder v
        (if v ∈ m.finitePart.support then 1
          else FiniteIdeleGroup.chosenLocalOrderSection v (e v))).toAdd =
        e v
    rw [ite_eq_left hv, map_one]
    exact (he v hv).symm
  · change
      (FiniteIdeleGroup.localOrder v
        (if v ∈ m.finitePart.support then 1
          else FiniteIdeleGroup.chosenLocalOrderSection v (e v))).toAdd =
        e v
    rw [ite_eq_right hv,
      FiniteIdeleGroup.localOrder_chosenLocalOrderSection]

theorem primeToIdealMap_surjective (m : Modulus K) :
    Function.Surjective (primeToIdealMap m) := by
  intro I
  let e : HeightOneSpectrum (𝓞 K) →₀ ℤ :=
    FractionalIdealGroup.countVector (I : FractionalIdealGroup K)
  have he : ∀ v, v ∈ m.finitePart.support → e v = 0 := by
    intro v hv
    exact I.property v hv
  let a : IdeleGroup K :=
    (1, valuationVectorSectionPrimeTo m e)
  have ha : a ∈ idelePrimeToModulusSubgroup m := by
    constructor
    · exact m.infiniteCongruenceSubgroup.one_mem
    · intro v hv
      change
        (if v ∈ m.finitePart.support then 1
          else FiniteIdeleGroup.chosenLocalOrderSection v (e v)) ∈
            localHigherUnitGroup v (m.finitePart v)
      rw [ite_eq_left hv]
      exact (localHigherUnitGroup v (m.finitePart v)).one_mem
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Subtype.ext
  apply FractionalIdealGroup.ext_count
  intro v
  change FractionalIdeal.count K v
      (((FractionalIdealGroup.factorization (K := K))
        (FiniteIdeleGroup.valuationVector
          (valuationVectorSectionPrimeTo m e)) :
          FractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.count K v
        ((I : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  rw [valuationVector_valuationVectorSectionPrimeTo m e he,
    FractionalIdealGroup.count_factorization]
  exact FractionalIdealGroup.countVector_apply I v

theorem ideleCongruenceSubgroup_le_primeTo
    (m : Modulus K) :
    m.ideleCongruenceSubgroup ≤
      idelePrimeToModulusSubgroup m := by
  intro a ha
  exact ⟨ha.1, fun v _ => ha.2 v⟩

/-- The congruence subgroup, viewed inside the subgroup of ideles prime
to the modulus. -/
def congruenceSubgroupInPrimeTo (m : Modulus K) :
    Subgroup (idelePrimeToModulusSubgroup m) :=
  m.ideleCongruenceSubgroup.subgroupOf
    (idelePrimeToModulusSubgroup m)

theorem primeToIdealMap_ker (m : Modulus K) :
    (primeToIdealMap m).ker =
      congruenceSubgroupInPrimeTo m := by
  ext a
  constructor
  · intro ha
    have hintegral :
        (a : IdeleGroup K) ∈
          IdeleGroup.integralAtFinitePlaces (K := K) := by
      rw [← IdeleGroup.fractionalIdeal_ker,
        MonoidHom.mem_ker]
      exact congrArg Subtype.val
        (MonoidHom.mem_ker.mp ha)
    constructor
    · exact a.property.1
    · intro v
      by_cases hv : v ∈ m.finitePart.support
      · exact a.property.2 v hv
      · rw [Finsupp.notMem_support_iff.mp hv,
          localHigherUnitGroup_zero]
        exact hintegral v
  · intro ha
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    change IdeleGroup.fractionalIdeal (a : IdeleGroup K) = 1
    rw [← MonoidHom.mem_ker,
      IdeleGroup.fractionalIdeal_ker]
    intro v
    exact localHigherUnitGroup_le_integralUnits v (m.finitePart v) (ha.2 v)

/-- The quotient of ideles prime to a modulus by the congruence subgroup,
identified with fractional ideals prime to the modulus. -/
def quotientCongruenceEquivPrimeToIdeals (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⧸
        congruenceSubgroupInPrimeTo m ≃*
      primeToModulusIdeals m := by
  rw [← primeToIdealMap_ker m]
  exact QuotientGroup.quotientKerEquivOfSurjective
    (primeToIdealMap m) (primeToIdealMap_surjective m)

/-- Principal ideles satisfying the modulus conditions, considered inside
`I_K^(m)`. -/
def principalSubgroupInPrimeTo (m : Modulus K) :
    Subgroup (idelePrimeToModulusSubgroup m) :=
  Subgroup.comap (idelePrimeToModulusSubgroup m).subtype
    (IdeleGroup.principalSubgroup K)

/-- Principal ideals generated by a totally positive element congruent to
one modulo the finite modulus. -/
def principalRayIdealSubgroup (m : Modulus K) :
    Subgroup (primeToModulusIdeals m) :=
  Subgroup.map (primeToIdealMap m)
    (principalSubgroupInPrimeTo m)

theorem mem_principalRayIdealSubgroup_iff
    (m : Modulus K) (I : primeToModulusIdeals m) :
    I ∈ principalRayIdealSubgroup m ↔
      ∃ x : Kˣ,
        ∃ _hx : IdeleGroup.principalIdele K x ∈
          idelePrimeToModulusSubgroup m,
        toPrincipalIdeal (𝓞 K) K x =
          (I : FractionalIdealGroup K) := by
  constructor
  · rintro ⟨a, ha, hmap⟩
    obtain ⟨x, hx⟩ := ha
    refine ⟨x, ?_, ?_⟩
    · rw [hx]
      exact a.property
    · have hval := congrArg Subtype.val hmap
      change IdeleGroup.fractionalIdeal (a : IdeleGroup K) =
        (I : FractionalIdealGroup K) at hval
      rw [← IdeleGroup.fractionalIdeal_principalIdele]
      exact (congrArg (IdeleGroup.fractionalIdeal (K := K)) hx).trans hval
  · rintro ⟨x, hx, hideal⟩
    let a : idelePrimeToModulusSubgroup m :=
      ⟨IdeleGroup.principalIdele K x, hx⟩
    have ha : a ∈ principalSubgroupInPrimeTo m := by
      change IdeleGroup.principalIdele K x ∈
        IdeleGroup.principalSubgroup K
      exact ⟨x, rfl⟩
    refine ⟨a, ha, ?_⟩
    apply Subtype.ext
    change IdeleGroup.fractionalIdeal
        (IdeleGroup.principalIdele K x) =
      (I : FractionalIdealGroup K)
    rw [IdeleGroup.fractionalIdeal_principalIdele, hideal]

/-- The ideal-theoretic ray class group `J_K^m / P_K^m`. -/
abbrev IdealRayClassGroup (m : Modulus K) :=
  primeToModulusIdeals m ⧸ principalRayIdealSubgroup m

/-- The canonical projection from ideles prime to the modulus to the
ideal-theoretic ray class group. -/
def idealRayProjection (m : Modulus K) :
    idelePrimeToModulusSubgroup m →*
      IdealRayClassGroup m :=
  (QuotientGroup.mk' (principalRayIdealSubgroup m)).comp
    (primeToIdealMap m)

/-- The subgroup generated by congruence ideles and principal ideles
inside the ideles prime to a modulus. -/
def raySubgroupInPrimeTo (m : Modulus K) :
    Subgroup (idelePrimeToModulusSubgroup m) :=
  congruenceSubgroupInPrimeTo m ⊔
    principalSubgroupInPrimeTo m

theorem idealRayProjection_surjective (m : Modulus K) :
    Function.Surjective (idealRayProjection m) := by
  intro c
  obtain ⟨I, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (principalRayIdealSubgroup m) c
  obtain ⟨a, rfl⟩ := primeToIdealMap_surjective m I
  exact ⟨a, rfl⟩

theorem idealRayProjection_ker (m : Modulus K) :
    (idealRayProjection m).ker =
      raySubgroupInPrimeTo m := by
  ext a
  constructor
  · intro ha
    change QuotientGroup.mk'
        (principalRayIdealSubgroup m)
        (primeToIdealMap m a) = 1 at ha
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at ha
    obtain ⟨p, hp, hpa⟩ := ha
    let n : idelePrimeToModulusSubgroup m := a * p⁻¹
    have hn : n ∈ congruenceSubgroupInPrimeTo m := by
      rw [← primeToIdealMap_ker m, MonoidHom.mem_ker]
      change primeToIdealMap m (a * p⁻¹) = 1
      rw [map_mul, map_inv, hpa]
      simp
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup]
    refine ⟨n, hn, p, hp, ?_⟩
    dsimp [n]
    group
  · intro ha
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup] at ha
    obtain ⟨n, hn, p, hp, rfl⟩ := ha
    change QuotientGroup.mk'
        (principalRayIdealSubgroup m)
        (primeToIdealMap m (n * p)) = 1
    rw [map_mul]
    have hn' : primeToIdealMap m n = 1 :=
      MonoidHom.mem_ker.mp
        ((primeToIdealMap_ker m).symm ▸ hn)
    rw [hn', one_mul]
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact ⟨p, hp, rfl⟩

/-- The quotient of ideles prime to the modulus by the full ray subgroup,
identified with the ideal-theoretic ray class group. -/
def quotientRaySubgroupEquivIdealRayClassGroup
    (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⧸
        raySubgroupInPrimeTo m ≃*
      IdealRayClassGroup m :=
  (QuotientGroup.quotientMulEquivOfEq
      (idealRayProjection_ker m).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (idealRayProjection m)
      (idealRayProjection_surjective m))

/-- The quotient equivalence induced by the ideal-ray projection evaluates on
the class of a prime-to-modulus idele as the original projection. -/
@[simp]
theorem quotientRaySubgroupEquivIdealRayClassGroup_mk
    (m : Modulus K) (a : idelePrimeToModulusSubgroup m) :
    quotientRaySubgroupEquivIdealRayClassGroup m
        (QuotientGroup.mk' (raySubgroupInPrimeTo m) a) =
      idealRayProjection m a := by
  rw [quotientRaySubgroupEquivIdealRayClassGroup,
    MulEquiv.trans_apply, QuotientGroup.mk'_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (idealRayProjection m) a

/-! ### Simultaneous approximation at the places in a modulus -/

/-- The finite primes in `m`, together with all infinite places. -/
abbrev ApproximationPlace (m : Modulus K) :=
  (↥m.finitePart.support) ⊕ InfinitePlace K

/-- The absolute value represented by an approximation place. -/
abbrev approximationAbsoluteValue (m : Modulus K) :
    ApproximationPlace m → AbsoluteValue K ℝ
  | Sum.inl v => NumberField.HeightOneSpectrum.adicAbv K v.1
  | Sum.inr w => w.1

theorem adicAbv_isNontrivial
    (v : HeightOneSpectrum (𝓞 K)) :
    (NumberField.HeightOneSpectrum.adicAbv K v).IsNontrivial := by
  obtain ⟨x, hxv, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨algebraMap (𝓞 K) K x, ?_, ?_⟩
  · exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr hx0
  · apply ne_of_lt
    rw [← FinitePlace.norm_embedding]
    exact (FinitePlace.norm_lt_one_iff_mem (K := K) v x).2 hxv

theorem adicAbv_not_isEquiv_of_ne
    {v w : HeightOneSpectrum (𝓞 K)} (hvw : v ≠ w) :
    ¬ (NumberField.HeightOneSpectrum.adicAbv K v).IsEquiv
      (NumberField.HeightOneSpectrum.adicAbv K w) := by
  intro h
  have hnotle : ¬ v.asIdeal ≤ w.asIdeal := by
    intro hvw_le
    have htop_le : (⊤ : Ideal (𝓞 K)) ≤ w.asIdeal := by
      rw [← (v.isCoprime_of_ne w hvw).sup_eq]
      exact sup_le hvw_le le_rfl
    exact w.isPrime.ne_top (top_unique htop_le)
  obtain ⟨x, hxv, hxw⟩ := Set.not_subset.mp hnotle
  have hvlt :
      NumberField.HeightOneSpectrum.adicAbv K v
        (algebraMap (𝓞 K) K x) < 1 := by
    rw [← FinitePlace.norm_embedding]
    exact (FinitePlace.norm_lt_one_iff_mem (K := K) v x).2 hxv
  have hweq :
      NumberField.HeightOneSpectrum.adicAbv K w
        (algebraMap (𝓞 K) K x) = 1 := by
    rw [← FinitePlace.norm_embedding]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := K) w x).2 hxw
  exact (ne_of_lt hvlt) (h.eq_one_iff.mpr hweq)

theorem adicAbv_not_isEquiv_infinitePlace
    (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) :
    ¬ (NumberField.HeightOneSpectrum.adicAbv K v).IsEquiv w.1 := by
  intro h
  have hle :
      w.1 ((2 : ℕ) : K) ≤ 1 :=
    h.le_one_iff.mp
      (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K v 2)
  have hw :
      w.1 ((2 : ℕ) : K) = (2 : ℝ) :=
    NumberField.InfinitePlace.map_natCast w 2
  have hfalse : (2 : ℝ) ≤ 1 := hw ▸ hle
  norm_num at hfalse

theorem approximationAbsoluteValue_isNontrivial
    (m : Modulus K) :
    ∀ i, (approximationAbsoluteValue m i).IsNontrivial
  | Sum.inl v => by
      change
        (NumberField.HeightOneSpectrum.adicAbv K v.1).IsNontrivial
      exact adicAbv_isNontrivial v.1
  | Sum.inr w => by
      change w.1.IsNontrivial
      exact w.isNontrivial

theorem approximationAbsoluteValue_pairwise
    (m : Modulus K) :
    Pairwise fun i j =>
      ¬ (approximationAbsoluteValue m i).IsEquiv
        (approximationAbsoluteValue m j) := by
  intro i j hij
  cases i with
  | inl v =>
      cases j with
      | inl w =>
          apply adicAbv_not_isEquiv_of_ne
          intro hvw
          apply hij
          exact congrArg Sum.inl (Subtype.ext hvw)
      | inr w =>
          exact adicAbv_not_isEquiv_infinitePlace v.1 w
  | inr v =>
      cases j with
      | inl w =>
          exact fun h =>
            adicAbv_not_isEquiv_infinitePlace w.1 v h.symm
      | inr w =>
          intro h
          apply hij
          congr
          change v.1.IsEquiv w.1 at h
          exact
            (InfinitePlace.eq_iff_isEquiv (K := K)).mpr h

/-- The corresponding product of local completions. -/
abbrev approximationCompletion (m : Modulus K) :
    ApproximationPlace m → Type _
  | Sum.inl v => v.1.adicCompletion K
  | Sum.inr w => w.Completion

noncomputable instance approximationCompletionTopologicalSpace
    (m : Modulus K) (i : ApproximationPlace m) :
    TopologicalSpace (approximationCompletion m i) := by
  cases i <;> simp only [approximationCompletion] <;> infer_instance

/-- Coordinatewise completion of the valued copies of `K`. -/
def approximationCompletionMap (m : Modulus K) :
    ∀ i : ApproximationPlace m,
      WithAbs (approximationAbsoluteValue m i) →
        approximationCompletion m i
  | Sum.inl v =>
      fun x =>
        FinitePlace.embedding v.1
          (WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v.1) x)
  | Sum.inr w => fun x => (x : w.Completion)

theorem denseRange_finiteApproximationCompletionMap
    (v : HeightOneSpectrum (𝓞 K)) :
    DenseRange
      (fun x :
          WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) =>
        FinitePlace.embedding v
          (WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v) x)) := by
  have hrange :
      Set.range
          (fun x :
              WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) =>
            FinitePlace.embedding v
              (WithAbs.equiv
                (NumberField.HeightOneSpectrum.adicAbv K v) x)) =
        Set.range (algebraMap K (v.adicCompletion K)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact
        ⟨WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v) x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine
        ⟨(WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v)).symm x, ?_⟩
      rfl
  rw [DenseRange, hrange]
  exact v.denseRange_algebraMap K

theorem continuous_finiteApproximationCompletionMap
    (v : HeightOneSpectrum (𝓞 K)) :
    Continuous
      (fun x :
          WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) =>
        FinitePlace.embedding v
          (WithAbs.equiv
            (NumberField.HeightOneSpectrum.adicAbv K v) x)) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub,
    FinitePlace.norm_embedding]
  rfl

theorem denseRange_approximationCompletionMap
    (m : Modulus K) :
    ∀ i, DenseRange (approximationCompletionMap m i)
  | Sum.inl v => denseRange_finiteApproximationCompletionMap v.1
  | Sum.inr w =>
      NumberField.InfinitePlace.Completion.denseRange_coe w

theorem continuous_approximationCompletionMap
    (m : Modulus K) :
    ∀ i, Continuous (approximationCompletionMap m i)
  | Sum.inl v => continuous_finiteApproximationCompletionMap v.1
  | Sum.inr w =>
      NumberField.InfinitePlace.Completion.continuous_coe w

/-- The diagonal embedding into the finite product of the relevant
completions. -/
def approximationEmbedding (m : Modulus K) :
    K → (i : ApproximationPlace m) → approximationCompletion m i :=
  (Pi.map (approximationCompletionMap m)) ∘
    algebraMap K
      ((i : ApproximationPlace m) →
        WithAbs (approximationAbsoluteValue m i))

@[simp]
theorem approximationEmbedding_finite
    (m : Modulus K) (x : K) (v : ↥m.finitePart.support) :
    approximationEmbedding m x (Sum.inl v) =
      FinitePlace.embedding v.1 x :=
  rfl

@[simp]
theorem approximationEmbedding_infinite
    (m : Modulus K) (x : K) (w : InfinitePlace K) :
    approximationEmbedding m x (Sum.inr w) =
      (x : w.Completion) :=
  rfl

theorem denseRange_approximationEmbedding (m : Modulus K) :
    DenseRange (approximationEmbedding m) := by
  exact
    (DenseRange.piMap
      (denseRange_approximationCompletionMap m)).comp
      (AbsoluteValue.denseRange_algebraMap_pi
        (approximationAbsoluteValue_isNontrivial m)
        (approximationAbsoluteValue_pairwise m))
      (.piMap (continuous_approximationCompletionMap m))

/-- The open set of field elements whose ratio with a fixed unit lies in
a prescribed open unit set. -/
def unitRatioSet
    {F : Type*} [Field F] (a : Fˣ) (U : Subgroup Fˣ) :
    Set F :=
  Units.val '' (fun y : Fˣ => a * y⁻¹) ⁻¹' (U : Set Fˣ)

/-- The unit-ratio set associated to an open set of units is open. -/
theorem isOpen_unitRatioSet
    {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [ContinuousInv₀ F] [T1Space F]
    (a : Fˣ) (U : Subgroup Fˣ)
    (hU : IsOpen (U : Set Fˣ)) :
    IsOpen (unitRatioSet a U) := by
  apply IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap
  exact hU.preimage (continuous_const.mul continuous_inv)

/-- The value of the distinguished unit belongs to its unit-ratio set. -/
theorem val_mem_unitRatioSet
    {F : Type*} [Field F] (a : Fˣ) (U : Subgroup Fˣ) :
    (a : F) ∈ unitRatioSet a U := by
  exact ⟨a, by simp, rfl⟩

/-- The open local conditions that make `a / x` prime to `m`. -/
def approximationTarget (m : Modulus K) (a : IdeleGroup K) :
    ∀ i : ApproximationPlace m, Set (approximationCompletion m i)
  | Sum.inl v =>
      unitRatioSet (a.2 v.1)
        (localHigherUnitGroup v.1 (m.finitePart v.1))
  | Sum.inr w =>
      unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w)
        (m.localInfiniteCongruenceSubgroup w)

theorem isOpen_approximationTarget
    (m : Modulus K) (a : IdeleGroup K) :
    ∀ i, IsOpen (approximationTarget m a i)
  | Sum.inl v => by
      change IsOpen
        (unitRatioSet (a.2 v.1)
          (localHigherUnitGroup v.1 (m.finitePart v.1)))
      exact isOpen_unitRatioSet _ _
        (isOpen_localHigherUnitGroup v.1 (m.finitePart v.1))
  | Sum.inr w => by
      change IsOpen
        (unitRatioSet
          (ContinuousMulEquiv.piUnits a.1 w)
          (m.localInfiniteCongruenceSubgroup w))
      apply isOpen_unitRatioSet _ _
      classical
      by_cases hw : w.IsReal
      · by_cases hmem : (⟨w, hw⟩ : RealPlace K) ∈ m.infinitePart
        · rw [Modulus.localInfiniteCongruenceSubgroup,
            dite_eq_left hw, dite_eq_left hmem]
          exact isOpen_infinitePositiveSubgroup w
        · rw [Modulus.localInfiniteCongruenceSubgroup,
            dite_eq_left hw, dite_eq_right hmem]
          exact isOpen_univ
      · rw [Modulus.localInfiniteCongruenceSubgroup, dite_eq_right hw]
        exact isOpen_univ

/-- The given idele itself lies in the product of its approximation
neighborhoods. -/
def approximationTargetPoint
    (m : Modulus K) (a : IdeleGroup K) :
    (i : ApproximationPlace m) → approximationCompletion m i
  | Sum.inl v => (a.2 v.1 : v.1.adicCompletion K)
  | Sum.inr w =>
      (ContinuousMulEquiv.piUnits a.1 w : w.Completion)

theorem approximationTargetPoint_mem
    (m : Modulus K) (a : IdeleGroup K) :
    approximationTargetPoint m a ∈
      Set.univ.pi (approximationTarget m a) := by
  intro i _hi
  cases i with
  | inl v =>
      exact val_mem_unitRatioSet _ _
  | inr w =>
      exact val_mem_unitRatioSet _ _

/-- Weak approximation in the precise open local cosets required by the
modulus. -/
theorem exists_principal_quotient_mem_primeTo
    (m : Modulus K) (a : IdeleGroup K) :
    ∃ x : Kˣ,
      a * (IdeleGroup.principalIdele K x)⁻¹ ∈
        idelePrimeToModulusSubgroup m := by
  let U : Set
      ((i : ApproximationPlace m) → approximationCompletion m i) :=
    Set.univ.pi (approximationTarget m a)
  have hUOpen : IsOpen U := by
    exact isOpen_set_pi Set.finite_univ fun i _hi =>
      isOpen_approximationTarget m a i
  have hUNonempty : U.Nonempty :=
    ⟨approximationTargetPoint m a,
      approximationTargetPoint_mem m a⟩
  obtain ⟨x, hx⟩ :=
    (denseRange_approximationEmbedding m).exists_mem_open
      hUOpen hUNonempty
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  have hxw₀ :=
    hx (Sum.inr w₀) (Set.mem_univ (Sum.inr w₀))
  change
    (x : w₀.Completion) ∈
      unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w₀)
        (m.localInfiniteCongruenceSubgroup w₀) at hxw₀
  obtain ⟨y₀, _hy₀, hy₀x⟩ := hxw₀
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply Units.ne_zero y₀
    rw [hy₀x, hxzero,
      NumberField.InfinitePlace.Completion.coe_zero]
  let xu : Kˣ := Units.mk0 x hx0
  refine ⟨xu, ?_⟩
  constructor
  · apply
      (Modulus.mem_infiniteCongruenceSubgroup_iff_local m
        (a * (IdeleGroup.principalIdele K xu)⁻¹).1).2
    intro w
    have hw :=
      hx (Sum.inr w) (Set.mem_univ (Sum.inr w))
    change
      (x : w.Completion) ∈
        unitRatioSet
          (ContinuousMulEquiv.piUnits a.1 w)
          (m.localInfiniteCongruenceSubgroup w) at hw
    obtain ⟨y, hy, hyx⟩ := hw
    have hprincipal :
        ContinuousMulEquiv.piUnits
            (IdeleGroup.principalIdele K xu).1 w =
          y := by
      apply Units.ext
      calc
        ((ContinuousMulEquiv.piUnits
            (IdeleGroup.principalIdele K xu).1 w :
              w.Completionˣ) : w.Completion) =
            (xu : K) :=
          IdeleGroup.infiniteComponent_principalIdele xu w
        _ = (x : K) := rfl
        _ = (y : w.Completion) := hyx.symm
    change
      ContinuousMulEquiv.piUnits a.1 w *
          (ContinuousMulEquiv.piUnits
            (IdeleGroup.principalIdele K xu).1 w)⁻¹ ∈
        m.localInfiniteCongruenceSubgroup w
    rw [hprincipal]
    exact hy
  · intro v hv
    let vm : ↥m.finitePart.support := ⟨v, hv⟩
    have hvx :=
      hx (Sum.inl vm) (Set.mem_univ (Sum.inl vm))
    change
      FinitePlace.embedding v x ∈
        unitRatioSet (a.2 v)
          (localHigherUnitGroup v (m.finitePart v)) at hvx
    obtain ⟨y, hy, hyx⟩ := hvx
    have hprincipal :
        (IdeleGroup.principalIdele K xu).2 v = y := by
      apply Units.ext
      calc
        (((IdeleGroup.principalIdele K xu).2 v :
            (v.adicCompletion K)ˣ) : v.adicCompletion K) =
            (xu : K) :=
          IdeleGroup.finiteComponent_principalIdele xu v
        _ = (x : K) := rfl
        _ = (y : v.adicCompletion K) := hyx.symm
    change
      a.2 v *
          ((IdeleGroup.principalIdele K xu).2 v)⁻¹ ∈
        localHigherUnitGroup v (m.finitePart v)
    rw [hprincipal]
    exact hy

/-- Approximation identifies the idele group as
`I_K = I_K^(m) Kˣ`. -/
theorem idelePrimeToModulusSubgroup_sup_principalSubgroup
    (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⊔
        IdeleGroup.principalSubgroup K =
      ⊤ := by
  apply top_unique
  intro a _ha
  obtain ⟨x, hx⟩ :=
    exists_principal_quotient_mem_primeTo m a
  rw [Subgroup.mem_sup]
  refine
    ⟨a * (IdeleGroup.principalIdele K x)⁻¹, hx,
      IdeleGroup.principalIdele K x, ⟨x, rfl⟩, ?_⟩
  group

/-- The natural map from the prime-to-`m` ideles to the full idelic
ray-class quotient. -/
def primeToRayClassProjection (m : Modulus K) :
    idelePrimeToModulusSubgroup m →*
      IdeleGroup K ⧸
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) :=
  (QuotientGroup.mk'
    (m.ideleCongruenceSubgroup ⊔
      IdeleGroup.principalSubgroup K)).comp
    (idelePrimeToModulusSubgroup m).subtype

theorem primeToRayClassProjection_ker (m : Modulus K) :
    (primeToRayClassProjection m).ker =
      raySubgroupInPrimeTo m := by
  ext a
  constructor
  · intro ha
    have hN :
        (a : IdeleGroup K) ∈
          m.ideleCongruenceSubgroup ⊔
            IdeleGroup.principalSubgroup K := by
      rw [← QuotientGroup.eq_one_iff]
      exact MonoidHom.mem_ker.mp ha
    rw [Subgroup.mem_sup] at hN
    obtain ⟨c, hc, p, hp, hcp⟩ := hN
    have hcA :
        c ∈ idelePrimeToModulusSubgroup m :=
      ideleCongruenceSubgroup_le_primeTo m hc
    have hpA :
        p ∈ idelePrimeToModulusSubgroup m := by
      have haA :
          (a : IdeleGroup K) ∈
            idelePrimeToModulusSubgroup m :=
        a.property
      have hmul :
          c⁻¹ * (a : IdeleGroup K) ∈
            idelePrimeToModulusSubgroup m :=
        (idelePrimeToModulusSubgroup m).mul_mem
          ((idelePrimeToModulusSubgroup m).inv_mem hcA) haA
      rw [← hcp] at hmul
      simpa using hmul
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup]
    refine
      ⟨⟨c, hcA⟩, ?_, ⟨p, hpA⟩, ?_, ?_⟩
    · exact hc
    · exact hp
    · apply Subtype.ext
      exact hcp
  · intro ha
    apply MonoidHom.mem_ker.mpr
    change
      QuotientGroup.mk'
          (m.ideleCongruenceSubgroup ⊔
            IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K) =
        1
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    rw [raySubgroupInPrimeTo, Subgroup.mem_sup] at ha
    obtain ⟨c, hc, p, hp, rfl⟩ := ha
    apply
      (m.ideleCongruenceSubgroup ⊔
        IdeleGroup.principalSubgroup K).mul_mem
    · exact
        (show m.ideleCongruenceSubgroup ≤
            m.ideleCongruenceSubgroup ⊔
              IdeleGroup.principalSubgroup K from le_sup_left) hc
    · exact
      (show IdeleGroup.principalSubgroup K ≤
            m.ideleCongruenceSubgroup ⊔
              IdeleGroup.principalSubgroup K from le_sup_right) hp

theorem primeToRayClassProjection_surjective (m : Modulus K) :
    Function.Surjective (primeToRayClassProjection m) := by
  intro q
  refine q.inductionOn' ?_
  intro g
  have hg :
      g ∈ idelePrimeToModulusSubgroup m ⊔
        IdeleGroup.principalSubgroup K := by
    rw [idelePrimeToModulusSubgroup_sup_principalSubgroup m]
    exact Subgroup.mem_top g
  rw [Subgroup.mem_sup] at hg
  obtain ⟨a, ha, p, hp, hap⟩ := hg
  refine ⟨⟨a, ha⟩, ?_⟩
  change
    QuotientGroup.mk'
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) a =
      QuotientGroup.mk'
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) g
  rw [← hap, map_mul]
  have hpN :
      p ∈ m.ideleCongruenceSubgroup ⊔
        IdeleGroup.principalSubgroup K :=
    (show IdeleGroup.principalSubgroup K ≤
        m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K from le_sup_right) hp
  have hmkp :
      QuotientGroup.mk'
          (m.ideleCongruenceSubgroup ⊔
            IdeleGroup.principalSubgroup K) p =
        1 := by
    rw [QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact hpN
  rw [hmkp]
  exact
    (mul_one
      (QuotientGroup.mk'
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) a)).symm

/-- Restricting the full idelic ray-class quotient to prime-to-`m`
ideles is an equivalence. -/
def quotientRaySubgroupEquivIdeleRayQuotient
    (m : Modulus K) :
    idelePrimeToModulusSubgroup m ⧸
        raySubgroupInPrimeTo m ≃*
      IdeleGroup K ⧸
        (m.ideleCongruenceSubgroup ⊔
          IdeleGroup.principalSubgroup K) :=
  (QuotientGroup.quotientMulEquivOfEq
      (primeToRayClassProjection_ker m).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (primeToRayClassProjection m)
      (primeToRayClassProjection_surjective m))

/-- The quotient equivalence induced by the idelic ray projection evaluates
on a prime-to-modulus idele class as the original projection. -/
@[simp]
theorem quotientRaySubgroupEquivIdeleRayQuotient_mk
    (m : Modulus K) (a : idelePrimeToModulusSubgroup m) :
    quotientRaySubgroupEquivIdeleRayQuotient m
        (QuotientGroup.mk' (raySubgroupInPrimeTo m) a) =
      primeToRayClassProjection m a := by
  rw [quotientRaySubgroupEquivIdeleRayQuotient,
    MulEquiv.trans_apply, QuotientGroup.mk'_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (primeToRayClassProjection m) a

/-- The idelic and ideal-theoretic ray class
groups are canonically multiplicatively equivalent. -/
def rayClassGroupEquivIdealRayClassGroup
    (m : Modulus K) :
    RayClassGroup m ≃* IdealRayClassGroup m :=
  (rayClassGroupEquivIdeleQuotient m).trans
    ((quotientRaySubgroupEquivIdeleRayQuotient m).symm.trans
      (quotientRaySubgroupEquivIdealRayClassGroup m))

end RayClass

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.Approximation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Multiplicative weak approximation for ideles

This file extracts the simultaneous approximation statement needed for ray
class groups. At finitely many
finite places one may prescribe an arbitrary open multiplicative coset and
move a given idele into all of those cosets by a single principal idele.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section


variable {K : Type*} [Field K] [NumberField K]

namespace IdeleGroup

/-- The full modulus whose finite part has exponent one exactly at the places
of a finite set and whose infinite part is empty.  It lets the ray-class
approximation space serve as an arbitrary finite-place approximation space. -/
noncomputable def modulusOfFinset
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    RayClass.Modulus K := by
  classical
  exact RayClass.Modulus.ofFinite
    (Finsupp.onFinset S
      (fun v => if v ∈ S then 1 else 0)
      (by
        intro v hv
        simpa using hv))

@[simp]
theorem modulusOfFinset_apply
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (v : HeightOneSpectrum (𝓞 K)) :
    (modulusOfFinset S).finitePart v = if v ∈ S then 1 else 0 := by
  classical
  rfl

@[simp]
theorem modulusOfFinset_support
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (modulusOfFinset S).finitePart.support = S := by
  classical
  ext v
  simp [modulusOfFinset, RayClass.Modulus.ofFinite]

/-- The product of the prescribed finite local cosets and harmless
nonzero cosets at the infinite places.  The latter ensure that the global
approximating element is nonzero. -/
def openLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ) :
    ∀ i : RayClass.ApproximationPlace m,
      Set (RayClass.approximationCompletion m i)
  | Sum.inl v => RayClass.unitRatioSet (a.2 v.1) (U v)
  | Sum.inr w =>
      RayClass.unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w) ⊤

/-- Every coordinate of `openLocalCosetTarget` is open. -/
theorem isOpen_openLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    ∀ i, IsOpen (openLocalCosetTarget m a U i)
  | Sum.inl v => by
      change IsOpen (RayClass.unitRatioSet (a.2 v.1) (U v))
      exact RayClass.isOpen_unitRatioSet _ _ (hU v)
  | Sum.inr w => by
      change IsOpen
        (RayClass.unitRatioSet
          (ContinuousMulEquiv.piUnits a.1 w) ⊤)
      exact RayClass.isOpen_unitRatioSet _ _ isOpen_univ

/-- The given idele supplies a point in the product of the prescribed
local cosets. -/
def openLocalCosetTargetPoint
    (m : RayClass.Modulus K) (a : IdeleGroup K) :
    (i : RayClass.ApproximationPlace m) →
      RayClass.approximationCompletion m i
  | Sum.inl v => (a.2 v.1 : v.1.adicCompletion K)
  | Sum.inr w =>
      (ContinuousMulEquiv.piUnits a.1 w : w.Completion)

/-- The target product used for multiplicative weak approximation is
nonempty. -/
theorem openLocalCosetTargetPoint_mem
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ) :
    openLocalCosetTargetPoint m a ∈
      Set.univ.pi (openLocalCosetTarget m a U) := by
  intro i _hi
  cases i with
  | inl v =>
      exact RayClass.val_mem_unitRatioSet _ _
  | inr w =>
      exact RayClass.val_mem_unitRatioSet _ _

/-- Multiplicative weak approximation at finitely many finite places.

For arbitrary open subgroups `U_v ≤ K_vˣ` and an idele `a`, a single
global element `x ∈ Kˣ` makes every local quotient `a_v / x` lie in
`U_v`.  This is the precise approximation input in the proof of
the cyclic prime-power norm argument, and it is also used in roots-of-unity descent. -/
theorem exists_principal_quotient_mem_openLocalSubgroups
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    ∃ x : Kˣ, ∀ v : ↥m.finitePart.support,
      a.2 v.1 *
          ((principalIdele K x).2 v.1)⁻¹ ∈ U v := by
  let W : Set
      ((i : RayClass.ApproximationPlace m) →
        RayClass.approximationCompletion m i) :=
    Set.univ.pi (openLocalCosetTarget m a U)
  have hWOpen : IsOpen W := by
    exact isOpen_set_pi Set.finite_univ fun i _hi =>
      isOpen_openLocalCosetTarget m a U hU i
  have hWNonempty : W.Nonempty :=
    ⟨openLocalCosetTargetPoint m a,
      openLocalCosetTargetPoint_mem m a U⟩
  obtain ⟨x, hx⟩ :=
    (RayClass.denseRange_approximationEmbedding m).exists_mem_open
      hWOpen hWNonempty
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  have hxw₀ :=
    hx (Sum.inr w₀) (Set.mem_univ (Sum.inr w₀))
  change
    (x : w₀.Completion) ∈
      RayClass.unitRatioSet
        (ContinuousMulEquiv.piUnits a.1 w₀) ⊤ at hxw₀
  obtain ⟨y₀, _hy₀, hy₀x⟩ := hxw₀
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply Units.ne_zero y₀
    rw [hy₀x, hxzero,
      NumberField.InfinitePlace.Completion.coe_zero]
  let xu : Kˣ := Units.mk0 x hx0
  refine ⟨xu, ?_⟩
  intro v
  have hvx :=
    hx (Sum.inl v) (Set.mem_univ (Sum.inl v))
  change
    FinitePlace.embedding v.1 x ∈
      RayClass.unitRatioSet (a.2 v.1) (U v) at hvx
  obtain ⟨y, hy, hyx⟩ := hvx
  have hprincipal :
      (principalIdele K xu).2 v.1 = y := by
    apply Units.ext
    calc
      (((principalIdele K xu).2 v.1 :
          (v.1.adicCompletion K)ˣ) :
          v.1.adicCompletion K) =
          (xu : K) :=
        finiteComponent_principalIdele xu v.1
      _ = (x : K) := rfl
      _ = (y : v.1.adicCompletion K) := hyx.symm
  rw [hprincipal]
  exact hy

/-- Finset-indexed form of multiplicative weak approximation. -/
theorem exists_principal_quotient_mem_openLocalSubgroups_finset
    (S : Finset (HeightOneSpectrum (𝓞 K))) (a : IdeleGroup K)
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    ∃ x : Kˣ, ∀ v : ↥S,
      a.2 v.1 *
          ((principalIdele K x).2 v.1)⁻¹ ∈ U v := by
  let m : RayClass.Modulus K := modulusOfFinset S
  have hm : m.finitePart.support = S := by
    simp [m]
  let U' : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ :=
    fun v => U ⟨v.1, hm ▸ v.2⟩
  have hU' :
      ∀ v, IsOpen (U' v : Set (v.1.adicCompletion K)ˣ) :=
    fun v => hU ⟨v.1, hm ▸ v.2⟩
  obtain ⟨x, hx⟩ :=
    exists_principal_quotient_mem_openLocalSubgroups
      m a U' hU'
  refine ⟨x, ?_⟩
  intro v
  have hv : v.1 ∈ m.finitePart.support := hm.symm ▸ v.2
  exact hx ⟨v.1, hv⟩

/-- The product of prescribed open multiplicative cosets at every
archimedean place and at the finite places in a modulus. -/
def openAllLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ) :
    ∀ i : RayClass.ApproximationPlace m,
      Set (RayClass.approximationCompletion m i)
  | Sum.inl v => RayClass.unitRatioSet (a.2 v.1) (U v)
  | Sum.inr w =>
      RayClass.unitRatioSet
        (IdeleGroup.infiniteComponent w a) (V w)

/-- Every coordinate of the all-place multiplicative target is open. -/
theorem isOpen_openAllLocalCosetTarget
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ)
    (hU : ∀ v, IsOpen
      (U v : Set (v.1.adicCompletion K)ˣ))
    (hV : ∀ w, IsOpen
      (V w : Set w.Completionˣ)) :
    ∀ i, IsOpen
      (openAllLocalCosetTarget m a U V i)
  | Sum.inl v => by
      change IsOpen
        (RayClass.unitRatioSet (a.2 v.1) (U v))
      exact RayClass.isOpen_unitRatioSet _ _ (hU v)
  | Sum.inr w => by
      change IsOpen
        (RayClass.unitRatioSet
          (IdeleGroup.infiniteComponent w a) (V w))
      exact RayClass.isOpen_unitRatioSet _ _ (hV w)

/-- The given idele supplies a point in the simultaneous all-place
multiplicative target. -/
theorem openLocalCosetTargetPoint_mem_all
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ) :
    openLocalCosetTargetPoint m a ∈
      Set.univ.pi
        (openAllLocalCosetTarget m a U V) := by
  intro i _hi
  cases i with
  | inl v =>
      exact RayClass.val_mem_unitRatioSet _ _
  | inr w =>
      exact RayClass.val_mem_unitRatioSet _ _

/-- Multiplicative weak approximation simultaneously at all
archimedean places and at the finite support of a modulus.

For prescribed open subgroups `U_v ≤ K_vˣ` and
`V_w ≤ K_wˣ`, one global `x ∈ Kˣ` makes every quotient
`a_v / x` lie in the corresponding subgroup. -/
theorem exists_principal_quotient_mem_openAllLocalSubgroups
    (m : RayClass.Modulus K) (a : IdeleGroup K)
    (U : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ)
    (hU : ∀ v, IsOpen
      (U v : Set (v.1.adicCompletion K)ˣ))
    (hV : ∀ w, IsOpen
      (V w : Set w.Completionˣ)) :
    ∃ x : Kˣ,
      (∀ v : ↥m.finitePart.support,
        a.2 v.1 *
            ((principalIdele K x).2 v.1)⁻¹ ∈ U v) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (principalIdele K x))⁻¹ ∈ V w) := by
  let W : Set
      ((i : RayClass.ApproximationPlace m) →
        RayClass.approximationCompletion m i) :=
    Set.univ.pi (openAllLocalCosetTarget m a U V)
  have hWOpen : IsOpen W := by
    exact isOpen_set_pi Set.finite_univ fun i _hi =>
      isOpen_openAllLocalCosetTarget
        m a U V hU hV i
  have hWNonempty : W.Nonempty :=
    ⟨openLocalCosetTargetPoint m a,
      openLocalCosetTargetPoint_mem_all m a U V⟩
  obtain ⟨x, hx⟩ :=
    (RayClass.denseRange_approximationEmbedding m).exists_mem_open
      hWOpen hWNonempty
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  have hxw₀ :=
    hx (Sum.inr w₀) (Set.mem_univ (Sum.inr w₀))
  change
    (x : w₀.Completion) ∈
      RayClass.unitRatioSet
        (IdeleGroup.infiniteComponent w₀ a)
        (V w₀) at hxw₀
  obtain ⟨y₀, _hy₀, hy₀x⟩ := hxw₀
  have hx0 : x ≠ 0 := by
    intro hxzero
    apply Units.ne_zero y₀
    rw [hy₀x, hxzero,
      NumberField.InfinitePlace.Completion.coe_zero]
  let xu : Kˣ := Units.mk0 x hx0
  refine ⟨xu, ?_, ?_⟩
  · intro v
    have hvx :=
      hx (Sum.inl v) (Set.mem_univ (Sum.inl v))
    change
      FinitePlace.embedding v.1 x ∈
        RayClass.unitRatioSet (a.2 v.1) (U v) at hvx
    obtain ⟨y, hy, hyx⟩ := hvx
    have hprincipal :
        (principalIdele K xu).2 v.1 = y := by
      apply Units.ext
      calc
        (((principalIdele K xu).2 v.1 :
            (v.1.adicCompletion K)ˣ) :
            v.1.adicCompletion K) =
            (xu : K) :=
          finiteComponent_principalIdele xu v.1
        _ = (x : K) := rfl
        _ = (y : v.1.adicCompletion K) := hyx.symm
    rw [hprincipal]
    exact hy
  · intro w
    have hwx :=
      hx (Sum.inr w) (Set.mem_univ (Sum.inr w))
    change
      (x : w.Completion) ∈
        RayClass.unitRatioSet
          (IdeleGroup.infiniteComponent w a)
          (V w) at hwx
    obtain ⟨y, hy, hyx⟩ := hwx
    have hprincipal :
        IdeleGroup.infiniteComponent w
            (principalIdele K xu) = y := by
      apply Units.ext
      calc
        ((IdeleGroup.infiniteComponent w
            (principalIdele K xu) : w.Completionˣ) :
            w.Completion) =
            (xu : K) :=
          infiniteComponent_principalIdele xu w
        _ = (x : K) := rfl
        _ = (y : w.Completion) := hyx.symm
    rw [hprincipal]
    exact hy

/-- Finset-indexed simultaneous finite-and-infinite multiplicative weak
approximation. -/
theorem exists_principal_quotient_mem_openAllLocalSubgroups_finset
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K)
    (U : ∀ v : ↥S,
      Subgroup (v.1.adicCompletion K)ˣ)
    (V : ∀ w : InfinitePlace K,
      Subgroup w.Completionˣ)
    (hU : ∀ v, IsOpen
      (U v : Set (v.1.adicCompletion K)ˣ))
    (hV : ∀ w, IsOpen
      (V w : Set w.Completionˣ)) :
    ∃ x : Kˣ,
      (∀ v : ↥S,
        a.2 v.1 *
            ((principalIdele K x).2 v.1)⁻¹ ∈ U v) ∧
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a *
            (IdeleGroup.infiniteComponent w
              (principalIdele K x))⁻¹ ∈ V w) := by
  let m : RayClass.Modulus K := modulusOfFinset S
  have hm : m.finitePart.support = S := by
    simp [m]
  let U' : ∀ v : ↥m.finitePart.support,
      Subgroup (v.1.adicCompletion K)ˣ :=
    fun v => U ⟨v.1, hm ▸ v.2⟩
  have hU' :
      ∀ v, IsOpen (U' v : Set (v.1.adicCompletion K)ˣ) :=
    fun v => hU ⟨v.1, hm ▸ v.2⟩
  obtain ⟨x, hfinite, hinfinite⟩ :=
    exists_principal_quotient_mem_openAllLocalSubgroups
      m a U' V hU' hV
  refine ⟨x, ?_, hinfinite⟩
  intro v
  have hv : v.1 ∈ m.finitePart.support := hm.symm ▸ v.2
  exact hfinite ⟨v.1, hv⟩

/-- A finite local family, extended by `1`, is a finite idele. -/
def finiteIdeleOfFinset
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    FiniteIdeleGroup K := by
  let f : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.adicCompletion K)ˣ :=
    fun v => if hv : v ∈ S then a ⟨v, hv⟩ else 1
  refine ⟨f, ?_⟩
  have haway :
      ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        v ∉ S := by
    rw [Filter.eventually_cofinite]
    convert S.finite_toSet using 1
    ext v
    simp
  filter_upwards [haway] with v hv
  change f v ∈ (v.adicCompletionIntegers K).units
  simp [f, hv]

@[simp]
theorem finiteIdeleOfFinset_apply_mem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ)
    (v : ↥S) :
    finiteIdeleOfFinset S a v.1 = a v := by
  classical
  change (if hv : v.1 ∈ S then a ⟨v.1, hv⟩ else 1) = a v
  exact dite_eq_left v.2

@[simp]
theorem finiteIdeleOfFinset_apply_notMem
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    finiteIdeleOfFinset S a v = 1 := by
  classical
  change (if hmem : v ∈ S then a ⟨v, hmem⟩ else 1) =
    (1 : (v.adicCompletion K)ˣ)
  exact dite_eq_right hv

/-- The idele whose prescribed finite components are `a` and whose other
finite and all infinite components are `1`. -/
def ideleOfFiniteLocalFamily
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ) :
    IdeleGroup K :=
  (1, finiteIdeleOfFinset S a)

@[simp]
theorem ideleOfFiniteLocalFamily_finiteComponent
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ∀ v : ↥S, (v.1.adicCompletion K)ˣ)
    (v : ↥S) :
    (ideleOfFiniteLocalFamily S a).2 v.1 = a v :=
  finiteIdeleOfFinset_apply_mem S a v

/-- The diagonal map from `Kˣ` to a finite product of local multiplicative
quotients. -/
def principalLocalQuotientMap
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ) :
    Kˣ →* (∀ v : ↥S, (v.1.adicCompletion K)ˣ ⧸ U v) :=
  MonoidHom.pi fun v =>
    (QuotientGroup.mk' (U v)).comp
      ((finiteComponent v.1).comp (principalIdele K))

@[simp]
theorem principalLocalQuotientMap_apply
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ)
    (x : Kˣ) (v : ↥S) :
    principalLocalQuotientMap S U x v =
      QuotientGroup.mk' (U v) ((principalIdele K x).2 v.1) :=
  rfl

/-- Multiplicative weak approximation is equivalently surjectivity of the
diagonal map to every finite product of quotients by open local subgroups. -/
theorem principalLocalQuotientMap_surjective
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : ↥S, Subgroup (v.1.adicCompletion K)ˣ)
    (hU : ∀ v, IsOpen (U v : Set (v.1.adicCompletion K)ˣ)) :
    Function.Surjective (principalLocalQuotientMap S U) := by
  intro q
  choose a ha using fun v : ↥S =>
    QuotientGroup.mk_surjective (q v)
  let α : IdeleGroup K :=
    ideleOfFiniteLocalFamily S a
  obtain ⟨x, hx⟩ :=
    exists_principal_quotient_mem_openLocalSubgroups_finset
      S α U hU
  refine ⟨x, ?_⟩
  funext v
  rw [principalLocalQuotientMap_apply, ← ha v]
  apply Eq.symm
  apply (QuotientGroup.eq_iff_div_mem).2
  simpa [α, div_eq_mul_inv] using hx v

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.Rational
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Ray class groups of the rational numbers

This file computes ray class groups of the rational numbers. A positive integer
`m` determines a full narrow ray modulus: its finite part has exponent
`m.factorization p` at `p`, and its real place imposes positivity. The
positive generator of an ideal prime to this modulus gives the explicit
isomorphism with `(ZMod m)ˣ`.
-/

open scoped NumberField Classical
open NumberField IsDedekindDomain

noncomputable section


namespace RayClass

local instance rationalRingOfIntegersIsPrincipalIdealRing :
    IsPrincipalIdealRing (𝓞 ℚ) :=
  IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm
    Rat.ringOfIntegersEquiv.symm.surjective

local instance rationalNatGeneratorPrimeFact
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.natGenerator v)) :=
  ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩

local instance rationalPrimesEquivPrimeFact
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    Fact
      (Nat.Prime
        ((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ) v : Nat.Primes) : ℕ)) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv
    (R := 𝓞 ℚ) v).property⟩

/-- The height-one prime of `𝓞 ℚ` associated with a natural prime. -/
noncomputable abbrev rationalPrime (p : Nat.Primes) :
    HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p

@[simp]
theorem natGenerator_rationalPrime (p : Nat.Primes) :
    Rat.HeightOneSpectrum.natGenerator (rationalPrime p) = p := by
  exact congrArg Subtype.val
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)

theorem rational_natGenerator_injective :
    Function.Injective
      (Rat.HeightOneSpectrum.natGenerator :
        HeightOneSpectrum (𝓞 ℚ) → ℕ) := by
  intro v w hvw
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  exact Subtype.ext hvw

/-- The finite part of the modulus `(m)` of `ℚ`.  At the prime over `p` it has
exponent `m.factorization p`. The later equivalences use the hypothesis
`0 < m`; the definition itself is harmless at `m = 0`.
-/
noncomputable def rationalFiniteModulus (m : ℕ) : FiniteModulus ℚ :=
  Finsupp.comapDomain
    Rat.HeightOneSpectrum.natGenerator
    m.factorization
    rational_natGenerator_injective.injOn

@[simp]
theorem rationalFiniteModulus_apply
    (m : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalFiniteModulus m v =
      m.factorization (Rat.HeightOneSpectrum.natGenerator v) := by
  rw [rationalFiniteModulus, Finsupp.comapDomain_apply]

/-- The full rational ray modulus has the finite part `(m)` and positivity
at the unique real place. -/
noncomputable def rationalModulus (m : ℕ) : Modulus ℚ :=
  Modulus.narrowOfFinite (rationalFiniteModulus m)

@[simp]
theorem rationalModulus_finitePart_apply
    (m : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (rationalModulus m).finitePart v =
      m.factorization (Rat.HeightOneSpectrum.natGenerator v) := by
  rw [rationalModulus, Modulus.finitePart_narrowOfFinite,
    rationalFiniteModulus_apply]

theorem mem_rationalFiniteModulus_support_iff
    {m : ℕ} (hm : m ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ)) :
    v ∈ (rationalFiniteModulus m).support ↔
      Rat.HeightOneSpectrum.natGenerator v ∣ m := by
  rw [Finsupp.mem_support_iff, rationalFiniteModulus_apply]
  constructor
  · exact Nat.dvd_of_factorization_pos
  · intro hdiv
    exact (Rat.HeightOneSpectrum.prime_natGenerator v).factorization_pos_of_dvd hm hdiv |>.ne'

/-- The fractional ideal underlying a rational fractional-ideal unit. -/
abbrev rationalFractionalIdeal (I : FractionalIdealGroup ℚ) :
    FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ :=
  I

/-- An arbitrary principal generator of a nonzero rational fractional
ideal, before choosing its sign. -/
 noncomputable def rawRationalIdealGenerator
    (I : FractionalIdealGroup ℚ) : ℚ :=
  Submodule.IsPrincipal.generator
    ((rationalFractionalIdeal I : FractionalIdeal
      (nonZeroDivisors (𝓞 ℚ)) ℚ) : Submodule (𝓞 ℚ) ℚ)

private theorem rawRationalIdealGenerator_ne_zero
    (I : FractionalIdealGroup ℚ) :
    rawRationalIdealGenerator I ≠ 0 := by
  apply mt
    (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero
      ((rationalFractionalIdeal I : FractionalIdeal
        (nonZeroDivisors (𝓞 ℚ)) ℚ) : Submodule (𝓞 ℚ) ℚ)).2
  exact FractionalIdeal.coeToSubmodule_ne_bot.mpr (Units.ne_zero I)

/-- The unique positive generator of a nonzero rational fractional ideal. -/
noncomputable def positiveRationalIdealGenerator
    (I : FractionalIdealGroup ℚ) : ℚ :=
  if 0 < rawRationalIdealGenerator I then
    rawRationalIdealGenerator I
  else
    -rawRationalIdealGenerator I

theorem positiveRationalIdealGenerator_pos
    (I : FractionalIdealGroup ℚ) :
    0 < positiveRationalIdealGenerator I := by
  rw [positiveRationalIdealGenerator]
  split_ifs with h
  · exact h
  · exact neg_pos.mpr
      (lt_of_le_of_ne (not_lt.mp h)
        (rawRationalIdealGenerator_ne_zero I))

theorem rationalFractionalIdeal_eq_span_positiveGenerator
    (I : FractionalIdealGroup ℚ) :
    rationalFractionalIdeal I =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
        (positiveRationalIdealGenerator I) := by
  calc
    rationalFractionalIdeal I =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
          (rawRationalIdealGenerator I) :=
      FractionalIdeal.eq_spanSingleton_of_principal _
    _ = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
          (positiveRationalIdealGenerator I) := by
      rw [positiveRationalIdealGenerator]
      split_ifs with h
      · rfl
      · apply
          (FractionalIdeal.spanSingleton_eq_spanSingleton
            (S := nonZeroDivisors (𝓞 ℚ))).2
        refine ⟨-1, ?_⟩
        simp

/-- Positive rational generators of the same principal fractional ideal
are equal. -/
theorem eq_of_spanSingleton_eq_of_pos
    {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (h :
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) x =
        FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ)) y) :
    x = y := by
  obtain ⟨u, hu⟩ :=
    (FractionalIdeal.spanSingleton_eq_spanSingleton
      (S := nonZeroDivisors (𝓞 ℚ))).1 h
  rcases Rat.RingOfIntegers.isUnit_iff.mp u.isUnit with hu1 | hu1
  · simpa [Units.smul_def, Algebra.smul_def, hu1] using hu
  · have hxy : -x = y := by
      simpa [Units.smul_def, Algebra.smul_def, hu1] using hu
    linarith

@[simp]
theorem positiveRationalIdealGenerator_one :
    positiveRationalIdealGenerator (1 : FractionalIdealGroup ℚ) = 1 := by
  apply eq_of_spanSingleton_eq_of_pos
    (positiveRationalIdealGenerator_pos 1) zero_lt_one
  rw [← rationalFractionalIdeal_eq_span_positiveGenerator]
  exact FractionalIdeal.spanSingleton_one.symm

theorem positiveRationalIdealGenerator_mul
    (I J : FractionalIdealGroup ℚ) :
    positiveRationalIdealGenerator (I * J) =
      positiveRationalIdealGenerator I *
        positiveRationalIdealGenerator J := by
  apply eq_of_spanSingleton_eq_of_pos
    (positiveRationalIdealGenerator_pos (I * J))
    (mul_pos (positiveRationalIdealGenerator_pos I)
      (positiveRationalIdealGenerator_pos J))
  rw [← rationalFractionalIdeal_eq_span_positiveGenerator,
    ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← rationalFractionalIdeal_eq_span_positiveGenerator,
    ← rationalFractionalIdeal_eq_span_positiveGenerator]
  rfl

/-- The positive generator, regarded as a nonzero rational number. -/
noncomputable def positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ) : ℚˣ :=
  Units.mk0 (positiveRationalIdealGenerator I)
    (ne_of_gt (positiveRationalIdealGenerator_pos I))

@[simp]
theorem positiveRationalIdealGeneratorUnit_val
    (I : FractionalIdealGroup ℚ) :
    (positiveRationalIdealGeneratorUnit I : ℚ) =
      positiveRationalIdealGenerator I :=
  rfl

theorem toPrincipalIdeal_positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ) :
    toPrincipalIdeal (𝓞 ℚ) ℚ
        (positiveRationalIdealGeneratorUnit I) = I := by
  apply Units.ext
  rw [coe_toPrincipalIdeal]
  change
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
        (positiveRationalIdealGenerator I) =
      rationalFractionalIdeal I
  exact (rationalFractionalIdeal_eq_span_positiveGenerator I).symm

@[simp]
theorem positiveRationalIdealGeneratorUnit_one :
    positiveRationalIdealGeneratorUnit
      (1 : FractionalIdealGroup ℚ) = 1 := by
  apply Units.ext
  exact positiveRationalIdealGenerator_one

theorem positiveRationalIdealGeneratorUnit_mul
    (I J : FractionalIdealGroup ℚ) :
    positiveRationalIdealGeneratorUnit (I * J) =
      positiveRationalIdealGeneratorUnit I *
        positiveRationalIdealGeneratorUnit J := by
  apply Units.ext
  exact positiveRationalIdealGenerator_mul I J

/-- An element of `WithZero (Multiplicative ℤ)` with logarithm zero is
one. -/
theorem withZero_eq_one_of_log_eq_zero
    {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0)
    (hlog : WithZero.log x = 0) :
    x = 1 := by
  calc
    x = WithZero.exp (WithZero.log x) :=
      (WithZero.exp_log hx).symm
    _ = WithZero.exp 0 := congrArg WithZero.exp hlog
    _ = 1 := rfl

/-- Zero principal-ideal exponent at a rational finite place forces
valuation one. -/
theorem valuation_eq_one_of_principal_count_eq_zero
    (x : ℚˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hcount :
      FractionalIdeal.count ℚ v
        (toPrincipalIdeal (𝓞 ℚ) ℚ x :
          FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) = 0) :
    v.valuation ℚ (x : ℚ) = 1 := by
  rw [IdeleGroup.count_toPrincipalIdeal] at hcount
  have hlog :
      WithZero.log (v.valuation ℚ (x : ℚ)) = 0 :=
    neg_eq_zero.mp hcount
  have hvne : v.valuation ℚ (x : ℚ) ≠ 0 :=
    (v.valuation ℚ).ne_zero_of_unit x
  exact withZero_eq_one_of_log_eq_zero hvne hlog

/-- A rational prime with zero principal-ideal exponent does not divide
the denominator. -/
theorem not_dvd_den_of_principal_count_eq_zero
    (x : ℚˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hcount :
      FractionalIdeal.count ℚ v
        (toPrincipalIdeal (𝓞 ℚ) ℚ x :
          FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) = 0) :
    ¬ Rat.HeightOneSpectrum.natGenerator v ∣ (x : ℚ).den := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  let : Fact p.Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hequiv :=
    Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  have hpval : Rat.padicValuation p (x : ℚ) = 1 :=
    hequiv.eq_one_iff_eq_one.mp
      (valuation_eq_one_of_principal_count_eq_zero x v hcount)
  apply Rat.padicValuation_le_one_iff.mp
  exact le_of_eq hpval

/-- A rational prime with zero principal-ideal exponent does not divide
the numerator. -/
theorem not_dvd_num_of_principal_count_eq_zero
    (x : ℚˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (hcount :
      FractionalIdeal.count ℚ v
        (toPrincipalIdeal (𝓞 ℚ) ℚ x :
          FractionalIdeal (nonZeroDivisors (𝓞 ℚ)) ℚ) = 0) :
    ¬ Rat.HeightOneSpectrum.natGenerator v ∣ (x : ℚ).num.natAbs := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  let : Fact p.Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hpval :
      Rat.padicValuation p (x : ℚ) = 1 :=
    (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).eq_one_iff_eq_one.mp
      (valuation_eq_one_of_principal_count_eq_zero x v hcount)
  have hden : ¬ p ∣ (x : ℚ).den :=
    not_dvd_den_of_principal_count_eq_zero x v hcount
  have hdenval :
      Int.padicValuation p ((x : ℚ).den : ℤ) = 1 :=
    Int.padicValuation_eq_one_iff.mpr
      (by simpa only [Int.natCast_dvd_natCast] using hden)
  rw [← (x : ℚ).num_div_den, map_div₀,
    Rat.padicValuation_cast, ← Int.cast_natCast,
    Rat.padicValuation_cast, hdenval, div_one] at hpval
  exact fun hpdiv =>
    (Int.padicValuation_eq_one_iff.mp hpval)
      (Int.natCast_dvd.mpr hpdiv)

theorem positiveGenerator_den_coprime
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    Nat.Coprime
      (positiveRationalIdealGenerator (I : FractionalIdealGroup ℚ)).den m := by
  rw [Nat.coprime_comm]
  by_contra hcop
  obtain ⟨p, hp, hpm, hpden⟩ :=
    Nat.Prime.not_coprime_iff_dvd.mp hcop
  let v := rationalPrime ⟨p, hp⟩
  have hvgen : Rat.HeightOneSpectrum.natGenerator v = p :=
    natGenerator_rationalPrime ⟨p, hp⟩
  have hv : v ∈ (rationalModulus m).finitePart.support := by
    rw [rationalModulus, Modulus.finitePart_narrowOfFinite]
    rw [mem_rationalFiniteModulus_support_iff hm]
    rw [hvgen]
    exact hpm
  have hcount := I.property v hv
  rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ)] at hcount
  exact
    (not_dvd_den_of_principal_count_eq_zero
      (positiveRationalIdealGeneratorUnit
        (I : FractionalIdealGroup ℚ)) v hcount)
      (by
        rw [hvgen]
        exact hpden)

theorem positiveGenerator_num_coprime
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    Nat.Coprime
      (positiveRationalIdealGenerator
        (I : FractionalIdealGroup ℚ)).num.natAbs m := by
  rw [Nat.coprime_comm]
  by_contra hcop
  obtain ⟨p, hp, hpm, hpnum⟩ :=
    Nat.Prime.not_coprime_iff_dvd.mp hcop
  let v := rationalPrime ⟨p, hp⟩
  have hvgen : Rat.HeightOneSpectrum.natGenerator v = p :=
    natGenerator_rationalPrime ⟨p, hp⟩
  have hv : v ∈ (rationalModulus m).finitePart.support := by
    rw [rationalModulus, Modulus.finitePart_narrowOfFinite]
    rw [mem_rationalFiniteModulus_support_iff hm]
    rw [hvgen]
    exact hpm
  have hcount := I.property v hv
  rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
    (I : FractionalIdealGroup ℚ)] at hcount
  exact
    (not_dvd_num_of_principal_count_eq_zero
      (positiveRationalIdealGeneratorUnit
        (I : FractionalIdealGroup ℚ)) v hcount)
      (by
        rw [hvgen]
        exact hpnum)

/-- The numerator of a rational number as a residue-class unit. -/
def rationalNumeratorResidueUnit
    (m : ℕ) (q : ℚ) (hq : Nat.Coprime q.num.natAbs m) :
    (ZMod m)ˣ :=
  ZMod.unitOfIsCoprime q.num <| by
    simpa [Int.isCoprime_iff_nat_coprime] using hq

/-- The denominator of a rational number as a residue-class unit. -/
def rationalDenominatorResidueUnit
    (m : ℕ) (q : ℚ) (hq : Nat.Coprime q.den m) :
    (ZMod m)ˣ :=
  ZMod.unitOfIsCoprime (q.den : ℤ) <| by
    simpa [Int.isCoprime_iff_nat_coprime] using hq

/-- Reduction of a rational number whose numerator and denominator are
both prime to `m`. -/
def rationalResidueUnit
    (m : ℕ) (q : ℚ)
    (hnum : Nat.Coprime q.num.natAbs m)
    (hden : Nat.Coprime q.den m) :
    (ZMod m)ˣ :=
  rationalNumeratorResidueUnit m q hnum *
    (rationalDenominatorResidueUnit m q hden)⁻¹

/-- Rational residue units are independent of the chosen equality proof. -/
theorem rationalResidueUnit_congr
    (m : ℕ) {q r : ℚ} (hqr : q = r)
    (hqnum : Nat.Coprime q.num.natAbs m)
    (hqden : Nat.Coprime q.den m)
    (hrnum : Nat.Coprime r.num.natAbs m)
    (hrden : Nat.Coprime r.den m) :
    rationalResidueUnit m q hqnum hqden =
      rationalResidueUnit m r hrnum hrden := by
  subst r
  rfl

/-- Reduction of rational numbers prime to a modulus is multiplicative. -/
theorem rationalResidueUnit_mul
    (m : ℕ) (q r : ℚ)
    (hqnum : Nat.Coprime q.num.natAbs m)
    (hqden : Nat.Coprime q.den m)
    (hrnum : Nat.Coprime r.num.natAbs m)
    (hrden : Nat.Coprime r.den m)
    (hqrnum : Nat.Coprime (q * r).num.natAbs m)
    (hqrden : Nat.Coprime (q * r).den m) :
    rationalResidueUnit m (q * r) hqrnum hqrden =
      rationalResidueUnit m q hqnum hqden *
        rationalResidueUnit m r hrnum hrden := by
  let Nq := rationalNumeratorResidueUnit m q hqnum
  let Dq := rationalDenominatorResidueUnit m q hqden
  let Nr := rationalNumeratorResidueUnit m r hrnum
  let Dr := rationalDenominatorResidueUnit m r hrden
  let Nqr := rationalNumeratorResidueUnit m (q * r) hqrnum
  let Dqr := rationalDenominatorResidueUnit m (q * r) hqrden
  have hcross : Nqr * Dq * Dr = Nq * Nr * Dqr := by
    apply Units.ext
    have h :=
      congrArg (Int.castRingHom (ZMod m)) (Rat.mul_num_den' q r)
    simpa [Nq, Dq, Nr, Dr, Nqr, Dqr,
      rationalNumeratorResidueUnit,
      rationalDenominatorResidueUnit, map_mul] using h
  change Nqr * Dqr⁻¹ = (Nq * Dq⁻¹) * (Nr * Dr⁻¹)
  calc
    Nqr * Dqr⁻¹ =
        (Nqr * Dq * Dr) * (Dq⁻¹ * Dr⁻¹ * Dqr⁻¹) := by
      simp [mul_comm, mul_left_comm, mul_assoc]
    _ = (Nq * Nr * Dqr) * (Dq⁻¹ * Dr⁻¹ * Dqr⁻¹) := by
      rw [hcross]
    _ = (Nq * Dq⁻¹) * (Nr * Dr⁻¹) := by
      simp [mul_comm, mul_left_comm, mul_assoc]

/-- The rational residue unit of one is one. -/
theorem rationalResidueUnit_one (m : ℕ) :
    rationalResidueUnit m 1 (by simp) (by simp) = 1 := by
  apply Units.ext
  simp [rationalResidueUnit, rationalNumeratorResidueUnit,
    rationalDenominatorResidueUnit]

/-- A rational residue unit is one exactly when its numerator and
denominator are congruent modulo the modulus. -/
theorem rationalResidueUnit_eq_one_iff_modEq
    (m : ℕ) (q : ℚ)
    (hnum : Nat.Coprime q.num.natAbs m)
    (hden : Nat.Coprime q.den m) :
    rationalResidueUnit m q hnum hden = 1 ↔
      q.num ≡ (q.den : ℤ) [ZMOD m] := by
  let N := rationalNumeratorResidueUnit m q hnum
  let D := rationalDenominatorResidueUnit m q hden
  rw [← ZMod.intCast_eq_intCast_iff]
  constructor
  · intro h
    have hND : N = D := by
      calc
        N = (N * D⁻¹) * D := by simp
        _ = (1 : (ZMod m)ˣ) * D := by
          rw [show N * D⁻¹ = 1 by
            simpa only [N, D, rationalResidueUnit] using h]
        _ = D := one_mul D
    exact congrArg Units.val hND
  · intro hND
    have hND' : N = D := by
      apply Units.ext
      exact hND
    change N * D⁻¹ = 1
    rw [hND']
    exact mul_inv_cancel D

/-- Send an ideal prime to `(m)` to the residue class of its positive
generator. -/
noncomputable def primeToIdealResidueHom
    (m : ℕ) (hm : m ≠ 0) :
    primeToModulusIdeals (rationalModulus m) →* (ZMod m)ˣ where
  toFun I :=
    rationalResidueUnit m
      (positiveRationalIdealGenerator (I : FractionalIdealGroup ℚ))
      (positiveGenerator_num_coprime hm I)
      (positiveGenerator_den_coprime hm I)
  map_one' := by
    change rationalResidueUnit m
      (positiveRationalIdealGenerator
        (1 : FractionalIdealGroup ℚ)) _ _ = 1
    calc
      rationalResidueUnit m
          (positiveRationalIdealGenerator
            (1 : FractionalIdealGroup ℚ)) _ _ =
        rationalResidueUnit m 1 (by simp) (by simp) :=
          rationalResidueUnit_congr m
            positiveRationalIdealGenerator_one _ _ _ _
      _ = 1 := rationalResidueUnit_one m
  map_mul' I J := by
    let q :=
      positiveRationalIdealGenerator (I : FractionalIdealGroup ℚ)
    let r :=
      positiveRationalIdealGenerator (J : FractionalIdealGroup ℚ)
    have hprodnum : Nat.Coprime (q * r).num.natAbs m := by
      rw [← positiveRationalIdealGenerator_mul]
      exact positiveGenerator_num_coprime hm (I * J)
    have hprodden : Nat.Coprime (q * r).den m := by
      rw [← positiveRationalIdealGenerator_mul]
      exact positiveGenerator_den_coprime hm (I * J)
    change rationalResidueUnit m
        (positiveRationalIdealGenerator
          ((I : FractionalIdealGroup ℚ) *
            (J : FractionalIdealGroup ℚ))) _ _ =
      rationalResidueUnit m q _ _ * rationalResidueUnit m r _ _
    calc
      rationalResidueUnit m
          (positiveRationalIdealGenerator
            ((I : FractionalIdealGroup ℚ) *
              (J : FractionalIdealGroup ℚ))) _ _ =
        rationalResidueUnit m (q * r) hprodnum hprodden :=
          rationalResidueUnit_congr m
            (positiveRationalIdealGenerator_mul I J) _ _ _ _
      _ = rationalResidueUnit m q
              (positiveGenerator_num_coprime hm I)
              (positiveGenerator_den_coprime hm I) *
            rationalResidueUnit m r
              (positiveGenerator_num_coprime hm J)
              (positiveGenerator_den_coprime hm J) :=
        rationalResidueUnit_mul m q r
          (positiveGenerator_num_coprime hm I)
          (positiveGenerator_den_coprime hm I)
          (positiveGenerator_num_coprime hm J)
          (positiveGenerator_den_coprime hm J)
          hprodnum hprodden

@[simp]
theorem primeToIdealResidueHom_apply
    (m : ℕ) (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    primeToIdealResidueHom m hm I =
      rationalResidueUnit m
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ))
        (positiveGenerator_num_coprime hm I)
        (positiveGenerator_den_coprime hm I) :=
  rfl

/-- A positive integer prime to the modulus defines a principal ideal in
the prime-to-modulus ideal group. -/
theorem principalNat_mem_primeToModulusIdeals
    {m a : ℕ} (hm : m ≠ 0) (ha : a ≠ 0)
    (hcop : Nat.Coprime a m) :
    toPrincipalIdeal (𝓞 ℚ) ℚ
        (Units.mk0 (a : ℚ) (by exact_mod_cast ha)) ∈
      primeToModulusIdeals (rationalModulus m) := by
  intro v hv
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : p.Prime :=
    Rat.HeightOneSpectrum.prime_natGenerator v
  have hpm : p ∣ m :=
    (by
      rw [rationalModulus, Modulus.finitePart_narrowOfFinite] at hv
      exact (mem_rationalFiniteModulus_support_iff hm v).mp hv)
  have hpa : ¬ p ∣ a :=
    hp.coprime_iff_not_dvd.mp
      (hcop.coprime_dvd_right hpm).symm
  let : Fact p.Prime := ⟨hp⟩
  have hpval : Rat.padicValuation p (a : ℚ) = 1 := by
    rw [← Int.cast_natCast, Rat.padicValuation_cast]
    exact Int.padicValuation_eq_one_iff.mpr
      (by simpa only [Int.natCast_dvd_natCast] using hpa)
  have hequiv :=
    Rat.HeightOneSpectrum.valuation_equiv_padicValuation v
  have hvval : v.valuation ℚ (a : ℚ) = 1 :=
    hequiv.eq_one_iff_eq_one.mpr hpval
  rw [IdeleGroup.count_toPrincipalIdeal]
  change -WithZero.log (v.valuation ℚ (a : ℚ)) = 0
  rw [hvval]
  rfl

/-- The positive generator of the principal ideal of a positive integer is
that integer. -/
theorem positiveGenerator_toPrincipalIdeal_nat
    {a : ℕ} (ha : 0 < a) :
    positiveRationalIdealGenerator
        (toPrincipalIdeal (𝓞 ℚ) ℚ
          (Units.mk0 (a : ℚ) (by exact_mod_cast ha.ne'))) =
      (a : ℚ) := by
  let x : ℚˣ :=
    Units.mk0 (a : ℚ) (by exact_mod_cast ha.ne')
  apply eq_of_spanSingleton_eq_of_pos
    (positiveRationalIdealGenerator_pos _)
    (by exact_mod_cast ha)
  rw [← rationalFractionalIdeal_eq_span_positiveGenerator]
  calc
    rationalFractionalIdeal
        (toPrincipalIdeal (𝓞 ℚ) ℚ x) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 ℚ))
        (x : ℚ) := by
          simpa only [rationalFractionalIdeal] using
            (coe_toPrincipalIdeal (R := 𝓞 ℚ) (K := ℚ) x)
    _ = FractionalIdeal.spanSingleton
        (nonZeroDivisors (𝓞 ℚ)) (a : ℚ) := rfl

/-- The numerator residue unit of a positive natural cast is its residue
unit. -/
theorem rationalNumeratorResidueUnit_natCast
    (m a : ℕ) (hcop : Nat.Coprime a m) :
    (rationalNumeratorResidueUnit m (a : ℚ)
        (by simpa using hcop) : ZMod m) =
      (a : ZMod m) := by
  simp [rationalNumeratorResidueUnit]

/-- The denominator residue unit of a positive natural cast is one. -/
theorem rationalDenominatorResidueUnit_natCast
    (m a : ℕ) (hden : Nat.Coprime ((a : ℚ).den) m) :
    rationalDenominatorResidueUnit m (a : ℚ) hden = 1 := by
  apply Units.ext
  simp [rationalDenominatorResidueUnit]

/-- Rational reduction of a positive natural cast agrees with ordinary
residue reduction. -/
theorem rationalResidueUnit_natCast
    (m a : ℕ) (hcop : Nat.Coprime a m) :
    (rationalResidueUnit m (a : ℚ)
        (by simpa using hcop) (by simp) : ZMod m) =
      (a : ZMod m) := by
  have hden :
      rationalDenominatorResidueUnit m (a : ℚ) (by simp) = 1 :=
    rationalDenominatorResidueUnit_natCast m a (by simp)
  change
    (rationalNumeratorResidueUnit m (a : ℚ) _ *
      (rationalDenominatorResidueUnit m (a : ℚ) _)⁻¹ :
        (ZMod m)ˣ) =
      (a : ZMod m)
  rw [hden, inv_one, mul_one]
  exact rationalNumeratorResidueUnit_natCast m a hcop

theorem primeToIdealResidueHom_surjective
    (m : ℕ) (hm : m ≠ 0) :
    Function.Surjective (primeToIdealResidueHom m hm) := by
  intro u
  let a : ℕ := (u : ZMod m).val + m
  have ha : 0 < a :=
    Nat.add_pos_right _ (Nat.pos_of_ne_zero hm)
  have hcop : Nat.Coprime a m := by
    change Nat.Coprime ((u : ZMod m).val + m) m
    rw [Nat.coprime_add_self_left]
    exact ZMod.val_coe_unit_coprime u
  let x : ℚˣ :=
    Units.mk0 (a : ℚ) (by exact_mod_cast ha.ne')
  let I : primeToModulusIdeals (rationalModulus m) :=
    ⟨toPrincipalIdeal (𝓞 ℚ) ℚ x,
      principalNat_mem_primeToModulusIdeals hm ha.ne' hcop⟩
  refine ⟨I, ?_⟩
  have hgen :
      positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ) = (a : ℚ) := by
    exact positiveGenerator_toPrincipalIdeal_nat ha
  have hanum :
      Nat.Coprime ((a : ℚ).num.natAbs) m := by
    simpa using hcop
  have haden : Nat.Coprime ((a : ℚ).den) m := by
    simp
  apply Units.ext
  change
    (rationalResidueUnit m
      (positiveRationalIdealGenerator
        (I : FractionalIdealGroup ℚ)) _ _ : ZMod m) =
      (u : ZMod m)
  calc
    (rationalResidueUnit m
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)) _ _ : ZMod m) =
      (rationalResidueUnit m (a : ℚ) hanum haden : ZMod m) :=
        congrArg Units.val
          (rationalResidueUnit_congr m hgen _ _ hanum haden)
    _ = (a : ZMod m) := rationalResidueUnit_natCast m a hcop
    _ = (u : ZMod m) := by
      let : NeZero m := ⟨hm⟩
      change (((u : ZMod m).val + m : ℕ) : ZMod m) =
        (u : ZMod m)
      rw [Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_zmod_val]

/-! ### The local congruence condition over `ℚ` -/

/-- The integral local unit attached to a rational principal idele
component. -/
def principalLocalIntegralUnit
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (v.adicCompletionIntegers ℚ).units :=
  ⟨(IdeleGroup.principalIdele ℚ x).2 v, by
    rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    have hcomp :=
      IdeleGroup.finiteComponent_principalIdele x v
    rw [IdeleGroup.finiteComponent_apply] at hcomp
    rw [hcomp]
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hx]⟩

/-- The integral value underlying a rational principal local unit. -/
def rationalLocalIntegralValue
    (v : HeightOneSpectrum (𝓞 ℚ))
    (y : (v.adicCompletionIntegers ℚ).units) :
    v.adicCompletionIntegers ℚ :=
  ((v.adicCompletionIntegers ℚ).toSubmonoid.unitsEquivUnitsType y :
    (v.adicCompletionIntegers ℚ)ˣ).1

/-- The residue criterion for a rational principal local unit to lie in a
higher-unit group. -/
theorem rationalLocalHigherUnitMap_eq_one_iff
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ)
    (y : (v.adicCompletionIntegers ℚ).units) :
    localHigherUnitMap v n y = 1 ↔
      rationalLocalIntegralValue v y - 1 ∈
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers ℚ)) ^ n := by
  let M :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers ℚ)) ^ n
  change
    Units.map (Ideal.Quotient.mk M).toMonoidHom
        ((v.adicCompletionIntegers ℚ).toSubmonoid.unitsEquivUnitsType y) =
      1 ↔ _
  rw [Units.ext_iff]
  change
    Ideal.Quotient.mk M (rationalLocalIntegralValue v y) =
      Ideal.Quotient.mk M 1 ↔ _
  exact Ideal.Quotient.mk_eq_mk_iff_sub_mem
    (I := M) (rationalLocalIntegralValue v y) 1

/-- Coercing the integral local value recovers the principal finite
component. -/
theorem principalLocalIntegralValue_coe
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (rationalLocalIntegralValue v
      (principalLocalIntegralUnit v x hx) :
        v.adicCompletion ℚ) =
      NumberField.FinitePlace.embedding v (x : ℚ) := by
  change
    ((((IdeleGroup.principalIdele ℚ x).2 v :
      (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ)) =
      NumberField.FinitePlace.embedding v (x : ℚ)
  have hcomp :=
    IdeleGroup.finiteComponent_principalIdele x v
  rw [IdeleGroup.finiteComponent_apply] at hcomp
  exact hcomp

/-- The rational adic-completion equivalence maps powers of maximal
ideals to the corresponding powers in the padic integers. -/
theorem map_maximalIdeal_pow_padicIntEquiv
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    ((IsLocalRing.maximalIdeal
        (v.adicCompletionIntegers ℚ)) ^ n).map
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv =
      Ideal.span
        {(((Rat.HeightOneSpectrum.primesEquiv
          (R := 𝓞 ℚ) v : Nat.Primes) : ℕ) :
          ℤ_[((Rat.HeightOneSpectrum.primesEquiv
            (R := 𝓞 ℚ) v : Nat.Primes) : ℕ)]) ^ n} := by
  rw [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal,
    PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]

/-- Membership of the local integral difference in a maximal-ideal power
is equivalent to the corresponding padic divisibility condition. -/
theorem rationalLocalIntegralValue_sub_mem_iff
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ)
    (z : v.adicCompletionIntegers ℚ) :
    z - 1 ∈
        (IsLocalRing.maximalIdeal
          (v.adicCompletionIntegers ℚ)) ^ n ↔
      PadicInt.toZModPow n
          (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v z) =
        1 := by
  let e :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let M :=
    (IsLocalRing.maximalIdeal
      (v.adicCompletionIntegers ℚ)) ^ n
  constructor
  · intro hz
    have hez : e (z - 1) ∈ M.map e.toRingEquiv :=
      (Ideal.apply_mem_of_equiv_iff
        (I := M) (f := e.toRingEquiv) (x := z - 1)).2 hz
    rw [map_maximalIdeal_pow_padicIntEquiv,
      ← PadicInt.ker_toZModPow n] at hez
    have hzero :
        PadicInt.toZModPow n (e (z - 1)) = 0 :=
      (RingHom.mem_ker).1 hez
    simpa only [map_sub, map_one, sub_eq_zero] using hzero
  · intro hz
    have hzero :
        PadicInt.toZModPow n (e (z - 1)) = 0 := by
      simpa only [map_sub, map_one, sub_eq_zero] using hz
    have hez :
        e (z - 1) ∈ RingHom.ker (PadicInt.toZModPow n) :=
      (RingHom.mem_ker).2 hzero
    rw [PadicInt.ker_toZModPow,
      ← map_maximalIdeal_pow_padicIntEquiv] at hez
    exact
      (Ideal.apply_mem_of_equiv_iff
        (I := M) (f := e.toRingEquiv) (x := z - 1)).1 hez

/-- The rational-prime equivalence identifies the local prime value with
the natural prime generator. -/
@[simp]
theorem primesEquiv_val_eq_natGenerator
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v : Nat.Primes) : ℕ) =
      Rat.HeightOneSpectrum.natGenerator v :=
  rfl

/-- A rational principal finite component lies in a higher-unit group
exactly when its numerator and denominator satisfy the local congruence. -/
theorem principalFiniteComponent_mem_localHigherUnitGroup_iff
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (IdeleGroup.principalIdele ℚ x).2 v ∈
        localHigherUnitGroup v n ↔
      localHigherUnitMap v n
        (principalLocalIntegralUnit v x hx) = 1 := by
  rw [mem_localHigherUnitGroup_iff]
  constructor
  · rintro ⟨y, hy, hymap⟩
    have hy' :
        y = principalLocalIntegralUnit v x hx := by
      apply Subtype.ext
      exact hy
    simpa only [hy'] using hymap
  · intro hmap
    exact ⟨principalLocalIntegralUnit v x hx, rfl, hmap⟩

/-- Multiplying a rational number by its denominator gives its numerator. -/
theorem rational_den_mul_self_eq_num (q : ℚ) :
    (q.den : ℚ) * q = q.num := by
  have hden : (q.den : ℚ) ≠ 0 := by
    exact_mod_cast q.den_ne_zero
  have h := (div_eq_iff hden).mp q.num_div_den
  simpa only [mul_comm] using h.symm

/-- Multiplying the principal local integral value by the denominator
gives the numerator in the completion. -/
theorem principalLocalIntegralValue_den_mul
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    algebraMap ℤ (v.adicCompletionIntegers ℚ) (x : ℚ).den *
        rationalLocalIntegralValue v
          (principalLocalIntegralUnit v x hx) =
      algebraMap ℤ (v.adicCompletionIntegers ℚ) (x : ℚ).num := by
  apply Subtype.ext
  simp only [algebraMap_int_eq, map_natCast, MulMemClass.coe_mul,
    SubringClass.coe_natCast, principalLocalIntegralValue_coe,
    eq_ratCast, eq_intCast, SubringClass.coe_intCast]
  simpa only [map_mul, map_natCast, map_intCast,
    NumberField.FinitePlace.embedding_apply, eq_ratCast] using
    congrArg (NumberField.FinitePlace.embedding v)
      (rational_den_mul_self_eq_num (x : ℚ))

/-- The positive rational prime attached to a finite place. -/
abbrev rationalPadicPrime
    (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  ((Rat.HeightOneSpectrum.primesEquiv
    (R := 𝓞 ℚ) v : Nat.Primes) : ℕ)

/-- In the local residue ring, the denominator times the principal value
equals the numerator. -/
theorem principalLocalResidue_den_mul
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    ((x : ℚ).den : ZMod (rationalPadicPrime v ^ n)) *
        PadicInt.toZModPow n
          (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
            (rationalLocalIntegralValue v
              (principalLocalIntegralUnit v x hx))) =
      ((x : ℚ).num : ZMod (rationalPadicPrime v ^ n)) := by
  let e :=
    Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  have he :=
    congrArg e
      (principalLocalIntegralValue_den_mul v x hx)
  have hden :
      e (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          ((x : ℚ).den : ℤ)) =
        algebraMap ℤ _ ((x : ℚ).den : ℤ) := by
    change e.toAlgEquiv
        (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          ((x : ℚ).den : ℤ)) =
      algebraMap ℤ _ ((x : ℚ).den : ℤ)
    exact e.commutes ((x : ℚ).den : ℤ)
  have hnum :
      e (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          (x : ℚ).num) =
        algebraMap ℤ _ (x : ℚ).num := by
    change e.toAlgEquiv
        (algebraMap ℤ (v.adicCompletionIntegers ℚ)
          (x : ℚ).num) =
      algebraMap ℤ _ (x : ℚ).num
    exact e.commutes (x : ℚ).num
  have he' := he
  rw [map_mul, hden, hnum] at he'
  have hz :=
    congrArg (PadicInt.toZModPow n) he'
  have hnumZ :
      PadicInt.toZModPow n
          (algebraMap ℤ ℤ_[rationalPadicPrime v] (x : ℚ).num) =
        ((x : ℚ).num : ZMod (rationalPadicPrime v ^ n)) := by
    have hcomp :
        (PadicInt.toZModPow n).comp
            (algebraMap ℤ ℤ_[rationalPadicPrime v]) =
          algebraMap ℤ (ZMod (rationalPadicPrime v ^ n)) :=
      RingHom.ext_int _ _
    exact DFunLike.congr_fun hcomp (x : ℚ).num
  rw [hnumZ] at hz
  dsimp only [e] at hz
  simpa only [algebraMap_int_eq, map_mul, map_natCast, map_intCast,
    Int.cast_natCast] using hz

/-- Valuation one at a rational finite place implies that its prime does
not divide the denominator. -/
theorem not_dvd_den_of_valuation_eq_one
    (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    ¬ Rat.HeightOneSpectrum.natGenerator v ∣ (x : ℚ).den := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  let : Fact p.Prime :=
    ⟨Rat.HeightOneSpectrum.prime_natGenerator v⟩
  have hpval : Rat.padicValuation p (x : ℚ) = 1 :=
    (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v).eq_one_iff_eq_one.mp hx
  exact Rat.padicValuation_le_one_iff.mp (le_of_eq hpval)

/-- Rational principal higher-unit membership is equivalent to a
prime-power congruence of numerator and denominator. -/
theorem principalLocalHigherUnit_iff_modEq
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (x : ℚˣ)
    (hx : v.valuation ℚ (x : ℚ) = 1) :
    (IdeleGroup.principalIdele ℚ x).2 v ∈
        localHigherUnitGroup v n ↔
      (x : ℚ).num ≡ ((x : ℚ).den : ℤ)
        [ZMOD (Rat.HeightOneSpectrum.natGenerator v) ^ n] := by
  rw [principalFiniteComponent_mem_localHigherUnitGroup_iff v n x hx,
    rationalLocalHigherUnitMap_eq_one_iff,
    rationalLocalIntegralValue_sub_mem_iff]
  have hp : Nat.Prime (rationalPadicPrime v) :=
    (Rat.HeightOneSpectrum.primesEquiv
      (R := 𝓞 ℚ) v).property
  have hnot :
      ¬ rationalPadicPrime v ∣ (x : ℚ).den := by
    simpa only [primesEquiv_val_eq_natGenerator] using
      not_dvd_den_of_valuation_eq_one v x hx
  have hcop :
      Nat.Coprime (x : ℚ).den (rationalPadicPrime v ^ n) :=
    Nat.Coprime.pow_right n
      (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hunit :
      IsUnit
        ((x : ℚ).den :
          ZMod (rationalPadicPrime v ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hrel :=
    principalLocalResidue_den_mul v n x hx
  rw [← primesEquiv_val_eq_natGenerator v,
    ← Int.natCast_pow, ← ZMod.intCast_eq_intCast_iff]
  constructor
  · intro hw
    calc
      ((x : ℚ).num :
          ZMod (rationalPadicPrime v ^ n)) =
          ((x : ℚ).den :
            ZMod (rationalPadicPrime v ^ n)) := by
        rw [← hrel, hw, mul_one]
      _ = (((x : ℚ).den : ℤ) :
          ZMod (rationalPadicPrime v ^ n)) := by
        simp only [Int.cast_natCast]
  · intro hnd
    apply hunit.mul_left_cancel
    rw [hrel, mul_one]
    simpa only [Int.cast_natCast] using hnd

/-- Congruences modulo pairwise coprime moduli combine to a congruence
modulo their finite product. -/
theorem intModEq_finset_prod_of_pairwise_coprime
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ)
    (hpair :
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Nat.Coprime (f i) (f j))
    {a b : ℤ}
    (hmod : ∀ i ∈ s, a ≡ b [ZMOD f i]) :
    a ≡ b [ZMOD ∏ i ∈ s, f i] := by
  induction s using Finset.induction_on with
  | empty =>
      exact Int.modEq_of_dvd (one_dvd (b - a))
  | @insert i s hi ih =>
      have hcop :
          Nat.Coprime (f i) (∏ j ∈ s, f j) := by
        apply Nat.Coprime.prod_right
        intro j hj
        exact hpair i (Finset.mem_insert_self i s) j
          (Finset.mem_insert_of_mem hj)
          (fun hij => hi (hij ▸ hj))
      have hcopInt :
          ((f i : ℤ).natAbs).Coprime
            ((∏ j ∈ s, (f j : ℤ)).natAbs) := by
        rw [show (∏ j ∈ s, (f j : ℤ)) =
          ((∏ j ∈ s, f j : ℕ) : ℤ) by norm_cast]
        simpa only [Int.natAbs_natCast] using hcop
      rw [Finset.prod_insert hi]
      apply
        (Int.modEq_and_modEq_iff_modEq_mul hcopInt).mp
      constructor
      · exact hmod i (Finset.mem_insert_self i s)
      · apply ih
        · intro j hj k hk hjk
          exact hpair j (Finset.mem_insert_of_mem hj) k
            (Finset.mem_insert_of_mem hk) hjk
        · intro j hj
          exact hmod j (Finset.mem_insert_of_mem hj)

/-- Congruences modulo every prime-power factor of a natural number
combine to a congruence modulo that number. -/
theorem intModEq_of_primePower_modEq
    {m : ℕ} (hm : m ≠ 0) {a b : ℤ}
    (h :
      ∀ p : m.primeFactors,
        a ≡ b [ZMOD (p : ℕ) ^ m.factorization p]) :
    a ≡ b [ZMOD m] := by
  let f : m.primeFactors → ℕ :=
    fun p => (p : ℕ) ^ m.factorization p
  have hprod :
      a ≡ b [ZMOD ∏ p : m.primeFactors, f p] := by
    apply intModEq_finset_prod_of_pairwise_coprime
      (Finset.univ : Finset m.primeFactors) f
    · intro p _ q _ hpq
      exact
        Nat.pairwise_coprime_pow_primeFactors_factorization hpq
    · intro p _
      exact h p
  have hmprod :
      (m : ℤ) = ∏ p : m.primeFactors, (f p : ℤ) := by
    exact_mod_cast
      Nat.prod_primeFactors_coe_pow_factorization hm
  rw [hmprod]
  exact hprod

/-- Every prime-power factor determined by a factorization divides the
original natural number. -/
theorem primePower_factorization_dvd
    {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    p ^ m.factorization p ∣ m :=
  (hp.pow_dvd_iff_le_factorization hm).2 le_rfl

/-- The infinite component of a rational principal idele is positive
exactly when the rational number is positive. -/
theorem principalIdele_infinite_mem_iff_pos
    (x : ℚˣ) :
    (IdeleGroup.principalIdele ℚ x).1 ∈
        narrowInfiniteCongruenceSubgroup (K := ℚ) ↔
      0 < (x : ℚ) := by
  rw [mem_narrowInfiniteCongruenceSubgroup_iff]
  constructor
  · intro hx
    have hpos :=
      (mem_infinitePositiveSubgroup_iff
        Rat.infinitePlace
        (ContinuousMulEquiv.piUnits
          (IdeleGroup.principalIdele ℚ x).1
          Rat.infinitePlace)).1
        (hx Rat.infinitePlace)
        Rat.isReal_infinitePlace
    change
      0 <
        NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
          Rat.isReal_infinitePlace
          ((IdeleGroup.infiniteComponent Rat.infinitePlace (IdeleGroup.principalIdele ℚ x) :
            Rat.infinitePlace.Completionˣ) : Rat.infinitePlace.Completion) at hpos
    rw [IdeleGroup.infiniteComponent_principalIdele,
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe] at hpos
    have hpos' : (0 : ℝ) < ((x : ℚ) : ℝ) := by
      simpa only [WithAbs.equiv_apply, WithAbs.ofAbs_toAbs,
        eq_ratCast] using hpos
    exact_mod_cast hpos'
  · intro hx v
    rw [mem_infinitePositiveSubgroup_iff]
    intro hv
    change
      0 <
        NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
          hv
          ((IdeleGroup.infiniteComponent v (IdeleGroup.principalIdele ℚ x) :
            v.Completionˣ) : v.Completion)
    rw [IdeleGroup.infiniteComponent_principalIdele,
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
    simpa only [WithAbs.equiv_apply, WithAbs.ofAbs_toAbs,
      eq_ratCast] using (show
      (0 : ℝ) < ((x : ℚ) : ℝ) by exact_mod_cast hx)

/-- The principal idele of the positive generator satisfies the
prime-to-modulus congruence condition exactly when its rational residue is
one. -/
theorem principalIdele_positiveGenerator_mem_primeTo_iff_modEq
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    IdeleGroup.principalIdele ℚ
        (positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ)) ∈
        idelePrimeToModulusSubgroup (rationalModulus m) ↔
      (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).num ≡
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).den
        [ZMOD m] := by
  let x :=
    positiveRationalIdealGeneratorUnit
      (I : FractionalIdealGroup ℚ)
  constructor
  · intro hx
    apply intModEq_of_primePower_modEq hm
    intro p
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      rationalPrime
        ⟨p, (Nat.mem_primeFactors.mp p.2).1⟩
    have hvgen : Rat.HeightOneSpectrum.natGenerator v = (p : ℕ) :=
      natGenerator_rationalPrime
        ⟨p, (Nat.mem_primeFactors.mp p.2).1⟩
    have hv : v ∈ (rationalModulus m).finitePart.support := by
      rw [rationalModulus, Modulus.finitePart_narrowOfFinite]
      rw [mem_rationalFiniteModulus_support_iff hm]
      rw [hvgen]
      exact (Nat.mem_primeFactors.mp p.2).2.1
    have hcount := I.property v hv
    rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
      (I : FractionalIdealGroup ℚ)] at hcount
    have hxval : v.valuation ℚ (x : ℚ) = 1 :=
      valuation_eq_one_of_principal_count_eq_zero x v hcount
    have hlocal :=
      (principalLocalHigherUnit_iff_modEq v
        ((rationalModulus m).finitePart v) x hxval).1
        (hx.2 v hv)
    rw [rationalModulus_finitePart_apply, hvgen] at hlocal
    simpa only [x, positiveRationalIdealGeneratorUnit_val] using hlocal
  · intro hmod
    constructor
    · change
        (IdeleGroup.principalIdele ℚ x).1 ∈
          (Modulus.narrowOfFinite
            (rationalFiniteModulus m)).infiniteCongruenceSubgroup
      rw [Modulus.infiniteCongruenceSubgroup_narrowOfFinite]
      exact
        (principalIdele_infinite_mem_iff_pos x).2
          (positiveRationalIdealGenerator_pos
            (I : FractionalIdealGroup ℚ))
    · intro v hv
      have hcount := I.property v hv
      rw [← toPrincipalIdeal_positiveRationalIdealGeneratorUnit
        (I : FractionalIdealGroup ℚ)] at hcount
      have hxval : v.valuation ℚ (x : ℚ) = 1 :=
        valuation_eq_one_of_principal_count_eq_zero x v hcount
      apply
        (principalLocalHigherUnit_iff_modEq v
          ((rationalModulus m).finitePart v) x hxval).2
      rw [rationalModulus_finitePart_apply]
      have hpow :
          Rat.HeightOneSpectrum.natGenerator v ^
              m.factorization
                (Rat.HeightOneSpectrum.natGenerator v) ∣
            m :=
        primePower_factorization_dvd hm
          (Rat.HeightOneSpectrum.prime_natGenerator v)
      simpa only [x, positiveRationalIdealGeneratorUnit_val,
        Int.natCast_pow] using
        hmod.of_dvd (Int.natCast_dvd_natCast.mpr hpow)

/-- Over `ℚ`, the ideal-theoretic ray subgroup consists precisely of the
positive principal generators congruent to one modulo `m`. -/
theorem mem_principalRayIdealSubgroup_iff_modEq
    {m : ℕ} (hm : m ≠ 0)
    (I : primeToModulusIdeals (rationalModulus m)) :
    I ∈ principalRayIdealSubgroup (rationalModulus m) ↔
      (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).num ≡
        (positiveRationalIdealGenerator
          (I : FractionalIdealGroup ℚ)).den
        [ZMOD m] := by
  constructor
  · intro hI
    obtain ⟨x, hx, hideal⟩ :=
      (mem_principalRayIdealSubgroup_iff
        (rationalModulus m) I).1 hI
    have hxinf :
        (IdeleGroup.principalIdele ℚ x).1 ∈
          narrowInfiniteCongruenceSubgroup (K := ℚ) := by
      have hxinf' := hx.1
      change
        (IdeleGroup.principalIdele ℚ x).1 ∈
          (Modulus.narrowOfFinite
            (rationalFiniteModulus m)).infiniteCongruenceSubgroup at hxinf'
      rw [Modulus.infiniteCongruenceSubgroup_narrowOfFinite] at hxinf'
      exact hxinf'
    have hxpos : 0 < (x : ℚ) :=
      (principalIdele_infinite_mem_iff_pos x).1 hxinf
    have hxgen :
        (x : ℚ) =
          positiveRationalIdealGenerator
            (I : FractionalIdealGroup ℚ) := by
      apply eq_of_spanSingleton_eq_of_pos hxpos
        (positiveRationalIdealGenerator_pos
          (I : FractionalIdealGroup ℚ))
      calc
        FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 ℚ)) (x : ℚ) =
          rationalFractionalIdeal
            (toPrincipalIdeal (𝓞 ℚ) ℚ x) := by
              exact
                (coe_toPrincipalIdeal
                  (R := 𝓞 ℚ) (K := ℚ) x).symm
        _ = rationalFractionalIdeal
            (I : FractionalIdealGroup ℚ) :=
          congrArg rationalFractionalIdeal hideal
        _ = FractionalIdeal.spanSingleton
            (nonZeroDivisors (𝓞 ℚ))
            (positiveRationalIdealGenerator
              (I : FractionalIdealGroup ℚ)) :=
          rationalFractionalIdeal_eq_span_positiveGenerator
            (I : FractionalIdealGroup ℚ)
    have hxu :
        x = positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ) := by
      apply Units.ext
      exact hxgen
    apply
      (principalIdele_positiveGenerator_mem_primeTo_iff_modEq
        hm I).1
    simpa only [← hxu] using hx
  · intro hmod
    apply
      (mem_principalRayIdealSubgroup_iff
        (rationalModulus m) I).2
    exact
      ⟨positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ),
        (principalIdele_positiveGenerator_mem_primeTo_iff_modEq
          hm I).2 hmod,
        toPrincipalIdeal_positiveRationalIdealGeneratorUnit
          (I : FractionalIdealGroup ℚ)⟩

/-- The residue map on ideals prime to `(m)` has exactly the ray-principal
ideals as its kernel. -/
theorem primeToIdealResidueHom_ker
    (m : ℕ) (hm : m ≠ 0) :
    (primeToIdealResidueHom m hm).ker =
      principalRayIdealSubgroup (rationalModulus m) := by
  ext I
  rw [MonoidHom.mem_ker,
    mem_principalRayIdealSubgroup_iff_modEq hm I,
    primeToIdealResidueHom_apply]
  exact
    rationalResidueUnit_eq_one_iff_modEq m
      (positiveRationalIdealGenerator
        (I : FractionalIdealGroup ℚ))
      (positiveGenerator_num_coprime hm I)
      (positiveGenerator_den_coprime hm I)

/-- In ideal-theoretic form,
the ray ideal class group of `ℚ` modulo `(m)` is `(ℤ/mℤ)ˣ`. -/
noncomputable def idealRayClassGroupEquivZModUnits
    (m : ℕ) (hm : m ≠ 0) :
    IdealRayClassGroup (rationalModulus m) ≃*
      (ZMod m)ˣ := by
  exact
    (QuotientGroup.quotientMulEquivOfEq
      (primeToIdealResidueHom_ker m hm).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (primeToIdealResidueHom m hm)
        (primeToIdealResidueHom_surjective m hm))

/-- In idelic form,
the idelic ray class group of `ℚ` modulo `(m)` is `(ℤ/mℤ)ˣ`. -/
noncomputable def rationalRayClassGroupEquivZModUnits
    (m : ℕ) (hm : m ≠ 0) :
    RayClassGroup (rationalModulus m) ≃*
      (ZMod m)ˣ :=
  (rayClassGroupEquivIdealRayClassGroup
      (rationalModulus m)).trans
    (idealRayClassGroupEquivZModUnits m hm)

end RayClass

end

end
