-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0012
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Div
public import DZ436.P0009
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Nakayama

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.Theory.Core
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-! Provides the public declarations in the `ValuationTheory.AbsoluteValue.Theory` Lean module. -/

noncomputable section

open Filter
open scoped BigOperators Topology

namespace LubinTate
namespace Valuations

/-- For a normalized exponential valuation, the principal-power ideal `π^n𝒪` attached to
a normalized prime element is the `n`-th power of the positive-value maximal ideal. -/
theorem uniformizerPowerIdeal_primeElement_eq_exponentialMaxIdeal_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n =
      (exponentialMaxIdeal v) ^ n := by
  rw [uniformizerPowerIdeal]
  exact (exponentialMaxIdeal_pow_eq_span_primeElement_pow_of_normalized
    hv hπ n).symm

/-- The same identification, expressed using mathlib's maximal ideal of the
valuation ring. -/
theorem uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n =
      (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n := by
  rw [← exponentialMaxIdeal_eq_maximalIdeal v]
  exact uniformizerPowerIdeal_primeElement_eq_exponentialMaxIdeal_pow_of_normalized
    hv hπ n

/-- The ideal structure theorem for discrete valuation rings, successive-quotient part in maximal-ideal notation:
`𝒪/𝔭 ≃+ 𝔭^n/𝔭^(n+1)`.  This retains the additive structure supplied by the
generic quotient-of-powers theorem instead of weakening it to a bare
bijection. -/
noncomputable def residue_addEquiv_maximalIdeal_pow_quotient
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialValuationSubring v ⧸
      IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ≃+
      Ideal.map
        (Ideal.Quotient.mk
          ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ (n + 1)))
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n) := by
  haveI : IsDiscreteValuationRing (exponentialValuationSubring v) :=
    normalizedExponentialValuationSubring_isDiscreteValuationRing hv hπ
  exact
    (Ideal.quotEquivPowQuotPowSucc
      (IsPrincipalIdealRing.principal
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)))
      (IsDiscreteValuationRing.not_a_field (exponentialValuationSubring v))
      n).toAddEquiv.trans
      (Ideal.powQuotPowSuccLinearEquivMapMkPowSuccPow
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) n).toAddEquiv

/-- The ideal structure theorem for discrete valuation rings, successive-quotient part in the principal-power notation `π^n𝒪`: `𝒪/(π) ≃+ π^n𝒪/π^(n+1)𝒪`, represented as the image of `π^n𝒪`
inside `𝒪/π^(n+1)𝒪`. -/
noncomputable def residue_addEquiv_uniformizerPowerIdeal_quotient
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (exponentialValuationSubring v ⧸
      uniformizerPowerIdeal (primeElementInValuationSubring v hπ) 1) ≃+
      Ideal.map
        (Ideal.Quotient.mk
          (uniformizerPowerIdeal (primeElementInValuationSubring v hπ) (n + 1)))
        (uniformizerPowerIdeal (primeElementInValuationSubring v hπ) n) := by
  rw [uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ 1,
    pow_one,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ (n + 1)]
  exact residue_addEquiv_maximalIdeal_pow_quotient hv hπ n

/-- The graded piece `π^n𝒪 / π^{n+1}𝒪` as an additive quotient. -/
def uniformizerGradedPiece {O : Type*} [CommRing O] (π : O) (n : ℕ) : Type _ :=
  (uniformizerPowerIdeal π n) ⧸
    (Submodule.comap (uniformizerPowerIdeal π n).subtype
      (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
        Submodule O (uniformizerPowerIdeal π n))

/-- A uniformizer graded piece inherits an additive commutative group structure. -/
instance uniformizerGradedPieceAddCommGroup
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    AddCommGroup (uniformizerGradedPiece π n) := by
  change AddCommGroup
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  infer_instance

/-- A uniformizer graded piece is a module over the valuation subring. -/
instance uniformizerGradedPieceModule
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Module O (uniformizerGradedPiece π n) := by
  change Module O
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  infer_instance

/-- Explicit access to the submodule quotient implementing a uniformizer
graded piece. -/
def uniformizerGradedPieceConcreteLinearEquiv
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    uniformizerGradedPiece π n ≃ₗ[O]
      ((uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n))) := by
  change
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n))) ≃ₗ[O]
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  exact LinearEquiv.refl O _

/-- The canonical class map into `π^n𝒪 / π^(n+1)𝒪`. -/
def uniformizerGradedPieceMk
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    uniformizerPowerIdeal π n →ₗ[O] uniformizerGradedPiece π n := by
  change uniformizerPowerIdeal π n →ₗ[O]
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)))
  exact Submodule.mkQ _

/-- The concrete graded-piece equivalence sends a quotient representative to the same coset. -/
@[simp] theorem uniformizerGradedPieceConcreteLinearEquiv_mk
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceConcreteLinearEquiv π n
        (uniformizerGradedPieceMk π n a) =
      Submodule.Quotient.mk a :=
  rfl

/-- The canonical map onto a uniformizer graded piece is surjective. -/
theorem uniformizerGradedPieceMk_surjective
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    Function.Surjective (uniformizerGradedPieceMk π n) :=
  Submodule.mkQ_surjective _

/-- Eliminate a uniformizer graded-piece class through its canonical
representatives. -/
protected theorem uniformizerGradedPiece.inductionOn
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    {motive : uniformizerGradedPiece π n → Prop}
    (q : uniformizerGradedPiece π n)
    (h : ∀ a : uniformizerPowerIdeal π n,
      motive (uniformizerGradedPieceMk π n a)) :
    motive q := by
  change motive
    (show
      (uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n)) from q)
  refine Quotient.inductionOn q ?_
  intro a
  exact h a

/-- Descend a linear map that vanishes on `π^(n+1)𝒪` inside `π^n𝒪`. -/
def uniformizerGradedPieceLinearLift
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (π : O) (n : ℕ)
    (f : uniformizerPowerIdeal π n →ₗ[O] M)
    (h :
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)) ≤ f.ker) :
    uniformizerGradedPiece π n →ₗ[O] M := by
  change
    ((uniformizerPowerIdeal π n) ⧸
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n))) →ₗ[O] M
  exact
    (Submodule.comap (uniformizerPowerIdeal π n).subtype
      (uniformizerPowerIdeal π (n + 1) : Submodule O O)).liftQ f h

/-- A linear lift from the graded piece evaluates on representatives by the supplied map. -/
@[simp] theorem uniformizerGradedPieceLinearLift_mk
    {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M]
    (π : O) (n : ℕ)
    (f : uniformizerPowerIdeal π n →ₗ[O] M)
    (h :
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
          Submodule O (uniformizerPowerIdeal π n)) ≤ f.ker)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceLinearLift π n f h
        (uniformizerGradedPieceMk π n a) = f a :=
  rfl

/-- A graded-piece class is zero exactly when its representative lies in the next
filtration step. -/
theorem uniformizerGradedPieceMk_eq_zero_iff
    {O : Type*} [CommRing O] (π : O) (n : ℕ)
    (a : uniformizerPowerIdeal π n) :
    uniformizerGradedPieceMk π n a = 0 ↔
      a ∈
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n)) := by
  change
    (Submodule.Quotient.mk a :
      (uniformizerPowerIdeal π n) ⧸
        (Submodule.comap (uniformizerPowerIdeal π n).subtype
          (uniformizerPowerIdeal π (n + 1) : Submodule O O) :
            Submodule O (uniformizerPowerIdeal π n))) = 0 ↔ _
  exact
    Submodule.Quotient.mk_eq_zero
      (Submodule.comap (uniformizerPowerIdeal π n).subtype
        (uniformizerPowerIdeal π (n + 1) : Submodule O O))

/-- The higher-unit condition `u ∈ 1 + π^n𝒪`. -/
def HigherUnit {O : Type*} [CommRing O] (π : O) (n : ℕ) (u : Oˣ) : Prop :=
  ∃ a : O, (u : O) = 1 + π ^ n * a

/-- The higher-unit condition is equivalently `u - 1 ∈ π^n𝒪`. -/
theorem higherUnit_iff_sub_one_mem_powerIdeal {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : Oˣ) :
    HigherUnit π n u ↔ (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
  constructor
  · rintro ⟨a, ha⟩
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton']
    refine ⟨a, ?_⟩
    rw [ha]
    ring
  · intro hu
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton'] at hu
    rcases hu with ⟨a, ha⟩
    use a
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + a * π ^ n := by rw [← ha]
      _ = 1 + π ^ n * a := by ring

/-- The higher unit group `U⁽ⁿ⁾ = 1 + π^n𝒪`, as an actual subgroup of `Oˣ`. -/
def higherUnitSubgroup {O : Type*} [CommRing O] (π : O) (n : ℕ) : Subgroup Oˣ where
  carrier := {u | HigherUnit π n u}
  one_mem' := by
    use 0
    simp
  mul_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    use a + b + π ^ n * a * b
    calc
      ((u * v : Oˣ) : O) = (u : O) * (v : O) := rfl
      _ = (1 + π ^ n * a) * (1 + π ^ n * b) := by rw [ha, hb]
      _ = 1 + π ^ n * (a + b + π ^ n * a * b) := by ring
  inv_mem' := by
    rintro u ⟨a, ha⟩
    use -((u⁻¹ : Oˣ) : O) * a
    have hmul : ((u⁻¹ : Oˣ) : O) * (u : O) = 1 := by
      simp
    calc
      ((u⁻¹ : Oˣ) : O) =
          ((u⁻¹ : Oˣ) : O) * (u : O) -
            ((u⁻¹ : Oˣ) : O) * ((u : O) - 1) := by
        ring
      _ = 1 - ((u⁻¹ : Oˣ) : O) * ((u : O) - 1) := by
        rw [hmul]
      _ = 1 + π ^ n * (-((u⁻¹ : Oˣ) : O) * a) := by
        rw [ha]
        ring

/-- Membership in a higher-unit subgroup is characterized by proximity to one at the given level. -/
@[simp]
theorem mem_higherUnitSubgroup {O : Type*} [CommRing O]
    {π : O} {n : ℕ} {u : Oˣ} :
    u ∈ higherUnitSubgroup π n ↔ HigherUnit π n u :=
  Iff.rfl

/-- Membership in the higher-unit subgroup is equivalently `u - 1 ∈ π^n𝒪`. -/
theorem mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal
    {O : Type*} [CommRing O] {π : O} {n : ℕ} {u : Oˣ} :
    u ∈ higherUnitSubgroup π n ↔ (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
  exact Iff.trans mem_higherUnitSubgroup
    (higherUnit_iff_sub_one_mem_powerIdeal π n u)

/-- For a normalized exponential valuation, higher units defined by a normalized
prime element are exactly units congruent to `1` modulo the corresponding
power of the maximal ideal. -/
theorem mem_higherUnitSubgroup_primeElement_iff_sub_one_mem_maximalIdeal_pow
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) {n : ℕ}
    {u : (exponentialValuationSubring v)ˣ} :
    u ∈ higherUnitSubgroup (primeElementInValuationSubring v hπ) n ↔
      (u : exponentialValuationSubring v) - 1 ∈
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n := by
  rw [mem_higherUnitSubgroup_iff_sub_one_mem_powerIdeal,
    uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n]

/-- The coefficient in a higher-unit representation is unique in a domain. -/
theorem higherUnit_coeff_unique {O : Type*} [CommRing O] [IsDomain O]
    {π : O} {n : ℕ} (hπ0 : π ≠ 0) {u : Oˣ} {a b : O}
    (ha : (u : O) = 1 + π ^ n * a)
    (hb : (u : O) = 1 + π ^ n * b) :
    a = b := by
  have hpow : π ^ n ≠ 0 := pow_ne_zero n hπ0
  have hmul : π ^ n * a = π ^ n * b := by
    have h : 1 + π ^ n * a = 1 + π ^ n * b := by
      rw [← ha, ← hb]
    exact add_left_cancel h
  exact mul_left_cancel₀ hpow hmul

/-- A chosen coefficient `a` for an element of `U⁽ⁿ⁾ = 1 + π^n𝒪`. -/
noncomputable def chosenHigherUnitCoeff {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : higherUnitSubgroup π n) : O :=
  Classical.choose (show HigherUnit π n (u : Oˣ) from u.property)

/-- The chosen coefficient really represents the higher unit. -/
theorem chosenHigherUnitCoeff_spec {O : Type*} [CommRing O]
    (π : O) (n : ℕ) (u : higherUnitSubgroup π n) :
    ((u : Oˣ) : O) = 1 + π ^ n * chosenHigherUnitCoeff π n u :=
  Classical.choose_spec (show HigherUnit π n (u : Oˣ) from u.property)

/-- The chosen coefficient agrees with any displayed representation. -/
theorem chosenHigherUnitCoeff_eq_of_repr {O : Type*} [CommRing O] [IsDomain O]
    {π : O} {n : ℕ} (hπ0 : π ≠ 0) {u : higherUnitSubgroup π n} {a : O}
    (ha : ((u : Oˣ) : O) = 1 + π ^ n * a) :
    chosenHigherUnitCoeff π n u = a :=
  higherUnit_coeff_unique hπ0 (chosenHigherUnitCoeff_spec π n u) ha

/-- The higher-unit filtration is decreasing. -/
theorem higherUnitSubgroup_succ_le {O : Type*} [CommRing O]
    (π : O) (n : ℕ) :
    higherUnitSubgroup π (n + 1) ≤ higherUnitSubgroup π n := by
  rintro u ⟨a, ha⟩
  use π * a
  calc
    (u : O) = 1 + π ^ (n + 1) * a := ha
    _ = 1 + π ^ n * (π * a) := by
      rw [pow_succ']
      ring

/-- The zeroth higher-unit subgroup is the whole unit group. -/
theorem higherUnitSubgroup_zero_eq_top {O : Type*} [CommRing O]
    (π : O) :
    higherUnitSubgroup π 0 = ⊤ := by
  ext u
  constructor
  · intro _
    trivial
  · intro _
    use (u : O) - 1
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + π ^ 0 * ((u : O) - 1) := by ring

/-- The higher-unit filtration is decreasing for arbitrary comparable indices. -/
theorem higherUnitSubgroup_le_of_le {O : Type*} [CommRing O]
    (π : O) {m n : ℕ} (hmn : m ≤ n) :
    higherUnitSubgroup π n ≤ higherUnitSubgroup π m := by
  rintro u ⟨a, ha⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  use π ^ k * a
  calc
    (u : O) = 1 + π ^ (m + k) * a := ha
    _ = 1 + π ^ m * (π ^ k * a) := by
      rw [pow_add]
      ring

/-- In a local ring, adding an element of the maximal ideal to `1` gives a unit. -/
theorem isUnit_one_add_of_mem_maximalIdeal {O : Type*} [CommRing O] [IsLocalRing O]
    {x : O} (hx : x ∈ IsLocalRing.maximalIdeal O) :
    IsUnit (1 + x) := by
  have hx_nonunit : x ∈ nonunits O := (IsLocalRing.mem_maximalIdeal x).mp hx
  have hneg_nonunit : -x ∈ nonunits O := by
    rw [mem_nonunits_iff] at hx_nonunit ⊢
    exact mt (fun h => (IsUnit.neg_iff x).mp h) hx_nonunit
  have hunit : IsUnit (1 - (-x)) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-x) hneg_nonunit
  simpa using hunit

/-- Reduction of units modulo an ideal. -/
def unitReduction {O : Type*} [CommRing O] (I : Ideal O) : Oˣ →* (O ⧸ I)ˣ :=
  Units.map (Ideal.Quotient.mk I).toMonoidHom

/-- Unit reduction is the residue of the underlying valuation-ring unit. -/
@[simp]
theorem unitReduction_apply {O : Type*} [CommRing O] (I : Ideal O) (u : Oˣ) :
    (unitReduction I u : O ⧸ I) = Ideal.Quotient.mk I (u : O) :=
  rfl

/-- The kernel of reduction modulo `π^n𝒪` is the higher unit group `1 + π^n𝒪`. -/
theorem unitReduction_ker_powerIdeal {O : Type*} [CommRing O]
    (π : O) (n : ℕ) :
    (unitReduction (uniformizerPowerIdeal π n)).ker = higherUnitSubgroup π n := by
  ext u
  constructor
  · intro hu
    have hval :
        Ideal.Quotient.mk (uniformizerPowerIdeal π n) (u : O) = 1 := by
      simpa [unitReduction] using congrArg Units.val hu
    have hmem : (u : O) - 1 ∈ uniformizerPowerIdeal π n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simp [map_sub, hval]
    rw [uniformizerPowerIdeal, Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨a, ha⟩
    use a
    calc
      (u : O) = 1 + ((u : O) - 1) := by ring
      _ = 1 + π ^ n * a := by rw [ha]
  · rintro ⟨a, ha⟩
    rw [MonoidHom.mem_ker]
    ext
    change Ideal.Quotient.mk (uniformizerPowerIdeal π n) (u : O) = 1
    rw [ha]
    rw [← (Ideal.Quotient.mk (uniformizerPowerIdeal π n)).map_one]
    apply Ideal.Quotient.eq.mpr
    have hπ : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (by simp)
    simpa using (uniformizerPowerIdeal π n).mul_mem_right a hπ

/-- For a normalized exponential valuation, the kernel of reduction modulo
`maximalIdeal^n` is the higher-unit subgroup attached to a normalized prime element. -/
theorem unitReduction_ker_maximalIdeal_pow_primeElement_of_normalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ) :
    (unitReduction
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)).ker =
      higherUnitSubgroup (primeElementInValuationSubring v hπ) n := by
  rw [← uniformizerPowerIdeal_primeElement_eq_maximalIdeal_pow_of_normalized hv hπ n]
  exact unitReduction_ker_powerIdeal (primeElementInValuationSubring v hπ) n

/-- A local quotient map induces a surjection on unit groups. -/
theorem unitReduction_surjective_of_isLocalHom {O : Type*} [CommRing O]
    (I : Ideal O) [IsLocalHom (Ideal.Quotient.mk I)] :
    Function.Surjective (unitReduction I) := by
  exact IsLocalRing.surjective_units_map_of_local_ringHom
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective inferInstance

/-- For a exponential valuation ring, the quotient map modulo
`maximalIdeal^n` is local for `n ≥ 1`. -/
theorem unitReduction_isLocalHom_maximalIdeal_pow_of_pos
    {K : Type*} [Field K] (v : ExponentialValuation K)
    {n : ℕ} (hn : 1 ≤ n) :
    IsLocalHom
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)) := by
  have hn0 : n ≠ 0 := by
    omega
  have hpow_le :
      (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n ≤
        IsLocalRing.maximalIdeal (exponentialValuationSubring v) :=
    Ideal.pow_le_self hn0
  exact
    isLocalHom_of_le_jacobson_bot
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)
      (hpow_le.trans
        (IsLocalRing.maximalIdeal_le_jacobson
          (⊥ : Ideal (exponentialValuationSubring v))))

/-- The first-isomorphism-theorem form of the unit quotient modulo `π^n𝒪`. -/
noncomputable def unitsModPowerIdealEquivOfSurjective {O : Type*} [CommRing O]
    (π : O) (n : ℕ)
    (hsurj : Function.Surjective (unitReduction (uniformizerPowerIdeal π n))) :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
      (unitReduction_ker_powerIdeal π n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitReduction (uniformizerPowerIdeal π n)) hsurj)

/-- If reduction modulo `π^n𝒪` is a local quotient, then
`Oˣ/U⁽ⁿ⁾` is the unit group of `O/π^n𝒪`.
-/
noncomputable def unitsModPowerIdealEquivOfIsLocalHom {O : Type*} [CommRing O]
    (π : O) (n : ℕ) [IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n))] :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ :=
  unitsModPowerIdealEquivOfSurjective π n
    (unitReduction_surjective_of_isLocalHom (uniformizerPowerIdeal π n))

/-- The first-isomorphism-theorem form for a normalized exponential-valuation ring,
modulo `maximalIdeal^n`, assuming surjectivity of reduction on units. -/
noncomputable def unitsModMaximalIdealPowEquivOfSurjectiveNormalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) (n : ℕ)
    (hsurj : Function.Surjective
      (unitReduction
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))) :
    ((exponentialValuationSubring v)ˣ ⧸
        higherUnitSubgroup (primeElementInValuationSubring v hπ) n) ≃*
      (exponentialValuationSubring v ⧸
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
      (unitReduction_ker_maximalIdeal_pow_primeElement_of_normalized
        hv hπ n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (unitReduction
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))
      hsurj)

/-- For a normalized exponential-valuation ring and `n ≥ 1`,
`Oˣ/U⁽ⁿ⁾` is the unit group of `O/maximalIdeal^n`. -/
noncomputable def unitsModMaximalIdealPowEquivOfNormalized
    {K : Type*} [Field K] {v : ExponentialValuation K}
    (hv : NormalizedExponentialValuation v) {π : K}
    (hπ : PrimeElementFor v π) {n : ℕ} (hn : 1 ≤ n) :
    ((exponentialValuationSubring v)ˣ ⧸
        higherUnitSubgroup (primeElementInValuationSubring v hπ) n) ≃*
      (exponentialValuationSubring v ⧸
        (IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)ˣ := by
  letI : IsLocalHom
      (Ideal.Quotient.mk
        ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n)) :=
    unitReduction_isLocalHom_maximalIdeal_pow_of_pos v hn
  exact unitsModMaximalIdealPowEquivOfSurjectiveNormalized hv hπ n
    (unitReduction_surjective_of_isLocalHom
      ((IsLocalRing.maximalIdeal (exponentialValuationSubring v)) ^ n))

/-- For `n ≥ 1`, the ideal `π^n𝒪` is contained in `(π)`. -/
theorem uniformizerPowerIdeal_le_span_singleton {O : Type*} [CommRing O]
    {π : O} {n : ℕ} (hn : 1 ≤ n) :
    uniformizerPowerIdeal π n ≤ Ideal.span ({π} : Set O) := by
  cases n with
  | zero => cases hn
  | succ n =>
      rw [uniformizerPowerIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨π ^ n, by simp [pow_succ, mul_comm]⟩

/-- In a DVR, `π^n𝒪` lies in the Jacobson radical for `n ≥ 1` and `π` irreducible. -/
theorem uniformizerPowerIdeal_le_jacobson_bot {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    uniformizerPowerIdeal π n ≤ Ideal.jacobson (⊥ : Ideal O) := by
  have hmax : (Ideal.span ({π} : Set O)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hπ
  have hspan : Ideal.span ({π} : Set O) = IsLocalRing.maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal hmax
  exact (uniformizerPowerIdeal_le_span_singleton (π := π) hn).trans
    (by rw [hspan]; exact IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal O))

/-- The quotient map modulo `π^n𝒪` is local in a DVR, for `n ≥ 1`. -/
theorem unitReduction_isLocalHom_of_dvr {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n)) :=
  isLocalHom_of_le_jacobson_bot (uniformizerPowerIdeal π n)
    (uniformizerPowerIdeal_le_jacobson_bot hπ hn)

/-- The graded coefficient map `U⁽ⁿ⁾ → 𝒪/(π)`, `1 + π^n a ↦ a mod π`,
viewed multiplicatively by tagging the additive residue group as `Multiplicative`.
-/
noncomputable def higherUnitCoeffModHom {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    higherUnitSubgroup π n →*
      Multiplicative (O ⧸ Ideal.span ({π} : Set O)) where
  toFun u :=
    Multiplicative.ofAdd
      (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u))
  map_one' := by
    apply Multiplicative.ofAdd.injective
    change Ideal.Quotient.mk (Ideal.span ({π} : Set O))
        (chosenHigherUnitCoeff π n (1 : higherUnitSubgroup π n)) = 0
    have hcoeff :
        chosenHigherUnitCoeff π n (1 : higherUnitSubgroup π n) = 0 := by
      apply chosenHigherUnitCoeff_eq_of_repr hπ0
      simp
    rw [hcoeff]
    simp
  map_mul' u v := by
    apply Multiplicative.ofAdd.injective
    let I : Ideal O := Ideal.span ({π} : Set O)
    let cu : O := chosenHigherUnitCoeff π n u
    let cv : O := chosenHigherUnitCoeff π n v
    let cuv : O := chosenHigherUnitCoeff π n (u * v)
    have hu : ((u : Oˣ) : O) = 1 + π ^ n * cu :=
      chosenHigherUnitCoeff_spec π n u
    have hv : ((v : Oˣ) : O) = 1 + π ^ n * cv :=
      chosenHigherUnitCoeff_spec π n v
    have hrepr : (((u * v : higherUnitSubgroup π n) : Oˣ) : O) =
        1 + π ^ n * (cu + cv + π ^ n * cu * cv) := by
      calc
        (((u * v : higherUnitSubgroup π n) : Oˣ) : O) =
            ((u : Oˣ) : O) * ((v : Oˣ) : O) := rfl
        _ = (1 + π ^ n * cu) * (1 + π ^ n * cv) := by rw [hu, hv]
        _ = 1 + π ^ n * (cu + cv + π ^ n * cu * cv) := by ring
    have hcuv : cuv = cu + cv + π ^ n * cu * cv :=
      chosenHigherUnitCoeff_eq_of_repr hπ0 hrepr
    change Ideal.Quotient.mk I cuv =
      Ideal.Quotient.mk I cu + Ideal.Quotient.mk I cv
    rw [hcuv]
    change Ideal.Quotient.mk I (cu + cv + π ^ n * cu * cv) =
      Ideal.Quotient.mk I (cu + cv)
    apply Ideal.Quotient.eq.mpr
    have hpow_mem : π ^ n * cu * cv ∈ I := by
      have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
        Ideal.subset_span (by simp)
      have hmem' : π ^ n * (cu * cv) ∈ I :=
        uniformizerPowerIdeal_le_span_singleton (π := π) hn
          ((uniformizerPowerIdeal π n).mul_mem_right (cu * cv) hbase)
      simpa [mul_assoc] using hmem'
    have hdiff : (cu + cv + π ^ n * cu * cv) - (cu + cv) = π ^ n * cu * cv := by
      ring
    simpa [I, hdiff]
      using hpow_mem

/-- The kernel of the coefficient map is `U⁽ⁿ⁺¹⁾`. -/
theorem higherUnitCoeffModHom_ker {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (higherUnitCoeffModHom (O := O) hπ0 n hn).ker =
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1)) := by
  ext u
  constructor
  · intro hu
    have hzero :
        Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) = 0 := by
      simpa [higherUnitCoeffModHom] using congrArg Multiplicative.toAdd hu
    have hmem : chosenHigherUnitCoeff π n u ∈ Ideal.span ({π} : Set O) := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp hzero
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨b, hb⟩
    change (u : Oˣ) ∈ higherUnitSubgroup π (n + 1)
    use b
    calc
      ((u : Oˣ) : O) = 1 + π ^ n * chosenHigherUnitCoeff π n u :=
        chosenHigherUnitCoeff_spec π n u
      _ = 1 + π ^ (n + 1) * b := by
        rw [hb]
        rw [pow_succ']
        ring
  · intro hu
    rw [MonoidHom.mem_ker]
    apply Multiplicative.ofAdd.injective
    change Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    change (u : Oˣ) ∈ higherUnitSubgroup π (n + 1) at hu
    rcases hu with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply chosenHigherUnitCoeff_eq_of_repr hπ0
    calc
      ((u : Oˣ) : O) = 1 + π ^ (n + 1) * b := hb
      _ = 1 + π ^ n * (π * b) := by
        rw [pow_succ']
        ring

/-- The coefficient map `U⁽ⁿ⁾ → 𝒪/(π)` is surjective. -/
theorem higherUnitCoeffModHom_surjective {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn) := by
  intro y
  refine Multiplicative.rec ?_ y
  intro yadd
  refine Quotient.inductionOn yadd ?_
  intro a
  have hx_mem : π ^ n * a ∈ IsLocalRing.maximalIdeal O := by
    rw [hπ.maximalIdeal_eq]
    have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (by simp)
    exact uniformizerPowerIdeal_le_span_singleton (π := π) hn
      ((uniformizerPowerIdeal π n).mul_mem_right a hbase)
  have hunit : IsUnit (1 + π ^ n * a) :=
    isUnit_one_add_of_mem_maximalIdeal hx_mem
  let u0 : Oˣ := hunit.unit
  have hu0 : (u0 : O) = 1 + π ^ n * a := hunit.unit_spec
  let u : higherUnitSubgroup π n :=
    ⟨u0, ⟨a, hu0⟩⟩
  refine ⟨u, ?_⟩
  apply Multiplicative.ofAdd.injective
  change Ideal.Quotient.mk (Ideal.span ({π} : Set O)) (chosenHigherUnitCoeff π n u) =
    Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a
  rw [chosenHigherUnitCoeff_eq_of_repr hπ.ne_zero]
  exact hu0

/-- The explicit higher unit `1 + π^n a`, for `n ≥ 1` in a DVR. -/
noncomputable def higherUnitOneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    higherUnitSubgroup π n :=
  let hmem : π ^ n * a ∈ IsLocalRing.maximalIdeal O := by
    rw [hπ.maximalIdeal_eq]
    have hbase : π ^ n ∈ uniformizerPowerIdeal π n :=
      Ideal.subset_span (by simp)
    exact uniformizerPowerIdeal_le_span_singleton (π := π) hn
      ((uniformizerPowerIdeal π n).mul_mem_right a hbase)
  let hunit : IsUnit (1 + π ^ n * a) :=
    isUnit_one_add_of_mem_maximalIdeal hmem
  ⟨hunit.unit, ⟨a, hunit.unit_spec⟩⟩

/-- The explicit higher unit has the promised representative. -/
theorem higherUnitOneAdd_val {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    (((higherUnitOneAdd hπ n hn a : higherUnitSubgroup π n) : Oˣ) : O) =
      1 + π ^ n * a := by
  simp [higherUnitOneAdd]

/-- The coefficient of the explicit higher unit `1 + π^n a` is `a`. -/
theorem chosenHigherUnitCoeff_oneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    chosenHigherUnitCoeff π n (higherUnitOneAdd hπ n hn a) = a :=
  chosenHigherUnitCoeff_eq_of_repr hπ.ne_zero
    (higherUnitOneAdd_val hπ n hn a)

/-- The coefficient map sends the explicit higher unit `1 + π^n a` to
`a mod π`. -/
theorem higherUnitCoeffModHom_oneAdd {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) (a : O) :
    higherUnitCoeffModHom (O := O) hπ.ne_zero n hn
      (higherUnitOneAdd hπ n hn a) =
        Multiplicative.ofAdd
          (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a) := by
  change
    Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O))
          (chosenHigherUnitCoeff π n (higherUnitOneAdd hπ n hn a))) =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a)
  rw [chosenHigherUnitCoeff_oneAdd]

/-- If a higher unit is displayed as `1 + π^n a`, the coefficient map sends it
to `a mod π`. -/
theorem higherUnitCoeffModHom_apply_of_repr {O : Type*}
    [CommRing O] [IsDomain O] {π : O} (hπ0 : π ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) {u : higherUnitSubgroup π n} {a : O}
    (ha : ((u : Oˣ) : O) = 1 + π ^ n * a) :
    higherUnitCoeffModHom (O := O) hπ0 n hn u =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a) := by
  change
    Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O))
          (chosenHigherUnitCoeff π n u)) =
      Multiplicative.ofAdd
        (Ideal.Quotient.mk (Ideal.span ({π} : Set O)) a)
  rw [chosenHigherUnitCoeff_eq_of_repr hπ0 ha]

/-- The multiplicative first-isomorphism-theorem form of
`U⁽ⁿ⁾/U⁽ⁿ⁺¹⁾ ≃ 𝒪/(π)`.
-/
noncomputable def higherUnitGradedPieceMulEquivResidue {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) (n : ℕ) (hn : 1 ≤ n) :
    ((higherUnitSubgroup π n) ⧸
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1))) ≃*
      Multiplicative (O ⧸ Ideal.span ({π} : Set O)) :=
  (QuotientGroup.quotientMulEquivOfEq
      (higherUnitCoeffModHom_ker (O := O) hπ.ne_zero n hn).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn)
      (higherUnitCoeffModHom_surjective hπ n hn))

/-- The unit-reduction and graded-piece equivalences, kernel part for the reduction map on unit groups. -/
theorem units_reduction_kernel
    {O : Type*} [CommRing O] (π : O) (n : ℕ) :
    (unitReduction (uniformizerPowerIdeal π n)).ker = higherUnitSubgroup π n :=
  unitReduction_ker_powerIdeal π n

/-- The unit-reduction and graded-piece equivalences, surjectivity part for the reduction map on unit groups. -/
theorem units_reduction_surjective
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (unitReduction (uniformizerPowerIdeal π n)) := by
  let : IsLocalHom (Ideal.Quotient.mk (uniformizerPowerIdeal π n)) :=
    unitReduction_isLocalHom_of_dvr hπ hn
  exact unitReduction_surjective_of_isLocalHom (uniformizerPowerIdeal π n)

/-- The unit-reduction and graded-piece equivalences, the named first-isomorphism-theorem equivalence
`Oˣ/U⁽ⁿ⁾ ≃ (O/π^nO)ˣ`. -/
noncomputable def units_quotient_equiv
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Oˣ ⧸ higherUnitSubgroup π n ≃* (O ⧸ uniformizerPowerIdeal π n)ˣ := by
  exact unitsModPowerIdealEquivOfSurjective π n
    (units_reduction_surjective hπ hn)

/-- The unit-quotient equivalence of the unit-reduction and graded-piece equivalences is induced by
reduction modulo `πⁿO`. -/
@[simp]
theorem units_quotient_equiv_mk
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    units_quotient_equiv hπ hn (QuotientGroup.mk u) =
      unitReduction (uniformizerPowerIdeal π n) u := by
  change QuotientGroup.kerLift (unitReduction (uniformizerPowerIdeal π n))
      ((QuotientGroup.quotientMulEquivOfEq
        (unitReduction_ker_powerIdeal π n).symm) (QuotientGroup.mk u)) =
    unitReduction (uniformizerPowerIdeal π n) u
  rw [QuotientGroup.quotientMulEquivOfEq_mk]
  exact QuotientGroup.kerLift_mk (unitReduction (uniformizerPowerIdeal π n)) u

/-- The unit-reduction and graded-piece equivalences, kernel part for the coefficient map
`U⁽ⁿ⁾ → O/(π)`. -/
theorem higher_unit_coeff_kernel
    {O : Type*} [CommRing O] [IsDomain O]
    {π : O} (hπ0 : π ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (higherUnitCoeffModHom (O := O) hπ0 n hn).ker =
      Subgroup.comap (higherUnitSubgroup π n).subtype
        (higherUnitSubgroup π (n + 1)) :=
  higherUnitCoeffModHom_ker (O := O) hπ0 n hn

/-- The unit-reduction and graded-piece equivalences, surjectivity part for the coefficient map
`U⁽ⁿ⁾ → O/(π)`. -/
theorem higher_unit_coeff_surjective
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (higherUnitCoeffModHom (O := O) hπ.ne_zero n hn) :=
  higherUnitCoeffModHom_surjective hπ n hn

/-- The unit-reduction and graded-piece equivalences, the named additive graded-piece equivalence
`U⁽ⁿ⁾/U⁽ⁿ⁺¹⁾ ≃+ O/(π)`. -/
noncomputable def higher_unit_graded_equiv
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Additive
      ((higherUnitSubgroup π n) ⧸
        Subgroup.comap (higherUnitSubgroup π n).subtype
          (higherUnitSubgroup π (n + 1))) ≃+
      (O ⧸ Ideal.span ({π} : Set O)) :=
  MulEquiv.toAdditiveLeft
    (higherUnitGradedPieceMulEquivResidue hπ n hn)

end Valuations
end LubinTate

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.ValuationSubring
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Closed unit balls of nonarchimedean absolute values

This file records the valuation ring attached directly to a multiplicative
absolute value in the nonarchimedean case.  It is the section-3 object used by
the finite-degree norm construction before any discrete-valuation-field packaging.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- The closed unit ball `{x | |x| ≤ 1}` of a nonarchimedean absolute value,
bundled as a subring. -/
def absoluteValueUnitBallSubring
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) : Subring K where
  carrier := {x | v x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (LubinTate.Valuations.strong_triangle_of_nonarchimedean
      v hnonarch x y).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    simpa using hx
  mul_mem' := by
    intro x y hx hy
    change v (x * y) ≤ 1
    rw [v.map_mul]
    exact (mul_le_of_le_one_left (v.nonneg y) hx).trans hy

/-- Membership in the absolute-value valuation subring is the closed-unit-ball
condition. -/
theorem mem_absoluteValueUnitBallSubring_iff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x : K) :
    x ∈ absoluteValueUnitBallSubring v hnonarch ↔ v x ≤ 1 :=
  Iff.rfl

/-- Every field element or its inverse lies in the closed unit ball of a
nonarchimedean absolute value. -/
theorem absoluteValueUnitBallSubring_mem_or_inv_mem
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x : K) :
    x ∈ absoluteValueUnitBallSubring v hnonarch ∨
      x⁻¹ ∈ absoluteValueUnitBallSubring v hnonarch := by
  by_cases hx : v x ≤ 1
  · exact Or.inl ((mem_absoluteValueUnitBallSubring_iff
      v hnonarch x).2 hx)
  · right
    have hx_gt : 1 < v x := lt_of_not_ge hx
    rw [mem_absoluteValueUnitBallSubring_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hx_gt.le

/-- The closed unit ball of a nonarchimedean absolute value, bundled as
mathlib's `ValuationSubring`. -/
def absoluteValueValuationSubring
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationSubring K :=
  ValuationSubring.ofSubring
    (absoluteValueUnitBallSubring v hnonarch)
    (absoluteValueUnitBallSubring_mem_or_inv_mem v hnonarch)

/-- Membership in the bundled valuation subring is again the closed-unit-ball
condition. -/
theorem mem_absoluteValueValuationSubring_iff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x : K) :
    x ∈ absoluteValueValuationSubring v hnonarch ↔
      v x ≤ 1 := by
  exact (ValuationSubring.mem_ofSubring
    (absoluteValueUnitBallSubring v hnonarch)
    (absoluteValueUnitBallSubring_mem_or_inv_mem v hnonarch) x).trans
    (mem_absoluteValueUnitBallSubring_iff v hnonarch x)

/-- In any submonoid of a field whose elements are exactly the closed unit
ball of an absolute value, the units are exactly the elements of absolute
value `1`. -/
theorem isUnit_iff_abs_eq_one_of_mem_iff_le_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {C : Type*} [SetLike C K] [SubmonoidClass C K]
    (S : C) (hS : ∀ x : K, x ∈ S ↔ v x ≤ 1) (x : S) :
    IsUnit x ↔ v (x : K) = 1 := by
  constructor
  · intro hx
    have hx_inv :=
      (Submonoid.isUnit_iff_and (S := S) (a := x)).mp hx
    have hx_le : v (x : K) ≤ 1 := (hS (x : K)).1 x.property
    have hinv_le : v ((x : K)⁻¹) ≤ 1 :=
      (hS ((x : K)⁻¹)).1 hx_inv.2
    have hmul : v (x : K) * v ((x : K)⁻¹) = 1 := by
      rw [← v.map_mul, mul_inv_cancel₀ hx_inv.1]
      simp
    have hge : 1 ≤ v (x : K) := by
      calc
        1 = v (x : K) * v ((x : K)⁻¹) := hmul.symm
        _ ≤ v (x : K) * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (v.nonneg (x : K))
        _ = v (x : K) := by simp
    exact le_antisymm hx_le hge
  · intro hx
    rw [Submonoid.isUnit_iff_and (S := S) (a := x)]
    constructor
    · intro hx_zero
      have hzero_one : (0 : ℝ) = 1 := by
        simp [hx_zero] at hx
      exact zero_ne_one hzero_one
    · exact (hS ((x : K)⁻¹)).2 <| by
        rw [map_inv₀, hx]
        simp

/-- In the same closed-unit-ball situation, nonunits are exactly the elements
of absolute value strictly less than `1`. -/
theorem not_isUnit_iff_abs_lt_one_of_mem_iff_le_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {C : Type*} [SetLike C K] [SubmonoidClass C K]
    (S : C) (hS : ∀ x : K, x ∈ S ↔ v x ≤ 1) (x : S) :
    ¬ IsUnit x ↔ v (x : K) < 1 := by
  have hx_le : v (x : K) ≤ 1 := (hS (x : K)).1 x.property
  rw [isUnit_iff_abs_eq_one_of_mem_iff_le_one v S hS]
  exact hx_le.lt_iff_ne.symm

/-- The same unit criterion for the valuation-subring bundle of the closed
unit ball. -/
theorem absoluteValueUnitBallSubringAsValuationSubring_isUnit_iff_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    IsUnit x ↔ v (x : K) = 1 :=
  isUnit_iff_abs_eq_one_of_mem_iff_le_one
    v (absoluteValueValuationSubring v hnonarch)
    (mem_absoluteValueValuationSubring_iff v hnonarch) x

/-- The maximal ideal of the closed-unit-ball valuation subring consists
exactly of the elements of absolute value strictly less than `1`. -/
theorem absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    x ∈ IsLocalRing.maximalIdeal
        (absoluteValueValuationSubring v hnonarch) ↔
      v (x : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_isUnit_iff_abs_lt_one_of_mem_iff_le_one
    v (absoluteValueValuationSubring v hnonarch)
    (mem_absoluteValueValuationSubring_iff v hnonarch) x

/-- A closed-unit-ball element reduces to zero in the residue field exactly
when its absolute value is strictly less than `1`. -/
theorem absoluteValueUnitBallSubringAsValuationSubring_residue_eq_zero_iff_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch) x = 0 ↔
      v (x : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff,
    absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]

/-- A closed-unit-ball element has nonzero residue exactly when its absolute
value is `1`. -/
theorem absoluteValueUnitBallSubringAsValuationSubring_residue_ne_zero_iff_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (x : absoluteValueValuationSubring v hnonarch) :
    IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch) x ≠ 0 ↔
      v (x : K) = 1 := by
  have hx_le : v (x : K) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      v hnonarch (x : K)).1 x.property
  rw [ne_eq,
    absoluteValueUnitBallSubringAsValuationSubring_residue_eq_zero_iff_abs_lt_one]
  constructor
  · intro hx
    exact le_antisymm hx_le (not_lt.mp hx)
  · intro hx
    rw [hx]
    exact not_lt_of_ge le_rfl

/-- The closed unit ball of a nonarchimedean absolute value is integrally
closed in the ambient field. -/
theorem absoluteValueUnitBallSubring_isIntegrallyClosedIn
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    IsIntegrallyClosedIn (absoluteValueUnitBallSubring v hnonarch) K := by
  let V := absoluteValueValuationSubring v hnonarch
  change IsIntegrallyClosedIn V K
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := V) (K := K)).mp
    inferInstance

/-- If an absolute value on `L` extends one on `K`, then its valuation subring
pulls back to the base valuation subring. -/
theorem comap_absoluteValueUnitBallSubring_eq_of_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (hvnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hwnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue w)
    (hw_ext : ∀ x : K, w (algebraMap K L x) = v x) :
    (absoluteValueUnitBallSubring w hwnonarch).comap
        (algebraMap K L) =
      absoluteValueUnitBallSubring v hvnonarch := by
  ext x
  change w (algebraMap K L x) ≤ 1 ↔ v x ≤ 1
  rw [hw_ext x]

/-- A polynomial over the field lifts from the closed-unit-ball valuation
subring exactly when all its coefficients lie in that valuation subring. -/
theorem polynomial_lifts_absoluteValueUnitBallSubring_iff_coeff_mem
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (f : K[X]) :
    f ∈ Polynomial.lifts
        (algebraMap (absoluteValueUnitBallSubring v hnonarch) K) ↔
      ∀ n : ℕ, f.coeff n ∈ absoluteValueUnitBallSubring v hnonarch := by
  rw [Polynomial.lifts_iff_coeff_lifts
    (f := algebraMap (absoluteValueUnitBallSubring v hnonarch) K)]
  constructor
  · intro h n
    rcases h n with ⟨a, ha⟩
    rw [← ha]
    exact a.property
  · intro h n
    exact ⟨⟨f.coeff n, h n⟩, rfl⟩

/-- Monic lift form used by irreducible-polynomial lifting: a monic field polynomial whose
coefficients lie in the closed unit ball has a monic valuation-ring lift of
the same natural degree. -/
theorem exists_monic_polynomial_over_absoluteValueUnitBallSubring_of_coeff_mem
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) {f : K[X]}
    (hfmonic : f.Monic)
    (hfcoeff : ∀ n : ℕ, f.coeff n ∈ absoluteValueUnitBallSubring v hnonarch) :
    ∃ F : (absoluteValueUnitBallSubring v hnonarch)[X],
      F.Monic ∧
        F.map (algebraMap (absoluteValueUnitBallSubring v hnonarch) K) = f ∧
        F.natDegree = f.natDegree := by
  have hlifts :
      f ∈ Polynomial.lifts
        (algebraMap (absoluteValueUnitBallSubring v hnonarch) K) :=
    (polynomial_lifts_absoluteValueUnitBallSubring_iff_coeff_mem
      v hnonarch f).2 hfcoeff
  rcases Polynomial.lifts_and_natDegree_eq_and_monic
      (f := algebraMap (absoluteValueUnitBallSubring v hnonarch) K)
      hlifts hfmonic with
    ⟨F, hmap, hdeg, hmonic⟩
  exact ⟨F, hmonic, hmap, hdeg⟩

/-- A field polynomial whose coefficients lie in the closed unit ball has a
degree-preserving lift to the actual valuation-subring bundle used for
residue fields.  The lift may be chosen coefficientwise, so the absolute
values of the lifted coefficients are the original coefficient values. -/
theorem exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (f : K[X])
    (hfcoeff : ∀ n : ℕ, v (f.coeff n) ≤ 1) :
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      F.map (algebraMap
          (absoluteValueValuationSubring v hnonarch) K) = f ∧
        F.natDegree = f.natDegree ∧
          ∀ n : ℕ, v (F.coeff n : K) = v (f.coeff n) := by
  let V := absoluteValueValuationSubring v hnonarch
  have hlifts : f ∈ Polynomial.lifts (algebraMap V K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact
      ⟨⟨f.coeff n,
          (mem_absoluteValueValuationSubring_iff
            v hnonarch (f.coeff n)).2 (hfcoeff n)⟩,
        by simp [V]⟩
  rcases Polynomial.exists_degree_eq_of_mem_lifts hlifts with
    ⟨F, hmap, hdegree⟩
  refine ⟨F, hmap, Polynomial.natDegree_eq_of_degree_eq hdegree, ?_⟩
  intro n
  have hcoeff :
      (F.coeff n : K) = f.coeff n := by
    have h := congrArg (fun P : K[X] => P.coeff n) hmap
    simpa [Polynomial.coeff_map, V] using h
  rw [hcoeff]

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.IrreduciblePolynomialBounds
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# reduction input for the coefficient estimate

This file isolates the residue-polynomial input used in the
irreducible-polynomial coefficient estimate.  For the closed-unit-ball valuation ring attached to a nonarchimedean
absolute value, coefficients of value `< 1` reduce to zero and coefficients of
value `1` reduce to nonzero elements.  Hence the first coefficient of value
`1` gives the exact initial `X`-power dividing the reduced polynomial.
-/

noncomputable section

open scoped Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- The coefficient norm `|f|` used in irreducible-polynomial lifting: the maximum absolute
value of the coefficients of `f`. -/
noncomputable def polynomialCoeffAbsMax
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (f : K[X]) : ℝ :=
  let T : Finset ℝ :=
    (Finset.range (f.natDegree + 1)).image fun i => v (f.coeff i)
  T.max' (by
    refine ⟨v (f.coeff 0), ?_⟩
    exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩)

/-- reduction input: a coefficient of absolute value `< 1`
reduces to the zero coefficient of the residue polynomial. -/
theorem irreduciblePolynomial_reduction_coeff_eq_zero_of_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) < 1) :
    (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))).coeff i =
      0 := by
  rw [Polynomial.coeff_map]
  exact
    (absoluteValueUnitBallSubringAsValuationSubring_residue_eq_zero_iff_abs_lt_one
      v hnonarch (F.coeff i)).2 hi

/-- reduction input: a coefficient of absolute value `1`
reduces to a nonzero coefficient of the residue polynomial. -/
theorem irreduciblePolynomial_reduction_coeff_ne_zero_of_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) = 1) :
    (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))).coeff i ≠
      0 := by
  rw [Polynomial.coeff_map]
  exact
    (absoluteValueUnitBallSubringAsValuationSubring_residue_ne_zero_iff_abs_eq_one
      v hnonarch (F.coeff i)).2 hi

/-- reduction input: if all coefficients below `r` have
absolute value `< 1`, then `X^r` divides the reduced polynomial. -/
theorem irreduciblePolynomial_reduction_X_pow_dvd_of_initial_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hinit : ∀ i : ℕ, i < r → v (F.coeff i : K) < 1) :
    Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  exact irreduciblePolynomial_reduction_coeff_eq_zero_of_abs_lt_one
    v hnonarch F (hinit i hi)

/-- reduction input: if `r` is the first coefficient with
absolute value `1`, then the reduced polynomial is divisible by exactly
`X^r` at the origin. -/
theorem irreduciblePolynomial_reduction_exact_X_pow_of_first_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hinit : ∀ i : ℕ, i < r → v (F.coeff i : K) < 1)
    (hr : v (F.coeff r : K) = 1) :
    Polynomial.X ^ r ∣
        F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) ∧
      ¬ Polynomial.X ^ (r + 1) ∣
        F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) := by
  constructor
  · exact irreduciblePolynomial_reduction_X_pow_dvd_of_initial_abs_lt_one
      v hnonarch F hinit
  · intro hdiv
    have hcoeff_zero :
        (F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch))).coeff r =
          0 := by
      rw [Polynomial.X_pow_dvd_iff] at hdiv
      exact hdiv r (Nat.lt_succ_self r)
    exact (irreduciblePolynomial_reduction_coeff_ne_zero_of_abs_eq_one
      v hnonarch F hr) hcoeff_zero

/-- reduction input: from any coefficient of value `1`, choose
the first such coefficient.  Every earlier coefficient then has value `< 1`
because all coefficients already lie in the closed unit ball. -/
theorem irreduciblePolynomial_exists_first_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      v (F.coeff r : K) = 1 ∧
        ∀ i : ℕ, i < r → v (F.coeff i : K) < 1 := by
  classical
  let P : ℕ → Prop := fun i => v (F.coeff i : K) = 1
  have hex : ∃ i : ℕ, P i := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro i hi
  have hne : v (F.coeff i : K) ≠ 1 :=
    Nat.find_min hex hi
  have hle : v (F.coeff i : K) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      v hnonarch (F.coeff i : K)).1 (F.coeff i).property
  exact lt_of_le_of_ne hle hne

/-- reduction input: if some coefficient has value `1`, then
the reduced polynomial has an exact initial `X^r` divisor for the first such
coefficient `r`. -/
theorem irreduciblePolynomial_exists_exact_X_pow_reduction_of_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      v (F.coeff r : K) = 1 ∧
        Polynomial.X ^ r ∣
            F.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) ∧
          ¬ Polynomial.X ^ (r + 1) ∣
            F.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) := by
  rcases irreduciblePolynomial_exists_first_abs_eq_one_coeff v hnonarch F hn with
    ⟨r, hr, hinit⟩
  exact ⟨r, hr,
    irreduciblePolynomial_reduction_exact_X_pow_of_first_abs_eq_one
      v hnonarch F hinit hr⟩

/-- reduction input: if the degree-zero coefficient has absolute
value `< 1`, then the first coefficient of value `1` has positive index. -/
theorem irreduciblePolynomial_first_abs_eq_one_index_pos_of_const_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hconst : v (F.coeff 0 : K) < 1)
    (hr : v (F.coeff r : K) = 1) :
    0 < r := by
  refine Nat.pos_of_ne_zero ?_
  intro hr0
  have hcoeff0 : v (F.coeff 0 : K) = 1 := by
    simpa [hr0] using hr
  have hlt : (1 : ℝ) < 1 := by
    simp [hcoeff0] at hconst ⊢
  exact (lt_irrefl (1 : ℝ)) hlt

/-- A coefficient whose absolute value is `1` is nonzero.  This small
field-level fact is used repeatedly when passing from coefficient estimates to
degree bounds. -/
theorem irreduciblePolynomial_coeff_ne_zero_of_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) = 1) :
    F.coeff i ≠ 0 := by
  intro hzero
  simp [hzero] at hi

/-- reduction input: if the leading coefficient has absolute
value `< 1`, then a coefficient of value `1` occurs strictly before the
natural degree. -/
theorem irreduciblePolynomial_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ} (hlead : v (F.leadingCoeff : K) < 1)
    (hr : v (F.coeff r : K) = 1) :
    r < F.natDegree := by
  have hle : r ≤ F.natDegree :=
    Polynomial.le_natDegree_of_ne_zero
      (irreduciblePolynomial_coeff_ne_zero_of_abs_eq_one v hnonarch F hr)
  have hne : r ≠ F.natDegree := by
    intro hrdeg
    have hlead_eq : v (F.leadingCoeff : K) = 1 := by
      simpa [Polynomial.leadingCoeff, hrdeg.symm] using hr
    have hlt : (1 : ℝ) < 1 := by
      simp [hlead_eq] at hlead ⊢
    exact (lt_irrefl (1 : ℝ)) hlt
  exact lt_of_le_of_ne hle hne

/-- finite support input: a coefficient of absolute value `1`
can only occur at an index bounded by the natural degree. -/
theorem irreduciblePolynomial_abs_eq_one_index_le_natDegree
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {i : ℕ} (hi : v (F.coeff i : K) = 1) :
    i ≤ F.natDegree := by
  exact Polynomial.le_natDegree_of_ne_zero
    (irreduciblePolynomial_coeff_ne_zero_of_abs_eq_one v hnonarch F hi)

/-- reduction input: from any coefficient of value `1`, choose
the last such coefficient. -/
theorem irreduciblePolynomial_exists_last_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ s : ℕ,
      v (F.coeff s : K) = 1 ∧
        ∀ i : ℕ, v (F.coeff i : K) = 1 → i ≤ s := by
  classical
  let S : Finset ℕ :=
    (Finset.range (F.natDegree + 1)).filter
      (fun i => v (F.coeff i : K) = 1)
  have hnle : n ≤ F.natDegree :=
    irreduciblePolynomial_abs_eq_one_index_le_natDegree v hnonarch F hn
  have hnmem : n ∈ S := by
    simp [S, Finset.mem_range, Nat.lt_succ_of_le hnle, hn]
  have hS : S.Nonempty := ⟨n, hnmem⟩
  refine ⟨S.max' hS, ?_, ?_⟩
  · have hmaxmem : S.max' hS ∈ S := S.max'_mem hS
    have hmaxfilter :
        S.max' hS ∈ (Finset.range (F.natDegree + 1)).filter
          (fun i => v (F.coeff i : K) = 1) := by
      simpa [S] using hmaxmem
    exact (Finset.mem_filter.1 hmaxfilter).2
  · intro i hi
    have hile : i ≤ F.natDegree :=
      irreduciblePolynomial_abs_eq_one_index_le_natDegree v hnonarch F hi
    have himem : i ∈ S := by
      simp [S, Finset.mem_range, Nat.lt_succ_of_le hile, hi]
    exact S.le_max' i himem

/-- reduction input: if the leading coefficient has absolute
value `< 1`, then the last coefficient of value `1` occurs strictly before the
natural degree. -/
theorem irreduciblePolynomial_last_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {s : ℕ} (hlead : v (F.leadingCoeff : K) < 1)
    (hs : v (F.coeff s : K) = 1) :
    s < F.natDegree :=
  irreduciblePolynomial_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
    v hnonarch F hlead hs

/-- reduction input: the last coefficient of value `1` is the
natural degree of the reduced polynomial. -/
theorem irreduciblePolynomial_reduction_natDegree_eq_last_abs_eq_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {s : ℕ} (hs : v (F.coeff s : K) = 1)
    (hlast : ∀ i : ℕ, v (F.coeff i : K) = 1 → i ≤ s) :
    (F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))).natDegree =
      s := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hle : v (F.coeff N : K) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        v hnonarch (F.coeff N : K)).1 (F.coeff N).property
    have hne : v (F.coeff N : K) ≠ 1 := by
      intro hNvalue
      exact (not_lt_of_ge (hlast N hNvalue)) hN
    exact irreduciblePolynomial_reduction_coeff_eq_zero_of_abs_lt_one
      v hnonarch F (lt_of_le_of_ne hle hne)
  · exact irreduciblePolynomial_reduction_coeff_ne_zero_of_abs_eq_one
      v hnonarch F hs

/-- reduction input: exact `X^r` divisibility rewrites the
reduced polynomial as `X^r` times its monic quotient. -/
theorem irreduciblePolynomial_reduction_eq_X_pow_mul_divByMonic_of_X_pow_dvd
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hdiv : Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))) :
    F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) =
      Polynomial.X ^ r *
        (F.map (IsLocalRing.residue
          (absoluteValueValuationSubring v hnonarch)) /ₘ
            Polynomial.X ^ r) := by
  let P :=
    F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))
  have hmonic : (Polynomial.X ^ r :
      (IsLocalRing.ResidueField
        (absoluteValueValuationSubring v hnonarch))[X]).Monic :=
    Polynomial.monic_X_pow r
  have hmod : P %ₘ Polynomial.X ^ r = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).2 hdiv
  have hdecomp := Polynomial.modByMonic_add_div P (Polynomial.X ^ r)
  rw [hmod, zero_add] at hdecomp
  simpa [P] using hdecomp.symm

/-- reduction input: exact nondivisibility by `X^(r+1)` says
that the monic quotient by `X^r` has nonzero degree-zero coefficient. -/
theorem irreduciblePolynomial_reduction_divByMonic_X_pow_coeff_zero_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hdiv : Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)))
    (hnotdiv : ¬ Polynomial.X ^ (r + 1) ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))) :
    ((F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).coeff 0) ≠ 0 := by
  let P :=
    F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))
  let Q := P /ₘ Polynomial.X ^ r
  have hfac : P = Polynomial.X ^ r * Q := by
    simpa [P, Q] using
      irreduciblePolynomial_reduction_eq_X_pow_mul_divByMonic_of_X_pow_dvd
        v hnonarch F hdiv
  intro hQ0
  have hXdvdQ : Polynomial.X ∣ Q := by
    rw [Polynomial.X_dvd_iff]
    exact hQ0
  rcases hXdvdQ with ⟨T, hT⟩
  apply hnotdiv
  refine ⟨T, ?_⟩
  calc
    P = Polynomial.X ^ r * Q := hfac
    _ = Polynomial.X ^ r * (Polynomial.X * T) := by rw [hT]
    _ = Polynomial.X ^ (r + 1) * T := by
      rw [pow_succ, mul_assoc]

/-- Hensel input: if the quotient after removing the exact
initial `X^r` factor has nonzero degree-zero coefficient, then it is coprime
to `X^r`. -/
theorem irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_coeff_zero_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hQ0 :
      ((F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).coeff 0) ≠ 0) :
    IsCoprime (Polynomial.X ^ r)
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r) := by
  let P :=
    F.map (IsLocalRing.residue
      (absoluteValueValuationSubring v hnonarch))
  let Q := P /ₘ Polynomial.X ^ r
  have hnotX :
      ¬ (Polynomial.X :
          (IsLocalRing.ResidueField
            (absoluteValueValuationSubring v hnonarch))[X]) ∣
        Q := by
    intro hX
    exact hQ0 (by
      simpa [P, Q] using (Polynomial.X_dvd_iff.mp hX))
  have hcopX :
      IsCoprime
        (Polynomial.X :
          (IsLocalRing.ResidueField
            (absoluteValueValuationSubring v hnonarch))[X])
        Q := by
    exact
      (Polynomial.prime_X
        (R := IsLocalRing.ResidueField
          (absoluteValueValuationSubring v hnonarch))).coprime_iff_not_dvd.2
        hnotX
  simpa [P, Q] using (hcopX.pow_left (m := r))

/-- Hensel input: exact `X^r` divisibility of the reduction
supplies the coprime factor pair `X^r` and the remaining quotient. -/
theorem irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_exact
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r : ℕ}
    (hdiv : Polynomial.X ^ r ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)))
    (hnotdiv : ¬ Polynomial.X ^ (r + 1) ∣
      F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))) :
    IsCoprime (Polynomial.X ^ r)
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r) := by
  exact
    irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_coeff_zero_ne_zero
      v hnonarch F
      (irreduciblePolynomial_reduction_divByMonic_X_pow_coeff_zero_ne_zero
        v hnonarch F hdiv hnotdiv)

/-- reduction input: after dividing the reduced polynomial by
`X^r`, the monic quotient has natural degree `s - r`. -/
theorem irreduciblePolynomial_reduction_divByMonic_X_pow_natDegree
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    {r s : ℕ}
    (hnatDegree :
      (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch))).natDegree =
        s) :
    (F.map (IsLocalRing.residue
        (absoluteValueValuationSubring v hnonarch)) /ₘ
          Polynomial.X ^ r).natDegree =
      s - r := by
  rw [Polynomial.natDegree_divByMonic]
  · rw [hnatDegree]
    simp
  · exact Polynomial.monic_X_pow r

/-- reduction input: under the endpoint inequalities used in
the proof, the first coefficient of value `1` gives a nontrivial exact
initial `X^r` divisor with `0 < r < natDegree`. -/
theorem irreduciblePolynomial_exists_nontrivial_exact_X_pow_reduction
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    (hconst : v (F.coeff 0 : K) < 1)
    (hlead : v (F.leadingCoeff : K) < 1)
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      0 < r ∧ r < F.natDegree ∧
        v (F.coeff r : K) = 1 ∧
          Polynomial.X ^ r ∣
              F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) ∧
            ¬ Polynomial.X ^ (r + 1) ∣
              F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) := by
  rcases irreduciblePolynomial_exists_exact_X_pow_reduction_of_abs_eq_one_coeff
      v hnonarch F hn with
    ⟨r, hr, hdiv, hnotdiv⟩
  exact ⟨r,
    irreduciblePolynomial_first_abs_eq_one_index_pos_of_const_abs_lt_one
      v hnonarch F hconst hr,
    irreduciblePolynomial_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
      v hnonarch F hlead hr,
    hr, hdiv, hnotdiv⟩

/-- Hensel input: under the endpoint inequalities used in the
proof, the reduction has a nontrivial monic factor `X^r`, the remaining
quotient, and these two factors are coprime. -/
theorem irreduciblePolynomial_exists_hensel_reduction_factor_input
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    (hconst : v (F.coeff 0 : K) < 1)
    (hlead : v (F.leadingCoeff : K) < 1)
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r : ℕ,
      0 < r ∧ r < F.natDegree ∧
        F.map (IsLocalRing.residue
            (absoluteValueValuationSubring v hnonarch)) =
          Polynomial.X ^ r *
            (F.map (IsLocalRing.residue
              (absoluteValueValuationSubring v hnonarch)) /ₘ
                Polynomial.X ^ r) ∧
          (Polynomial.X ^ r :
            (IsLocalRing.ResidueField
              (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
            r ∧
            IsCoprime (Polynomial.X ^ r)
              (F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) /ₘ
                  Polynomial.X ^ r) ∧
              ((F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) /ₘ
                  Polynomial.X ^ r).coeff 0) ≠ 0 := by
  rcases irreduciblePolynomial_exists_nontrivial_exact_X_pow_reduction
      v hnonarch F hconst hlead hn with
    ⟨r, hrpos, hrlt, _hr, hdiv, hnotdiv⟩
  refine ⟨r, hrpos, hrlt, ?_, ?_, ?_, ?_⟩
  · exact irreduciblePolynomial_reduction_eq_X_pow_mul_divByMonic_of_X_pow_dvd
      v hnonarch F hdiv
  · exact Polynomial.natDegree_X_pow r
  · exact irreduciblePolynomial_reduction_X_pow_isCoprime_divByMonic_of_exact
      v hnonarch F hdiv hnotdiv
  · exact irreduciblePolynomial_reduction_divByMonic_X_pow_coeff_zero_ne_zero
      v hnonarch F hdiv hnotdiv

/-- field-polynomial input: once a field polynomial has been
normalized so that every coefficient lies in the closed unit ball and one
coefficient has value `1`, the endpoint inequalities produce the same Hensel
reduction factor data after choosing a degree-preserving valuation-ring lift. -/
theorem irreduciblePolynomial_exists_hensel_reduction_factor_input_of_field_coeffs
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (f : K[X])
    (hfcoeff : ∀ i : ℕ, v (f.coeff i) ≤ 1)
    (hconst : v (f.coeff 0) < 1)
    (hlead : v f.leadingCoeff < 1)
    {n : ℕ} (hn : v (f.coeff n) = 1) :
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      ∃ r : ℕ,
        F.map (algebraMap
            (absoluteValueValuationSubring v hnonarch) K) =
          f ∧
        F.natDegree = f.natDegree ∧
          0 < r ∧ r < F.natDegree ∧
            F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) =
              Polynomial.X ^ r *
                (F.map (IsLocalRing.residue
                  (absoluteValueValuationSubring v hnonarch)) /ₘ
                    Polynomial.X ^ r) ∧
              (Polynomial.X ^ r :
                (IsLocalRing.ResidueField
                  (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
                r ∧
                IsCoprime (Polynomial.X ^ r)
                  (F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r) ∧
                  ((F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r).coeff 0) ≠ 0 := by
  rcases
      exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
        v hnonarch f hfcoeff with
    ⟨F, hmap, hdegree, hcoeff_abs⟩
  have hconstF : v (F.coeff 0 : K) < 1 := by
    simpa [hcoeff_abs 0] using hconst
  have hleadF : v (F.leadingCoeff : K) < 1 := by
    have hlead_abs :
        v (F.leadingCoeff : K) = v f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ← hdegree]
      exact hcoeff_abs F.natDegree
    simpa [hlead_abs] using hlead
  have hnF : v (F.coeff n : K) = 1 := by
    simpa [hcoeff_abs n] using hn
  rcases irreduciblePolynomial_exists_hensel_reduction_factor_input
      v hnonarch F hconstF hleadF hnF with
    ⟨r, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩
  exact
    ⟨F, r, hmap, hdegree, hrpos, hrlt, hfactor, hnatDegree, hcoprime, hQ0⟩

/-- normalization source: a nonzero polynomial has a positive
maximum among the absolute values of its coefficients, attained within the
finite coefficient range up to `natDegree`. -/
theorem irreduciblePolynomial_exists_coeff_abs_max_of_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ m : ℝ, ∃ n : ℕ,
      0 < m ∧ n ≤ f.natDegree ∧ v (f.coeff n) = m ∧
        ∀ i : ℕ, v (f.coeff i) ≤ m := by
  classical
  let S : Finset ℕ := Finset.range (f.natDegree + 1)
  let T : Finset ℝ := S.image fun i => v (f.coeff i)
  have hdegmem : f.natDegree ∈ S := by
    simp [S]
  have hT : T.Nonempty := by
    exact ⟨v (f.coeff f.natDegree),
      Finset.mem_image.mpr ⟨f.natDegree, hdegmem, rfl⟩⟩
  let m : ℝ := T.max' hT
  have hlead_ne : f.leadingCoeff ≠ 0 :=
    (Polynomial.leadingCoeff_ne_zero).2 hf
  have hlead_pos : 0 < v f.leadingCoeff := by
    have hv_ne : v f.leadingCoeff ≠ 0 := by
      intro hzero
      exact hlead_ne ((v.eq_zero).1 hzero)
    exact lt_of_le_of_ne (v.nonneg f.leadingCoeff) hv_ne.symm
  have hlead_le_m : v f.leadingCoeff ≤ m := by
    have hmem : v (f.coeff f.natDegree) ∈ T :=
      Finset.mem_image.mpr ⟨f.natDegree, hdegmem, rfl⟩
    change v (f.coeff f.natDegree) ≤ m
    exact T.le_max' _ hmem
  have hmpos : 0 < m := hlead_pos.trans_le hlead_le_m
  have hmaxmem : m ∈ T := T.max'_mem hT
  rcases Finset.mem_image.mp hmaxmem with ⟨n, hnS, hnmax⟩
  have hnle : n ≤ f.natDegree := by
    exact Nat.lt_succ_iff.mp (by simpa [S] using hnS)
  refine ⟨m, n, hmpos, hnle, hnmax, ?_⟩
  intro i
  by_cases hi : i ≤ f.natDegree
  · have hiS : i ∈ S := by
      simp [S, Nat.lt_succ_of_le hi]
    have himem : v (f.coeff i) ∈ T :=
      Finset.mem_image.mpr ⟨i, hiS, rfl⟩
    exact T.le_max' _ himem
  · have hlt : f.natDegree < i := Nat.lt_of_not_ge hi
    have hzero : f.coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hzero, map_zero]
    exact hmpos.le

/-- normalization source: dividing a nonzero polynomial by a
coefficient whose absolute value is the positive coefficient maximum preserves
degree, puts every coefficient in the closed unit ball, and makes that chosen
coefficient have value `1`. -/
theorem irreduciblePolynomial_scale_by_max_coeff_abs_data
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m) :
    let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
    g.natDegree = f.natDegree ∧
      (∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i)) ∧
        (∀ i : ℕ, v (g.coeff i) ≤ 1) ∧
          v (g.coeff n) = 1 := by
  let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hn_ne : f.coeff n ≠ 0 := by
    intro hzero
    have h0m : (0 : ℝ) = m := by
      simpa [hzero] using hnmax
    exact hmne h0m.symm
  have hdegree : g.natDegree = f.natDegree := by
    dsimp [g]
    exact Polynomial.natDegree_C_mul (p := f) (a0 := inv_ne_zero hn_ne)
  have hcoeff_abs : ∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i) := by
    intro i
    dsimp [g]
    calc
      v ((Polynomial.C (f.coeff n)⁻¹ * f).coeff i) =
          v ((f.coeff n)⁻¹ * f.coeff i) := by
            rw [Polynomial.coeff_C_mul]
      _ = v ((f.coeff n)⁻¹) * v (f.coeff i) := by
            rw [v.map_mul]
      _ = m⁻¹ * v (f.coeff i) := by
            rw [map_inv₀, hnmax]
  have hcoeff_le : ∀ i : ℕ, v (g.coeff i) ≤ 1 := by
    intro i
    rw [hcoeff_abs i]
    calc
      m⁻¹ * v (f.coeff i) ≤ m⁻¹ * m :=
        mul_le_mul_of_nonneg_left (hbound i) (inv_nonneg.mpr hmpos.le)
      _ = 1 := inv_mul_cancel₀ hmne
  have hn_one : v (g.coeff n) = 1 := by
    rw [hcoeff_abs n, hnmax, inv_mul_cancel₀ hmne]
  exact ⟨hdegree, hcoeff_abs, hcoeff_le, hn_one⟩

/-- normalization source: every nonzero field polynomial has a
scaled polynomial with coefficient maximum `1`, obtained by dividing by a
coefficient that attains the original positive maximum. -/
theorem irreduciblePolynomial_exists_normalized_scale_of_ne_zero
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ m : ℝ, ∃ n : ℕ, ∃ g : K[X],
      0 < m ∧ n ≤ f.natDegree ∧
        v (f.coeff n) = m ∧
          (∀ i : ℕ, v (f.coeff i) ≤ m) ∧
            g = Polynomial.C (f.coeff n)⁻¹ * f ∧
              g.natDegree = f.natDegree ∧
                (∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i)) ∧
                  (∀ i : ℕ, v (g.coeff i) ≤ 1) ∧
                    v (g.coeff n) = 1 := by
  rcases irreduciblePolynomial_exists_coeff_abs_max_of_ne_zero
      v hf with
    ⟨m, n, hmpos, hnle, hnmax, hbound⟩
  let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
  rcases irreduciblePolynomial_scale_by_max_coeff_abs_data
      v hmpos hnmax hbound with
    ⟨hdegree, hcoeff_abs, hcoeff_le, hn_one⟩
  exact
    ⟨m, n, g, hmpos, hnle, hnmax, hbound, rfl, hdegree,
      hcoeff_abs, hcoeff_le, hn_one⟩

/-- normalization source: if the original constant and
leading coefficients are strictly smaller than the coefficient maximum, then
after scaling by a maximum coefficient they are strictly inside the open unit
ball. -/
theorem irreduciblePolynomial_normalized_scale_endpoint_abs_lt_one
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    {f g : K[X]} {m : ℝ}
    (hmpos : 0 < m)
    (hdegree : g.natDegree = f.natDegree)
    (hcoeff_abs : ∀ i : ℕ, v (g.coeff i) = m⁻¹ * v (f.coeff i))
    (hconst : v (f.coeff 0) < m)
    (hlead : v f.leadingCoeff < m) :
    v (g.coeff 0) < 1 ∧ v g.leadingCoeff < 1 := by
  have hmne : m ≠ 0 := ne_of_gt hmpos
  constructor
  · rw [hcoeff_abs 0]
    calc
      m⁻¹ * v (f.coeff 0) < m⁻¹ * m :=
        mul_lt_mul_of_pos_left hconst (inv_pos.mpr hmpos)
      _ = 1 := inv_mul_cancel₀ hmne
  · have hlead_abs :
        v g.leadingCoeff = m⁻¹ * v f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ← hdegree]
      exact hcoeff_abs g.natDegree
    rw [hlead_abs]
    calc
      m⁻¹ * v f.leadingCoeff < m⁻¹ * m :=
        mul_lt_mul_of_pos_left hlead (inv_pos.mpr hmpos)
      _ = 1 := inv_mul_cancel₀ hmne

/-- normalized Hensel input: after scaling by a coefficient
that attains the positive coefficient maximum, strict endpoint bounds below
that maximum give the exact Hensel reduction factor input for the scaled
polynomial. -/
theorem irreduciblePolynomial_normalized_scale_hensel_reduction_factor_input
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {f : K[X]} {m : ℝ} {n : ℕ}
    (hmpos : 0 < m)
    (hnmax : v (f.coeff n) = m)
    (hbound : ∀ i : ℕ, v (f.coeff i) ≤ m)
    (hconst : v (f.coeff 0) < m)
    (hlead : v f.leadingCoeff < m) :
    let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
    ∃ F : (absoluteValueValuationSubring v hnonarch)[X],
      ∃ r : ℕ,
        F.map (algebraMap
            (absoluteValueValuationSubring v hnonarch) K) =
          g ∧
        F.natDegree = g.natDegree ∧
          0 < r ∧ r < F.natDegree ∧
            F.map (IsLocalRing.residue
                (absoluteValueValuationSubring v hnonarch)) =
              Polynomial.X ^ r *
                (F.map (IsLocalRing.residue
                  (absoluteValueValuationSubring v hnonarch)) /ₘ
                    Polynomial.X ^ r) ∧
              (Polynomial.X ^ r :
                (IsLocalRing.ResidueField
                  (absoluteValueValuationSubring v hnonarch))[X]).natDegree =
                r ∧
                IsCoprime (Polynomial.X ^ r)
                  (F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r) ∧
                  ((F.map (IsLocalRing.residue
                    (absoluteValueValuationSubring v hnonarch)) /ₘ
                      Polynomial.X ^ r).coeff 0) ≠ 0 := by
  let g : K[X] := Polynomial.C (f.coeff n)⁻¹ * f
  rcases irreduciblePolynomial_scale_by_max_coeff_abs_data
      v hmpos hnmax hbound with
    ⟨hdegree, hcoeff_abs, hcoeff_le, hn_one⟩
  rcases irreduciblePolynomial_normalized_scale_endpoint_abs_lt_one
      v hmpos hdegree hcoeff_abs hconst hlead with
    ⟨hconstg, hleadg⟩
  exact
    irreduciblePolynomial_exists_hensel_reduction_factor_input_of_field_coeffs
      v hnonarch g hcoeff_le hconstg hleadg hn_one

/-- reduction input: under the endpoint inequalities, choose
the first and last coefficients of value `1`; the first gives the exact
initial `X^r` divisor and the last lies before the natural degree. -/
theorem irreduciblePolynomial_exists_first_last_abs_eq_one_coeff
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (F : (absoluteValueValuationSubring v hnonarch)[X])
    (hconst : v (F.coeff 0 : K) < 1)
    (hlead : v (F.leadingCoeff : K) < 1)
    {n : ℕ} (hn : v (F.coeff n : K) = 1) :
    ∃ r s : ℕ,
      0 < r ∧ r ≤ s ∧ s < F.natDegree ∧
        v (F.coeff r : K) = 1 ∧
          v (F.coeff s : K) = 1 ∧
            (∀ i : ℕ, i < r → v (F.coeff i : K) < 1) ∧
              (∀ i : ℕ, v (F.coeff i : K) = 1 → i ≤ s) ∧
                Polynomial.X ^ r ∣
                    F.map (IsLocalRing.residue
                      (absoluteValueValuationSubring
                        v hnonarch)) ∧
                  ¬ Polynomial.X ^ (r + 1) ∣
                      F.map (IsLocalRing.residue
                        (absoluteValueValuationSubring
                          v hnonarch)) ∧
                    (F.map (IsLocalRing.residue
                      (absoluteValueValuationSubring
                        v hnonarch))).natDegree = s := by
  rcases irreduciblePolynomial_exists_first_abs_eq_one_coeff v hnonarch F hn with
    ⟨r, hr, hinit⟩
  rcases irreduciblePolynomial_exists_last_abs_eq_one_coeff v hnonarch F hn with
    ⟨s, hs, hlast⟩
  rcases irreduciblePolynomial_reduction_exact_X_pow_of_first_abs_eq_one
      v hnonarch F hinit hr with
    ⟨hdiv, hnotdiv⟩
  exact ⟨r, s,
    irreduciblePolynomial_first_abs_eq_one_index_pos_of_const_abs_lt_one
      v hnonarch F hconst hr,
    hlast r hr,
    irreduciblePolynomial_last_abs_eq_one_index_lt_natDegree_of_leading_abs_lt_one
      v hnonarch F hlead hs,
    hr, hs, hinit, hlast, hdiv, hnotdiv,
    irreduciblePolynomial_reduction_natDegree_eq_last_abs_eq_one
      v hnonarch F hs hlast⟩

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianFinite
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

namespace ValuationTheory

/-!
# Finite algebra consequences of Henselian pairs

This file keeps the Nakayama and finite-module completion consequences away
from the lightweight `HenselianDVF` core.
-/

noncomputable section

universe u v

namespace DiscreteValuationField

/-- If an ideal lies in the Jacobson radical of the base ring, then its action
on any module lands in the module Jacobson radical. -/
theorem ideal_smul_top_le_module_jacobson_of_le_jacobson_bot
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : I ≤ Ideal.jacobson (⊥ : Ideal R)) :
    I • (⊤ : Submodule R M) ≤ Module.jacobson R M := by
  rw [Ideal.jacobson_bot] at hI
  exact (Submodule.smul_mono hI le_rfl).trans
    (Ring.jacobson_smul_top_le R M)

/-- The `jac` field of `HenselianRing` gives the Nakayama/module-Jacobson
component needed after applying the Henselian ideal to any module. -/
theorem ideal_smul_top_le_module_jacobson_of_henselianRing
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {I : Ideal R} [HenselianRing R I] :
    I • (⊤ : Submodule R M) ≤ Module.jacobson R M :=
  ideal_smul_top_le_module_jacobson_of_le_jacobson_bot (by
    simpa only [Ideal.jacobson_bot] using (HenselianRing.jac (R := R) (I := I)))

/-- Algebra form of `ideal_smul_top_le_module_jacobson_of_henselianRing`: the
base Henselian ideal mapped into an algebra lies in the module Jacobson radical
after restricting scalars to the base. -/
theorem ideal_map_restrictScalars_le_module_jacobson_of_henselianRing
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} [HenselianRing R I] :
    (I.map (algebraMap R S)).restrictScalars R ≤ Module.jacobson R S := by
  simpa [Ideal.smul_top_eq_map] using
    (ideal_smul_top_le_module_jacobson_of_henselianRing
      (R := R) (M := S) (I := I))

/-- Finite algebra form of the Jacobson/Nakayama component: if an ideal lies
in the Jacobson radical of the base, then its extension to a finite algebra
lies in the Jacobson radical upstairs. -/
theorem ideal_map_le_jacobson_bot_of_le_jacobson_bot_of_moduleFinite
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] {I : Ideal R}
    (hI : I ≤ Ideal.jacobson (⊥ : Ideal R)) :
    I.map (algebraMap R S) ≤ Ideal.jacobson (⊥ : Ideal S) := by
  rw [Ideal.jacobson, le_sInf_iff]
  rintro Q ⟨-, hQmax⟩
  by_contra hle
  rw [IsConcreteLE.le_iff] at hle
  push Not at hle
  rcases hle with ⟨x, hxI, hxQ⟩
  let : Q.IsMaximal := hQmax
  let : Field (S ⧸ Q) := Ideal.Quotient.field Q
  let qlin : S →ₗ[R] S ⧸ Q := (Ideal.Quotient.mkₐ R Q).toLinearMap
  have : Module.Finite R (S ⧸ Q) :=
    Module.Finite.of_surjective qlin (Ideal.Quotient.mkₐ_surjective R Q)
  have hxQideal :
      Ideal.Quotient.mk Q x ∈ I.map (algebraMap R (S ⧸ Q)) := by
    simpa [Ideal.map_map, RingHom.comp_apply] using
      Ideal.mem_map_of_mem (Ideal.Quotient.mk Q) hxI
  have hunit : IsUnit (Ideal.Quotient.mk Q x) := by
    exact isUnit_iff_ne_zero.mpr (by
      intro hzero
      exact hxQ (Ideal.Quotient.eq_zero_iff_mem.mp hzero))
  have htop :
      (⊤ : Submodule R (S ⧸ Q)) ≤
        I • (⊤ : Submodule R (S ⧸ Q)) := by
    intro y hy
    rcases hunit with ⟨u, hu⟩
    have hyideal : y ∈ I.map (algebraMap R (S ⧸ Q)) := by
      rw [← Units.mul_inv_cancel_left u y]
      exact (I.map (algebraMap R (S ⧸ Q))).mul_mem_right
        (↑u⁻¹ * y) (by simpa [hu.symm] using hxQideal)
    simpa [Ideal.smul_top_eq_map] using hyideal
  have hbot :
      (⊤ : Submodule R (S ⧸ Q)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I
      (⊤ : Submodule R (S ⧸ Q)) Module.Finite.fg_top htop hI
  exact (top_ne_bot : (⊤ : Submodule R (S ⧸ Q)) ≠ ⊥) hbot

/-- Henselian-ring version of
`ideal_map_le_jacobson_bot_of_le_jacobson_bot_of_moduleFinite`. -/
theorem ideal_map_le_jacobson_bot_of_henselianRing_of_moduleFinite
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] {I : Ideal R} [HenselianRing R I] :
    I.map (algebraMap R S) ≤ Ideal.jacobson (⊥ : Ideal S) :=
  ideal_map_le_jacobson_bot_of_le_jacobson_bot_of_moduleFinite
    (R := R) (S := S) (I := I) (by
      simpa only [Ideal.jacobson_bot] using (HenselianRing.jac (R := R) (I := I)))

/-- In a Noetherian finite algebra over a Henselian pair, the extended
Henselian ideal is adically Hausdorff. -/
theorem isHausdorff_map_algebraMap_of_henselianRing_of_moduleFinite
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [IsNoetherianRing S]
    {I : Ideal R} [HenselianRing R I] :
    IsHausdorff (I.map (algebraMap R S)) S :=
  IsHausdorff.of_le_jacobson
    (R := S) (M := S) (I := I.map (algebraMap R S))
    (by simpa only [Ideal.jacobson_bot] using
      (ideal_map_le_jacobson_bot_of_henselianRing_of_moduleFinite
        (R := R) (S := S) (I := I)))

/-- Pulling back an adic power submodule along a linear equivalence gives the
corresponding adic power submodule on the source. -/
theorem linearEquiv_comap_pow_smul_top
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    ((I ^ n • ⊤ : Submodule R N).comap (e : M →ₗ[R] N)) =
      (I ^ n • ⊤ : Submodule R M) := by
  rw [Submodule.comap_equiv_eq_map_symm]
  rw [Submodule.map_smul'']
  rw [Submodule.map_top]
  simp

/-- Mapping an adic power submodule along a linear equivalence gives the
corresponding adic power submodule on the target. -/
theorem linearEquiv_map_pow_smul_top
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    ((I ^ n • ⊤ : Submodule R M).map (e : M →ₗ[R] N)) =
      (I ^ n • ⊤ : Submodule R N) := by
  rw [Submodule.map_smul'']
  rw [Submodule.map_top]
  simp

/-- Adic Hausdorffness is preserved by linear equivalence of modules. -/
theorem isHausdorff_of_linearEquiv
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    [IsHausdorff I M] : IsHausdorff I N := by
  refine ⟨fun y hy => ?_⟩
  have hsymm : e.symm y = 0 := by
    apply IsHausdorff.haus (I := I) (M := M) (show IsHausdorff I M from inferInstance)
    intro n
    have hy' : e.symm y ≡ e.symm 0
        [SMOD ((I ^ n • ⊤ : Submodule R N).comap (e : M →ₗ[R] N))] := by
      have hy0 : e (e.symm y) ≡ e (e.symm 0)
          [SMOD (I ^ n • ⊤ : Submodule R N)] := by
        simpa using hy n
      exact SModEq.comap (I ^ n • ⊤ : Submodule R N) (f := (e : M →ₗ[R] N)) hy0
    simpa [linearEquiv_comap_pow_smul_top (I := I) e n] using hy'
  exact e.symm.injective (by simpa using hsymm)

/-- Adic precompleteness is preserved by linear equivalence of modules. -/
theorem isPrecomplete_of_linearEquiv
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    [IsPrecomplete I M] : IsPrecomplete I N := by
  refine ⟨fun f hf => ?_⟩
  have hcf :
      ∀ {m n : ℕ}, m ≤ n →
        e.symm (f m) ≡ e.symm (f n) [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m n hmn
    have hfn : e (e.symm (f m)) ≡ e (e.symm (f n))
        [SMOD (I ^ m • ⊤ : Submodule R N)] := by
      simpa using hf hmn
    have hcomap : e.symm (f m) ≡ e.symm (f n)
        [SMOD ((I ^ m • ⊤ : Submodule R N).comap (e : M →ₗ[R] N))] :=
      SModEq.comap (I ^ m • ⊤ : Submodule R N) (f := (e : M →ₗ[R] N)) hfn
    simpa [linearEquiv_comap_pow_smul_top (I := I) e m] using hcomap
  obtain ⟨L, hL⟩ := IsPrecomplete.prec
    (show IsPrecomplete I M from inferInstance) hcf
  refine ⟨e L, fun n => ?_⟩
  have hmap : e (e.symm (f n)) ≡ e L
      [SMOD ((I ^ n • ⊤ : Submodule R M).map (e : M →ₗ[R] N))] :=
    SModEq.map (hL n) (e : M →ₗ[R] N)
  simpa [linearEquiv_map_pow_smul_top (I := I) e n] using hmap

/-- Hausdorffness for an ideal is invariant under a linear equivalence. -/
theorem isHausdorff_linearEquiv_iff
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsHausdorff I N ↔ IsHausdorff I M := by
  constructor
  · intro h
    let : IsHausdorff I N := h
    exact isHausdorff_of_linearEquiv I e.symm
  · intro h
    let : IsHausdorff I M := h
    exact isHausdorff_of_linearEquiv I e

/-- Precompleteness for an ideal is invariant under a linear equivalence. -/
theorem isPrecomplete_linearEquiv_iff
    {R M N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    IsPrecomplete I N ↔ IsPrecomplete I M := by
  constructor
  · intro h
    let : IsPrecomplete I N := h
    exact isPrecomplete_of_linearEquiv I e.symm
  · intro h
    let : IsPrecomplete I M := h
    exact isPrecomplete_of_linearEquiv I e

/-- Same-universe finite modules over a Noetherian adically complete ring are
adically complete. -/
theorem isAdicComplete_of_moduleFinite_sameUniverse
    {R M : Type u} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete I R] :
    IsAdicComplete I M := by
  refine AdicCompletion.of_bijective_iff.mp ?_
  let e : M ≃ₗ[R] AdicCompletion I M :=
    (TensorProduct.lid R M).symm.trans
      ((TensorProduct.congr (AdicCompletion.ofLinearEquiv I R)
        (LinearEquiv.refl R M)).trans
        ((AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M).restrictScalars R))
  have heq : (e : M →ₗ[R] AdicCompletion I M) = AdicCompletion.of I M := by
    ext x n
    simp [e]
    exact one_smul (R ⧸ (I ^ n • ⊤ : Ideal R))
      (Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule R M)) x)
  have hebij : Function.Bijective (e : M → AdicCompletion I M) := e.bijective
  rw [← heq]
  exact hebij

/-- A finite module over a Noetherian adically complete ring is adically complete.

This is a universe-polymorphic wrapper around mathlib's tensor-product
finite-module completion theorem. -/
theorem isAdicComplete_of_moduleFinite
    {R : Type u} {M : Type v} [CommRing R] (I : Ideal R)
    [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [Module.Finite R M]
    [IsAdicComplete I R] :
    IsAdicComplete I M := by
  let : Small.{u} M := Module.Finite.small R M
  let : Module.Finite R (Shrink.{u} M) :=
    Module.Finite.of_surjective
      ((Shrink.linearEquiv R M).symm : M →ₗ[R] Shrink.{u} M)
      (Shrink.linearEquiv R M).symm.surjective
  have : IsAdicComplete I (Shrink.{u} M) :=
    isAdicComplete_of_moduleFinite_sameUniverse (I := I)
  exact ValuationTheory.DiscreteValuationField.isAdicComplete_of_linearEquiv
    (I := I) (Shrink.linearEquiv R M)

/-- A finite algebra over a Noetherian `I`-adically complete base is Henselian
along the ideal generated by `I`. -/
theorem henselianRing_map_algebraMap_of_moduleFinite_of_isAdicComplete
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} [IsNoetherianRing R] [Module.Finite R S]
    [IsAdicComplete I R] :
    HenselianRing S (I.map (algebraMap R S)) := by
  have hRS : IsAdicComplete I S :=
    isAdicComplete_of_moduleFinite (I := I) (M := S)
  have hmap : IsAdicComplete (I.map (algebraMap R S)) S :=
    (isAdicComplete_map_algebraMap_iff (I := I) (S := S)).2 hRS
  let : IsAdicComplete (I.map (algebraMap R S)) S := hmap
  infer_instance

namespace HenselianDVF

variable {K : Type u} [Field K]

/-- The maximal-ideal topology on a Henselian DVF valuation ring is separated.

The proof uses only the Henselian Jacobson condition together with the
Noetherian DVR structure of the valuation ring. -/
theorem isHausdorff_maximalIdeal (F : HenselianDVF.{u, v} K) :
    IsHausdorff F.maximalIdeal F.valuationSubring := by
  let : IsNoetherianRing F.valuationSubring :=
    F.toDVF.valuationSubring_isNoetherianRing
  exact
    IsHausdorff.of_le_jacobson
      (R := F.valuationSubring) (M := F.valuationSubring)
      (I := F.maximalIdeal)
      HenselianRing.jac

/-- A precomplete Henselian DVF valuation ring is adically complete at its
maximal ideal, since separatedness is automatic. -/
theorem isAdicComplete_maximalIdeal_of_isPrecomplete
    (F : HenselianDVF.{u, v} K)
    [IsPrecomplete F.maximalIdeal F.valuationSubring] :
    IsAdicComplete F.maximalIdeal F.valuationSubring where
  toIsHausdorff := F.isHausdorff_maximalIdeal
  toIsPrecomplete := inferInstance

end HenselianDVF

end DiscreteValuationField

end

end ValuationTheory

end
