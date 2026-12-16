-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.CharP.Subring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.Basic
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace ValuationTheory

/-!
# Discretely valued fields

This is the basic one-dimensional API for fields equipped with a chosen
rank-one discrete valuation.
-/

noncomputable section

universe u v

namespace ValuationSubring

/-- A valuation subring has the characteristic of its ambient field. -/
instance charP {K : Type u} [Field K] (R : ValuationSubring K) (p : ℕ) [CharP K p] :
    CharP R p :=
  R.subtype.charP R.subtype_injective p

end ValuationSubring

namespace DiscreteValuationField

/-- A field with a chosen rank-one discrete valuation. -/
structure DVF (K : Type u) [Field K] where
  /-- The ordered multiplicative value group. -/
  ValueGroup : Type v
  /-- The ordered commutative group-with-zero structure on the value group. -/
  [instValueGroup : LinearOrderedCommGroupWithZero ValueGroup]
  /-- The chosen valuation on the field. -/
  valuation : _root_.Valuation K ValueGroup
  /-- The chosen valuation has discrete rank one. -/
  [instRankOneDiscrete : valuation.IsRankOneDiscrete]

attribute [instance] DVF.instValueGroup DVF.instRankOneDiscrete

namespace DVF

variable {K : Type u} [Field K]

/-- The valuation subring of a DVF. -/
abbrev valuationSubring (F : DVF.{u, v} K) : Type u :=
  F.valuation.valuationSubring

/-- The valuation subring of a discrete valuation field is a commutative ring. -/
instance valuationSubring.commRing (F : DVF.{u, v} K) :
    CommRing F.valuationSubring :=
  ValuationSubring.instCommRingSubtypeMem F.valuation.valuationSubring

/-- The valuation subring of a discrete valuation field is local. -/
instance valuationSubring.isLocalRing (F : DVF.{u, v} K) :
    IsLocalRing F.valuationSubring :=
  ValuationSubring.isLocalRing F.valuation.valuationSubring

/-- The valuation subring of a discrete valuation field is an integral domain. -/
instance valuationSubring.isDomain (F : DVF.{u, v} K) :
    IsDomain F.valuationSubring :=
  ValuationSubring.instIsDomainSubtypeMem F.valuation.valuationSubring

/-- The maximal ideal of the valuation subring. -/
abbrev maximalIdeal (F : DVF.{u, v} K) : Ideal F.valuationSubring :=
  IsLocalRing.maximalIdeal F.valuationSubring

/-- The residue field of the valuation subring. -/
abbrev residueField (F : DVF.{u, v} K) : Type u :=
  IsLocalRing.ResidueField F.valuationSubring

/-- The residue ring of a discrete valuation field carries its canonical field structure. -/
instance residueField.field (F : DVF.{u, v} K) : Field F.residueField :=
  IsLocalRing.ResidueField.field F.valuation.valuationSubring

/-- The residue map of a DVF. -/
abbrev residueMap (F : DVF.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  IsLocalRing.residue F.valuationSubring

/-- The valuation subring of a DVF is a DVR. -/
theorem valuationSubring_isDiscreteValuationRing (F : DVF.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring :=
  Valuation.valuationSubring_isDiscreteValuationRing F.valuation

/-- The valuation ring of a DVF is a fraction ring inside the field. -/
theorem valuationSubring_isFractionRing (F : DVF.{u, v} K) :
    IsFractionRing F.valuationSubring K :=
  (Valuation.valuationSubring.integers (v := F.valuation)).isFractionRing

/-- The valuation ring of a DVF is integrally closed. -/
theorem valuationSubring_isIntegrallyClosed (F : DVF.{u, v} K) :
    IsIntegrallyClosed F.valuationSubring := by
  change IsIntegrallyClosed F.valuation.valuationSubring
  infer_instance

/-- The valuation ring of a DVF is Noetherian. -/
theorem valuationSubring_isNoetherianRing (F : DVF.{u, v} K) :
    IsNoetherianRing F.valuationSubring := by
  have : IsDiscreteValuationRing F.valuationSubring :=
    F.valuationSubring_isDiscreteValuationRing
  infer_instance

/-- Membership in the valuation subring is `v x <= 1`. -/
theorem mem_valuationSubring_iff (F : DVF.{u, v} K) (x : K) :
    x ∈ F.valuation.valuationSubring ↔ F.valuation x <= 1 :=
  Valuation.mem_valuationSubring_iff (v := F.valuation) x

/-- Maximal-ideal membership is `v x < 1`. -/
theorem mem_maximalIdeal_iff (F : DVF.{u, v} K)
    (x : F.valuationSubring) :
    x ∈ F.maximalIdeal ↔ F.valuation (x : K) < 1 := by
  change
    x ∈ IsLocalRing.maximalIdeal F.valuation.valuationSubring ↔
    (F.valuation (x : K) < 1)
  exact Valuation.mem_maximalIdeal_iff (v := F.valuation)

/-- Zero residue is equivalent to membership in the maximal ideal. -/
theorem residue_eq_zero_iff (F : DVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x = 0 ↔ x ∈ F.maximalIdeal := by
  change
    IsLocalRing.residue F.valuation.valuationSubring x = 0 ↔
    x ∈ IsLocalRing.maximalIdeal F.valuation.valuationSubring
  exact IsLocalRing.residue_eq_zero_iff x

/-- A residue class in a DVF valuation ring is nonzero exactly when its
representative is a unit of the valuation ring. -/
theorem residue_ne_zero_iff_isUnit (F : DVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x ≠ 0 ↔ IsUnit x := by
  change IsLocalRing.residue F.valuation.valuationSubring x ≠ 0 ↔ IsUnit x
  exact IsLocalRing.residue_ne_zero_iff_isUnit x

/-- The residue map is surjective. -/
theorem residue_surjective (F : DVF.{u, v} K) :
    Function.Surjective F.residueMap :=
  IsLocalRing.residue_surjective (R := F.valuation.valuationSubring)

/-- A DVF has a uniformizer in its valuation subring. -/
theorem exists_uniformizer (F : DVF.{u, v} K) :
    Exists (fun pi : F.valuationSubring => F.valuation.IsUniformizer (pi : K)) := by
  change Exists
    (fun pi : F.valuation.valuationSubring => F.valuation.IsUniformizer (pi : K))
  exact Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial F.valuation

/-- A uniformizer lies in the maximal ideal. -/
theorem uniformizer_mem_maximalIdeal (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∈ F.maximalIdeal := by
  change pi ∈ IsLocalRing.maximalIdeal F.valuation.valuationSubring
  exact (Valuation.mem_maximalIdeal_iff (v := F.valuation)).2 hpi.val_lt_one

/-- A uniformizer generates the maximal ideal. -/
theorem maximalIdeal_eq_span_uniformizer (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    F.maximalIdeal = Ideal.span (Set.singleton pi) := by
  change IsLocalRing.maximalIdeal F.valuation.valuationSubring =
    Ideal.span (Set.singleton pi)
  exact Valuation.IsUniformizer.is_generator (v := F.valuation) hpi

/-- Powers of the maximal ideal are generated by powers of any chosen
uniformizer. -/
theorem maximalIdeal_pow_eq_span_uniformizer_pow (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    F.maximalIdeal ^ n = Ideal.span ({pi ^ n} : Set F.valuationSubring) := by
  rw [F.maximalIdeal_eq_span_uniformizer hpi]
  exact Ideal.span_singleton_pow pi n

/-- Membership in a power of the maximal ideal is divisibility by the
corresponding power of a uniformizer. -/
theorem mem_maximalIdeal_pow_iff_uniformizer_pow_dvd (F : DVF.{u, v} K)
    {pi x : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    x ∈ F.maximalIdeal ^ n ↔ pi ^ n ∣ x := by
  rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n,
    Ideal.mem_span_singleton]

/-- No power of a uniformizer lies one step deeper in the maximal-ideal
filtration. -/
theorem uniformizer_pow_not_mem_maximalIdeal_pow_succ
    (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    pi ^ n ∉ F.maximalIdeal ^ (n + 1) := by
  rw [F.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd hpi (n + 1)]
  rintro ⟨a, ha⟩
  have hpi_ne : pi ≠ 0 := by
    intro hzero
    exact hpi.ne_zero (by simpa using congrArg (fun x : F.valuationSubring => (x : K)) hzero)
  have hpow_ne : pi ^ n ≠ 0 := pow_ne_zero n hpi_ne
  have hcancel : (1 : F.valuationSubring) = pi * a := by
    apply mul_left_cancel₀ hpow_ne
    calc
      pi ^ n * (1 : F.valuationSubring) = pi ^ n := by rw [mul_one]
      _ = pi ^ (n + 1) * a := ha
      _ = (pi ^ n * pi) * a := by rw [pow_succ]
      _ = pi ^ n * (pi * a) := by rw [mul_assoc]
  have hunit : IsUnit pi :=
    isUnit_iff_dvd_one.2 ⟨a, hcancel⟩
  exact hpi.not_isUnit hunit

/-- A uniformizer belongs to the maximal ideal but not to its square. -/
theorem uniformizer_not_mem_maximalIdeal_sq (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∉ F.maximalIdeal ^ 2 := by
  simpa using F.uniformizer_pow_not_mem_maximalIdeal_pow_succ hpi 1

/-- Every nonzero ideal in the valuation ring of a DVF is a power of the maximal
ideal. -/
theorem nonzero_ideal_eq_maximalIdeal_pow (F : DVF.{u, v} K)
    (I : Ideal F.valuationSubring) (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = F.maximalIdeal ^ n := by
  obtain ⟨pi, hpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible F.valuationSubring
  obtain ⟨n, hn⟩ :=
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hpi
  refine ⟨n, ?_⟩
  rw [hn]
  rw [← Ideal.span_singleton_pow]
  rw [← hpi.maximalIdeal_eq]

/-- An element of the valuation ring lying in the maximal ideal but not in its
square is a uniformizer. -/
theorem isUniformizer_of_mem_maximalIdeal_of_not_mem_maximalIdeal_sq
    (F : DVF.{u, v} K) {x : F.valuationSubring}
    (hx : x ∈ F.maximalIdeal) (hx_sq : x ∉ F.maximalIdeal ^ 2) :
    F.valuation.IsUniformizer (x : K) := by
  have hx_ne : x ≠ 0 := by
    intro hzero
    exact hx_sq (by simp [hzero])
  have hspan_ne : Ideal.span ({x} : Set F.valuationSubring) ≠ ⊥ := by
    intro hspan
    have hx_bot : x ∈ (⊥ : Ideal F.valuationSubring) := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self x
    exact hx_ne (by simpa using hx_bot)
  rcases F.nonzero_ideal_eq_maximalIdeal_pow
      (Ideal.span ({x} : Set F.valuationSubring)) hspan_ne with
    ⟨n, hn⟩
  have hspan_le_max :
      Ideal.span ({x} : Set F.valuationSubring) ≤ F.maximalIdeal := by
    rw [Ideal.span_le]
    intro y hy
    have hyx : y = x := by simpa using hy
    simpa [hyx] using hx
  have hn_ne_zero : n ≠ 0 := by
    intro hn_zero
    have hone : (1 : F.valuationSubring) ∈ F.maximalIdeal := by
      have htop_le :
          (⊤ : Ideal F.valuationSubring) ≤ F.maximalIdeal := by
        simpa [hn, hn_zero] using hspan_le_max
      exact htop_le trivial
    exact
      (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime.one_notMem
        hone
  have hn_lt_two : n < 2 := by
    by_contra hnot
    have htwo_le : 2 ≤ n := Nat.le_of_not_lt hnot
    have hx_span : x ∈ Ideal.span ({x} : Set F.valuationSubring) :=
      Ideal.mem_span_singleton_self x
    have hx_pow : x ∈ F.maximalIdeal ^ n := by
      simpa [hn] using hx_span
    exact hx_sq (Ideal.pow_le_pow_right htwo_le hx_pow)
  have hn_eq_one : n = 1 := by
    cases n with
    | zero => exact (hn_ne_zero rfl).elim
    | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
            exact
              ((not_lt_of_ge
                (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))))
                hn_lt_two).elim
  have hmax :
      F.maximalIdeal = Ideal.span ({x} : Set F.valuationSubring) := by
    simpa [hn_eq_one] using hn.symm
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span (v := F.valuation) hmax

/-- Multiplying a uniformizer by a valuation-ring unit does not move it into
the square of the maximal ideal. -/
theorem uniformizer_mul_unit_not_mem_maximalIdeal_sq
    (F : DVF.{u, v} K) {pi u : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (hu : IsUnit u) :
    pi * u ∉ F.maximalIdeal ^ 2 := by
  intro hmem
  have hmem' : u * pi ∈ F.maximalIdeal ^ 2 := by
    rw [mul_comm u pi]
    exact hmem
  exact F.uniformizer_not_mem_maximalIdeal_sq hpi
    (((F.maximalIdeal ^ 2).unit_mul_mem_iff_mem hu).1 hmem')

/-- The maximal ideal of a DVF valuation ring is nonzero. -/
theorem maximalIdeal_ne_bot (F : DVF.{u, v} K) :
    F.maximalIdeal ≠ ⊥ := by
  rcases F.exists_uniformizer with ⟨pi, hpi⟩
  intro hbot
  have hmem : pi ∈ (⊥ : Ideal F.valuationSubring) := by
    rw [← hbot]
    exact F.uniformizer_mem_maximalIdeal hpi
  have hzero_sub : pi = 0 := by
    simpa using hmem
  apply hpi.ne_zero
  exact Subtype.ext_iff.mp hzero_sub

/-! ### Successive quotients of powers of the maximal ideal -/

/-- The submodule `m^(n+1)` inside `m^n`. -/
abbrev maximalIdealPowSuccSubmodule (F : DVF.{u, v} K) (n : ℕ) :
    Submodule F.valuationSubring ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) :=
  Submodule.comap (Submodule.subtype (p := (F.maximalIdeal ^ n : Ideal F.valuationSubring)))
    ((F.maximalIdeal ^ (n + 1) : Ideal F.valuationSubring) :
      Submodule F.valuationSubring F.valuationSubring)

/-- The additive ideal-power quotient `m^n/m^(n+1)`. -/
def MaximalIdealPowSuccQuot (F : DVF.{u, v} K) (n : ℕ) : Type u :=
  ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
    F.maximalIdealPowSuccSubmodule n

/-- A successive maximal-ideal quotient is an additive commutative group. -/
instance maximalIdealPowSuccQuotAddCommGroup
    (F : DVF.{u, v} K) (n : ℕ) :
    AddCommGroup (F.MaximalIdealPowSuccQuot n) := by
  change AddCommGroup
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n)
  infer_instance

/-- A successive maximal-ideal quotient is a module over the valuation subring. -/
instance maximalIdealPowSuccQuotModule
    (F : DVF.{u, v} K) (n : ℕ) :
    Module F.valuationSubring (F.MaximalIdealPowSuccQuot n) := by
  change Module F.valuationSubring
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n)
  infer_instance

/-- Explicit access to the concrete submodule-quotient representation. -/
def maximalIdealPowSuccQuotConcreteLinearEquiv
    (F : DVF.{u, v} K) (n : ℕ) :
    F.MaximalIdealPowSuccQuot n ≃ₗ[F.valuationSubring]
      (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
        F.maximalIdealPowSuccSubmodule n) := by
  change
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
        F.maximalIdealPowSuccSubmodule n) ≃ₗ[F.valuationSubring]
      (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
        F.maximalIdealPowSuccSubmodule n)
  exact LinearEquiv.refl F.valuationSubring _

/-- The quotient map `m^n → m^n/m^(n+1)`. -/
def maximalIdealPowSuccQuotMk (F : DVF.{u, v} K) (n : ℕ) :
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) →ₗ[F.valuationSubring]
      F.MaximalIdealPowSuccQuot n := by
  change
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)
      →ₗ[F.valuationSubring]
        (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
          F.maximalIdealPowSuccSubmodule n)
  exact Submodule.mkQ (F.maximalIdealPowSuccSubmodule n)

/-- The concrete linear equivalence sends a quotient representative to the same coset. -/
@[simp]
theorem maximalIdealPowSuccQuotConcreteLinearEquiv_mk
    (F : DVF.{u, v} K) (n : ℕ)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotConcreteLinearEquiv n
        (F.maximalIdealPowSuccQuotMk n a) =
      Submodule.Quotient.mk a :=
  rfl

/-- The canonical map onto a successive maximal-ideal quotient is surjective. -/
theorem maximalIdealPowSuccQuotMk_surjective
    (F : DVF.{u, v} K) (n : ℕ) :
    Function.Surjective (F.maximalIdealPowSuccQuotMk n) :=
  Submodule.mkQ_surjective (F.maximalIdealPowSuccSubmodule n)

/-- Eliminate an ideal-power quotient class through its canonical map. -/
protected theorem MaximalIdealPowSuccQuot.inductionOn
    (F : DVF.{u, v} K) (n : ℕ)
    {motive : F.MaximalIdealPowSuccQuot n → Prop}
    (q : F.MaximalIdealPowSuccQuot n)
    (h : ∀ a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u),
      motive (F.maximalIdealPowSuccQuotMk n a)) :
    motive q := by
  change motive
    (show ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n from q)
  refine Submodule.Quotient.induction_on
    (F.maximalIdealPowSuccSubmodule n) q ?_
  intro a
  exact h a

/-- Binary elimination through arbitrary ideal-power representatives. -/
protected theorem MaximalIdealPowSuccQuot.inductionOn₂
    (F : DVF.{u, v} K) (n : ℕ)
    {motive : F.MaximalIdealPowSuccQuot n →
      F.MaximalIdealPowSuccQuot n → Prop}
    (q r : F.MaximalIdealPowSuccQuot n)
    (h : ∀ a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u),
      motive (F.maximalIdealPowSuccQuotMk n a)
        (F.maximalIdealPowSuccQuotMk n b)) :
    motive q r := by
  refine MaximalIdealPowSuccQuot.inductionOn F n
    (motive := fun q' ↦ motive q' r) q ?_
  intro a
  refine MaximalIdealPowSuccQuot.inductionOn F n
    (motive := fun r' ↦ motive (F.maximalIdealPowSuccQuotMk n a) r') r ?_
  intro b
  exact h a b

/-- Descend a representative-level function constant modulo `m^(n+1)`. -/
def maximalIdealPowSuccQuotLift
    (F : DVF.{u, v} K) {P : Sort*} (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) → P)
    (h : ∀ a b, a - b ∈ F.maximalIdealPowSuccSubmodule n →
      f a = f b) :
    F.MaximalIdealPowSuccQuot n → P := by
  change
    ((((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) → P)
  refine Quotient.lift f ?_
  intro a b hab
  have hq :
      (Submodule.Quotient.mk a :
        ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
          F.maximalIdealPowSuccSubmodule n) =
        Submodule.Quotient.mk b :=
    Quotient.sound hab
  exact h a b
    ((Submodule.Quotient.eq (F.maximalIdealPowSuccSubmodule n)).1 hq)

/-- A lift from the successive ideal quotient evaluates on representatives by the supplied map. -/
@[simp]
theorem maximalIdealPowSuccQuotLift_mk
    (F : DVF.{u, v} K) {P : Sort*} (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) → P)
    (h : ∀ a b, a - b ∈ F.maximalIdealPowSuccSubmodule n →
      f a = f b)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotLift n f h
        (F.maximalIdealPowSuccQuotMk n a) = f a :=
  rfl

/-- Descend a linear map vanishing on `m^(n+1)` inside `m^n`. -/
def maximalIdealPowSuccQuotLinearLift
    (F : DVF.{u, v} K) {M : Type*} [AddCommGroup M]
    [Module F.valuationSubring M] (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)
      →ₗ[F.valuationSubring] M)
    (h : F.maximalIdealPowSuccSubmodule n ≤ f.ker) :
    F.MaximalIdealPowSuccQuot n →ₗ[F.valuationSubring] M := by
  change
    (((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) →ₗ[F.valuationSubring] M
  exact (F.maximalIdealPowSuccSubmodule n).liftQ f h

/-- The linear lift from a successive ideal quotient has the prescribed value on representatives. -/
@[simp]
theorem maximalIdealPowSuccQuotLinearLift_mk
    (F : DVF.{u, v} K) {M : Type*} [AddCommGroup M]
    [Module F.valuationSubring M] (n : ℕ)
    (f : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)
      →ₗ[F.valuationSubring] M)
    (h : F.maximalIdealPowSuccSubmodule n ≤ f.ker)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotLinearLift n f h
        (F.maximalIdealPowSuccQuotMk n a) = f a :=
  rfl

/-- A successive ideal-quotient class is zero exactly when its representative
lies in the next power. -/
theorem maximalIdealPowSuccQuotMk_eq_zero_iff (F : DVF.{u, v} K) (n : ℕ)
    (a : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotMk n a = 0 ↔
      (a : F.valuationSubring) ∈ F.maximalIdeal ^ (n + 1) := by
  change (Submodule.Quotient.mk a :
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two successive ideal-quotient classes agree exactly when their difference
lies in the next power. -/
@[simp]
theorem maximalIdealPowSuccQuotMk_eq_iff
    (F : DVF.{u, v} K) (n : ℕ)
    (a b : ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u)) :
    F.maximalIdealPowSuccQuotMk n a =
        F.maximalIdealPowSuccQuotMk n b ↔
      a - b ∈ F.maximalIdealPowSuccSubmodule n := by
  change (Submodule.Quotient.mk a :
    ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) ⧸
      F.maximalIdealPowSuccSubmodule n) =
    Submodule.Quotient.mk b ↔ _
  exact Submodule.Quotient.eq (F.maximalIdealPowSuccSubmodule n)

/-- Multiplication by the corresponding uniformizer power lands in the required
maximal-ideal power. -/
theorem mul_uniformizer_pow_mem_maximalIdeal_pow (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (r : F.valuationSubring) :
    r * pi ^ n ∈ F.maximalIdeal ^ n := by
  rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n]
  rw [Ideal.mem_span_singleton]
  exact ⟨r, mul_comm _ _⟩

/-- Multiplication by `pi^n`, landing in `m^n`. -/
def maximalIdealPowMulUniformizerPowMap (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.valuationSubring →ₗ[F.valuationSubring]
      ((F.maximalIdeal ^ n : Ideal F.valuationSubring) : Type u) where
  toFun r := ⟨r * pi ^ n, F.mul_uniformizer_pow_mem_maximalIdeal_pow hpi n r⟩
  map_add' r s := by
    ext
    simp [add_mul]
  map_smul' a r := by
    ext
    simp [mul_assoc]

/-- After multiplying by a uniformizer power, next-level membership is equivalent
to maximal-ideal membership. -/
theorem mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) (r : F.valuationSubring) :
    r * pi ^ n ∈ F.maximalIdeal ^ (n + 1) ↔ r ∈ F.maximalIdeal := by
  rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi (n + 1),
    F.maximalIdeal_eq_span_uniformizer hpi]
  constructor
  · intro h
    rcases (Ideal.mem_span_singleton.mp h) with ⟨c, hc⟩
    refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
    have hpi_ne : pi ≠ 0 := by
      intro hzero
      exact hpi.ne_zero (by simpa using congrArg (fun x : F.valuationSubring => (x : K)) hzero)
    have hne : pi ^ n ≠ 0 := pow_ne_zero n hpi_ne
    have hcancel : r * pi ^ n = (pi * c) * pi ^ n := by
      calc
        r * pi ^ n = pi ^ (n + 1) * c := hc
        _ = (pi * c) * pi ^ n := by
          rw [pow_succ']
          ring
    exact mul_right_cancel₀ hne hcancel
  · intro h
    rcases (Ideal.mem_span_singleton.mp h) with ⟨c, hc⟩
    refine Ideal.mem_span_singleton.mpr ⟨c, ?_⟩
    rw [hc]
    rw [pow_succ']
    ring

/-- The map `O → m^n/m^(n+1)` induced by multiplication by `pi^n`. -/
def maximalIdealPowSuccQuotMulUniformizerPowMap (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.valuationSubring →ₗ[F.valuationSubring] F.MaximalIdealPowSuccQuot n :=
  (F.maximalIdealPowSuccQuotMk n).comp
    (F.maximalIdealPowMulUniformizerPowMap hpi n)

/-- The kernel of multiplication by a uniformizer power is the residue-level defining submodule. -/
theorem maximalIdealPowSuccQuotMulUniformizerPowMap_ker (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    LinearMap.ker (F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n) =
      F.maximalIdeal := by
  ext r
  rw [LinearMap.mem_ker]
  change F.maximalIdealPowSuccQuotMk n
      (F.maximalIdealPowMulUniformizerPowMap hpi n r) = 0 ↔
    r ∈ F.maximalIdeal
  rw [F.maximalIdealPowSuccQuotMk_eq_zero_iff n]
  change r * pi ^ n ∈ F.maximalIdeal ^ (n + 1) ↔ r ∈ F.maximalIdeal
  exact F.mul_uniformizer_pow_mem_maximalIdeal_pow_succ_iff hpi n r

/-- Multiplication by a uniformizer power surjects onto the successive ideal quotient. -/
theorem maximalIdealPowSuccQuotMulUniformizerPowMap_surjective (F : DVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    Function.Surjective (F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n) := by
  intro x
  refine MaximalIdealPowSuccQuot.inductionOn F n
    (motive := fun x' ↦
      ∃ a, F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n a = x') x ?_
  intro a
  have ha_span : (a : F.valuationSubring) ∈
      Ideal.span ({pi ^ n} : Set F.valuationSubring) := by
    simpa [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n] using a.2
  rcases (Ideal.mem_span_singleton.mp ha_span) with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  change F.maximalIdealPowSuccQuotMk n
      (F.maximalIdealPowMulUniformizerPowMap hpi n r) =
    F.maximalIdealPowSuccQuotMk n a
  have hrep : F.maximalIdealPowMulUniformizerPowMap hpi n r = a := by
    ext
    simp [maximalIdealPowMulUniformizerPowMap, hr, mul_comm]
  rw [hrep]

/-- Principal-ideal scaling: multiplication by `pi^n` identifies
`O/m` linearly with `m^n/m^(n+1)`. -/
noncomputable def residueLinearEquivMaximalIdealPowSuccQuotOfUniformizer
    (F : DVF.{u, v} K) {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.residueField ≃ₗ[F.valuationSubring] F.MaximalIdealPowSuccQuot n :=
  (Submodule.quotEquivOfEq (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring)
      (LinearMap.ker (F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n))
      (F.maximalIdealPowSuccQuotMulUniformizerPowMap_ker hpi n).symm).trans
    ((F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n).quotKerEquivOfSurjective
      (F.maximalIdealPowSuccQuotMulUniformizerPowMap_surjective hpi n))

/-- Additive form of `O/m ≃ m^n/m^(n+1)`. -/
noncomputable def residueAddEquivMaximalIdealPowSuccQuotOfUniformizer
    (F : DVF.{u, v} K) {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    F.residueField ≃+ F.MaximalIdealPowSuccQuot n :=
  (F.residueLinearEquivMaximalIdealPowSuccQuotOfUniformizer hpi n).toAddEquiv

/-- The residue-to-graded-piece equivalence sends a residue class to its
uniformizer-scaled quotient class. -/
@[simp] theorem residueAddEquivMaximalIdealPowSuccQuotOfUniformizer_residue
    (F : DVF.{u, v} K) {pi : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ)
    (r : F.valuationSubring) :
    F.residueAddEquivMaximalIdealPowSuccQuotOfUniformizer hpi n
        (F.residueMap r) =
      F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n r := by
  let f := F.maximalIdealPowSuccQuotMulUniformizerPowMap hpi n
  let hker :
      (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring) =
        LinearMap.ker f :=
    (F.maximalIdealPowSuccQuotMulUniformizerPowMap_ker hpi n).symm
  change (Submodule.quotEquivOfEq
        (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring)
        (LinearMap.ker f) hker).trans
      (f.quotKerEquivOfSurjective
        (F.maximalIdealPowSuccQuotMulUniformizerPowMap_surjective hpi n))
      (Submodule.Quotient.mk r) = f r
  rw [LinearEquiv.trans_apply]
  have hquot :
      Submodule.quotEquivOfEq
          (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring)
          (LinearMap.ker f) hker (Submodule.Quotient.mk r) =
        (Submodule.Quotient.mk r :
          F.valuationSubring ⧸ LinearMap.ker f) := by
    exact Submodule.quotEquivOfEq_mk
      (p := (F.maximalIdeal : Submodule F.valuationSubring F.valuationSubring))
      (p' := LinearMap.ker f) hker r
  rw [hquot]
  rw [LinearMap.quotKerEquivOfSurjective_apply_mk]

end DVF
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.Henselian
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace ValuationTheory

/-!
# Henselian discretely valued fields

This file contains the lightweight package for a discretely valued field whose
valuation ring is Henselian at its maximal ideal.
-/

noncomputable section

universe u v

namespace DiscreteValuationField

/-- The idempotent polynomial `X^2 - X` is monic in every nontrivial
coefficient ring. -/
theorem idempotentPolynomial_monic
    {R : Type*} [CommRing R] [Nontrivial R] :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).Monic := by
  exact Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]
    norm_num)

/-- A quotient idempotent is an approximate root of `X^2 - X`. -/
theorem idempotentPolynomial_eval_mem_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0 ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change
    Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).eval a0) = 0
  simpa [pow_two] using sub_eq_zero.mpr ha0.eq

/-- At a quotient idempotent, the derivative of `X^2 - X` is a unit in the
quotient. -/
theorem idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
    {R : Type*} [CommRing R] {I : Ideal R} (a0 : R)
    (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    IsUnit
      (Ideal.Quotient.mk I
        ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0)) := by
  rw [isUnit_iff_exists]
  refine
    ⟨Ideal.Quotient.mk I
      ((Polynomial.X ^ 2 - Polynomial.X : Polynomial R).derivative.eval a0),
      ?_, ?_⟩
  · simp [pow_two]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring
  · simp [pow_two]
    calc
      (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) *
          (Ideal.Quotient.mk I a0 + Ideal.Quotient.mk I a0 - 1) =
        1 + (4 * (Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I a0) -
          4 * Ideal.Quotient.mk I a0) := by
          ring
      _ = 1 := by
          rw [ha0.eq]
          ring

/-- Idempotents lift along a surjective ring map whose kernel is a Henselian
ideal.

This is the `X^2 - X` simple-root form of Hensel's lemma.  At an idempotent,
the derivative `2X - 1` is a unit because its square is `1`. -/
theorem exists_idempotent_lift_of_surjective_henselianRing_ker
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f)
    [HenselianRing R (RingHom.ker f)]
    (e : S) (he : IsIdempotentElem e) :
    ∃ e' : R, IsIdempotentElem e' ∧ f e' = e := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
      have hS : Subsingleton S := by
        constructor
        intro x y
        rcases hf x with ⟨a, rfl⟩
        rcases hf y with ⟨b, rfl⟩
        exact congrArg f (Subsingleton.elim a b)
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | inr hR =>
      let : Nontrivial R := hR
      rcases hf e with ⟨a0, ha0⟩
      let p : Polynomial R := Polynomial.X ^ 2 - Polynomial.X
      have hpmonic : p.Monic := by
        dsimp [p]
        exact idempotentPolynomial_monic
      have ha0_quotient :
          IsIdempotentElem
            (Ideal.Quotient.mk (RingHom.ker f) a0) := by
        rw [IsIdempotentElem]
        rw [← map_mul, Ideal.Quotient.eq]
        rw [RingHom.mem_ker]
        simp [ha0, he.eq]
      have hroot : p.eval a0 ∈ RingHom.ker f := by
        simpa [p] using
          idempotentPolynomial_eval_mem_of_quotient_idempotent
            (I := RingHom.ker f) a0 ha0_quotient
      have hsimple :
          IsUnit
            (Ideal.Quotient.mk (RingHom.ker f) (p.derivative.eval a0)) := by
        simpa [p] using
          idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
            (I := RingHom.ker f) a0 ha0_quotient
      rcases HenselianRing.is_henselian p hpmonic a0 hroot hsimple with
        ⟨a, haroot, hacongr⟩
      refine ⟨a, ?_, ?_⟩
      · change a * a = a
        exact sub_eq_zero.mp (by simpa [p, pow_two] using haroot)
      · have hsub : f (a - a0) = 0 := RingHom.mem_ker.mp hacongr
        rw [map_sub, ha0, sub_eq_zero] at hsub
        exact hsub

/-- Chosen-representative form of idempotent lifting for Henselian pairs. -/
theorem exists_idempotent_lift_of_henselianRing_mk
    {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]
    (a0 : R) (ha0 : IsIdempotentElem (Ideal.Quotient.mk I a0)) :
    ∃ e : R,
      IsIdempotentElem e ∧
        Ideal.Quotient.mk I e = Ideal.Quotient.mk I a0 ∧
        e - a0 ∈ I := by
  cases subsingleton_or_nontrivial R with
  | inl hR =>
      have ha0zero : a0 = 0 := Subsingleton.elim _ _
      refine ⟨0, ?_, ?_, ?_⟩
      · rw [IsIdempotentElem]
        simp
      · simp [ha0zero]
      · simp [ha0zero]
  | inr hR =>
      let : Nontrivial R := hR
      let p : Polynomial R := Polynomial.X ^ 2 - Polynomial.X
      have hpmonic : p.Monic := by
        dsimp [p]
        exact idempotentPolynomial_monic
      have hroot : p.eval a0 ∈ I := by
        simpa [p] using
          idempotentPolynomial_eval_mem_of_quotient_idempotent
            (I := I) a0 ha0
      have hsimple :
          IsUnit
            (Ideal.Quotient.mk I (p.derivative.eval a0)) := by
        simpa [p] using
          idempotentPolynomial_derivative_eval_isUnit_of_quotient_idempotent
            (I := I) a0 ha0
      rcases HenselianRing.is_henselian p hpmonic a0 hroot hsimple with
        ⟨e, heroot, hecongr⟩
      refine ⟨e, ?_, ?_, hecongr⟩
      · change e * e = e
        exact sub_eq_zero.mp (by simpa [p, pow_two] using heroot)
      · rw [Ideal.Quotient.eq]
        exact hecongr

/-- Quotient form of idempotent lifting for Henselian pairs: every idempotent
modulo the Henselian ideal has an idempotent representative. -/
theorem exists_idempotent_lift_of_henselianRing
    {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]
    (e : R ⧸ I) (he : IsIdempotentElem e) :
    ∃ e' : R, IsIdempotentElem e' ∧ Ideal.Quotient.mk I e' = e := by
  rcases Ideal.Quotient.mk_surjective e with ⟨a0, rfl⟩
  rcases exists_idempotent_lift_of_henselianRing_mk
      (I := I) a0 he with
    ⟨e', he', hqe', _⟩
  exact ⟨e', he', hqe'⟩

/-- A Henselian discretely valued field. -/
structure HenselianDVF (K : Type u) [Field K] extends DVF.{u, v} K where
  /-- The valuation ring is Henselian along its maximal ideal. -/
  [instHenselian : HenselianRing toDVF.valuationSubring toDVF.maximalIdeal]

attribute [instance] HenselianDVF.instHenselian

namespace HenselianDVF

variable {K : Type u} [Field K]

/-- Introduces the abbreviation `valuationSubring`. -/
abbrev valuationSubring (F : HenselianDVF.{u, v} K) : Type u :=
  F.toDVF.valuationSubring

/-- Introduces the abbreviation `maximalIdeal`. -/
abbrev maximalIdeal (F : HenselianDVF.{u, v} K) : Ideal F.valuationSubring :=
  F.toDVF.maximalIdeal

/-- Introduces the abbreviation `residueField`. -/
abbrev residueField (F : HenselianDVF.{u, v} K) : Type u :=
  F.toDVF.residueField

/-- Introduces the abbreviation `residueMap`. -/
abbrev residueMap (F : HenselianDVF.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  F.toDVF.residueMap

/-- Every residue-field polynomial admits a coefficientwise lift to the
valuation ring. -/
theorem exists_polynomial_lift_residue (F : HenselianDVF.{u, v} K)
    (fbar : Polynomial F.residueField) :
    ∃ f : Polynomial F.valuationSubring, f.map F.residueMap = fbar := by
  classical
  choose c hc using fun n : ℕ => F.toDVF.residue_surjective (fbar.coeff n)
  let f : Polynomial F.valuationSubring :=
    fbar.support.sum fun n => Polynomial.monomial n (c n)
  refine ⟨f, ?_⟩
  ext n
  by_cases hn : n ∈ fbar.support
  · simp [f, Polynomial.coeff_map]
    rw [Finset.sum_eq_single n]
    · simp [hc]
    · intro b hb hbn
      simp [Polynomial.coeff_monomial, hbn]
    · intro hnot
      exact False.elim (hnot hn)
  · have hcoeff : fbar.coeff n = 0 := by
      simpa [Polynomial.mem_support_iff] using hn
    simp [f, Polynomial.coeff_map, hcoeff]
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hbn : n ≠ b := by
      intro h
      exact hn (by simpa [h] using hb)
    simp [Polynomial.coeff_monomial, hbn.symm]

/-- The valuation subring of the henselian model is a discrete valuation ring. -/
theorem valuationSubring_isDiscreteValuationRing (F : HenselianDVF.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring :=
  F.toDVF.valuationSubring_isDiscreteValuationRing

/-- The valuation subring of the henselian discrete valuation field is henselian. -/
theorem henselianRing (F : HenselianDVF.{u, v} K) :
    HenselianRing F.valuationSubring F.maximalIdeal := by
  change HenselianRing F.toDVF.valuationSubring F.toDVF.maximalIdeal
  infer_instance

/-- The maximal ideal of a Henselian DVF valuation ring is nonzero. -/
theorem maximalIdeal_ne_bot (F : HenselianDVF.{u, v} K) :
    F.maximalIdeal ≠ ⊥ :=
  F.toDVF.maximalIdeal_ne_bot

/-- Hensel's lemma in the simple-root form used by mathlib. -/
theorem exists_lift_root_simple (F : HenselianDVF.{u, v} K)
    (f : Polynomial F.valuationSubring) (hf : f.Monic) (a0 : F.valuationSubring)
    (hroot : f.eval a0 ∈ F.maximalIdeal)
    (hsimple : IsUnit (Ideal.Quotient.mk F.maximalIdeal (f.derivative.eval a0))) :
    ∃ a : F.valuationSubring, f.IsRoot a ∧ a - a0 ∈ F.maximalIdeal :=
  HenselianRing.is_henselian f hf a0 hroot hsimple

end HenselianDVF

end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.ValuationTransport
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace ValuationTheory

/-!
# Valuation transport along field equivalences

This file records the source facts needed to transport complete-DVF data from
a finite subextension to its image inside a common ambient field.  The
transport is by comapping the valuation along a field equivalence; no
valuation-comparison hypothesis is added.
-/

noncomputable section

universe u v w

namespace DiscreteValuationField
namespace Valuation

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable {Γ : Type v} [LinearOrderedCommGroupWithZero Γ]

/-- Pulling a valuation back along a field equivalence does not change its
value group. -/
theorem valueGroup_comap_ringEquiv
    (v : _root_.Valuation K Γ) (e : L ≃+* K) :
    MonoidWithZeroHom.valueGroup
        (.ofClass (v.comap (e : L →+* K))) =
      MonoidWithZeroHom.valueGroup (.ofClass v) := by
  ext γ
  constructor
  · intro hγ
    have hval :
        (γ : Γ) ∈ Set.range (v.comap (e : L →+* K)) \ {0} := by
      have himage :
          (γ : Γ) ∈ Units.val '' MonoidWithZeroHom.valueGroup
            (.ofClass (v.comap (e : L →+* K))) :=
        ⟨γ, hγ, rfl⟩
      rw [MonoidWithZeroHom.valueGroup_eq_range] at himage
      simpa only [MonoidWithZeroHom.coe_ofClass] using himage
    rcases hval with ⟨hrange, hne⟩
    rcases hrange with ⟨x, hx⟩
    have hval' : (γ : Γ) ∈ Set.range v \ {0} := by
      exact ⟨⟨e x, by simpa using hx⟩, hne⟩
    have himage :
        (γ : Γ) ∈
          Units.val '' MonoidWithZeroHom.valueGroup (.ofClass v) := by
      rw [MonoidWithZeroHom.valueGroup_eq_range]
      simpa only [MonoidWithZeroHom.coe_ofClass] using hval'
    rcases himage with ⟨δ, hδ, hδγ⟩
    have hδ_eq : δ = γ := Units.ext hδγ
    simpa [hδ_eq] using hδ
  · intro hγ
    have hval : (γ : Γ) ∈ Set.range v \ {0} := by
      have himage :
          (γ : Γ) ∈
            Units.val '' MonoidWithZeroHom.valueGroup (.ofClass v) :=
        ⟨γ, hγ, rfl⟩
      rw [MonoidWithZeroHom.valueGroup_eq_range] at himage
      simpa only [MonoidWithZeroHom.coe_ofClass] using himage
    rcases hval with ⟨hrange, hne⟩
    rcases hrange with ⟨x, hx⟩
    have hval' :
        (γ : Γ) ∈ Set.range (v.comap (e : L →+* K)) \ {0} := by
      exact ⟨⟨e.symm x, by simpa using hx⟩, hne⟩
    have himage :
        (γ : Γ) ∈
          Units.val '' MonoidWithZeroHom.valueGroup
            (.ofClass (v.comap (e : L →+* K))) := by
      rw [MonoidWithZeroHom.valueGroup_eq_range]
      simpa only [MonoidWithZeroHom.coe_ofClass] using hval'
    rcases himage with ⟨δ, hδ, hδγ⟩
    have hδ_eq : δ = γ := Units.ext hδγ
    simpa [hδ_eq] using hδ

/-- Rank-one discreteness is preserved by pulling a valuation back along a
field equivalence. -/
instance isRankOneDiscrete_comap_ringEquiv
    (v : _root_.Valuation K Γ) [v.IsRankOneDiscrete] (e : L ≃+* K) :
    (v.comap (e : L →+* K)).IsRankOneDiscrete where
  exists_generator_lt_one' := by
    rcases _root_.Valuation.IsRankOneDiscrete.exists_generator_lt_one v with
      ⟨γ, hγ, hlt⟩
    refine ⟨γ, ?_, hlt⟩
    change Subgroup.zpowers γ =
      MonoidWithZeroHom.valueGroup (.ofClass (v.comap (e : L →+* K)))
    rw [valueGroup_comap_ringEquiv (v := v) e]
    exact hγ

/-- The valuation ring of a comapped valuation is the source valuation ring,
transported through the field equivalence. -/
noncomputable def valuationSubringRingEquivOfComap
    (v : _root_.Valuation K Γ) (e : L ≃+* K) :
    (v.comap (e : L →+* K)).valuationSubring ≃+* v.valuationSubring where
  toFun x := ⟨e (x : L), x.2⟩
  invFun y := ⟨e.symm (y : K), by
    change v (e (e.symm (y : K))) ≤ 1
    rw [e.apply_symm_apply]
    exact y.2⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp
  map_mul' x y := by
    ext
    simp
  map_add' x y := by
    ext
    simp

/-- The valuation-subring equivalence induced by a comap acts through the ambient ring map. -/
@[simp] theorem valuationSubringRingEquivOfComap_apply
    (v : _root_.Valuation K Γ) (e : L ≃+* K)
    (x : (v.comap (e : L →+* K)).valuationSubring) :
    ((valuationSubringRingEquivOfComap v e x : v.valuationSubring) : K) =
      e (x : L) :=
  rfl

/-- The valuation-ring equivalence attached to a comap carries maximal-ideal
membership exactly. -/
theorem valuationSubringRingEquivOfComap_mem_maximalIdeal_iff
    (v : _root_.Valuation K Γ) (e : L ≃+* K)
    (x : (v.comap (e : L →+* K)).valuationSubring) :
    valuationSubringRingEquivOfComap v e x ∈
        IsLocalRing.maximalIdeal v.valuationSubring ↔
      x ∈ IsLocalRing.maximalIdeal
        (v.comap (e : L →+* K)).valuationSubring := by
  rw [_root_.Valuation.mem_maximalIdeal_iff,
    _root_.Valuation.mem_maximalIdeal_iff]
  rfl

/-- Map form of maximal-ideal preservation for the valuation-ring equivalence
attached to a comap. -/
@[simp] theorem maximalIdeal_map_valuationSubringRingEquivOfComap
    (v : _root_.Valuation K Γ) (e : L ≃+* K) :
    (IsLocalRing.maximalIdeal
        (v.comap (e : L →+* K)).valuationSubring).map
        (valuationSubringRingEquivOfComap v e :
          (v.comap (e : L →+* K)).valuationSubring →+*
            v.valuationSubring) =
      IsLocalRing.maximalIdeal v.valuationSubring := by
  let r := valuationSubringRingEquivOfComap v e
  ext y
  rw [Ideal.mem_map_iff_of_surjective
    (r : (v.comap (e : L →+* K)).valuationSubring →+*
      v.valuationSubring) r.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact
      (valuationSubringRingEquivOfComap_mem_maximalIdeal_iff v e x).2 hx
  · intro hy
    refine ⟨r.symm y, ?_, by simp [r]⟩
    exact
      (valuationSubringRingEquivOfComap_mem_maximalIdeal_iff v e
        (r.symm y)).1 (by simpa [r] using hy)

/-- Comap form of maximal-ideal preservation for the valuation-ring
equivalence attached to a comap. -/
@[simp] theorem maximalIdeal_comap_valuationSubringRingEquivOfComap
    (v : _root_.Valuation K Γ) (e : L ≃+* K) :
    (IsLocalRing.maximalIdeal v.valuationSubring).comap
        (valuationSubringRingEquivOfComap v e :
          (v.comap (e : L →+* K)).valuationSubring →+*
            v.valuationSubring) =
      IsLocalRing.maximalIdeal
        (v.comap (e : L →+* K)).valuationSubring := by
  ext x
  exact valuationSubringRingEquivOfComap_mem_maximalIdeal_iff v e x

end Valuation
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.RealLowerGroups
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Real lower ramification groups

This file gives the intrinsic definitions and the elementary structural
facts in the real lower-ramification definition and the lower-ramification base-change law.  It uses
discretely valued fields, not complete discretely valued fields.  The unique
extension hypothesis is stated for `DVF` itself and is used to derive (rather
than assume) preservation of the chosen valuation ring by the Galois group.

The real index is implemented canonically by the maximal-ideal filtration:
the condition at `s` is membership in `m ^ ceil(s + 1)`.  The exponent is
truncated at zero, so the definition extends harmlessly to every real number
and is the full Galois group for `s <= -1`.
-/

noncomputable section

open scoped Pointwise

universe u v w x y

namespace RamificationTheory.DiscreteValuationField

open ValuationTheory.DiscreteValuationField

namespace DVF

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

/-- Unique extension of a valuation, at the general DVF level.

This is the direct noncomplete analogue of the existing predicates on
`HenselianDVF` and `CompleteDVF`: every valuation of `L` extending the chosen
base valuation is equivalent to the chosen target valuation. -/
def HasUniqueValuationExtension (base : DVF.{u, v} K)
    (target : DVF.{w, x} L) : Prop :=
  ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') [base.valuation.HasExtension v'],
      target.valuation.IsEquiv v'

/-- Pulling the target valuation back along a `K`-automorphism again gives an
extension of the base valuation. -/
theorem algEquiv_comap_valuation_hasExtension
    {base : DVF.{u, v} K} {target : DVF.{w, x} L}
    [base.valuation.HasExtension target.valuation]
    (σ : L ≃ₐ[K] L) :
    base.valuation.HasExtension (target.valuation.comap (σ : L →+* L)) where
  val_isEquiv_comap := by
    rw [_root_.Valuation.isEquiv_iff_val_le_one]
    intro a
    simpa [_root_.Valuation.comap, σ.commutes a] using
      (_root_.Valuation.HasExtension.val_map_le_one_iff
        (vR := base.valuation) (vA := target.valuation) a).symm

/-- Unique extension makes every `K`-automorphism preserve membership in the
chosen target valuation ring. -/
theorem mem_valuationSubring_algEquiv_iff_of_hasUniqueValuationExtension
    {base : DVF.{u, v} K} {target : DVF.{w, x} L}
    [base.valuation.HasExtension target.valuation]
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x} base target)
    (σ : L ≃ₐ[K] L) (z : L) :
    z ∈ target.valuation.valuationSubring ↔
      σ z ∈ target.valuation.valuationSubring := by
  let vσ := target.valuation.comap (σ : L →+* L)
  let : base.valuation.HasExtension vσ :=
    algEquiv_comap_valuation_hasExtension
      (base := base) (target := target) σ
  have hsub :
      target.valuation.valuationSubring = vσ.valuationSubring :=
    (_root_.Valuation.isEquiv_iff_valuationSubring target.valuation vσ).1
      (huniq vσ)
  change z ∈ target.valuation.valuationSubring ↔ z ∈ vσ.valuationSubring
  rw [hsub]

end DVF
end RamificationTheory.DiscreteValuationField

namespace RamificationTheory.HilbertRamification
namespace Higher

open RamificationTheory.DiscreteValuationField.DVF

open RamificationTheory.DiscreteValuationField

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {base : ValuationTheory.DiscreteValuationField.DVF.{u, v} K}
variable {target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L}
variable [base.valuation.HasExtension target.valuation]

/-- The integral exponent corresponding to a real lower ramification index.

For `s >= -1` this is `ceil (s + 1)`.  The use of `Int.toNat` also makes it
zero for `s <= -1`, which gives the expected constant extension below the
natural indexing range. -/
def realRamificationExponent (s : ℝ) : ℕ :=
  (Int.ceil (s + 1)).toNat

/-- States the theorem `realRamificationExponent_mono`. -/
theorem realRamificationExponent_mono :
    Monotone realRamificationExponent := by
  intro s t hst
  apply Int.toNat_le_toNat
  apply Int.ceil_mono
  linarith

/-- States the theorem `realRamificationExponent_neg_one`. -/
@[simp] theorem realRamificationExponent_neg_one :
    realRamificationExponent (-1) = 0 := by
  simp [realRamificationExponent]

/-- States the theorem `realRamificationExponent_eq_zero_of_le_neg_one`. -/
theorem realRamificationExponent_eq_zero_of_le_neg_one
    {s : ℝ} (hs : s ≤ -1) :
    realRamificationExponent s = 0 := by
  rw [realRamificationExponent, Int.toNat_eq_zero]
  have hs' : s + 1 ≤ 0 := by linarith
  exact Int.ceil_le.mpr (by simpa using hs')

/-- States the theorem `realRamificationExponent_nat`. -/
@[simp] theorem realRamificationExponent_nat (n : ℕ) :
    realRamificationExponent (n : ℝ) = n + 1 := by
  simp [realRamificationExponent]

/-- The maximal-ideal power representing the real lower index `s`. -/
def realRamificationIdeal (target : ValuationTheory.DiscreteValuationField.DVF.{w, x} L)
    (s : ℝ) : Ideal target.valuationSubring :=
  target.maximalIdeal ^ realRamificationExponent s

/-- States the theorem `realRamificationIdeal_antitone`. -/
theorem realRamificationIdeal_antitone {s t : ℝ} (hst : s ≤ t) :
    realRamificationIdeal target t ≤ realRamificationIdeal target s := by
  exact Ideal.pow_le_pow_right (realRamificationExponent_mono hst)

/-- States the theorem `realRamificationIdeal_neg_one`. -/
@[simp] theorem realRamificationIdeal_neg_one :
    realRamificationIdeal target (-1) = ⊤ := by
  simp [realRamificationIdeal]

/-- States the theorem `realRamificationIdeal_nat`. -/
@[simp] theorem realRamificationIdeal_nat (n : ℕ) :
    realRamificationIdeal target (n : ℝ) = target.maximalIdeal ^ (n + 1) := by
  simp [realRamificationIdeal]

/-- States the theorem `realRamificationIdeal_eq_top_of_le_neg_one`. -/
theorem realRamificationIdeal_eq_top_of_le_neg_one
    {s : ℝ} (hs : s ≤ -1) :
    realRamificationIdeal target s = ⊤ := by
  simp [realRamificationIdeal,
    realRamificationExponent_eq_zero_of_le_neg_one hs]

/-- The automorphism induced on the target valuation ring by uniqueness of the
valuation extension. -/
def valuationSubringAutOfUniqueExtension
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (σ : Gal(L/K)) :
    target.valuationSubring ≃+* target.valuationSubring where
  toFun a :=
    ⟨σ (a : L),
      (mem_valuationSubring_algEquiv_iff_of_hasUniqueValuationExtension
          (base := base) (target := target) huniq σ (a : L)).1 a.property⟩
  invFun a :=
    ⟨σ⁻¹ (a : L),
      (mem_valuationSubring_algEquiv_iff_of_hasUniqueValuationExtension
          (base := base) (target := target) huniq σ⁻¹ (a : L)).1 a.property⟩
  left_inv a := by
    ext
    simp
  right_inv a := by
    ext
    simp
  map_mul' a b := by
    ext
    simp
  map_add' a b := by
    ext
    simp

/-- States the theorem `valuationSubringAutOfUniqueExtension_apply_coe`. -/
@[simp] theorem valuationSubringAutOfUniqueExtension_apply_coe
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (σ : Gal(L/K)) (a : target.valuationSubring) :
    ((valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq σ a :
        target.valuationSubring) : L) = σ (a : L) :=
  rfl

/-- States the theorem `valuationSubringAutOfUniqueExtension_one_apply`. -/
@[simp] theorem valuationSubringAutOfUniqueExtension_one_apply
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (a : target.valuationSubring) :
    valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq 1 a = a := by
  ext
  simp

/-- States the theorem `valuationSubringAutOfUniqueExtension_mul_apply`. -/
@[simp] theorem valuationSubringAutOfUniqueExtension_mul_apply
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (σ τ : Gal(L/K)) (a : target.valuationSubring) :
    valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq (σ * τ) a =
      valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ
        (valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq τ a) := by
  ext
  rfl

/-- States the theorem `valuationSubringAutOfUniqueExtension_apply_inv_apply`. -/
@[simp] theorem valuationSubringAutOfUniqueExtension_apply_inv_apply
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (σ : Gal(L/K)) (a : target.valuationSubring) :
    valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq σ
      (valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ⁻¹ a) = a := by
  ext
  simp

/-- A uniquely extended valuation-ring automorphism preserves the maximal
ideal. -/
theorem valuationSubringAutOfUniqueExtension_mem_maximalIdeal_iff
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (σ : Gal(L/K)) (a : target.valuationSubring) :
    valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a ∈ target.maximalIdeal ↔
      a ∈ target.maximalIdeal := by
  let e := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq σ
  change e a ∈ target.maximalIdeal ↔ a ∈ target.maximalIdeal
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hea ha
    exact hea (by simpa using ha.map (e : target.valuationSubring →* target.valuationSubring))
  · intro ha hea
    exact ha (by simpa using hea.map (e.symm : target.valuationSubring →* target.valuationSubring))

/-- A uniquely extended valuation-ring automorphism preserves every power of
the maximal ideal. -/
theorem valuationSubringAutOfUniqueExtension_mem_maximalIdeal_pow_iff
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (σ : Gal(L/K)) (n : ℕ) (a : target.valuationSubring) :
    valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a ∈ target.maximalIdeal ^ n ↔
      a ∈ target.maximalIdeal ^ n := by
  let e := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq σ
  have hm :
      Ideal.map (e : target.valuationSubring →+* target.valuationSubring)
          target.maximalIdeal = target.maximalIdeal := by
    ext a
    rw [Ideal.mem_map_iff_of_surjective
      (e : target.valuationSubring →+* target.valuationSubring) e.surjective]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact
        (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_iff
          (base := base) (target := target) huniq σ b).2 hb
    · intro ha
      refine ⟨e.symm a, ?_, by simp [e]⟩
      exact
        (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_iff
          (base := base) (target := target) huniq σ (e.symm a)).1
          (by simpa [e] using ha)
  have hmap :
      Ideal.map (e : target.valuationSubring →+* target.valuationSubring)
          (target.maximalIdeal ^ n) = target.maximalIdeal ^ n := by
    rw [Ideal.map_pow, hm]
  constructor
  · intro ha
    rw [← hmap] at ha
    rcases (Ideal.mem_map_iff_of_surjective
      (e : target.valuationSubring →+* target.valuationSubring) e.surjective).1 ha with
      ⟨b, hb, hba⟩
    have : b = a := e.injective hba
    simpa [this] using hb
  · intro ha
    rw [← hmap]
    exact Ideal.mem_map_of_mem
      (e : target.valuationSubring →+* target.valuationSubring) ha

/-- States the theorem `valuationSubringAutOfUniqueExtension_mem_realRamificationIdeal_iff`. -/
theorem valuationSubringAutOfUniqueExtension_mem_realRamificationIdeal_iff
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (σ : Gal(L/K)) (s : ℝ) (a : target.valuationSubring) :
    valuationSubringAutOfUniqueExtension
        (base := base) (target := target) huniq σ a ∈
          realRamificationIdeal target s ↔
      a ∈ realRamificationIdeal target s := by
  exact valuationSubringAutOfUniqueExtension_mem_maximalIdeal_pow_iff
    (base := base) (target := target) huniq σ
      (realRamificationExponent s) a

/-- The real lower-ramification definition: the real-index lower ramification
group.  On the natural range `s >= -1`, membership is exactly the condition that
all integral displacements have normalized additive value at least `s + 1`,
expressed intrinsically as membership in `m ^ ceil(s + 1)`. -/
def lowerRamificationGroup
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (s : ℝ) : Subgroup Gal(L/K) where
  carrier :=
    {σ | ∀ a : target.valuationSubring,
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq σ a - a ∈
        realRamificationIdeal target s}
  one_mem' := by
    intro a
    simp
  mul_mem' := by
    intro σ τ hσ hτ a
    have hτa :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq τ a - a ∈
          realRamificationIdeal target s :=
      hτ a
    have hmapτa :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq τ a - a) ∈
          realRamificationIdeal target s :=
      (valuationSubringAutOfUniqueExtension_mem_realRamificationIdeal_iff
        (base := base) (target := target) huniq σ s _).2 hτa
    have hσa :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a - a ∈
          realRamificationIdeal target s :=
      hσ a
    have hdecomp :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq (σ * τ) a - a =
          valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ
              (valuationSubringAutOfUniqueExtension
                (base := base) (target := target) huniq τ a - a) +
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq σ a - a) := by
      rw [valuationSubringAutOfUniqueExtension_mul_apply, map_sub]
      ring
    rw [hdecomp]
    exact Ideal.add_mem _ hmapτa hσa
  inv_mem' := by
    intro σ hσ a
    let b := valuationSubringAutOfUniqueExtension
      (base := base) (target := target) huniq σ⁻¹ a
    have hb :
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ b - b ∈
          realRamificationIdeal target s :=
      hσ b
    have hab : a - b ∈ realRamificationIdeal target s := by
      simpa [b] using hb
    have hba : b - a ∈ realRamificationIdeal target s := by
      simpa [sub_eq_add_neg, add_comm] using
        (realRamificationIdeal target s).neg_mem hab
    simpa [b] using hba

/-- States the theorem `mem_lowerRamificationGroup_iff`. -/
@[simp] theorem mem_lowerRamificationGroup_iff
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (s : ℝ) (σ : Gal(L/K)) :
    σ ∈ lowerRamificationGroup
        (base := base) (target := target) huniq s ↔
      ∀ a : target.valuationSubring,
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a - a ∈
          realRamificationIdeal target s :=
  Iff.rfl

/-- At an integral index, the real definition is exactly the usual
`m^(n+1)` displacement condition. -/
theorem mem_lowerRamificationGroup_nat_iff
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (n : ℕ) (σ : Gal(L/K)) :
    σ ∈ lowerRamificationGroup
        (base := base) (target := target) huniq (n : ℝ) ↔
      ∀ a : target.valuationSubring,
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ a - a ∈
          target.maximalIdeal ^ (n + 1) := by
  simp only [mem_lowerRamificationGroup_iff, realRamificationIdeal_nat]

/-- The real lower-ramification definition: the lower groups are decreasing in their real index. -/
theorem lowerRamificationGroup_antitone
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    Antitone (lowerRamificationGroup
      (base := base) (target := target) huniq) := by
  intro s t hst σ hσ a
  exact realRamificationIdeal_antitone (target := target) hst (hσ a)

/-- The real lower-ramification definition: every real lower ramification group is normal. -/
theorem lowerRamificationGroup_normal
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (s : ℝ) :
    (lowerRamificationGroup
      (base := base) (target := target) huniq s).Normal := by
  refine Subgroup.Normal.mk ?_
  intro σ hσ τ a
  let b := valuationSubringAutOfUniqueExtension
    (base := base) (target := target) huniq τ⁻¹ a
  have hb :
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq σ b - b ∈
        realRamificationIdeal target s :=
    hσ b
  have hmap :
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq τ
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ b - b) ∈
        realRamificationIdeal target s :=
    (valuationSubringAutOfUniqueExtension_mem_realRamificationIdeal_iff
      (base := base) (target := target) huniq τ s _).2 hb
  have hrewrite :
      valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq (τ * σ * τ⁻¹) a - a =
        valuationSubringAutOfUniqueExtension
          (base := base) (target := target) huniq τ
          (valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq σ b - b) := by
    simp [b, map_sub]
  rwa [hrewrite]

/-- Provides the instance `instNormal`. -/
instance lowerRamificationGroup.instNormal
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (s : ℝ) :
    (lowerRamificationGroup
      (base := base) (target := target) huniq s).Normal :=
  lowerRamificationGroup_normal
    (base := base) (target := target) huniq s

/-- The real lower-ramification definition: `G_{-1}` is the full Galois group. -/
@[simp] theorem lowerRamificationGroup_neg_one
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target) :
    lowerRamificationGroup
      (base := base) (target := target) huniq (-1) = ⊤ := by
  ext σ
  simp [mem_lowerRamificationGroup_iff]

/-- The all-real extension is constant at the full Galois group below the
distinguished endpoint `-1`. -/
theorem lowerRamificationGroup_eq_top_of_le_neg_one
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    {s : ℝ} (hs : s ≤ -1) :
    lowerRamificationGroup
      (base := base) (target := target) huniq s = ⊤ := by
  ext σ
  simp [mem_lowerRamificationGroup_iff,
    realRamificationIdeal_eq_top_of_le_neg_one (target := target) hs]

/-- Restriction of scalars from `Gal(L/M)` to `Gal(L/K)`. -/
def galRestrictScalarsToIntermediate (M : IntermediateField K L) :
    Gal(L/M) →* Gal(L/K) where
  toFun σ := AlgEquiv.restrictScalars K σ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- States the theorem `galRestrictScalarsToIntermediate_apply`. -/
@[simp] theorem galRestrictScalarsToIntermediate_apply
    (M : IntermediateField K L) (σ : Gal(L/M)) :
    galRestrictScalarsToIntermediate M σ = AlgEquiv.restrictScalars K σ :=
  rfl

/-- States the theorem `galRestrictScalarsToIntermediate_injective`. -/
theorem galRestrictScalarsToIntermediate_injective
    (M : IntermediateField K L) :
    Function.Injective (galRestrictScalarsToIntermediate M) :=
  AlgEquiv.restrictScalars_injective K

/-- The range of restriction of scalars is precisely the subgroup fixing the
intermediate field. -/
theorem galRestrictScalarsToIntermediate_range
    (M : IntermediateField K L) :
    (galRestrictScalarsToIntermediate M).range = M.fixingSubgroup := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    simpa using τ.commutes ⟨z, hz⟩
  · intro hσ
    let τ : Gal(L/M) := IntermediateField.fixingSubgroupEquiv M ⟨σ, hσ⟩
    refine ⟨τ, ?_⟩
    ext z
    rfl

/-- The lower ramification group for `L/M`, using the same normalized top
valuation as for `L/K`.  This is the real lower-ramification definition with only the automorphism
group changed. -/
def lowerRamificationGroupOverIntermediate
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (M : IntermediateField K L) (s : ℝ) : Subgroup Gal(L/M) :=
  (lowerRamificationGroup
    (base := base) (target := target) huniq s).comap
      (galRestrictScalarsToIntermediate M)

/-- States the theorem `mem_lowerRamificationGroupOverIntermediate_iff`. -/
@[simp] theorem mem_lowerRamificationGroupOverIntermediate_iff
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (M : IntermediateField K L) (s : ℝ) (σ : Gal(L/M)) :
    σ ∈ lowerRamificationGroupOverIntermediate
        (base := base) (target := target) huniq M s ↔
      ∀ a : target.valuationSubring,
        valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq
            (galRestrictScalarsToIntermediate M σ) a - a ∈
          realRamificationIdeal target s :=
  Iff.rfl

/-- The lower-ramification base-change law: changing only the base field
intersects the lower ramification group with `Gal(L/M)`.  The left side is
transported into `Gal(L/K)` by restriction of scalars, so the statement is a
literal subgroup equality. -/
theorem lowerRamificationGroupOverIntermediate_map_eq_inf
    (huniq : HasUniqueValuationExtension.{u, v, w, x, x}
      base target)
    (M : IntermediateField K L) (s : ℝ) :
    Subgroup.map (galRestrictScalarsToIntermediate M)
        (lowerRamificationGroupOverIntermediate
          (base := base) (target := target) huniq M s) =
      lowerRamificationGroup
          (base := base) (target := target) huniq s ⊓ M.fixingSubgroup := by
  ext σ
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hrange :
        galRestrictScalarsToIntermediate M τ ∈
          (galRestrictScalarsToIntermediate M).range :=
      ⟨τ, rfl⟩
    rw [galRestrictScalarsToIntermediate_range] at hrange
    exact ⟨hτ, hrange⟩
  · intro hσ
    have hrange : σ ∈ (galRestrictScalarsToIntermediate M).range := by
      rw [galRestrictScalarsToIntermediate_range]
      exact hσ.2
    rcases hrange with ⟨τ, rfl⟩
    exact ⟨τ, hσ.1, rfl⟩

end Higher
end RamificationTheory.HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianValuationExtension
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace ValuationTheory

/-!
# Valuation-extension API for Henselian discretely valued fields

This file keeps the valuation-extension uniqueness interface separate from the
lightweight Henselian-DVF core.  The core file is used by Hensel lifting and
does not need to import mathlib's full `Valuation.HasExtension` API.
-/

noncomputable section

universe u v w x y

namespace DiscreteValuationField
namespace HenselianDVF

variable {K : Type u} [Field K]
variable {L : Type w} [Field L] [Algebra K L]

/-- A Henselian-DVF uniqueness predicate for extensions of the base valuation.
This is the non-complete analogue of the complete-DVF predicate used by
`ValuedExtension.HasUniqueValuationExtension`. -/
def HasUniqueValuationExtension (base : HenselianDVF.{u, v} K)
    (target : HenselianDVF.{w, x} L) : Prop :=
  ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
      target.toDVF.valuation.IsEquiv v'

omit [Algebra K L] in
/-- A Henselian-DVF valuation is equivalent to another valuation as soon as
their valuation subrings are equal. -/
theorem valuation_isEquiv_of_valuationSubring_eq
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma')
    (hsub : target.toDVF.valuation.valuationSubring = v'.valuationSubring) :
    target.toDVF.valuation.IsEquiv v' :=
  (_root_.Valuation.isEquiv_iff_valuationSubring target.toDVF.valuation v').2 hsub

omit [Algebra K L] in
/-- Equivalent valuations have the same valuation subring. -/
theorem valuationSubring_eq_of_valuation_isEquiv
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    {v' : _root_.Valuation L Gamma'}
    (h : target.toDVF.valuation.IsEquiv v') :
    target.toDVF.valuation.valuationSubring = v'.valuationSubring :=
  (_root_.Valuation.isEquiv_iff_valuationSubring target.toDVF.valuation v').1 h

omit [Algebra K L] in
/-- Valuation equivalence is exactly equality of valuation subrings. -/
theorem valuation_isEquiv_iff_valuationSubring_eq
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') :
    target.toDVF.valuation.IsEquiv v' ↔
      target.toDVF.valuation.valuationSubring = v'.valuationSubring :=
  _root_.Valuation.isEquiv_iff_valuationSubring target.toDVF.valuation v'

omit [Algebra K L] in
/-- Equality of valuation subrings is exactly pointwise equality of membership
in those subrings. -/
theorem valuationSubring_eq_iff_mem_valuationSubring
    (_base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') :
    target.toDVF.valuation.valuationSubring = v'.valuationSubring ↔
      ∀ z : L, z ∈ target.toDVF.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  constructor
  · intro h z
    rw [h]
  · intro h
    exact SetLike.ext (fun z => h z)

omit [Algebra K L] in
/-- Valuation equivalence can be checked by pointwise equality of membership
in valuation subrings. -/
theorem valuation_isEquiv_iff_mem_valuationSubring
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') :
    target.toDVF.valuation.IsEquiv v' ↔
      ∀ z : L, z ∈ target.toDVF.valuation.valuationSubring ↔
        z ∈ v'.valuationSubring := by
  rw [valuation_isEquiv_iff_valuationSubring_eq base target v',
    valuationSubring_eq_iff_mem_valuationSubring base target v']

/-- Equality of valuation subrings for all extensions proves Henselian-DVF
uniqueness up to mathlib's valuation equivalence. -/
theorem hasUniqueValuationExtension_of_forall_valuationSubring_eq
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    (h :
      ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
        (v' : _root_.Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
          target.toDVF.valuation.valuationSubring = v'.valuationSubring) :
    HasUniqueValuationExtension.{u, v, w, x, y} base target := by
  intro Gamma' _ v' _
  exact valuation_isEquiv_of_valuationSubring_eq base target v' (@h Gamma' _ v' _)

/-- Henselian-DVF unique extension implies valuation-subring equality for every
extension valuation. -/
theorem valuationSubring_eq_of_hasUniqueValuationExtension
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L)
    (huniq : HasUniqueValuationExtension.{u, v, w, x, y} base target)
    {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
    (v' : _root_.Valuation L Gamma') [base.toDVF.valuation.HasExtension v'] :
    target.toDVF.valuation.valuationSubring = v'.valuationSubring :=
  valuationSubring_eq_of_valuation_isEquiv base target (@huniq Gamma' _ v' _)

/-- Henselian-DVF unique extension is equivalent to equality of the chosen
target valuation subring with every extension valuation subring. -/
theorem hasUniqueValuationExtension_iff_forall_valuationSubring_eq
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L) :
    HasUniqueValuationExtension.{u, v, w, x, y} base target ↔
      ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
        (v' : _root_.Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
          target.toDVF.valuation.valuationSubring = v'.valuationSubring := by
  constructor
  · intro huniq Gamma' _ v' _
    exact valuationSubring_eq_of_hasUniqueValuationExtension base target huniq v'
  · intro h
    exact hasUniqueValuationExtension_of_forall_valuationSubring_eq base target h

/-- Henselian-DVF unique extension can be checked pointwise on membership in
valuation subrings. -/
theorem hasUniqueValuationExtension_iff_forall_mem_valuationSubring
    (base : HenselianDVF.{u, v} K) (target : HenselianDVF.{w, x} L) :
    HasUniqueValuationExtension.{u, v, w, x, y} base target ↔
      ∀ {Gamma' : Type y} [LinearOrderedCommGroupWithZero Gamma']
        (v' : _root_.Valuation L Gamma') [base.toDVF.valuation.HasExtension v'],
          ∀ z : L, z ∈ target.toDVF.valuation.valuationSubring ↔
            z ∈ v'.valuationSubring := by
  constructor
  · intro huniq Gamma' _ v' _ z
    rw [valuationSubring_eq_of_hasUniqueValuationExtension base target huniq v']
  · intro h
    rw [hasUniqueValuationExtension_iff_forall_valuationSubring_eq]
    intro Gamma' _ v' _
    exact (valuationSubring_eq_iff_mem_valuationSubring base target v').2
      (@h Gamma' _ v' _)

end HenselianDVF
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.AdicPower
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace ValuationTheory

/-!
# Adic completeness and positive powers of an ideal

This file contains small generic source lemmas used to pass from completeness
for a positive power `I ^ n` back to completeness for `I`.
-/

noncomputable section

namespace DiscreteValuationField

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Adic completeness is preserved by a linear equivalence of modules over the
same base ring and with respect to the same ideal. -/
theorem isAdicComplete_of_linearEquiv
    (I : Ideal R) (e : M ≃ₗ[R] N) [IsAdicComplete I M] :
    IsAdicComplete I N := by
  refine AdicCompletion.of_bijective_iff.mp ?_
  constructor
  · intro x y hxy
    have hpre :
        e.symm x = e.symm y := by
      apply (AdicCompletion.of_bijective I M).1
      apply (AdicCompletion.congr I e).injective
      simpa [AdicCompletion.congr_apply, AdicCompletion.map_of] using hxy
    exact e.symm.injective hpre
  · intro y
    obtain ⟨m, hm⟩ :=
      (AdicCompletion.of_bijective I M).2
        ((AdicCompletion.congr I e).symm y)
    refine ⟨e m, ?_⟩
    calc
      AdicCompletion.of I N (e m) =
          AdicCompletion.congr I e (AdicCompletion.of I M m) := by
        simp [AdicCompletion.congr_apply, AdicCompletion.map_of]
      _ = AdicCompletion.congr I e
          ((AdicCompletion.congr I e).symm y) := by
        rw [hm]
      _ = y := (AdicCompletion.congr I e).apply_symm_apply y

/-- Membership in a power of the extended ideal is the same as membership in
the corresponding base-adic submodule after restricting scalars. -/
theorem mem_map_algebraMap_pow_iff_mem_pow_smul_top
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    (n : ℕ) {x : S} :
    x ∈ (I.map (algebraMap R S)) ^ n ↔
      x ∈ I ^ n • (⊤ : Submodule R S) := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow]
  rfl

/-- The same scalar-restriction comparison as a submodule-membership statement. -/
theorem mem_map_algebraMap_pow_smul_top_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    (n : ℕ) {x : S} :
    x ∈ ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S S) ↔
      x ∈ I ^ n • (⊤ : Submodule R S) := by
  simpa only [smul_eq_mul, Ideal.mul_top] using
    (mem_map_algebraMap_pow_iff_mem_pow_smul_top
      (R := R) (S := S) I n (x := x))

/-- Congruence modulo powers of an extended ideal is unchanged after
restricting scalars to the base ring. -/
theorem smodEq_map_algebraMap_pow_smul_top_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R)
    {x y : S} (n : ℕ) :
    x ≡ y [SMOD ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S S)] ↔
      x ≡ y [SMOD (I ^ n • ⊤ : Submodule R S)] := by
  rw [SModEq.sub_mem, SModEq.sub_mem]
  exact mem_map_algebraMap_pow_smul_top_iff (I := I) n

/-- Restricting scalars along an algebra map does not change precompleteness
for the ideal generated by the base ideal. -/
theorem isPrecomplete_map_algebraMap_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R) :
    IsPrecomplete (I.map (algebraMap R S)) S ↔ IsPrecomplete I S := by
  constructor
  · intro h
    refine ⟨fun f hf => ?_⟩
    have hfS :
        ∀ {m n : ℕ}, m ≤ n →
          f m ≡ f n
            [SMOD ((I.map (algebraMap R S)) ^ m • ⊤ : Submodule S S)] := by
      intro m n hmn
      exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) m).mpr (hf hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h hfS
    refine ⟨L, fun n => ?_⟩
    exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) n).mp (hL n)
  · intro h
    refine ⟨fun f hf => ?_⟩
    have hfR :
        ∀ {m n : ℕ}, m ≤ n →
          f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R S)] := by
      intro m n hmn
      exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) m).mp (hf hmn)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec h hfR
    refine ⟨L, fun n => ?_⟩
    exact (smodEq_map_algebraMap_pow_smul_top_iff (I := I) n).mpr (hL n)

/-- Restricting scalars along an algebra map does not change adic
completeness for the ideal generated by the base ideal. -/
theorem isAdicComplete_map_algebraMap_iff
    {S : Type*} [CommRing S] [Algebra R S] (I : Ideal R) :
    IsAdicComplete (I.map (algebraMap R S)) S ↔ IsAdicComplete I S := by
  constructor
  · intro h
    exact
      { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mp h.toIsHausdorff
        toIsPrecomplete := (isPrecomplete_map_algebraMap_iff
          (R := R) (S := S) I).mp h.toIsPrecomplete }
  · intro h
    exact
      { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr h.toIsHausdorff
        toIsPrecomplete := (isPrecomplete_map_algebraMap_iff
          (R := R) (S := S) I).mpr h.toIsPrecomplete }

/-- Adic completeness is preserved by transporting the ring and ideal across a
ring equivalence. -/
theorem isAdicComplete_map_ringEquiv
    {S : Type*} [CommRing S] (I : Ideal R) (e : R ≃+* S)
    [IsAdicComplete I R] :
    IsAdicComplete (I.map (e : R →+* S)) S := by
  let : Algebra R S := (e : R →+* S).toAlgebra
  let lin : R ≃ₗ[R] S :=
    { toFun := e
      invFun := e.symm
      left_inv := fun x => e.symm_apply_apply x
      right_inv := fun x => e.apply_symm_apply x
      map_add' := fun x y => e.map_add x y
      map_smul' := fun a x => by
        change e (a * x) = e a * e x
        exact e.map_mul a x }
  have hS : IsAdicComplete I S :=
    isAdicComplete_of_linearEquiv (I := I) lin
  simpa only [RingHom.algebraMap_toAlgebra] using
    (isAdicComplete_map_algebraMap_iff (R := R) (S := S) I).2 hS

/-- If a module is Hausdorff for an ideal, then it is Hausdorff for every
positive power of that ideal. -/
theorem isHausdorff_pow_of_isHausdorff
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsHausdorff I M] :
    IsHausdorff (I ^ n) M := by
  refine ⟨fun x hx => IsHausdorff.haus
    (inferInstance : IsHausdorff I M) x ?_⟩
  intro k
  have hle : k ≤ n * k := by
    simpa using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hn)
  apply SModEq.mono (Submodule.pow_smul_top_le I M hle)
  simpa [pow_mul] using hx k

/-- If a module is precomplete for an ideal, then it is precomplete for every
positive power of that ideal. -/
theorem isPrecomplete_pow_of_isPrecomplete
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsPrecomplete I M] :
    IsPrecomplete (I ^ n) M := by
  refine ⟨fun f hf => ?_⟩
  have hfI :
      ∀ {m k : ℕ}, m ≤ k →
        f m ≡ f k [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    intro m k hmk
    have hle : m ≤ n * m := by
      simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
    apply SModEq.mono (Submodule.pow_smul_top_le I M hle)
    simpa [pow_mul] using hf hmk
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (I := I) (M := M)
      (inferInstance : IsPrecomplete I M) hfI
  refine ⟨L, fun m => ?_⟩
  have hmle : m ≤ n * m := by
    simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
  have hstep :
      f m ≡ f (n * m)
        [SMOD ((I ^ n) ^ m • ⊤ : Submodule R M)] :=
    hf hmle
  have hlimit :
      f (n * m) ≡ L
        [SMOD ((I ^ n) ^ m • ⊤ : Submodule R M)] := by
    simpa [pow_mul] using hL (n * m)
  exact hstep.trans hlimit

/-- If a module is complete for an ideal, then it is complete for every
positive power of that ideal. -/
theorem isAdicComplete_pow_of_isAdicComplete
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsAdicComplete I M] :
    IsAdicComplete (I ^ n) M where
  toIsHausdorff := isHausdorff_pow_of_isHausdorff (M := M) I hn
  toIsPrecomplete := isPrecomplete_pow_of_isPrecomplete (M := M) I hn

/-- If a module is Hausdorff for a positive power of an ideal, then it is
Hausdorff for the ideal itself. -/
theorem isHausdorff_of_isHausdorff_pow
    (I : Ideal R) {n : ℕ} (_hn : 0 < n)
    [IsHausdorff (I ^ n) M] :
    IsHausdorff I M := by
  refine ⟨fun x hx => IsHausdorff.haus
    (inferInstance : IsHausdorff (I ^ n) M) x ?_⟩
  intro k
  simpa [pow_mul] using hx (n * k)

/-- If a module is precomplete for a positive power of an ideal, then it is
precomplete for the ideal itself. -/
theorem isPrecomplete_of_isPrecomplete_pow
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsPrecomplete (I ^ n) M] :
    IsPrecomplete I M := by
  refine ⟨fun f hf => ?_⟩
  have hsub :
      ∀ {a b : ℕ}, a ≤ b →
        f (n * a) ≡ f (n * b)
          [SMOD ((I ^ n) ^ a • ⊤ : Submodule R M)] := by
    intro a b hab
    have hle : n * a ≤ n * b := Nat.mul_le_mul_left n hab
    simpa [pow_mul] using hf hle
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (I := I ^ n) (M := M)
      (inferInstance : IsPrecomplete (I ^ n) M)
      (f := fun k => f (n * k)) hsub
  refine ⟨L, fun m => ?_⟩
  have hm : m ≤ n * m := by
    simpa using Nat.mul_le_mul_right m (Nat.succ_le_of_lt hn)
  have hfm : f m ≡ f (n * m)
      [SMOD (I ^ m • ⊤ : Submodule R M)] :=
    hf hm
  have htail : f (n * m) ≡ L
      [SMOD (I ^ m • ⊤ : Submodule R M)] := by
    apply SModEq.mono (Submodule.pow_smul_top_le I M hm)
    simpa [pow_mul] using hL m
  exact hfm.trans htail

/-- If a module is complete for a positive power of an ideal, then it is
complete for the ideal itself. -/
theorem isAdicComplete_of_isAdicComplete_pow
    (I : Ideal R) {n : ℕ} (hn : 0 < n)
    [IsAdicComplete (I ^ n) M] :
    IsAdicComplete I M where
  toIsHausdorff := isHausdorff_of_isHausdorff_pow (M := M) I hn
  toIsPrecomplete := isPrecomplete_of_isPrecomplete_pow (M := M) I hn

/-- Adic completeness is unchanged when two ideals define cofinal power
filtrations.  The hypotheses `I ≤ J` and `J ^ n ≤ I`, with `n > 0`,
are the asymmetric form convenient for finite integral extensions: the
extended base ideal lies in the maximal ideal upstairs, while a positive
power of that maximal ideal lies back in the extended ideal. -/
theorem isAdicComplete_of_le_of_pow_le
    (I J : Ideal R) {n : ℕ} (hn : 0 < n)
    (hIJ : I ≤ J) (hJI : J ^ n ≤ I)
    [IsAdicComplete I M] :
    IsAdicComplete J M := by
  have hpow : ∀ k : ℕ, J ^ (n * k) • (⊤ : Submodule R M) ≤
      I ^ k • (⊤ : Submodule R M) := by
    intro k
    simpa only [pow_mul] using
      Submodule.smul_mono (Ideal.pow_right_mono hJI k) le_rfl
  refine
    { toIsHausdorff := ?_
      toIsPrecomplete := ?_ }
  · refine ⟨fun x hx ↦ IsHausdorff.haus
      (inferInstance : IsHausdorff I M) x (fun k ↦ ?_)⟩
    exact SModEq.mono (hpow k) (hx (n * k))
  · refine ⟨fun f hf ↦ ?_⟩
    have hsubsequence :
        ∀ {a b : ℕ}, a ≤ b →
          f (n * a) ≡ f (n * b)
            [SMOD (I ^ a • ⊤ : Submodule R M)] := by
      intro a b hab
      exact SModEq.mono (hpow a) (hf (Nat.mul_le_mul_left n hab))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec
      (inferInstance : IsPrecomplete I M) hsubsequence
    refine ⟨L, fun k ↦ ?_⟩
    have hk : k ≤ n * k := by
      simpa [Nat.mul_comm] using
        Nat.mul_le_mul_right k (Nat.succ_le_of_lt hn)
    have htail : f (n * k) ≡ L
        [SMOD (J ^ k • ⊤ : Submodule R M)] :=
      SModEq.mono
        (Submodule.smul_mono (Ideal.pow_right_mono hIJ k) le_rfl)
        (hL k)
    exact (hf hk).trans htail

end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.Complete
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace ValuationTheory

/-!
# Complete discretely valued fields
-/

noncomputable section

universe u v w

namespace DiscreteValuationField

namespace Valuation

variable {K : Type u} [Field K]
variable {Gamma : Type v} [LinearOrderedCommGroupWithZero Gamma]

/-- A complete discrete valuation. -/
class IsCompleteDiscrete (val : _root_.Valuation K Gamma) : Prop where
  /-- A complete discrete valuation has discrete rank one. -/
  [isRankOneDiscrete : val.IsRankOneDiscrete]
  /-- The valuation ring is complete for its maximal-ideal adic topology. -/
  isAdicComplete :
    IsAdicComplete (IsLocalRing.maximalIdeal val.valuationSubring) val.valuationSubring

attribute [instance] IsCompleteDiscrete.isRankOneDiscrete

/-- Completeness of the valued field implies adic completeness of its valuation subring. -/
theorem isAdicComplete (val : _root_.Valuation K Gamma) [IsCompleteDiscrete val] :
    IsAdicComplete (IsLocalRing.maximalIdeal val.valuationSubring) val.valuationSubring :=
  IsCompleteDiscrete.isAdicComplete (val := val)

/-- Pulling a complete discrete valuation back along a field equivalence
preserves both rank-one discreteness and adic completeness. -/
instance isCompleteDiscrete_comap_ringEquiv
    {L : Type w} [Field L]
    (val : _root_.Valuation K Gamma) [IsCompleteDiscrete val] (e : L ≃+* K) :
    IsCompleteDiscrete (val.comap (e : L →+* K)) where
  isRankOneDiscrete := isRankOneDiscrete_comap_ringEquiv val e
  isAdicComplete := by
    let r := valuationSubringRingEquivOfComap val e
    have hmap :
        (IsLocalRing.maximalIdeal val.valuationSubring).map
            (r.symm : val.valuationSubring →+*
              (val.comap (e : L →+* K)).valuationSubring) =
          IsLocalRing.maximalIdeal
            (val.comap (e : L →+* K)).valuationSubring := by
      calc
        (IsLocalRing.maximalIdeal val.valuationSubring).map
            (r.symm : val.valuationSubring →+*
              (val.comap (e : L →+* K)).valuationSubring) =
            (IsLocalRing.maximalIdeal val.valuationSubring).comap
              (r : (val.comap (e : L →+* K)).valuationSubring →+*
                val.valuationSubring) := Ideal.map_symm r
        _ = IsLocalRing.maximalIdeal
              (val.comap (e : L →+* K)).valuationSubring :=
          maximalIdeal_comap_valuationSubringRingEquivOfComap val e
    let : IsAdicComplete
        (IsLocalRing.maximalIdeal val.valuationSubring) val.valuationSubring :=
      isAdicComplete val
    simpa [hmap] using
      (isAdicComplete_map_ringEquiv
        (I := IsLocalRing.maximalIdeal val.valuationSubring) r.symm)

/-- The valuation subring of a complete discrete valuation field is henselian. -/
theorem henselianRing (val : _root_.Valuation K Gamma) [IsCompleteDiscrete val] :
    HenselianRing val.valuationSubring (IsLocalRing.maximalIdeal val.valuationSubring) := by
  let : IsAdicComplete (IsLocalRing.maximalIdeal val.valuationSubring)
      val.valuationSubring := isAdicComplete val
  infer_instance

/-- In a rank-one discrete valuation ring, membership in the `n`-th power of
the maximal ideal is the same as the corresponding valuation bound against a
chosen uniformizer power. -/
theorem mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
    (val : _root_.Valuation K Gamma) [val.IsRankOneDiscrete]
    {pi x : val.valuationSubring}
    (hpi : val.IsUniformizer (pi : K)) (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal val.valuationSubring ^ n ↔
      val (x : K) ≤ val ((pi ^ n : val.valuationSubring) : K) := by
  rw [hpi.is_generator, Ideal.span_singleton_pow]
  simpa [Ideal.mem_span_singleton] using
    (_root_.Valuation.Integers.dvd_iff_le
      (_root_.Valuation.valuationSubring.integers (v := val))
      (x := pi ^ n) (y := x))

end Valuation

/-- A field with a chosen complete rank-one discrete valuation. -/
structure CompleteDVF (K : Type u) [Field K] where
  /-- The ordered multiplicative value group. -/
  ValueGroup : Type v
  /-- The ordered commutative group-with-zero structure on the value group. -/
  [instValueGroup : LinearOrderedCommGroupWithZero ValueGroup]
  /-- The chosen valuation on the field. -/
  valuation : _root_.Valuation K ValueGroup
  /-- The chosen valuation is complete and discretely rank one. -/
  [instCompleteDiscrete : Valuation.IsCompleteDiscrete valuation]

attribute [instance] CompleteDVF.instValueGroup CompleteDVF.instCompleteDiscrete

namespace CompleteDVF

variable {K : Type u} [Field K]

/-- A complete DVF is Henselian.  This is the canonical forgetful projection:
all weaker DVF data are obtained through this object. -/
abbrev toHenselianDVF (F : CompleteDVF.{u, v} K) : HenselianDVF.{u, v} K where
  toDVF :=
    { ValueGroup := F.ValueGroup
      valuation := F.valuation }
  instHenselian := by
    change HenselianRing F.valuation.valuationSubring
      (IsLocalRing.maximalIdeal F.valuation.valuationSubring)
    exact Valuation.henselianRing F.valuation

/-- The underlying DVF, obtained along the canonical
`CompleteDVF -> HenselianDVF -> DVF` path. -/
abbrev toDVF (F : CompleteDVF.{u, v} K) : DVF.{u, v} K :=
  F.toHenselianDVF.toDVF

/-- Introduces the abbreviation `valuationSubring`. -/
abbrev valuationSubring (F : CompleteDVF.{u, v} K) : Type u :=
  F.toHenselianDVF.valuationSubring

/-- Introduces the abbreviation `maximalIdeal`. -/
abbrev maximalIdeal (F : CompleteDVF.{u, v} K) : Ideal F.valuationSubring :=
  F.toHenselianDVF.maximalIdeal

/-- Introduces the abbreviation `residueField`. -/
abbrev residueField (F : CompleteDVF.{u, v} K) : Type u :=
  F.toHenselianDVF.residueField

/-- Introduces the abbreviation `residueMap`. -/
abbrev residueMap (F : CompleteDVF.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  F.toHenselianDVF.residueMap

/-- The valuation subring in the complete model is a discrete valuation ring. -/
theorem valuationSubring_isDiscreteValuationRing (F : CompleteDVF.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring :=
  F.toDVF.valuationSubring_isDiscreteValuationRing

/-- The complete DVR model is complete for its maximal-ideal-adic topology. -/
theorem isAdicComplete (F : CompleteDVF.{u, v} K) :
    IsAdicComplete F.maximalIdeal F.valuationSubring := by
  change IsAdicComplete
    (IsLocalRing.maximalIdeal F.valuation.valuationSubring)
    F.valuation.valuationSubring
  exact Valuation.isAdicComplete F.valuation

/-- The complete DVR valuation ring carries its canonical adic-completeness instance. -/
instance instIsAdicComplete (F : CompleteDVF.{u, v} K) :
    IsAdicComplete F.maximalIdeal F.valuationSubring :=
  F.isAdicComplete

/-- Adic completeness makes the complete DVR valuation ring henselian. -/
theorem henselianRing (F : CompleteDVF.{u, v} K) :
    HenselianRing F.valuationSubring F.maximalIdeal :=
  F.toHenselianDVF.henselianRing

/-- Membership in the valuation subring is characterized by nonnegative valuation. -/
theorem mem_valuationSubring_iff (F : CompleteDVF.{u, v} K) (x : K) :
    x ∈ F.valuation.valuationSubring ↔ F.valuation x <= 1 :=
  F.toDVF.mem_valuationSubring_iff x

/-- Membership in the maximal ideal is characterized by strictly positive valuation. -/
theorem mem_maximalIdeal_iff (F : CompleteDVF.{u, v} K)
    (x : F.valuationSubring) :
    x ∈ F.maximalIdeal ↔ F.valuation (x : K) < 1 :=
  F.toDVF.mem_maximalIdeal_iff x

/-- An integral element has zero residue exactly when it lies in the maximal ideal. -/
theorem residue_eq_zero_iff (F : CompleteDVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x = 0 ↔ x ∈ F.maximalIdeal :=
  IsLocalRing.residue_eq_zero_iff x

/-- An integral element has nonzero residue exactly when it is a unit. -/
theorem residue_ne_zero_iff_isUnit (F : CompleteDVF.{u, v} K)
    (x : F.valuationSubring) :
    F.residueMap x ≠ 0 ↔ IsUnit x :=
  IsLocalRing.residue_ne_zero_iff_isUnit x

/-- Every residue-field element has a representative in the valuation ring. -/
theorem residue_surjective (F : CompleteDVF.{u, v} K) :
    Function.Surjective F.residueMap :=
  IsLocalRing.residue_surjective

/-- A complete discrete valuation field admits a uniformizer. -/
theorem exists_uniformizer (F : CompleteDVF.{u, v} K) :
    Exists (fun pi : F.valuationSubring => F.valuation.IsUniformizer (pi : K)) :=
  F.toDVF.exists_uniformizer

/-- Every chosen uniformizer lies in the maximal ideal. -/
theorem uniformizer_mem_maximalIdeal (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∈ F.maximalIdeal :=
  F.toDVF.uniformizer_mem_maximalIdeal hpi

/-- The maximal ideal is the principal ideal generated by a uniformizer. -/
theorem maximalIdeal_eq_span_uniformizer (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    F.maximalIdeal = Ideal.span ({pi} : Set F.valuationSubring) :=
  F.toDVF.maximalIdeal_eq_span_uniformizer hpi

/-- Powers of the maximal ideal are generated by powers of any chosen
uniformizer. -/
theorem maximalIdeal_pow_eq_span_uniformizer_pow (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    F.maximalIdeal ^ n = Ideal.span ({pi ^ n} : Set F.valuationSubring) :=
  F.toDVF.maximalIdeal_pow_eq_span_uniformizer_pow hpi n

/-- Membership in a power of the maximal ideal is divisibility by the
corresponding power of a uniformizer. -/
theorem mem_maximalIdeal_pow_iff_uniformizer_pow_dvd (F : CompleteDVF.{u, v} K)
    {pi x : F.valuationSubring}
    (hpi : F.valuation.IsUniformizer (pi : K)) (n : ℕ) :
    x ∈ F.maximalIdeal ^ n ↔ pi ^ n ∣ x :=
  F.toDVF.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd hpi n

/-- A uniformizer belongs to the maximal ideal but not to its square. -/
theorem uniformizer_not_mem_maximalIdeal_sq (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K)) :
    pi ∉ F.maximalIdeal ^ 2 :=
  F.toDVF.uniformizer_not_mem_maximalIdeal_sq hpi

/-- Every nonzero ideal in the valuation ring of a complete DVF is a power of
the maximal ideal. -/
theorem nonzero_ideal_eq_maximalIdeal_pow (F : CompleteDVF.{u, v} K)
    (I : Ideal F.valuationSubring) (hI : I ≠ ⊥) :
    ∃ n : ℕ, I = F.maximalIdeal ^ n :=
  F.toDVF.nonzero_ideal_eq_maximalIdeal_pow I hI

/-- In a complete DVF, the principal filtration generated by any nonzero
element of the maximal ideal is complete.  The source is that every nonzero
ideal in a DVR is a positive power of the maximal ideal. -/
theorem principalAdicComplete_of_ne_zero_mem_maximalIdeal
    (F : CompleteDVF.{u, v} K) {π : F.valuationSubring}
    (hπ_ne : π ≠ 0) (hπ_mem : π ∈ F.maximalIdeal) :
    IsAdicComplete (Ideal.span ({π} : Set F.valuationSubring))
      F.valuationSubring := by
  have hspan_ne :
      Ideal.span ({π} : Set F.valuationSubring) ≠ ⊥ := by
    intro hspan
    have hπ_bot : π ∈ (⊥ : Ideal F.valuationSubring) := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self π
    exact hπ_ne (by simpa using hπ_bot)
  rcases F.nonzero_ideal_eq_maximalIdeal_pow
      (Ideal.span ({π} : Set F.valuationSubring)) hspan_ne with
    ⟨n, hn⟩
  have hspan_le :
      Ideal.span ({π} : Set F.valuationSubring) ≤ F.maximalIdeal := by
    rw [Ideal.span_le]
    intro x hx
    have hxπ : x = π := by simpa using hx
    simpa [hxπ] using hπ_mem
  have hn_ne_zero : n ≠ 0 := by
    intro hn_zero
    have htop_le : (⊤ : Ideal F.valuationSubring) ≤ F.maximalIdeal := by
      simpa [hn, hn_zero] using hspan_le
    have hone : (1 : F.valuationSubring) ∈ F.maximalIdeal :=
      htop_le trivial
    exact
      (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime.one_notMem
        hone
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne_zero
  have hmax_complete : IsAdicComplete F.maximalIdeal F.valuationSubring :=
    F.isAdicComplete
  let : IsAdicComplete F.maximalIdeal F.valuationSubring := hmax_complete
  have hpow :
      IsAdicComplete (F.maximalIdeal ^ n) F.valuationSubring :=
    isAdicComplete_pow_of_isAdicComplete
      (M := F.valuationSubring) F.maximalIdeal hn_pos
  simpa [hn] using hpow

/-- Principal precompleteness generated from complete-DVF completeness. -/
theorem principalPrecomplete_of_ne_zero_mem_maximalIdeal
    (F : CompleteDVF.{u, v} K) {π : F.valuationSubring}
    (hπ_ne : π ≠ 0) (hπ_mem : π ∈ F.maximalIdeal) :
    IsPrecomplete (Ideal.span ({π} : Set F.valuationSubring))
      F.valuationSubring :=
  (F.principalAdicComplete_of_ne_zero_mem_maximalIdeal
    hπ_ne hπ_mem).toIsPrecomplete

/-- Principal separatedness generated from complete-DVF completeness. -/
theorem principalHausdorff_of_ne_zero_mem_maximalIdeal
    (F : CompleteDVF.{u, v} K) {π : F.valuationSubring}
    (hπ_ne : π ≠ 0) (hπ_mem : π ∈ F.maximalIdeal) :
    IsHausdorff (Ideal.span ({π} : Set F.valuationSubring))
      F.valuationSubring :=
  (F.principalAdicComplete_of_ne_zero_mem_maximalIdeal
    hπ_ne hπ_mem).toIsHausdorff

/-- The maximal ideal of a complete DVF valuation ring is nonzero. -/
theorem maximalIdeal_ne_bot (F : CompleteDVF.{u, v} K) :
    F.maximalIdeal ≠ ⊥ := by
  rcases F.exists_uniformizer with ⟨pi, hpi⟩
  intro hbot
  have hmem : pi ∈ (⊥ : Ideal F.valuationSubring) := by
    rw [← hbot]
    exact F.uniformizer_mem_maximalIdeal hpi
  have hzero_sub : pi = 0 := by
    simpa using hmem
  apply hpi.ne_zero
  exact Subtype.ext_iff.mp hzero_sub

/-- No power of a uniformizer lies one step deeper in the maximal-ideal
filtration. -/
theorem uniformizer_pow_not_mem_maximalIdeal_pow_succ
    (F : CompleteDVF.{u, v} K)
    {pi : F.valuationSubring} (hpi : F.valuation.IsUniformizer (pi : K))
    (n : ℕ) :
    pi ^ n ∉ F.maximalIdeal ^ (n + 1) :=
  F.toDVF.uniformizer_pow_not_mem_maximalIdeal_pow_succ hpi n

/-- The maximal-ideal topology on the valuation ring of a complete DVF is
separated.  This is the uniqueness half needed by unit-level completion
arguments. -/
theorem eq_zero_of_mem_maximalIdeal_pow_all
    (F : CompleteDVF.{u, v} K) {x : F.valuationSubring}
    (hx : ∀ n : ℕ, x ∈ F.maximalIdeal ^ n) :
    x = 0 := by
  by_contra hx_ne
  have hspan_ne : Ideal.span ({x} : Set F.valuationSubring) ≠ ⊥ := by
    intro hspan
    have hx_bot : x ∈ (⊥ : Ideal F.valuationSubring) := by
      rw [← hspan]
      exact Ideal.mem_span_singleton_self x
    exact hx_ne (by simpa using hx_bot)
  rcases F.nonzero_ideal_eq_maximalIdeal_pow
      (Ideal.span ({x} : Set F.valuationSubring)) hspan_ne with
    ⟨n, hspan_eq⟩
  rcases F.exists_uniformizer with ⟨pi, hpi⟩
  have hspan_le : Ideal.span ({x} : Set F.valuationSubring) ≤
      F.maximalIdeal ^ (n + 1) := by
    rw [Ideal.span_le]
    intro y hy
    have hyx : y = x := by simpa using hy
    simpa [hyx] using hx (n + 1)
  have hle : F.maximalIdeal ^ n ≤ F.maximalIdeal ^ (n + 1) := by
    simpa [hspan_eq] using hspan_le
  have hpow_mem : pi ^ n ∈ F.maximalIdeal ^ n := by
    rw [F.maximalIdeal_pow_eq_span_uniformizer_pow hpi n]
    exact Ideal.mem_span_singleton_self (pi ^ n)
  exact F.uniformizer_pow_not_mem_maximalIdeal_pow_succ hpi n (hle hpow_mem)

/-- Valuation-ring units are separated by all finite maximal-ideal quotient
coordinates. -/
theorem unit_eq_of_idealQuotient_eq_all
    (F : CompleteDVF.{u, v} K) {u₁ u₂ : F.valuationSubringˣ}
    (h :
      ∀ n : ℕ,
        Ideal.Quotient.mk (F.maximalIdeal ^ n) (u₁ : F.valuationSubring) =
          Ideal.Quotient.mk (F.maximalIdeal ^ n) (u₂ : F.valuationSubring)) :
    u₁ = u₂ := by
  apply Units.ext
  have hsub :
      ∀ n : ℕ,
        (u₁ : F.valuationSubring) - (u₂ : F.valuationSubring) ∈
          F.maximalIdeal ^ n := by
    intro n
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := F.maximalIdeal ^ n)
        (x := (u₁ : F.valuationSubring))
        (y := (u₂ : F.valuationSubring))).1 (h n)
  exact sub_eq_zero.mp (F.eq_zero_of_mem_maximalIdeal_pow_all hsub)

end CompleteDVF
end DiscreteValuationField

end

end ValuationTheory

end
