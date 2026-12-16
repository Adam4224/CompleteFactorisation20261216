-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0013
public import DZ436.P0027
public import DZ436.P0189
public import DZ436.P0184
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import DZ436.P0193
public import DZ436.P0214

@[expose] public section

-- Begin source: ClassFieldTheory.RamificationTheory.RamificationIndexComparison
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Comparing exponential and canonical ramification indices

This module compares the exponential-valuation presentation of ramification
with the canonical complete-DVF presentation.  The comparison is independent
of any cyclotomic or Kronecker--Weber hypotheses.
-/

noncomputable section

universe u v w x

namespace RamificationTheory

open ValuationTheory.DiscreteValuationField
open AlgebraicNumberTheory.Valuations

private theorem map_maximalIdeal_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    Ideal.map e (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal S := by
  ext y
  rw [Ideal.mem_map_of_equiv e y]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hy
    apply hx
    rw [← e.symm_apply_apply x]
    exact hy.map (e.symm : S →+* R)
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    intro hx
    apply hy
    rw [← e.apply_symm_apply y]
    exact hx.map (e : R →+* S)

private theorem ramificationIdx_eq_of_map_eq
    {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S]
    [Algebra R S] [Algebra R' S]
    (p : Ideal R) (q : Ideal R') (P : Ideal S)
    (h : Ideal.map (algebraMap R S) p =
      Ideal.map (algebraMap R' S) q) :
    Ideal.ramificationIdx' p P = Ideal.ramificationIdx' q P := by
  unfold Ideal.ramificationIdx'
  rw [h]

/--
The ramification index computed from exponential value groups agrees with the
canonical ramification index of a finite complete-DVF extension when the two
presentations use the same valuation subrings.

This comparison only needs the valued-extension data and the equality of the
underlying valuation rings; it is independent of tameness, Henselianity, and
residue-field separability.
-/
theorem exponentialRamificationIndex_eq_ramificationIndex_of_valuationSubrings_eq
    {K : Type u} {L : Type w} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
    {base : CompleteDVF.{u, v} K} {target : CompleteDVF.{w, x} L}
    [base.valuation.HasExtension target.valuation]
    (vK : LubinTate.Valuations.ExponentialValuation K)
    (vL : LubinTate.Valuations.ExponentialValuation L)
    (hExt : ∀ a : K, vL (algebraMap K L a) = vK a)
    (hV : LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vK =
      base.valuation.valuationSubring)
    (hW : LubinTate.Valuations.exponentialValuationSubringAsValuationSubring vL =
      target.valuation.valuationSubring) :
    exponentialRamificationIndex vK vL =
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF := by
  have hVSub : LubinTate.Valuations.exponentialValuationSubring vK =
      base.valuation.valuationSubring.toSubring :=
    congrArg ValuationSubring.toSubring hV
  have hWSub : LubinTate.Valuations.exponentialValuationSubring vL =
      target.valuation.valuationSubring.toSubring :=
    congrArg ValuationSubring.toSubring hW
  let : IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring vK) := by
    rw [hVSub]
    exact base.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing (LubinTate.Valuations.exponentialValuationSubring vL) := by
    rw [hWSub]
    exact target.valuationSubring_isDiscreteValuationRing
  have hvdisc : LubinTate.Valuations.DiscreteExponentialValuation vK :=
    discreteExponentialValuation_of_isDiscreteValuationRing vK
  rw [exponentialRamificationIndex_eq_ideal_ramificationIdx vK vL hExt hvdisc]
  let V := LubinTate.Valuations.exponentialValuationSubring vK
  let W := LubinTate.Valuations.exponentialValuationSubring vL
  let B := base.valuationSubring
  let T := target.valuationSubring
  let iValuationExtension := exponentialValuationRingMap vK vL hExt
  let iCan : B →+* T := algebraMap B T
  let eV : V ≃+* B := RingEquiv.subringCongr hVSub
  let eW : W ≃+* T := RingEquiv.subringCongr hWSub
  let g : V →+* T := iCan.comp eV.toRingHom
  let : Algebra V W := iValuationExtension.toAlgebra
  let : Algebra V T := g.toAlgebra
  let eWAlg : W ≃ₐ[V] T :=
    AlgEquiv.ofRingEquiv (f := eW) (by
      intro a
      apply Subtype.ext
      rfl)
  have htransport :=
    Ideal.ramificationIdx'_map_eq
      (IsLocalRing.maximalIdeal V) (IsLocalRing.maximalIdeal W) eWAlg
  change Ideal.ramificationIdx' (IsLocalRing.maximalIdeal V)
        (Ideal.map eW (IsLocalRing.maximalIdeal W)) =
      Ideal.ramificationIdx' (IsLocalRing.maximalIdeal V)
        (IsLocalRing.maximalIdeal W) at htransport
  have hMaxW : Ideal.map eW (IsLocalRing.maximalIdeal W) =
      target.maximalIdeal :=
    map_maximalIdeal_ringEquiv eW
  rw [hMaxW] at htransport
  have hMaxV : Ideal.map eV (IsLocalRing.maximalIdeal V) =
      base.maximalIdeal :=
    map_maximalIdeal_ringEquiv eV
  have hMap : Ideal.map g (IsLocalRing.maximalIdeal V) =
      Ideal.map iCan base.maximalIdeal := by
    calc
      Ideal.map g (IsLocalRing.maximalIdeal V) =
          Ideal.map (iCan.comp eV.toRingHom)
            (IsLocalRing.maximalIdeal V) := rfl
      _ = Ideal.map iCan
            (Ideal.map eV (IsLocalRing.maximalIdeal V)) := by
            exact (Ideal.map_map eV.toRingHom iCan).symm
      _ = Ideal.map iCan base.maximalIdeal := by rw [hMaxV]
  calc
    Ideal.ramificationIdx' (IsLocalRing.maximalIdeal V)
        (IsLocalRing.maximalIdeal W) =
        Ideal.ramificationIdx' (IsLocalRing.maximalIdeal V)
          target.maximalIdeal := htransport.symm
    _ = Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal :=
      ramificationIdx_eq_of_map_eq
        (IsLocalRing.maximalIdeal V) base.maximalIdeal target.maximalIdeal hMap
    _ = ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF := rfl

end RamificationTheory

end

end

-- Begin source: ClassFieldTheory.RamificationTheory.HilbertRamification.PadicCyclotomicInertiaBound
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Canonical p-adic inertia bounds

This file identifies the inertia cardinality of the canonical valuation on a
finite Galois extension of `ℚ_p` with the intrinsic value-group ramification
index, then applies the prime-power cyclotomic ramification bound.
-/

noncomputable section

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

attribute [local instance] Ideal.Quotient.field

/-- For a finite Galois extension of `ℚ_p`, the inertia group of the
canonical norm-formula valuation has cardinality equal to the intrinsic ramification index. -/
theorem natCard_padicCanonicalInertia_eq_exponentialRamificationIndex
    (p : ℕ) [Fact p.Prime]
    (E : Type) [Field E] [Algebra ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E] :
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p]
          (absoluteValueValuationSubring
            (padicFiniteExtensionAbsoluteValue p E)
            (padicFiniteExtensionAbsoluteValue_nonarchimedean p E))) =
      exponentialRamificationIndex
        (padicFieldExponentialValuation p)
        (padicFiniteExtensionExponentialValuation p E) := by
  let base := LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  obtain ⟨target, hExt, hTarget, _hFundamental⟩ :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := ℚ_[p]) (L := E) base
  let : base.valuation.HasExtension target.valuation := hExt
  let : IsIntegralClosure target.valuationSubring base.valuationSubring E := hTarget
  let : IsScalarTower base.valuationSubring target.valuationSubring E := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      base target
  let : FiniteDimensional
      (base.valuationSubring ⧸ base.maximalIdeal)
      (target.valuationSubring ⧸ target.maximalIdeal) :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueField_finiteDimensional_of_moduleFinite
      base target
  let : Algebra.IsAlgebraic
      (base.valuationSubring ⧸ base.maximalIdeal)
      (target.valuationSubring ⧸ target.maximalIdeal) :=
    Algebra.IsAlgebraic.of_finite
      (base.valuationSubring ⧸ base.maximalIdeal)
      (target.valuationSubring ⧸ target.maximalIdeal)
  let : Finite (base.valuationSubring ⧸ base.maximalIdeal) := by
    change Finite base.residueField
    simpa only [base] using
      LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_finite p
  let : PerfectField (base.valuationSubring ⧸ base.maximalIdeal) :=
    PerfectField.ofFinite
  let : Algebra.IsSeparable
      (base.valuationSubring ⧸ base.maximalIdeal)
      (target.valuationSubring ⧸ target.maximalIdeal) := by
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hCard :=
    RamificationTheory.HilbertRamification.CompleteDVF.natCard_decompositionInertiaSubgroup_eq_ramificationIndex
      (K := ℚ_[p]) (L := E) base target
  have hAssociated :
      LubinTate.Valuations.exponentialValuationSubringAsValuationSubring
          (padicFiniteExtensionExponentialValuation p E) =
        absoluteValueValuationSubring
          (padicFiniteExtensionAbsoluteValue p E)
          (padicFiniteExtensionAbsoluteValue_nonarchimedean p E) :=
    associatedAbsoluteValue_valuationSubring_eq
      (padicFiniteExtensionExponentialValuation p E)
      (Real.exp 1)
      (padicFiniteExtensionAbsoluteValue p E)
      (padicFiniteExtensionAbsoluteValue_nonarchimedean p E)
      (absoluteValueExponentialValuation_associated
        (padicFiniteExtensionAbsoluteValue p E)
        (padicFiniteExtensionAbsoluteValue_nonarchimedean p E))
  have hCanonical :=
    padicFiniteExtensionExponentialValuationSubring_eq_completeDVF
      p E target
  have hInertiaCardinality :=
    RamificationTheory.exponentialRamificationIndex_eq_ramificationIndex_of_valuationSubrings_eq
      (base := base) (target := target)
      (padicFieldExponentialValuation p)
      (padicFiniteExtensionExponentialValuation p E)
      (padicFiniteExtensionExponentialValuation_extends p E)
      (padicFieldExponentialValuationSubring_eq_completeDVF p)
      hCanonical
  have hAbsolute :
      absoluteValueValuationSubring
          (padicFiniteExtensionAbsoluteValue p E)
          (padicFiniteExtensionAbsoluteValue_nonarchimedean p E) =
        target.valuation.valuationSubring :=
    hAssociated.symm.trans hCanonical
  calc
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p]
          (absoluteValueValuationSubring
            (padicFiniteExtensionAbsoluteValue p E)
            (padicFiniteExtensionAbsoluteValue_nonarchimedean p E))) =
        Nat.card (target.valuation.valuationSubring.inertiaSubgroup ℚ_[p]) := by
      rw [hAbsolute]
    _ = ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF := hCard
    _ = exponentialRamificationIndex
        (padicFieldExponentialValuation p)
        (padicFiniteExtensionExponentialValuation p E) := hInertiaCardinality.symm

/-- A cyclotomic embedding into order `r * p ^ n`, with `r` prime to `p`,
bounds the canonical inertia cardinality by `φ(p ^ n)`. -/
theorem natCard_padicCanonicalInertia_le_totient_primePow_of_coprimeEmbedding
    (p r n : ℕ) [Fact p.Prime] (hpr : p.Coprime r)
    (E : Type) [Field E] [Algebra ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E]
    (i : E →ₐ[ℚ_[p]] CyclotomicField (r * p ^ n) ℚ_[p]) :
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p]
          (absoluteValueValuationSubring
            (padicFiniteExtensionAbsoluteValue p E)
            (padicFiniteExtensionAbsoluteValue_nonarchimedean p E))) ≤
      Nat.totient (p ^ n) := by
  have hr : 0 < r := by
    exact Nat.pos_of_ne_zero (fun hr0 =>
      (Fact.out : Nat.Prime p).ne_one
        ((Nat.coprime_zero_right p).mp (hr0 ▸ hpr)))
  have hpPow : 0 < p ^ n := pow_pos (Fact.out : Nat.Prime p).pos n
  let : NeZero (r * p ^ n) := ⟨(mul_pos hr hpPow).ne'⟩
  let hDcyclo : IsCyclotomicExtension {r * p ^ n} ℚ_[p]
      (CyclotomicField (r * p ^ n) ℚ_[p]) :=
    CyclotomicField.isCyclotomicExtension (r * p ^ n) ℚ_[p]
  let : FiniteDimensional ℚ_[p]
      (CyclotomicField (r * p ^ n) ℚ_[p]) :=
    IsCyclotomicExtension.finiteDimensional {r * p ^ n} ℚ_[p]
      (CyclotomicField (r * p ^ n) ℚ_[p])
  calc
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p]
          (absoluteValueValuationSubring
            (padicFiniteExtensionAbsoluteValue p E)
            (padicFiniteExtensionAbsoluteValue_nonarchimedean p E))) =
        exponentialRamificationIndex
          (padicFieldExponentialValuation p)
          (padicFiniteExtensionExponentialValuation p E) :=
      natCard_padicCanonicalInertia_eq_exponentialRamificationIndex p E
    _ ≤ exponentialRamificationIndex
          (padicFieldExponentialValuation p)
          (padicFiniteExtensionExponentialValuation p
            (CyclotomicField (r * p ^ n) ℚ_[p])) :=
      padicFiniteExtension_exponentialRamificationIndex_le_of_algHom p i
    _ ≤ Nat.totient (p ^ n) := by
      simpa using
        coprimeLocalCyclotomic_exponentialRamificationIndex_le_totient_primePow
          p r n hpr

end HilbertRamification

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.GlobalPadicPrimePowInertiaBound
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The one-prime p-primary inertia bound

This endpoint combines the localization–inertia comparison, the structured
local cyclotomic embedding, and the ramification comparison to replace the full cyclotomic totient by
the exact `p`-primary factor `φ(p ^ n)`.
-/

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable (p : ℕ) [Fact p.Prime]
variable (L : Type) [Field L] [Algebra ℚ L]
  [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L]

/-- If the localization at `w` actually embeds into the cyclotomic field of
order `r * p ^ n`, with `r` prime to `p`, then its global inertia group has
order at most `φ(p ^ n)`.  This is the fixed-conductor local input used in
the global Kronecker–Weber argument. -/
theorem globalPadicInertia_natCard_le_coprimeCyclotomicPrimePowTotient
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) L)
    (r n : ℕ) (hpr : p.Coprime r)
    (i : globalPadicLocalizationCyclotomicAlgHom
      p L w (r * p ^ n)) :
    let vK := Rat.AbsoluteValue.padic p
    let hw := HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
      vK w (rationalPadicAbsoluteValue_nonarchimedean p)
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ
          (HilbertRamification.absoluteValueExtensionValuationSubring
            vK w hw)) ≤
      Nat.totient (p ^ n) := by
  let vK := Rat.AbsoluteValue.padic p
  let hvK := padicAbsoluteValue_isNontrivial p
  let hv := rationalPadicAbsoluteValue_nonarchimedean p
  let hw := HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
    vK w hv
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
  let : SMul ℚ w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let hE : Field E := inferInstance
  let hBaseE : Algebra vK.Completion E := inferInstance
  let e := padicAbsoluteValueCompletionRingEquiv p
  let hQpE : Algebra ℚ_[p] E :=
    @transportedAlgebraAlongRingEquiv vK.Completion ℚ_[p] E _ _
      (@CommRing.toCommSemiring E hE.toCommRing) hBaseE e
  let : Module.Finite vK.Completion E :=
    globalPadicLocalizationModuleFinite p L w
  let : IsAbelianGalois vK.Completion E :=
    globalPadicLocalization_isAbelianGalois p L w
  let : Algebra ℚ_[p] vK.Completion := e.symm.toRingHom.toAlgebra
  let : IsScalarTower ℚ_[p] vK.Completion E :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      exact transportedAlgebraAlongRingEquiv_algebraMap e x)
  let : Module.Finite ℚ_[p] vK.Completion :=
    FiniteDimensional.of_surjective
      (Algebra.linearMap ℚ_[p] vK.Completion) e.symm.surjective
  let : Module.Finite ℚ_[p] E := Module.Finite.trans vK.Completion E
  let : IsGalois ℚ_[p] E := by
    apply IsGalois.of_equiv_equiv
      (F := vK.Completion) (E := E) (M := ℚ_[p]) (N := E)
      (f := e) (g := RingEquiv.refl E)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    change
      (@algebraMap ℚ_[p] E _ hE.toSemiring hQpE) (e x) =
        (@algebraMap vK.Completion E _ hE.toSemiring hBaseE) x
    change
      (@algebraMap vK.Completion E _ hE.toSemiring hBaseE)
          (e.symm (e x)) =
        (@algebraMap vK.Completion E _ hE.toSemiring hBaseE) x
    rw [e.symm_apply_apply]
  change E →ₐ[ℚ_[p]] CyclotomicField (r * p ^ n) ℚ_[p] at i
  let A := HilbertRamification.algebraicLocalizationValuationSubring
    vK w hw
  have hA := globalPadicLocalizationValuationSubring_eq_canonical p L w
  change A =
    absoluteValueValuationSubring
      (padicFiniteExtensionAbsoluteValue p E)
      (padicFiniteExtensionAbsoluteValue_nonarchimedean p E) at hA
  have hRestrict :
      Nat.card
          (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion A) ≤
        Nat.card
          (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p] A) :=
    HilbertRamification.ValuationSubring.natCard_inertiaGroup_le_restrictScalars
      (K := ℚ_[p]) (M := vK.Completion) A
  have hCanonical :
      Nat.card
          (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p]
            (absoluteValueValuationSubring
              (padicFiniteExtensionAbsoluteValue p E)
              (padicFiniteExtensionAbsoluteValue_nonarchimedean p E))) ≤
        Nat.totient (p ^ n) :=
    natCard_padicCanonicalInertia_le_totient_primePow_of_coprimeEmbedding
      p r n hpr E i
  calc
    Nat.card
        (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ
          (HilbertRamification.absoluteValueExtensionValuationSubring
            vK w hw)) =
        Nat.card
          (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion A) :=
      Nat.card_congr
        (HilbertRamification.inertiaGroupEquivAlgebraicLocalization
          vK hvK w hw).toEquiv
    _ ≤ Nat.card
          (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p] A) :=
      hRestrict
    _ = Nat.card
          (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ_[p]
            (absoluteValueValuationSubring
              (padicFiniteExtensionAbsoluteValue p E)
              (padicFiniteExtensionAbsoluteValue_nonarchimedean p E))) := by
      rw [hA]
    _ ≤ Nat.totient (p ^ n) := hCanonical

end KroneckerWeber

end

end

-- Begin source: ClassFieldTheory.KroneckerWeber.GlobalCompositumValuationInertiaBound
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The fixed-conductor local inertia bound for the auxiliary compositum

At each chosen ramified prime, the localization of the single global
compositum embeds in the common local cyclotomic field whose `p`-power part
is exactly the exponent selected from `L`.  The arbitrary-coprime local
bound therefore gives the sharp factor `φ(p^e)`.
-/

noncomputable section

namespace KroneckerWeber

open AlgebraicNumberTheory.Valuations
open HilbertRamification

variable (L : Type) [Field L]
variable [hNF : NumberField L] [hLab : IsAbelianGalois ℚ L]

/-- The cardinality of the valuation-theoretic inertia group of the fixed
global compositum at its synchronized place above `p`.  Naming this natural
number keeps the completion/localization type out of later declaration
types. -/
noncomputable def kroneckerWeberGlobalCompositumValuationInertiaCard
    (p : Nat.Primes) [Fact p.1.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) : ℕ := by
  let M := kroneckerWeberCompositumField L
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let vK := Rat.AbsoluteValue.padic p.1
  let hw := HilbertRamification.absoluteValueExtension_nonarchimedean_of_base
    vK wM (rationalPadicAbsoluteValue_nonarchimedean p.1)
  exact Nat.card
    (RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup ℚ
      (HilbertRamification.absoluteValueExtensionValuationSubring
        vK wM hw))

/-- The exact local factor used in the global product estimate. -/
theorem kroneckerWeberGlobalCompositumValuationInertiaCard_le
    (p : Nat.Primes) [Fact p.1.Prime]
    (hp : p ∈ kroneckerWeberRamifiedPrimes (L := L)) :
    kroneckerWeberGlobalCompositumValuationInertiaCard (L := L) p hp ≤
      Nat.totient
        (p.1 ^ kroneckerWeberLocalRamificationExponent (L := L) p) := by
  let M := kroneckerWeberCompositumField L
  let wM :=
    kroneckerWeberGlobalCompositumCyclotomicPadicExtension (L := L) p hp
  let r := kroneckerWeberLocalCompositumCoprimePart (L := L) p
  let e := kroneckerWeberLocalRamificationExponent (L := L) p
  have hpr : Nat.Coprime p.1 r :=
    kroneckerWeberLocalCompositumCoprimePart_coprime (L := L) p
  have hi :=
    kroneckerWeberGlobalCompositumLocalizationEmbedding (L := L) p hp
  change Nonempty
    (globalPadicLocalizationCyclotomicAlgHom p.1 M wM
      (r * p.1 ^ e)) at hi
  let i : globalPadicLocalizationCyclotomicAlgHom p.1 M wM
      (r * p.1 ^ e) := Classical.choice hi
  rw [kroneckerWeberGlobalCompositumValuationInertiaCard]
  exact globalPadicInertia_natCard_le_coprimeCyclotomicPrimePowTotient
    p.1 M wM r e hpr i

end KroneckerWeber

end

end
