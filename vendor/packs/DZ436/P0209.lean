-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import DZ436.P0040
public import DZ436.P0022
public import DZ436.P0017
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.Henselian.StandardEtaleLifting
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Lifting points of standard étale algebras

The simple-root condition for a Henselian pair lifts a residue point of a
standard étale algebra to the base ring. The defining monic polynomial and
its derivative condition supply the Hensel input, and the Jacobson condition
makes the localization denominator invertible at the lifted root.
-/

namespace ValuationTheory.Henselian

variable {R : Type*} [CommRing R] {I : Ideal R} [HenselianRing R I]

/-- A point of a standard étale algebra modulo a Henselian ideal lifts to
a point over the original ring. -/
theorem exists_standardEtale_lift
    (P : StandardEtalePair R) (σ : P.Ring →ₐ[R] R ⧸ I) :
    ∃ τ : P.Ring →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let q : R →ₐ[R] R ⧸ I := Ideal.Quotient.mkₐ R I
  have hσ : P.HasMap (σ P.X) := P.hasMap_X.map σ
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (σ P.X)
  change q a₀ = σ P.X at ha₀
  have hroot : P.f.eval a₀ ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (Polynomial.aeval a₀ P.f) = 0
    rw [← Polynomial.aeval_algHom_apply, ha₀]
    exact hσ.1
  have hsimple : IsUnit (Ideal.Quotient.mk I (P.f.derivative.eval a₀)) := by
    change IsUnit (q (Polynomial.aeval a₀ P.f.derivative))
    rw [← Polynomial.aeval_algHom_apply, ha₀]
    exact StandardEtalePair.HasMap.isUnit_derivative_f P hσ
  obtain ⟨a, ha, hacongr⟩ := HenselianRing.is_henselian P.f P.monic_f a₀ hroot hsimple
  have hqa : q a = σ P.X := by
    exact (Ideal.Quotient.eq.mpr hacongr).trans ha₀
  have hdenom : IsUnit (Polynomial.aeval a P.g) := by
    let : IsLocalHom (Ideal.Quotient.mk I) :=
      isLocalHom_of_le_jacobson (I := I) HenselianRing.jac
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    change IsUnit (q (Polynomial.aeval a P.g))
    rw [← Polynomial.aeval_algHom_apply, hqa]
    exact hσ.2
  have haP : P.HasMap a := ⟨ha, hdenom⟩
  refine ⟨P.lift a haP, ?_⟩
  apply P.hom_ext
  rw [AlgHom.comp_apply, P.lift_X]
  exact hqa

/-- A residue point of an algebra admitting a standard étale presentation
lifts over a Henselian pair. -/
theorem exists_isStandardEtale_lift
    {S : Type*} [CommRing S] [Algebra R S] [Algebra.IsStandardEtale R S]
    (σ : S →ₐ[R] R ⧸ I) :
    ∃ τ : S →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let P : StandardEtalePresentation R S :=
    Classical.choice (inferInstance : Nonempty (StandardEtalePresentation R S))
  obtain ⟨τ, hτ⟩ := exists_standardEtale_lift P.P
    (σ.comp P.equivRing.symm.toAlgHom)
  refine ⟨τ.comp P.equivRing.toAlgHom, ?_⟩
  apply AlgHom.ext
  intro s
  change Ideal.Quotient.mk I (τ (P.equivRing s)) = σ s
  calc
    Ideal.Quotient.mk I (τ (P.equivRing s)) =
        σ (P.equivRing.symm (P.equivRing s)) := DFunLike.congr_fun hτ (P.equivRing s)
    _ = σ s := congrArg σ (P.equivRing.symm_apply_apply s)

end ValuationTheory.Henselian

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.EtaleLifting
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Lifting residue points of etale algebras

At the kernel of a residue point, an etale algebra has a standard etale
localization. The Henselian root lift on that localization restricts to
the requested lift on the original algebra.
-/

namespace ValuationTheory.Henselian

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} [I.IsMaximal] [HenselianRing R I] [Algebra.Etale R S]

/-- A residue point of an etale algebra over a Henselian local pair lifts
to an actual point over the base ring. -/
theorem exists_etale_lift (σ : S →ₐ[R] R ⧸ I) :
    ∃ τ : S →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp τ = σ := by
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  let Q : Ideal S := RingHom.ker σ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime σ.toRingHom
  obtain ⟨s, hs, hstandard⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have : Algebra.IsStandardEtale R (Localization.Away s) := hstandard
  have hsunit : IsUnit (σ s) := isUnit_iff_ne_zero.mpr (show σ s ≠ 0 from hs)
  let σloc : Localization.Away s →ₐ[R] R ⧸ I :=
    IsLocalization.Away.liftAlgHom (f := σ) s hsunit
  obtain ⟨τloc, hτloc⟩ := exists_isStandardEtale_lift σloc
  refine ⟨τloc.comp (IsScalarTower.toAlgHom R S (Localization.Away s)), ?_⟩
  apply AlgHom.ext
  intro x
  have hx := congrArg (fun f : Localization.Away s →ₐ[R] R ⧸ I =>
    f (algebraMap S (Localization.Away s) x)) hτloc
  change Ideal.Quotient.mk I (τloc (algebraMap S (Localization.Away s) x)) = σ x
  exact hx.trans (IsLocalization.Away.lift_eq s hsunit x)

end ValuationTheory.Henselian

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.CoprimeFactorLifting
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Coprime factor lifting from the simple-root Hensel property

A coprime monic factorization over the residue field gives a point of the
universal coprime factorization algebra. This algebra is etale, so its residue
point lifts over a Henselian pair. The universal factors give the requested
factorization, with their degrees and prescribed reductions.
-/

namespace ValuationTheory.Henselian

open Polynomial

variable {R : Type*} [CommRing R] {I : Ideal R} [I.IsMaximal] [HenselianRing R I]

/-- A coprime monic factorization modulo a maximal Henselian ideal lifts to
a coprime monic factorization over the base ring with the same degrees. -/
theorem exists_coprime_factor_lift
    (f : R[X]) (gbar hbar : (R ⧸ I)[X])
    (hf : f.Monic) (hgbar : gbar.Monic) (hhbar : hbar.Monic)
    (hfac : f.map (Ideal.Quotient.mk I) = gbar * hbar)
    (hcop : IsCoprime gbar hbar) :
    ∃ g h : R[X], g.Monic ∧ h.Monic ∧ f = g * h ∧
      g.natDegree = gbar.natDegree ∧ h.natDegree = hbar.natDegree ∧
      g.map (Ideal.Quotient.mk I) = gbar ∧ h.map (Ideal.Quotient.mk I) = hbar ∧
      IsCoprime g h := by
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top (inferInstance : I.IsMaximal))
  have hn : f.natDegree = gbar.natDegree + hbar.natDegree := by
    calc
      f.natDegree = (f.map (Ideal.Quotient.mk I)).natDegree :=
        (hf.natDegree_map (Ideal.Quotient.mk I)).symm
      _ = gbar.natDegree + hbar.natDegree := by
        rw [hfac, hgbar.natDegree_mul hhbar]
  let p : MonicDegreeEq R f.natDegree := MonicDegreeEq.mk f hf rfl
  let g₀ : MonicDegreeEq (R ⧸ I) gbar.natDegree := MonicDegreeEq.mk gbar hgbar rfl
  let h₀ : MonicDegreeEq (R ⧸ I) hbar.natDegree := MonicDegreeEq.mk hbar hhbar rfl
  let c : { q : MonicDegreeEq (R ⧸ I) gbar.natDegree ×
      MonicDegreeEq (R ⧸ I) hbar.natDegree //
      q.1.1 * q.2.1 = p.1.map (algebraMap R (R ⧸ I)) ∧ IsCoprime q.1.1 q.2.1 } :=
    ⟨(g₀, h₀), hfac.symm, hcop⟩
  let σ : UniversalCoprimeFactorizationRing gbar.natDegree hbar.natDegree hn p →ₐ[R]
      R ⧸ I :=
    (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
      gbar.natDegree hbar.natDegree hn p).symm c
  obtain ⟨τ, hτ⟩ := exists_etale_lift σ
  let factors := UniversalCoprimeFactorizationRing.homEquiv R
    gbar.natDegree hbar.natDegree hn p τ
  have hres : (UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
      gbar.natDegree hbar.natDegree hn p ((Ideal.Quotient.mkₐ R I).comp τ)).1 = c.1 := by
    rw [hτ]
    exact congrArg Subtype.val
      ((UniversalCoprimeFactorizationRing.homEquiv (R ⧸ I)
        gbar.natDegree hbar.natDegree hn p).apply_symm_apply c)
  have hg : factors.1.1.1.map (Ideal.Quotient.mk I) = gbar := by
    have heq := UniversalCoprimeFactorizationRing.homEquiv_comp_fst R
      gbar.natDegree hbar.natDegree hn p τ (Ideal.Quotient.mkₐ R I)
    have hfst := congrArg (fun q => q.1.1) hres
    rw [heq] at hfst
    exact hfst
  have hh : factors.1.2.1.map (Ideal.Quotient.mk I) = hbar := by
    have heq := UniversalCoprimeFactorizationRing.homEquiv_comp_snd R
      gbar.natDegree hbar.natDegree hn p τ (Ideal.Quotient.mkₐ R I)
    have hsnd := congrArg (fun q => q.2.1) hres
    rw [heq] at hsnd
    exact hsnd
  refine ⟨factors.1.1.1, factors.1.2.1, factors.1.1.monic, factors.1.2.monic,
    ?_, ?_, ?_, hg, hh, factors.2.2⟩
  · simpa only [Algebra.algebraMap_self, Polynomial.map_id, p, MonicDegreeEq.mk_coe]
      using factors.2.1.symm
  · exact ((factors.1.1.monic.natDegree_map (Ideal.Quotient.mk I)).symm).trans
      (congrArg Polynomial.natDegree hg)
  · exact ((factors.1.2.monic.natDegree_map (Ideal.Quotient.mk I)).symm).trans
      (congrArg Polynomial.natDegree hh)

end ValuationTheory.Henselian

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.SimpleRootFactorization
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# From simple-root Hensel lifting to valuation factorization

The Henselian ring assumption now supplies the actual coprime factors.
The valuation factorization criterion then extends the monic result to
all primitive polynomials, with the prescribed reductions and degree bounds.
-/

namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField

variable {K : Type*} [Field K] (V : ValuationSubring K)
  [HenselianRing V (IsLocalRing.maximalIdeal V)]

/-- The simple-root Henselian condition supplies monic coprime-factor lifting. -/
theorem monicResidualCoprimeFactorLifting_of_henselianRing :
    MonicResidualCoprimeFactorLifting V := by
  intro f gbar hbar hf hgbar hhbar hfac hcop
  obtain ⟨g, h, hg, hh, hgh, _, _, hgmap, hhmap, _⟩ :=
    ValuationTheory.Henselian.exists_coprime_factor_lift
      (I := IsLocalRing.maximalIdeal V) f gbar hbar hf hgbar hhbar hfac hcop
  exact ⟨g, h, hg, hh, hgh, hgmap, hhmap⟩

/-- A Henselian valuation ring satisfies the full primitive factorization
form of Hensel's lemma, without completeness or rank assumptions. -/
theorem henselFactorization_of_henselianRing : HenselFactorizationProperty V :=
  henselianValuationExtension V (monicResidualCoprimeFactorLifting_of_henselianRing V)

end DiscreteValuationField

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.AlgebraicIntegralClosure
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Integral closures of Henselian valuation rings

In an algebraic extension, every element or its inverse is integral over a
Henselian valuation ring. The argument extends the valuation to an algebraic
closure, uses equality of the values of conjugate roots, and bounds the
coefficients of the minimal polynomial by the nonarchimedean Vieta bound.
No restriction on the rank or value group is imposed.
-/

namespace ValuationTheory.Henselian

private theorem minpoly_coeff_mem_of_mem_extension
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (V : ValuationSubring K) [HenselianRing V (IsLocalRing.maximalIdeal V)]
    (B : ValuationSubring Ω) [V.valuation.HasExtension B.valuation]
    (α : Ω) (hαB : α ∈ B) :
    ∀ i : ℕ, (minpoly K α).coeff i ∈ V := by
  have hα : IsIntegral K α :=
    (Algebra.IsAlgebraic.isAlgebraic (R := K) α).isIntegral
  have hmonic : ((minpoly K α).map (algebraMap K Ω)).Monic :=
    (minpoly.monic hα).map (algebraMap K Ω)
  have hsplit : ((minpoly K α).map (algebraMap K Ω)).Splits :=
    (IsAlgClosure.isAlgClosed K).splits ((minpoly K α).map (algebraMap K Ω))
  have hαroot : α ∈ ((minpoly K α).map (algebraMap K Ω)).roots := by
    apply (Polynomial.mem_roots hmonic.ne_zero).2
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval K α
  have hlift : DiscreteValuationField.MonicResidualCoprimeFactorLifting V :=
    DiscreteValuationField.monicResidualCoprimeFactorLifting_of_henselianRing V
  have hroots : ∀ β ∈ ((minpoly K α).map (algebraMap K Ω)).roots,
      B.valuation β ≤ 1 := by
    intro β hβ
    rw [hlift.irreducible_roots_same_valuation B
      (minpoly.irreducible hα) hsplit hβ hαroot]
    exact (B.valuation_le_one_iff α).2 hαB
  intro i
  apply V.mem_of_valuation_le_one
  apply (Valuation.HasExtension.val_map_le_one_iff V.valuation B.valuation
    ((minpoly K α).coeff i)).1
  have hbound := DiscreteValuationField.valuation_coeff_prod_X_sub_C_le_pow_card
    B.valuation 1 le_rfl ((minpoly K α).map (algebraMap K Ω)).roots hroots i
  rw [← hsplit.eq_prod_roots_of_monic hmonic, Polynomial.coeff_map, one_pow] at hbound
  exact hbound

private theorem isIntegral_of_mem_extension
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (V : ValuationSubring K) [HenselianRing V (IsLocalRing.maximalIdeal V)]
    (B : ValuationSubring Ω) [V.valuation.HasExtension B.valuation]
    (α : Ω) (hαB : α ∈ B) : IsIntegral V α := by
  have hα : IsIntegral K α :=
    (Algebra.IsAlgebraic.isAlgebraic (R := K) α).isIntegral
  have hcoeff : ∀ i : ℕ, (minpoly K α).coeff i ∈ V :=
    minpoly_coeff_mem_of_mem_extension V B α hαB
  have hlifts : minpoly K α ∈ Polynomial.lifts (algebraMap V K) := by
    apply (Polynomial.lifts_iff_coeff_lifts (minpoly K α)).2
    intro i
    exact ⟨⟨(minpoly K α).coeff i, hcoeff i⟩, rfl⟩
  obtain ⟨f, hf⟩ := (Polynomial.mem_lifts (minpoly K α)).1 hlifts
  have hfmonic : f.Monic := by
    apply Polynomial.monic_of_injective (show Function.Injective (algebraMap V K) from
      fun x y hxy => Subtype.ext hxy)
    rw [hf]
    exact minpoly.monic hα
  have hfroot : Polynomial.aeval α f = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K α f, hf]
    exact minpoly.aeval K α
  exact ⟨f, hfmonic, hfroot⟩

/-- For every algebraic extension of a Henselian valued field, an element
or its inverse lies in the actual integral closure of the valuation ring. -/
theorem integralClosure_mem_or_inv_of_henselianRing
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (V : ValuationSubring K) [HenselianRing V (IsLocalRing.maximalIdeal V)]
    (z : L) :
    z ∈ (integralClosure V L).toSubring ∨
      z⁻¹ ∈ (integralClosure V L).toSubring := by
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨B, _hB, _hlocal, _hpullback, hext⟩ :=
    DiscreteValuationField.Valuation.exists_extension_valuationSubring_with_hasExtension
      (L := AlgebraicClosure K) V.valuation
  let : V.valuation.HasExtension B.valuation := hext
  rcases B.mem_or_inv_mem (ι z) with hz | hzinv
  · left
    change IsIntegral V z
    exact (isIntegral_algHom_iff (ι.restrictScalars V) ι.injective).1
      (isIntegral_of_mem_extension V B (ι z) hz)
  · right
    change IsIntegral V z⁻¹
    apply (isIntegral_algHom_iff (ι.restrictScalars V) ι.injective).1
    apply isIntegral_of_mem_extension V B (ι z⁻¹)
    rw [map_inv₀]
    exact hzinv

end ValuationTheory.Henselian

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.AlgebraicExtensionUniqueness
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Uniqueness over an algebraic extension of a Henselian valued field

The integral closure is an actual valuation ring. Every extension valuation
has this ring of integers, so any two extension valuations are equivalent.
-/

namespace ValuationTheory.Henselian

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  (V : ValuationSubring K) [HenselianRing V (IsLocalRing.maximalIdeal V)]

/-- The valuation ring of any algebraic extension valuation is the actual
integral closure of the Henselian base valuation ring. -/
theorem valuationSubring_eq_integralClosure_of_henselianRing
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (w : _root_.Valuation L Γ) [V.valuation.HasExtension w] :
    w.valuationSubring.toSubring = (integralClosure V L).toSubring := by
  have hval : ∀ z : L,
      z ∈ (integralClosure V.valuation.valuationSubring L).toSubring ∨
      z⁻¹ ∈ (integralClosure V.valuation.valuationSubring L).toSubring := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact integralClosure_mem_or_inv_of_henselianRing (L := L) V
  have h := congrArg ValuationSubring.toSubring
    (_root_.DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
      V hval w)
  change w.valuationSubring.toSubring =
    (integralClosure V.valuation.valuationSubring L).toSubring at h
  rw [ValuationSubring.valuationSubring_valuation] at h
  exact h

/-- Extension valuations over a Henselian base have the same valuation ring. -/
theorem valuationSubring_eq_of_henselianRing
    {Γ₁ Γ₂ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (w₁ : _root_.Valuation L Γ₁) (w₂ : _root_.Valuation L Γ₂)
    [V.valuation.HasExtension w₁] [V.valuation.HasExtension w₂] :
    w₁.valuationSubring = w₂.valuationSubring := by
  have h := (valuationSubring_eq_integralClosure_of_henselianRing V w₁).trans
    (valuationSubring_eq_integralClosure_of_henselianRing V w₂).symm
  exact SetLike.ext (fun z => SetLike.ext_iff.mp h z)

end ValuationTheory.Henselian

end
