-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0053
public import DZ436.P0138
public import DZ436.P0141
public import DZ436.P0052
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import DZ436.P0119
public import DZ436.P0125
public import DZ436.P0062
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Index
public import DZ436.P0117
public import DZ436.P0140
public import DZ436.P0124
public import DZ436.P0111
public import DZ436.P0083
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Basic.Sign.Basic
public import DZ436.P0096
public import DZ436.P0110
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.LocalResidueArithmetic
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
# Residue arithmetic for finite-place power indices

This file relates global ideal norms to the residue fields and ramification
invariants of the corresponding finite completions.
-/

open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain
open LocalFieldTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]


/-- The ideal norm is the cardinality of the residue field of the
corresponding adic completion. -/
theorem absNorm_eq_card_adicResidueField
    (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm v.asIdeal =
      Nat.card
        (Valued.ResidueField (v.adicCompletion K)) := by
  rw [Ideal.absNorm_apply]
  exact
    Nat.card_congr
      (ringOfIntegersQuotientEquivAdicResidueField
        v).toEquiv

/-- The valuation-theoretic ramification index used by the local field
formula agrees with the extension ramification index. -/
theorem ramificationIndexOfWithZeroValuation_eq_extensionRamificationIndex
    {E : Type*} [Field E]
    (ν : Valuation E (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete ν]
    [Finite
      (IsLocalRing.ResidueField ν.valuationSubring)]
    [CharZero E]
    (hν : Function.Surjective ν) :
    let F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
        ν
    letI :
        LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
          F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
        F
    LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
        ν =
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF
          F.residueCharacteristic).toDVF
        F.toCompleteDVF.toDVF := by
  let F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      ν
  let p := F.residueCharacteristic
  let :
      LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
        F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
      F
  let : Fact p.Prime :=
    ⟨F.residueCharacteristic_prime⟩
  let base :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let target := F.toCompleteDVF
  let :
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p).IsRankOneDiscrete :=
    (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).instCompleteDiscrete.isRankOneDiscrete
  let ϖ : base.valuationSubring :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring
      p (p : ℤ_[p])
  have hϖval :
      base.valuation (ϖ : ℚ_[p]) =
        WithZero.exp (-1 : ℤ) := by
    dsimp [base, ϖ]
    exact LocalFieldTheory.Padic.padicDVR_valuation_p p
  have hϖ :
      base.valuation.IsUniformizer
        (ϖ : ℚ_[p]) := by
    dsimp [base, ϖ] at hϖval ⊢
    exact
      LocalFieldTheory.DiscreteValuationField.WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
        (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicDVRValuation p)
        ((LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicIntEquivValuationSubring
          p (p : ℤ_[p]) :
            (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF
              p).valuationSubring) : ℚ_[p])
        hϖval
  obtain ⟨π, hπval⟩ :=
    LocalFieldTheory.DiscreteValuationField.WithZeroValuation.exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
      ν hν
  have hπ :
      target.valuation.IsUniformizer (π : E) :=
    LocalFieldTheory.DiscreteValuationField.WithZeroValuation.isUniformizer_of_valuation_eq_exp_neg_one
      ν (π : E) hπval
  obtain ⟨u, hu⟩ :=
    LocalFieldTheory.DiscreteValuationField.ValuedExtension.exists_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image
      base target hϖ hπ
  have huval :
      ν ((u : target.valuationSubring) : E) = 1 := by
    change
      ν (algebraMap target.valuationSubring E
        (u : target.valuationSubring)) = 1
    exact
      (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers ν)
        (x := (u : target.valuationSubring))).mp
        u.isUnit
  have hfield :
      ((ValuationTheory.DiscreteValuationField.ValuedExtension.integerMap
          base.toDVF target.toDVF ϖ :
            target.valuationSubring) : E) =
        ((u : target.valuationSubring) : E) *
          (π : E) ^
            ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
              base.toDVF target.toDVF :=
    congrArg Subtype.val hu
  have hval := congrArg ν hfield
  have hpval :
      ν (p : E) =
        WithZero.exp
          (-(ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
            base.toDVF target.toDVF : ℤ)) := by
    rw [ν.map_mul, ν.map_pow, huval, hπval,
      one_mul] at hval
    calc
      ν (p : E) =
          WithZero.exp (-1 : ℤ) ^
            ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
              base.toDVF target.toDVF := by
        have himage :
            ((ValuationTheory.DiscreteValuationField.ValuedExtension.integerMap
                base.toDVF target.toDVF ϖ : target.valuationSubring) : E) =
              (p : E) := by
          change algebraMap ℚ_[p] E (p : ℚ_[p]) = (p : E)
          exact map_natCast _ _
        exact (congrArg ν himage).symm.trans hval
      _ =
          WithZero.exp
            (ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
              base.toDVF target.toDVF •
                (-1 : ℤ)) :=
        (WithZero.exp_nsmul _ _).symm
      _ =
          WithZero.exp
            (-(ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
              base.toDVF target.toDVF : ℤ)) := by
        congr 1
        simp
  have hcustom :=
    LocalFieldTheory.DiscreteValuationField.LocalField.valuation_residueCharacteristic_eq_exp_neg_ramificationIndex
      ν
  have hexp :
      WithZero.exp
          (-(LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
            ν : ℤ)) =
        WithZero.exp
          (-(ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
            base.toDVF target.toDVF : ℤ)) :=
    hcustom.symm.trans
      (by
        simpa [F, p] using hpval)
  have hint :
      -(LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
          ν : ℤ) =
        -(ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF : ℤ) :=
    WithZero.exp_injective hexp
  exact_mod_cast neg_injective hint

/-- The cardinality of a mixed-characteristic local residue field is
`p` to the residue degree. -/
theorem card_localField_residueField_eq_pow_residueDegree
    {E : Type*} [Field E]
    (ν : Valuation E (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete ν]
    [Finite
      (IsLocalRing.ResidueField ν.valuationSubring)]
    [CharZero E] :
    let F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
        ν
    letI :
        LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
          F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
        F
    Nat.card F.residueField =
      F.residueCharacteristic ^
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF
            F.residueCharacteristic).toDVF
          F.toCompleteDVF.toDVF := by
  let F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      ν
  let p := F.residueCharacteristic
  let :
      LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
        F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
      F
  let base :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p
  let target := F.toCompleteDVF
  let : Finite base.residueField :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_finite p
  change
    Nat.card target.residueField =
      p ^
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF
  have hfinrank :
      Module.finrank base.residueField target.residueField =
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF := by
    rw [
      ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree_eq_finrank_quotient
        base target]
    rfl
  calc
    Nat.card target.residueField =
        Nat.card base.residueField ^
          Module.finrank base.residueField target.residueField :=
      Module.natCard_eq_pow_finrank
    _ = p ^
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF := by
      rw [hfinrank,
        LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF_residueField_card]

/-- Degree over `ℚ_p` is ramification index times residue degree. -/
theorem finrank_qp_eq_ramificationIndex_mul_residueDegree
    {E : Type*} [Field E]
    (ν : Valuation E (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete ν]
    [Finite
      (IsLocalRing.ResidueField ν.valuationSubring)]
    [CharZero E]
    (hν : Function.Surjective ν) :
    let F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
        ν
    letI :
        LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
          F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
        F
    Module.finrank ℚ_[F.residueCharacteristic] E =
      LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
          ν *
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF
            F.residueCharacteristic).toDVF
          F.toCompleteDVF.toDVF := by
  let F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      ν
  let :
      LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
        F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
      F
  let base :=
    LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF
      F.residueCharacteristic
  let target := F.toCompleteDVF
  rw [
    ramificationIndexOfWithZeroValuation_eq_extensionRamificationIndex
      ν hν]
  exact
    LocalFieldTheory.DiscreteValuationField.ValuedExtension.degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable
      base target

/-- The absolute norm of `v` is `p^f`, with `p` the residue
characteristic and `f` the local residue degree. -/
theorem absNorm_eq_residueCharacteristic_pow_residueDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    let ν :
        Valuation
          (v.adicCompletion K)
          (WithZero (Multiplicative ℤ)) :=
      Valued.v
    let F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
        ν
    letI :
        LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
          F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
        F
    Ideal.absNorm v.asIdeal =
      F.residueCharacteristic ^
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF
            F.residueCharacteristic).toDVF
          F.toCompleteDVF.toDVF := by
  let ν :
      Valuation
        (v.adicCompletion K)
        (WithZero (Multiplicative ℤ)) :=
    Valued.v
  let F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      ν
  let :
      LocalFieldTheory.DiscreteValuationField.LocalField.MixedQPadicContext
        F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixedQPadicContext
      F
  rw [absNorm_eq_card_adicResidueField]
  change
    Nat.card F.residueField =
      F.residueCharacteristic ^
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF
            F.residueCharacteristic).toDVF
          F.toCompleteDVF.toDVF
  exact card_localField_residueField_eq_pow_residueDegree ν


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlacePowerIndex
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Finite-place power indices

This file supplies the completion instances and local cardinality formulas used
to evaluate finite-place factors in idele power quotients.
-/

open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- The finite-place local power index in the integral form used before
applying the global product formula.  The two copies of `n` are
respectively the uniformizer direction and the `n`-th roots of unity
already contained in `K`. -/
theorem card_finitePlace_nthPowerQuotient
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    let ν :
        Valuation (v₀.adicCompletion K)
          (WithZero (Multiplicative ℤ)) :=
      Valued.v
    let F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation ν
    letI :
        LocalFieldTheory.DiscreteValuationField.LocalField.MixedWithZeroValuationContext
          ν :=
      LocalFieldTheory.DiscreteValuationField.LocalField.mixedWithZeroValuationContext ν
    letI :
        Valued (v₀.adicCompletion K)
          (WithZero (Multiplicative ℤ)) :=
      Valued.mk' ν
    let d :=
      Module.finrank ℚ_[F.residueCharacteristic]
        (v₀.adicCompletion K)
    Nat.card
        ((v₀.adicCompletion K)ˣ ⧸
          (powMonoidHom (n : ℕ) :
            (v₀.adicCompletion K)ˣ →*
              (v₀.adicCompletion K)ˣ).range) =
      (n : ℕ) *
        ((n : ℕ) *
          F.residueCharacteristic ^
            (d *
              padicValNat F.residueCharacteristic (n : ℕ))) := by
  let ν :
      Valuation (v₀.adicCompletion K)
        (WithZero (Multiplicative ℤ)) :=
    Valued.v
  let F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation ν
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hν : Function.Surjective ν :=
    v₀.valuedAdicCompletion_surjective K
  let :
      LocalFieldTheory.DiscreteValuationField.LocalField.MixedWithZeroValuationContext
        ν :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixedWithZeroValuationContext ν
  let :
      Valued (v₀.adicCompletion K)
        (WithZero (Multiplicative ℤ)) :=
    Valued.mk' ν
  let d :=
    Module.finrank ℚ_[F.residueCharacteristic]
      (v₀.adicCompletion K)
  obtain ⟨a, e⟩ :=
    LocalFieldTheory.DiscreteValuationField.LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
      ν hν
  let U :=
    LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
      F.toCompleteDVF 1
  let A :=
    ZMod (F.residueCharacteristic ^ a) ×
      (Fin d → ℤ_[F.residueCharacteristic])
  let : Finite
      (A ⧸ LocalFieldTheory.nsmulAddSubgroup A (n : ℕ)) := by
    infer_instance
  let emul : U ≃* Multiplicative A := by
    let direct :
        Valued (v₀.adicCompletion K)
          (WithZero (Multiplicative ℤ)) :=
      Valued.mk' ν
    letI : TopologicalSpace (v₀.adicCompletion K) :=
      direct.toTopologicalSpace
    exact e.symm.toMulEquiv
  let : Finite
      (U ⧸
        (powMonoidHom (n : ℕ) : U →* U).range) :=
    LocalFieldTheory.finite_nthPowerQuotient_of_mulEquiv
      U (Multiplicative A) (n : ℕ) emul
  let hex := F.toCompleteDVF.exists_uniformizer
  let π := Classical.choose hex
  have hπ :
      F.toCompleteDVF.valuation.IsUniformizer
        (π : v₀.adicCompletion K) :=
    Classical.choose_spec hex
  let : Finite
      ((v₀.adicCompletion K)ˣ ⧸
        (powMonoidHom (n : ℕ) :
          (v₀.adicCompletion K)ˣ →*
            (v₀.adicCompletion K)ˣ).range) :=
    LocalFieldTheory.DiscreteValuationField.finite_fieldUnits_nthPowerQuotient_of_finite_principalUnits
      F.toCompleteDVF hπ (n : ℕ)
  have hindex :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixed_fieldIndex
      ν hν (n := (n : ℕ))
  have hroots :
      Nat.card
          ((powMonoidHom (n : ℕ) :
            (v₀.adicCompletion K)ˣ →*
              (v₀.adicCompletion K)ˣ).ker) =
        (n : ℕ) := by
    rw [
      LocalFieldTheory.powMonoidHom_ker_units_eq_rootsOfUnity]
    obtain ⟨ζ, hζ⟩ := hmu
    have hζprim : IsPrimitiveRoot ζ (n : ℕ) :=
      (mem_primitiveRoots n.pos).mp hζ
    exact
      (hζprim.map_of_injective
        (algebraMap K (v₀.adicCompletion K)).injective).card_rootsOfUnity
  simpa only [hroots] using hindex

/-- The residue-characteristic contribution in the finite local
power-index formula.  Keeping this contribution as a named natural
number makes the subsequent product-formula calculation visible. -/
noncomputable def finitePlaceNthPowerDefect
    (n : ℕ+)
    (v₀ : HeightOneSpectrum (𝓞 K)) : ℕ :=
  let ν :
      Valuation (v₀.adicCompletion K)
        (WithZero (Multiplicative ℤ)) :=
    Valued.v
  let F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation ν
  letI :
      LocalFieldTheory.DiscreteValuationField.LocalField.MixedWithZeroValuationContext
        ν :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixedWithZeroValuationContext ν
  letI :
      Valued (v₀.adicCompletion K)
        (WithZero (Multiplicative ℤ)) :=
    Valued.mk' ν
  let d :=
    Module.finrank ℚ_[F.residueCharacteristic]
      (v₀.adicCompletion K)
  F.residueCharacteristic ^
    (d * padicValNat F.residueCharacteristic (n : ℕ))

/-- The local defect is the norm of the exact prime-power factor of
the principal ideal `(n)` at `v`. -/
theorem finitePlaceNthPowerDefect_eq_absNorm_maxPowDividing
    (n : ℕ+)
    (v : HeightOneSpectrum (𝓞 K)) :
    finitePlaceNthPowerDefect (K := K) n v =
      Ideal.absNorm
        (v.maxPowDividing
          (Ideal.span {((n : ℕ) : 𝓞 K)})) := by
  let ν :
      Valuation
        (v.adicCompletion K)
        (WithZero (Multiplicative ℤ)) :=
    Valued.v
  let F :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      ν
  let :
      LocalFieldTheory.DiscreteValuationField.LocalField.MixedWithZeroValuationContext
        ν :=
    LocalFieldTheory.DiscreteValuationField.LocalField.mixedWithZeroValuationContext
      ν
  let :
      Valued
        (v.adicCompletion K)
        (WithZero (Multiplicative ℤ)) :=
    Valued.mk' ν
  let p := F.residueCharacteristic
  let d :=
    Module.finrank ℚ_[p] (v.adicCompletion K)
  let e :=
    LocalFieldTheory.DiscreteValuationField.LocalField.ramificationIndexOfWithZeroValuation
      ν
  let f :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
      (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicCompleteDVF p).toDVF
      F.toCompleteDVF.toDVF
  let k := padicValNat p (n : ℕ)
  let x : 𝓞 K := ((n : ℕ) : 𝓞 K)
  have hx : x ≠ 0 := by
    exact Nat.cast_ne_zero.mpr n.ne_zero
  have hI :
      Ideal.span {x} ≠ 0 :=
    Submodule.span_singleton_eq_bot.mp.mt hx
  have hd : d = e * f := by
    simpa [F, p, d, e, f] using
      finrank_qp_eq_ramificationIndex_mul_residueDegree
        ν (v.valuedAdicCompletion_surjective K)
  have hq : Ideal.absNorm v.asIdeal = p ^ f := by
    simpa [ν, F, p, f] using
      absNorm_eq_residueCharacteristic_pow_residueDegree
        (K := K) v
  have hcomp :
      ν ((n : ℕ) : v.adicCompletion K) =
        WithZero.exp
          (-((e : ℤ) * (k : ℤ))) := by
    simpa [F, e, k] using
      LocalFieldTheory.DiscreteValuationField.LocalField.valuation_natCast_eq_exp_neg_ramificationIndex_mul_padicValNat
        ν (n : ℕ) n.ne_zero
  have hval :
      v.intValuation x =
        WithZero.exp
          (-((e : ℤ) * (k : ℤ))) := by
    calc
      v.intValuation x =
          v.valuation K x :=
        (v.valuation_of_algebraMap
          (K := K) x).symm
      _ =
          Valued.v
            (x : v.adicCompletion K) :=
        (HeightOneSpectrum.valuedAdicCompletion_eq_valuation
          (v := v) x).symm
      _ =
          ν ((n : ℕ) : v.adicCompletion K) := by
        apply congrArg ν
        change
          algebraMap K (v.adicCompletion K) (x : K) =
            ((n : ℕ) : v.adicCompletion K)
        simp [x]
      _ = _ := hcomp
  have hexp :
      WithZero.exp
          (-(multiplicity v.asIdeal
            (Ideal.span {x}) : ℤ)) =
        WithZero.exp
          (-((e : ℤ) * (k : ℤ))) := by
    rw [← v.intValuation_eq_exp_neg_multiplicity hx]
    exact hval
  have hmult :
      multiplicity v.asIdeal
          (Ideal.span {x}) =
        e * k := by
    exact_mod_cast
      neg_injective
        (WithZero.exp_injective hexp)
  change
    p ^ (d * k) =
      Ideal.absNorm
        (v.maxPowDividing
          (Ideal.span {x}))
  calc
    p ^ (d * k) =
        p ^ ((e * f) * k) := by
      rw [hd]
    _ = p ^ (f * (e * k)) := by
      congr 1
      ac_rfl
    _ = (p ^ f) ^ (e * k) := by
      rw [pow_mul]
    _ =
        Ideal.absNorm v.asIdeal ^ (e * k) := by
      rw [hq]
    _ =
        Ideal.absNorm
          (v.asIdeal ^ (e * k)) := by
      rw [map_pow]
    _ =
        Ideal.absNorm
          (v.maxPowDividing
            (Ideal.span {x})) := by
      rw [
        HeightOneSpectrum.maxPowDividing_eq_pow_multiplicity
          hI,
        hmult]

/-- The finite local power-index formula with the
residue-characteristic contribution packaged as
`finitePlaceNthPowerDefect`. -/
theorem card_finitePlace_nthPowerQuotient_eq_defect
    (n : ℕ+)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    Nat.card
        ((v₀.adicCompletion K)ˣ ⧸
          (powMonoidHom (n : ℕ) :
            (v₀.adicCompletion K)ˣ →*
              (v₀.adicCompletion K)ˣ).range) =
      (n : ℕ) *
        ((n : ℕ) *
          finitePlaceNthPowerDefect (K := K) n v₀) := by
  simpa [finitePlaceNthPowerDefect] using
    card_finitePlace_nthPowerQuotient
      (K := K) n hmu v₀


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.SUnitLocalPowerMap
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
# S-unit localization modulo local powers

This module constructs the localization map from an S-unit group to the
finite product of local unit power classes and proves its kernel and
surjectivity properties for the Kummer prime set.
-/

open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open KummerTheory
open LocalFieldTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- The unit-valued localization map
`Kˢ → ∏ v ∈ T, U_v / U_vⁿ`.  Disjointness makes every `S`-unit an
integral unit at the places in `T`. -/
def sUnitLocalUnitPowerMap
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hST : Disjoint S T) :
    SUnitGroup (K := K) S →*
      ∀ v : T,
        (v.1.adicCompletionIntegers K)ˣ ⧸
          (powMonoidHom (n : ℕ) :
            (v.1.adicCompletionIntegers K)ˣ →*
              (v.1.adicCompletionIntegers K)ˣ).range :=
  MonoidHom.pi fun v =>
    let localPrincipal :
        SUnitGroup (K := K) S →* (v.1.adicCompletion K)ˣ :=
      ((IdeleGroup.finiteComponent v.1).comp
        (IdeleGroup.principalIdele K)).comp
          (SUnitGroup (K := K) S).subtype
    let localPrincipalUnit :
        SUnitGroup (K := K) S →*
          (v.1.adicCompletionIntegers K).units :=
      localPrincipal.codRestrict
        (v.1.adicCompletionIntegers K).units
        (fun x => by
          have hvS : v.1 ∉ S := by
            intro hvS
            exact (Finset.disjoint_left.mp hST) hvS v.2
          rw [
            HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
          change
            Valued.v
                (((IdeleGroup.finiteComponent v.1
                    (IdeleGroup.principalIdele K (x : Kˣ)) :
                      (v.1.adicCompletion K)ˣ) :
                  v.1.adicCompletion K)) =
              1
          rw [IdeleGroup.finiteComponent_principalIdele,
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
          exact
            (mem_SUnitGroup_iff (K := K) S x).mp
              x.2 v.1 hvS)
    (QuotientGroup.mk'
        (powMonoidHom (n : ℕ) :
          (v.1.adicCompletionIntegers K)ˣ →*
            (v.1.adicCompletionIntegers K)ˣ).range).comp
      ((v.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType.toMonoidHom.comp
        localPrincipalUnit)

/-- An integral unit in an adic completion is an `n`-th power among
integral units exactly when it is an `n`-th power among field units. -/
theorem mem_powMonoidHom_range_adicCompletionIntegers_iff
    (v : HeightOneSpectrum (𝓞 K))
    (n : ℕ+)
    (x : (v.adicCompletionIntegers K)ˣ) :
    x ∈ (powMonoidHom (n : ℕ) :
          (v.adicCompletionIntegers K)ˣ →*
            (v.adicCompletionIntegers K)ˣ).range ↔
      Units.map
          (algebraMap (v.adicCompletionIntegers K)
            (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom (n : ℕ) :
          (v.adicCompletion K)ˣ →*
            (v.adicCompletion K)ˣ).range := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := (v.adicCompletionIntegers K)ˣ)).mp hx
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mpr
    refine ⟨Units.map
      (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K)).toMonoidHom y, ?_⟩
    rw [powMonoidHom_apply] at hy ⊢
    rw [← map_pow, hy]
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := (v.adicCompletion K)ˣ)).mp hx
    rw [powMonoidHom_apply] at hy
    have hxVal :
        Valued.v
            (((Units.map
              (algebraMap (v.adicCompletionIntegers K)
                (v.adicCompletion K)).toMonoidHom x :
                  (v.adicCompletion K)ˣ) :
                v.adicCompletion K)) =
          1 :=
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one
        (K := K) (v := v)).mp x.isUnit
    have hyValPow :
        Valued.v (((y ^ (n : ℕ) : (v.adicCompletion K)ˣ) :
          v.adicCompletion K)) = 1 := by
      rw [hy]
      exact hxVal
    have hyValPow' :
        Valued.v ((y : (v.adicCompletion K)ˣ) :
            v.adicCompletion K) ^ (n : ℕ) = 1 := by
      rw [Units.val_pow_eq_pow_val] at hyValPow
      rw [map_pow] at hyValPow
      exact hyValPow
    have hyVal :
        Valued.v ((y : (v.adicCompletion K)ˣ) :
            v.adicCompletion K) = 1 :=
      (pow_left_injective
        (M := WithZero (Multiplicative ℤ))
        (n := (n : ℕ)) n.ne_zero)
          (by simpa only [one_pow] using hyValPow')
    let yO : v.adicCompletionIntegers K :=
      ⟨(y : v.adicCompletion K), hyVal.le⟩
    have hyOUnit : IsUnit yO :=
      Valuation.Integers.isUnit_of_one'
        (HeightOneSpectrum.adicCompletionIntegers.integers K v) (by
          change
            Valued.v ((y : (v.adicCompletion K)ˣ) :
              v.adicCompletion K) = 1
          exact hyVal)
    obtain ⟨z, hz⟩ := hyOUnit
    have hzField :
        Units.map
            (algebraMap (v.adicCompletionIntegers K)
              (v.adicCompletion K)).toMonoidHom z =
          y := by
      apply Units.ext
      change ((z : v.adicCompletionIntegers K) :
        v.adicCompletion K) = (y : v.adicCompletion K)
      rw [hz]
    apply
      (MonoidHom.mem_range
        (G := (v.adicCompletionIntegers K)ˣ)).mpr
    refine ⟨z, ?_⟩
    rw [powMonoidHom_apply]
    apply Units.map_injective
      (f := (algebraMap (v.adicCompletionIntegers K)
        (v.adicCompletion K)).toMonoidHom)
      (FaithfulSMul.algebraMap_injective
        (v.adicCompletionIntegers K)
        (v.adicCompletion K))
    rw [map_pow, hzField, hy]

/-- The unit-valued localization map and the field-valued localization map
defining `Δ` have the same kernel. -/
theorem sUnitLocalUnitPowerMap_ker
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hST : Disjoint S T) :
    (sUnitLocalUnitPowerMap (K := K) n S T hST).ker =
      sUnitLocalPowerKernel (K := K) n S T := by
  ext x
  let localUnit (v : T) :
      (v.1.adicCompletionIntegers K)ˣ :=
    (v.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
      ⟨IdeleGroup.finiteComponent v.1
          (IdeleGroup.principalIdele K (x : Kˣ)), by
        have hvS : v.1 ∉ S := by
          intro hvS
          exact (Finset.disjoint_left.mp hST) hvS v.2
        rw [
          HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
        rw [IdeleGroup.finiteComponent_principalIdele,
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
        exact
          (mem_SUnitGroup_iff (K := K) S x).mp
            x.2 v.1 hvS⟩
  have localUnit_toField (v : T) :
      Units.map
          (algebraMap (v.1.adicCompletionIntegers K)
            (v.1.adicCompletion K)).toMonoidHom (localUnit v) =
        Units.map
          (algebraMap K (v.1.adicCompletion K)).toMonoidHom
          (x : Kˣ) := by
    apply Units.ext
    rfl
  rw [mem_sUnitLocalPowerKernel_iff, MonoidHom.mem_ker]
  constructor
  · intro hx v
    have hv := congrFun hx v
    rw [Pi.one_apply] at hv
    change QuotientGroup.mk' _ (localUnit v) = 1 at hv
    have hvInteger :=
      (QuotientGroup.eq_one_iff (localUnit v)).mp hv
    have hvField :=
      (mem_powMonoidHom_range_adicCompletionIntegers_iff
        v.1 n (localUnit v)).mp hvInteger
    rw [localUnit_toField v] at hvField
    exact hvField
  · intro hx
    funext v
    rw [Pi.one_apply]
    change QuotientGroup.mk' _ (localUnit v) = 1
    apply (QuotientGroup.eq_one_iff (localUnit v)).mpr
    apply
      (mem_powMonoidHom_range_adicCompletionIntegers_iff
        v.1 n (localUnit v)).mpr
    rw [localUnit_toField v]
    exact hx v

/-- For the Kummer-selected primes, localization from the enlarged `S`-unit
group onto the product of integral-unit power quotients is
surjective.  The proof compares the actual Kummer radical quotient with
`Gal(E/K)` and uses the local unit-index formula only at the end. -/
theorem sUnitLocalUnitPowerMap_sUnitKummerPrimeSet_surjective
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
    let S' :=
      enlargeByFiniteKummerRadicalSupport
        (K := K) (L := E) n hmu S
    let T :=
      sUnitKummerPrimeSet
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S
    let hST : Disjoint S' T :=
      (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S).symm
    Function.Surjective
      (sUnitLocalUnitPowerMap (K := K) n S' T hST) := by
  classical
  dsimp only
  let S' :=
    enlargeByFiniteKummerRadicalSupport
      (K := K) (L := E) n hmu S
  let T :=
    sUnitKummerPrimeSet
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  let hST : Disjoint S' T :=
    (sUnitKummerPrimeSet_disjoint_enlargeByFiniteKummerRadicalSupport
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S).symm
  let LocalPowerTarget : Type :=
    ∀ w : T,
      (w.1.adicCompletionIntegers K)ˣ ⧸
        (powMonoidHom (n : ℕ) :
          (w.1.adicCompletionIntegers K)ˣ →*
            (w.1.adicCompletionIntegers K)ˣ).range
  let f : SUnitGroup (K := K) S' →* LocalPowerTarget :=
    sUnitLocalUnitPowerMap (K := K) n S' T hST
  let rangeF : Subgroup LocalPowerTarget :=
    MonoidHom.range
      (G := SUnitGroup (K := K) S') (N := LocalPowerTarget) f
  let SU : Subgroup Kˣ :=
    SUnitGroup (K := K) S'
  let Delta : Subgroup SU :=
    sUnitLocalPowerKernel (K := K) n S' T
  let P : Subgroup SU :=
    (powMonoidHom (n : ℕ) : SU →* SU).range
  let H : Subgroup Kˣ :=
    sUnitFiniteKummerRadical
      (K := K) (L := E) n S'
  let Npow : Subgroup Kˣ :=
    KummerTheory.unitNthPowersSubgroup K n
  let D :=
    KummerTheory.chosenFiniteKummerRadicalDatum
      (K := K) (L := E) n
  change Function.Surjective f
  have hnOne : 1 < (n : ℕ) := by
    rw [hn]
    calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v :=
        Nat.pow_le_pow_right hp.pos
          (Nat.succ_le_iff.mpr hv)
  have hDeltaEq :
      Delta = H.subgroupOf SU := by
    change
      sUnitLocalPowerKernel (K := K) n S' T =
        (sUnitFiniteKummerRadical
          (K := K) (L := E) n S').comap
            (SUnitGroup (K := K) S').subtype
    exact
      sUnitLocalPowerKernel_sUnitKummerPrimeSet_eq_comap_sUnitFiniteKummerRadical
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S
  have hP :
      P = Npow.subgroupOf SU := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ :=
        (MonoidHom.mem_range
          (G := SU)).mp hx
      rw [powMonoidHom_apply] at hy
      change (x : Kˣ) ∈ Npow
      apply
        (KummerTheory.mem_unitNthPowersSubgroup_iff n).mpr
      refine ⟨(y : Kˣ), ?_⟩
      exact congrArg (fun z : SU => (z : Kˣ)) hy
    · intro hx
      change (x : Kˣ) ∈ Npow at hx
      obtain ⟨y, hy⟩ :=
        (KummerTheory.mem_unitNthPowersSubgroup_iff n).mp hx
      have hySU : y ∈ SU :=
        mem_sUnitGroup_of_pow_mem
          (K := K) S' n y (by
            rw [hy]
            exact x.property)
      let ySU : SU := ⟨y, hySU⟩
      apply
        (MonoidHom.mem_range
          (G := SU)).mpr
      refine ⟨ySU, ?_⟩
      rw [powMonoidHom_apply]
      apply Subtype.ext
      exact hy
  have hHle : H ≤ SU := by
    exact inf_le_left
  have hsup :
      H ⊔ Npow = D.carrier := by
    change
      (sUnitKummerSubgroup
        (K := K) (L := E) n S').1 =
          KummerTheory.finiteKummerRadicalSubgroup
            (K := K) (L := E) n
    exact
      enlargedSUnitKummerSubgroup_eq_finiteKummerRadicalSubgroup
        (K := K) (L := E) n hmu S
  let eDelta :
      Delta ⧸ P.subgroupOf Delta ≃*
        H.subgroupOf SU ⧸
          P.subgroupOf (H.subgroupOf SU) :=
    QuotientGroup.equivQuotientSubgroupOfOfEq
      rfl hDeltaEq
  let ePower :
      H.subgroupOf SU ⧸
          P.subgroupOf (H.subgroupOf SU) ≃*
        H.subgroupOf SU ⧸
          (Npow.subgroupOf SU).subgroupOf
            (H.subgroupOf SU) :=
    QuotientGroup.equivQuotientSubgroupOfOfEq
      hP rfl
  let eH :
      H.subgroupOf SU ≃* H :=
    Subgroup.subgroupOfEquivOfLe hHle
  have hmap :
      ((Npow.subgroupOf SU).subgroupOf
          (H.subgroupOf SU)).map eH =
        Npow.subgroupOf H := by
    rw [Subgroup.map_equiv_eq_comap_symm]
    rfl
  let eInside :
      H.subgroupOf SU ⧸
          (Npow.subgroupOf SU).subgroupOf
            (H.subgroupOf SU) ≃*
        H ⧸ Npow.subgroupOf H :=
    QuotientGroup.congr _ _ eH hmap
  let eSecond :
      H ⧸ Npow.subgroupOf H ≃*
        (H ⊔ Npow : Subgroup Kˣ) ⧸
          Npow.subgroupOf (H ⊔ Npow) :=
    QuotientGroup.quotientInfEquivProdNormalQuotient
      H Npow
  let eRadicalCarrier :
      (H ⊔ Npow : Subgroup Kˣ) ⧸
          Npow.subgroupOf (H ⊔ Npow) ≃*
        D.carrier ⧸ Npow.subgroupOf D.carrier :=
    QuotientGroup.equivQuotientSubgroupOfOfEq
      rfl hsup
  have hden :
      Npow.subgroupOf D.carrier =
        D.ambientNthPowersSubgroup := by
    rfl
  let eNamedRadical :
      D.carrier ⧸ Npow.subgroupOf D.carrier ≃*
        D.RadicalQuotient :=
    (QuotientGroup.quotientMulEquivOfEq hden).trans
      D.radicalQuotientMulEquiv.symm
  let : CommGroup Gal(E/K) := by
    infer_instance
  have hexponentE :
      ∀ sigma : Gal(E/K), sigma ^ (n : ℕ) = 1 :=
    galois_pow_eq_one_of_equiv_pi_zmod
      (K := K) E n r eG
  let hbase :
      KummerTheory.NthRootsOfUnityInBase
        (K := K) (L := E) n :=
    KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
      (K := K) (L := E) n hmu
  let eKummer :
      D.RadicalQuotient ≃*
        (Gal(E/K) →*
          KummerTheory.nthRootsSubgroup E (n : ℕ)) :=
    KummerTheory.finiteKummerCharacterEquiv
      n hbase
  let eDual :
      (Gal(E/K) →*
          KummerTheory.nthRootsSubgroup E (n : ℕ)) ≃*
        Gal(E/K) :=
    Classical.choice <|
      KummerTheory.finiteNthRootsCharacterDuality
        (G := Gal(E/K)) (K := K) (L := E)
        n hmu hexponentE
  let eQuotient :
      Delta ⧸ P.subgroupOf Delta ≃*
        Gal(E/K) :=
    eDelta.trans
      (ePower.trans
        (eInside.trans
          (eSecond.trans
            (eRadicalCarrier.trans
              (eNamedRadical.trans
                (eKummer.trans eDual))))))
  have hDeltaCard :
      Nat.card
          (Delta ⧸
            sUnitLocalPowerKernelNthPowers
              (K := K) n S' T) =
        (n : ℕ) ^ r := by
    change
      Nat.card (Delta ⧸ P.subgroupOf Delta) =
        (n : ℕ) ^ r
    calc
      Nat.card (Delta ⧸ P.subgroupOf Delta) =
          Nat.card Gal(E/K) :=
        Nat.card_congr eQuotient.toEquiv
      _ = (n : ℕ) ^ r := by
        rw [Nat.card_congr eG.toEquiv, Nat.card_pi]
        simp
  have hPLe : P ≤ Delta :=
    nthPowerSubgroup_le_sUnitLocalPowerKernel
      (K := K) n S' T
  have hRel :
      P.relIndex Delta = (n : ℕ) ^ r := by
    change
      Nat.card
          (Delta ⧸
            sUnitLocalPowerKernelNthPowers
              (K := K) n S' T) =
        (n : ℕ) ^ r
    exact hDeltaCard
  have hPIndex :
      P.index =
        (n : ℕ) ^ totalPlaceCard (K := K) S' := by
    change
      Nat.card
          (SUnitGroup (K := K) S' ⧸
            (powMonoidHom (n : ℕ) :
              SUnitGroup (K := K) S' →*
                SUnitGroup (K := K) S').range) =
        (n : ℕ) ^ totalPlaceCard (K := K) S'
    exact
      card_sUnit_nthPowerQuotient
        (K := K) S' n hmu
  have hIndexFactor :
      (n : ℕ) ^ r * Delta.index =
        (n : ℕ) ^ totalPlaceCard (K := K) S' := by
    rw [← hRel, ← hPIndex]
    exact Subgroup.relIndex_mul_index hPLe
  have hr :
      r ≤ totalPlaceCard (K := K) S' :=
    galoisRank_le_totalPlaceCard_enlargedS
      (K := K) (Omega := Omega) E n hnOne hmu
      r eG S
  have hsplit :
      (n : ℕ) ^ totalPlaceCard (K := K) S' =
        (n : ℕ) ^ r *
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have hDeltaIndex :
      Delta.index =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) := by
    have hcancel :
        (n : ℕ) ^ r * Delta.index =
          (n : ℕ) ^ r *
            (n : ℕ) ^
              (totalPlaceCard (K := K) S' - r) :=
      hIndexFactor.trans hsplit
    exact
      Nat.eq_of_mul_eq_mul_left
        (pow_pos n.pos r) hcancel
  have hfker :
      f.ker = Delta := by
    change
      (sUnitLocalUnitPowerMap
        (K := K) n S' T hST).ker =
          sUnitLocalPowerKernel (K := K) n S' T
    exact
      sUnitLocalUnitPowerMap_ker
        (K := K) n S' T hST
  have hRangeCard :
      Nat.card rangeF =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) := by
    rw [← Subgroup.index_ker
      (G := SUnitGroup (K := K) S') (G' := LocalPowerTarget) f, hfker]
    exact hDeltaIndex
  have hLocalCard
      (w : T) :
      Nat.card
          ((w.1.adicCompletionIntegers K)ˣ ⧸
            (powMonoidHom (n : ℕ) :
              (w.1.adicCompletionIntegers K)ˣ →*
                (w.1.adicCompletionIntegers K)ˣ).range) =
        (n : ℕ) := by
    let F :=
      LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
        (Valued.v :
          Valuation (w.1.adicCompletion K)
            (WithZero (Multiplicative ℤ)))
    let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
    have hnu : Function.Surjective
        (Valued.v :
          Valuation (w.1.adicCompletion K)
            (WithZero (Multiplicative ℤ))) :=
      w.1.valuedAdicCompletion_surjective K
    have hw :
        w.1 ∈
          sUnitKummerPrimeSet
            (K := K) (Omega := Omega) E n hmu
            p v hp hv hn r eG S :=
      w.2
    rw [sUnitKummerPrimeSet, Finset.mem_image] at hw
    obtain ⟨i, _hi, hi⟩ := hw
    have hnGlobal :
        w.1.valuation K ((n : ℕ) : K) = 1 := by
      rw [← hi]
      exact
        sUnitKummerChosenBasePlaces_valuation_natCast_eq_one
          (K := K) (Omega := Omega) E n hmu
          p v hp hv hn r eG S i
    have hnatCast :
        (((n : ℕ) : K) : w.1.adicCompletion K) =
          ((n : ℕ) : w.1.adicCompletion K) := by
      change
        algebraMap K (w.1.adicCompletion K) ((n : ℕ) : K) =
          ((n : ℕ) : w.1.adicCompletion K)
      rw [map_natCast]
    have hnuN :
        Valued.v ((n : ℕ) : w.1.adicCompletion K) = 1 := by
      rw [← hnatCast,
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact hnGlobal
    have hnuNF :
        F.valuation ((n : ℕ) : w.1.adicCompletion K) = 1 := by
      dsimp only [F]
      unfold
        LocalFieldTheory.DiscreteValuationField.LocalField.ofWithZeroValuation
      unfold
        LocalFieldTheory.DiscreteValuationField.LocalField.coherentWithZeroMultiplicativeIntGroup
      exact hnuN
    have hpnd :
        ¬ F.residueCharacteristic ∣ (n : ℕ) := by
      rw [←
        F.valuation_natCast_lt_one_iff_residueCharacteristic_dvd]
      rw [hnuNF]
      exact lt_irrefl 1
    let :
        Fact
          (Nat.Coprime (n : ℕ)
            F.residueCharacteristic) :=
      ⟨(F.residueCharacteristic_prime.coprime_iff_not_dvd.mpr
        hpnd).symm⟩
    let eValuationSubringUnits :
        F.valuationSubringˣ ≃*
          (w.1.adicCompletionIntegers K)ˣ := by
      exact MulEquiv.refl ((w.1.adicCompletionIntegers K)ˣ)
    have hindexPackaged :
        Nat.card
            (F.valuationSubringˣ ⧸
              (powMonoidHom (n : ℕ) :
                F.valuationSubringˣ →* F.valuationSubringˣ).range) =
          Nat.card
            ((powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).ker) := by
      simpa only [F] using
        LocalFieldTheory.DiscreteValuationField.LocalField.mixed_unitIndex_of_coprime
          (Valued.v :
            Valuation (w.1.adicCompletion K)
              (WithZero (Multiplicative ℤ)))
          hnu (n := (n : ℕ))
    have hindex :
        Nat.card
            ((w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range) =
          Nat.card
            ((powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).ker) := by
      calc
        Nat.card
            ((w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range) =
            Nat.card
              (F.valuationSubringˣ ⧸
                (powMonoidHom (n : ℕ) :
                  F.valuationSubringˣ →* F.valuationSubringˣ).range) := by
          exact Nat.card_congr
            (LocalFieldTheory.nthPowerQuotientEquivOfMulEquiv
              (w.1.adicCompletionIntegers K)ˣ
              F.valuationSubringˣ
              (n : ℕ)
              eValuationSubringUnits.symm).toEquiv
        _ = Nat.card
              ((powMonoidHom (n : ℕ) :
                (w.1.adicCompletion K)ˣ →*
                  (w.1.adicCompletion K)ˣ).ker) :=
          hindexPackaged
    have hroots :
        Nat.card
            ((powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).ker) =
          (n : ℕ) := by
      rw [
        LocalFieldTheory.powMonoidHom_ker_units_eq_rootsOfUnity]
      obtain ⟨zeta, hzeta⟩ := hmu
      have hzetaPrimitive :
          IsPrimitiveRoot zeta (n : ℕ) :=
        (mem_primitiveRoots n.pos).mp hzeta
      exact
        (hzetaPrimitive.map_of_injective
          (algebraMap K
            (w.1.adicCompletion K)).injective).card_rootsOfUnity
    simpa only [hroots] using hindex
  have hTcard :
      T.card =
        sUnitKummerPrimeCount
          (K := K) E n hmu r S :=
    sUnitKummerPrimeSet_card
      (K := K) (Omega := Omega) E n hmu
      p v hp hv hn r eG S
  have hTargetCard :
      Nat.card
          (∀ w : T,
            (w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range) =
        (n : ℕ) ^
          (totalPlaceCard (K := K) S' - r) := by
    rw [Nat.card_pi]
    calc
      (∏ w : T,
          Nat.card
            ((w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range)) =
          ∏ _w : T, (n : ℕ) := by
        apply Finset.prod_congr rfl
        intro w _
        exact hLocalCard w
      _ = (n : ℕ) ^ T.card := by
        simp
      _ =
          (n : ℕ) ^
            (totalPlaceCard (K := K) S' - r) := by
        rw [hTcard]
        rfl
  let : Finite rangeF :=
    Nat.finite_of_card_ne_zero (by
      rw [hRangeCard]
      exact pow_ne_zero _ n.ne_zero)
  have hRangeTop :
      rangeF = ⊤ :=
    Subgroup.eq_top_of_card_eq rangeF
      (hRangeCard.trans hTargetCard.symm)
  exact
    (MonoidHom.range_eq_top
      (G := SUnitGroup (K := K) S') (N := LocalPowerTarget) (f := f)).mp hRangeTop

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdelePowerLocalUnitNormContainment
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
# Norm containment for idele power-local-unit subgroups

This module packages the finite-place local norm conditions and proves the
global norm containment and principal-intersection identity used in the
idele-class norm-index argument.
-/

open scoped NumberField Classical NNReal IsMulCommutative
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open HilbertRamification
open KummerTheory
open LocalFieldTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type*} [Field K] [NumberField K]

/-- Ideles whose components at the finite places of `S` are local norms
from the chosen localizations of `L / K`. -/
def finitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleGroup K) :=
  ⨅ v : ↥S,
    (_root_.chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v.1).comap
        (IdeleGroup.finiteComponent v.1)

/-- Elementwise form of the finite family of local norm conditions. -/
theorem mem_finitePlaceLocalNormCondition_iff
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : IdeleGroup K) :
    a ∈ finitePlaceLocalNormCondition
        (K := K) (L := L) S ↔
      ∀ v : ↥S,
        IdeleGroup.finiteComponent v.1 a ∈
          _root_.chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v.1 := by
  simp [finitePlaceLocalNormCondition]

/-- At every finite place in `S`, the `n`-power condition defining
`h(S,T)` implies the actual local norm condition for an exponent-`n`
Kummer extension. -/
theorem idelePowerLocalUnitSubgroup_le_finitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      finitePlaceLocalNormCondition
        (K := K) (L := L) S := by
  intro a ha
  rw [mem_finitePlaceLocalNormCondition_iff]
  intro v
  apply
    nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) n r eG v.1
  exact
    ((mem_idelePowerLocalUnitSubgroup_iff
      (K := K) n S T a).mp ha).2.1 v.1 v.2

/-- The finite components of `h(S,T)` at `S ∪ T` are actual local norms:
at `S` this follows from the exponent-`n` Galois structure, while at `T`
it follows from complete splitting. -/
theorem idelePowerLocalUnitSubgroup_le_unionLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT :
      ∀ v, v ∈ T →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      finitePlaceLocalNormCondition
        (K := K) (L := L) (S ∪ T) := by
  intro a ha
  rw [mem_finitePlaceLocalNormCondition_iff]
  intro v
  rcases Finset.mem_union.mp v.2 with hvS | hvT
  · apply
      nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) n r eG v.1
    exact
      ((mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S T a).mp ha).2.1 v.1 hvS
  · rw [
      _root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
        (K := K) (L := L) v.1 (hT v.1 hvT)]
    exact Subgroup.mem_top _

/-- The simultaneous local norm condition at every finite place. -/
def allFinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    Subgroup (IdeleGroup K) :=
  ⨅ v : HeightOneSpectrum (𝓞 K),
    (_root_.chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v).comap
        (IdeleGroup.finiteComponent v)

/-- Under the concrete splitting and unramifiedness conditions, every finite
component of `h(S,T)` is an actual local norm. -/
theorem idelePowerLocalUnitSubgroup_le_allFinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (hT :
      ∀ v, v ∈ T →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (hAway :
      ∀ v, v ∉ S ∪ T →
        _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      allFinitePlaceLocalNormCondition
        (K := K) (L := L) := by
  intro a ha
  rw [allFinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  by_cases hv : v ∈ S ∪ T
  · rcases Finset.mem_union.mp hv with hvS | hvT
    · apply
        nthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) n r eG v
      exact
        ((mem_idelePowerLocalUnitSubgroup_iff
          (K := K) n S T a).mp ha).2.1 v hvS
    · rw [
        _root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
          (K := K) (L := L) v (hT v hvT)]
      exact Subgroup.mem_top _
  · apply
      _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v (hAway v hv)
    exact
      ((mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S T a).mp ha).2.2 v hv

/-- Every global relative-idele norm satisfies all of the actual
finite-place local norm conditions. -/
theorem relativeIdeleNorm_range_le_allFinitePlaceLocalNormCondition
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] :
    (RelativeIdeleGroup.norm K L).range ≤
      allFinitePlaceLocalNormCondition
        (K := K) (L := L) := by
  rintro a ⟨b, rfl⟩
  rw [allFinitePlaceLocalNormCondition]
  apply Subgroup.mem_iInf.mpr
  intro v
  exact
    _root_.relativeIdeleNorm_finiteComponent_mem_chosenLocalNormSubgroup
      (K := K) (L := L) v b

/-- Equality between the power/local-unit subgroup and the everywhere-local
norm condition for the Kummer-selected prime set.  Starting from an arbitrary
prescribed finite set `S`, the construction first adjoins a sufficiently large
idelic support and the support of the exponent, then performs the chosen
finite Kummer-radical enlargement before choosing `T`. -/
theorem
    principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowersInField_sUnitKummerPrimeSet
    {K : Type} [Field K] [NumberField K]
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
    principalIdelePowerLocalUnitSubgroup (K := K) n S' T =
      sUnitNthPowersInField (K := K) n (S' ∪ T) := by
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
    principalIdelePowerLocalUnitSubgroup (K := K) n S' T =
      sUnitNthPowersInField (K := K) n (S' ∪ T)
  have hSurj :
      Function.Surjective
        (sUnitLocalUnitPowerMap (K := K) n S' T hST) := by
    simpa only [S', T, hST] using
      sUnitLocalUnitPowerMap_sUnitKummerPrimeSet_surjective
        (K := K) (Omega := Omega) E n hmu
        p v hp hv hn r eG S₀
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
  have hLarge :
      IdeleGroup.supportedAt
            (K := K) (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
          IdeleGroup.principalSubgroup K =
        ⊤ := by
    simpa only [S'] using
      supportedAt_sup_principalSubgroup_eq_top_of_enlargeByRadicalSupport
        (K := K) (L := E) n hmu S₀ hS₀
  apply le_antisymm
  · intro b hb
    have hbData :=
      (mem_idelePowerLocalUnitSubgroup_iff
        (K := K) n S' T
        (IdeleGroup.principalIdele K b)).mp hb
    have hbSUnit :
        b ∈ SUnitGroup (K := K) (S' ∪ T) :=
      principalIdelePowerLocalUnitSubgroup_le_sUnitGroup
        (K := K) n S' T hb
    let M :=
      KummerTheory.chosenSimpleKummerExtension K n hnK b
    let : FiniteDimensional K M :=
      KummerTheory.chosenSimpleKummerExtension_finiteDimensional
        K n hnK b
    let : IsAbelianGalois K M :=
      KummerTheory.chosenSimpleKummerExtension_isAbelianGalois
        K n hnK hmu b
    let : NumberField M :=
      NumberField.of_module_finite K M
    let : (RelativeIdeleGroup.principalSubgroup K M).Normal :=
      ⟨fun n hn g => by
        have hconj : g * n * g⁻¹ = n := by
          rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
        rwa [hconj]⟩
    have hSplitS :
        ∀ w : HeightOneSpectrum (𝓞 K), w ∈ S' →
          _root_.FinitePlaceSplitsCompletely
            (K := K) (L := M) w := by
      intro w hw
      have hbLocal := hbData.2.1 w hw
      have hprincipal :
          IdeleGroup.finiteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K (w.adicCompletion K)).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hInfiniteTop :
        ∀ w : InfinitePlace K,
          _root_.infiniteTensorNormSubgroup
            (K := K) (L := M) w = ⊤ := by
      intro w
      have hbLocal := hbData.1 w
      have hprincipal :
          IdeleGroup.infiniteComponent w
              (IdeleGroup.principalIdele K b) =
            Units.map
              (algebraMap K w.Completion).toMonoidHom b := by
        apply Units.ext
        rfl
      rw [hprincipal] at hbLocal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup
          (K := K) n hnK hmu b w hbLocal
    have hAway :
        ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S' ∪ T →
          _root_.ChosenFinitePlaceIsUnramified
            (K := K) (L := M) w := by
      intro w hw
      have hbVal :
          w.valuation K (b : K) = 1 :=
        (mem_SUnitGroup_iff
          (K := K) (S' ∪ T) b).mp hbSUnit w hw
      have hwS' : w ∉ S' := by
        intro hwS'
        exact hw (Finset.mem_union_left T hwS')
      have hwSupport :
          w ∉ chosenUnitFiniteSupport (K := K) nUnit := by
        intro hwSupport
        apply hwS'
        exact
          subset_enlargeByFiniteKummerRadicalSupport
            (K := K) (L := E) n hmu S₀
            (Finset.mem_union_right _ hwSupport)
      have hnUnitVal :
          w.valuation K (nUnit : K) = 1 :=
        (mem_SUnitGroup_iff
          (K := K)
          (chosenUnitFiniteSupport (K := K) nUnit) nUnit).mp
            (mem_sUnitGroup_chosenUnitFiniteSupport
              (K := K) nUnit)
            w hwSupport
      have hnVal :
          w.valuation K ((n : ℕ) : K) = 1 := by
        change w.valuation K ((n : ℕ) : K) = 1 at hnUnitVal
        exact hnUnitVal
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
          (K := K) n hnK hmu b w hbVal hnVal
    have hNormTop :
        (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range = ⊤ := by
      apply top_unique
      intro c _
      obtain ⟨a, rfl⟩ :=
        QuotientGroup.mk'_surjective
          (IdeleGroup.principalSubgroup K) c
      have ha :
          a ∈
            IdeleGroup.supportedAt
                (K := K)
                (S' : Set (HeightOneSpectrum (𝓞 K))) ⊔
              IdeleGroup.principalSubgroup K := by
        rw [hLarge]
        exact Subgroup.mem_top a
      rcases Subgroup.mem_sup.mp ha with
        ⟨u, hu, q, hq, huq⟩
      have hT_not_mem_S (w : T) : w.1 ∉ S' := by
        intro hwS
        exact (Finset.disjoint_left.mp hST) hwS w.2
      let uLocalUnit (w : T) :
          (w.1.adicCompletionIntegers K)ˣ :=
        (w.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
          ⟨IdeleGroup.finiteComponent w.1 u,
            (IdeleGroup.mem_supportedAt_iff
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K))) u).mp
                hu w.1 (by simpa using hT_not_mem_S w)⟩
      let target :
          ∀ w : T,
            (w.1.adicCompletionIntegers K)ˣ ⧸
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range :=
        fun w =>
          QuotientGroup.mk'
            (powMonoidHom (n : ℕ) :
              (w.1.adicCompletionIntegers K)ˣ →*
                (w.1.adicCompletionIntegers K)ˣ).range
            (uLocalUnit w)
      obtain ⟨s, hs⟩ := hSurj target
      have hsSupported :
          IdeleGroup.principalIdele K (s : Kˣ) ∈
            IdeleGroup.supportedAt
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K))) :=
        (_root_.principalIdele_mem_supportedAt_iff_sUnit
          (L := K) S' (s : Kˣ)).2 s.2
      let sLocalUnit (w : T) :
          (w.1.adicCompletionIntegers K)ˣ :=
        (w.1.adicCompletionIntegers K).toSubmonoid.unitsEquivUnitsType
          ⟨IdeleGroup.finiteComponent w.1
              (IdeleGroup.principalIdele K (s : Kˣ)),
            (IdeleGroup.mem_supportedAt_iff
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K)))
              (IdeleGroup.principalIdele K (s : Kˣ))).mp
                hsSupported w.1 (by simpa using hT_not_mem_S w)⟩
      let d : IdeleGroup K :=
        u * (IdeleGroup.principalIdele K (s : Kˣ))⁻¹
      have hdSupported :
          d ∈
            IdeleGroup.supportedAt
              (K := K)
              (S' : Set (HeightOneSpectrum (𝓞 K))) := by
        dsimp only [d]
        exact
          (IdeleGroup.supportedAt
            (K := K)
            (S' : Set (HeightOneSpectrum (𝓞 K)))).mul_mem
              hu
              ((IdeleGroup.supportedAt
                (K := K)
                (S' : Set (HeightOneSpectrum (𝓞 K)))).inv_mem
                  hsSupported)
      have hTpower (w : T) :
          IdeleGroup.finiteComponent w.1 d ∈
            (powMonoidHom (n : ℕ) :
              (w.1.adicCompletion K)ˣ →*
                (w.1.adicCompletion K)ˣ).range := by
        have hw := congrFun hs w
        change
          QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range
              (sLocalUnit w) =
            QuotientGroup.mk'
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range
              (uLocalUnit w) at hw
        have hIntegerPower :
            uLocalUnit w / sLocalUnit w ∈
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletionIntegers K)ˣ →*
                  (w.1.adicCompletionIntegers K)ˣ).range :=
          (QuotientGroup.eq_iff_div_mem).mp hw.symm
        let toField :
            (w.1.adicCompletionIntegers K)ˣ →*
              (w.1.adicCompletion K)ˣ :=
          Units.map
            (w.1.adicCompletionIntegers K).subtype.toMonoidHom
        obtain ⟨z, hz⟩ := hIntegerPower
        have hFieldPower :
            toField (uLocalUnit w / sLocalUnit w) ∈
              (powMonoidHom (n : ℕ) :
                (w.1.adicCompletion K)ˣ →*
                  (w.1.adicCompletion K)ˣ).range := by
          refine ⟨toField z, ?_⟩
          change
            (toField z) ^ (n : ℕ) =
              toField (uLocalUnit w / sLocalUnit w)
          simpa only [powMonoidHom_apply, map_pow] using
            congrArg toField hz
        have huToField :
            toField (uLocalUnit w) =
              IdeleGroup.finiteComponent w.1 u := by
          apply Units.ext
          rfl
        have hsToField :
            toField (sLocalUnit w) =
              IdeleGroup.finiteComponent w.1
                (IdeleGroup.principalIdele K (s : Kˣ)) := by
          apply Units.ext
          rfl
        simpa only [d, div_eq_mul_inv, map_mul, map_inv,
          huToField, hsToField] using hFieldPower
      have hInfinite :
          ∀ w : InfinitePlace K,
            IdeleGroup.infiniteComponent w d ∈
              _root_.infiniteTensorNormSubgroup
                (K := K) (L := M) w := by
        intro w
        rw [hInfiniteTop w]
        exact Subgroup.mem_top _
      have hFinite :
          ∀ w : HeightOneSpectrum (𝓞 K),
            IdeleGroup.finiteComponent w d ∈
              (localTensorNorm
                (K := K) (L := M) w).range := by
        intro w
        rw [
          _root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
            (K := K) (L := M) w]
        by_cases hwS : w ∈ S'
        · rw [
            _root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
              (K := K) (L := M) w (hSplitS w hwS)]
          exact Subgroup.mem_top _
        · by_cases hwT : w ∈ T
          · have hle :
                (powMonoidHom (n : ℕ) :
                    (w.adicCompletion K)ˣ →*
                      (w.adicCompletion K)ˣ).range ≤
                  _root_.chosenFinitePlaceLocalNormSubgroup
                    (K := K) (L := M) w := by
              simpa only [M] using
                chosenSimpleKummerNthPowerSubgroup_le_chosenFinitePlaceLocalNormSubgroup
                  (K := K) n hnK hmu b w
            exact hle (hTpower ⟨w, hwT⟩)
          · have hwAway : w ∉ S' ∪ T := by
              intro hw
              rcases Finset.mem_union.mp hw with hw | hw
              · exact hwS hw
              · exact hwT hw
            apply
              _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
                (K := K) (L := M) w (hAway w hwAway)
            exact
              (IdeleGroup.mem_supportedAt_iff
                (K := K)
                (S' : Set (HeightOneSpectrum (𝓞 K))) d).mp
                  hdSupported w (by simpa using hwS)
      have hdNorm :
          d ∈ (RelativeIdeleGroup.norm K M).range :=
        (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms
          (K := K) (L := M) d).2
            ⟨hInfinite, hFinite⟩
      obtain ⟨z, hz⟩ := hdNorm
      refine
        ⟨QuotientGroup.mk'
            (RelativeIdeleGroup.principalSubgroup K M) z, ?_⟩
      rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hz]
      change
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) d =
          QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a
      have hqOne :
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K) q = 1 :=
        (QuotientGroup.eq_one_iff q).mpr hq
      have hsOne :
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (IdeleGroup.principalIdele K (s : Kˣ)) =
            1 :=
        (QuotientGroup.eq_one_iff
          (IdeleGroup.principalIdele K (s : Kˣ))).mpr
            ⟨(s : Kˣ), rfl⟩
      change
        QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (u * (IdeleGroup.principalIdele K (s : Kˣ))⁻¹) =
          QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a
      rw [← huq, map_mul, map_inv, hsOne, map_mul, hqOne]
      simp
    let : IsCyclic (M ≃ₐ[K] M) := by
      simpa only [M] using
        KummerTheory.chosenSimpleKummerExtension_isCyclic
          K n hnK hmu b
    obtain ⟨sigma, hsigma⟩ :=
      IsCyclic.exists_generator (α := M ≃ₐ[K] M)
    have hLower :
        Module.finrank K M ≤
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index :=
      Cohomology.finrank_le_ideleClassNorm_index
        (K := K) (L := M) sigma hsigma
    have hDegreeLe :
        Module.finrank K M ≤ 1 := by
      simpa only [hNormTop, Subgroup.index_top] using hLower
    have hDegree :
        Module.finrank K M = 1 :=
      le_antisymm hDegreeLe Module.finrank_pos
    have hAlgMap :
        Function.Bijective (algebraMap K M) :=
      (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp
        hDegree
    let beta : Mˣ :=
      KummerTheory.chosenSimpleKummerRootUnit K n hnK b
    have hbeta :
        beta ^ (n : ℕ) =
          Units.map (algebraMap K M).toMonoidHom b := by
      simpa only [M, beta] using
        KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK b
    obtain ⟨x, hx⟩ :=
      hAlgMap.2 (beta : M)
    have hx_ne : x ≠ 0 := by
      intro hx_zero
      apply beta.ne_zero
      calc
        (beta : M) = algebraMap K M x := hx.symm
        _ = 0 := by rw [hx_zero, map_zero]
    let xUnit : Kˣ :=
      Units.mk0 x hx_ne
    have hbPower :
        b ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
      apply
        (MonoidHom.mem_range
          (G := Kˣ)).mpr
      refine ⟨xUnit, ?_⟩
      rw [powMonoidHom_apply]
      apply Units.ext
      apply (algebraMap K M).injective
      change
        algebraMap K M (x ^ (n : ℕ)) =
          algebraMap K M (b : K)
      calc
        algebraMap K M (x ^ (n : ℕ)) =
            (beta : M) ^ (n : ℕ) := by
          rw [map_pow, hx]
        _ = algebraMap K M (b : K) := by
          simpa using congrArg Units.val hbeta
    exact
      (mem_sUnitNthPowersInField_iff
        (K := K) n (S' ∪ T) b).2
          ⟨hbSUnit, hbPower⟩
  · exact
      sUnitNthPowersInField_le_principalIdelePowerLocalUnitSubgroup
        (K := K) n S' T


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.ArchimedeanPowerIndex
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Archimedean power indices in idele class quotients

This file defines the concrete idele-class subgroup attached to local power
conditions and computes its archimedean local indices.
-/

open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open KummerTheory

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- The subgroup `C_K(S,T) = h(S,T)Kˣ/Kˣ` inside the idele class
group. -/
def ideleClassPowerLocalUnitSubgroup
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (IdeleClassGroup K) :=
  (idelePowerLocalUnitSubgroup (K := K) n S T).map
    (QuotientGroup.mk' (IdeleGroup.principalSubgroup K))

/-- Elementwise form of `C_K(S,T)=h(S,T)Kˣ/Kˣ`. -/
theorem mem_ideleClassPowerLocalUnitSubgroup_iff
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (c : IdeleClassGroup K) :
    c ∈ ideleClassPowerLocalUnitSubgroup (K := K) n S T ↔
      ∃ a : IdeleGroup K,
        a ∈ idelePowerLocalUnitSubgroup (K := K) n S T ∧
          QuotientGroup.mk' (IdeleGroup.principalSubgroup K) a = c := by
  rfl

/-- The quotient whose cardinality is the index
`[C_K : C_K(S,T)]`. -/
abbrev IdeleClassPowerLocalUnitQuotient
    (n : ℕ+)
    (S T : Finset (HeightOneSpectrum (𝓞 K))) :=
  IdeleClassGroup K ⧸
    ideleClassPowerLocalUnitSubgroup (K := K) n S T

omit [NumberField K] in
/-- If the exponent is even, or the place is complex, every local
`n`-th power is positive in the archimedean sense. -/
theorem nthPowerSubgroup_le_infinitePositiveSubgroup
    (n : ℕ+)
    (w : InfinitePlace K)
    (harch : Even (n : ℕ) ∨ ¬ w.IsReal) :
    (powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range ≤
      RayClass.infinitePositiveSubgroup w := by
  intro x hx
  obtain ⟨y, hy⟩ :=
    (MonoidHom.mem_range
      (G := w.Completionˣ)).mp hx
  rw [powMonoidHom_apply] at hy
  subst x
  rw [RayClass.mem_infinitePositiveSubgroup_iff]
  intro hw
  rcases harch with hnEven | hwNotReal
  · rcases hnEven with ⟨m, hm⟩
    let emb :=
      NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
    have hyne : emb (y : w.Completion) ≠ 0 := by
      intro hzero
      apply y.ne_zero
      apply emb.injective
      simp at hzero
    change 0 < emb (((y ^ (n : ℕ) : w.Completionˣ) : w.Completion))
    rw [Units.val_pow_eq_pow_val, map_pow, hm, pow_add, ← pow_two]
    exact sq_pos_of_ne_zero (pow_ne_zero m hyne)
  · exact False.elim (hwNotReal hw)

/-- The sign of a unit at a real infinite place. -/
def realInfinitePlaceSignHom
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    w.Completionˣ →* SignTypeˣ :=
  (Units.map
      (signHom : ℝ →*₀ SignType).toMonoidHom).comp
    (Units.mapEquiv
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        hw).toMulEquiv).toMonoidHom

omit [NumberField K] in
/-- The positive subgroup at a real infinite place is exactly the kernel
of the sign homomorphism. -/
theorem realInfinitePlaceSignHom_ker
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    (realInfinitePlaceSignHom w hw).ker =
      RayClass.infinitePositiveSubgroup w := by
  ext x
  change
    realInfinitePlaceSignHom w hw x = 1 ↔
      x ∈ RayClass.infinitePositiveSubgroup w
  rw [RayClass.mem_infinitePositiveSubgroup_iff]
  constructor
  · intro hx hw'
    have hxval := congrArg Units.val hx
    have hxsign :
        SignType.sign
          (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
            hw (x : w.Completion)) =
          1 := by
      simpa [realInfinitePlaceSignHom] using hxval
    have hproof : hw' = hw := Subsingleton.elim _ _
    subst hproof
    exact sign_eq_one_iff.mp hxsign
  · intro hx
    have hxsign :
        SignType.sign
            (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
              hw (x : w.Completion)) =
          1 :=
      sign_eq_one_iff.mpr (hx hw)
    apply Units.ext
    simpa [realInfinitePlaceSignHom] using hxsign

omit [NumberField K] in
/-- Both signs occur at a real infinite place. -/
theorem realInfinitePlaceSignHom_surjective
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    Function.Surjective (realInfinitePlaceSignHom w hw) := by
  let eu : w.Completionˣ ≃* ℝˣ :=
    Units.mapEquiv
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        hw).toMulEquiv
  intro s
  cases hs : (s : SignType) with
  | zero =>
      exact False.elim (s.ne_zero hs)
  | neg =>
      refine ⟨eu.symm (-1), ?_⟩
      apply Units.ext
      simp [realInfinitePlaceSignHom, eu, hs]
  | pos =>
      refine ⟨eu.symm 1, ?_⟩
      apply Units.ext
      simp [realInfinitePlaceSignHom, eu, hs]

/-- The quotient by positive units at a real place is its two-element
sign group. -/
noncomputable def realInfinitePositiveQuotientEquivSign
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    w.Completionˣ ⧸ RayClass.infinitePositiveSubgroup w ≃*
      SignTypeˣ := by
  rw [← realInfinitePlaceSignHom_ker w hw]
  exact
    QuotientGroup.quotientKerEquivOfSurjective
      (realInfinitePlaceSignHom w hw)
      (realInfinitePlaceSignHom_surjective w hw)

omit [NumberField K] in
/-- The positive-unit quotient at a real place has order two. -/
theorem card_realInfinitePositiveQuotient
    (w : InfinitePlace K)
    (hw : w.IsReal) :
    Nat.card
        (w.Completionˣ ⧸
          RayClass.infinitePositiveSubgroup w) =
      2 := by
  calc
    Nat.card
        (w.Completionˣ ⧸
          RayClass.infinitePositiveSubgroup w) =
        Nat.card SignTypeˣ :=
      Nat.card_congr
        (realInfinitePositiveQuotientEquivSign w hw).toEquiv
    _ = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide

omit [NumberField K] in
/-- In the even-real or complex cases, the local power subgroup is
exactly the usual archimedean positive subgroup. -/
theorem nthPowerSubgroup_eq_infinitePositiveSubgroup
    (n : ℕ+)
    (w : InfinitePlace K)
    (harch : Even (n : ℕ) ∨ ¬ w.IsReal) :
    (powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range =
      RayClass.infinitePositiveSubgroup w := by
  apply le_antisymm
  · exact
      nthPowerSubgroup_le_infinitePositiveSubgroup
        n w harch
  · intro x hx
    obtain ⟨y, hy⟩ :=
      _root_.exists_infinitePositiveSubgroup_nthRoot
        w (n : ℕ) n.pos x hx
    exact
      (MonoidHom.mem_range
        (G := w.Completionˣ)).mpr ⟨y, by
          rw [powMonoidHom_apply]
          exact hy⟩

omit [NumberField K] in
/-- At a real place an odd power map on local units is surjective. -/
theorem nthPowerSubgroup_eq_top_of_real_odd
    (n : ℕ+)
    (w : InfinitePlace K)
    (hw : w.IsReal)
    (hn : Odd (n : ℕ)) :
    (powMonoidHom (n : ℕ) :
        w.Completionˣ →* w.Completionˣ).range =
      ⊤ := by
  apply top_unique
  intro x hx
  apply
    (MonoidHom.mem_range
      (G := w.Completionˣ)).mpr
  let emb :=
    NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
  have hx0 : emb (x : w.Completion) ≠ 0 := by
    intro hzero
    apply x.ne_zero
    simp at hzero
  by_cases hxpos : 0 < emb (x : w.Completion)
  · have hxPositive :
        x ∈ RayClass.infinitePositiveSubgroup w := by
      rw [RayClass.mem_infinitePositiveSubgroup_iff]
      intro hw'
      have hproof : hw' = hw := Subsingleton.elim _ _
      subst hproof
      exact hxpos
    obtain ⟨y, hy⟩ :=
      _root_.exists_infinitePositiveSubgroup_nthRoot
        w (n : ℕ) n.pos x hxPositive
    exact ⟨y, by
      rw [powMonoidHom_apply]
      exact hy⟩
  · have hxneg : emb (x : w.Completion) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hxpos) hx0
    have hnegPositive :
        -x ∈ RayClass.infinitePositiveSubgroup w := by
      rw [RayClass.mem_infinitePositiveSubgroup_iff]
      intro hw'
      have hproof : hw' = hw := Subsingleton.elim _ _
      subst hproof
      change 0 < emb ((-x : w.Completionˣ) : w.Completion)
      simp [hxneg]
    obtain ⟨y, hy⟩ :=
      _root_.exists_infinitePositiveSubgroup_nthRoot
        w (n : ℕ) n.pos (-x) hnegPositive
    refine ⟨-y, ?_⟩
    rw [powMonoidHom_apply, hn.neg_pow, hy]
    simp

omit [NumberField K] in
/-- The archimedean factor in the local power-index product: it is `2`
exactly for an even exponent at a real place, and `1` otherwise. -/
theorem card_infinitePlace_nthPowerQuotient
    (n : ℕ+)
    (w : InfinitePlace K) :
    Nat.card
        (w.Completionˣ ⧸
          (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range) =
      if w.IsReal ∧ Even (n : ℕ) then 2 else 1 := by
  classical
  by_cases hw : w.IsReal
  · by_cases hn : Even (n : ℕ)
    · rw [
        nthPowerSubgroup_eq_infinitePositiveSubgroup
          n w (Or.inl hn)]
      simpa [hw, hn] using
        card_realInfinitePositiveQuotient w hw
    · have hodd : Odd (n : ℕ) :=
        (Nat.even_or_odd (n : ℕ)).resolve_left hn
      rw [nthPowerSubgroup_eq_top_of_real_odd n w hw hodd]
      let :
          Subsingleton
            (w.Completionˣ ⧸ (⊤ : Subgroup w.Completionˣ)) :=
        QuotientGroup.subsingleton_quotient_top
      simp [hw, hn]
  · have hpower :
        (powMonoidHom (n : ℕ) :
            w.Completionˣ →* w.Completionˣ).range =
          RayClass.infinitePositiveSubgroup w :=
      nthPowerSubgroup_eq_infinitePositiveSubgroup
        n w (Or.inr hw)
    have hpositive :
        RayClass.infinitePositiveSubgroup w = ⊤ := by
      ext x
      simp [RayClass.mem_infinitePositiveSubgroup_iff, hw]
    rw [hpower, hpositive]
    let :
        Subsingleton
          (w.Completionˣ ⧸ (⊤ : Subgroup w.Completionˣ)) :=
      QuotientGroup.subsingleton_quotient_top
    simp [hw]


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.NormContainment
section





















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


















set_option autoImplicit false

/-!
# Norm containment for idele power-local-unit subgroups

This file proves that the concrete local-condition subgroup lies in the global
idele norm range, and descends that inclusion to idele classes.
-/

open scoped NumberField Classical NNReal ValuativeRel TensorProduct
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The idele norm inclusion `h(S,T) ⊆ N_{L/K} I_L`. -/
theorem idelePowerLocalUnitSubgroup_le_relativeIdeleNorm_range
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (harch :
      Even (n : ℕ) ∨
        ∀ w : InfinitePlace K, ¬ w.IsReal)
    (hT :
      ∀ v, v ∈ T →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (hAway :
      ∀ v, v ∉ S ∪ T →
        _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    idelePowerLocalUnitSubgroup (K := K) n S T ≤
      (RelativeIdeleGroup.norm K L).range := by
  intro a ha
  rw [_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms]
  constructor
  · intro w
    apply
      _root_.infinitePositiveSubgroup_le_infiniteTensorNormSubgroup
        (K := K) (L := L) w
    apply
      nthPowerSubgroup_le_infinitePositiveSubgroup
        (K := K) n w
    · exact harch.imp_right (fun h => h w)
    · exact
        ((mem_idelePowerLocalUnitSubgroup_iff
          (K := K) n S T a).mp ha).1 w
  · intro v
    rw [
      _root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup]
    have hall :=
      idelePowerLocalUnitSubgroup_le_allFinitePlaceLocalNormCondition
        (K := K) (L := L) n r eG S T hT hAway ha
    exact Subgroup.mem_iInf.mp hall v

/-- The induced norm inclusion on idele class groups:
`N_{L/K} C_L ⊇ C_K(S,T)`. -/
theorem ideleClassPowerLocalUnitSubgroup_le_ideleClassNorm_range
    (n : ℕ+) (r : ℕ)
    (eG :
      (L ≃ₐ[K] L) ≃*
        (Fin r → Multiplicative (ZMod (n : ℕ))))
    (S T : Finset (HeightOneSpectrum (𝓞 K)))
    (harch :
      Even (n : ℕ) ∨
        ∀ w : InfinitePlace K, ¬ w.IsReal)
    (hT :
      ∀ v, v ∈ T →
        _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v)
    (hAway :
      ∀ v, v ∉ S ∪ T →
        _root_.ChosenFinitePlaceIsUnramified
          (K := K) (L := L) v) :
    ideleClassPowerLocalUnitSubgroup (K := K) n S T ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K L).range := by
  rintro c ⟨a, ha, rfl⟩
  obtain ⟨b, hb⟩ :=
    idelePowerLocalUnitSubgroup_le_relativeIdeleNorm_range
      (K := K) (L := L) n r eG S T harch hT hAway ha
  refine
    ⟨QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L) b, ?_⟩
  rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hb]


end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicLocalization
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
# Localized rational cyclotomic levels

This file identifies the algebraic localization of an actual finite
rational cyclotomic level with a cyclotomic extension of the completed
base.  The primitive root is the image of a genuine primitive root in
the global level under the canonical global-to-local map.
-/

open scoped NumberField
open NumberField IsDedekindDomain
open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

/-- A genuine primitive root in the actual `m`-th rational cyclotomic
level. -/
noncomputable def rationalCyclotomicLevelPrimitiveRoot
    (m : ℕ+) : KummerTheory.rationalCyclotomicLevel m :=
  Classical.choose
    (IsCyclotomicExtension.exists_isPrimitiveRoot
      (S := {(m : ℕ)})
      (n := (m : ℕ))
      ℚ (KummerTheory.rationalCyclotomicLevel m)
      (by simp) m.ne_zero)

/-- The finite adic absolute value of the rational base at `v`. -/
abbrev rationalCyclotomicAdicAbsoluteValue
    (v : HeightOneSpectrum (𝓞 ℚ)) :=
  HeightOneSpectrum.adicAbv ℚ v

/-- The chosen extension of the rational finite-place absolute value to
the actual `m`-th cyclotomic level. -/
noncomputable def rationalCyclotomicChosenFinitePlaceExtension
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    AbsoluteValueExtension
      (rationalCyclotomicAdicAbsoluteValue v)
      (KummerTheory.rationalCyclotomicLevel m) :=
  chosenFinitePlaceExtension
    (L := KummerTheory.rationalCyclotomicLevel m) v

/-- The canonical algebra structure on the selected extension completion
over the rational finite completion. -/
noncomputable instance rationalCyclotomicCompletionAlgebra
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicChosenFinitePlaceExtension m v).1.Completion :=
  AbsoluteValue.completionAlgebra
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2

/-- The actual algebraic localization of the rational cyclotomic level at `v`. -/
abbrev rationalCyclotomicLocalizedCompletion
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :=
  LocalizedCompletion
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v)

/-- The selected rational cyclotomic localization is finite over the finite completion. -/
noncomputable instance rationalCyclotomicLocalizedCompletionFinite
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    FiniteDimensional (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicLocalizedCompletion m v) :=
  localizedCompletionModuleFinite
    (rationalCyclotomicAdicAbsoluteValue v)
    (RayClass.adicAbv_isNontrivial v)
    (rationalCyclotomicChosenFinitePlaceExtension m v)

/-- The selected rational cyclotomic localization is algebraic over the finite completion. -/
noncomputable instance rationalCyclotomicLocalizedCompletionIsAlgebraic
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra.IsAlgebraic (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicLocalizedCompletion m v) :=
  AbsoluteValue.algebraicLocalization_isAlgebraic
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2

/-- The selected root in the actual rational cyclotomic level is
primitive of order `m`. -/
theorem rationalCyclotomicLevelPrimitiveRoot_isPrimitiveRoot
    (m : ℕ+) :
    IsPrimitiveRoot (rationalCyclotomicLevelPrimitiveRoot m)
      (m : ℕ) :=
  Classical.choose_spec
    (IsCyclotomicExtension.exists_isPrimitiveRoot
      (S := {(m : ℕ)})
      (n := (m : ℕ))
      ℚ (KummerTheory.rationalCyclotomicLevel m)
      (by simp) m.ne_zero)

section RationalGlobalToLocalized

theorem rationalCyclotomicLocalizedCompletion_charZero
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    CharZero (rationalCyclotomicLocalizedCompletion m v) :=
  charZero_of_injective_ringHom
    ((AbsoluteValue.toAlgebraicLocalization
      (rationalCyclotomicAdicAbsoluteValue v)
      (rationalCyclotomicChosenFinitePlaceExtension m v).1
      (rationalCyclotomicChosenFinitePlaceExtension m v).2).comp
      (algebraMap ℚ (KummerTheory.rationalCyclotomicLevel m))).injective

attribute [local instance] rationalCyclotomicLocalizedCompletion_charZero

/-- The actual global-to-local embedding of the selected rational
cyclotomic level, regarded as a rational algebra homomorphism. -/
noncomputable def rationalCyclotomicGlobalToLocalizedAlgHom
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    KummerTheory.rationalCyclotomicLevel m →ₐ[ℚ]
      rationalCyclotomicLocalizedCompletion m v :=
  (AbsoluteValue.toAlgebraicLocalization
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2).toRatAlgHom

/-- The named rational algebra homomorphism has the canonical
global-to-local ring homomorphism as its underlying map. -/
@[simp]
theorem rationalCyclotomicGlobalToLocalizedAlgHom_apply
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ))
    (x : KummerTheory.rationalCyclotomicLevel m) :
    rationalCyclotomicGlobalToLocalizedAlgHom m v x =
      AbsoluteValue.toAlgebraicLocalization
        (rationalCyclotomicAdicAbsoluteValue v)
        (rationalCyclotomicChosenFinitePlaceExtension m v).1
        (rationalCyclotomicChosenFinitePlaceExtension m v).2 x :=
  rfl

/-- The image of the selected global primitive root in the algebraic
localization at `v`. -/
noncomputable def rationalCyclotomicLocalizedPrimitiveRoot
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalCyclotomicLocalizedCompletion m v :=
  AbsoluteValue.toAlgebraicLocalization
    (rationalCyclotomicAdicAbsoluteValue v)
    (rationalCyclotomicChosenFinitePlaceExtension m v).1
    (rationalCyclotomicChosenFinitePlaceExtension m v).2
    (rationalCyclotomicLevelPrimitiveRoot m)

/-- The selected localized root is the actual global-to-local image of
the selected global primitive root. -/
@[simp]
theorem rationalCyclotomicGlobalToLocalizedAlgHom_primitiveRoot
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    rationalCyclotomicGlobalToLocalizedAlgHom m v
        (rationalCyclotomicLevelPrimitiveRoot m) =
      rationalCyclotomicLocalizedPrimitiveRoot m v :=
  rfl

/-- The localized global root remains primitive because the canonical
global-to-local homomorphism is injective. -/
theorem rationalCyclotomicLocalizedPrimitiveRoot_isPrimitiveRoot
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsPrimitiveRoot
      (rationalCyclotomicLocalizedPrimitiveRoot m v) (m : ℕ) := by
  exact
    (rationalCyclotomicLevelPrimitiveRoot_isPrimitiveRoot m).map_of_injective
      (rationalCyclotomicGlobalToLocalizedAlgHom m v).injective

end RationalGlobalToLocalized

/-- The selected primitive root generates the actual rational cyclotomic
level over `ℚ`. -/
theorem rationalCyclotomicLevelPrimitiveRoot_adjoin_eq_top
    (m : ℕ+) :
    IntermediateField.adjoin ℚ
        ({rationalCyclotomicLevelPrimitiveRoot m} :
          Set (KummerTheory.rationalCyclotomicLevel m)) =
      ⊤ := by
  let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  exact
    IntermediateField.adjoin_eq_top_of_algebra
      ℚ
      ({rationalCyclotomicLevelPrimitiveRoot m} :
        Set (KummerTheory.rationalCyclotomicLevel m))
      (IsCyclotomicExtension.adjoin_primitive_root_eq_top
        (rationalCyclotomicLevelPrimitiveRoot_isPrimitiveRoot m))

/-- The localized primitive root generates the whole algebraic
localization over the completed rational field. -/
theorem
    rationalCyclotomicLocalizedPrimitiveRoot_adjoin_eq_top
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IntermediateField.adjoin
        (rationalCyclotomicAdicAbsoluteValue v).Completion
        {rationalCyclotomicLocalizedPrimitiveRoot m v} =
      ⊤ := by
  let vQ := rationalCyclotomicAdicAbsoluteValue v
  let w := rationalCyclotomicChosenFinitePlaceExtension m v
  let hℚ :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := ℚ) w.1
  let : SMul ℚ w.1.Completion := hℚ.toSMul
  let : Algebra vQ.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vQ w.1 w.2
  let : Algebra ℚ (LocalizedCompletion vQ w) :=
    localizedCompletionGlobalAlgebra vQ w
  let : SMul ℚ (LocalizedCompletion vQ w) :=
    (localizedCompletionGlobalAlgebra vQ w).toSMul
  exact
    localizedCompletion_adjoin_image_eq_top_of_adjoin_eq_top
      vQ w (rationalCyclotomicLevelPrimitiveRoot m)
      (rationalCyclotomicLevelPrimitiveRoot_adjoin_eq_top m)

/-- The localized primitive root generates the same top subalgebra as its
intermediate-field closure.  This avoids reducing the two adjoin constructions. -/
theorem rationalCyclotomicLocalizedPrimitiveRoot_algebraAdjoin_eq_top
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Algebra.adjoin (rationalCyclotomicAdicAbsoluteValue v).Completion
      ({rationalCyclotomicLocalizedPrimitiveRoot m v} :
        Set (rationalCyclotomicLocalizedCompletion m v)) = ⊤ := by
  exact
    IntermediateField.adjoin_eq_top_iff.mp
      (show
        IntermediateField.adjoin
            (rationalCyclotomicAdicAbsoluteValue v).Completion
            {rationalCyclotomicLocalizedPrimitiveRoot m v} =
          ⊤
        from
          rationalCyclotomicLocalizedPrimitiveRoot_adjoin_eq_top
            m v)

/-- The algebraic localization of the actual `m`-th rational cyclotomic
level is itself a cyclotomic extension of the completed rational field. -/
theorem rationalCyclotomicLevel_localizedCompletion_isCyclotomicExtension
    (m : ℕ+) (v : HeightOneSpectrum (𝓞 ℚ)) :
    IsCyclotomicExtension {(m : ℕ)}
      (rationalCyclotomicAdicAbsoluteValue v).Completion
      (rationalCyclotomicLocalizedCompletion m v) := by
  let : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  let ζv : rationalCyclotomicLocalizedCompletion m v :=
    rationalCyclotomicLocalizedPrimitiveRoot m v
  have hζv : IsPrimitiveRoot ζv (m : ℕ) :=
    rationalCyclotomicLocalizedPrimitiveRoot_isPrimitiveRoot m v
  have hAdjoin :
      Algebra.adjoin (rationalCyclotomicAdicAbsoluteValue v).Completion
        ({ζv} : Set (rationalCyclotomicLocalizedCompletion m v)) = ⊤ := by
    simpa [ζv] using
      rationalCyclotomicLocalizedPrimitiveRoot_algebraAdjoin_eq_top m v
  exact
    IsCyclotomicExtension.equiv {(m : ℕ)}
      (rationalCyclotomicAdicAbsoluteValue v).Completion
      (Algebra.adjoin (rationalCyclotomicAdicAbsoluteValue v).Completion
        ({ζv} : Set (rationalCyclotomicLocalizedCompletion m v)))
      (h := hζv.adjoin_isCyclotomicExtension
        (rationalCyclotomicAdicAbsoluteValue v).Completion)
      ((Subalgebra.equivOfEq _ _ hAdjoin).trans Subalgebra.topEquiv)

end Reciprocity
end GlobalClassFieldTheory

end

end
