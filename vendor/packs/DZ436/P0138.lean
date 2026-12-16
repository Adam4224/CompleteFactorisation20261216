-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0053
public import DZ436.P0052
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import DZ436.P0129
public import DZ436.P0065
public import DZ436.P0080
public import DZ436.P0130
public import DZ436.P0110
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassPowerLocalUnitQuotient.FinitePlaceCompletionInstances
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Canonical structures on finite completions

This module installs the complete discrete valuation, characteristic-zero,
and finite residue-field structures used by finite-place class-field
arithmetic.
-/

open scoped NumberField ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory.ClassFieldAxiom

variable {K : Type} [Field K] [NumberField K]

/-- The distinguished valuation on a finite completion of a number field is
complete discrete. -/
noncomputable instance finitePlaceAdicCompletion_isCompleteDiscrete
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete
      (Valued.v :
        Valuation (v₀.adicCompletion K)
          (WithZero (Multiplicative ℤ))) where
  isRankOneDiscrete := inferInstance
  isAdicComplete :=
    ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete

/-- A finite completion of a number field has characteristic zero. -/
noncomputable instance finitePlaceAdicCompletion_charZero
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    CharZero (v₀.adicCompletion K) :=
  charZero_of_injective_algebraMap
    (algebraMap K (v₀.adicCompletion K)).injective

/-- The residue field of a finite completion of a number field is finite. -/
noncomputable instance finitePlaceAdicCompletion_residueFinite
    (v₀ : HeightOneSpectrum (𝓞 K)) :
    Finite
      (IsLocalRing.ResidueField
        (Valued.v :
          Valuation (v₀.adicCompletion K)
            (WithZero (Multiplicative ℤ))).valuationSubring) := by
  change Finite (Valued.ResidueField (v₀.adicCompletion K))
  exact _root_.finite_adicCompletion_residueField K v₀

end GlobalClassFieldTheory.ClassFieldAxiom

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitExtensionAction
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
# Galois actions on rational fixed-field idele classes

Naturality of the fixed-field comparison for automorphisms and the
finite-extension Galois action.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

/-- The fixed-part comparison intertwines an automorphism of a finite
rational intermediate field with any lift to the rational absolute
Galois group. -/
theorem rationalIdeleClassEquivFixed_action_coe
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ : E ≃ₐ[ℚ] E)
    (hστ : ∀ x : E,
      ((τ x : E) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : RelativeIdeleGroup.ClassGroup ℚ E) :
    rationalIdeleClassRepresentation.ρ σ
        (rationalIdeleClassEquivFixed E
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) c))).1 =
      (rationalIdeleClassEquivFixed E
        (Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) (τ • c)))).1 := by
  change
    Additive.ofMul
        (σ • rationalIntermediateIdeleClassToDirectLimit E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) c)) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) (τ • c)))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_conjugation
      E σ τ hστ c)

/-- The fixed-part idèle-class realization is natural under an
equivalence between two finite rational intermediate fields induced by
an automorphism of the rational separable closure. -/
theorem rationalIdeleClassEquivFixed_ambientAlgEquiv
    {E F : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ E] [FiniteDimensional ℚ F]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (e : E ≃ₐ[ℚ] F)
    (hσe : ∀ x : E,
      ((e x : F) : SeparableClosure ℚ) =
        σ (x : SeparableClosure ℚ))
    (c : IdeleClassGroup E) :
    rationalIdeleClassRepresentation.ρ σ
        (rationalIdeleClassEquivFixed E
          (Additive.ofMul c)).1 =
      (rationalIdeleClassEquivFixed F
        (Additive.ofMul (ideleClassCongr e c))).1 := by
  change
    Additive.ofMul
        (σ • rationalIntermediateIdeleClassToDirectLimit E c) =
      Additive.ofMul
        (rationalIntermediateIdeleClassToDirectLimit F
          (ideleClassCongr e c))
  exact congrArg Additive.ofMul
    (rationalIntermediateIdeleClassToDirectLimit_ambientAlgEquiv
      σ e hσe c)

private theorem relativeIdeleClassBaseChangeAddEquiv_apply
    (E : Type) [Field E] [NumberField E]
    (c : Additive (RelativeIdeleGroup.ClassGroup ℚ E)) :
    (MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))) c =
      Additive.ofMul
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) (Additive.toMul c)) := by
  rfl

/-- The relative fixed-field comparison has the same underlying direct-limit
class as the intermediate-field comparison from which it is transported. -/
private theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_coe
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    [FiniteDimensional ℚ
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)]
    [NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    (c : Additive
      (IdeleClassGroup
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK))) :
    (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
        K L hLK c).1 =
      (rationalIdeleClassEquivFixed
        ((abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ) c).1 := by
  rfl

private theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_baseChange_coe
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    [FiniteDimensional ℚ
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)]
    [NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    (c : Additive
      (RelativeIdeleGroup.ClassGroup ℚ
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK))) :
    (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
      ((MulEquiv.toAdditive
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ)
          (L := abstractRelativeFixedField
            ℚ (SeparableClosure ℚ) hLK))) c)).1 =
      (rationalIdeleClassEquivFixed
        ((abstractRelativeFixedField
          ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)
        (Additive.ofMul
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ)
            (L := abstractRelativeFixedField
              ℚ (SeparableClosure ℚ) hLK)
            (Additive.toMul c)))).1 := by
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let eFixed :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
  let eRelative :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  calc
    (eFixed (eRelative c)).1 =
        (rationalIdeleClassEquivFixed
          (E.restrictScalars ℚ) (eRelative c)).1 :=
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_coe
        K L hLK (eRelative c)
    _ = (rationalIdeleClassEquivFixed
          (E.restrictScalars ℚ)
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E) (Additive.toMul c)))).1 :=
      congrArg
        (fun d =>
          (rationalIdeleClassEquivFixed
            (E.restrictScalars ℚ) d).1)
        (relativeIdeleClassBaseChangeAddEquiv_apply E c)

private theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_action_baseChange_coe
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [FiniteDimensional ℚ
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    [FiniteDimensional ℚ
      ((abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK).restrictScalars ℚ)]
    [NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)]
    (σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)
    (τ₀ :
      abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK ≃ₐ[ℚ]
        abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)
    (hστ : ∀ y : abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK,
      ((τ₀ y : abstractRelativeFixedField
        ℚ (SeparableClosure ℚ) hLK) : SeparableClosure ℚ) =
        σ (y : SeparableClosure ℚ))
    (c : Additive
      (RelativeIdeleGroup.ClassGroup ℚ
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK))) :
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    let eFixed :=
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
        K L hLK
    let eRelative :=
      MulEquiv.toAdditive
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E))
    rationalIdeleClassRepresentation.ρ σ
        (eFixed (eRelative c)).1 =
      (eFixed
        (eRelative
          (Additive.ofMul
            (τ₀ • Additive.toMul c)))).1 := by
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let eFixed :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK
  let eRelative :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let E₀ := E.restrictScalars ℚ
  let τQ : E₀ ≃ₐ[ℚ] E₀ := τ₀
  let cRelQ : RelativeIdeleGroup.ClassGroup ℚ E₀ :=
    Additive.toMul c
  let cQ : IdeleClassGroup E₀ :=
    _root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E₀) cRelQ
  let cτRelQ : RelativeIdeleGroup.ClassGroup ℚ E₀ :=
    τQ • cRelQ
  let cτQ : IdeleClassGroup E₀ :=
    _root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E₀) cτRelQ
  have hστQ : ∀ y : E₀,
      ((τQ y : E₀) : SeparableClosure ℚ) =
        σ (y : SeparableClosure ℚ) := by
    exact hστ
  have hAction :=
    rationalIdeleClassEquivFixed_ambientAlgEquiv
      (E := E₀) (F := E₀)
      σ τQ hστQ cQ
  have hLeft :
      (eFixed (eRelative c)).1 =
        (rationalIdeleClassEquivFixed
          E₀ (Additive.ofMul cQ)).1 := by
    exact
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_baseChange_coe
        K L hLK c
  have hCongr :
      ideleClassCongr τQ cQ = cτQ := by
    exact
      (_root_.relativeIdeleClassBaseChangeMulEquiv_smul_congr
        τQ cRelQ).symm
  have hcτRaw :
      cτQ =
        _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E)
          (τ₀ • Additive.toMul c) := by
    rfl
  have hRight :
      (rationalIdeleClassEquivFixed
        E₀ (Additive.ofMul (ideleClassCongr τQ cQ))).1 =
        (eFixed
          (eRelative
            (Additive.ofMul
              (τ₀ • Additive.toMul c)))).1 := by
    calc
      _ = (rationalIdeleClassEquivFixed
            E₀ (Additive.ofMul cτQ)).1 :=
        congrArg
          (fun d =>
            (rationalIdeleClassEquivFixed
              E₀ (Additive.ofMul d)).1)
          hCongr
      _ = (rationalIdeleClassEquivFixed
            E₀
            (Additive.ofMul
              (_root_.relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := E)
                (τ₀ • Additive.toMul c)))).1 :=
        congrArg
          (fun d =>
            (rationalIdeleClassEquivFixed
              E₀ (Additive.ofMul d)).1)
          hcτRaw
      _ = _ :=
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_baseChange_coe
          K L hLK
          (Additive.ofMul
            (τ₀ • Additive.toMul c))).symm
  calc
    rationalIdeleClassRepresentation.ρ σ
        (eFixed (eRelative c)).1 =
        rationalIdeleClassRepresentation.ρ σ
          (rationalIdeleClassEquivFixed
            E₀ (Additive.ofMul cQ)).1 :=
      congrArg (rationalIdeleClassRepresentation.ρ σ) hLeft
    _ = (rationalIdeleClassEquivFixed
          E₀
          (Additive.ofMul
            (ideleClassCongr τQ cQ))).1 :=
      hAction
    _ = _ := hRight

private theorem
    rationalAbstractExtensionIdeleClassEquiv_action_fixed_mk
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (σ : K.toSubgroup)
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    let M :=
      extensionFixedRepresentation rationalIdeleClassRepresentation
        K L hLK hnormal
    let eAmbient :=
      extensionFixedRepresentationEquiv
        rationalIdeleClassRepresentation K L hLK hnormal
    let eFixed :=
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
    let eRelative :=
      MulEquiv.toAdditive
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E))
    let eQ :=
      abstractExtensionQuotientEquivGaloisGroup
        ℚ (SeparableClosure ℚ) K L hLK hnormal
    let τ : E ≃ₐ[F] E :=
      eQ (QuotientGroup.mk' (extensionSubgroup K L hLK) σ)
    let τ₀ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
    let c : Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
      eRelative.symm (eFixed.symm (eAmbient x))
    eAmbient
        (M.ρ
          (QuotientGroup.mk' (extensionSubgroup K L hLK) σ) x) =
      eFixed
        (eRelative
          (Additive.ofMul (τ₀ • Additive.toMul c))) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eFixed :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eQ :=
    abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let τ : E ≃ₐ[F] E :=
    eQ (QuotientGroup.mk' (extensionSubgroup K L hLK) σ)
  let τ₀ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
  let c : Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
    eRelative.symm (eFixed.symm (eAmbient x))
  have hc :
      eFixed (eRelative c) = eAmbient x := by
    calc
      eFixed (eRelative c) =
          eFixed (eFixed.symm (eAmbient x)) :=
        congrArg eFixed
          (eRelative.apply_symm_apply
            (eFixed.symm (eAmbient x)))
      _ = eAmbient x :=
        eFixed.apply_symm_apply (eAmbient x)
  have hστ : ∀ y : E,
      ((τ₀ y : E) : SeparableClosure ℚ) =
        σ.1 (y : SeparableClosure ℚ) := by
    intro y
    change
      ((τ y : E) : SeparableClosure ℚ) =
        σ.1 (y : SeparableClosure ℚ)
    simpa only [τ, eQ] using
      (abstractExtensionQuotientEquivGaloisGroup_mk_apply_val
        ℚ (SeparableClosure ℚ) K L hLK hnormal σ y).symm
  apply Subtype.ext
  calc
    (eAmbient
        (M.ρ
          (QuotientGroup.mk' (extensionSubgroup K L hLK) σ) x)).1 =
        relativeCosetAction rationalIdeleClassRepresentation
          K L hLK (eAmbient x)
          (QuotientGroup.mk'
            (extensionSubgroup K L hLK) σ) :=
      extensionFixedRepresentation_action_coe
        rationalIdeleClassRepresentation K L hLK hnormal
          (QuotientGroup.mk'
            (extensionSubgroup K L hLK) σ) x
    _ =
        rationalIdeleClassRepresentation.ρ σ.1
          (eAmbient x).1 := by
      change
        relativeCosetAction rationalIdeleClassRepresentation
            K L hLK (eAmbient x) (QuotientGroup.mk σ) =
          rationalIdeleClassRepresentation.ρ σ.1
            (eAmbient x).1
      exact
        relativeCosetAction_mk
          rationalIdeleClassRepresentation K L hLK
          (eAmbient x) σ
    _ =
        rationalIdeleClassRepresentation.ρ σ.1
          (eFixed (eRelative c)).1 := by
      rw [hc]
    _ =
        (eFixed
          (eRelative
            (Additive.ofMul
              (τ₀ • Additive.toMul c)))).1 := by
      exact
        rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_action_baseChange_coe
          K L hLK σ.1 τ₀ hστ c

private theorem rationalTowerRelativeIdeleClassBaseChangeAddEquiv_smul
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E]
    (τ : E ≃ₐ[F] E)
    (c : Additive (RelativeIdeleGroup.ClassGroup ℚ E)) :
    let eTower :
        Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
          Additive (RelativeIdeleGroup.ClassGroup F E) :=
      (MulEquiv.toAdditive
        (TowerRelativeIdeleGroup.classGroupEquiv
          ℚ F E).symm).trans
        (MulEquiv.toAdditive
          (towerRelativeIdeleClassBaseChangeMulEquiv
            ℚ F E))
    eTower
        (Additive.ofMul
          ((τ.restrictScalars ℚ) • Additive.toMul c)) =
      Additive.ofMul
        (τ • Additive.toMul (eTower c)) := by
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    (MulEquiv.toAdditive
      (TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm).trans
      (MulEquiv.toAdditive
        (towerRelativeIdeleClassBaseChangeMulEquiv
          ℚ F E))
  apply Additive.toMul.injective
  change
    towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
        ((TowerRelativeIdeleGroup.classGroupEquiv ℚ F E).symm
          ((τ.restrictScalars ℚ) • Additive.toMul c)) =
      τ •
        towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
          ((TowerRelativeIdeleGroup.classGroupEquiv ℚ F E).symm
            (Additive.toMul c))
  exact
    towerRelativeIdeleClassBaseChangeMulEquiv_smul
      ℚ F E τ (Additive.toMul c)

private theorem addEquiv_trans_symm_trans_symm_trans_apply_eq
    {V A B C D : Type*}
    [Add V] [Add A] [Add B] [Add C] [Add D]
    (eV : V ≃+ D) (eB : B ≃+ D)
    (eA : A ≃+ B) (eC : A ≃+ C)
    {y : V} {z : A} {w : C}
    (h : eV y = eB (eA z))
    (ht : eC z = w) :
    (((eV.trans eB.symm).trans eA.symm).trans eC) y = w := by
  change eC (eA.symm (eB.symm (eV y))) = w
  rw [h, eB.symm_apply_apply, eA.symm_apply_apply]
  exact ht

private theorem rationalAbstractExtensionIdeleClassEquiv_action_mk
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (σ : K.toSubgroup)
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L hLK hnormal
    letI : MulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E) :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
        ((extensionFixedRepresentation rationalIdeleClassRepresentation
          K L hLK hnormal).ρ
            (QuotientGroup.mk'
              (extensionSubgroup K L hLK) σ) x) =
      (Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E)).ρ
          (abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ) K L hLK hnormal
            (QuotientGroup.mk'
              (extensionSubgroup K L hLK) σ))
          (rationalAbstractExtensionIdeleClassEquiv
            K L hLK hnormal x) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let : MulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eFixed :
      Additive (IdeleClassGroup E) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (IdeleClassGroup E) :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    (MulEquiv.toAdditive
      (TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm).trans
      (MulEquiv.toAdditive
        (towerRelativeIdeleClassBaseChangeMulEquiv
          ℚ F E))
  let eQ :=
    abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let τ : E ≃ₐ[F] E :=
    eQ (QuotientGroup.mk' (extensionSubgroup K L hLK) σ)
  let τ₀ : E ≃ₐ[ℚ] E := τ.restrictScalars ℚ
  let c : Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
    eRelative.symm (eFixed.symm (eAmbient x))
  change
    (((eAmbient.trans eFixed.symm).trans eRelative.symm).trans eTower)
        (M.ρ
          (QuotientGroup.mk'
            (extensionSubgroup K L hLK) σ) x) =
      Additive.ofMul
        (τ • Additive.toMul
          (eTower
            (eRelative.symm
              (eFixed.symm (eAmbient x)))))
  apply addEquiv_trans_symm_trans_symm_trans_apply_eq
      eAmbient eFixed eRelative eTower
      (z := Additive.ofMul (τ₀ • Additive.toMul c))
  · exact
      rationalAbstractExtensionIdeleClassEquiv_action_fixed_mk
        K L hLK hnormal σ x
  · simpa only [eTower, τ₀, c] using
      (rationalTowerRelativeIdeleClassBaseChangeAddEquiv_smul
        F E τ c)

/-- The abstract quotient action on the rational absolute idele-class
representation becomes the ordinary Galois action on the relative idele
class group of the two concrete fixed fields. -/
theorem rationalAbstractExtensionIdeleClassEquiv_action
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (q : K.toSubgroup ⧸ extensionSubgroup K L hLK)
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let F := abstractFixedField ℚ (SeparableClosure ℚ) K
    let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
    letI := hnormal
    letI : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K hKfinite
    letI : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
    letI : IsScalarTower ℚ F E :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    letI : FiniteDimensional ℚ E :=
      FiniteDimensional.trans ℚ F E
    letI : NumberField F := NumberField.of_module_finite ℚ F
    letI : NumberField E := NumberField.of_module_finite ℚ E
    letI : IsGalois F E :=
      abstractRelativeFixedField_isGalois
        ℚ (SeparableClosure ℚ) K L hLK hnormal
    letI : MulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E) :=
      RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
        ((extensionFixedRepresentation rationalIdeleClassRepresentation
          K L hLK hnormal).ρ q x) =
      (Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
        (RelativeIdeleGroup.ClassGroup F E)).ρ
          (abstractExtensionQuotientEquivGaloisGroup
            ℚ (SeparableClosure ℚ) K L hLK hnormal q)
          (rationalAbstractExtensionIdeleClassEquiv
            K L hLK hnormal x) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let := hnormal
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let : MulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  refine Quotient.inductionOn' q ?_
  intro σ
  exact
    rationalAbstractExtensionIdeleClassEquiv_action_mk
      K L hLK hnormal σ x

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitExtensionNorm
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
# Norms on rational fixed-field idele classes

Compatibility of fixed-field inclusion and relative norm with the actual
idele-class extension attached to the abstract subgroup tower.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

private theorem fourStepAddEquiv_apply_eq
    {V A B C D : Type*}
    [Add V] [Add A] [Add B] [Add C] [Add D]
    (eV : V ≃+ D) (eB : B ≃+ D)
    (eA : A ≃+ B) (eC : A ≃+ C)
    {y : V} {z : A} {w : C}
    (h : eV y = eB (eA z))
    (ht : eC z = w) :
    (((eV.trans eB.symm).trans eA.symm).trans eC) y = w := by
  change eC (eA.symm (eB.symm (eV y))) = w
  rw [h, eB.symm_apply_apply, eA.symm_apply_apply]
  exact ht

private theorem repOfMulDistribMulAction_rho_toMul
    {G A : Type*} [Group G] [CommGroup A]
    [MulDistribMulAction G A]
    (g : G) (a : Additive A) :
    Additive.toMul
        ((Rep.ofMulDistribMulAction G A).ρ g a) =
      g • Additive.toMul a :=
  rfl

private theorem fintype_prod_comp_equiv
    {ι κ A : Type*}
    [Fintype ι] [Fintype κ] [CommMonoid A]
    (e : ι ≃ κ) (f : κ → A) :
    (∏ i, f (e i)) = ∏ k, f k :=
  Fintype.prod_equiv e
    (fun i => f (e i)) f (fun _ => rfl)

private theorem eq_of_common_ofMul_image
    {A B : Type*}
    (f : A → B) (hf : Function.Injective f)
    {u : Additive B} {a b : A}
    (ha : u = Additive.ofMul (f a))
    (hb : u = Additive.ofMul (f b)) :
    a = b := by
  have h := congrArg Additive.toMul (ha.symm.trans hb)
  change f a = f b at h
  exact hf h

 noncomputable def relativeIdeleClassNormAdditiveValue
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (c : Additive (RelativeIdeleGroup.ClassGroup F E)) :
    Additive (IdeleClassGroup F) :=
  Additive.ofMul
    (RelativeIdeleGroup.Cohomology.ideleClassNorm F E
      (Additive.toMul c))

 noncomputable def includedRelativeIdeleClassNormAdditiveValue
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (c : Additive (RelativeIdeleGroup.ClassGroup F E)) :
    Additive (RelativeIdeleGroup.ClassGroup F E) :=
  Additive.ofMul
    (RelativeIdeleGroup.classInclusion F E
      (RelativeIdeleGroup.Cohomology.ideleClassNorm F E
        (Additive.toMul c)))

 noncomputable def rationalFixedFieldInclusionComparison
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : RelativeIdeleGroup.ClassGroup ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K)) :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  (rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
      ((extensionFixedRepresentationEquiv
        rationalIdeleClassRepresentation K L hLK hnormal).symm
        (fixedFieldInclusion rationalIdeleClassRepresentation
          K L hLK
          (rationalAbstractFixedFieldIdeleClassEquivFixed K
            (Additive.ofMul
              (_root_.relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := F) c))))),
    Additive.ofMul
      (RelativeIdeleGroup.classInclusion F E
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c)))

 noncomputable def rationalExtensionNormComparison
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K inferInstance
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK inferInstance inferInstance
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let e :=
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
  (e (M.norm.asHom.hom x),
    includedRelativeIdeleClassNormAdditiveValue F E (e x))

 noncomputable def rationalRelativeNormComparison
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eK := rationalAbstractFixedFieldIdeleClassEquivFixed K
  let e :=
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
  (eK.symm
      (relativeNorm rationalIdeleClassRepresentation
        K L hLK a),
    relativeIdeleClassNormAdditiveValue F E
      (e (eAmbient.symm a)))

 noncomputable def rationalFixedFieldIdeleClassAdditiveType
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] : Type :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : NumberField F := NumberField.of_module_finite ℚ F
  Additive (IdeleClassGroup F)

 noncomputable def rationalFixedFieldIdeleClassType
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] : Type :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : NumberField F := NumberField.of_module_finite ℚ F
  IdeleClassGroup F

 noncomputable def rationalRelativeNormSource
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :
    rationalFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) K :=
  (rationalRelativeNormComparison
    (hKfinite := hKfinite) (hfinite := hfinite)
    K L hLK hnormal a).1

 noncomputable def rationalRelativeNormTarget
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :
    rationalFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) K :=
  (rationalRelativeNormComparison
    (hKfinite := hKfinite) (hfinite := hfinite)
    K L hLK hnormal a).2

 noncomputable def rationalRelativeNormClassNormSource
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :
    rationalFixedFieldIdeleClassType
      (hKfinite := hKfinite) K :=
  Additive.toMul
    (rationalRelativeNormTarget
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK hnormal a)

 noncomputable def rationalRelativeNormClassNormTarget
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :
    rationalFixedFieldIdeleClassType
      (hKfinite := hKfinite) K :=
  Additive.toMul
    (rationalRelativeNormSource
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK hnormal a)

/-- The fixed-part inclusion from the lower abstract field to the upper
one becomes the existing relative idele-class inclusion under the
fixed-field realization. -/
theorem
    rationalAbstractExtensionIdeleClassEquiv_fixedFieldInclusion
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (c : RelativeIdeleGroup.ClassGroup ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K)) :
    let comparison :=
      rationalFixedFieldInclusionComparison K L hLK hnormal c
    comparison.1 = comparison.2 := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let _ := hnormal
  let _ : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let _ : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let _ : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let _ : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let _ : FiniteDimensional ℚ (E.restrictScalars ℚ) := by
    change FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) L)
    change FiniteDimensional ℚ E
    infer_instance
  let hFE : F ≤ E.restrictScalars ℚ :=
    abstractFixedField_le ℚ (SeparableClosure ℚ) hLK
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eFixed :
      Additive (IdeleClassGroup E) ≃+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (IdeleClassGroup E) :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := E))
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    MulEquiv.toAdditive
      ((TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm.trans
        (towerRelativeIdeleClassBaseChangeMulEquiv
          ℚ F E))
  let aK :
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K
      (Additive.ofMul
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) c))
  let cE : RelativeIdeleGroup.ClassGroup ℚ E :=
    RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
      (IntermediateField.inclusion hFE) c
  let z : Additive (RelativeIdeleGroup.ClassGroup ℚ E) :=
    Additive.ofMul cE
  let y :
      (extensionFixedRepresentation rationalIdeleClassRepresentation
        K L hLK hnormal).V :=
    eAmbient.symm
      (fixedFieldInclusion rationalIdeleClassRepresentation
        K L hLK aK)
  have hFixed :
      eFixed (eRelative z) =
        fixedFieldInclusion rationalIdeleClassRepresentation
          K L hLK aK := by
    apply Subtype.ext
    calc
      (eFixed (eRelative z)).1 =
          (rationalIdeleClassEquivFixed
            (E.restrictScalars ℚ)
            (Additive.ofMul
              (_root_.relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := E) cE))).1 := by
        rfl
      _ =
          (rationalIdeleClassEquivFixed F
            (Additive.ofMul
              (_root_.relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := F) c))).1 := by
        change
          Additive.ofMul
              (rationalIntermediateIdeleClassToDirectLimit
                (E.restrictScalars ℚ)
                (_root_.relativeIdeleClassBaseChangeMulEquiv
                  (K := ℚ) (L := E.restrictScalars ℚ)
                  (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := F) (M := E)
                    (IntermediateField.inclusion hFE) c))) =
            Additive.ofMul
              (rationalIntermediateIdeleClassToDirectLimit F
                (_root_.relativeIdeleClassBaseChangeMulEquiv
                  (K := ℚ) (L := F) c))
        exact congrArg Additive.ofMul
          (rationalIntermediateIdeleClassToDirectLimit_extension hFE c)
      _ = aK.1 := by
        simpa only [aK, F] using
          (rationalAbstractFixedFieldIdeleClassEquivFixed_coe K
            (Additive.ofMul
              (_root_.relativeIdeleClassBaseChangeMulEquiv
                (K := ℚ) (L := F) c))).symm
      _ =
          (fixedFieldInclusion rationalIdeleClassRepresentation
            K L hLK aK).1 := by
        exact
          (fixedFieldInclusion_coe rationalIdeleClassRepresentation
            K L hLK aK).symm
  have hAmbient :
      eAmbient y = eFixed (eRelative z) := by
    calc
      eAmbient y =
          fixedFieldInclusion rationalIdeleClassRepresentation
            K L hLK aK :=
        eAmbient.apply_symm_apply _
      _ = eFixed (eRelative z) := hFixed.symm
  have hTower :
      eTower z =
        Additive.ofMul
          (RelativeIdeleGroup.classInclusion F E
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) c)) := by
    apply Additive.toMul.injective
    change
      towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
          ((TowerRelativeIdeleGroup.classGroupEquiv
            ℚ F E).symm cE) =
        RelativeIdeleGroup.classInclusion F E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c)
    exact
      rationalRelativeIdeleClassEmbedding_towerBaseChange hFE c
  change
    (((eAmbient.trans eFixed.symm).trans eRelative.symm).trans eTower) y =
      Additive.ofMul
        (RelativeIdeleGroup.classInclusion F E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) c))
  exact fourStepAddEquiv_apply_eq
    eAmbient eFixed eRelative eTower hAmbient hTower

/-- Under the fixed-field realization, the representation norm is the
existing relative idele-class norm, viewed in the upper class group by
the existing class inclusion. -/
theorem rationalAbstractExtensionIdeleClassEquiv_norm
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (x : (extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal).V) :
    let comparison :=
      rationalExtensionNormComparison K L hLK hnormal x
    comparison.1 = comparison.2 := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let _ := hnormal
  let _ : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K inferInstance
  let _ : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK inferInstance inferInstance
  let _ : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let _ : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let _ : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let _ : MulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E) :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  let _ : Fintype Q := Fintype.ofFinite Q
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let e :=
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
  let eQ :=
    abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let c : RelativeIdeleGroup.ClassGroup F E :=
    Additive.toMul (e x)
  change e (M.norm.asHom.hom x) =
    includedRelativeIdeleClassNormAdditiveValue F E (e x)
  apply Additive.toMul.injective
  simp only [Rep.norm, Representation.norm]
  change
    Additive.toMul (e ((∑ q : Q, M.ρ q) x)) =
      RelativeIdeleGroup.classInclusion F E
        (RelativeIdeleGroup.Cohomology.ideleClassNorm F E c)
  rw [LinearMap.sum_apply, map_sum, toMul_sum]
  have hActionProd :
      (∏ q : Q, Additive.toMul (e (M.ρ q x))) =
        ∏ q : Q, eQ q • c := by
    apply Finset.prod_congr rfl
    intro q _
    rw [rationalAbstractExtensionIdeleClassEquiv_action
      K L hLK hnormal q x]
    exact repOfMulDistribMulAction_rho_toMul (eQ q) (e x)
  have hReindex :
      (∏ q : Q, eQ q • c) =
        ∏ τ : E ≃ₐ[F] E, τ • c := by
    exact fintype_prod_comp_equiv eQ.toEquiv
      (fun τ : E ≃ₐ[F] E => τ • c)
  have hNormProd :
      (∏ τ : E ≃ₐ[F] E, τ • c) =
        RelativeIdeleGroup.classInclusion F E
          (RelativeIdeleGroup.Cohomology.ideleClassNorm F E c) :=
    (RelativeIdeleGroup.classInclusion_ideleClassNorm_eq_prod_conjugates
      c).symm
  exact Eq.trans hActionProd (Eq.trans hReindex hNormProd)

private theorem rationalRelativeNorm_representation_norm
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :
    let M :=
      extensionFixedRepresentation rationalIdeleClassRepresentation
        K L hLK hnormal
    let eAmbient :=
      extensionFixedRepresentationEquiv
        rationalIdeleClassRepresentation K L hLK hnormal
    M.norm.asHom.hom (eAmbient.symm a) =
      eAmbient.symm
        (fixedFieldInclusion rationalIdeleClassRepresentation
          K L hLK
          (relativeNorm rationalIdeleClassRepresentation
            K L hLK a)) := by
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let x := eAmbient.symm a
  let n :=
    relativeNorm rationalIdeleClassRepresentation K L hLK a
  change
    M.norm.asHom.hom x =
      eAmbient.symm
        (fixedFieldInclusion rationalIdeleClassRepresentation
          K L hLK n)
  apply Subtype.ext
  change (M.norm.asHom.hom x).1 = n.1
  have hNormCoe :=
    extensionFixedRepresentation_norm_coe
      rationalIdeleClassRepresentation
      K L hLK hnormal x
  change
    (M.norm.asHom.hom x).1 =
      (relativeNorm rationalIdeleClassRepresentation
        K L hLK (eAmbient x)).1 at hNormCoe
  have hxa : eAmbient x = a :=
    eAmbient.apply_symm_apply a
  rw [hxa] at hNormCoe
  exact hNormCoe

private theorem rationalRelativeNormClassNorm_eq
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :
    rationalRelativeNormClassNormSource
        (hKfinite := hKfinite) (hfinite := hfinite)
        K L hLK hnormal a =
      rationalRelativeNormClassNormTarget
        (hKfinite := hKfinite) (hfinite := hfinite)
        K L hLK hnormal a := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let _ := hnormal
  let _ : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let _ : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let _ : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let _ : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let _ : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  let _ : Fintype Q := Fintype.ofFinite Q
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let eAmbient :=
    extensionFixedRepresentationEquiv
      rationalIdeleClassRepresentation K L hLK hnormal
  let eK :=
    rationalAbstractFixedFieldIdeleClassEquivFixed K
  let e :=
    rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
  let x := eAmbient.symm a
  let n :=
    relativeNorm rationalIdeleClassRepresentation K L hLK a
  let q :=
    RelativeIdeleGroup.Cohomology.ideleClassNorm F E
      (Additive.toMul (e x))
  let cK : RelativeIdeleGroup.ClassGroup ℚ F :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := F)).symm
      (Additive.toMul (eK.symm n))
  have hcK :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := F) cK =
        Additive.toMul (eK.symm n) := by
    exact
      (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := ℚ) (L := F)).apply_symm_apply
        (Additive.toMul (eK.symm n))
  have hn :
      eK
          (Additive.ofMul
            (_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := F) cK)) =
        n := by
    rw [hcK]
    change eK (eK.symm n) = n
    exact eK.apply_symm_apply n
  have hMnorm :
      M.norm.asHom.hom x =
        eAmbient.symm
          (fixedFieldInclusion rationalIdeleClassRepresentation
            K L hLK n) := by
    exact rationalRelativeNorm_representation_norm
      (hfinite := hfinite) K L hLK hnormal a
  have hNorm :=
    rationalAbstractExtensionIdeleClassEquiv_norm
      K L hLK hnormal x
  have hInclusion :=
    rationalAbstractExtensionIdeleClassEquiv_fixedFieldInclusion
      K L hLK hnormal cK
  change
    e (M.norm.asHom.hom x) =
      Additive.ofMul
        (RelativeIdeleGroup.classInclusion F E q) at hNorm
  change
    e
        (eAmbient.symm
          (fixedFieldInclusion rationalIdeleClassRepresentation
            K L hLK
            (eK
              (Additive.ofMul
                (_root_.relativeIdeleClassBaseChangeMulEquiv
                  (K := ℚ) (L := F) cK))))) =
      Additive.ofMul
        (RelativeIdeleGroup.classInclusion F E
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := F) cK)) at hInclusion
  have hNorm' :=
    (congrArg (fun t => e t) hMnorm).symm.trans hNorm
  have hInclusionLeft := congrArg
    (fun b =>
      e
        (eAmbient.symm
          (fixedFieldInclusion rationalIdeleClassRepresentation
            K L hLK b)))
    hn
  have hInclusionRight := congrArg
    (fun d : IdeleClassGroup F =>
      Additive.ofMul
        (RelativeIdeleGroup.classInclusion F E d))
    hcK
  have hInclusion' :=
    hInclusionLeft.symm.trans (hInclusion.trans hInclusionRight)
  have hq :
      q = Additive.toMul (eK.symm n) := by
    exact eq_of_common_ofMul_image
      (fun d : IdeleClassGroup F =>
        RelativeIdeleGroup.classInclusion F E d)
      (RelativeIdeleGroup.classInclusion_injective F E)
      hNorm' hInclusion'
  change q = Additive.toMul (eK.symm n)
  exact hq

/-- The relative norm in the rational absolute idele-class
representation is the existing relative idele-class norm on the two
actual fixed fields. -/
theorem
    rationalAbstractFixedFieldIdeleClassEquivFixed_relativeNorm
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hnormal : (extensionSubgroup K L hLK).Normal)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    (a : KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L) :
    rationalRelativeNormSource
        (hKfinite := hKfinite) (hfinite := hfinite)
        K L hLK hnormal a =
      rationalRelativeNormTarget
        (hKfinite := hKfinite) (hfinite := hfinite)
        K L hLK hnormal a := by
  have h := congrArg Additive.ofMul
    (rationalRelativeNormClassNorm_eq
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK hnormal a).symm
  change
    rationalRelativeNormSource
        (hKfinite := hKfinite) (hfinite := hfinite)
        K L hLK hnormal a =
      rationalRelativeNormTarget
        (hKfinite := hKfinite) (hfinite := hfinite)
        K L hLK hnormal a at h
  exact h

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFiniteTowerNormCore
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
# Core comparisons for finite-tower idèle-class norms

This internal provider isolates the tensor base-change, embedding-product,
and direct-limit comparison lemmas used by the non-Galois finite-tower norm
theorem.  Keeping these commands in their own leaf prevents the endpoint
proof from rebuilding the helper environment.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity
namespace FiniteTowerNormCore

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

universe u

 theorem finiteTowerIdeleIsMulCommutative
    {K M L : Type u}
    [Field K] [NumberField K] [Field M] [Field L]
    [Algebra K M] [Algebra M L] :
    IsMulCommutative (TowerRelativeIdeleGroup K M L) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] finiteTowerIdeleIsMulCommutative

/-- Algebra homomorphisms into an ambient field are equivalent to algebra
homomorphisms into the normal closure inside that field. -/
noncomputable def normalClosureAlgHomEquiv
    {F E L : Type u}
    [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] :
    (E →ₐ[F] L) ≃
      (E →ₐ[F] IntermediateField.normalClosure F E L) :=
  (normalClosure.algHomEquiv F E L).symm

/-- Lift an algebra homomorphism to the normal closure in its codomain. -/
noncomputable def normalClosureLiftAlgHom
    {F E L : Type u}
    [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L]
    (f : E →ₐ[F] L) :
    E →ₐ[F] IntermediateField.normalClosure F E L :=
  normalClosureAlgHomEquiv f

/-- Promote a ring homomorphism compatible with the scalar maps to an
algebra homomorphism. -/
def algHomOfCompatibleRingHom
    {R S A : Type u}
    [CommSemiring R] [CommSemiring S] [Semiring A]
    [Algebra R S] [Algebra R A]
    (f : S →+* A)
    (h : ∀ x : R, f (algebraMap R S x) = algebraMap R A x) :
    S →ₐ[R] A where
  toRingHom := f
  commutes' := h

private theorem relativeAdeleEmbedding_toAlgHom_unflatten
    {K M L : Type u}
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    (a : RelativeAdeleRing K M) :
    towerRelativeAdeleUnflatten K M L
        (RelativeIdeleGroup.adeleEmbedding
          (IsScalarTower.toAlgHom K M L) a) =
      a ⊗ₜ[M] (1 : L) := by
  have hflatten :
      towerRelativeAdeleFlatten K M L
          (towerRelativeAdeleUnflatten K M L
            (RelativeIdeleGroup.adeleEmbedding
              (IsScalarTower.toAlgHom K M L) a)) =
        RelativeIdeleGroup.adeleEmbedding
          (IsScalarTower.toAlgHom K M L) a :=
    (towerRelativeAdeleRingEquiv K M L).apply_symm_apply _
  apply (towerRelativeAdeleRingEquiv K M L).injective
  change
    towerRelativeAdeleFlatten K M L
        (towerRelativeAdeleUnflatten K M L
          (RelativeIdeleGroup.adeleEmbedding
            (IsScalarTower.toAlgHom K M L) a)) =
      towerRelativeAdeleFlatten K M L
        (a ⊗ₜ[M] (1 : L))
  rw [hflatten, towerRelativeAdeleFlatten_tmul]
  simp only [map_one, mul_one]
  rfl

private theorem relativeIdeleEmbedding_toAlgHom_unflatten
    {K M L : Type u}
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    (a : RelativeIdeleGroup K M) :
    letI : Algebra M (RelativeAdeleRing K M) :=
      relativeAdeleRingIntermediateAlgebra K M
    (towerRelativeIdeleEquiv K M L).symm
        (RelativeIdeleGroup.ideleEmbedding
          (IsScalarTower.toAlgHom K M L) a) =
      (Units.map
        (@Algebra.TensorProduct.includeLeft
          M M (RelativeAdeleRing K M) L
          inferInstance inferInstance
          (relativeAdeleRingIntermediateAlgebra K M)
          inferInstance inferInstance inferInstance
          (relativeAdeleRingIntermediateAlgebra K M)
          (smulCommClass_self M (RelativeAdeleRing K M))).toRingHom a :
        TowerRelativeIdeleGroup K M L) := by
  let _ : Algebra M (RelativeAdeleRing K M) :=
    relativeAdeleRingIntermediateAlgebra K M
  apply Units.ext
  exact relativeAdeleEmbedding_toAlgHom_unflatten
    (K := K) (M := M) (L := L) (a : RelativeAdeleRing K M)

private theorem
    relativeIdeleClassEmbedding_toAlgHom_towerBaseChange
    {K M L : Type u}
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    (c : RelativeIdeleGroup.ClassGroup K M) :
    towerRelativeIdeleClassBaseChangeMulEquiv K M L
        ((TowerRelativeIdeleGroup.classGroupEquiv K M L).symm
          (RelativeIdeleGroup.classEmbedding
            (IsScalarTower.toAlgHom K M L) c)) =
      RelativeIdeleGroup.classInclusion M L
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M) c) := by
  let _ : Algebra M (RelativeAdeleRing K M) :=
    relativeAdeleRingIntermediateAlgebra K M
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (towerRelativeIdeleBaseChangeMulEquiv K M L
          ((towerRelativeIdeleEquiv K M L).symm
            (RelativeIdeleGroup.ideleEmbedding
              (IsScalarTower.toAlgHom K M L) a))) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup M L)
        (RelativeIdeleGroup.inclusion M L
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := M) a))
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup M L))
  rw [relativeIdeleEmbedding_toAlgHom_unflatten
    (K := K) (M := M) (L := L) a]
  exact towerRelativeIdeleBaseChangeMulEquiv_includeLeft K M L a

theorem
    relativeIdeleClassBaseChange_classEmbedding_toAlgHom
    {K M L : Type u}
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L]
    [FiniteDimensional K M] [FiniteDimensional M L]
    (c : RelativeIdeleGroup.ClassGroup K M) :
    _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.classEmbedding
          (IsScalarTower.toAlgHom K M L) c) =
      _root_.ideleClassExtension M L
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M) c) := by
  calc
    _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := K) (L := L)
        (RelativeIdeleGroup.classEmbedding
          (IsScalarTower.toAlgHom K M L) c) =
      _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := M) (L := L)
        (towerRelativeIdeleClassBaseChangeMulEquiv K M L
          ((TowerRelativeIdeleGroup.classGroupEquiv K M L).symm
            (RelativeIdeleGroup.classEmbedding
              (IsScalarTower.toAlgHom K M L) c))) :=
      (relativeIdeleClassBaseChangeMulEquiv_tower K M L _).symm
    _ = _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := M) (L := L)
        (RelativeIdeleGroup.classInclusion M L
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := K) (L := M) c)) := by
      rw [relativeIdeleClassEmbedding_toAlgHom_towerBaseChange
        (K := K) (M := M) (L := L) c]
    _ = _root_.ideleClassExtension M L
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := M) c) :=
      relativeIdeleClassBaseChangeMulEquiv_classInclusion _

theorem classEmbedding_smul_eq_classEmbedding_comp
    {K E U : Type u}
    [Field K] [NumberField K]
    [Field E] [Field U]
    [Algebra K E] [Algebra K U]
    [FiniteDimensional K E] [FiniteDimensional K U]
    (j : E →ₐ[K] U) (σ : U ≃ₐ[K] U)
    (c : RelativeIdeleGroup.ClassGroup K E) :
    σ • RelativeIdeleGroup.classEmbedding j c =
      RelativeIdeleGroup.classEmbedding (σ.toAlgHom.comp j) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K U)
        (σ • RelativeIdeleGroup.ideleEmbedding j a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K U)
        (RelativeIdeleGroup.ideleEmbedding
          (σ.toAlgHom.comp j) a)
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K U))
  apply Units.ext
  change
    RelativeIdeleGroup.conjugation K U σ
        (RelativeIdeleGroup.adeleEmbedding j
          (a : RelativeAdeleRing K E)) =
      RelativeIdeleGroup.adeleEmbedding
        (σ.toAlgHom.comp j) (a : RelativeAdeleRing K E)
  induction (a : RelativeAdeleRing K E) using
      TensorProduct.inductionOn with
  | tmul y x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul,
        RelativeIdeleGroup.conjugation_tmul]
      congr 1
  | add x y hx hy =>
      simp only [map_add, hx, hy]

private theorem classEmbedding_changeBase
    {k F E U : Type u}
    [Field k] [NumberField k]
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Field U] [NumberField U]
    [Algebra k F] [Algebra F E] [Algebra k E]
    [Algebra E U] [Algebra F U] [Algebra k U]
    [IsScalarTower k F E] [IsScalarTower F E U]
    [IsScalarTower k F U] [IsScalarTower k E U]
    [FiniteDimensional k F] [FiniteDimensional F E]
    [FiniteDimensional E U] [FiniteDimensional F U]
    [IsGalois F U]
    (f : E →ₐ[F] U) (c : IdeleClassGroup E) :
    towerRelativeIdeleClassBaseChangeMulEquiv k F U
        ((TowerRelativeIdeleGroup.classGroupEquiv k F U).symm
          (RelativeIdeleGroup.classEmbedding
            (f.restrictScalars k)
            ((_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := k) (L := E)).symm c))) =
      RelativeIdeleGroup.classEmbedding f
        ((_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F) (L := E)).symm c) := by
  let jₖ : E →ₐ[k] U := IsScalarTower.toAlgHom k E U
  let jF : E →ₐ[F] U := IsScalarTower.toAlgHom F E U
  let dₖ : RelativeIdeleGroup.ClassGroup k E :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := k) (L := E)).symm c
  let dF : RelativeIdeleGroup.ClassGroup F E :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := F) (L := E)).symm c
  have hcanonical :
      towerRelativeIdeleClassBaseChangeMulEquiv k F U
          ((TowerRelativeIdeleGroup.classGroupEquiv k F U).symm
            (RelativeIdeleGroup.classEmbedding jₖ dₖ)) =
        RelativeIdeleGroup.classEmbedding jF dF := by
    apply (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := F) (L := U)).injective
    calc
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F) (L := U)
          (towerRelativeIdeleClassBaseChangeMulEquiv k F U
            ((TowerRelativeIdeleGroup.classGroupEquiv k F U).symm
              (RelativeIdeleGroup.classEmbedding jₖ dₖ))) =
          _root_.relativeIdeleClassBaseChangeMulEquiv
            (K := k) (L := U)
            (RelativeIdeleGroup.classEmbedding jₖ dₖ) :=
        relativeIdeleClassBaseChangeMulEquiv_tower k F U _
      _ = _root_.ideleClassExtension E U c := by
        rw [relativeIdeleClassBaseChange_classEmbedding_toAlgHom
          (K := k) (M := E) (L := U) dₖ]
        exact congrArg (_root_.ideleClassExtension E U)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := k) (L := E)).apply_symm_apply c)
      _ = _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F) (L := U)
          (RelativeIdeleGroup.classEmbedding jF dF) := by
        rw [relativeIdeleClassBaseChange_classEmbedding_toAlgHom
          (K := F) (M := E) (L := U) dF]
        exact congrArg (_root_.ideleClassExtension E U)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := F) (L := E)).apply_symm_apply c).symm
  let σ : U ≃ₐ[F] U :=
    RelativeIdeleGroup.liftSubextensionEmbedding f
  have hσ : RelativeIdeleGroup.restrictToSubextension σ = f :=
    RelativeIdeleGroup.restrict_liftSubextensionEmbedding f
  have hrestrict :
      (σ.restrictScalars k).toAlgHom.comp jₖ =
        f.restrictScalars k := by
    apply AlgHom.ext
    intro x
    have hx := DFunLike.congr_fun hσ x
    exact hx
  have hrestrictF : σ.toAlgHom.comp jF = f := by
    exact hσ
  rw [← hrestrict, ← hrestrictF]
  calc
    towerRelativeIdeleClassBaseChangeMulEquiv k F U
        ((TowerRelativeIdeleGroup.classGroupEquiv k F U).symm
          (RelativeIdeleGroup.classEmbedding
            ((σ.restrictScalars k).toAlgHom.comp jₖ) dₖ)) =
      towerRelativeIdeleClassBaseChangeMulEquiv k F U
        ((TowerRelativeIdeleGroup.classGroupEquiv k F U).symm
          ((σ.restrictScalars k) •
            RelativeIdeleGroup.classEmbedding jₖ dₖ)) := by
        rw [classEmbedding_smul_eq_classEmbedding_comp]
    _ = σ •
        towerRelativeIdeleClassBaseChangeMulEquiv k F U
          ((TowerRelativeIdeleGroup.classGroupEquiv k F U).symm
            (RelativeIdeleGroup.classEmbedding jₖ dₖ)) :=
      towerRelativeIdeleClassBaseChangeMulEquiv_smul
        k F U σ (RelativeIdeleGroup.classEmbedding jₖ dₖ)
    _ = σ • RelativeIdeleGroup.classEmbedding jF dF := by
      rw [hcanonical]
    _ = RelativeIdeleGroup.classEmbedding
        (σ.toAlgHom.comp jF) dF :=
      classEmbedding_smul_eq_classEmbedding_comp jF σ dF

theorem relativeIdeleClassBaseChange_classEmbedding_changeBase
    {k F E U : Type u}
    [Field k] [NumberField k]
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Field U] [NumberField U]
    [Algebra k F] [Algebra F E] [Algebra k E]
    [Algebra E U] [Algebra F U] [Algebra k U]
    [IsScalarTower k F E] [IsScalarTower F E U]
    [IsScalarTower k F U] [IsScalarTower k E U]
    [FiniteDimensional k F] [FiniteDimensional F E]
    [FiniteDimensional E U] [FiniteDimensional F U]
    [IsGalois F U]
    (f : E →ₐ[F] U) (c : IdeleClassGroup E) :
    _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := k) (L := U)
        (RelativeIdeleGroup.classEmbedding
          (f.restrictScalars k)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := k) (L := E)).symm c)) =
      _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := U)
        (RelativeIdeleGroup.classEmbedding f
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := F) (L := E)).symm c)) := by
  have hchange := classEmbedding_changeBase
    (k := k) (F := F) (E := E) (U := U) f c
  rw [← hchange]
  exact (relativeIdeleClassBaseChangeMulEquiv_tower
    k F U
    (RelativeIdeleGroup.classEmbedding
      (f.restrictScalars k)
      ((_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := k) (L := E)).symm c))).symm

private theorem classEmbedding_comp
    {K E N U : Type u}
    [Field K] [NumberField K]
    [Field E] [Field N] [Field U]
    [Algebra K E] [Algebra K N] [Algebra K U]
    [FiniteDimensional K E] [FiniteDimensional K N]
    [FiniteDimensional K U]
    (f : E →ₐ[K] N) (g : N →ₐ[K] U)
    (c : RelativeIdeleGroup.ClassGroup K E) :
    RelativeIdeleGroup.classEmbedding g
        (RelativeIdeleGroup.classEmbedding f c) =
      RelativeIdeleGroup.classEmbedding (g.comp f) c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K U)
        (RelativeIdeleGroup.ideleEmbedding g
          (RelativeIdeleGroup.ideleEmbedding f a)) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K U)
        (RelativeIdeleGroup.ideleEmbedding (g.comp f) a)
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K U))
  apply Units.ext
  change
    RelativeIdeleGroup.adeleEmbedding g
        (RelativeIdeleGroup.adeleEmbedding f
          (a : RelativeAdeleRing K E)) =
      RelativeIdeleGroup.adeleEmbedding (g.comp f)
        (a : RelativeAdeleRing K E)
  induction (a : RelativeAdeleRing K E) using
      TensorProduct.inductionOn with
  | tmul y x =>
      simp only [RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      rfl
  | add x y hx hy =>
      simp only [map_add, hx, hy]

theorem relativeIdeleClassBaseChange_prod_embeddings
    {F E N U Q : Type u}
    [Field F] [NumberField F]
    [Field E] [Field N]
    [Field U] [NumberField U]
    [Algebra F E] [Algebra F N] [Algebra F U]
    [Algebra E N] [IsScalarTower F E N]
    [FiniteDimensional F E] [FiniteDimensional F N]
    [FiniteDimensional F U] [IsGalois F N]
    [Fintype Q]
    (e : Q ≃ (E →ₐ[F] N)) (j : N →ₐ[F] U)
    (c : RelativeIdeleGroup.ClassGroup F E) :
    (∏ q : Q,
      _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := U)
        (RelativeIdeleGroup.classEmbedding (j.comp (e q)) c)) =
      _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := U)
        (RelativeIdeleGroup.classEmbedding j
          (RelativeIdeleGroup.classInclusion F N
            (RelativeIdeleGroup.classNorm F E c))) := by
  rw [← map_prod]
  apply congrArg
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := F) (L := U))
  calc
    ∏ q : Q, RelativeIdeleGroup.classEmbedding (j.comp (e q)) c =
        ∏ f : E →ₐ[F] N,
          RelativeIdeleGroup.classEmbedding (j.comp f) c := by
      exact Fintype.prod_equiv e
        (fun q => RelativeIdeleGroup.classEmbedding (j.comp (e q)) c)
        (fun f => RelativeIdeleGroup.classEmbedding (j.comp f) c)
        (fun _ => rfl)
    _ = RelativeIdeleGroup.classEmbedding j
        (∏ f : E →ₐ[F] N,
          RelativeIdeleGroup.classEmbedding f c) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro f _
      exact (classEmbedding_comp f j c).symm
    _ = RelativeIdeleGroup.classEmbedding j
        (RelativeIdeleGroup.classInclusion F N
          (RelativeIdeleGroup.classNorm F E c)) := by
      rw [RelativeIdeleGroup.classInclusion_ideleClassNorm_eq_prod_embeddings]

theorem
    rationalIntermediateIdeleClassToDirectLimit_classEmbedding
    (E : IntermediateField ℚ (SeparableClosure ℚ))
    (U : FiniteGaloisIntermediateField ℚ (SeparableClosure ℚ))
    [FiniteDimensional ℚ E]
    (hEU : E ≤ (U : IntermediateField ℚ (SeparableClosure ℚ)))
    (c : IdeleClassGroup E) :
    rationalIntermediateIdeleClassToDirectLimit E c =
      rationalRelativeIdeleClassToDirectLimit U
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU)
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)).symm c)) := by
  let d : RelativeIdeleGroup.ClassGroup ℚ E :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E)).symm c
  calc
    rationalIntermediateIdeleClassToDirectLimit E c =
        rationalIntermediateIdeleClassToDirectLimit U
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := U)
            (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
              (IntermediateField.inclusion hEU) d)) := by
      rw [show c = _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E) d by
        exact ((_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E)).apply_symm_apply c).symm]
      exact (rationalIntermediateIdeleClassToDirectLimit_extension
        hEU d).symm
    _ = rationalRelativeIdeleClassToDirectLimit U
        (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) d) :=
      rationalFiniteGaloisIdeleClassToDirectLimit_baseChange
        U (RelativeIdeleGroup.classEmbedding (K := ℚ) (L := E) (M := U)
          (IntermediateField.inclusion hEU) d)

end FiniteTowerNormCore
end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFiniteTowerNormStatement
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
# Ordinary norms in finite towers of rational fixed fields

This leaf compares the abstract relative norm in the rational idèle-class
direct limit with the ordinary idèle-class norm for a finite fixed-field
tower.  The upper field need not be Galois over the lower field.

The construction is kept separate from the foundational direct-limit norm
module so that the normal-closure and coset-product proof elaborates in a
fresh command environment.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology
open FiniteTowerNormCore

/-- The finite absolute quotient attached to a rational fixed field. -/
abbrev rationalFixedFieldAbsoluteQuotient
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)) :=
  (baseField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
    extensionSubgroup
      (baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
      K (le_baseField K)

/-- The finite relative quotient attached to an inclusion of rational
fixed fields. -/
abbrev rationalFixedFieldRelativeQuotient
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup) :=
  K.toSubgroup ⧸ extensionSubgroup K L hLK

/-- The proposition that the abstract relative norm agrees with the ordinary
idele-class norm on a finite tower of rational fixed fields. -/
@[irreducible] noncomputable def
    rationalAbstractRelativeFixedFieldNormStatement
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite (rationalFixedFieldAbsoluteQuotient K)]
    [hfinite : Finite
      (rationalFixedFieldRelativeQuotient K L hLK)] : Prop :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  ∀ c : IdeleClassGroup E,
    relativeNorm rationalIdeleClassRepresentation K L hLK
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
          K L hLK (Additive.ofMul c)) =
      rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul (_root_.ideleClassNorm F E c))

/-- The pointwise comparison between the abstract coset action and the
ordinary class embedding into a common rational normal closure. -/
@[irreducible] noncomputable def
    rationalRelativeFixedFieldCosetActionStatement
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite (rationalFixedFieldAbsoluteQuotient K)]
    [hfinite : Finite
      (rationalFixedFieldRelativeQuotient K L hLK)] : Prop :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsScalarTower F E (SeparableClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq' (by ext x; rfl)
  let N := IntermediateField.normalClosure F E (SeparableClosure ℚ)
  let Nℚ := N.restrictScalars ℚ
  let hFE : F ≤ E.restrictScalars ℚ :=
    abstractFixedField_le ℚ (SeparableClosure ℚ) hLK
  let hEN : E.restrictScalars ℚ ≤ Nℚ := fun _ hx =>
    IntermediateField.le_normalClosure E hx
  let hFN : F ≤ Nℚ := hFE.trans hEN
  letI : Algebra F N :=
    (IntermediateField.inclusion hFN).toRingHom.toAlgebra
  letI : IsScalarTower ℚ F N :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional F N :=
    normalClosure.is_finiteDimensional F E (SeparableClosure ℚ)
  letI : FiniteDimensional ℚ N := FiniteDimensional.trans ℚ F N
  letI : NumberField N := NumberField.of_module_finite ℚ N
  letI : FiniteDimensional ℚ Nℚ := by
    change FiniteDimensional ℚ N
    infer_instance
  let U := rationalNormalClosure Nℚ
  let hNU : Nℚ ≤
      (U : IntermediateField ℚ (SeparableClosure ℚ)) := by
    change Nℚ ≤ IntermediateField.normalClosure
      ℚ Nℚ (SeparableClosure ℚ)
    exact IntermediateField.le_normalClosure Nℚ
  let hFU : F ≤
      (U : IntermediateField ℚ (SeparableClosure ℚ)) := hFN.trans hNU
  letI : Algebra F U :=
    (IntermediateField.inclusion hFU).toRingHom.toAlgebra
  letI : IsScalarTower ℚ F U :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional F U := FiniteDimensional.right ℚ F U
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  letI : Fintype Q := Fintype.ofFinite Q
  let liftCoset : Q → (E →ₐ[F] N) := fun q =>
    normalClosureLiftAlgHom
      (abstractFixedFieldCosetToAlgHom
        ℚ (SeparableClosure ℚ) K L hLK q)
  let jNU : N →ₐ[F] U :=
    algHomOfCompatibleRingHom
      (IntermediateField.inclusion hNU).toRingHom
      (fun _ => rfl)
  ∀ (c : IdeleClassGroup E) (q : Q),
    Additive.toMul
        ((relativeCosetAction rationalIdeleClassRepresentation
          K L hLK
          (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
            K L hLK (Additive.ofMul c)) q :
          Additive rationalIdeleClassDirectLimit)) =
      rationalIntermediateIdeleClassToDirectLimit
        (U : IntermediateField ℚ (SeparableClosure ℚ))
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F) (L := U)
          (RelativeIdeleGroup.classEmbedding
            (jNU.comp (liftCoset q))
            ((_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := F) (L := E)).symm c)))


end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.RationalCyclotomicFinitePlace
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
# Unramified finite places of rational cyclotomic levels

This file connects the cyclotomic ramification-index formula over `ℤ`
to the finite-place completions used by the global Artin map.  A rational
prime outside the conductor is unramified at the actual chosen extension
of its normalized finite-place absolute value.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (q : Nat.Primes) : Fact q.1.Prime :=
  ⟨q.2⟩

/-- The height-one prime of `𝓞 ℚ` indexed by `q` lies over the principal
prime ideal `(q)` of `ℤ`. -/
theorem rationalPrime_liesOver_integerSpan
    (q : Nat.Primes) :
    (RayClass.rationalPrime q).asIdeal.LiesOver
      (Ideal.span {(q.1 : ℤ)}) := by
  constructor
  change
    Ideal.span {(q.1 : ℤ)} =
      (RayClass.rationalPrime q).asIdeal.comap
        (algebraMap ℤ (𝓞 ℚ))
  rw [← RayClass.natGenerator_rationalPrime q,
    Rat.HeightOneSpectrum.span_natGenerator]
  have hAlgebraMap :
      (algebraMap ℤ (𝓞 ℚ)) =
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom :=
    Subsingleton.elim _ _
  rw [hAlgebraMap]
  exact Ideal.map_comap_of_equiv _

/-- The centre of the chosen finite-place extension in a rational
cyclotomic level is algebraically unramified away from the level. -/
theorem rationalCyclotomicLevel_isUnramifiedAt_chosenFinitePlaceCentre
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ)) :
    Algebra.IsUnramifiedAt (𝓞 ℚ)
      (finitePlaceExtensionCentre
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel m)
        (RayClass.rationalPrime q)
        (chosenFinitePlaceExtension
          (L := KummerTheory.rationalCyclotomicLevel m)
          (RayClass.rationalPrime q))).asIdeal := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime q
  let L :=
    KummerTheory.rationalCyclotomicLevel m
  let W :=
    finitePlaceExtensionCentre
      (K := ℚ) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  change Algebra.IsUnramifiedAt (𝓞 ℚ) W.asIdeal
  let hWv : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := ℚ) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  let hvq :
      v.asIdeal.LiesOver (Ideal.span {(q.1 : ℤ)}) := by
    dsimp only [v]
    exact rationalPrime_liesOver_integerSpan q
  let hWq :
      W.asIdeal.LiesOver (Ideal.span {(q.1 : ℤ)}) :=
    Ideal.LiesOver.trans W.asIdeal v.asIdeal
      (Ideal.span {(q.1 : ℤ)})
  have hAbsolute :
      W.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
      q.1 L W.asIdeal hq
  have hTower :
      W.asIdeal.ramificationIdx ℤ =
        v.asIdeal.ramificationIdx ℤ *
          W.asIdeal.ramificationIdx (𝓞 ℚ) :=
    Ideal.ramificationIdx_tower
      (R := ℤ) v.asIdeal W.asIdeal
  have hRelative :
      W.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    Nat.eq_one_of_mul_eq_one_left
      (hTower.symm.trans hAbsolute)
  exact Ideal.ramificationIdx_eq_one_iff.mp hRelative

/-- A rational cyclotomic level is unramified at every chosen finite
place whose underlying rational prime does not divide the level. -/
theorem rationalCyclotomicLevel_chosenFinitePlaceIsUnramified
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ)) :
    ChosenFinitePlaceIsUnramified
      (K := ℚ)
      (L := KummerTheory.rationalCyclotomicLevel m)
      (RayClass.rationalPrime q) := by
  apply chosenFinitePlaceIsUnramified_of_isUnramifiedAt
  exact
    rationalCyclotomicLevel_isUnramifiedAt_chosenFinitePlaceCentre
      m q hq

end Reciprocity
end GlobalClassFieldTheory

end

end
