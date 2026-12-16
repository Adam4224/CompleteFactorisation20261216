-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0138
public import DZ436.P0155
public import DZ436.P0172
public import DZ436.P0181
public import DZ436.P0204
public import DZ436.P0116
public import DZ436.P0171
public import DZ436.P0146
public import DZ436.P0207
public import DZ436.P0208
public import DZ436.P0173
public import DZ436.P0200
public import DZ436.P0176
public import DZ436.P0186
public import DZ436.P0134
public import DZ436.P0187

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitFiniteTowerNormProof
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
# Proof of ordinary norm comparison in finite towers of rational fixed fields

This proof leaf installs the canonical finite-tower context once and splits
the normal-closure embedding calculation, the pointwise coset action, and the
finite product calculation into separate commands.  The public theorem is a
thin wrapper around those providers.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology
open FiniteTowerNormCore

section RationalFiniteTower

variable
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite (rationalFixedFieldAbsoluteQuotient K)]
    [hfinite : Finite
      (rationalFixedFieldRelativeQuotient K L hLK)]

local notation "F₀" =>
  abstractFixedField ℚ (SeparableClosure ℚ) K
local notation "E₀" =>
  abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
local notation "N₀" =>
  IntermediateField.normalClosure F₀ E₀ (SeparableClosure ℚ)
 abbrev rationalFiniteTowerRestrictedNormal :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  IntermediateField.restrictScalars ℚ N₀
 abbrev rationalFiniteTowerRestrictedUpper :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  IntermediateField.restrictScalars ℚ E₀
local notation "EQ₀" =>
  rationalFiniteTowerRestrictedUpper K L hLK
local notation "NQ₀" =>
  rationalFiniteTowerRestrictedNormal K L hLK
local notation "U₀" => rationalNormalClosure NQ₀
local notation "Q₀" =>
  K.toSubgroup ⧸ extensionSubgroup K L hLK

noncomputable local instance rationalFiniteTowerLowerFiniteDimensional :
    FiniteDimensional ℚ F₀ :=
  abstractFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K hKfinite

noncomputable local instance rationalFiniteTowerUpperFiniteDimensional :
    FiniteDimensional F₀ E₀ :=
  abstractRelativeFixedField_finiteDimensional
    ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite

local instance rationalFiniteTowerLowerUpperScalarTower :
    IsScalarTower ℚ F₀ E₀ :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance rationalFiniteTowerUpperAbsoluteFiniteDimensional :
    FiniteDimensional ℚ E₀ :=
  FiniteDimensional.trans ℚ F₀ E₀

noncomputable local instance rationalFiniteTowerRestrictedUpperFiniteDimensional :
    FiniteDimensional ℚ EQ₀ := by
  change FiniteDimensional ℚ E₀
  infer_instance

noncomputable local instance rationalFiniteTowerLowerNumberField :
    NumberField F₀ :=
  NumberField.of_module_finite ℚ F₀

noncomputable local instance rationalFiniteTowerUpperNumberField :
    NumberField E₀ :=
  NumberField.of_module_finite ℚ E₀

local instance rationalFiniteTowerUpperSeparableClosureScalarTower :
    IsScalarTower F₀ E₀ (SeparableClosure ℚ) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)

omit hKfinite hfinite in
private theorem rationalFiniteTower_lower_le_upper :
    F₀ ≤ IntermediateField.restrictScalars ℚ E₀ :=
  abstractFixedField_le ℚ (SeparableClosure ℚ) hLK

omit hKfinite hfinite in
private theorem rationalFiniteTower_upper_le_normal :
    IntermediateField.restrictScalars ℚ E₀ ≤ NQ₀ := by
  intro x hx
  exact IntermediateField.le_normalClosure E₀ hx

omit hKfinite hfinite in
private theorem rationalFiniteTower_lower_le_normal :
    F₀ ≤ NQ₀ :=
  (rationalFiniteTower_lower_le_upper K L hLK).trans
    (rationalFiniteTower_upper_le_normal K L hLK)

local instance rationalFiniteTowerNormalScalarTower :
    IsScalarTower ℚ F₀ N₀ :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

noncomputable local instance rationalFiniteTowerNormalFiniteDimensional :
    FiniteDimensional F₀ N₀ :=
  normalClosure.is_finiteDimensional F₀ E₀ (SeparableClosure ℚ)

noncomputable local instance rationalFiniteTowerNormalAbsoluteFiniteDimensional :
    FiniteDimensional ℚ N₀ :=
  FiniteDimensional.trans ℚ F₀ N₀

noncomputable local instance rationalFiniteTowerNormalNumberField :
    NumberField N₀ :=
  NumberField.of_module_finite ℚ N₀

noncomputable local instance rationalFiniteTowerRestrictedNormalFiniteDimensional :
    FiniteDimensional ℚ NQ₀ := by
  change FiniteDimensional ℚ N₀
  infer_instance

 theorem rationalFiniteTower_normal_le_rationalNormalClosure :
    NQ₀ ≤ (U₀ : IntermediateField ℚ (SeparableClosure ℚ)) := by
  change NQ₀ ≤ IntermediateField.normalClosure
    ℚ NQ₀ (SeparableClosure ℚ)
  exact IntermediateField.le_normalClosure NQ₀

 theorem rationalFiniteTower_lower_le_rationalNormalClosure :
    F₀ ≤ (U₀ : IntermediateField ℚ (SeparableClosure ℚ)) :=
  (rationalFiniteTower_lower_le_normal K L hLK).trans
    (rationalFiniteTower_normal_le_rationalNormalClosure K L hLK)

 theorem rationalFiniteTower_upper_le_rationalNormalClosure :
    IntermediateField.restrictScalars ℚ E₀ ≤
      (U₀ : IntermediateField ℚ (SeparableClosure ℚ)) :=
  (rationalFiniteTower_upper_le_normal K L hLK).trans
    (rationalFiniteTower_normal_le_rationalNormalClosure K L hLK)

local instance rationalFiniteTowerRationalNormalClosureLowerAlgebra :
    Algebra F₀ U₀ :=
  (IntermediateField.inclusion
    (rationalFiniteTower_lower_le_rationalNormalClosure K L hLK)).toRingHom.toAlgebra

local instance rationalFiniteTowerRationalNormalClosureUpperAlgebra :
    Algebra E₀ U₀ :=
  (IntermediateField.inclusion
    (rationalFiniteTower_upper_le_rationalNormalClosure K L hLK)).toRingHom.toAlgebra

local instance rationalFiniteTowerRationalNormalClosureNormalAlgebra :
    Algebra N₀ U₀ :=
  (IntermediateField.inclusion
    (rationalFiniteTower_normal_le_rationalNormalClosure K L hLK)).toRingHom.toAlgebra

local instance rationalFiniteTowerRationalNormalClosureLowerScalarTower :
    IsScalarTower ℚ F₀ U₀ :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

local instance rationalFiniteTowerRationalNormalClosureUpperScalarTower :
    IsScalarTower ℚ E₀ U₀ :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

local instance rationalFiniteTowerRationalNormalClosureNormalScalarTower :
    IsScalarTower ℚ N₀ U₀ :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

local instance rationalFiniteTowerLowerUpperClosureScalarTower :
    IsScalarTower F₀ E₀ U₀ :=
  IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)

local instance rationalFiniteTowerLowerNormalClosureScalarTower :
    IsScalarTower F₀ N₀ U₀ :=
  IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)

local instance rationalFiniteTowerClosureSeparableClosureScalarTower :
    IsScalarTower F₀ U₀ (SeparableClosure ℚ) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)

noncomputable local instance rationalFiniteTowerClosureOverUpperFiniteDimensional :
    FiniteDimensional E₀ U₀ :=
  FiniteDimensional.right ℚ E₀ U₀

noncomputable local instance rationalFiniteTowerClosureOverLowerFiniteDimensional :
    FiniteDimensional F₀ U₀ :=
  FiniteDimensional.right ℚ F₀ U₀

noncomputable local instance rationalFiniteTowerClosureOverNormalFiniteDimensional :
    FiniteDimensional N₀ U₀ :=
  FiniteDimensional.right ℚ N₀ U₀

local instance rationalFiniteTowerLowerSeparableClosureGalois :
    IsGalois F₀ (SeparableClosure ℚ) :=
  IsGalois.tower_top_of_isGalois ℚ F₀ (SeparableClosure ℚ)

local instance rationalFiniteTowerNormalGalois : IsGalois F₀ N₀ :=
  IsGalois.normalClosure F₀ E₀ (SeparableClosure ℚ)

local instance rationalFiniteTowerClosureOverLowerGalois : IsGalois F₀ U₀ :=
  IsGalois.tower_top_of_isGalois ℚ F₀ U₀

local instance rationalFiniteTowerClosureOverNormalGalois : IsGalois N₀ U₀ :=
  IsGalois.tower_top_of_isGalois ℚ N₀ U₀

noncomputable local instance rationalFiniteTowerQuotientFintype : Fintype Q₀ :=
  Fintype.ofFinite Q₀

 noncomputable def rationalFiniteTowerCosetEquiv :
    Q₀ ≃ (E₀ →ₐ[F₀] N₀) :=
  (abstractFixedFieldCosetEquivAlgHom
    ℚ (SeparableClosure ℚ) K L hLK).trans
    (normalClosureAlgHomEquiv
      (F := F₀) (E := E₀) (L := SeparableClosure ℚ))

 noncomputable def rationalFiniteTowerNormalInclusion :
    N₀ →ₐ[F₀] U₀ :=
  algHomOfCompatibleRingHom
    (IntermediateField.inclusion
      (rationalFiniteTower_normal_le_rationalNormalClosure K L hLK)).toRingHom
    (fun _ => rfl)

 noncomputable def rationalFiniteTowerUpperInclusion :
    E₀ →ₐ[ℚ] U₀ :=
  IntermediateField.inclusion
    (rationalFiniteTower_upper_le_rationalNormalClosure K L hLK)

 noncomputable def rationalFiniteTowerRelativeClass
    (c : IdeleClassGroup E₀) :
    RelativeIdeleGroup.ClassGroup F₀ E₀ :=
  (_root_.relativeIdeleClassBaseChangeMulEquiv
    (K := F₀) (L := E₀)).symm c

 noncomputable def rationalFiniteTowerRationalRelativeClass
    (c : IdeleClassGroup E₀) :
    RelativeIdeleGroup.ClassGroup ℚ E₀ :=
  (_root_.relativeIdeleClassBaseChangeMulEquiv
    (K := ℚ) (L := E₀)).symm c

 noncomputable def rationalFiniteTowerEmbeddedClass
    (c : IdeleClassGroup E₀) (q : Q₀) : IdeleClassGroup U₀ :=
  _root_.relativeIdeleClassBaseChangeMulEquiv
    (K := F₀) (L := U₀)
    (RelativeIdeleGroup.classEmbedding
      ((rationalFiniteTowerNormalInclusion K L hLK).comp
        (rationalFiniteTowerCosetEquiv K L hLK q))
      (rationalFiniteTowerRelativeClass K L hLK c))

private theorem rationalFiniteTowerCoset_comp_normalInclusion
    (q : Q₀) :
    (IsScalarTower.toAlgHom F₀ U₀ (SeparableClosure ℚ)).comp
        ((rationalFiniteTowerNormalInclusion K L hLK).comp
          (rationalFiniteTowerCosetEquiv K L hLK q)) =
      abstractFixedFieldCosetToAlgHom
        ℚ (SeparableClosure ℚ) K L hLK q := by
  apply AlgHom.ext
  intro x
  change
    ((normalClosure.algHomEquiv
      F₀ E₀ (SeparableClosure ℚ))
        ((normalClosure.algHomEquiv
          F₀ E₀ (SeparableClosure ℚ)).symm
          (abstractFixedFieldCosetToAlgHom
            ℚ (SeparableClosure ℚ) K L hLK q))) x = _
  exact DFunLike.congr_fun
    ((normalClosure.algHomEquiv
      F₀ E₀ (SeparableClosure ℚ)).apply_symm_apply
      (abstractFixedFieldCosetToAlgHom
        ℚ (SeparableClosure ℚ) K L hLK q)) x

private theorem rationalFiniteTower_restrictedEmbedding
    (sigma : K.toSubgroup) :
    (AlgEquiv.restrictNormalHom U₀ sigma.1).toAlgHom.comp
        (rationalFiniteTowerUpperInclusion K L hLK) =
      ((rationalFiniteTowerNormalInclusion K L hLK).comp
        (rationalFiniteTowerCosetEquiv K L hLK
          (QuotientGroup.mk sigma))).restrictScalars ℚ := by
  apply AlgHom.ext
  intro x
  apply (IsScalarTower.toAlgHom ℚ U₀
    (SeparableClosure ℚ)).injective
  change
    algebraMap U₀ (SeparableClosure ℚ)
        ((AlgEquiv.restrictNormalHom U₀ sigma.1)
          (rationalFiniteTowerUpperInclusion K L hLK x)) =
      algebraMap U₀ (SeparableClosure ℚ)
        ((rationalFiniteTowerNormalInclusion K L hLK)
          (rationalFiniteTowerCosetEquiv K L hLK
            (QuotientGroup.mk sigma) x))
  calc
    algebraMap U₀ (SeparableClosure ℚ)
        ((AlgEquiv.restrictNormalHom U₀ sigma.1)
          (rationalFiniteTowerUpperInclusion K L hLK x)) =
      sigma.1
        (algebraMap U₀ (SeparableClosure ℚ)
          (rationalFiniteTowerUpperInclusion K L hLK x)) :=
      AlgEquiv.restrictNormal_commutes sigma.1 U₀
        (rationalFiniteTowerUpperInclusion K L hLK x)
    _ = sigma.1 (x : SeparableClosure ℚ) := by rfl
    _ = (abstractFixedFieldCosetToAlgHom
        ℚ (SeparableClosure ℚ) K L hLK
          (QuotientGroup.mk sigma)) x := by rfl
    _ = algebraMap U₀ (SeparableClosure ℚ)
        ((rationalFiniteTowerNormalInclusion K L hLK)
          (rationalFiniteTowerCosetEquiv K L hLK
            (QuotientGroup.mk sigma) x)) :=
      (DFunLike.congr_fun
        (rationalFiniteTowerCoset_comp_normalInclusion K L hLK
          (QuotientGroup.mk sigma)) x).symm

private theorem rationalFiniteTower_representativeAction
    (c : IdeleClassGroup E₀) (sigma : K.toSubgroup) :
    Additive.toMul
        (Additive.ofMul
          (sigma.1 •
            rationalIntermediateIdeleClassToDirectLimit EQ₀ c)) =
      rationalIntermediateIdeleClassToDirectLimit U₀
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := U₀)
          (RelativeIdeleGroup.classEmbedding
            ((AlgEquiv.restrictNormalHom U₀ sigma.1).toAlgHom.comp
              (rationalFiniteTowerUpperInclusion K L hLK))
            (rationalFiniteTowerRationalRelativeClass K L hLK c))) := by
  let dℚ := rationalFiniteTowerRationalRelativeClass K L hLK c
  let tau := AlgEquiv.restrictNormalHom U₀ sigma.1
  let jEU := rationalFiniteTowerUpperInclusion K L hLK
  rw [toMul_ofMul]
  have hlevel :
      rationalIntermediateIdeleClassToDirectLimit EQ₀ c =
        rationalRelativeIdeleClassToDirectLimit U₀
          (RelativeIdeleGroup.classEmbedding jEU dℚ) := by
    exact rationalIntermediateIdeleClassToDirectLimit_classEmbedding
      EQ₀ U₀
      (rationalFiniteTower_upper_le_rationalNormalClosure K L hLK) c
  rw [hlevel]
  rw [rationalFiniteGaloisIdeleClassToDirectLimit_baseChange]
  change
    sigma.1 •
        (⟦⟨U₀, RelativeIdeleGroup.classEmbedding jEU dℚ⟩⟧ :
          rationalIdeleClassDirectLimit) = _
  rw [DirectLimit.smul_def]
  apply congrArg
    (fun z : RelativeIdeleGroup.ClassGroup ℚ U₀ =>
      (⟦⟨U₀, z⟩⟧ : rationalIdeleClassDirectLimit))
  exact classEmbedding_smul_eq_classEmbedding_comp jEU tau dℚ

private theorem rationalRelativeFixedFieldCosetActionPointwise
    (c : IdeleClassGroup E₀) (q : Q₀) :
    Additive.toMul
        ((relativeCosetAction rationalIdeleClassRepresentation
          K L hLK
          (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
            K L hLK (Additive.ofMul c)) q :
          Additive rationalIdeleClassDirectLimit)) =
      rationalIntermediateIdeleClassToDirectLimit
        (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
        (rationalFiniteTowerEmbeddedClass K L hLK c q) := by
  let dℚ := rationalFiniteTowerRationalRelativeClass K L hLK c
  let dF := rationalFiniteTowerRelativeClass K L hLK c
  let a :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK (Additive.ofMul c)
  let term : Q₀ → Additive rationalIdeleClassDirectLimit :=
    fun q =>
      (relativeCosetAction rationalIdeleClassRepresentation
        K L hLK a q : Additive rationalIdeleClassDirectLimit)
  change
    Additive.toMul (term q) =
      rationalIntermediateIdeleClassToDirectLimit
        (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F₀) (L := U₀)
          (RelativeIdeleGroup.classEmbedding
            ((rationalFiniteTowerNormalInclusion K L hLK).comp
              (rationalFiniteTowerCosetEquiv K L hLK q)) dF))
  have hbase (f : E₀ →ₐ[F₀] U₀) :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := U₀)
          (RelativeIdeleGroup.classEmbedding
            (f.restrictScalars ℚ) dℚ) =
        _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F₀) (L := U₀)
          (RelativeIdeleGroup.classEmbedding f dF) := by
    exact relativeIdeleClassBaseChange_classEmbedding_changeBase
      (k := ℚ) (F := F₀) (E := E₀) (U := U₀) f c
  rw [← hbase ((rationalFiniteTowerNormalInclusion K L hLK).comp
    (rationalFiniteTowerCosetEquiv K L hLK q))]
  obtain ⟨sigma, rfl⟩ :=
    QuotientGroup.mk_surjective q
  rw [← rationalFiniteTower_restrictedEmbedding K L hLK sigma]
  change
    Additive.toMul
        (Additive.ofMul
          (sigma.1 • rationalIntermediateIdeleClassToDirectLimit EQ₀ c)) =
      rationalIntermediateIdeleClassToDirectLimit U₀
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := U₀)
          (RelativeIdeleGroup.classEmbedding
            ((AlgEquiv.restrictNormalHom U₀ sigma.1).toAlgHom.comp
              (rationalFiniteTowerUpperInclusion K L hLK)) dℚ))
  exact rationalFiniteTower_representativeAction K L hLK c sigma

private theorem rationalFiniteTower_product_embeddedClass
    (c : IdeleClassGroup E₀) :
    ∏ q : Q₀, rationalFiniteTowerEmbeddedClass K L hLK c q =
      _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F₀) (L := U₀)
        (RelativeIdeleGroup.classEmbedding
          (rationalFiniteTowerNormalInclusion K L hLK)
          (RelativeIdeleGroup.classInclusion F₀ N₀
            (RelativeIdeleGroup.classNorm F₀ E₀
              (rationalFiniteTowerRelativeClass K L hLK c)))) := by
  unfold rationalFiniteTowerEmbeddedClass
  exact relativeIdeleClassBaseChange_prod_embeddings
    (rationalFiniteTowerCosetEquiv K L hLK)
    (rationalFiniteTowerNormalInclusion K L hLK)
    (rationalFiniteTowerRelativeClass K L hLK c)

private theorem rationalFiniteTowerNormalInclusion_eq_toAlgHom :
    rationalFiniteTowerNormalInclusion K L hLK =
      IsScalarTower.toAlgHom F₀ N₀ U₀ := by
  apply AlgHom.ext
  intro x
  rfl

private theorem rationalFiniteTowerLowerInclusion_eq_toAlgHom :
    IntermediateField.inclusion
        (rationalFiniteTower_lower_le_rationalNormalClosure K L hLK) =
      IsScalarTower.toAlgHom ℚ F₀ U₀ := by
  apply AlgHom.ext
  intro x
  rfl

private theorem rationalFiniteTower_ideleClassExtension_comp_apply
    (x : IdeleClassGroup F₀) :
    _root_.ideleClassExtension N₀ U₀
        (_root_.ideleClassExtension F₀ N₀ x) =
      _root_.ideleClassExtension F₀ U₀ x := by
  have hcomp :
      (_root_.ideleClassExtension N₀ U₀).comp
          (_root_.ideleClassExtension F₀ N₀) =
        _root_.ideleClassExtension F₀ U₀ :=
    _root_.ideleClassExtension_comp
      (K := F₀) (L := U₀) N₀
  exact DFunLike.congr_fun hcomp x

private theorem rationalFiniteTower_baseChange_classInclusion
    (x : IdeleClassGroup F₀) :
    _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F₀) (L := N₀)
        (RelativeIdeleGroup.classInclusion F₀ N₀ x) =
      _root_.ideleClassExtension F₀ N₀ x :=
  _root_.relativeIdeleClassBaseChangeMulEquiv_classInclusion
    (K := F₀) (L := N₀) x

private theorem
    rationalFiniteTower_baseChange_normalInclusion_classInclusion
    (x : IdeleClassGroup F₀) :
    _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F₀) (L := U₀)
        (RelativeIdeleGroup.classEmbedding
          (rationalFiniteTowerNormalInclusion K L hLK)
          (RelativeIdeleGroup.classInclusion F₀ N₀ x)) =
      _root_.ideleClassExtension F₀ U₀ x := by
  rw [rationalFiniteTowerNormalInclusion_eq_toAlgHom K L hLK]
  rw [relativeIdeleClassBaseChange_classEmbedding_toAlgHom
    (K := F₀) (M := N₀) (L := U₀)]
  exact
    (congrArg (_root_.ideleClassExtension N₀ U₀)
      (rationalFiniteTower_baseChange_classInclusion K L hLK x)).trans
        (rationalFiniteTower_ideleClassExtension_comp_apply K L hLK x)

private theorem rationalFiniteTower_directLimit_ideleClassExtension
    (x : IdeleClassGroup F₀) :
    rationalIntermediateIdeleClassToDirectLimit
        (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
        (_root_.ideleClassExtension F₀ U₀ x) =
      rationalIntermediateIdeleClassToDirectLimit F₀ x := by
  let dℚF : RelativeIdeleGroup.ClassGroup ℚ F₀ :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := F₀)).symm x
  have hext := rationalIntermediateIdeleClassToDirectLimit_extension
    (rationalFiniteTower_lower_le_rationalNormalClosure K L hLK) dℚF
  rw [rationalFiniteTowerLowerInclusion_eq_toAlgHom K L hLK] at hext
  rw [relativeIdeleClassBaseChange_classEmbedding_toAlgHom
    (K := ℚ) (M := F₀) (L := U₀) dℚF] at hext
  rw [(_root_.relativeIdeleClassBaseChangeMulEquiv
    (K := ℚ) (L := F₀)).apply_symm_apply] at hext
  exact hext

private theorem rationalFiniteTower_relativeClassNorm_eq_ordinaryNorm
    (c : IdeleClassGroup E₀) :
    RelativeIdeleGroup.classNorm F₀ E₀
        (rationalFiniteTowerRelativeClass K L hLK c) =
      _root_.ideleClassNorm F₀ E₀ c := by
  let d := rationalFiniteTowerRelativeClass K L hLK c
  have hd :
      _root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F₀) (L := E₀) d = c := by
    dsimp only [d, rationalFiniteTowerRelativeClass]
    exact (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := F₀) (L := E₀)).apply_symm_apply c
  calc
    RelativeIdeleGroup.classNorm F₀ E₀ d =
        _root_.ideleClassNorm F₀ E₀
          (_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := F₀) (L := E₀) d) :=
      (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange d).symm
    _ = _root_.ideleClassNorm F₀ E₀ c :=
      congrArg (_root_.ideleClassNorm F₀ E₀) hd

private theorem rationalFiniteTower_directLimit_extension_eq_norm
    (c : IdeleClassGroup E₀) :
    rationalIntermediateIdeleClassToDirectLimit
        (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := F₀) (L := U₀)
          (RelativeIdeleGroup.classEmbedding
            (rationalFiniteTowerNormalInclusion K L hLK)
            (RelativeIdeleGroup.classInclusion F₀ N₀
              (RelativeIdeleGroup.classNorm F₀ E₀
                (rationalFiniteTowerRelativeClass K L hLK c))))) =
      rationalIntermediateIdeleClassToDirectLimit F₀
        (_root_.ideleClassNorm F₀ E₀ c) := by
  calc
    rationalIntermediateIdeleClassToDirectLimit
        (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
        (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F₀) (L := U₀)
        (RelativeIdeleGroup.classEmbedding
          (rationalFiniteTowerNormalInclusion K L hLK)
          (RelativeIdeleGroup.classInclusion F₀ N₀
            (RelativeIdeleGroup.classNorm F₀ E₀
              (rationalFiniteTowerRelativeClass K L hLK c))))) =
      rationalIntermediateIdeleClassToDirectLimit U₀
        (_root_.ideleClassExtension F₀ U₀
          (RelativeIdeleGroup.classNorm F₀ E₀
            (rationalFiniteTowerRelativeClass K L hLK c))) := by
      apply congrArg
        (rationalIntermediateIdeleClassToDirectLimit
          (U₀ : IntermediateField ℚ (SeparableClosure ℚ)))
      exact
        rationalFiniteTower_baseChange_normalInclusion_classInclusion
          K L hLK
          (RelativeIdeleGroup.classNorm F₀ E₀
            (rationalFiniteTowerRelativeClass K L hLK c))
    _ = rationalIntermediateIdeleClassToDirectLimit F₀
        (RelativeIdeleGroup.classNorm F₀ E₀
          (rationalFiniteTowerRelativeClass K L hLK c)) :=
      rationalFiniteTower_directLimit_ideleClassExtension K L hLK _
    _ = rationalIntermediateIdeleClassToDirectLimit F₀
        (_root_.ideleClassNorm F₀ E₀ c) := by
      apply congrArg (rationalIntermediateIdeleClassToDirectLimit F₀)
      exact rationalFiniteTower_relativeClassNorm_eq_ordinaryNorm K L hLK c

private theorem rationalFiniteTower_product_embeddings_eq_norm
    (c : IdeleClassGroup E₀) :
    ∏ q : Q₀,
        rationalIntermediateIdeleClassToDirectLimit
          (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
          (rationalFiniteTowerEmbeddedClass K L hLK c q) =
      rationalIntermediateIdeleClassToDirectLimit F₀
        (_root_.ideleClassNorm F₀ E₀ c) := by
  let g := rationalIntermediateIdeleClassToDirectLimit
    (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
  let b : Q₀ → IdeleClassGroup U₀ := fun q =>
    rationalFiniteTowerEmbeddedClass K L hLK c q
  have hprodMap (s : Finset Q₀) :
      g (s.prod b) = s.prod (fun q => g (b q)) := by
    exact map_prod g b s
  change (∏ q : Q₀, g (b q)) = _
  calc
    ∏ q : Q₀, g (b q) = g (∏ q : Q₀, b q) :=
      (hprodMap Finset.univ).symm
    _ = g (_root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F₀) (L := U₀)
        (RelativeIdeleGroup.classEmbedding
          (rationalFiniteTowerNormalInclusion K L hLK)
          (RelativeIdeleGroup.classInclusion F₀ N₀
            (RelativeIdeleGroup.classNorm F₀ E₀
              (rationalFiniteTowerRelativeClass K L hLK c))))) := by
      exact congrArg g
        (rationalFiniteTower_product_embeddedClass K L hLK c)
    _ = rationalIntermediateIdeleClassToDirectLimit F₀
        (_root_.ideleClassNorm F₀ E₀ c) :=
      rationalFiniteTower_directLimit_extension_eq_norm K L hLK c

private theorem rationalAbstractRelativeFixedFieldNormCore
    (c : IdeleClassGroup E₀) :
    relativeNorm rationalIdeleClassRepresentation K L hLK
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
          K L hLK (Additive.ofMul c)) =
      rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul (_root_.ideleClassNorm F₀ E₀ c)) := by
  let a :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK (Additive.ofMul c)
  let term : Q₀ → Additive rationalIdeleClassDirectLimit :=
    fun q =>
      (relativeCosetAction rationalIdeleClassRepresentation
        K L hLK a q : Additive rationalIdeleClassDirectLimit)
  apply Subtype.ext
  apply Additive.toMul.injective
  change
    Additive.toMul (∑ q : Q₀, term q) =
      rationalIntermediateIdeleClassToDirectLimit F₀
        (_root_.ideleClassNorm F₀ E₀ c)
  rw [toMul_sum]
  calc
    ∏ q : Q₀, Additive.toMul (term q) =
        ∏ q : Q₀,
          rationalIntermediateIdeleClassToDirectLimit
            (U₀ : IntermediateField ℚ (SeparableClosure ℚ))
            (rationalFiniteTowerEmbeddedClass K L hLK c q) := by
      apply Finset.prod_congr rfl
      intro q _
      exact rationalRelativeFixedFieldCosetActionPointwise K L hLK c q
    _ = rationalIntermediateIdeleClassToDirectLimit F₀
        (_root_.ideleClassNorm F₀ E₀ c) :=
      rationalFiniteTower_product_embeddings_eq_norm K L hLK c

/-- The abstract relative norm agrees with the ordinary idèle-class norm
for every finite tower of rational fixed fields. -/
theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_relativeNorm_ofFiniteTower :
    rationalAbstractRelativeFixedFieldNormStatement K L hLK := by
  unfold rationalAbstractRelativeFixedFieldNormStatement
  intro F E c
  exact rationalAbstractRelativeFixedFieldNormCore K L hLK c

end RationalFiniteTower

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidueAbelianizationNaturality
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
# Naturality of finite-Galois global reciprocity in abelianizations

For a finite tower `K ⊆ M ⊆ N` with `N / K` Galois, this file proves
that ordinary idèle-class norm from `M` to `K` corresponds to restriction
from `Gal(N / M)` to `Gal(N / K)`, after passing both Galois groups to their
abelianizations.  The intermediate extension `M / K` is not assumed Galois.
-/

open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open AlgebraicNumberTheory
open LocalClassFieldTheory
open KummerTheory
open CyclicCohomology

 theorem abelianizationNaturalityIdeleClassIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] abelianizationNaturalityIdeleClassIsMulCommutative

/-- Transport by an equality-induced field equivalence leaves the underlying
rational direct-limit idèle class unchanged. -/
private theorem rationalIdeleClassEquivFixed_congr_apply_val
    {A B : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (h : A = B)
    (e : B ≃ₐ[ℚ] A)
    (he : e.trans (IntermediateField.equivOfEq h) =
      (AlgEquiv.refl : B ≃ₐ[ℚ] B))
    (c : Additive (IdeleClassGroup B)) :
    ((rationalIdeleClassEquivFixed A)
        (MulEquiv.toAdditive (ideleClassCongr e) c)).1 =
      ((rationalIdeleClassEquivFixed B) c).1 := by
  cases h
  have he' : e = AlgEquiv.refl := by
    apply AlgEquiv.ext
    intro x
    have hx := DFunLike.congr_fun he x
    change e x = x at hx
    exact hx
  rw [he']
  have hc :
      MulEquiv.toAdditive
          (ideleClassCongr (AlgEquiv.refl : A ≃ₐ[ℚ] A)) c = c := by
    cases c with
    | ofMul c =>
        exact congrArg Additive.ofMul (ideleClassCongr_refl c)
  rw [hc]

private theorem rationalIdeleClassEquivFixed_transport_commonTop_val
    {T : Type} [Field T] [NumberField T]
    {A B : IntermediateField ℚ (SeparableClosure ℚ)}
    [hA : FiniteDimensional ℚ A] [hB : FiniteDimensional ℚ B]
    (h : A = B) (e : T ≃ₐ[ℚ] B) (c : IdeleClassGroup T) :
    ((rationalIdeleClassEquivFixed A)
        (Additive.ofMul (ideleClassCongr (K := T) (M := A)
          (e.trans (IntermediateField.equivOfEq h).symm) c))).1 =
      ((rationalIdeleClassEquivFixed B)
        (Additive.ofMul (ideleClassCongr (K := T) (M := B) e c))).1 := by
  cases h
  have he : e.trans (IntermediateField.equivOfEq (rfl : A = A)).symm = e := by
    ext x
    rfl
  rw [he]

section CommonTop

variable
    (K M N : Type)
    [Field K] [NumberField K]
    [Field M] [NumberField M]
    [Field N] [NumberField N]
    [Algebra K M] [Algebra M N] [Algebra K N]
    [IsScalarTower K M N]

omit [NumberField M] [NumberField N] in
theorem
    commonTopBaseIntermediateFiniteDimensional
    [FiniteDimensional K N] : FiniteDimensional K M :=
  FiniteDimensional.left K M N

omit [NumberField K] [NumberField M] [NumberField N] in
theorem
    commonTopIntermediateTopFiniteDimensional
    [FiniteDimensional K N] : FiniteDimensional M N :=
  FiniteDimensional.right K M N

omit [NumberField K] [NumberField M] [NumberField N] in
theorem
    commonTopIntermediateTopIsGalois
    [FiniteDimensional K N] [IsGalois K N] : IsGalois M N :=
  IsGalois.tower_top_of_isGalois K M N

/-- The two base fixing subgroups obtained from one embedding of the common
top field are nested in the direction dictated by `K ⊆ M`. -/
theorem numberFieldEmbeddedBaseSubgroup_le_of_commonTop
    (j : N →ₐ[ℚ] SeparableClosure ℚ) :
    (numberFieldEmbeddedBaseSubgroup M N j).toSubgroup ≤
      (numberFieldEmbeddedBaseSubgroup K N j).toSubgroup := by
  change
    (numberFieldEmbeddedLowerEmbedding M N j).fieldRange.fixingSubgroup ≤
      (numberFieldEmbeddedLowerEmbedding K N j).fieldRange.fixingSubgroup
  apply
    (numberFieldEmbeddedLowerEmbedding K N j).fieldRange.fixingSubgroup_le
  intro x hx
  rcases hx with ⟨y, rfl⟩
  refine ⟨algebraMap K M y, ?_⟩
  change
    j (algebraMap M N (algebraMap K M y)) =
      j (algebraMap K N y)
  rw [IsScalarTower.algebraMap_apply K M N]

/-- In a common finite Galois overfield, the quotient between the two base
fixing subgroups is finite even when the intermediate extension is not
Galois. -/
theorem
    numberFieldEmbeddedBaseChangeExtensionQuotient_finite_of_commonTop
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ) :
    let H := numberFieldEmbeddedBaseSubgroup K N j
    let H' := numberFieldEmbeddedBaseSubgroup M N j
    let hH'H := numberFieldEmbeddedBaseSubgroup_le_of_commonTop K M N j
    Finite
      (H.toSubgroup ⧸
        extensionSubgroup H H' hH'H) := by
  dsimp only
  let H := numberFieldEmbeddedBaseSubgroup K N j
  let H' := numberFieldEmbeddedBaseSubgroup M N j
  let J := numberFieldEmbeddedTopSubgroup K N j
  let hJH := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j
  let hJH' : J.toSubgroup ≤ H'.toSubgroup :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup M N j
  let hH'H := numberFieldEmbeddedBaseSubgroup_le_of_commonTop K M N j
  let lower := extensionSubgroup H J hJH
  let intermediate := extensionSubgroup H H' hH'H
  have hle : lower ≤ intermediate := by
    intro sigma hsigma
    rw [mem_extensionSubgroup_iff] at hsigma ⊢
    exact hJH' hsigma
  let : Finite (H.toSubgroup ⧸ lower) := by
    exact numberFieldEmbeddedExtensionQuotient_finite K N j
  let : lower.FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  let : intermediate.FiniteIndex :=
    Subgroup.finiteIndex_of_le hle
  exact Subgroup.finite_quotient_of_finiteIndex

/-- The abelianized quotient of an explicitly embedded finite Galois tower
is the abelianization of its actual Galois group. -/
noncomputable def
    numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ) :
    Additive
        (Group.Abelianization
          (numberFieldEmbeddedFiniteGaloisSubextension K N j).extensionQuotient) ≃+
      Additive (Group.Abelianization Gal(N / K)) :=
  MulEquiv.toAdditive
    (MulEquiv.abelianizationCongr
      (numberFieldEmbeddedExtensionQuotientEquivGaloisGroup K N j))

/-- The abstract norm-residue symbol followed by the actual Galois
abelianization comparison, with the public finite norm quotient's additive
structure fixed at this boundary. -/
 noncomputable def
    numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ)
    [hRelativeFinite : Finite
      ((numberFieldEmbeddedBaseSubgroup K N j).toSubgroup ⧸
        extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j))] :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldEmbeddedBaseSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j) ≃+
      Additive (Group.Abelianization Gal(N / K)) := by
  let _ : Finite _ :=
    (numberFieldEmbeddedFiniteAbstractField K N j).finite
  let _ :
      (extensionSubgroup
        (numberFieldEmbeddedBaseSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K N j
  letI : AddCommGroup
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldEmbeddedBaseSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)) :=
    finiteNormQuotientAddCommGroup rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K N j)
      (numberFieldEmbeddedTopSubgroup K N j)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)
  exact
    @AddEquiv.trans
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldEmbeddedBaseSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j))
      (Additive
        (Group.Abelianization
          (numberFieldEmbeddedFiniteGaloisSubextension K N j).extensionQuotient))
      (Additive (Group.Abelianization Gal(N / K)))
      inferInstance inferInstance inferInstance
      (rationalCyclotomicDegreeData.normResidueSymbol
        rationalIdeleClassRepresentation
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        (numberFieldEmbeddedFiniteAbstractField K N j)
        (numberFieldEmbeddedFiniteGaloisSubextension K N j))
      (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
        K N j)

/-- Evaluation of the typed embedded norm-residue/Galois comparison. -/
private theorem
    numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv_apply
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ)
    [hRelativeFinite : Finite
      ((numberFieldEmbeddedBaseSubgroup K N j).toSubgroup ⧸
        extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j))]
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K N j)
      (numberFieldEmbeddedTopSubgroup K N j)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)) :
    numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv K N j x =
      numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
        K N j
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldEmbeddedFiniteAbstractField K N j)
          (numberFieldEmbeddedFiniteGaloisSubextension K N j) x) := by
  let hBaseFinite :=
    (numberFieldEmbeddedFiniteAbstractField K N j).finite
  let hExtensionNormal :=
    numberFieldEmbeddedExtensionSubgroup_normal K N j
  rfl

/-- The finite-Galois norm-residue map built from an explicitly supplied
embedding of the top field, with target the actual Galois abelianization. -/
noncomputable def globalNormResidueAbelianizationMonoidHomOfEmbedding
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ) :
    IdeleClassGroup K →* Group.Abelianization Gal(N / K) := by
  let hRelativeFinite : Finite
      ((numberFieldEmbeddedBaseSubgroup K N j).toSubgroup ⧸
        extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)) :=
    numberFieldEmbeddedExtensionQuotient_finite K N j
  let e :
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K N).range) ≃*
        Group.Abelianization Gal(N / K) :=
    AddEquiv.toMultiplicative
      ((numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
          K N j).symm.trans
        (numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv
          K N j (hRelativeFinite := hRelativeFinite)))
  exact e.toMonoidHom.comp
    (QuotientGroup.mk' (_root_.ideleClassNorm K N).range)

/-- Evaluation of the explicitly embedded abelianized norm-residue map on
an ordinary idèle class. -/
@[simp]
theorem globalNormResidueAbelianizationMonoidHomOfEmbedding_apply
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ)
    (c : IdeleClassGroup K) :
    letI _ : Finite
        ((numberFieldEmbeddedBaseSubgroup K N j).toSubgroup ⧸
          extensionSubgroup
            (numberFieldEmbeddedBaseSubgroup K N j)
            (numberFieldEmbeddedTopSubgroup K N j)
            (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)) :=
      numberFieldEmbeddedExtensionQuotient_finite K N j
    globalNormResidueAbelianizationMonoidHomOfEmbedding K N j c =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
          K N j
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldEmbeddedFiniteAbstractField K N j)
            (numberFieldEmbeddedFiniteGaloisSubextension K N j)
            (finiteNormClass rationalIdeleClassRepresentation
              (numberFieldEmbeddedBaseSubgroup K N j)
              (numberFieldEmbeddedTopSubgroup K N j)
              (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)
              (numberFieldEmbeddedIdeleClassEquivAmbientFixed
                K N j (Additive.ofMul c))))) := by
  dsimp only
  let hRelativeFinite : Finite
      ((numberFieldEmbeddedBaseSubgroup K N j).toSubgroup ⧸
        extensionSubgroup
          (numberFieldEmbeddedBaseSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup K N j)
          (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)) :=
    numberFieldEmbeddedExtensionQuotient_finite K N j
  have hclass :=
    numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K N j c
  let x :
      FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldEmbeddedBaseSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup K N j)
        (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j) :=
    finiteNormClass rationalIdeleClassRepresentation
      (numberFieldEmbeddedBaseSubgroup K N j)
      (numberFieldEmbeddedTopSubgroup K N j)
      (numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j)
      (numberFieldEmbeddedIdeleClassEquivAmbientFixed
        K N j (Additive.ofMul c))
  let q : Additive
      (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K N).range) :=
    Additive.ofMul
      (QuotientGroup.mk' (_root_.ideleClassNorm K N).range c)
  have hclass' :
      numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
          K N j x = q :=
    hclass
  have htransport :
      (numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
          K N j).symm q = x := by
    exact
      (congrArg
        (numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
          K N j).symm hclass'.symm).trans
        ((numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
          K N j).symm_apply_apply x)
  calc
    globalNormResidueAbelianizationMonoidHomOfEmbedding K N j c =
        Additive.toMul
          (numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv
            K N j (hRelativeFinite := hRelativeFinite)
            ((numberFieldEmbeddedFiniteNormQuotientEquivIdeleClassNormQuotient
              K N j).symm q)) := by
      rfl
    _ =
        Additive.toMul
          (numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv
            K N j (hRelativeFinite := hRelativeFinite) x) :=
      congrArg
        (fun y =>
          Additive.toMul
            (numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv
              K N j (hRelativeFinite := hRelativeFinite) y))
        htransport
    _ =
        Additive.toMul
          (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
            K N j
            (rationalCyclotomicDegreeData.normResidueSymbol
              rationalIdeleClassRepresentation
              rationalCyclotomicIdeleClassValuationData
              rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
              (numberFieldEmbeddedFiniteAbstractField K N j)
              (numberFieldEmbeddedFiniteGaloisSubextension K N j) x)) := by
      exact congrArg Additive.toMul
        (numberFieldEmbeddedAbstractNormResidueGaloisAbelianizationEquiv_apply
          K N j (hRelativeFinite := hRelativeFinite) x)

/-- The standard finite-Galois norm-residue map is the explicit construction
for the standard chosen embedding of the common top field. -/
theorem
    globalNormResidueAbelianizationMonoidHom_eq_ofEmbedding_standard
    [FiniteDimensional K N] [IsGalois K N] :
    globalNormResidueAbelianizationMonoidHom K N =
      globalNormResidueAbelianizationMonoidHomOfEmbedding K N
        (numberFieldSeparableClosureEmbedding N) := by
  let j := numberFieldSeparableClosureEmbedding N
  have hIdeleClassEquiv :
      numberFieldTowerIdeleClassEquivAmbientFixed K N =
        numberFieldEmbeddedIdeleClassEquivAmbientFixed K N j := by
    exact numberFieldTowerIdeleClassEquivAmbientFixed_eq_embedded_standard K N
  have hFiniteAbstractField :
      numberFieldTowerReciprocityFiniteAbstractField K N =
        numberFieldEmbeddedFiniteAbstractField K N j := by
    rfl
  have hSubextension :
      numberFieldTowerFiniteGaloisSubextension K N =
        numberFieldEmbeddedFiniteGaloisSubextension K N j := by
    rfl
  have hGaloisComparison :
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization K N =
        numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
          K N j := by
    rfl
  apply MonoidHom.ext
  intro c
  have hTower :=
    globalNormResidueAbelianizationMonoidHom_finiteNormClass K N c
  have hEmbedded :=
    globalNormResidueAbelianizationMonoidHomOfEmbedding_apply K N j c
  exact hTower.trans
    ((show _ = _ by
      simp only [← hIdeleClassEquiv, ← hGaloisComparison]
      cases hFiniteAbstractField
      cases hSubextension
      rfl).trans hEmbedded.symm)

/-- In one common top-field embedding, the abstract relative norm between
the two base fixing subgroups is the ordinary idèle-class norm.  No
normality of the intermediate extension `M / K` is used. -/
theorem
    numberFieldEmbeddedIdeleClassEquivAmbientFixed_relativeNorm_of_commonTop
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ)
    (c : IdeleClassGroup M) :
    letI _ : FiniteDimensional K M :=
      commonTopBaseIntermediateFiniteDimensional K M N
    let H := numberFieldEmbeddedBaseSubgroup K N j
    let H' := numberFieldEmbeddedBaseSubgroup M N j
    let hH'H := numberFieldEmbeddedBaseSubgroup_le_of_commonTop K M N j
    letI _ : Finite (rationalFixedFieldAbsoluteQuotient H) :=
      (numberFieldEmbeddedFiniteAbstractField K N j).finite
    letI _ : Finite
        (rationalFixedFieldRelativeQuotient H H' hH'H) :=
      numberFieldEmbeddedBaseChangeExtensionQuotient_finite_of_commonTop
        K M N j
    relativeNorm rationalIdeleClassRepresentation H H' hH'H
        (numberFieldEmbeddedIdeleClassEquivAmbientFixed
          M N j (Additive.ofMul c)) =
      numberFieldEmbeddedIdeleClassEquivAmbientFixed
        K N j
        (Additive.ofMul (_root_.ideleClassNorm K M c)) := by
  intro H H'
  let hH'H := numberFieldEmbeddedBaseSubgroup_le_of_commonTop K M N j
  let hHfinite : Finite (rationalFixedFieldAbsoluteQuotient H) := by
    exact (numberFieldEmbeddedFiniteAbstractField K N j).finite
  let hHH'finite : Finite
      (rationalFixedFieldRelativeQuotient H H' hH'H) :=
    numberFieldEmbeddedBaseChangeExtensionQuotient_finite_of_commonTop
      K M N j
  let F := abstractFixedField ℚ (SeparableClosure ℚ) H
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hH'H
  let : NumberField F := by
    let : FiniteDimensional ℚ F :=
      abstractFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H hHfinite
    exact NumberField.of_module_finite ℚ F
  let : NumberField E := by
    let : FiniteDimensional F E :=
      abstractRelativeFixedField_finiteDimensional
        ℚ (SeparableClosure ℚ) H H' hH'H hHfinite hHH'finite
    exact NumberField.of_module_finite F E
  let hE :
      E.restrictScalars ℚ =
        abstractFixedField ℚ (SeparableClosure ℚ) H' :=
    IntermediateField.extendScalars_restrictScalars
      (abstractFixedField_le ℚ (SeparableClosure ℚ) hH'H)
  let eRel :
      E ≃ₐ[ℚ] abstractFixedField ℚ (SeparableClosure ℚ) H' :=
    IntermediateField.equivOfEq hE
  let eK : K ≃ₐ[ℚ] F :=
    numberFieldEmbeddedAbstractBaseFieldEquiv K N j
  let eMBase :
      M ≃ₐ[ℚ] abstractFixedField ℚ (SeparableClosure ℚ) H' :=
    numberFieldEmbeddedAbstractBaseFieldEquiv M N j
  let eM : M ≃ₐ[ℚ] E := eMBase.trans eRel.symm
  have hcompat (x : K) :
      eM (algebraMap K M x) = algebraMap F E (eK x) := by
    apply eRel.injective
    apply Subtype.ext
    change
      j (algebraMap M N (algebraMap K M x)) =
        j (algebraMap K N x)
    rw [IsScalarTower.algebraMap_apply K M N]
  have hupper :
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
          H H' hH'H
          (Additive.ofMul (ideleClassCongr eM c)) =
        numberFieldEmbeddedIdeleClassEquivAmbientFixed
          M N j (Additive.ofMul c) := by
    apply Subtype.ext
    exact rationalIdeleClassEquivFixed_transport_commonTop_val
      (hA := by change FiniteDimensional ℚ E; infer_instance)
      (hB := numberFieldEmbeddedAbstractFixedFieldFiniteDimensional M N j)
      hE eMBase c
  have hrelative :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_relativeNorm_ofFiniteTower
      H H' hH'H
  unfold rationalAbstractRelativeFixedFieldNormStatement at hrelative
  have hrelativec := hrelative (ideleClassCongr eM c)
  change
    relativeNorm rationalIdeleClassRepresentation H H' hH'H
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
          H H' hH'H
          (Additive.ofMul (ideleClassCongr eM c))) =
      rationalAbstractFixedFieldIdeleClassEquivFixed H
        (Additive.ofMul
          (_root_.ideleClassNorm F E (ideleClassCongr eM c)))
    at hrelativec
  calc
    _ = relativeNorm rationalIdeleClassRepresentation H H' hH'H
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed H H' hH'H
          (Additive.ofMul (ideleClassCongr eM c))) :=
      congrArg (relativeNorm rationalIdeleClassRepresentation H H' hH'H) hupper.symm
    _ = rationalAbstractFixedFieldIdeleClassEquivFixed H
        (Additive.ofMul (_root_.ideleClassNorm F E (ideleClassCongr eM c))) :=
      hrelativec
    _ = _ := by
      change
        rationalAbstractFixedFieldIdeleClassEquivFixed H
            (Additive.ofMul (_root_.ideleClassNorm F E (ideleClassCongr eM c))) =
          rationalAbstractFixedFieldIdeleClassEquivFixed H
            (Additive.ofMul (ideleClassCongr eK (_root_.ideleClassNorm K M c)))
      apply congrArg (rationalAbstractFixedFieldIdeleClassEquivFixed H)
      apply congrArg Additive.ofMul
      exact (ideleClassCongr_ideleClassNorm
        (K := K) (K' := F) (L := M) (L' := E) eK eM hcompat c).symm

/-- The canonical quotient-to-Galois comparisons for one common top-field
embedding intertwine abstract restriction with restriction on actual Galois
groups, after abelianization. -/
theorem
    numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization_restriction
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ) :
    letI _ : FiniteDimensional K M :=
      commonTopBaseIntermediateFiniteDimensional K M N
    letI _ : FiniteDimensional M N :=
      commonTopIntermediateTopFiniteDimensional K M N
    letI _ : IsGalois M N :=
      commonTopIntermediateTopIsGalois K M N
    ∀ z : Group.Abelianization
        (numberFieldEmbeddedFiniteGaloisSubextension M N j).extensionQuotient,
    let H := numberFieldEmbeddedBaseSubgroup K N j
    let H' := numberFieldEmbeddedBaseSubgroup M N j
    let J := numberFieldEmbeddedTopSubgroup K N j
    let hJH := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j
    let hJH' : J.toSubgroup ≤ H'.toSubgroup :=
      numberFieldEmbeddedTopSubgroup_le_baseSubgroup M N j
    let hH'H := numberFieldEmbeddedBaseSubgroup_le_of_commonTop K M N j
    letI _ : (extensionSubgroup H J hJH).Normal :=
      numberFieldEmbeddedExtensionSubgroup_normal K N j
    letI _ : (extensionSubgroup H' J hJH').Normal :=
      numberFieldEmbeddedExtensionSubgroup_normal M N j
    Group.Abelianization.map
        (AlgEquiv.restrictScalarsHom K : Gal(N / M) →* Gal(N / K))
        (Additive.toMul
          (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
            M N j (Additive.ofMul z))) =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
          K N j
          (MonoidHom.toAdditive
            (normResidueNaturalityAbelianizedRestriction
              H H' J J hJH hJH' hH'H le_rfl)
            (Additive.ofMul z))) := by
  dsimp only
  let : FiniteDimensional K M :=
    commonTopBaseIntermediateFiniteDimensional K M N
  let : FiniteDimensional M N :=
    commonTopIntermediateTopFiniteDimensional K M N
  let : IsGalois M N :=
    commonTopIntermediateTopIsGalois K M N
  intro z
  let H := numberFieldEmbeddedBaseSubgroup K N j
  let H' := numberFieldEmbeddedBaseSubgroup M N j
  let J := numberFieldEmbeddedTopSubgroup K N j
  let hJH := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j
  let hJH' : J.toSubgroup ≤ H'.toSubgroup :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup M N j
  let hH'H := numberFieldEmbeddedBaseSubgroup_le_of_commonTop K M N j
  let hLowerNormal : (extensionSubgroup H J hJH).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K N j
  let hUpperNormal : (extensionSubgroup H' J hJH').Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal M N j
  let qLowerRaw :
      (H.toSubgroup ⧸ extensionSubgroup H J hJH) ≃* Gal(N / K) :=
    numberFieldEmbeddedExtensionQuotientEquivGaloisGroup K N j
  let qUpperRaw :
      (H'.toSubgroup ⧸ extensionSubgroup H' J hJH') ≃* Gal(N / M) :=
    numberFieldEmbeddedExtensionQuotientEquivGaloisGroup M N j
  let restrictActual : Gal(N / M) →* Gal(N / K) :=
    AlgEquiv.restrictScalarsHom K
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ :=
    (numberFieldEmbeddedFiniteGaloisSubextension M N j).extensionQuotientMk_surjective q
  change
    Group.Abelianization.map restrictActual
        (qUpperRaw.abelianizationCongr
          (Group.Abelianization.of (QuotientGroup.mk sigma))) =
      qLowerRaw.abelianizationCongr
        (normResidueNaturalityAbelianizedRestriction
          H H' J J hJH hJH' hH'H le_rfl
          (Group.Abelianization.of (QuotientGroup.mk sigma)))
  rw [normResidueNaturalityAbelianizedRestriction_of_mk,
    abelianizationCongr_of, abelianizationCongr_of,
    Group.Abelianization.map_of]
  have hraw :
      restrictActual (qUpperRaw (QuotientGroup.mk sigma)) =
        qLowerRaw
          (QuotientGroup.mk (Subgroup.inclusion hH'H sigma)) := by
    apply AlgEquiv.ext
    intro x
    apply j.injective
    let hUpperAlgebra : Algebra M (SeparableClosure ℚ) :=
      numberFieldEmbeddedSeparableClosureAlgebra M N j
    let eUpper := numberFieldEmbeddedSeparableClosureEquiv M N j
    let hLowerAlgebra : Algebra K (SeparableClosure ℚ) :=
      numberFieldEmbeddedSeparableClosureAlgebra K N j
    let eLower := numberFieldEmbeddedSeparableClosureEquiv K N j
    calc
      j (restrictActual (qUpperRaw (QuotientGroup.mk sigma)) x) =
          sigma.1.1 (j x) := by
        exact
          ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
            ℚ M N j eUpper sigma x
      _ = (Subgroup.inclusion hH'H sigma).1.1 (j x) := rfl
      _ = j
          (qLowerRaw
            (QuotientGroup.mk (Subgroup.inclusion hH'H sigma)) x) := by
        exact
          (ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
            ℚ K N j eLower (Subgroup.inclusion hH'H sigma) x).symm
  exact congrArg Group.Abelianization.of hraw

/-- For one embedding of a common finite Galois overfield, the
abelianization-valued global norm-residue maps commute with ordinary
idèle-class norm and restriction.  The intermediate extension need not be
Galois. -/
theorem
    globalNormResidueAbelianizationMonoidHomOfEmbedding_norm_restriction
    [FiniteDimensional K N] [IsGalois K N]
    (j : N →ₐ[ℚ] SeparableClosure ℚ) :
    letI _ : FiniteDimensional K M :=
      commonTopBaseIntermediateFiniteDimensional K M N
    letI _ : FiniteDimensional M N :=
      commonTopIntermediateTopFiniteDimensional K M N
    letI _ : IsGalois M N :=
      commonTopIntermediateTopIsGalois K M N
    (Group.Abelianization.map
        (AlgEquiv.restrictScalarsHom K : Gal(N / M) →* Gal(N / K))).comp
        (globalNormResidueAbelianizationMonoidHomOfEmbedding M N j) =
      (globalNormResidueAbelianizationMonoidHomOfEmbedding K N j).comp
        (_root_.ideleClassNorm K M) := by
  let : FiniteDimensional K M :=
    commonTopBaseIntermediateFiniteDimensional K M N
  let : FiniteDimensional M N :=
    commonTopIntermediateTopFiniteDimensional K M N
  let : IsGalois M N :=
    commonTopIntermediateTopIsGalois K M N
  let H := numberFieldEmbeddedBaseSubgroup K N j
  let H' := numberFieldEmbeddedBaseSubgroup M N j
  let J := numberFieldEmbeddedTopSubgroup K N j
  let hJH := numberFieldEmbeddedTopSubgroup_le_baseSubgroup K N j
  let hJH' : J.toSubgroup ≤ H'.toSubgroup :=
    numberFieldEmbeddedTopSubgroup_le_baseSubgroup M N j
  let hH'H := numberFieldEmbeddedBaseSubgroup_le_of_commonTop K M N j
  let hLowerNormal : (extensionSubgroup H J hJH).Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal K N j
  let hLowerFinite :
      Finite (H.toSubgroup ⧸ extensionSubgroup H J hJH) :=
    numberFieldEmbeddedExtensionQuotient_finite K N j
  let hUpperNormal : (extensionSubgroup H' J hJH').Normal :=
    numberFieldEmbeddedExtensionSubgroup_normal M N j
  let hUpperFinite :
      Finite (H'.toSubgroup ⧸ extensionSubgroup H' J hJH') :=
    numberFieldEmbeddedExtensionQuotient_finite M N j
  let hHH'finite :=
    numberFieldEmbeddedBaseChangeExtensionQuotient_finite_of_commonTop
      K M N j
  let T :
      FiniteAbstractFieldExtension
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
    { field := numberFieldEmbeddedFiniteAbstractField M N j
      base := numberFieldEmbeddedFiniteAbstractField K N j
      below := hH'H
      finiteQuotient := hHH'finite }
  let hTBaseNormal :
      (extensionSubgroup T.base.field J hJH).Normal := by
    change (extensionSubgroup H J hJH).Normal
    exact hLowerNormal
  let hTBaseFinite :
      Finite
        (T.base.field.toSubgroup ⧸
          extensionSubgroup T.base.field J hJH) := by
    change Finite (H.toSubgroup ⧸ extensionSubgroup H J hJH)
    exact hLowerFinite
  let hTFieldNormal :
      (extensionSubgroup T.field.field J hJH').Normal := by
    change (extensionSubgroup H' J hJH').Normal
    exact hUpperNormal
  let hTFieldFinite :
      Finite
        (T.field.field.toSubgroup ⧸
          extensionSubgroup T.field.field J hJH') := by
    change Finite (H'.toSubgroup ⧸ extensionSubgroup H' J hJH')
    exact hUpperFinite
  let restrictActual : Gal(N / M) →* Gal(N / K) :=
    AlgEquiv.restrictScalarsHom K
  apply MonoidHom.ext
  intro c
  let a :=
    numberFieldEmbeddedIdeleClassEquivAmbientFixed
      M N j (Additive.ofMul c)
  have hnat :=
    DegreeData.normResidueNaturality_norm_restriction
      (D := rationalCyclotomicDegreeData)
      (A := rationalIdeleClassRepresentation)
      (v := rationalCyclotomicIdeleClassValuationData)
      (hcf := rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
      (T := T) (L := J) (L' := J)
      (hLnormal := hTBaseNormal)
      (hL'normal := hTFieldNormal)
      (hLKfinite := hTBaseFinite)
      (hL'K'finite := hTFieldFinite)
      hJH hJH' le_rfl
  have hnatc :=
    DFunLike.congr_fun hnat
      (finiteNormClass rationalIdeleClassRepresentation
        H' J hJH' a)
  change _ =
    rationalCyclotomicDegreeData.normResidueSymbol
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      T.base
      { field := J
        below := hJH
        normal := hTBaseNormal
        finite := hTBaseFinite }
      (finiteReciprocityNaturalityNormMap
        rationalIdeleClassRepresentation
        T.base.field T.field.field J J
        hJH hJH' T.below le_rfl
        (finiteNormClass rationalIdeleClassRepresentation
          T.field.field J hJH' a)) at hnatc
  rw [finiteReciprocityNaturalityNormMap_finiteNormClass] at hnatc
  have hnorm :
      relativeNorm rationalIdeleClassRepresentation H H' hH'H a =
        numberFieldEmbeddedIdeleClassEquivAmbientFixed K N j
          (Additive.ofMul (_root_.ideleClassNorm K M c)) :=
    numberFieldEmbeddedIdeleClassEquivAmbientFixed_relativeNorm_of_commonTop
      K M N j c
  calc
    Group.Abelianization.map restrictActual
        (globalNormResidueAbelianizationMonoidHomOfEmbedding M N j c) =
      Group.Abelianization.map restrictActual
        (Additive.toMul
          (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
            M N j
            (rationalCyclotomicDegreeData.normResidueSymbol
              rationalIdeleClassRepresentation
              rationalCyclotomicIdeleClassValuationData
              rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
              (numberFieldEmbeddedFiniteAbstractField M N j)
              (numberFieldEmbeddedFiniteGaloisSubextension M N j)
              (finiteNormClass rationalIdeleClassRepresentation
                H' J hJH' a)))) := by
      rw [globalNormResidueAbelianizationMonoidHomOfEmbedding_apply]
    _ =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
          K N j
          (MonoidHom.toAdditive
            (normResidueNaturalityAbelianizedRestriction
              H H' J J hJH hJH' hH'H le_rfl)
            (rationalCyclotomicDegreeData.normResidueSymbol
              rationalIdeleClassRepresentation
              rationalCyclotomicIdeleClassValuationData
              rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
              (numberFieldEmbeddedFiniteAbstractField M N j)
              (numberFieldEmbeddedFiniteGaloisSubextension M N j)
              (finiteNormClass rationalIdeleClassRepresentation
                H' J hJH' a)))) := by
      exact
        numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization_restriction
          K M N j _
    _ =
      Additive.toMul
        (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
          K N j
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldEmbeddedFiniteAbstractField K N j)
            (numberFieldEmbeddedFiniteGaloisSubextension K N j)
            (finiteNormClass rationalIdeleClassRepresentation
              H J hJH
              (relativeNorm rationalIdeleClassRepresentation
                H H' hH'H a)))) := by
      exact congrArg
        (fun z =>
          Additive.toMul
            (numberFieldEmbeddedAbelianizedExtensionQuotientEquivGaloisAbelianization
              K N j z))
        hnatc
    _ =
      globalNormResidueAbelianizationMonoidHomOfEmbedding K N j
        (_root_.ideleClassNorm K M c) := by
      rw [hnorm,
        ← globalNormResidueAbelianizationMonoidHomOfEmbedding_apply]

/-- Global norm-residue naturality in Galois abelianizations for a finite
tower with a common Galois top field.  No Galois hypothesis is imposed on
the intermediate extension. -/
theorem globalNormResidueAbelianizationMonoidHom_norm_restriction
    [FiniteDimensional K N] [IsGalois K N] :
    letI _ : FiniteDimensional K M :=
      commonTopBaseIntermediateFiniteDimensional K M N
    letI _ : FiniteDimensional M N :=
      commonTopIntermediateTopFiniteDimensional K M N
    letI _ : IsGalois M N :=
      commonTopIntermediateTopIsGalois K M N
    (Group.Abelianization.map
        (AlgEquiv.restrictScalarsHom K : Gal(N / M) →* Gal(N / K))).comp
        (globalNormResidueAbelianizationMonoidHom M N) =
      (globalNormResidueAbelianizationMonoidHom K N).comp
        (_root_.ideleClassNorm K M) := by
  let : FiniteDimensional K M :=
    commonTopBaseIntermediateFiniteDimensional K M N
  let : FiniteDimensional M N :=
    commonTopIntermediateTopFiniteDimensional K M N
  let : IsGalois M N :=
    commonTopIntermediateTopIsGalois K M N
  rw [globalNormResidueAbelianizationMonoidHom_eq_ofEmbedding_standard,
    globalNormResidueAbelianizationMonoidHom_eq_ofEmbedding_standard]
  exact
    globalNormResidueAbelianizationMonoidHomOfEmbedding_norm_restriction
      K M N (numberFieldSeparableClosureEmbedding N)

end CommonTop

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IntermediateNormAbelianization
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
# Abelianized restriction over intermediate fields

For a finite Galois extension and an arbitrary intermediate field, this file
identifies the image of abelianized restriction with the image of the fixing
subgroup.  It then proves naturality for the ordinary idèle-class norm and
identifies its range as the Artin preimage of that abelianized fixing-subgroup
image.  No normality of the intermediate extension over the base is assumed.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K N : Type}
    [Field K] [NumberField K]
    [Field N] [NumberField N]
    [Algebra K N] [IsGalois K N]

/-- Restriction from the Galois group over an intermediate field, passed to
abelianizations. -/
noncomputable def intermediateAbelianizedRestriction
    (M : IntermediateField K N) :
    Group.Abelianization Gal(N / M) →* Group.Abelianization Gal(N / K) :=
  Group.Abelianization.map
    (AlgEquiv.restrictScalarsHom K : Gal(N / M) →* Gal(N / K))

omit [NumberField K] [NumberField N] [IsGalois K N] in
/-- The image of abelianized restriction from an intermediate field is the
image of its fixing subgroup in the ambient abelianization. -/
theorem intermediateAbelianizedRestriction_range_eq_fixingSubgroup_image
    (M : IntermediateField K N) :
    (intermediateAbelianizedRestriction (K := K) (N := N) M).range =
      M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K)) := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨sigma, rfl⟩ :=
      QuotientGroup.mk'_surjective
        (_root_.commutator Gal(N / M)) q
    let tau : M.fixingSubgroup :=
      (IntermediateField.fixingSubgroupEquiv M).symm sigma
    refine ⟨tau, tau.property, ?_⟩
    change
      Group.Abelianization.of (tau : Gal(N / K)) =
        Group.Abelianization.of
          ((AlgEquiv.restrictScalarsHom K) sigma)
    rfl
  · rintro ⟨tau, htau, rfl⟩
    let sigma : Gal(N / M) :=
      IntermediateField.fixingSubgroupEquiv M ⟨tau, htau⟩
    refine ⟨Group.Abelianization.of sigma, ?_⟩
    change
      Group.Abelianization.of
          ((AlgEquiv.restrictScalarsHom K) sigma) =
        Group.Abelianization.of tau
    rfl

/-- After the surjective global norm-residue map over an intermediate field,
abelianized restriction still has exactly the fixing-subgroup image. -/
theorem
    intermediateAbelianizedRestriction_comp_globalNormResidue_range_eq_fixingSubgroup_image
    (M : IntermediateField K N) :
    ((intermediateAbelianizedRestriction (K := K) (N := N) M).comp
        (globalNormResidueAbelianizationMonoidHom M N)).range =
      M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K)) := by
  calc
    ((intermediateAbelianizedRestriction (K := K) (N := N) M).comp
        (globalNormResidueAbelianizationMonoidHom M N)).range =
        (intermediateAbelianizedRestriction (K := K) (N := N) M).range := by
      apply le_antisymm
      · rintro z ⟨c, rfl⟩
        exact ⟨globalNormResidueAbelianizationMonoidHom M N c, rfl⟩
      · rintro z ⟨q, rfl⟩
        obtain ⟨c, hc⟩ :=
          globalNormResidueAbelianizationMonoidHom_surjective M N q
        refine ⟨c, ?_⟩
        simp only [MonoidHom.comp_apply, hc]
    _ = M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K)) :=
      intermediateAbelianizedRestriction_range_eq_fixingSubgroup_image M

/-- Ordinary idèle-class norm from an arbitrary intermediate field agrees
with restriction of the finite-Galois global norm-residue symbol after
abelianization.  No normality of the intermediate field over the base is
assumed. -/
theorem globalNormResidueAbelianization_comp_ideleClassNorm_intermediate
    (M : IntermediateField K N) :
    (globalNormResidueAbelianizationMonoidHom K N).comp
        (_root_.ideleClassNorm K M) =
      (intermediateAbelianizedRestriction (K := K) (N := N) M).comp
        (globalNormResidueAbelianizationMonoidHom M N) := by
  exact
    (globalNormResidueAbelianizationMonoidHom_norm_restriction
      K M N).symm

/-- The norm subgroup from an arbitrary intermediate field is the inverse
image, under finite-Galois global reciprocity, of the image of its fixing
subgroup in the ambient Galois abelianization. -/
theorem ideleClassNorm_range_eq_artin_preimage_abelianizedFixingSubgroup
    (M : IntermediateField K N) :
    (_root_.ideleClassNorm K M).range =
      (M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K))).comap
        (globalNormResidueAbelianizationMonoidHom K N) := by
  let f := globalNormResidueAbelianizationMonoidHom K N
  let g := globalNormResidueAbelianizationMonoidHom M N
  let r := intermediateAbelianizedRestriction (K := K) (N := N) M
  let n := _root_.ideleClassNorm K M
  have hnat :=
    globalNormResidueAbelianization_comp_ideleClassNorm_intermediate
      (K := K) (N := N) M
  have hrange :=
    intermediateAbelianizedRestriction_range_eq_fixingSubgroup_image
      (K := K) (N := N) M
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    change f (n c) ∈
      M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K))
    have hpoint : f (n c) = r (g c) :=
      DFunLike.congr_fun hnat c
    rw [hpoint, ← hrange]
    exact ⟨g c, rfl⟩
  · intro hx
    change f x ∈
      M.fixingSubgroup.map
        (Group.Abelianization.of : Gal(N / K) →* Group.Abelianization Gal(N / K))
      at hx
    have hxrange : f x ∈ r.range := by
      rw [hrange]
      exact hx
    obtain ⟨q, hq⟩ := hxrange
    obtain ⟨c, hc⟩ :=
      globalNormResidueAbelianizationMonoidHom_surjective M N q
    have hpoint : f (n c) = r (g c) :=
      DFunLike.congr_fun hnat c
    have heq : f x = f (n c) := by
      calc
        f x = r q := hq.symm
        _ = r (g c) := congrArg r hc.symm
        _ = f (n c) := hpoint.symm
    have hker : x * (n c)⁻¹ ∈ f.ker := by
      change f (x * (n c)⁻¹) = 1
      rw [map_mul, map_inv, heq, mul_inv_cancel]
    have htop :
        x * (n c)⁻¹ ∈ (_root_.ideleClassNorm K N).range := by
      rw [← globalNormResidueAbelianizationMonoidHom_ker K N]
      exact hker
    have htopIntermediate :
        x * (n c)⁻¹ ∈ (_root_.ideleClassNorm K M).range :=
      GlobalClassFieldTheory.GlobalClassFields.ideleClassNorm_range_le_of_tower
        (K := K) (M := M) (L := N) htop
    have hnc : n c ∈ (_root_.ideleClassNorm K M).range := ⟨c, rfl⟩
    have hproduct :=
      (_root_.ideleClassNorm K M).range.mul_mem htopIntermediate hnc
    simpa only [inv_mul_cancel_right] using hproduct

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.NormLimitation
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The norm limitation theorem

For an arbitrary finite extension `L / K`, let `N` be its chosen finite
normal closure, let `E` be the distinguished copy of `L` in `N`, and let
`A` be the largest abelian Galois intermediate field contained in `E`.
This file proves

`N_{L/K} C_L = N_{A/K} C_A`.

The proof applies finite reciprocity over `N / K` to `E` and `A`.  Their
Artin preimages agree because the fixing subgroup of `A` is obtained from
the fixing subgroup of `E` by adjoining the commutator subgroup, which is
killed by abelianization.  The final step transports the norm range from
the distinguished copy `E` back to the original field `L`.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable
    (K : Type) (L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The fixing subgroup of the maximal abelian subfield and the fixing
subgroup of the original field copy have the same image in the
abelianization of the normal-closure Galois group. -/
theorem
    finiteNormalClosureMaximalAbelianSubfield_fixingSubgroup_image_eq_originalFixingSubgroup_image :
    (finiteNormalClosureMaximalAbelianSubfield K L).fixingSubgroup.map
        (Group.Abelianization.of :
          Gal(finiteNormalClosure K L / K) →*
            Group.Abelianization Gal(finiteNormalClosure K L / K)) =
      (finiteNormalClosureOriginalFixingSubgroup K L).map
        (Group.Abelianization.of :
          Gal(finiteNormalClosure K L / K) →*
            Group.Abelianization Gal(finiteNormalClosure K L / K)) := by
  let N := finiteNormalClosure K L
  let G := Gal(N / K)
  let H : Subgroup G := finiteNormalClosureOriginalFixingSubgroup K L
  change
    (IntermediateField.fixedField
        (H ⊔ _root_.commutator G)).fixingSubgroup.map
        (Group.Abelianization.of : G →* Group.Abelianization G) =
      H.map (Group.Abelianization.of : G →* Group.Abelianization G)
  rw [IntermediateField.fixingSubgroup_fixedField]
  apply le_antisymm
  · rintro z ⟨sigma, hsigma, rfl⟩
    change sigma ∈
      (H.map (Group.Abelianization.of : G →* Group.Abelianization G)).comap
        (Group.Abelianization.of : G →* Group.Abelianization G)
    rw [H.comap_map_abelianization_eq_sup_commutator]
    exact hsigma
  · exact Subgroup.map_mono le_sup_left

/-- The distinguished original field copy and its maximal abelian
subfield have the same idèle-class norm subgroup. -/
theorem
    finiteNormalClosureOriginalField_ideleClassNorm_range_eq_maximalAbelianSubfield :
    (_root_.ideleClassNorm K
        (finiteNormalClosureOriginalField K L)).range =
      (_root_.ideleClassNorm K
        (finiteNormalClosureMaximalAbelianSubfield K L)).range := by
  calc
    (_root_.ideleClassNorm K
        (finiteNormalClosureOriginalField K L)).range =
      ((finiteNormalClosureOriginalField K L).fixingSubgroup.map
          (Group.Abelianization.of :
            Gal(finiteNormalClosure K L / K) →*
              Group.Abelianization Gal(finiteNormalClosure K L / K))).comap
        (Reciprocity.globalNormResidueAbelianizationMonoidHom K
          (finiteNormalClosure K L)) :=
      Reciprocity.ideleClassNorm_range_eq_artin_preimage_abelianizedFixingSubgroup
        (K := K) (N := finiteNormalClosure K L)
        (finiteNormalClosureOriginalField K L)
    _ =
      ((finiteNormalClosureMaximalAbelianSubfield K L).fixingSubgroup.map
          (Group.Abelianization.of :
            Gal(finiteNormalClosure K L / K) →*
              Group.Abelianization Gal(finiteNormalClosure K L / K))).comap
        (Reciprocity.globalNormResidueAbelianizationMonoidHom K
          (finiteNormalClosure K L)) := by
      change
        ((finiteNormalClosureOriginalFixingSubgroup K L).map
            (Group.Abelianization.of :
              Gal(finiteNormalClosure K L / K) →*
                Group.Abelianization Gal(finiteNormalClosure K L / K))).comap
          (Reciprocity.globalNormResidueAbelianizationMonoidHom K
            (finiteNormalClosure K L)) = _
      rw [
        finiteNormalClosureMaximalAbelianSubfield_fixingSubgroup_image_eq_originalFixingSubgroup_image]
    _ =
      (_root_.ideleClassNorm K
        (finiteNormalClosureMaximalAbelianSubfield K L)).range :=
      (Reciprocity.ideleClassNorm_range_eq_artin_preimage_abelianizedFixingSubgroup
        (K := K) (N := finiteNormalClosure K L)
        (finiteNormalClosureMaximalAbelianSubfield K L)).symm

/-- Norm limitation: an arbitrary finite extension and its maximal abelian
Galois subextension inside the chosen normal closure have the same actual
idèle-class norm subgroup in the base field. -/
theorem ideleClassNorm_range_eq_maximalAbelianSubfield :
    (_root_.ideleClassNorm K L).range =
      (_root_.ideleClassNorm K
        (finiteNormalClosureMaximalAbelianSubfield K L)).range := by
  calc
    (_root_.ideleClassNorm K L).range =
        (_root_.ideleClassNorm K
          (finiteNormalClosureOriginalField K L)).range := by
      simpa only [ordinaryIdeleClassNorm_range_eq_relative] using
        (ideleClassNorm_range_algEquiv
          (K := K) (finiteNormalClosureOriginalFieldEquiv K L)).symm
    _ =
        (_root_.ideleClassNorm K
          (finiteNormalClosureMaximalAbelianSubfield K L)).range :=
      finiteNormalClosureOriginalField_ideleClassNorm_range_eq_maximalAbelianSubfield
        K L

/-- Membership form of the norm limitation theorem. -/
theorem normLimitation (c : IdeleClassGroup K) :
    c ∈ (_root_.ideleClassNorm K L).range ↔
      c ∈ (_root_.ideleClassNorm K
        (finiteNormalClosureMaximalAbelianSubfield K L)).range := by
  rw [ideleClassNorm_range_eq_maximalAbelianSubfield K L]

omit [FiniteDimensional K L] in
/-- If the original extension is already abelian Galois, its distinguished
copy is the maximal abelian subfield selected by norm limitation. -/
theorem
    finiteNormalClosureMaximalAbelianSubfield_eq_originalField_of_isAbelianGalois
    [IsAbelianGalois K L] :
    finiteNormalClosureMaximalAbelianSubfield K L =
      finiteNormalClosureOriginalField K L := by
  let : IsAbelianGalois K (finiteNormalClosureOriginalField K L) :=
    IsAbelianGalois.of_algHom
      (finiteNormalClosureOriginalFieldEquiv K L).symm.toAlgHom
  apply le_antisymm
  · exact finiteNormalClosureMaximalAbelianSubfield_le_originalField K L
  · exact
      finiteNormalClosureMaximalAbelianSubfield_greatest K L
        (finiteNormalClosureOriginalField K L) le_rfl

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.NormLimitationStatement
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Statement boundary for ideal norm limitation

This leaf packages the ideal norm-limitation equality behind a named
proposition.  Keeping the expanded normal-closure expression out of later
declaration signatures avoids repeatedly normalizing the full finite tower.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

variable
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The proposition asserting ideal norm limitation for one defining
modulus. -/
@[irreducible] noncomputable def idealNormSubgroupMaximalAbelianStatement
    (m : RayClass.Modulus K)
    (_hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) : Prop :=
  RayClass.idealNormSubgroup (K := K) (L := L) m =
    RayClass.idealNormSubgroup
      (K := K)
      (L := finiteNormalClosureMaximalAbelianSubfield K L)
      m

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.NormLimitationCore
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Proof core for ideal norm limitation

This leaf proves the packaged statement using the idèle-class norm-range
equality and the finite-extension ideal Artin kernel theorem.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

variable
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

private theorem idealArtinKernel_congr
    (m : RayClass.Modulus K)
    {N P : Subgroup (IdeleClassGroup K)}
    (hN : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (hP : RayClass.Modulus.congruenceSubgroup m ≤ P)
    (hNP : N = P) :
    idealArtinKernel m N hN = idealArtinKernel m P hP := by
  subst P
  rfl

/-- Core proof of the packaged ideal norm-limitation statement. -/
theorem idealNormSubgroupMaximalAbelianStatement_proof
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    idealNormSubgroupMaximalAbelianStatement K L m hm := by
  unfold idealNormSubgroupMaximalAbelianStatement
  let A := finiteNormalClosureMaximalAbelianSubfield K L
  have hRange :
      (_root_.ideleClassNorm K L).range =
        (_root_.ideleClassNorm K A).range :=
    GlobalClassFields.ideleClassNorm_range_eq_maximalAbelianSubfield K L
  have hmA :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K A).range :=
    hRange ▸ hm
  calc
    RayClass.idealNormSubgroup (K := K) (L := L) m =
        idealArtinKernel m
          ((_root_.ideleClassNorm K L).range) hm :=
      (idealArtinKernel_eq_idealNormSubgroup_of_finiteExtension
        (K := K) (L := L) m hm).symm
    _ = idealArtinKernel m
          ((_root_.ideleClassNorm K A).range) hmA :=
      idealArtinKernel_congr
        (K := K) (m := m)
        (N := (_root_.ideleClassNorm K L).range)
        (P := (_root_.ideleClassNorm K A).range)
        hm hmA hRange
    _ = RayClass.idealNormSubgroup (K := K) (L := A) m :=
      idealArtinKernel_eq_idealNormSubgroup_of_finiteExtension
        (K := K) (L := A) m hmA

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.NormLimitation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ideal and ray consequences of norm limitation

For a finite extension `L / K`, norm limitation identifies its idèle-class
norm range with that of the maximal abelian subfield in the chosen finite
normal closure.  This leaf transports that equality to the corresponding
ideal norm group for every defining modulus and to the image of the norm
range in every ray class group.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

theorem normLimitationIdeleClassIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] normLimitationIdeleClassIsMulCommutative

variable
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The norm subgroup in the ray class group is the image of the actual
idèle-class norm range modulo the ray congruence subgroup. -/
noncomputable def rayNormSubgroup (m : RayClass.Modulus K) :
    Subgroup (RayClass.RayClassGroup m) :=
  Subgroup.map
    (QuotientGroup.mk'
      (RayClass.Modulus.congruenceSubgroup m))
    ((_root_.ideleClassNorm K L).range)

omit [FiniteDimensional K L] in
/-- For a defining modulus, the ray norm subgroup is exactly the kernel of
the canonical map from the ray class group to the idèle-class norm
quotient. -/
theorem rayNormSubgroup_eq_rayClassToNormQuotient_ker
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    rayNormSubgroup K L m =
      (rayClassToNormQuotient m
        ((_root_.ideleClassNorm K L).range) hm).ker := by
  unfold rayNormSubgroup rayClassToNormQuotient
  let N := RayClass.Modulus.congruenceSubgroup m
  let M := (_root_.ideleClassNorm K L).range
  change
    Subgroup.map (QuotientGroup.mk' N) M =
      (QuotientGroup.map N M (MonoidHom.id (IdeleClassGroup K)) _).ker
  symm
  simpa only [Subgroup.comap_id] using
    (QuotientGroup.ker_map (N := N) M
      (MonoidHom.id (IdeleClassGroup K))
      (show N ≤ Subgroup.comap (MonoidHom.id (IdeleClassGroup K)) M from
        by simpa only [N, M, Subgroup.comap_id] using hm))

/-- Ideal norm limitation: for every defining modulus, the genuine ideal
norm group of a finite extension equals that of its maximal abelian
subfield in the chosen finite normal closure. -/
theorem idealNormSubgroup_eq_maximalAbelianSubfield
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    idealNormSubgroupMaximalAbelianStatement K L m hm :=
  idealNormSubgroupMaximalAbelianStatement_proof K L m hm

/-- Ray norm limitation: the image of a finite extension's idèle-class norm
range in every ray class group is already the image of the norm range from
its maximal abelian subfield. -/
theorem rayNormSubgroup_eq_maximalAbelianSubfield
    (m : RayClass.Modulus K) :
    rayNormSubgroup K L m =
      rayNormSubgroup K
        (finiteNormalClosureMaximalAbelianSubfield K L) m := by
  unfold rayNormSubgroup
  rw [GlobalClassFields.ideleClassNorm_range_eq_maximalAbelianSubfield K L]

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.All
section



























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
























set_option autoImplicit false

/-!
# Ideal class field theory

This public root exports ideal Artin maps and quotients, Frobenius classes,
splitting in the small Hilbert class field, the genuine idèle-extension
transfer square, and principalization of every integral and fractional ideal
in the selected small Hilbert class field.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteGlobalArtinDescent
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
# Descent of the infinite global Artin homomorphism

The finite global Artin product formula at every finite Galois intermediate
field shows that the infinite global Artin homomorphism kills principal ideles.
This file descends that homomorphism to the idele class group and retains its
ordinary quotient topology.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    {K Ω : Type}
    [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]

private theorem
    continuousMulEquivToLimit_infiniteGlobalArtinMonoidHom_apply
    (a : IdeleGroup K) :
    InfiniteGalois.continuousMulEquivToLimit K Ω
        (infiniteGlobalArtinMonoidHom K Ω a) =
      infiniteGlobalArtinToLimit K Ω a := by
  exact
    (InfiniteGalois.continuousMulEquivToLimit K Ω).apply_symm_apply _

/-- The infinite global Artin homomorphism is trivial on every principal
idele. -/
@[simp]
theorem infiniteGlobalArtinMonoidHom_principalIdele
    (x : Kˣ) :
    infiniteGlobalArtinMonoidHom K Ω
        (IdeleGroup.principalIdele K x) =
      1 := by
  let (E : FiniteGaloisIntermediateField K Ω) : NumberField E :=
    NumberField.of_module_finite K E
  let (E : FiniteGaloisIntermediateField K Ω) : IsAbelianGalois K E :=
    IsAbelianGalois.of_algHom E.toIntermediateField.val
  apply (InfiniteGalois.continuousMulEquivToLimit K Ω).injective
  rw [
    continuousMulEquivToLimit_infiniteGlobalArtinMonoidHom_apply,
    map_one]
  apply Subtype.ext
  funext E
  exact
    globalArtinMonoidHom_principalIdele
      (K := K) (L := E.unop) x

/-- The infinite global Artin homomorphism descended through the subgroup of
principal ideles. -/
noncomputable def infiniteGlobalIdeleClassArtinMonoidHom :
    IdeleClassGroup K →* (Ω ≃ₐ[K] Ω) :=
  QuotientGroup.lift
    (IdeleGroup.principalSubgroup K)
    (infiniteGlobalArtinMonoidHom K Ω).toMonoidHom
    (by
      intro a ha
      change infiniteGlobalArtinMonoidHom K Ω a = 1
      rcases ha with ⟨x, rfl⟩
      exact
        infiniteGlobalArtinMonoidHom_principalIdele
          (K := K) (Ω := Ω) x)

/-- Evaluation of the descended infinite global Artin homomorphism on an idele
representative recovers the original infinite Artin homomorphism. -/
@[simp]
theorem infiniteGlobalIdeleClassArtinMonoidHom_mk
    (a : IdeleGroup K) :
    infiniteGlobalIdeleClassArtinMonoidHom
        (K := K) (Ω := Ω)
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) =
      infiniteGlobalArtinMonoidHom K Ω a := by
  rw [infiniteGlobalIdeleClassArtinMonoidHom]
  exact QuotientGroup.lift_mk _ _ _

 theorem infiniteGlobalIdeleClassArtinMonoidHom_continuous :
    Continuous
      (infiniteGlobalIdeleClassArtinMonoidHom
        (K := K) (Ω := Ω)) := by
  refine
    (QuotientGroup.isQuotientMap_mk
      (G := IdeleGroup K)
      (N := IdeleGroup.principalSubgroup K)).continuous_iff.2 ?_
  convert
    (infiniteGlobalArtinMonoidHom K Ω).continuous_toFun using 1
  funext a
  exact
    infiniteGlobalIdeleClassArtinMonoidHom_mk
      (K := K) (Ω := Ω) a

/-- The descended infinite global Artin homomorphism, retaining the ordinary
quotient topology on the idele class group. -/
noncomputable def infiniteGlobalIdeleClassArtinContinuousMonoidHom :
    IdeleClassGroup K →ₜ* (Ω ≃ₐ[K] Ω) where
  toMonoidHom :=
    infiniteGlobalIdeleClassArtinMonoidHom
      (K := K) (Ω := Ω)
  continuous_toFun :=
    infiniteGlobalIdeleClassArtinMonoidHom_continuous
      (K := K) (Ω := Ω)

/-- The descended infinite global Artin homomorphism has dense image in the
Krull topology. -/
theorem infiniteGlobalIdeleClassArtinContinuousMonoidHom_denseRange :
    DenseRange
      (infiniteGlobalIdeleClassArtinContinuousMonoidHom
        (K := K) (Ω := Ω)) := by
  refine
    (infiniteGlobalArtinMonoidHom_denseRange K Ω).mono ?_
  rintro σ ⟨a, rfl⟩
  refine
    ⟨QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K) a, ?_⟩
  exact
    infiniteGlobalIdeleClassArtinMonoidHom_mk
      (K := K) (Ω := Ω) a

end Reciprocity
end GlobalClassFieldTheory

end

end
