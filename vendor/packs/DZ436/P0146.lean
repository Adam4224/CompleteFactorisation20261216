-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0138
public import DZ436.P0010
public import DZ436.P0112
public import DZ436.P0144
public import DZ436.P0131
public import DZ436.P0098
public import DZ436.P0106
public import DZ436.P0040
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0145
public import DZ436.P0064
public import DZ436.P0048
public import DZ436.P0070
public import DZ436.P0051
public import DZ436.P0003

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.IdeleClassDirectLimitNormQuotient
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
# Finite norm quotients for rational fixed fields

The abstract finite norm subgroup and quotient are identified with the
ordinary idele-class norm range and quotient of the actual fixed-field extension.
-/

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open LocalClassFieldTheory
open CyclicCohomology

local instance
    rationalNormQuotientIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance
    rationalNormQuotientIdeleClassSubgroupNormal
    {F : Type} [Field F] [NumberField F]
    (N : Subgroup (IdeleClassGroup F)) : N.Normal :=
  N.normal_of_isMulCommutative

@[instance_reducible]
 noncomputable def rationalNormQuotientIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  open scoped IsMulCommutative in
    inferInstance

 theorem rationalNormQuotientNumberFieldOfFiniteDimensional
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] :
    NumberField F :=
  NumberField.of_module_finite ℚ F

 theorem rationalNormQuotientAbstractFixedFieldNumberField
    (K : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))] :
    NumberField
      (abstractFixedField ℚ (SeparableClosure ℚ) K) := by
  let _ : FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K) :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  exact
    NumberField.of_module_finite ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K)

 theorem rationalNormQuotientAbstractRelativeFixedFieldNumberField
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    NumberField
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let _ : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let _ : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let _ : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let _ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  exact NumberField.of_module_finite ℚ E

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

private theorem rationalTowerRelativeClass_baseChange
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E]
    (c : Additive (IdeleClassGroup E)) :
    _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E)
        (towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
          ((TowerRelativeIdeleGroup.classGroupEquiv
            ℚ F E).symm
            ((_root_.relativeIdeleClassBaseChangeMulEquiv
              (K := ℚ) (L := E)).symm (Additive.toMul c)))) =
      Additive.toMul c := by
  let dQ : RelativeIdeleGroup.ClassGroup ℚ E :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E)).symm (Additive.toMul c)
  have hTower :=
    relativeIdeleClassBaseChangeMulEquiv_tower ℚ F E dQ
  have hBase :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv
      (K := ℚ) (L := E)).apply_symm_apply (Additive.toMul c)
  exact Eq.trans hTower hBase

private theorem rationalTowerRelativeClass_norm
    (F E : Type)
    [Field F] [NumberField F]
    [Field E] [NumberField E]
    [Algebra ℚ F] [Algebra F E] [Algebra ℚ E]
    [IsScalarTower ℚ F E]
    [FiniteDimensional ℚ F] [FiniteDimensional F E]
    [IsGalois F E]
    (c : Additive (IdeleClassGroup E)) :
    let dF :=
      towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
        ((TowerRelativeIdeleGroup.classGroupEquiv
          ℚ F E).symm
          ((_root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E)).symm (Additive.toMul c)))
    RelativeIdeleGroup.Cohomology.ideleClassNorm F E dF =
      _root_.ideleClassNorm F E (Additive.toMul c) := by
  let dF :=
    towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
      ((TowerRelativeIdeleGroup.classGroupEquiv
        ℚ F E).symm
        ((_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E)).symm (Additive.toMul c)))
  have hbase := rationalTowerRelativeClass_baseChange F E c
  change
    _root_.relativeIdeleClassBaseChangeMulEquiv
        (K := F) (L := E) dF = Additive.toMul c at hbase
  exact
    (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange dF).symm.trans
      (congrArg (_root_.ideleClassNorm F E) hbase)

 noncomputable abbrev rationalRelativeFixedFieldIdeleClassAdditiveType
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] : Type :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  letI : NumberField E :=
    NumberField.of_module_finite ℚ E
  Additive (IdeleClassGroup E)

 noncomputable abbrev rationalOrdinaryNormQuotientAdditiveType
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] : Type :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  letI :=
    rationalNormQuotientNumberFieldOfFiniteDimensional F
  letI :=
    rationalNormQuotientNumberFieldOfFiniteDimensional E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  Additive
    (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range)

@[instance_reducible]  noncomputable instance
    rationalOrdinaryNormQuotientAdditiveTypeAddCommGroup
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    AddCommGroup
      (rationalOrdinaryNormQuotientAdditiveType
        K L hLK hnormal) := by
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
  letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  letI : NumberField F :=
    rationalNormQuotientNumberFieldOfFiniteDimensional F
  letI : NumberField E :=
    rationalNormQuotientNumberFieldOfFiniteDimensional E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  letI : CommGroup (IdeleClassGroup F) :=
    rationalNormQuotientIdeleClassCommGroup F
  change
    AddCommGroup
      (Additive
        (IdeleClassGroup F ⧸ (_root_.ideleClassNorm F E).range))
  infer_instance

 def quotientAddEquivOfEquivMapEq
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (S : AddSubgroup A) (T : AddSubgroup B)
    (e : B ≃+ A)
    (hmap : S.map e.symm.toAddMonoidHom = T) :
    (A ⧸ S) ≃+ (B ⧸ T) := by
  have hforward :
      S ≤ AddSubgroup.comap e.symm.toAddMonoidHom T := by
    intro x hx
    change e.symm x ∈ T
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  have hinverse :
      T ≤ AddSubgroup.comap e.toAddMonoidHom S := by
    intro y hy
    change e y ∈ S
    have hy' : y ∈ S.map e.symm.toAddMonoidHom := by
      rw [hmap]
      exact hy
    rcases hy' with ⟨x, hx, hxy⟩
    have heq : e y = x := by
      apply e.symm.injective
      simpa using hxy.symm
    rw [heq]
    exact hx
  let f : (A ⧸ S) →+ (B ⧸ T) :=
    QuotientAddGroup.map S T e.symm.toAddMonoidHom hforward
  let g : (B ⧸ T) →+ (A ⧸ S) :=
    QuotientAddGroup.map T S e.toAddMonoidHom hinverse
  exact
    { toFun := f
      invFun := g
      left_inv := by
        intro q
        refine QuotientAddGroup.induction_on q ?_
        intro x
        change (↑(e (e.symm x)) : A ⧸ S) = ↑x
        rw [e.apply_symm_apply]
      right_inv := by
        intro q
        refine QuotientAddGroup.induction_on q ?_
        intro x
        change (↑(e.symm (e x)) : B ⧸ T) = ↑x
        rw [e.symm_apply_apply]
      map_add' := f.map_add }

private theorem quotientAddEquivOfEquivMapEq_mk
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (S : AddSubgroup A) (T : AddSubgroup B)
    (e : B ≃+ A)
    (hmap : S.map e.symm.toAddMonoidHom = T)
    (x : A) :
    quotientAddEquivOfEquivMapEq S T e hmap
        (QuotientAddGroup.mk' S x) =
      QuotientAddGroup.mk' T (e.symm x) := by
  have hforward :
      S ≤ AddSubgroup.comap e.symm.toAddMonoidHom T := by
    intro y hy
    change e.symm y ∈ T
    rw [← hmap]
    exact ⟨y, hy, rfl⟩
  change
    QuotientAddGroup.map S T e.symm.toAddMonoidHom hforward
        (QuotientAddGroup.mk' S x) =
      QuotientAddGroup.mk' T (e.symm x)
  rw [QuotientAddGroup.map_mk']
  rfl

 noncomputable def additiveQuotientEquiv
    {G : Type*} [CommGroup G] (H : Subgroup G) :
    (Additive G ⧸ H.toAddSubgroup) ≃+
      Additive (G ⧸ H) := by
  let normAdd : Additive G →+ Additive (G ⧸ H) :=
    MonoidHom.toAdditive (QuotientGroup.mk' H)
  let T := normAdd.ker
  have hT : H.toAddSubgroup = T := by
    ext g
    change
      Additive.toMul g ∈ H ↔
        QuotientGroup.mk' H (Additive.toMul g) = 1
    exact (QuotientGroup.eq_one_iff (Additive.toMul g)).symm
  have hmap :
      H.toAddSubgroup.map
          (AddEquiv.refl (Additive G)).symm.toAddMonoidHom = T := by
    change
      H.toAddSubgroup.map (AddMonoidHom.id (Additive G)) = T
    rw [AddSubgroup.map_id]
    exact hT
  let modelEquiv :
      (Additive G ⧸ H.toAddSubgroup) ≃+
        (Additive G ⧸ T) :=
    quotientAddEquivOfEquivMapEq
      H.toAddSubgroup T (AddEquiv.refl (Additive G)) hmap
  have hsurjective : Function.Surjective normAdd := by
    intro q
    obtain ⟨g, hg⟩ :=
      QuotientGroup.mk'_surjective H (Additive.toMul q)
    refine ⟨Additive.ofMul g, ?_⟩
    apply Additive.toMul.injective
    change QuotientGroup.mk' H g = Additive.toMul q
    exact hg
  exact modelEquiv.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      normAdd hsurjective)

 noncomputable def quotientAddEquivOfEquivMapEqToQuotient
    {A G : Type*} [AddCommGroup A] [CommGroup G]
    (S : AddSubgroup A) (N : Subgroup G) [N.Normal]
    (e : Additive G ≃+ A)
    (hmap : S.map e.symm.toAddMonoidHom = N.toAddSubgroup) :
    (A ⧸ S) ≃+ Additive (G ⧸ N) :=
  (quotientAddEquivOfEquivMapEq S N.toAddSubgroup e hmap).trans
    (additiveQuotientEquiv N)

 noncomputable def addEquivTransQuotientOfEquivMapEq
    {Q A G : Type*}
    [AddCommGroup Q] [AddCommGroup A] [CommGroup G]
    (S : AddSubgroup A) (N : Subgroup G) [N.Normal]
    (eConcrete : Q ≃+ (A ⧸ S)) (e : Additive G ≃+ A)
    (hmap : S.map e.symm.toAddMonoidHom = N.toAddSubgroup) :
    Q ≃+ Additive (G ⧸ N) :=
  eConcrete.trans
    (quotientAddEquivOfEquivMapEqToQuotient S N e hmap)

private theorem map_addRange_eq_monoidRange_toAddSubgroup_of_equiv
    {U A G H : Type*}
    [AddCommGroup U] [AddCommGroup A] [CommGroup G] [CommGroup H]
    (f : U →+ A) (g : G →* H)
    (eU : Additive G ≃+ U) (eA : Additive H ≃+ A)
    (hcompat : ∀ c : Additive G,
      eA.symm (f (eU c)) =
        Additive.ofMul (g (Additive.toMul c))) :
    f.range.map eA.symm.toAddMonoidHom = g.range.toAddSubgroup := by
  ext y
  constructor
  · intro hy
    obtain ⟨n, ⟨u, hu⟩, hny⟩ := hy
    let c : Additive G := eU.symm u
    refine ⟨Additive.toMul c, ?_⟩
    apply Additive.ofMul.injective
    exact
      (hcompat c).symm.trans
        ((congrArg (fun z => eA.symm (f z))
            (eU.apply_symm_apply u)).trans
          ((congrArg eA.symm hu).trans hny))
  · intro hy
    obtain ⟨d, hd⟩ := hy
    let c : Additive G := Additive.ofMul d
    let u : U := eU c
    exact
      ⟨f u, ⟨u, rfl⟩,
        (hcompat c).trans (congrArg Additive.ofMul hd)⟩

/-- The ordinary idele class group of the upper fixed field, identified
directly with the corresponding fixed part of the rational absolute
idele-class representation.  Unlike
`rationalAbstractExtensionIdeleClassEquiv`, this comparison does not
package a Galois action and therefore does not require normality. -/
noncomputable def
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hKfinite : Finite
      ((baseField
        (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ)).toSubgroup ⧸
        extensionSubgroup
          (baseField
            (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
          K (le_baseField K))]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    rationalRelativeFixedFieldIdeleClassAdditiveType
        (hKfinite := hKfinite) (hfinite := hfinite)
        K L hLK ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L := by
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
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
  letI : NumberField E :=
    NumberField.of_module_finite ℚ E
  change Additive (IdeleClassGroup E) ≃+
    KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L
  exact
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional
      K L hLK

 noncomputable def rationalRelativeFixedFieldNormComparison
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
    (c : rationalRelativeFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK) :
    (KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation K) ×
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K :=
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  letI := hnormal
  letI : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  letI : NumberField F :=
    rationalNormQuotientNumberFieldOfFiniteDimensional F
  letI : NumberField E :=
    rationalNormQuotientNumberFieldOfFiniteDimensional E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  (relativeNorm rationalIdeleClassRepresentation K L hLK
      (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed K L hLK c),
    rationalAbstractFixedFieldIdeleClassEquivFixed K
      (Additive.ofMul
        (_root_.ideleClassNorm F E (Additive.toMul c))))

 noncomputable def rationalRelativeFixedFieldNormPreimageComparison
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
    (c : rationalRelativeFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK) :=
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
  let dQ : RelativeIdeleGroup.ClassGroup ℚ E :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv (K := ℚ) (L := E)).symm
      (Additive.toMul c)
  let dF : RelativeIdeleGroup.ClassGroup F E := towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
    ((TowerRelativeIdeleGroup.classGroupEquiv ℚ F E).symm dQ)
  (rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
      ((extensionFixedRepresentationEquiv
        rationalIdeleClassRepresentation K L hLK hnormal).symm
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
          K L hLK c)),
    Additive.ofMul dF)

private theorem rationalRelativeFixedFieldNormPreimageComparison_eq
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
    (c : rationalRelativeFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK) :
    (rationalRelativeFixedFieldNormPreimageComparison K L hLK hnormal c).1 =
    (rationalRelativeFixedFieldNormPreimageComparison K L hLK hnormal c).2 := by
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let _ := hnormal
  let _ : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional ℚ (SeparableClosure ℚ) K hKfinite
  let _ : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let _ : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let _ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let eUpper := rationalAbstractRelativeFixedFieldIdeleClassEquivFixed K L hLK
  let dQ : RelativeIdeleGroup.ClassGroup ℚ E :=
    (_root_.relativeIdeleClassBaseChangeMulEquiv (K := ℚ) (L := E)).symm
      (Additive.toMul c)
  let dF : RelativeIdeleGroup.ClassGroup F E :=
    towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E
      ((TowerRelativeIdeleGroup.classGroupEquiv ℚ F E).symm dQ)
  let eAmbient := extensionFixedRepresentationEquiv
    rationalIdeleClassRepresentation K L hLK hnormal
  let eFixed : Additive (IdeleClassGroup E) ≃+
      KummerTheory.ambientFixedAddSubgroup rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixedOfFiniteDimensional K L hLK
  let eRelative :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (IdeleClassGroup E) :=
    MulEquiv.toAdditive
      (_root_.relativeIdeleClassBaseChangeMulEquiv (K := ℚ) (L := E))
  let eTower :
      Additive (RelativeIdeleGroup.ClassGroup ℚ E) ≃+
        Additive (RelativeIdeleGroup.ClassGroup F E) :=
    MulEquiv.toAdditive ((TowerRelativeIdeleGroup.classGroupEquiv ℚ F E).symm.trans
      (towerRelativeIdeleClassBaseChangeMulEquiv ℚ F E))
  change
    (((eAmbient.trans eFixed.symm).trans eRelative.symm).trans eTower)
        (eAmbient.symm (eUpper c)) =
      Additive.ofMul dF
  apply addEquiv_trans_symm_trans_symm_trans_apply_eq
      eAmbient eFixed eRelative eTower
      (z := Additive.ofMul dQ)
  · have hAmbient := eAmbient.apply_symm_apply (eUpper c)
    have heUpper : eUpper c = eFixed c := rfl
    have heRelative : eRelative (Additive.ofMul dQ) = c := by
      apply Additive.toMul.injective
      change
        _root_.relativeIdeleClassBaseChangeMulEquiv
            (K := ℚ) (L := E) dQ =
          Additive.toMul c
      exact
        (_root_.relativeIdeleClassBaseChangeMulEquiv
          (K := ℚ) (L := E)).apply_symm_apply _
    exact hAmbient.trans (heUpper.trans (congrArg eFixed heRelative).symm)
  · rfl

 noncomputable def rationalRelativeFixedFieldNormCohomologyComparison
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
    (c : rationalRelativeFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK) :=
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
  letI : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  letI : NumberField F := NumberField.of_module_finite ℚ F
  letI : NumberField E := NumberField.of_module_finite ℚ E
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let eUpper :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed K L hLK
  let comparison :=
    rationalRelativeFixedFieldNormPreimageComparison
      K L hLK hnormal c
  ((rationalAbstractFixedFieldIdeleClassEquivFixed K).symm
      (relativeNorm rationalIdeleClassRepresentation
        K L hLK (eUpper c)),
    Additive.ofMul
      (RelativeIdeleGroup.Cohomology.ideleClassNorm F E
        (Additive.toMul comparison.2)))

private theorem rationalRelativeFixedFieldNormCohomologyComparison_eq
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
    (c : rationalRelativeFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK) :
    (rationalRelativeFixedFieldNormCohomologyComparison
      K L hLK hnormal c).1 =
      (rationalRelativeFixedFieldNormCohomologyComparison
        K L hLK hnormal c).2 := by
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
  let _ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let _ : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let eUpper :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed K L hLK
  let comparison :=
    rationalRelativeFixedFieldNormPreimageComparison
      K L hLK hnormal c
  change
    (rationalAbstractFixedFieldIdeleClassEquivFixed K).symm
        (relativeNorm rationalIdeleClassRepresentation
          K L hLK (eUpper c)) =
      Additive.ofMul
        (RelativeIdeleGroup.Cohomology.ideleClassNorm F E
          (Additive.toMul comparison.2))
  have htransport : comparison.1 = comparison.2 :=
    rationalRelativeFixedFieldNormPreimageComparison_eq
      K L hLK hnormal c
  have hnorm :=
    rationalAbstractFixedFieldIdeleClassEquivFixed_relativeNorm
      K L hLK hnormal (eUpper c)
  change
    (rationalAbstractFixedFieldIdeleClassEquivFixed K).symm
        (relativeNorm rationalIdeleClassRepresentation
          K L hLK (eUpper c)) =
      Additive.ofMul
        (RelativeIdeleGroup.Cohomology.ideleClassNorm F E
          (Additive.toMul comparison.1))
    at hnorm
  rw [htransport] at hnorm
  exact hnorm

/-- For a finite Galois pair of abstract fixed fields, the direct upper
fixed-part comparison intertwines the class-formation relative norm with
the ordinary idele-class norm. -/
theorem
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_relativeNorm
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
    (c : rationalRelativeFixedFieldIdeleClassAdditiveType
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK) :
    let comparison := rationalRelativeFixedFieldNormComparison
      (hKfinite := hKfinite) (hfinite := hfinite) K L hLK hnormal c
    comparison.1 = comparison.2 := by
  let _ := hnormal
  let F :=
    abstractFixedField ℚ (SeparableClosure ℚ) K
  let E :=
    abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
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
  let _ : NumberField F :=
    NumberField.of_module_finite ℚ F
  let _ : NumberField E :=
    NumberField.of_module_finite ℚ E
  let _ : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  change
    relativeNorm rationalIdeleClassRepresentation K L hLK
        (rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
          K L hLK c) =
      rationalAbstractFixedFieldIdeleClassEquivFixed K
        (Additive.ofMul
          (_root_.ideleClassNorm F E (Additive.toMul c)))
  let eUpper :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
      K L hLK
  let comparison :=
    rationalRelativeFixedFieldNormPreimageComparison
      K L hLK hnormal c
  let dF : RelativeIdeleGroup.ClassGroup F E :=
    Additive.toMul comparison.2
  have hcohom :=
    rationalRelativeFixedFieldNormCohomologyComparison_eq
      K L hLK hnormal c
  change
    (rationalAbstractFixedFieldIdeleClassEquivFixed K).symm
        (relativeNorm rationalIdeleClassRepresentation
          K L hLK (eUpper c)) =
      Additive.ofMul
        (RelativeIdeleGroup.Cohomology.ideleClassNorm F E
          dF)
    at hcohom
  have hbridge := rationalTowerRelativeClass_norm F E c
  change
    RelativeIdeleGroup.Cohomology.ideleClassNorm F E dF =
      _root_.ideleClassNorm F E (Additive.toMul c) at hbridge
  calc
    relativeNorm rationalIdeleClassRepresentation K L hLK (eUpper c) =
        rationalAbstractFixedFieldIdeleClassEquivFixed K
          ((rationalAbstractFixedFieldIdeleClassEquivFixed K).symm
            (relativeNorm rationalIdeleClassRepresentation
              K L hLK (eUpper c))) :=
      ((rationalAbstractFixedFieldIdeleClassEquivFixed K).apply_symm_apply _).symm
    _ = rationalAbstractFixedFieldIdeleClassEquivFixed K
          (Additive.ofMul
            (_root_.ideleClassNorm F E (Additive.toMul c))) :=
      congrArg (rationalAbstractFixedFieldIdeleClassEquivFixed K)
        (hcohom.trans (congrArg Additive.ofMul hbridge))

/-- The fixed-field comparison carries the abstract finite norm subgroup
exactly to the ordinary idele-class norm range of the actual fixed fields. -/
theorem
    map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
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
    (finiteNormSubgroup rationalIdeleClassRepresentation K L hLK).map
        (rationalAbstractFixedFieldIdeleClassEquivFixed
          K).symm.toAddMonoidHom =
      (_root_.ideleClassNorm F E).range.toAddSubgroup := by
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
  let _ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ F E
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let _ : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let _ : CommGroup (IdeleClassGroup F) :=
    rationalNormQuotientIdeleClassCommGroup F
  let _ : CommGroup (IdeleClassGroup E) :=
    rationalNormQuotientIdeleClassCommGroup E
  let eK : Additive (IdeleClassGroup F) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation K :=
    rationalAbstractFixedFieldIdeleClassEquivFixed
      (hfinite := hKfinite) K
  let eUpper : Additive (IdeleClassGroup E) ≃+
      KummerTheory.ambientFixedAddSubgroup
        rationalIdeleClassRepresentation L :=
    rationalAbstractRelativeFixedFieldIdeleClassEquivFixed
      (hKfinite := hKfinite) (hfinite := hfinite) K L hLK
  let f :
      KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation L →+
        KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K :=
    relativeNorm rationalIdeleClassRepresentation K L hLK
  let g : IdeleClassGroup E →* IdeleClassGroup F :=
    _root_.ideleClassNorm F E
  change f.range.map eK.symm.toAddMonoidHom = g.range.toAddSubgroup
  refine map_addRange_eq_monoidRange_toAddSubgroup_of_equiv
    (U := KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation L)
    (A := KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation K)
    (G := IdeleClassGroup E) (H := IdeleClassGroup F)
    (f := f) (g := g) (eU := eUpper) (eA := eK) ?_
  intro c
  have hcompat :
      f (eUpper c) = eK (Additive.ofMul (g (Additive.toMul c))) := by
    exact
      rationalAbstractRelativeFixedFieldIdeleClassEquivFixed_relativeNorm
        (hKfinite := hKfinite) (hfinite := hfinite) K L hLK hnormal c
  apply eK.injective
  exact Eq.trans (eK.apply_symm_apply (f (eUpper c))) hcompat

 noncomputable def rationalFiniteNormQuotientConcreteStep
    (K L : ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    FiniteNormQuotient rationalIdeleClassRepresentation K L hLK ≃+
      KummerTheory.ambientFixedAddSubgroup
          rationalIdeleClassRepresentation K ⧸
        finiteNormSubgroup rationalIdeleClassRepresentation K L hLK :=
  finiteNormQuotientConcreteEquiv
    rationalIdeleClassRepresentation K L hLK

/-- The finite norm quotient in the rational absolute representation is
the ordinary idele-class quotient by the actual norm subgroup of the
fixed-field extension. -/
noncomputable def
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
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
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    FiniteNormQuotient rationalIdeleClassRepresentation K L hLK ≃+
      rationalOrdinaryNormQuotientAdditiveType K L hLK hnormal := by
  letI : (extensionSubgroup K L hLK).Normal := hnormal
  letI : FiniteDimensional ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K) :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  letI : FiniteDimensional
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  letI : IsScalarTower ℚ
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
    IsScalarTower.of_algebraMap_eq'
      (R := ℚ)
      (S := abstractFixedField ℚ (SeparableClosure ℚ) K)
      (A := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)
      (RingHom.ext_rat
        (algebraMap ℚ (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK))
        ((algebraMap
            (abstractFixedField ℚ (SeparableClosure ℚ) K)
            (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)).comp
          (algebraMap ℚ (abstractFixedField ℚ (SeparableClosure ℚ) K))))
  letI : NumberField (abstractFixedField ℚ (SeparableClosure ℚ) K) :=
    rationalNormQuotientAbstractFixedFieldNumberField
      (hKfinite := hKfinite) K
  letI : NumberField (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
    rationalNormQuotientAbstractRelativeFixedFieldNumberField
      (hKfinite := hKfinite) (hfinite := hfinite) K L hLK
  letI : IsGalois
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK) :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  letI : CommGroup (IdeleClassGroup (abstractFixedField ℚ (SeparableClosure ℚ) K)) :=
    rationalNormQuotientIdeleClassCommGroup
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
  letI : (_root_.ideleClassNorm
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)).range.Normal :=
    rationalNormQuotientIdeleClassSubgroupNormal
      (F := abstractFixedField ℚ (SeparableClosure ℚ) K)
      (_root_.ideleClassNorm
        (abstractFixedField ℚ (SeparableClosure ℚ) K)
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)).range
  change FiniteNormQuotient rationalIdeleClassRepresentation K L hLK ≃+
    Additive (IdeleClassGroup (abstractFixedField ℚ (SeparableClosure ℚ) K) ⧸
      (_root_.ideleClassNorm
        (abstractFixedField ℚ (SeparableClosure ℚ) K)
        (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)).range)
  exact addEquivTransQuotientOfEquivMapEq
    (Q := FiniteNormQuotient
      rationalIdeleClassRepresentation K L hLK)
    (A := KummerTheory.ambientFixedAddSubgroup
      rationalIdeleClassRepresentation K)
    (G := IdeleClassGroup (abstractFixedField ℚ (SeparableClosure ℚ) K))
    (S := finiteNormSubgroup rationalIdeleClassRepresentation K L hLK)
    (N := (_root_.ideleClassNorm
      (abstractFixedField ℚ (SeparableClosure ℚ) K)
      (abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK)).range)
    (eConcrete := rationalFiniteNormQuotientConcreteStep
      (hfinite := hfinite) K L hLK)
    (e := rationalAbstractFixedFieldIdeleClassEquivFixed
      (hfinite := hKfinite) K)
    (hmap := map_rationalFiniteNormSubgroup_eq_ordinaryIdeleClassNormRange_concrete
      (hKfinite := hKfinite) (hfinite := hfinite) K L hLK hnormal)

 noncomputable def rationalFiniteNormQuotientClassValue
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
      rationalIdeleClassRepresentation K) :
    rationalOrdinaryNormQuotientAdditiveType
      (hKfinite := hKfinite) (hfinite := hfinite)
      K L hLK hnormal :=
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
  Additive.ofMul
    (QuotientGroup.mk' (_root_.ideleClassNorm F E).range
      (Additive.toMul
        ((rationalAbstractFixedFieldIdeleClassEquivFixed K).symm a)))

/-- The fixed-field norm-quotient comparison sends an abstract finite
norm class to the ordinary idele class of the transported
representative. -/
@[simp]
theorem
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient_finiteNormClass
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
      rationalIdeleClassRepresentation K) :
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        K L hLK hnormal
        (finiteNormClass rationalIdeleClassRepresentation
          K L hLK a) =
      rationalFiniteNormQuotientClassValue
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
  change
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient
        K L hLK hnormal
        (finiteNormClass rationalIdeleClassRepresentation
          K L hLK a) =
      Additive.ofMul
        (QuotientGroup.mk'
          (_root_.ideleClassNorm F E).range
          (Additive.toMul
            ((rationalAbstractFixedFieldIdeleClassEquivFixed K).symm
              a)))
  simp only [
    rationalFiniteNormQuotientEquivIdeleClassNormQuotient,
    rationalFiniteNormQuotientConcreteStep,
    addEquivTransQuotientOfEquivMapEq,
    quotientAddEquivOfEquivMapEqToQuotient]
  rfl

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationCore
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
# Finite Galois number-field extensions in the rational separable closure

An actual tower `L / K / ℚ` must be realized by compatible embeddings
before the rational absolute class formation can be applied.  We choose
only the upper embedding `L →ₐ[ℚ] SeparableClosure ℚ`; the lower embedding
is its restriction along `K →ₐ[ℚ] L`.  Thus the two field ranges, their
fixing subgroups, and the norm comparison all come from the existing
mathlib and LCFT constructions.

No second model of a number field, an idele class group, or a norm
quotient is introduced here.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

variable
    (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The embedding of the lower field obtained by restricting the one
chosen embedding of the top field. -/
noncomputable def numberFieldTowerLowerEmbedding :
    K →ₐ[ℚ] SeparableClosure ℚ :=
  (numberFieldSeparableClosureEmbedding L).comp
    (IsScalarTower.toAlgHom ℚ K L)

/-- The copy of `K` obtained from the chosen copy of `L`; this is the
lower field in the compatible realization of `L / K`. -/
def numberFieldTowerBaseField :
    IntermediateField ℚ (SeparableClosure ℚ) :=
  (numberFieldTowerLowerEmbedding K L).fieldRange

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The compatible embedded copy of `K` lies in the chosen embedded copy
of `L`. -/
theorem numberFieldTowerBaseField_le_topField :
    numberFieldTowerBaseField K L ≤
      numberFieldInRationalSeparableClosure L := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap K L y, rfl⟩

/-- The standard inclusion algebra on the two nested field ranges. -/
noncomputable instance numberFieldTowerBaseFieldAlgebra :
    Algebra (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) :=
  (IntermediateField.inclusion
    (numberFieldTowerBaseField_le_topField K L)).toRingHom.toAlgebra

instance numberFieldTowerBaseFieldScalarTower :
    IsScalarTower ℚ (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance numberFieldTowerBaseField_finiteDimensional :
    FiniteDimensional ℚ (numberFieldTowerBaseField K L) :=
  (numberFieldTowerLowerEmbedding K L).equivFieldRange.toLinearEquiv.finiteDimensional

noncomputable instance numberFieldTowerBaseField_numberField :
    NumberField (numberFieldTowerBaseField K L) :=
  NumberField.of_module_finite ℚ (numberFieldTowerBaseField K L)

noncomputable instance numberFieldTowerTopField_finiteDimensional :
    FiniteDimensional (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) :=
  FiniteDimensional.right ℚ
    (numberFieldTowerBaseField K L)
    (numberFieldInRationalSeparableClosure L)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The two field-range equivalences form the same square as the original
tower `L / K`. -/
@[simp]
theorem numberFieldTowerFieldRangeEquiv_algebraMap (x : K) :
    (numberFieldSeparableClosureEmbedding L).equivFieldRange
        (algebraMap K L x) =
      algebraMap (numberFieldTowerBaseField K L)
        (numberFieldInRationalSeparableClosure L)
        ((numberFieldTowerLowerEmbedding K L).equivFieldRange x) := by
  rfl

noncomputable instance numberFieldTowerTopField_isGalois :
    IsGalois (numberFieldTowerBaseField K L)
      (numberFieldInRationalSeparableClosure L) := by
  let _ : Algebra
      (numberFieldTowerLowerEmbedding K L).fieldRange
      (numberFieldSeparableClosureEmbedding L).fieldRange :=
    numberFieldTowerBaseFieldAlgebra K L
  exact
    IsGalois.of_equiv_equiv
      (F := K) (E := L)
      (M := (numberFieldTowerLowerEmbedding K L).fieldRange)
      (N := (numberFieldSeparableClosureEmbedding L).fieldRange)
      (f :=
        (numberFieldTowerLowerEmbedding K L).equivFieldRange.toRingEquiv)
      (g :=
        (numberFieldSeparableClosureEmbedding L).equivFieldRange.toRingEquiv)
      (by
        apply RingHom.ext
        intro x
        exact
          (numberFieldTowerFieldRangeEquiv_algebraMap K L x).symm)

/-- The closed subgroup representing the compatible embedded copy of
`K`. -/
def numberFieldTowerBaseSubgroup :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseField K L)

/-- The closed subgroup representing the chosen embedded copy of `L`. -/
def numberFieldTowerTopSubgroup :
    ClosedSubgroup
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  closedFixingSubgroup ℚ (SeparableClosure ℚ)
    (numberFieldInRationalSeparableClosure L)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Inclusion of compatible field ranges gives the contravariant
inclusion of their fixing subgroups. -/
theorem numberFieldTowerTopSubgroup_le_baseSubgroup :
    (numberFieldTowerTopSubgroup L).toSubgroup ≤
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  change
    (numberFieldInRationalSeparableClosure L).fixingSubgroup ≤
      (numberFieldTowerBaseField K L).fixingSubgroup
  exact
    (numberFieldTowerBaseField K L).fixingSubgroup_le
      (numberFieldTowerBaseField_le_topField K L)

/-- The separable closure of `K` is identified with
`SeparableClosure ℚ` endowed with the algebra structure induced by the
compatible lower embedding. -/
noncomputable def numberFieldTowerSeparableClosureEquiv :
    let i := numberFieldTowerLowerEmbedding K L
    letI : Algebra K (SeparableClosure ℚ) :=
      i.toRingHom.toAlgebra
    SeparableClosure K ≃ₐ[K] SeparableClosure ℚ := by
  dsimp only
  let i := numberFieldTowerLowerEmbedding K L
  let _ : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K (SeparableClosure ℚ) :=
    IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  letI : Algebra.IsSeparable K (SeparableClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      ℚ K (SeparableClosure ℚ)
  letI : IsSepClosure K (SeparableClosure ℚ) :=
    ⟨inferInstance, inferInstance⟩
  exact
    IsSepClosure.equiv K
      (SeparableClosure K) (SeparableClosure ℚ)

/-- The algebra structure on the rational separable closure induced by
the compatible lower embedding in a number-field tower. -/
@[reducible]
noncomputable def numberFieldTowerSeparableClosureBaseAlgebra :
    Algebra K (SeparableClosure ℚ) :=
  (numberFieldTowerLowerEmbedding K L).toRingHom.toAlgebra

/-- The algebra structure on the rational separable closure induced by
the chosen embedding of the top number field. -/
@[reducible]
noncomputable def numberFieldTowerSeparableClosureTopAlgebra :
    Algebra L (SeparableClosure ℚ) :=
  (numberFieldSeparableClosureEmbedding L).toRingHom.toAlgebra

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The compatible lower embedding also realizes the standard
`ℚ → K` scalar tower inside the rational separable closure. -/
theorem numberFieldTowerSeparableClosureBaseScalarTower :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    IsScalarTower ℚ K (SeparableClosure ℚ) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  exact
    IsScalarTower.of_algebraMap_eq'
      (numberFieldTowerLowerEmbedding K L).comp_algebraMap.symm

/-- The chosen top-field embedding realizes the standard
`ℚ → L` scalar tower inside the rational separable closure. -/
theorem numberFieldTowerSeparableClosureTopScalarTower :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsScalarTower ℚ L (SeparableClosure ℚ) := by
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  exact
    IsScalarTower.of_algebraMap_eq'
      (numberFieldSeparableClosureEmbedding L).comp_algebraMap.symm

/-- With the algebra structure induced by its chosen rational
embedding, the rational separable closure is a genuine Galois
overfield of a number field. -/
theorem numberFieldSeparableClosureTop_isGalois :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsGalois L (SeparableClosure ℚ) := by
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower ℚ L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopScalarTower L
  let : Algebra.IsSeparable L (SeparableClosure ℚ) :=
    Algebra.isSeparable_tower_top_of_isSeparable
      ℚ L (SeparableClosure ℚ)
  let : IsSepClosure L (SeparableClosure ℚ) :=
    ⟨inferInstance, inferInstance⟩
  exact
    IsGalois.of_algEquiv
      (IsSepClosure.equiv L
        (SeparableClosure L) (SeparableClosure ℚ))

/-- The actual cyclotomic `ZHat`-compositum of a number field and the
chosen rational separable closure form the expected scalar tower. -/
theorem
    numberFieldCyclotomicZHatCompositumSeparableClosureScalarTower :
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsScalarTower L
      (numberFieldCyclotomicZHatCompositum L)
      (SeparableClosure ℚ) := by
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  exact IsScalarTower.of_algebraMap_eq' rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The two compatible embeddings make the rational separable closure
an actual scalar tower over `K → L`. -/
theorem numberFieldTowerSeparableClosureScalarTower :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    IsScalarTower K L (SeparableClosure ℚ) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  exact IsScalarTower.of_algebraMap_eq' rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- With the compatible lower embedding, the rational separable
closure is a genuine Galois overfield of the original base field. -/
theorem numberFieldTowerSeparableClosure_isGalois :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    IsGalois K (SeparableClosure ℚ) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  exact
    IsGalois.of_algEquiv
      (numberFieldTowerSeparableClosureEquiv K L)

/-- Continuous restriction from the compatible separable closure to
the actual finite Galois extension in the original number-field
tower. -/
noncomputable def numberFieldTowerSeparableClosureRestriction :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    Gal(SeparableClosure ℚ / K) →ₜ*
      Gal(L / K) := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let _ : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let _ : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let eL : L →ₐ[K] SeparableClosure ℚ :=
    IsScalarTower.toAlgHom K L (SeparableClosure ℚ)
  let E : IntermediateField K (SeparableClosure ℚ) :=
    eL.fieldRange
  letI : FiniteDimensional K E :=
    eL.equivFieldRange.toLinearEquiv.finiteDimensional
  letI : IsGalois K E :=
    IsGalois.of_algEquiv eL.equivFieldRange
  let c :
      Gal(L / K) ≃*
        Gal(E / K) :=
    AlgEquiv.autCongr eL.equivFieldRange
  let rE :
      Gal(SeparableClosure ℚ / K) →*
        Gal(E / K) :=
    AlgEquiv.restrictNormalHom E
  refine
    { toMonoidHom :=
        AlgEquiv.restrictNormalHom L
      continuous_toFun := ?_ }
  have hrE : Continuous rE :=
    InfiniteGalois.restrictNormalHom_continuous E
  have hc : Continuous c.symm :=
    continuous_of_discreteTopology
  apply (hc.comp hrE).congr
  intro σ
  apply AlgEquiv.ext
  intro x
  apply eL.injective
  change
    eL
        (((AlgEquiv.autCongr eL.equivFieldRange).symm
          (AlgEquiv.restrictNormalHom E σ)) x) =
      eL ((AlgEquiv.restrictNormalHom L σ) x)
  have he (y : E) :
      eL (eL.equivFieldRange.symm y) = E.val y := by
    exact
      congrArg Subtype.val
        (eL.equivFieldRange.apply_symm_apply y)
  calc
    eL
          (((AlgEquiv.autCongr eL.equivFieldRange).symm
            (AlgEquiv.restrictNormalHom E σ)) x) =
        E.val
          ((AlgEquiv.restrictNormalHom E σ)
            (eL.equivFieldRange x)) := by
      simpa only [AlgEquiv.autCongr_symm,
        AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
        AlgEquiv.symm_symm] using
        he
          ((AlgEquiv.restrictNormalHom E σ)
            (eL.equivFieldRange x))
    _ = σ (eL x) := by
      exact
        AlgEquiv.restrictNormal_commutes σ E
          (eL.equivFieldRange x)
    _ = eL ((AlgEquiv.restrictNormalHom L σ) x) := by
      exact
        (AlgEquiv.restrictNormal_commutes σ L x).symm

/-- The compatible continuous restriction evaluates as ordinary
normal-field restriction. -/
@[simp]
theorem numberFieldTowerSeparableClosureRestriction_apply
    (σ :
      letI : Algebra K (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureBaseAlgebra K L
      letI : Algebra L (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureTopAlgebra L
      letI : IsScalarTower K L (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureScalarTower K L
      Gal(SeparableClosure ℚ / K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    numberFieldTowerSeparableClosureRestriction K L σ =
      AlgEquiv.restrictNormalHom L σ := by
  let _ : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let _ : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let _ : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  change
    (numberFieldTowerSeparableClosureRestriction K L).toMonoidHom σ =
      AlgEquiv.restrictNormalHom L σ
  rfl

/-- Restriction from the compatible separable closure onto the finite
Galois top field is surjective. -/
theorem numberFieldTowerSeparableClosureRestriction_surjective :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    Function.Surjective
      (numberFieldTowerSeparableClosureRestriction K L) := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let _ : IsGalois K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosure_isGalois K L
  intro τ
  obtain ⟨σ, hσ⟩ :=
    AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := L) (E := SeparableClosure ℚ) τ
  refine ⟨σ, ?_⟩
  rw [numberFieldTowerSeparableClosureRestriction_apply]
  exact hσ

/-- A `K`-automorphism of the common rational separable closure,
viewed as the corresponding rational automorphism fixing the embedded
copy of `K`. -/
noncomputable def numberFieldTowerSeparableClosureToBaseSubgroup :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    Gal(SeparableClosure ℚ / K) →*
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  let _ : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  have hmem : ∀ σ : Gal(SeparableClosure ℚ / K),
      AlgEquiv.restrictScalars ℚ σ ∈
        (numberFieldTowerBaseSubgroup K L).toSubgroup := by
    intro σ
    change
      AlgEquiv.restrictScalars ℚ σ ∈
        (numberFieldTowerBaseField K L).fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact σ.commutes y
  refine
    { toFun := fun σ =>
        ⟨AlgEquiv.restrictScalars ℚ σ, hmem σ⟩
      map_one' := by
        apply Subtype.ext
        rfl
      map_mul' := by
        intro σ τ
        apply Subtype.ext
        rfl }

/-- The compatible `K`-absolute Galois group is exactly the fixing
subgroup of the embedded copy of `K` inside the rational absolute
Galois group. -/
noncomputable def numberFieldTowerSeparableClosureEquivBaseSubgroup :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    Gal(SeparableClosure ℚ / K) ≃*
      (numberFieldTowerBaseSubgroup K L).toSubgroup := by
  letI : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  refine
    { toFun := numberFieldTowerSeparableClosureToBaseSubgroup K L
      invFun := fun τ =>
        { τ.1 with
          commutes' := fun x => ?_ }
      left_inv := ?_
      right_inv := ?_
      map_mul' := map_mul
        (numberFieldTowerSeparableClosureToBaseSubgroup K L) }
  · have hτ :
        ∀ z ∈ numberFieldTowerBaseField K L,
          τ.1 z = z := by
      exact
        (IntermediateField.mem_fixingSubgroup_iff
          (numberFieldTowerBaseField K L) τ.1).1 τ.2
    exact
      hτ
        (numberFieldTowerLowerEmbedding K L x)
        ⟨x, rfl⟩
  · intro σ
    apply AlgEquiv.ext
    intro x
    rfl
  · intro τ
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    rfl

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Coercing the base-subgroup comparison equivalence gives restriction of
scalars to the rational base. -/
@[simp]
theorem numberFieldTowerSeparableClosureEquivBaseSubgroup_apply_coe
    (σ :
      letI : Algebra K (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureBaseAlgebra K L
      Gal(SeparableClosure ℚ / K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    ((numberFieldTowerSeparableClosureEquivBaseSubgroup K L σ :
        (numberFieldTowerBaseSubgroup K L).toSubgroup) :
      Gal(SeparableClosure ℚ / ℚ)) =
      AlgEquiv.restrictScalars ℚ σ := by
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  change
    (numberFieldTowerSeparableClosureToBaseSubgroup K L σ).1 =
      AlgEquiv.restrictScalars ℚ σ
  rfl

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.ClassFieldAxiom.IdeleClassFormation
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The rational idele-class formation

This module identifies the fixed-field idele-class representation with
concrete relative idele class groups and transfers the cyclic low-degree Tate
cohomology calculation to prove the abstract class-field axiom.
-/

namespace GlobalClassFieldTheory

open scoped NumberField TensorProduct
open NumberField
open CyclicCohomology ClassFormation
open LocalClassFieldTheory

noncomputable section

open CategoryTheory

namespace Reciprocity

/-- The rational absolute idele-class representation satisfies the
abstract class-field axiom. -/
theorem rationalIdeleClassRepresentation_satisfiesClassFieldAxiom :
    SatisfiesClassFieldAxiom rationalIdeleClassRepresentation := by
  rintro ⟨K, hKfinite⟩
  rintro ⟨L, hLK, hnormal, hfinite, g, hg⟩
  let := hKfinite
  let := hnormal
  let := hfinite
  let Q := K.toSubgroup ⧸ extensionSubgroup K L hLK
  let : Fintype Q := Fintype.ofFinite Q
  let F := abstractFixedField ℚ (SeparableClosure ℚ) K
  let E := abstractRelativeFixedField ℚ (SeparableClosure ℚ) hLK
  let : FiniteDimensional ℚ F :=
    abstractFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K hKfinite
  let : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      ℚ (SeparableClosure ℚ) K L hLK hKfinite hfinite
  let : IsScalarTower ℚ F E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ E :=
    FiniteDimensional.trans ℚ F E
  let : NumberField F := NumberField.of_module_finite ℚ F
  let : NumberField E := NumberField.of_module_finite ℚ E
  let : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let eQ : Q ≃* Gal(E / F) :=
    abstractExtensionQuotientEquivGaloisGroup
      ℚ (SeparableClosure ℚ) K L hLK hnormal
  let g' : Gal(E / F) := eQ g
  have hg' : ∀ σ : Gal(E / F),
      σ ∈ Subgroup.zpowers g' :=
    map_cyclicGenerator eQ g hg
  let :=
    RelativeIdeleGroup.Cohomology.ideleClassMulDistribMulAction F E
  have hIdeleClassTateCard :=
    ClassFieldAxiom.ideleClass_tate_lowDegree_finite_card_eq_finrank_cyclic
      F E g' hg'
  let : IsCyclic Q :=
    CyclicCohomology.isCyclic_of_generator g hg
  let : CommGroup Q := IsCyclic.commGroup
  let : IsCyclic (Gal(E / F)) :=
    CyclicCohomology.isCyclic_of_generator g' hg'
  let : CommGroup (Gal(E / F)) := IsCyclic.commGroup
  let M :=
    extensionFixedRepresentation rationalIdeleClassRepresentation
      K L hLK hnormal
  let U :=
    Rep.ofMulDistribMulAction (E ≃ₐ[F] E)
      (RelativeIdeleGroup.ClassGroup F E)
  let eM : M ≅ Rep.res eQ.toMonoidHom U := by
    let e :=
      rationalAbstractExtensionIdeleClassEquiv K L hLK hnormal
    refine Rep.mkIso (Representation.Equiv.mk e.toIntLinearEquiv ?_)
    intro q
    apply LinearMap.ext
    intro x
    exact
      rationalAbstractExtensionIdeleClassEquiv_action
        K L hLK hnormal q x
  let eH0 :
      (Rep.FiniteCyclicGroup.normHomCompSub M g).homology ≅
        (Rep.FiniteCyclicGroup.normHomCompSub U g').homology :=
    (normHomCompSubHomologyIsoOfRepIso eM g) ≪≫
      normHomCompSubHomologyResEquivIso eQ U g
  let eHm1 :
      (Rep.FiniteCyclicGroup.subCompNormHom M g).homology ≅
        (Rep.FiniteCyclicGroup.subCompNormHom U g').homology :=
    (subCompNormHomHomologyIsoOfRepIso eM g) ≪≫
      subCompNormHomHomologyResEquivIso eQ U g
  let eTateH0 :
      tateCohomology M 0 ≅ tateCohomology U 0 :=
    TateCohomology.isoFiniteCyclicZero M g hg ≪≫ eH0 ≪≫
      (TateCohomology.isoFiniteCyclicZero U g' hg').symm
  let eTateHm1 :
      tateCohomology M (-1) ≅ tateCohomology U (-1) :=
    TateCohomology.isoFiniteCyclicNegOne M g hg ≪≫ eHm1 ≪≫
      (TateCohomology.isoFiniteCyclicNegOne U g' hg').symm
  let : Finite (tateCohomology U 0) := hIdeleClassTateCard.1
  let : Finite (tateCohomology U (-1)) := hIdeleClassTateCard.2.1
  let : Finite (tateCohomology M 0) :=
    Finite.of_equiv
      (tateCohomology U 0) eTateH0.symm.toLinearEquiv.toEquiv
  let : Finite (tateCohomology M (-1)) :=
    Finite.of_equiv
      (tateCohomology U (-1)) eTateHm1.symm.toLinearEquiv.toEquiv
  refine
    { finiteTateHZero := by
        change Finite (tateCohomology M 0)
        infer_instance
      finiteTateHMinusOne := by
        change Finite (tateCohomology M (-1))
        infer_instance
      tateHZero_card := ?_
      tateHMinusOne_card := ?_ }
  · change Nat.card (tateCohomology M 0) =
      ((DegreeData.FiniteAbstractExtension.ofInclusion
        L K hLK).degree : ℕ)
    calc
      Nat.card (tateCohomology M 0) =
          Nat.card (tateCohomology U 0) :=
        Nat.card_congr eTateH0.toLinearEquiv.toEquiv
      _ = Module.finrank F E := hIdeleClassTateCard.2.2.1
      _ =
          ((DegreeData.FiniteAbstractExtension.ofInclusion
            L K hLK).degree : ℕ) :=
        (finiteAbstractExtension_degree_eq_finrank
          ℚ (SeparableClosure ℚ) K L hLK hnormal
            hKfinite hfinite).symm
  · change Nat.card (tateCohomology M (-1)) = 1
    calc
      Nat.card (tateCohomology M (-1)) =
          Nat.card (tateCohomology U (-1)) :=
        Nat.card_congr eTateHm1.toLinearEquiv.toEquiv
      _ = 1 := hIdeleClassTateCard.2.2.2

end Reciprocity

end
end GlobalClassFieldTheory

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.AbstractCapitulation
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Transfer input for the principal ideal theorem

The Galois correspondence realizes a subgroup `S ≤ Gal(M / K)` as an
intermediate field.  The transfer construction independently realizes
`Gal(M / M^S)` as a subgroup of `Gal(M / K)`.  The first theorem below
identifies these two actual subgroups.

For `S` equal to the commutator subgroup, this identification puts the
transfer used by reciprocity in exactly the form covered by Witt's transfer
theorem.  Consequently that transfer is trivial.  No class-field
realization or norm-subgroup equality is assumed here.
-/

noncomputable section

universe u

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open ClassFormation
open CyclicCohomology

variable {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable {K : ClosedSubgroup G}

/-- The subgroup used by transfer for the intermediate field cut out by
`S` is exactly `S`, not merely an abstractly isomorphic copy. -/
theorem transferIntermediateSubgroup_eq_galoisCorrespondenceSubgroup
    (M : FiniteGaloisSubextension K)
    (S : Subgroup M.extensionQuotient) :
    transferNormNaturalityIntermediateSubgroup
        K (M.intermediateField S) M.field
        (M.field_le_intermediateField S)
        (M.intermediateField_le_base S) =
      S := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    refine QuotientGroup.induction_on x ?_
    intro m
    rw [transferNormNaturalityIntermediateInclusion_mk]
    apply (M.mem_intermediateSubgroup_iff S _).1
    rw [← M.extensionSubgroup_intermediateField_eq S]
    change (m : G) ∈ M.intermediateField S
    exact m.property
  · intro hq
    obtain ⟨k, rfl⟩ := M.extensionQuotientMk_surjective q
    have hk :
        k ∈ M.intermediateSubgroup S :=
      (M.mem_intermediateSubgroup_iff S k).2 hq
    let m : (M.intermediateField S).toSubgroup :=
      ⟨k.1, ⟨k, hk, rfl⟩⟩
    refine ⟨QuotientGroup.mk m, ?_⟩
    rw [transferNormNaturalityIntermediateInclusion_mk]
    exact
      congrArg
        (fun z : K.toSubgroup =>
          (QuotientGroup.mk z : M.extensionQuotient))
        (Subtype.ext (by rfl))

/-- For the maximal abelian intermediate field of `M / K`, the transfer
appearing in transfer--norm naturality is trivial.  This is the precise
group-theoretic input needed for principalization. -/
theorem commutatorIntermediateTransfer_eq_one
    (M : FiniteGaloisSubextension K) :
    let S := commutator M.extensionQuotient
    letI : (extensionSubgroup (M.intermediateField S) M.field
        (M.field_le_intermediateField S)).Normal :=
      M.extensionSubgroup_over_intermediate_normal S
    letI : Finite (K.toSubgroup ⧸
        extensionSubgroup K M.field M.below) :=
      M.finite
    transferNormNaturalityTransfer
        K (M.intermediateField S) M.field
        (M.field_le_intermediateField S)
        (M.intermediateField_le_base S) =
      1 := by
  dsimp only
  let S := commutator M.extensionQuotient
  let hLM := M.field_le_intermediateField S
  let hMK := M.intermediateField_le_base S
  let : (extensionSubgroup (M.intermediateField S) M.field hLM).Normal :=
    M.extensionSubgroup_over_intermediate_normal S
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K M.field (hLM.trans hMK)) :=
    M.finite
  let H :=
    transferNormNaturalityIntermediateSubgroup
      K (M.intermediateField S) M.field hLM hMK
  let e :=
    transferNormNaturalityIntermediateQuotientEquiv
      K (M.intermediateField S) M.field hLM hMK
  have hH : H = S := by
    exact transferIntermediateSubgroup_eq_galoisCorrespondenceSubgroup M S
  let hSFiniteIndex : S.FiniteIndex :=
    Subgroup.finiteIndex_of_finite
  let _ : S.FiniteIndex := hSFiniteIndex
  let hHFiniteIndex : H.FiniteIndex :=
    hH.symm ▸ hSFiniteIndex
  let _ : H.FiniteIndex := hHFiniteIndex
  let c : H ≃* S :=
    MulEquiv.subgroupCongr hH
  change
    e.symm.abelianizationCongr.toMonoidHom.comp
        (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : H →*
              Group.Abelianization H))) =
      1
  have hresult :
      e.symm.abelianizationCongr.toMonoidHom.comp
        (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : H →* Group.Abelianization H))) =
        1 := by
    have hcongr :
        c.abelianizationCongr.toMonoidHom.comp
            (Group.Abelianization.lift
              (MonoidHom.transfer
                (Group.Abelianization.of : H →* Group.Abelianization H))) =
          Group.Abelianization.lift
            (MonoidHom.transfer
              (Group.Abelianization.of : S →* Group.Abelianization S)) := by
      exact @abelianization_transfer_congr_subgroup
        M.extensionQuotient inferInstance H S hH
        hHFiniteIndex hSFiniteIndex
    apply MonoidHom.ext
    intro a
    change
      e.symm.abelianizationCongr
          (Group.Abelianization.lift
            (MonoidHom.transfer
              (Group.Abelianization.of : H →*
                Group.Abelianization H)) a) =
        1
    rw [← abelianizationCongr_symm]
    apply e.abelianizationCongr.injective
    simp only [e.abelianizationCongr.apply_symm_apply, map_one]
    apply c.abelianizationCongr.injective
    simp only [map_one]
    calc
      c.abelianizationCongr
          (Group.Abelianization.lift
            (MonoidHom.transfer
              (Group.Abelianization.of : H →*
                Group.Abelianization H)) a) =
        Group.Abelianization.lift
            (MonoidHom.transfer
              (Group.Abelianization.of :
                S →* Group.Abelianization S)) a := by
          change
            c.abelianizationCongr.toMonoidHom
                (Group.Abelianization.lift
                  (MonoidHom.transfer
                    (Group.Abelianization.of : H →*
                      Group.Abelianization H)) a) =
              Group.Abelianization.lift
                (MonoidHom.transfer
                  (Group.Abelianization.of :
                    S →* Group.Abelianization S)) a
          exact DFunLike.congr_fun hcongr a
      _ =
          GroupTheory.Transfer.Witt.commutatorTransfer
            (G := M.extensionQuotient) a := rfl
      _ = 1 := by
        rw [
          GroupTheory.Transfer.Witt.commutatorTransfer_eq_one_of_finite_abelianization]
        rfl
  exact hresult

section AbstractCapitulation

variable {Γ : IntegralRepGroupType}
  [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [TotallyDisconnectedSpace Γ]

/-- The fixed-field inclusion from a base field to the intermediate field
cut out by the commutator vanishes on the corresponding finite norm
quotients.  This is the capitulation statement supplied by reciprocity and
Witt transfer, before specializing the class formation to ideles. -/
theorem intermediateNormQuotientInclusion_commutator_eq_zero
    (D : DegreeData Γ) (A : Rep ℤ Γ)
    (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField Γ)
    (M : FiniteGaloisSubextension K.field) :
    let S := commutator M.extensionQuotient
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field M.field M.below) :=
      M.finite
    letI : Finite
        ((M.intermediateField S).toSubgroup ⧸
          extensionSubgroup (M.intermediateField S) M.field
            (M.field_le_intermediateField S)) :=
      M.extension_over_intermediate_finite S
    M.intermediateNormQuotientInclusion A S = 0 := by
  dsimp only
  let S := commutator M.extensionQuotient
  let hLM := M.field_le_intermediateField S
  let hMK := M.intermediateField_le_base S
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field M.field M.below) :=
    M.finite
  let : (extensionSubgroup K.field M.field M.below).Normal :=
    M.normal
  let : Finite
      ((M.intermediateField S).toSubgroup ⧸
        extensionSubgroup (M.intermediateField S) M.field hLM) :=
    M.extension_over_intermediate_finite S
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field (M.intermediateField S) hMK) :=
    M.intermediateField_finite S
  let :
      (extensionSubgroup (M.intermediateField S) M.field hLM).Normal :=
    M.extensionSubgroup_over_intermediate_normal S
  let T : FiniteAbstractFieldExtension Γ :=
    FiniteAbstractFieldExtension.ofInclusion
      (M.intermediateField S) K hMK
  let : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field M.field (hLM.trans T.below)) := by
    change Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field M.field M.below)
    exact M.finite
  let : (extensionSubgroup T.field.field M.field hLM).Normal := by
    change (extensionSubgroup (M.intermediateField S) M.field hLM).Normal
    exact M.extensionSubgroup_over_intermediate_normal S
  let E : FiniteGaloisSubextension T.base.field :=
    ⟨M.field, hLM.trans T.below, inferInstance, inferInstance⟩
  let : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field M.field hLM) := by
    change Finite
      ((M.intermediateField S).toSubgroup ⧸
        extensionSubgroup (M.intermediateField S) M.field hLM)
    exact M.extension_over_intermediate_finite S
  let E' : FiniteGaloisSubextension T.field.field :=
    ⟨M.field, hLM, inferInstance, inferInstance⟩
  have hnatural :=
    D.normResidueNaturality_transfer_inclusion
      A v hcf T M.field hLM
  have htransfer :
      transferNormNaturalityTransfer
          K.field (M.intermediateField S) M.field hLM hMK =
        1 :=
    commutatorIntermediateTransfer_eq_one M
  apply AddMonoidHom.ext
  intro a
  apply (D.normResidueSymbol A v hcf T.field E').injective
  have hnatural_a :
    D.normResidueSymbol A v hcf T.field E'
        (M.intermediateNormQuotientInclusion A S a) =
      MonoidHom.toAdditive
          (transferNormNaturalityTransfer
            K.field (M.intermediateField S) M.field hLM hMK)
        (D.normResidueSymbol A v hcf T.base E a) := by
    have hnatural_a_raw := (DFunLike.congr_fun hnatural a).symm
    change
      D.normResidueSymbol A v hcf T.field E'
          (M.intermediateNormQuotientInclusion A S a) =
        MonoidHom.toAdditive
            (transferNormNaturalityTransfer
              K.field (M.intermediateField S) M.field hLM hMK)
          (D.normResidueSymbol A v hcf T.base E a)
      at hnatural_a_raw
    exact hnatural_a_raw
  rw [hnatural_a, htransfer]
  change 0 = D.normResidueSymbol A v hcf T.field E' 0
  rw [map_zero]

end AbstractCapitulation

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteGaloisRealizationSubextension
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
# The finite Galois subextension attached to a number-field tower

This module realizes `L / K` as a finite Galois subextension inside the common
rational separable closure.  It packages the relevant fixing subgroups,
normality, and finite-index data for abstract reciprocity.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open CyclicCohomology
open AlgebraicNumberTheory
open LocalClassFieldTheory
open RamificationTheory

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The relative fixing subgroup in the compatible realization is
normal.  This is the existing LCFT ambient-embedding theorem specialized
to the number-field tower. -/
theorem numberFieldTowerExtensionSubgroup_normal :
    (extensionSubgroup
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal := by
  let j := numberFieldSeparableClosureEmbedding L
  let i :=
    j.comp (IsScalarTower.toAlgHom ℚ K L)
  let : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  let e := numberFieldTowerSeparableClosureEquiv K L
  change
    (extensionSubgroup
      (closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (AlgHom.fieldRange i))
      (closedFixingSubgroup ℚ (SeparableClosure ℚ)
        (AlgHom.fieldRange j))
      _).Normal
  exact
    ambientEmbeddedExtensionSubgroup_normal
      ℚ K L j e

/-- The relative quotient of fixing subgroups in the compatible
realization is finite. -/
theorem numberFieldTowerExtensionQuotient_finite :
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    Finite
      ((numberFieldTowerBaseSubgroup K L).toSubgroup ⧸
        extensionSubgroup
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) := by
  let j := numberFieldSeparableClosureEmbedding L
  let i :=
    j.comp (IsScalarTower.toAlgHom ℚ K L)
  let : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  let e := numberFieldTowerSeparableClosureEquiv K L
  change
    Finite
      ((closedFixingSubgroup ℚ (SeparableClosure ℚ)
          (AlgHom.fieldRange i)).toSubgroup ⧸
        extensionSubgroup
          (closedFixingSubgroup ℚ (SeparableClosure ℚ)
            (AlgHom.fieldRange i))
          (closedFixingSubgroup ℚ (SeparableClosure ℚ)
            (AlgHom.fieldRange j))
          _)
  exact
    ambientEmbeddedExtensionQuotient_finite
      ℚ K L j e

/-- The compatible realization of `L / K` as the finite Galois
subextension consumed by abstract reciprocity. -/
noncomputable def numberFieldTowerFiniteGaloisSubextension :
    FiniteGaloisSubextension
      (numberFieldTowerBaseSubgroup K L) where
  field := numberFieldTowerTopSubgroup L
  below := numberFieldTowerTopSubgroup_le_baseSubgroup K L
  normal := numberFieldTowerExtensionSubgroup_normal K L
  finite := by
    let :=
      numberFieldTowerExtensionSubgroup_normal K L
    exact numberFieldTowerExtensionQuotient_finite K L

/-- The lower fixing subgroup, with its finite absolute-index witness,
is the finite abstract field consumed by abstract reciprocity. -/
@[reducible]
noncomputable def numberFieldTowerFiniteAbstractField :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) where
  field := numberFieldTowerBaseSubgroup K L
  finite := by
    simpa only [numberFieldTowerBaseSubgroup,
      numberFieldTowerBaseField] using
      (ambientEmbeddedAbsoluteQuotientFinite
        ℚ K (numberFieldTowerLowerEmbedding K L))

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The compatible embedded absolute Galois subgroup of a number
field is open in the rational absolute Galois group. -/
theorem numberFieldTowerBaseSubgroup_isOpen :
    IsOpen
      ((numberFieldTowerBaseSubgroup K L :
          ClosedSubgroup
            (Gal(SeparableClosure ℚ / ℚ))) :
        Set (Gal(SeparableClosure ℚ / ℚ))) :=
  abstractFiniteClosedSubgroup_isOpen
    ℚ (SeparableClosure ℚ)
    (numberFieldTowerBaseSubgroup K L)
    (numberFieldTowerFiniteAbstractField K L).finite

/-- The quotient represented by the compatible abstract subextension is
the actual `Gal(L / K)`. -/
noncomputable def
    numberFieldTowerExtensionQuotientEquivGaloisGroup :
    (numberFieldTowerFiniteGaloisSubextension K L).extensionQuotient ≃*
      Gal(L / K) := by
  let j := numberFieldSeparableClosureEmbedding L
  let i :=
    j.comp (IsScalarTower.toAlgHom ℚ K L)
  letI : Algebra K (SeparableClosure ℚ) :=
    i.toRingHom.toAlgebra
  let e := numberFieldTowerSeparableClosureEquiv K L
  let H₀ :=
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
      (AlgHom.fieldRange i)
  let J₀ :=
    closedFixingSubgroup ℚ (SeparableClosure ℚ)
      (AlgHom.fieldRange j)
  let hJH : J₀.toSubgroup ≤ H₀.toSubgroup := by
    change j.fieldRange.fixingSubgroup ≤ i.fieldRange.fixingSubgroup
    apply i.fieldRange.fixingSubgroup_le
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨algebraMap K L y, rfl⟩
  letI : (extensionSubgroup H₀ J₀ hJH).Normal :=
    ambientEmbeddedExtensionSubgroup_normal
      ℚ K L j e
  change
    (H₀.toSubgroup ⧸ extensionSubgroup H₀ J₀ hJH) ≃*
      Gal(L / K)
  exact
    ambientEmbeddedExtensionQuotientEquivGaloisGroup
      ℚ K L j e

/-- Under the compatible realization, the finite quotient class of an
absolute automorphism is its genuine restriction to `L`. -/
theorem
    numberFieldTowerExtensionQuotientEquivGaloisGroup_mk_baseSubgroupEquiv
    (σ :
      letI : Algebra K (SeparableClosure ℚ) :=
        numberFieldTowerSeparableClosureBaseAlgebra K L
      Gal(SeparableClosure ℚ / K)) :
    letI : Algebra K (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureBaseAlgebra K L
    letI : Algebra L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureTopAlgebra L
    letI : IsScalarTower K L (SeparableClosure ℚ) :=
      numberFieldTowerSeparableClosureScalarTower K L
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    numberFieldTowerExtensionQuotientEquivGaloisGroup K L
        (QuotientGroup.mk
          (numberFieldTowerSeparableClosureEquivBaseSubgroup
            K L σ)) =
      AlgEquiv.restrictNormalHom L σ := by
  let j :=
    numberFieldSeparableClosureEmbedding L
  let : Algebra K (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureBaseAlgebra K L
  let : Algebra L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureTopAlgebra L
  let : IsScalarTower K L (SeparableClosure ℚ) :=
    numberFieldTowerSeparableClosureScalarTower K L
  let e :=
    numberFieldTowerSeparableClosureEquiv K L
  let :=
    numberFieldTowerExtensionSubgroup_normal K L
  apply AlgEquiv.ext
  intro x
  apply j.injective
  calc
    j
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L
          (QuotientGroup.mk
            (numberFieldTowerSeparableClosureEquivBaseSubgroup
              K L σ)) x) =
        (numberFieldTowerSeparableClosureEquivBaseSubgroup
          K L σ).1.1 (j x) := by
      convert
        (ambientEmbeddedExtensionQuotientEquivGaloisGroup_mk_apply
          ℚ K L j e
          (numberFieldTowerSeparableClosureEquivBaseSubgroup
            K L σ) x) using 1; rfl
    _ = σ (j x) := rfl
    _ =
        j
          ((AlgEquiv.restrictNormalHom L σ) x) := by
      exact
        (AlgEquiv.restrictNormal_commutes σ L x).symm

end Reciprocity
end GlobalClassFieldTheory

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The compatible finite Galois realization of an abelian number
field extension, bundled with commutativity of its actual abstract
quotient. -/
noncomputable def numberFieldTowerFiniteAbelianSubextension
    [hAbelian : IsAbelianGalois K L] :
    FiniteAbelianSubextension
      (numberFieldTowerBaseSubgroup K L) := by
  letI : IsGalois K L := hAbelian.toIsGalois
  exact
    { toFiniteGaloisExtension :=
        numberFieldTowerFiniteGaloisSubextension K L
      commutative := by
        let e :=
          numberFieldTowerExtensionQuotientEquivGaloisGroup K L
        exact
          { is_comm :=
              ⟨fun x y => by
                apply e.injective
                rw [map_mul, map_mul]
                exact
                  hAbelian.toIsMulCommutative.is_comm.comm
                    (e x) (e y)⟩ } }

end Reciprocity
end GlobalClassFieldTheory

end

end
