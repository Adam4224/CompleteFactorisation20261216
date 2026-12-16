-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import DZ436.P0064
public import DZ436.P0076
public import DZ436.P0115
public import DZ436.P0106
public import DZ436.P0058
public import DZ436.P0059

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.IntermediateFieldNormResidueNaturality
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Restriction naturality for the concrete local norm-residue symbol

The abstract class formation supplies restriction naturality.  This file
constructs the field-facing restriction map for two finite Galois intermediate
fields in the fixed separable closure and transports the naturality identity
to the concrete local norm-residue symbol.

The intermediate-field restriction is packaged here so callers do not have
to install the auxiliary `Algebra E F` and scalar-tower instances attached
to an inclusion `E ≤ F`.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory
open scoped IsMulCommutative

universe u v

variable {K : Type u} {Omega : Type v}
  [Field K] [Field Omega] [Algebra K Omega]

 abbrev intermediateNormResidueAbsoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

 abbrev absoluteUnits (K : Type) [Field K] :
    Rep ℤ (intermediateNormResidueAbsoluteGalois K) :=
  intrinsicAbsoluteUnits K

 abbrev intermediateNormResidueAbstractBase (K : Type) [Field K] :
    ClosedSubgroup (intermediateNormResidueAbsoluteGalois K) :=
  intrinsicAbstractBase K

section AbstractToConcrete

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- The finite abstract norm class represented by a base-field unit in an
explicit separable-closure realization. -/
 def embeddedBaseNormClass
    (i : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    FiniteNormQuotient (absoluteUnits K) (intermediateNormResidueAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below :=
  finiteNormClass (absoluteUnits K) (intermediateNormResidueAbstractBase K)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).field
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
      (Additive.ofMul a))

/-- Before specializing the local datum, the concrete norm-residue symbol is
the abstract norm-residue class transported through the canonical quotient
equivalence.  This pointwise transport formula expresses abstract
restriction naturality as a statement about actual field automorphisms. -/
theorem concreteNormResidueSymbolOfEmbedding_eq_abstract
    (i : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (intermediateNormResidueAbsoluteGalois K))
    (v : ValuationData D (absoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (absoluteUnits K)) (a : Kˣ) :
    concreteNormResidueSymbolOfEmbedding K L i D v hcf a =
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K L i).abelianizationCongr
        (Additive.toMul
          (D.normResidueSymbol (absoluteUnits K) v hcf (intrinsicFiniteAbstractBase K)
            (finiteGaloisAbstractExtensionOfEmbedding K L i)
            (embeddedBaseNormClass K L i a))) := by
  let Eabs := finiteGaloisAbstractExtensionOfEmbedding K L i
  let q := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
  let xabs := embeddedBaseNormClass K L i a
  let z := D.normResidueSymbol (absoluteUnits K) v hcf
    (intrinsicFiniteAbstractBase K) Eabs xabs
  have hnorm :
      finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i xabs =
        Additive.ofMul
          (normClass K L a) := by
    convert
      finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit
        K L i a using 1 <;> rfl
  have hsource :
      MulEquiv.toAdditive q.abelianizationCongr.symm
          (Additive.ofMul (q.abelianizationCongr (Additive.toMul z))) = z := by
    apply Additive.toMul.injective
    exact q.abelianizationCongr.symm_apply_apply (Additive.toMul z)
  have hforward :
      concreteReciprocityAddEquivOfEmbedding K L i D v hcf
          (Additive.ofMul (q.abelianizationCongr (Additive.toMul z))) =
        Additive.ofMul
          (normClass K L a) := by
    change finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (D.abstractReciprocityEquiv (absoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs
          (MulEquiv.toAdditive q.abelianizationCongr.symm
            (Additive.ofMul
              (q.abelianizationCongr (Additive.toMul z))))) = _
    rw [hsource]
    change finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (D.abstractReciprocityEquiv (absoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs
          ((D.abstractReciprocityEquiv
            (absoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs).symm xabs)) = _
    rw [(D.abstractReciprocityEquiv
      (absoluteUnits K) v hcf (intrinsicFiniteAbstractBase K) Eabs).apply_symm_apply,
      hnorm]
  change (concreteReciprocityEquivOfEmbedding K L i D v hcf).symm
      (normClass K L a) =
    q.abelianizationCongr (Additive.toMul z)
  apply (concreteReciprocityEquivOfEmbedding K L i D v hcf).injective
  rw [(concreteReciprocityEquivOfEmbedding
    K L i D v hcf).apply_symm_apply]
  exact (congrArg Additive.toMul hforward).symm

end AbstractToConcrete

section IntermediateRestriction

variable (K : Type) [Field K]
  [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private theorem commGroup_abelianizationCongr_of
    {G H : Type*} [Group G] [CommGroup H]
    (q : G ≃* H) (x : G) :
    (Group.Abelianization.equivOfComm (H := H)).symm
        (q.abelianizationCongr (Group.Abelianization.of x)) =
      q x := by
  exact
    (congrArg (Group.Abelianization.equivOfComm (H := H)).symm
      (abelianizationCongr_of q x)).trans
      ((Group.Abelianization.equivOfComm (H := H)).symm_apply_apply (q x))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem intermediateFieldRestrict_abstractQuotient_mk
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F]
    (sigma : (intermediateNormResidueAbstractBase K).toSubgroup) :
    intermediateFieldRestrictNormalHom E F hEF
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
          (QuotientGroup.mk sigma)) =
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
        (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) := by
  apply AlgEquiv.ext
  intro x
  apply E.val.injective
  calc
    E.val ((intermediateFieldRestrictNormalHom E F hEF)
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
          (QuotientGroup.mk sigma)) x) =
      F.val
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
            (QuotientGroup.mk sigma))
          (IntermediateField.inclusion hEF x)) :=
            intermediateFieldRestrictNormalHom_apply_val E F hEF _ x
    _ = sigma.1 (F.val (IntermediateField.inclusion hEF x)) := by
      exact finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
        K F F.val sigma (IntermediateField.inclusion hEF x)
    _ = (Subgroup.inclusion le_rfl sigma).1 (E.val x) := rfl
    _ = E.val
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
          (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))) x) := by
      exact (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
        K E E.val (Subgroup.inclusion le_rfl sigma) x).symm

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem embeddedAbstractExtension_field_le
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F] :
    (finiteGaloisAbstractExtensionOfEmbedding K F F.val).field.toSubgroup ≤
      (finiteGaloisAbstractExtensionOfEmbedding K E E.val).field.toSubgroup := by
  change
    (closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange F.val)).toSubgroup ≤
      (closedFixingSubgroup K (SeparableClosure K)
        (AlgHom.fieldRange E.val)).toSubgroup
  simp only [IntermediateField.fieldRange_val]
  change F.fixingSubgroup ≤ E.fixingSubgroup
  exact E.fixingSubgroup_le hEF

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem intermediateFieldRestrict_abstractAbelianization_of_mk
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (sigma : (intermediateNormResidueAbstractBase K).toSubgroup) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K F F.val).abelianizationCongr
              (Group.Abelianization.of (QuotientGroup.mk sigma)))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K E E.val).abelianizationCongr
            (normResidueNaturalityAbelianizedRestriction
              (intermediateNormResidueAbstractBase K) (intermediateNormResidueAbstractBase K)
              (finiteGaloisAbstractExtensionOfEmbedding K E E.val).field
              (finiteGaloisAbstractExtensionOfEmbedding K F F.val).field
              (finiteGaloisAbstractExtensionOfEmbedding K E E.val).below
              (finiteGaloisAbstractExtensionOfEmbedding K F F.val).below
              le_rfl (embeddedAbstractExtension_field_le K E F hEF)
              (Group.Abelianization.of (QuotientGroup.mk sigma)))) := by
  let B := intermediateNormResidueAbstractBase K
  let EE := finiteGaloisAbstractExtensionOfEmbedding K E E.val
  let EF := finiteGaloisAbstractExtensionOfEmbedding K F F.val
  let qE := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
  let qF := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
  have hrestriction :
      normResidueNaturalityAbelianizedRestriction
          B B EE.field EF.field EE.below EF.below le_rfl
          (embeddedAbstractExtension_field_le K E F hEF)
          (Group.Abelianization.of (QuotientGroup.mk sigma)) =
        Group.Abelianization.of
          (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) :=
    normResidueNaturalityAbelianizedRestriction_of_mk
      B B EE.field EF.field EE.below EF.below le_rfl
      (embeddedAbstractExtension_field_le K E F hEF) sigma
  calc
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (qF.abelianizationCongr
            (Group.Abelianization.of (QuotientGroup.mk sigma)))) =
      intermediateFieldRestrictNormalHom E F hEF
        (qF (QuotientGroup.mk sigma)) :=
      congrArg (intermediateFieldRestrictNormalHom E F hEF)
        (commGroup_abelianizationCongr_of
          qF (QuotientGroup.mk sigma))
    _ = qE (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) :=
      intermediateFieldRestrict_abstractQuotient_mk K E F hEF sigma
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (Group.Abelianization.of
            (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)))) :=
      (commGroup_abelianizationCongr_of qE
        (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))).symm
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl
            (embeddedAbstractExtension_field_le K E F hEF)
            (Group.Abelianization.of (QuotientGroup.mk sigma)))) :=
      congrArg
        (fun w => (Group.Abelianization.equivOfComm
          (H := Gal(E / K))).symm (qE.abelianizationCongr w))
        hrestriction.symm

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem intermediateFieldRestrict_abstractAbelianization
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K F F.val).extensionQuotient) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val).abelianizationCongr
            z)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (intermediateNormResidueAbstractBase K) (intermediateNormResidueAbstractBase K)
            (finiteGaloisAbstractExtensionOfEmbedding K E E.val).field
            (finiteGaloisAbstractExtensionOfEmbedding K F F.val).field
            (finiteGaloisAbstractExtensionOfEmbedding K E E.val).below
            (finiteGaloisAbstractExtensionOfEmbedding K F F.val).below
            le_rfl (embeddedAbstractExtension_field_le K E F hEF) z)) := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  exact
    intermediateFieldRestrict_abstractAbelianization_of_mk
      K E F hEF sigma

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Restriction naturality for the concrete norm-residue symbol, before
specializing the three structures of the local class formation.  Both
extensions are literal intermediate fields of the fixed separable closure,
so the vertical Galois map is the actual restriction map above. -/
theorem concreteNormResidueAutomorphism_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F]
    (D : DegreeData (intermediateNormResidueAbsoluteGalois K))
    (v : ValuationData D (absoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (absoluteUnits K)) (a : Kˣ) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (concreteNormResidueSymbolOfEmbedding
            K F F.val D v hcf a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (concreteNormResidueSymbolOfEmbedding
          K E E.val D v hcf a) := by
  let B := intermediateNormResidueAbstractBase K
  let BF := intrinsicFiniteAbstractBase K
  let EE := finiteGaloisAbstractExtensionOfEmbedding K E E.val
  let EF := finiteGaloisAbstractExtensionOfEmbedding K F F.val
  let qE := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K E E.val
  let qF := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K F F.val
  let xE := embeddedBaseNormClass K E E.val a
  let xF := embeddedBaseNormClass K F F.val a
  have hFE : EF.field.toSubgroup ≤ EE.field.toSubgroup :=
    embeddedAbstractExtension_field_le K E F hEF
  let hEENormal : (extensionSubgroup B EE.field EE.below).Normal :=
    EE.normal
  let hEFNormal : (extensionSubgroup B EF.field EF.below).Normal :=
    EF.normal
  let hEEFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) :=
    EE.finite
  let hEFFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EF.field EF.below) :=
    EF.finite
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext sigma
      constructor
      · intro _
        trivial
      · intro _
        exact sigma.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (intermediateNormResidueAbsoluteGalois K) := {
    field := BF
    base := BF
    below := le_rfl
    finiteQuotient := hBBFinite }
  let : (extensionSubgroup T.base.field EE.field EE.below).Normal := by
    change (extensionSubgroup B EE.field EE.below).Normal
    exact hEENormal
  let : (extensionSubgroup T.field.field EF.field EF.below).Normal := by
    change (extensionSubgroup B EF.field EF.below).Normal
    exact hEFNormal
  let : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below)
    exact hEEFinite
  let : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EF.field EF.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EF.field EF.below)
    exact hEFFinite
  have hnorm : finiteReciprocityNaturalityNormMap (absoluteUnits K)
        B B EE.field EF.field EE.below EF.below le_rfl hFE xF = xE := by
    let aB := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
      (Additive.ofMul a)
    have hmap := finiteReciprocityNaturalityNormMap_finiteNormClass
      (absoluteUnits K) B B EE.field EF.field EE.below EF.below le_rfl hFE aB
    exact hmap.trans (congrArg
      (finiteNormClass (absoluteUnits K) B EE.field EE.below)
      (relativeNorm_self (absoluteUnits K) B aB))
  have hraw := D.normResidueNaturality_norm_restriction
    (absoluteUnits K) v hcf
    T EE.field EF.field EE.below EF.below hFE
  have hrawa := DFunLike.congr_fun hraw xF
  change _ =
    D.normResidueSymbol (absoluteUnits K) v hcf BF EE
      (finiteReciprocityNaturalityNormMap (absoluteUnits K) B B EE.field EF.field EE.below EF.below le_rfl hFE xF) at hrawa
  rw [hnorm] at hrawa
  let zF := D.normResidueSymbol (absoluteUnits K) v hcf BF EF xF
  let zE := D.normResidueSymbol (absoluteUnits K) v hcf BF EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
        B B EE.field EF.field EE.below EF.below le_rfl hFE
        (Additive.toMul zF) = Additive.toMul zE := by
    exact congrArg Additive.toMul hrawa
  rw [concreteNormResidueSymbolOfEmbedding_eq_abstract
      K F F.val D v hcf a,
    concreteNormResidueSymbolOfEmbedding_eq_abstract
      K E E.val D v hcf a]
  change intermediateFieldRestrictNormalHom E F hEF
      ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
        (qF.abelianizationCongr (Additive.toMul zF))) =
    (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
      (qE.abelianizationCongr (Additive.toMul zE))
  calc
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (qF.abelianizationCongr (Additive.toMul zF))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EF.field EE.below EF.below le_rfl hFE
            (Additive.toMul zF))) :=
      intermediateFieldRestrict_abstractAbelianization
        K E F hEF (Additive.toMul zF)
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr (Additive.toMul zE)) :=
      congrArg
        (fun w => (Group.Abelianization.equivOfComm
          (H := Gal(E / K))).symm (qE.abelianizationCongr w)) hz

/-- Restriction naturality for the canonical local norm-residue symbol,
expressed through automorphisms of finite abelian intermediate fields. -/
theorem localArtinAutomorphism_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F] (a : Kˣ) :
    intermediateFieldRestrictNormalHom E F hEF
        ((Group.Abelianization.equivOfComm (H := Gal(F / K))).symm
          (localArtinMonoidHom K F a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (localArtinMonoidHom K E a) := by
  rw [localArtinMonoidHom_eq_of_embedding K F F.val,
    localArtinMonoidHom_eq_of_embedding K E E.val]
  exact concreteNormResidueAutomorphism_restrict
    K E F hEF
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K) a

end IntermediateRestriction

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidueNaturality
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Restriction naturality of the actual abelian local Artin map

The actual algebraic and continuous Artin maps commute with restriction
between finite abelian intermediate fields of the fixed separable closure.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory
open RamificationTheory

variable (K : Type) [Field K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Restriction between the actual Galois groups of two finite intermediate
fields, bundled as a continuous homomorphism for their finite Krull
topologies. -/
noncomputable def intermediateFieldRestrictContinuous
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsGalois K E] [IsGalois K F] :
    Gal(F / K) →ₜ* Gal(E / K) :=
  { intermediateFieldRestrictNormalHom E F hEF with
    continuous_toFun := continuous_of_discreteTopology }

/-- Finite Artin homomorphisms commute with restriction along a
tower of finite abelian intermediate fields. -/
theorem abelianLocalArtinMonoidHom_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F] :
    (intermediateFieldRestrictNormalHom E F hEF).comp
        (abelianLocalArtinMonoidHom K F) =
      abelianLocalArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro a
  exact localArtinAutomorphism_restrict K E F hEF a

/-- The continuous actual finite Artin maps commute with restriction along
a tower of finite abelian intermediate fields. -/
theorem abelianLocalArtinMap_restrict
    (E F : IntermediateField K (SeparableClosure K)) (hEF : E ≤ F)
    [FiniteDimensional K E] [FiniteDimensional K F]
    [IsAbelianGalois K E] [IsAbelianGalois K F] :
    (intermediateFieldRestrictContinuous K E F hEF).comp
        (abelianLocalArtinMap K F) =
      abelianLocalArtinMap K E := by
  apply ContinuousMonoidHom.ext
  intro a
  change intermediateFieldRestrictNormalHom E F hEF
      (abelianLocalArtinMap K F a) =
    abelianLocalArtinMap K E a
  rw [show abelianLocalArtinMap K F a =
      abelianLocalArtinMonoidHom K F a by
        exact DFunLike.congr_fun (abelianLocalArtinMap_toMonoidHom K F) a,
    show abelianLocalArtinMap K E a =
      abelianLocalArtinMonoidHom K E a by
        exact DFunLike.congr_fun (abelianLocalArtinMap_toMonoidHom K E) a]
  exact DFunLike.congr_fun
    (abelianLocalArtinMonoidHom_restrict K E F hEF) a

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GeneralTowerNaturality
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Restriction naturality in an arbitrary finite abelian tower

The fixed-separable-closure form of finite local reciprocity naturality is
transported here to an arbitrary tower `K ⊂ E ⊂ L`.  The two extensions are
realized compatibly in the chosen separable closure by first embedding `L`
and then restricting that embedding to `E`.  Abstract norm--residue
naturality then becomes the actual restriction homomorphism
`Gal(L/K) → Gal(E/K)`.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory
open scoped IsMulCommutative

 abbrev towerAbsoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

 abbrev towerAbsoluteUnits (K : Type) [Field K] :
    Rep ℤ (towerAbsoluteGalois K) :=
  intrinsicAbsoluteUnits K

 abbrev towerAbstractBase (K : Type) [Field K] :
    ClosedSubgroup (towerAbsoluteGalois K) :=
  intrinsicAbstractBase K

 def towerLowerEmbedding
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    (iL : L →ₐ[K] SeparableClosure K) :
    E →ₐ[K] SeparableClosure K :=
  iL.comp (IsScalarTower.toAlgHom K E L)

 def towerEmbeddedBaseNormClass
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (i : L →ₐ[K] SeparableClosure K) (a : Kˣ) :
    FiniteNormQuotient (towerAbsoluteUnits K) (towerAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below :=
  finiteNormClass (towerAbsoluteUnits K) (towerAbstractBase K)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).field
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below
    (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
      (Additive.ofMul a))

private theorem towerEmbeddedFieldRange_le
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    (iL : L →ₐ[K] SeparableClosure K) :
    AlgHom.fieldRange (towerLowerEmbedding K E L iL) ≤
      AlgHom.fieldRange iL := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  exact ⟨algebraMap E L y, rfl⟩

private theorem towerEmbeddedAbstractExtension_field_le
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K) :
    (finiteGaloisAbstractExtensionOfEmbedding K L iL).field.toSubgroup ≤
      (finiteGaloisAbstractExtensionOfEmbedding K E
        (towerLowerEmbedding K E L iL)).field.toSubgroup := by
  change
    (closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange iL)).toSubgroup ≤
    (closedFixingSubgroup K (SeparableClosure K)
      (AlgHom.fieldRange (towerLowerEmbedding K E L iL))).toSubgroup
  change
    (AlgHom.fieldRange iL).fixingSubgroup ≤
      (AlgHom.fieldRange (towerLowerEmbedding K E L iL)).fixingSubgroup
  exact
    (AlgHom.fieldRange (towerLowerEmbedding K E L iL)).fixingSubgroup_le
      (towerEmbeddedFieldRange_le K E L iL)

private theorem towerRestrict_abstractQuotient_mk
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsGalois K E] [IsGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (sigma : (towerAbstractBase K).toSubgroup) :
    AlgEquiv.restrictNormalHom E
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma)) =
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K E (towerLowerEmbedding K E L iL)
        (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma)) := by
  let iE := towerLowerEmbedding K E L iL
  apply AlgEquiv.ext
  intro x
  apply iE.injective
  calc
    iE ((AlgEquiv.restrictNormalHom E
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma))) x) =
        iL ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L iL (QuotientGroup.mk sigma)) (algebraMap E L x)) := by
      change
        iL (algebraMap E L
          ((AlgEquiv.restrictNormalHom E
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
              K L iL (QuotientGroup.mk sigma))) x)) =
          iL ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL (QuotientGroup.mk sigma)) (algebraMap E L x))
      exact congrArg iL
        (AlgEquiv.restrictNormal_commutes
          (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL (QuotientGroup.mk sigma)) E x)
    _ = sigma.1 (iL (algebraMap E L x)) := by
      exact
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K L iL sigma (algebraMap E L x)
    _ = sigma.1 (iE x) := rfl
    _ = iE
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K E iE
          (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))) x) := by
      exact
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K E iE (Subgroup.inclusion le_rfl sigma) x).symm

private theorem towerRestrict_abstractAbelianization
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L iL).extensionQuotient) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L iL).abelianizationCongr z)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K E (towerLowerEmbedding K E L iL)).abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            (towerAbstractBase K) (towerAbstractBase K)
            (finiteGaloisAbstractExtensionOfEmbedding
              K E (towerLowerEmbedding K E L iL)).field
            (finiteGaloisAbstractExtensionOfEmbedding K L iL).field
            (finiteGaloisAbstractExtensionOfEmbedding
              K E (towerLowerEmbedding K E L iL)).below
            (finiteGaloisAbstractExtensionOfEmbedding K L iL).below
            le_rfl (towerEmbeddedAbstractExtension_field_le K E L iL) z)) := by
  let B := towerAbstractBase K
  let EE :=
    finiteGaloisAbstractExtensionOfEmbedding K E
      (towerLowerEmbedding K E L iL)
  let EL := finiteGaloisAbstractExtensionOfEmbedding K L iL
  let qE :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      K E (towerLowerEmbedding K E L iL)
  let qL :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L iL
  let : (extensionSubgroup B EE.field EE.below).Normal := EE.normal
  let : (extensionSubgroup B EL.field EL.below).Normal := EL.normal
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  change
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (qL.abelianizationCongr
            (Group.Abelianization.of (QuotientGroup.mk sigma)))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            (towerEmbeddedAbstractExtension_field_le K E L iL)
            (Group.Abelianization.of (QuotientGroup.mk sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk sigma)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl
            (towerEmbeddedAbstractExtension_field_le K E L iL)
            (Group.Abelianization.of (QuotientGroup.mk sigma))))
  rw [normResidueNaturalityAbelianizedRestriction_of_mk]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk sigma)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (Group.Abelianization.of
            (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))))
  rw [abelianizationCongr_of]
  change
    AlgEquiv.restrictNormalHom E
        (qL (QuotientGroup.mk sigma)) =
      qE (QuotientGroup.mk (Subgroup.inclusion le_rfl sigma))
  exact towerRestrict_abstractQuotient_mk K E L iL sigma

/-- Before specializing the local class-formation structures, compatible
embeddings of an arbitrary finite abelian tower identify abstract
norm--residue restriction with the actual Galois restriction map. -/
theorem concreteNormResidueAutomorphism_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (iL : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (towerAbsoluteGalois K))
    (v : ValuationData D (towerAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (towerAbsoluteUnits K))
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (concreteNormResidueSymbolOfEmbedding
            K L iL D v hcf a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (concreteNormResidueSymbolOfEmbedding
          K E (towerLowerEmbedding K E L iL) D v hcf a) := by
  let B := towerAbstractBase K
  let BF := intrinsicFiniteAbstractBase K
  let EE :=
    finiteGaloisAbstractExtensionOfEmbedding K E
      (towerLowerEmbedding K E L iL)
  let EL := finiteGaloisAbstractExtensionOfEmbedding K L iL
  let qE :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
      K E (towerLowerEmbedding K E L iL)
  let qL :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L iL
  let xE :=
    towerEmbeddedBaseNormClass K E
      (towerLowerEmbedding K E L iL) a
  let xL := towerEmbeddedBaseNormClass K L iL a
  have hLE : EL.field.toSubgroup ≤ EE.field.toSubgroup :=
    towerEmbeddedAbstractExtension_field_le K E L iL
  let hEENormal : (extensionSubgroup B EE.field EE.below).Normal :=
    EE.normal
  let hELNormal : (extensionSubgroup B EL.field EL.below).Normal :=
    EL.normal
  let hEEFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below) :=
    EE.finite
  let hELFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below) :=
    EL.finite
  let hBBFinite : Finite
      (B.toSubgroup ⧸ extensionSubgroup B B le_rfl) := by
    have htop : extensionSubgroup B B le_rfl = ⊤ := by
      ext sigma
      constructor
      · intro _
        trivial
      · intro _
        exact sigma.2
    rw [htop]
    infer_instance
  let T : FiniteAbstractFieldExtension (towerAbsoluteGalois K) := {
    field := BF
    base := BF
    below := le_rfl
    finiteQuotient := hBBFinite }
  let : (extensionSubgroup T.base.field EE.field EE.below).Normal := by
    change (extensionSubgroup B EE.field EE.below).Normal
    exact hEENormal
  let : (extensionSubgroup T.field.field EL.field EL.below).Normal := by
    change (extensionSubgroup B EL.field EL.below).Normal
    exact hELNormal
  let : Finite
      (T.base.field.toSubgroup ⧸
        extensionSubgroup T.base.field EE.field EE.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EE.field EE.below)
    exact hEEFinite
  let : Finite
      (T.field.field.toSubgroup ⧸
        extensionSubgroup T.field.field EL.field EL.below) := by
    change Finite (B.toSubgroup ⧸ extensionSubgroup B EL.field EL.below)
    exact hELFinite
  have hnorm : finiteReciprocityNaturalityNormMap (towerAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL = xE := by
    dsimp only [xL, xE, towerEmbeddedBaseNormClass]
    rw [finiteReciprocityNaturalityNormMap_finiteNormClass,
      relativeNorm_self]
  have hraw := D.normResidueNaturality_norm_restriction
    (towerAbsoluteUnits K) v hcf
    T EE.field EL.field EE.below EL.below hLE
  have hrawa := DFunLike.congr_fun hraw xL
  change _ =
    D.normResidueSymbol (towerAbsoluteUnits K) v hcf BF EE
      (finiteReciprocityNaturalityNormMap (towerAbsoluteUnits K)
        B B EE.field EL.field EE.below EL.below le_rfl hLE xL) at hrawa
  rw [hnorm] at hrawa
  let zL :=
    D.normResidueSymbol (towerAbsoluteUnits K) v hcf BF EL xL
  let zE :=
    D.normResidueSymbol (towerAbsoluteUnits K) v hcf BF EE xE
  have hz : normResidueNaturalityAbelianizedRestriction
        B B EE.field EL.field EE.below EL.below le_rfl hLE
        (Additive.toMul zL) = Additive.toMul zE := by
    exact congrArg Additive.toMul hrawa
  rw [concreteNormResidueSymbolOfEmbedding_eq_abstract
      K L iL D v hcf a,
    concreteNormResidueSymbolOfEmbedding_eq_abstract
      K E (towerLowerEmbedding K E L iL) D v hcf a]
  change
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr (Additive.toMul zE))
  calc
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (qL.abelianizationCongr (Additive.toMul zL))) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr
          (normResidueNaturalityAbelianizedRestriction
            B B EE.field EL.field EE.below EL.below le_rfl hLE
            (Additive.toMul zL))) :=
      towerRestrict_abstractAbelianization
        K E L iL (Additive.toMul zL)
    _ = (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (qE.abelianizationCongr (Additive.toMul zE)) :=
      congrArg
        (fun w => (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
          (qE.abelianizationCongr w)) hz

/-- Pointwise restriction naturality for the canonical local Artin
automorphism in an arbitrary finite abelian tower. -/
theorem localArtinAutomorphism_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    (a : Kˣ) :
    AlgEquiv.restrictNormalHom E
        ((Group.Abelianization.equivOfComm (H := Gal(L / K))).symm
          (localArtinMonoidHom K L a)) =
      (Group.Abelianization.equivOfComm (H := Gal(E / K))).symm
        (localArtinMonoidHom K E a) := by
  let iL := AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L
  rw [localArtinMonoidHom_eq_of_embedding K L iL,
    localArtinMonoidHom_eq_of_embedding K E
      (towerLowerEmbedding K E L iL)]
  exact
    concreteNormResidueAutomorphism_restrict_tower
      K E L iL
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) a

/-- The actual finite abelian local Artin maps commute with the genuine
restriction homomorphism in every finite abelian tower `K ⊂ E ⊂ L`. -/
theorem abelianLocalArtinMonoidHom_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L] :
    (AlgEquiv.restrictNormalHom E).comp
        (abelianLocalArtinMonoidHom K L) =
      abelianLocalArtinMonoidHom K E := by
  apply MonoidHom.ext
  intro a
  exact localArtinAutomorphism_restrict_tower K E L a

/-- When `L` is regarded as an `M`-algebra through the inverse of a
`K`-algebra equivalence, restriction from `L` to `M` is conjugation by that
equivalence. -/
theorem restrictNormalHom_eq_autCongr
    (K L M : Type)
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [Normal K M]
    (e : L ≃ₐ[K] M) :
    letI : Algebra M L := e.symm.toRingHom.toAlgebra
    letI : IsScalarTower K M L :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (e.symm.commutes x).symm)
    (AlgEquiv.restrictNormalHom M :
        Gal(L / K) →* Gal(M / K)) =
      (AlgEquiv.autCongr e).toMonoidHom := by
  let : Algebra M L := e.symm.toRingHom.toAlgebra
  let : IsScalarTower K M L :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (e.symm.commutes x).symm)
  apply MonoidHom.ext
  intro sigma
  apply AlgEquiv.ext
  intro x
  apply e.symm.injective
  calc
    e.symm ((AlgEquiv.restrictNormalHom M sigma) x) =
        sigma (e.symm x) := by
      exact AlgEquiv.restrictNormal_commutes sigma M x
    _ = e.symm ((AlgEquiv.autCongr e sigma) x) := by
      simp [AlgEquiv.autCongr_apply]

/-- Finite local Artin maps are natural under a `K`-algebra equivalence of
finite abelian extensions.  The Galois groups are identified by conjugating
automorphisms with that equivalence. -/
theorem abelianLocalArtinMonoidHom_autCongr
    (K L M : Type)
    [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [FiniteDimensional K L] [FiniteDimensional K M]
    [IsAbelianGalois K L] [IsAbelianGalois K M]
    (e : L ≃ₐ[K] M) :
    (AlgEquiv.autCongr e).toMonoidHom.comp
        (abelianLocalArtinMonoidHom K L) =
      abelianLocalArtinMonoidHom K M := by
  let : Algebra M L := e.symm.toRingHom.toAlgebra
  let : IsScalarTower K M L :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (e.symm.commutes x).symm)
  rw [← restrictNormalHom_eq_autCongr K L M e]
  exact abelianLocalArtinMonoidHom_restrict_tower K M L

end LocalClassFieldTheory

namespace ClassFieldTheory

/-- Restriction of the canonical Artin map at the upper level is exactly the
canonical Artin map at the lower level of a finite abelian tower. -/
theorem finiteAbelianLocalArtinMap_restrict_tower
    (K E L : Type)
    [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [IsAbelianGalois K E] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (AlgEquiv.restrictNormalHom E).comp
        (LocalClassFieldTheory.abelianLocalArtinMap K L).toMonoidHom =
      (LocalClassFieldTheory.abelianLocalArtinMap K E).toMonoidHom := by
  rw [LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K L,
    LocalClassFieldTheory.abelianLocalArtinMap_toMonoidHom K E]
  exact LocalClassFieldTheory.abelianLocalArtinMonoidHom_restrict_tower K E L

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Conjugation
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
# Conjugation of finite-place Artin homomorphisms

This module identifies localized completions associated with conjugate extensions and proves conjugation invariance of the resulting finite-place Artin map.
-/

open scoped Classical IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The algebraic localizations belonging to conjugate extensions of a
finite place are identified by the induced equivalence of completions. -/
noncomputable def finitePlaceConjugateLocalizedCompletionAlgEquiv
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (g : L ≃ₐ[K] L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wc := absoluteValueExtensionConjugate vK w g
    let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
    letI : Algebra vK.Completion Ew :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    letI : Algebra vK.Completion Ewc :=
      finitePlaceLocalArtinLocalizedAlgebra v wc
    Ewc ≃ₐ[vK.Completion] Ew := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wc := absoluteValueExtensionConjugate vK w g
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  letI hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  letI : SMul K w.1.Completion := hwK.toSMul
  letI : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  letI hwcK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wc.1
  letI : SMul K wc.1.Completion := hwcK.toSMul
  letI : Algebra vK.Completion wc.1.Completion :=
    AbsoluteValue.completionAlgebra vK wc.1 wc.2
  let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
  let eCompletion : wc.1.Completion ≃ₐ[vK.Completion]
      w.1.Completion :=
    { LocalClassFieldTheory.conjugateExtensionCompletionRingEquiv
        vK w g with
      commutes' :=
        LocalClassFieldTheory.conjugateExtensionCompletionRingEquiv_algebraMap
          vK w g }
  let e : Ewc ≃ₐ[vK.Completion] Ew :=
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
        vK hvK wc).trans
      (eCompletion.trans
        (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
          vK hvK w).symm)
  exact e

omit [IsAbelianGalois K L] in
/-- The conjugate-localization equivalence carries the canonical
embedding of `L` to the conjugate of that embedding. -/
theorem finitePlaceConjugateLocalizedCompletionAlgEquiv_toAlgebraicLocalization
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (g : L ≃ₐ[K] L) (x : L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wc := absoluteValueExtensionConjugate vK w g
    let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
    letI : Algebra vK.Completion Ew :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    letI : Algebra vK.Completion Ewc :=
      finitePlaceLocalArtinLocalizedAlgebra v wc
    finitePlaceConjugateLocalizedCompletionAlgEquiv
        (K := K) (L := L) v w g
        (AbsoluteValue.toAlgebraicLocalization
          vK wc.1 wc.2 x) =
      AbsoluteValue.toAlgebraicLocalization
        vK w.1 w.2 (g x) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wc := absoluteValueExtensionConjugate vK w g
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hwK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let hwcK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wc.1
  let : SMul K wc.1.Completion := hwcK.toSMul
  let : Algebra vK.Completion wc.1.Completion :=
    AbsoluteValue.completionAlgebra vK wc.1 wc.2
  apply
    (AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vK hvK w).injective
  change
    LocalClassFieldTheory.conjugateExtensionCompletionRingEquiv
        vK w g
        (AbsoluteValue.toCompletion wc.1 x) =
      AbsoluteValue.toCompletion w.1 (g x)
  exact
    LocalClassFieldTheory.conjugateExtensionCompletionRingEquiv_toCompletion
      vK w g x

omit [IsAbelianGalois K L] in
/-- The inverse conjugate-localization equivalence carries the
canonical embedding back along the inverse global automorphism. -/
theorem
    finitePlaceConjugateLocalizedCompletionAlgEquiv_symm_toAlgebraicLocalization
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (g : L ≃ₐ[K] L) (x : L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wc := absoluteValueExtensionConjugate vK w g
    let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
    letI : Algebra vK.Completion Ew :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    letI : Algebra vK.Completion Ewc :=
      finitePlaceLocalArtinLocalizedAlgebra v wc
    (finitePlaceConjugateLocalizedCompletionAlgEquiv
        (K := K) (L := L) v w g).symm
        (AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 x) =
      AbsoluteValue.toAlgebraicLocalization
        vK wc.1 wc.2 (g.symm x) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wc := absoluteValueExtensionConjugate vK w g
  let hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hwK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let hwcK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wc.1
  let : SMul K wc.1.Completion := hwcK.toSMul
  let : Algebra vK.Completion wc.1.Completion :=
    AbsoluteValue.completionAlgebra vK wc.1 wc.2
  let e :=
    finitePlaceConjugateLocalizedCompletionAlgEquiv
      (K := K) (L := L) v w g
  apply e.injective
  rw [e.apply_symm_apply,
    finitePlaceConjugateLocalizedCompletionAlgEquiv_toAlgebraicLocalization,
    g.apply_symm_apply]

/-- Conjugation of a place intertwines the two localization
decomposition-group identifications on each local automorphism. -/
theorem finitePlaceDecompositionTransport_conjugate_apply
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (g : L ≃ₐ[K] L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wc := absoluteValueExtensionConjugate vK w g
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
    letI : Algebra vK.Completion Ew :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    letI : Algebra vK.Completion Ewc :=
      finitePlaceLocalArtinLocalizedAlgebra v wc
    let e :=
      finitePlaceConjugateLocalizedCompletionAlgEquiv
        (K := K) (L := L) v w g
    let eDw :
        absoluteValueDecompositionGroup K w.1 ≃*
          (Ew ≃ₐ[vK.Completion] Ew) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w
    let eDwc :
        absoluteValueDecompositionGroup K wc.1 ≃*
          (Ewc ≃ₐ[vK.Completion] Ewc) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK wc
    ∀ tauC : Ewc ≃ₐ[vK.Completion] Ewc,
      (absoluteValueDecompositionGroup K wc.1).subtype
          (eDwc.symm tauC) =
        (absoluteValueDecompositionGroup K w.1).subtype
          (eDw.symm (AlgEquiv.autCongr e tauC)) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wc := absoluteValueExtensionConjugate vK w g
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hwK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let hwcK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wc.1
  let : SMul K wc.1.Completion := hwcK.toSMul
  let : Algebra vK.Completion wc.1.Completion :=
    AbsoluteValue.completionAlgebra vK wc.1 wc.2
  let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
  let e :=
    finitePlaceConjugateLocalizedCompletionAlgEquiv
      (K := K) (L := L) v w g
  let eDw :
      absoluteValueDecompositionGroup K w.1 ≃*
        (Ew ≃ₐ[vK.Completion] Ew) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eDwc :
      absoluteValueDecompositionGroup K wc.1 ≃*
        (Ewc ≃ₐ[vK.Completion] Ewc) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK wc
  change
    ∀ tauC : Ewc ≃ₐ[vK.Completion] Ewc,
      (absoluteValueDecompositionGroup K wc.1).subtype
          (eDwc.symm tauC) =
        (absoluteValueDecompositionGroup K w.1).subtype
          (eDw.symm (AlgEquiv.autCongr e tauC))
  intro tauC
  let tau := AlgEquiv.autCongr e tauC
  let rhoC : absoluteValueDecompositionGroup K wc.1 :=
    eDwc.symm tauC
  let rho : absoluteValueDecompositionGroup K w.1 :=
    eDw.symm tau
  change (rhoC.1 : L ≃ₐ[K] L) =
    (rho.1 : L ≃ₐ[K] L)
  apply AlgEquiv.ext
  intro z
  apply
    (AbsoluteValue.toAlgebraicLocalization
      vK w.1 w.2).injective
  have hcomm :
      g ((rhoC.1 : L ≃ₐ[K] L) (g.symm z)) =
        (rhoC.1 : L ≃ₐ[K] L) z := by
    have hg :
        g * (rhoC.1 : L ≃ₐ[K] L) =
          (rhoC.1 : L ≃ₐ[K] L) * g :=
      (inferInstance :
        IsMulCommutative (L ≃ₐ[K] L)).is_comm.comm _ _
    calc
      g ((rhoC.1 : L ≃ₐ[K] L) (g.symm z)) =
          (g * (rhoC.1 : L ≃ₐ[K] L)) (g.symm z) := rfl
      _ = ((rhoC.1 : L ≃ₐ[K] L) * g) (g.symm z) :=
        DFunLike.congr_fun hg (g.symm z)
      _ = (rhoC.1 : L ≃ₐ[K] L) (g (g.symm z)) := rfl
      _ = (rhoC.1 : L ≃ₐ[K] L) z := by
        rw [g.apply_symm_apply]
  calc
    AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        ((rhoC.1 : L ≃ₐ[K] L) z) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        (g ((rhoC.1 : L ≃ₐ[K] L) (g.symm z))) := by
          rw [hcomm]
    _ = e
        (AbsoluteValue.toAlgebraicLocalization vK wc.1 wc.2
          ((rhoC.1 : L ≃ₐ[K] L) (g.symm z))) := by
          rw [
            finitePlaceConjugateLocalizedCompletionAlgEquiv_toAlgebraicLocalization]
    _ = e
        (eDwc rhoC
          (AbsoluteValue.toAlgebraicLocalization
            vK wc.1 wc.2 (g.symm z))) := by
          rw [localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
    _ = e
        (tauC
          (AbsoluteValue.toAlgebraicLocalization
            vK wc.1 wc.2 (g.symm z))) := by
          rw [eDwc.apply_symm_apply]
    _ = (AlgEquiv.autCongr e tauC)
        (AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 z) := by
          change
            e
                (tauC
                  (AbsoluteValue.toAlgebraicLocalization
                    vK wc.1 wc.2 (g.symm z))) =
              e
                (tauC
                  (e.symm
                    (AbsoluteValue.toAlgebraicLocalization
                      vK w.1 w.2 z)))
          rw [
            finitePlaceConjugateLocalizedCompletionAlgEquiv_symm_toAlgebraicLocalization]
    _ = tau
        (AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 z) := by
          rfl
    _ = eDw rho
        (AbsoluteValue.toAlgebraicLocalization
          vK w.1 w.2 z) := by
          rw [eDw.apply_symm_apply]
    _ = AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        ((rho.1 : L ≃ₐ[K] L) z) := by
          rw [localizationRamificationGroups_decompositionGroupEquiv_toLocalization]

/-- Conjugation of a place intertwines the two localization
decomposition-group identifications after inclusion in the global
Galois group. -/
theorem finitePlaceDecompositionTransport_conjugate
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (g : L ≃ₐ[K] L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wc := absoluteValueExtensionConjugate vK w g
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
    letI : Algebra vK.Completion Ew :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    letI : Algebra vK.Completion Ewc :=
      finitePlaceLocalArtinLocalizedAlgebra v wc
    let e :=
      finitePlaceConjugateLocalizedCompletionAlgEquiv
        (K := K) (L := L) v w g
    let eDw :
        absoluteValueDecompositionGroup K w.1 ≃*
          (Ew ≃ₐ[vK.Completion] Ew) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK w
    let eDwc :
        absoluteValueDecompositionGroup K wc.1 ≃*
          (Ewc ≃ₐ[vK.Completion] Ewc) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK wc
    (absoluteValueDecompositionGroup K wc.1).subtype.comp
        eDwc.symm.toMonoidHom =
      ((absoluteValueDecompositionGroup K w.1).subtype.comp
          eDw.symm.toMonoidHom).comp
        (AlgEquiv.autCongr e).toMonoidHom := by
  apply MonoidHom.ext
  intro tauC
  exact
    finitePlaceDecompositionTransport_conjugate_apply
      (K := K) (L := L) v w g tauC

/-- Local Artin maps are natural under the localized-completion
equivalence induced by conjugating a finite-place extension. -/
theorem finitePlaceLocalArtinMonoidHom_conjugate
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (g : L ≃ₐ[K] L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wc := absoluteValueExtensionConjugate vK w g
    let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
    let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
    letI : Algebra vK.Completion Ew :=
      finitePlaceLocalArtinLocalizedAlgebra v w
    letI : Algebra vK.Completion Ewc :=
      finitePlaceLocalArtinLocalizedAlgebra v wc
    let e :=
      finitePlaceConjugateLocalizedCompletionAlgEquiv
        (K := K) (L := L) v w g
    (AlgEquiv.autCongr e).toMonoidHom.comp
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v wc) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := L) v w := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wc := absoluteValueExtensionConjugate vK w g
  let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
  let : Algebra vK.Completion Ew :=
    finitePlaceLocalArtinLocalizedAlgebra v w
  let : Algebra vK.Completion Ewc :=
    finitePlaceLocalArtinLocalizedAlgebra v wc
  let : FiniteDimensional vK.Completion Ew :=
    finitePlaceLocalArtinFiniteDimensional v w
  let : FiniteDimensional vK.Completion Ewc :=
    finitePlaceLocalArtinFiniteDimensional v wc
  let : IsAbelianGalois vK.Completion Ew :=
    finitePlaceLocalArtinIsAbelianGalois v w
      (inferInstance : FiniteDimensional K L)
  let : IsAbelianGalois vK.Completion Ewc :=
    finitePlaceLocalArtinIsAbelianGalois v wc
      (inferInstance : FiniteDimensional K L)
  let : ValuativeRel vK.Completion :=
    finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField vK.Completion :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let e :=
    finitePlaceConjugateLocalizedCompletionAlgEquiv
      (K := K) (L := L) v w g
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  change
    (AlgEquiv.autCongr e).toMonoidHom.comp
        ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
          vK.Completion Ewc).comp eK.symm.toMonoidHom) =
      (LocalClassFieldTheory.abelianLocalArtinMonoidHom
        vK.Completion Ew).comp eK.symm.toMonoidHom
  exact
    congrArg (fun f => f.comp eK.symm.toMonoidHom)
      (LocalClassFieldTheory.abelianLocalArtinMonoidHom_autCongr
        vK.Completion Ewc Ew e)

/-- Conjugating the chosen extension of a finite place does not change
its Artin homomorphism when the global extension is abelian. -/
theorem finitePlaceArtinMonoidHomOfExtension_conjugate
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (g : L ≃ₐ[K] L) :
    finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v
        (absoluteValueExtensionConjugate
          (NumberField.HeightOneSpectrum.adicAbv K v) w g) =
      finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wc := absoluteValueExtensionConjugate vK w g
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let hwK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) w.1
  let : SMul K w.1.Completion := hwK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let hwcK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wc.1
  let : SMul K wc.1.Completion := hwcK.toSMul
  let : Algebra vK.Completion wc.1.Completion :=
    AbsoluteValue.completionAlgebra vK wc.1 wc.2
  let Ew := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK w
  let Ewc := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wc
  let e :=
    finitePlaceConjugateLocalizedCompletionAlgEquiv
      (K := K) (L := L) v w g
  let eDw :
      absoluteValueDecompositionGroup K w.1 ≃*
        (Ew ≃ₐ[vK.Completion] Ew) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK w
  let eDwc :
      absoluteValueDecompositionGroup K wc.1 ≃*
        (Ewc ≃ₐ[vK.Completion] Ewc) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK wc
  have htransport :=
    finitePlaceDecompositionTransport_conjugate
      (K := K) (L := L) v w g
  have hlocal :=
    finitePlaceLocalArtinMonoidHom_conjugate
      (K := K) (L := L) v w g
  change
    ((absoluteValueDecompositionGroup K wc.1).subtype.comp
        eDwc.symm.toMonoidHom).comp
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v wc) =
      ((absoluteValueDecompositionGroup K w.1).subtype.comp
        eDw.symm.toMonoidHom).comp
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v w)
  calc
    _ =
        (((absoluteValueDecompositionGroup K w.1).subtype.comp
            eDw.symm.toMonoidHom).comp
          (AlgEquiv.autCongr e).toMonoidHom).comp
            (finitePlaceLocalArtinMonoidHom
              (K := K) (L := L) v wc) :=
      congrArg
        (fun f => f.comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wc))
        htransport
    _ =
        ((absoluteValueDecompositionGroup K w.1).subtype.comp
          eDw.symm.toMonoidHom).comp
            ((AlgEquiv.autCongr e).toMonoidHom.comp
              (finitePlaceLocalArtinMonoidHom
                (K := K) (L := L) v wc)) := by
      rfl
    _ = _ := by rw [hlocal]

/-- The finite-place Artin homomorphism is independent of the chosen
extension of the base place in an abelian extension. -/
theorem finitePlaceArtinMonoidHomOfExtension_eq
    (v : HeightOneSpectrum (𝓞 K))
    (w w' : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w =
      finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w' := by
  let : NumberField L := NumberField.of_module_finite K L
  let W :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let W' :=
    finitePlaceExtensionCentre
      (K := K) (L := L) v w'
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let : W.asIdeal.LiesOver v.asIdeal :=
    ⟨(finitePlaceExtensionCentreIdeal_under
      (K := K) (L := L) v w).symm⟩
  let : W'.asIdeal.LiesOver v.asIdeal :=
    ⟨(finitePlaceExtensionCentreIdeal_under
      (K := K) (L := L) v w').symm⟩
  obtain ⟨g, hg⟩ :=
    HilbertRamification.Dedekind.exists_smul_eq_of_isGaloisGroup
      v.asIdeal W.asIdeal W'.asIdeal (L ≃ₐ[K] L)
  have hplace :
      finitePlaceEquiv K L g W = W' := by
    apply HeightOneSpectrum.ext
    rw [finitePlaceEquiv_asIdeal]
    exact hg
  have hconjugate :
      absoluteValueExtensionConjugate
          (NumberField.HeightOneSpectrum.adicAbv K v)
          w g⁻¹ =
        w' := by
    apply
      finitePlaceExtensionCentre_injective
        (K := K) (L := L) v
    rw [finitePlaceExtensionCentre_conjugate]
    simpa only [inv_inv, W, W'] using hplace
  rw [← hconjugate]
  exact
    (finitePlaceArtinMonoidHomOfExtension_conjugate
      (K := K) (L := L) v w g⁻¹).symm

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.TowerRestriction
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
# Restriction in a finite-place Artin tower

This module restricts finite-place extensions through an intermediate field and proves restriction naturality for the corresponding global Artin homomorphisms.
-/

open scoped Classical IsMulCommutative NNReal NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- Restrict an extension of a finite place through an intermediate
field in a scalar tower. -/
def restrictFinitePlaceExtension
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) E where
  val :=
    w.1.comp (f := algebraMap E L)
      (algebraMap E L).injective
  property x := by
    change
      w.1 (algebraMap E L (algebraMap K E x)) =
        NumberField.HeightOneSpectrum.adicAbv K v x
    rw [← IsScalarTower.algebraMap_apply K E L]
    exact w.2 x

omit [NumberField K] [FiniteDimensional K L]
    [IsAbelianGalois K L] in
/-- Completion maps compose along a scalar tower when the three
absolute values extend one another. -/
theorem absoluteValueCompletionMap_comp_of_isScalarTower
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    (vK : AbsoluteValue K ℝ)
    (vE : AbsoluteValue E ℝ)
    (vL : AbsoluteValue L ℝ)
    (hKE : AbsoluteValue.Extends vK vE)
    (hEL : AbsoluteValue.Extends vE vL)
    (hKL : AbsoluteValue.Extends vK vL) :
    (AbsoluteValue.completionMap vE vL hEL).comp
        (AbsoluteValue.completionMap vK vE hKE) =
      AbsoluteValue.completionMap vK vL hKL := by
  ext x
  refine AbsoluteValue.Completion.induction_on x ?_ ?_
  · exact isClosed_eq
      ((AbsoluteValue.completionMap_isometry
          vE vL hEL).continuous.comp
        (AbsoluteValue.completionMap_isometry
          vK vE hKE).continuous)
      (AbsoluteValue.completionMap_isometry
        vK vL hKL).continuous
  · intro a
    have ha : (a : vK.Completion) =
        algebraMap K vK.Completion
          (WithAbs.equiv vK a) := by
      rw [← AbsoluteValue.toCompletion_eq_algebraMap, AbsoluteValue.toCompletion_apply,
        RingEquiv.symm_apply_apply]
    rw [ha]
    change
      AbsoluteValue.completionMap vE vL hEL
          (AbsoluteValue.completionMap vK vE hKE
            (algebraMap K vK.Completion
              (WithAbs.equiv vK a))) =
        AbsoluteValue.completionMap vK vL hKL
          (algebraMap K vK.Completion
            (WithAbs.equiv vK a))
    rw [AbsoluteValue.completionMap_coe,
      AbsoluteValue.toCompletion_eq_algebraMap,
      AbsoluteValue.completionMap_coe,
      AbsoluteValue.completionMap_coe,
      IsScalarTower.algebraMap_apply K E L]

/-- The completion map in a number-field tower restricts to the
corresponding algebraic localizations. -/
noncomputable def finitePlaceRestrictedLocalizedCompletionAlgHom
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    letI : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    letI : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    EL →ₐ[vK.Completion] LL := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  letI hEK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wE.1
  letI : SMul K wE.1.Completion := hEK.toSMul
  letI : Algebra vK.Completion wE.1.Completion :=
    AbsoluteValue.completionAlgebra vK wE.1 wE.2
  letI hLK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wL.1
  letI : SMul K wL.1.Completion := hLK.toSMul
  letI : Algebra vK.Completion wL.1.Completion :=
    AbsoluteValue.completionAlgebra vK wL.1 wL.2
  let hwEL : AbsoluteValue.Extends wE.1 wL.1 := by
    intro x
    rfl
  letI : Algebra wE.1.Completion wL.1.Completion :=
    AbsoluteValue.completionAlgebra wE.1 wL.1 hwEL
  have hcompletion :
      (AbsoluteValue.completionMap wE.1 wL.1 hwEL).comp
          (AbsoluteValue.completionMap vK wE.1 wE.2) =
        AbsoluteValue.completionMap vK wL.1 wL.2 :=
    absoluteValueCompletionMap_comp_of_isScalarTower
      (K := K) (L := L) (E := E)
      vK wE.1 wL.1 wE.2 hwEL wL.2
  let completionAlgHom :
      wE.1.Completion →ₐ[vK.Completion]
        wL.1.Completion :=
    { __ := AbsoluteValue.completionMap wE.1 wL.1 hwEL
      commutes' := fun x => by
        change
          AbsoluteValue.completionMap wE.1 wL.1 hwEL
              (AbsoluteValue.completionMap
                vK wE.1 wE.2 x) =
            AbsoluteValue.completionMap
              vK wL.1 wL.2 x
        exact DFunLike.congr_fun hcompletion x }
  let EL :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
  let LL :=
    AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  let eE :
      EL ≃ₐ[vK.Completion] wE.1.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vK hvK wE
  let eL :
      LL ≃ₐ[vK.Completion] wL.1.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vK hvK wL
  let localizationAlgHom :
      EL →ₐ[vK.Completion] LL :=
    eL.symm.toAlgHom.comp
      (completionAlgHom.comp eE.toAlgHom)
  exact localizationAlgHom

omit [IsAbelianGalois K L] in
/-- The restricted-localization map agrees with the original
number-field embedding on the intermediate field. -/
theorem finitePlaceRestrictedLocalizedCompletionAlgHom_toAlgebraicLocalization
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L)
    (x : E) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    letI : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    letI : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    finitePlaceRestrictedLocalizedCompletionAlgHom
        (K := K) (L := L) (E := E) v wL
        (AbsoluteValue.toAlgebraicLocalization
          vK wE.1 wE.2 x) =
      AbsoluteValue.toAlgebraicLocalization
        vK wL.1 wL.2 (algebraMap E L x) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  let hEK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wE.1
  let : SMul K wE.1.Completion := hEK.toSMul
  let : Algebra vK.Completion wE.1.Completion :=
    AbsoluteValue.completionAlgebra vK wE.1 wE.2
  let hLK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wL.1
  let : SMul K wL.1.Completion := hLK.toSMul
  let : Algebra vK.Completion wL.1.Completion :=
    AbsoluteValue.completionAlgebra vK wL.1 wL.2
  let hwEL : AbsoluteValue.Extends wE.1 wL.1 := by
    intro z
    rfl
  let : Algebra wE.1.Completion wL.1.Completion :=
    AbsoluteValue.completionAlgebra wE.1 wL.1 hwEL
  let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  let eL :
      LL ≃ₐ[vK.Completion] wL.1.Completion :=
    AlgebraicNumberTheory.Valuations.localizedCompletionEquivCompletion
      vK hvK wL
  apply eL.injective
  change
    AbsoluteValue.completionMap wE.1 wL.1 hwEL
        (AbsoluteValue.toCompletion wE.1 x) =
      AbsoluteValue.toCompletion wL.1
        (algebraMap E L x)
  rw [AbsoluteValue.toCompletion_eq_algebraMap,
    AbsoluteValue.completionMap_coe]

omit [NumberField K] [FiniteDimensional K L] in
/-- A compatible embedding of algebraic localizations carries
restriction of decomposition-group elements to restriction of the
corresponding local automorphisms. -/
theorem decompositionGroupEquivAlgebraicLocalizationAut_restrict_of_commutes
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (wE : AbsoluteValueExtension vK E)
    (wL : AbsoluteValueExtension vK L) :
    letI hEK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) wE.1
    letI : SMul K wE.1.Completion := hEK.toSMul
    letI : Algebra vK.Completion wE.1.Completion :=
      AbsoluteValue.completionAlgebra vK wE.1 wE.2
    letI hLK :=
      AbsoluteValue.extensionCompletionAlgebra
        (K := K) wL.1
    letI : SMul K wL.1.Completion := hLK.toSMul
    letI : Algebra vK.Completion wL.1.Completion :=
      AbsoluteValue.completionAlgebra vK wL.1 wL.2
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    ∀ (localizationEmbedding : EL →ₐ[vK.Completion] LL),
      letI hELL : Algebra EL LL :=
        localizationEmbedding.toRingHom.toAlgebra
      letI : SMul EL LL := hELL.toSMul
      letI : IsScalarTower vK.Completion EL LL :=
        IsScalarTower.of_algebraMap_eq' (by
          apply RingHom.ext
          intro x
          exact (localizationEmbedding.commutes x).symm)
      letI : FiniteDimensional vK.Completion EL :=
        AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
          vK hvK wE
      letI : IsAbelianGalois vK.Completion EL :=
        LocalClassFieldTheory.localizedCompletion_isAbelianGalois
          vK hvK wE
      let eDE :
          absoluteValueDecompositionGroup K wE.1 ≃*
            (EL ≃ₐ[vK.Completion] EL) :=
        decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK wE
      let eDL :
          absoluteValueDecompositionGroup K wL.1 ≃*
            (LL ≃ₐ[vK.Completion] LL) :=
        decompositionGroupEquivAlgebraicLocalizationAut
          vK hvK wL
      (∀ z : E,
        localizationEmbedding
            (AbsoluteValue.toAlgebraicLocalization
              vK wE.1 wE.2 z) =
          AbsoluteValue.toAlgebraicLocalization
            vK wL.1 wL.2 (algebraMap E L z)) →
        ∀ tauL : LL ≃ₐ[vK.Completion] LL,
          AlgEquiv.restrictNormalHom E
              ((eDL.symm tauL).1 : L ≃ₐ[K] L) =
            ((eDE.symm
              (AlgEquiv.restrictNormalHom EL tauL)).1 :
                E ≃ₐ[K] E) := by
  let hEK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wE.1
  let : SMul K wE.1.Completion := hEK.toSMul
  let : Algebra vK.Completion wE.1.Completion :=
    AbsoluteValue.completionAlgebra vK wE.1 wE.2
  let hLK :=
    AbsoluteValue.extensionCompletionAlgebra
      (K := K) wL.1
  let : SMul K wL.1.Completion := hLK.toSMul
  let : Algebra vK.Completion wL.1.Completion :=
    AbsoluteValue.completionAlgebra vK wL.1 wL.2
  let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
  let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  change
    ∀ localizationEmbedding : EL →ₐ[vK.Completion] LL, _
  intro localizationEmbedding
  let hELL : Algebra EL LL :=
    localizationEmbedding.toRingHom.toAlgebra
  let : SMul EL LL := hELL.toSMul
  let : IsScalarTower vK.Completion EL LL :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (localizationEmbedding.commutes x).symm)
  let : FiniteDimensional vK.Completion EL :=
    AlgebraicNumberTheory.Valuations.localizedCompletionModuleFinite
      vK hvK wE
  let : IsAbelianGalois vK.Completion EL :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK hvK wE
  let eDE :
      absoluteValueDecompositionGroup K wE.1 ≃*
        (EL ≃ₐ[vK.Completion] EL) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK wE
  let eDL :
      absoluteValueDecompositionGroup K wL.1 ≃*
        (LL ≃ₐ[vK.Completion] LL) :=
    decompositionGroupEquivAlgebraicLocalizationAut
      vK hvK wL
  change
    (∀ z : E,
      localizationEmbedding
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.1 wE.2 z) =
        AbsoluteValue.toAlgebraicLocalization
          vK wL.1 wL.2 (algebraMap E L z)) →
      ∀ tauL : LL ≃ₐ[vK.Completion] LL, _
  intro hlocalization tauL
  let rhoL : absoluteValueDecompositionGroup K wL.1 :=
    eDL.symm tauL
  let tauE := AlgEquiv.restrictNormalHom EL tauL
  let rhoE : absoluteValueDecompositionGroup K wE.1 :=
    eDE.symm tauE
  change
    AlgEquiv.restrictNormalHom E
        (rhoL.1 : L ≃ₐ[K] L) =
      (rhoE.1 : E ≃ₐ[K] E)
  apply AlgEquiv.ext
  intro z
  apply (algebraMap E L).injective
  apply
    (AbsoluteValue.toAlgebraicLocalization
      vK wL.1 wL.2).injective
  let u : EL :=
    AbsoluteValue.toAlgebraicLocalization
      vK wE.1 wE.2 z
  have hcommutes :
      tauL (localizationEmbedding u) =
        localizationEmbedding
          ((AlgEquiv.restrictNormalHom EL tauL) u) := by
    change
      tauL (algebraMap EL LL u) =
        algebraMap EL LL
          ((AlgEquiv.restrictNormalHom EL tauL) u)
    exact
      (AlgEquiv.restrictNormal_commutes
        tauL EL u).symm
  calc
    AbsoluteValue.toAlgebraicLocalization vK wL.1 wL.2
        (algebraMap E L
          ((AlgEquiv.restrictNormalHom E
            (rhoL.1 : L ≃ₐ[K] L)) z)) =
      AbsoluteValue.toAlgebraicLocalization vK wL.1 wL.2
        ((rhoL.1 : L ≃ₐ[K] L)
          (algebraMap E L z)) := by
            exact congrArg
              (AbsoluteValue.toAlgebraicLocalization
                vK wL.1 wL.2)
              (AlgEquiv.restrictNormal_commutes
                (rhoL.1 : L ≃ₐ[K] L) E z)
    _ = eDL rhoL
        (AbsoluteValue.toAlgebraicLocalization
          vK wL.1 wL.2 (algebraMap E L z)) := by
            rw [localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
    _ = tauL
        (AbsoluteValue.toAlgebraicLocalization
          vK wL.1 wL.2 (algebraMap E L z)) := by
            rw [eDL.apply_symm_apply]
    _ = tauL
        (localizationEmbedding
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.1 wE.2 z)) := by
            rw [hlocalization]
    _ = localizationEmbedding
        ((AlgEquiv.restrictNormalHom EL tauL)
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.1 wE.2 z)) := by
            exact hcommutes
    _ = localizationEmbedding
        (tauE
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.1 wE.2 z)) := by
            rfl
    _ = localizationEmbedding
        (eDE rhoE
          (AbsoluteValue.toAlgebraicLocalization
            vK wE.1 wE.2 z)) := by
            rw [eDE.apply_symm_apply]
    _ = localizationEmbedding
        (AbsoluteValue.toAlgebraicLocalization vK wE.1 wE.2
          ((rhoE.1 : E ≃ₐ[K] E) z)) := by
            rw [localizationRamificationGroups_decompositionGroupEquiv_toLocalization]
    _ = AbsoluteValue.toAlgebraicLocalization vK wL.1 wL.2
        (algebraMap E L
          ((rhoE.1 : E ≃ₐ[K] E) z)) := by
            rw [hlocalization]

 noncomputable def finitePlaceLocalRestrictionMonoidHom
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    letI : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    letI : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    (LL ≃ₐ[vK.Completion] LL) →*
      (EL ≃ₐ[vK.Completion] EL) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
  let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  letI : Algebra vK.Completion EL :=
    finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
  letI : Algebra vK.Completion LL :=
    finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
  let localizationAlgHom :=
    finitePlaceRestrictedLocalizedCompletionAlgHom
      (K := K) (L := L) (E := E) v wL
  letI hELL : Algebra EL LL :=
    localizationAlgHom.toRingHom.toAlgebra
  letI : SMul EL LL := hELL.toSMul
  letI : IsScalarTower vK.Completion EL LL :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (localizationAlgHom.commutes x).symm)
  letI : FiniteDimensional vK.Completion EL :=
    finitePlaceLocalArtinFiniteDimensional (K := K) (L := E) v wE
  letI : IsAbelianGalois vK.Completion EL :=
    finitePlaceLocalArtinIsAbelianGalois (K := K) (L := E) v wE
      (inferInstance : FiniteDimensional K E)
  letI hGaloisEL : IsGalois vK.Completion EL :=
    (inferInstance :
      IsAbelianGalois vK.Completion EL).toIsGalois
  letI : Normal vK.Completion EL :=
    hGaloisEL.to_normal
  exact AlgEquiv.restrictNormalHom EL

/-- Restriction of global decomposition-group elements agrees with
restriction of the corresponding automorphisms of algebraic
localizations, pointwise on local automorphisms. -/
theorem finitePlaceDecompositionTransport_restrict_tower_apply
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    letI : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    letI : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    let localizationAlgHom :=
      finitePlaceRestrictedLocalizedCompletionAlgHom
        (K := K) (L := L) (E := E) v wL
    letI hELL : Algebra EL LL :=
      localizationAlgHom.toRingHom.toAlgebra
    letI : SMul EL LL := hELL.toSMul
    letI : IsScalarTower vK.Completion EL LL :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (localizationAlgHom.commutes x).symm)
    letI : FiniteDimensional vK.Completion EL :=
      finitePlaceLocalArtinFiniteDimensional (K := K) (L := E) v wE
    letI : IsAbelianGalois vK.Completion EL :=
      finitePlaceLocalArtinIsAbelianGalois (K := K) (L := E) v wE
        (inferInstance : FiniteDimensional K E)
    let eDE :
        absoluteValueDecompositionGroup K wE.1 ≃*
          (EL ≃ₐ[vK.Completion] EL) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK wE
    let eDL :
        absoluteValueDecompositionGroup K wL.1 ≃*
          (LL ≃ₐ[vK.Completion] LL) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK wL
    ∀ tauL : LL ≃ₐ[vK.Completion] LL,
      AlgEquiv.restrictNormalHom E
          ((eDL.symm tauL).1 : L ≃ₐ[K] L) =
        ((eDE.symm
          (AlgEquiv.restrictNormalHom EL tauL)).1 : E ≃ₐ[K] E) := by
  exact
    decompositionGroupEquivAlgebraicLocalizationAut_restrict_of_commutes
      (K := K) (L := L) (E := E)
      (NumberField.HeightOneSpectrum.adicAbv K v)
      (RayClass.adicAbv_isNontrivial v)
      (restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL)
      wL
      (finitePlaceRestrictedLocalizedCompletionAlgHom
        (K := K) (L := L) (E := E) v wL)
      (fun z =>
        finitePlaceRestrictedLocalizedCompletionAlgHom_toAlgebraicLocalization
          (K := K) (L := L) (E := E) v wL z)

/-- Restriction of global decomposition-group elements agrees with
restriction of the corresponding automorphisms of algebraic
localizations. -/
theorem finitePlaceDecompositionTransport_restrict_tower
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    let vK := NumberField.HeightOneSpectrum.adicAbv K v
    let hvK : vK.IsNontrivial :=
      RayClass.adicAbv_isNontrivial v
    let wE :=
      restrictFinitePlaceExtension
        (K := K) (L := L) (E := E) v wL
    let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
    let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
    letI : Algebra vK.Completion EL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
    letI : Algebra vK.Completion LL :=
      finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
    let localizationAlgHom :=
      finitePlaceRestrictedLocalizedCompletionAlgHom
        (K := K) (L := L) (E := E) v wL
    letI hELL : Algebra EL LL :=
      localizationAlgHom.toRingHom.toAlgebra
    letI : SMul EL LL := hELL.toSMul
    letI : IsScalarTower vK.Completion EL LL :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        intro x
        exact (localizationAlgHom.commutes x).symm)
    letI : FiniteDimensional vK.Completion EL :=
      finitePlaceLocalArtinFiniteDimensional (K := K) (L := E) v wE
    letI : IsAbelianGalois vK.Completion EL :=
      finitePlaceLocalArtinIsAbelianGalois (K := K) (L := E) v wE
        (inferInstance : FiniteDimensional K E)
    let eDE :
        absoluteValueDecompositionGroup K wE.1 ≃*
          (EL ≃ₐ[vK.Completion] EL) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK wE
    let eDL :
        absoluteValueDecompositionGroup K wL.1 ≃*
          (LL ≃ₐ[vK.Completion] LL) :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK hvK wL
    (AlgEquiv.restrictNormalHom E).comp
        ((absoluteValueDecompositionGroup K wL.1).subtype.comp
          eDL.symm.toMonoidHom) =
      ((absoluteValueDecompositionGroup K wE.1).subtype.comp
          eDE.symm.toMonoidHom).comp
        (AlgEquiv.restrictNormalHom EL) := by
  apply MonoidHom.ext
  intro tauL
  exact
    finitePlaceDecompositionTransport_restrict_tower_apply
      (K := K) (L := L) (E := E) v wL tauL

/-- Local Artin maps on localized completions commute with restriction
through an abelian intermediate field. -/
theorem finitePlaceLocalArtinMonoidHom_restrict_tower
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    (finitePlaceLocalRestrictionMonoidHom
        (K := K) (L := L) (E := E) v wL).comp
        (finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v wL) =
      finitePlaceLocalArtinMonoidHom
        (K := K) (L := E) v
        (restrictFinitePlaceExtension
          (K := K) (L := L) (E := E) v wL) := by
  let vK := NumberField.HeightOneSpectrum.adicAbv K v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  let EL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wE
  let LL := AlgebraicNumberTheory.Valuations.LocalizedCompletion vK wL
  let : Algebra vK.Completion EL :=
    finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := E) v wE
  let : Algebra vK.Completion LL :=
    finitePlaceLocalArtinLocalizedAlgebra (K := K) (L := L) v wL
  let localizationAlgHom :=
    finitePlaceRestrictedLocalizedCompletionAlgHom
      (K := K) (L := L) (E := E) v wL
  let hELL : Algebra EL LL :=
    localizationAlgHom.toRingHom.toAlgebra
  let : SMul EL LL := hELL.toSMul
  let : IsScalarTower vK.Completion EL LL :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (localizationAlgHom.commutes x).symm)
  let : FiniteDimensional vK.Completion EL :=
    finitePlaceLocalArtinFiniteDimensional (K := K) (L := E) v wE
  let : IsAbelianGalois vK.Completion EL :=
    finitePlaceLocalArtinIsAbelianGalois (K := K) (L := E) v wE
      (inferInstance : FiniteDimensional K E)
  let hGaloisEL : IsGalois vK.Completion EL :=
    (inferInstance :
      IsAbelianGalois vK.Completion EL).toIsGalois
  let : Normal vK.Completion EL :=
    hGaloisEL.to_normal
  let : FiniteDimensional vK.Completion LL :=
    finitePlaceLocalArtinFiniteDimensional (K := K) (L := L) v wL
  let : IsAbelianGalois vK.Completion LL :=
    finitePlaceLocalArtinIsAbelianGalois (K := K) (L := L) v wL
      (inferInstance : FiniteDimensional K L)
  let : ValuativeRel vK.Completion :=
    finitePlaceLocalArtinCompletionValuativeRel v
  let : IsNonarchimedeanLocalField vK.Completion :=
    finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v
  let eK :
      vK.Completionˣ ≃* (v.adicCompletion K)ˣ :=
    finitePlaceCompletionUnitsContinuousMulEquiv v
  change
    (AlgEquiv.restrictNormalHom EL).comp
        ((LocalClassFieldTheory.abelianLocalArtinMonoidHom
          vK.Completion LL).comp eK.symm.toMonoidHom) =
      (LocalClassFieldTheory.abelianLocalArtinMonoidHom
        vK.Completion EL).comp eK.symm.toMonoidHom
  apply MonoidHom.ext
  intro x
  exact
    DFunLike.congr_fun
      (LocalClassFieldTheory.abelianLocalArtinMonoidHom_restrict_tower
        vK.Completion EL LL)
      (eK.symm x)


/-- Finite-place Artin homomorphisms attached to specified place
extensions commute with restriction through an abelian tower. -/
theorem finitePlaceArtinMonoidHomOfExtension_restrict_tower
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K))
    (wL : AbsoluteValueExtension
      (NumberField.HeightOneSpectrum.adicAbv K v) L) :
    (AlgEquiv.restrictNormalHom E).comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v wL) =
      finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := E) v
        (restrictFinitePlaceExtension
          (K := K) (L := L) (E := E) v wL) := by
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  calc
    (AlgEquiv.restrictNormalHom E).comp
        (finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := L) v wL) =
      (AlgEquiv.restrictNormalHom E).comp
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := L) v wL).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL)) :=
      congrArg
        (fun f => (AlgEquiv.restrictNormalHom E).comp f)
        (finitePlaceArtinMonoidHomOfExtension_factor
          (K := K) (L := L) v wL)
    _ =
        ((AlgEquiv.restrictNormalHom E).comp
          (finitePlaceLocalToGlobalMonoidHom
            (K := K) (L := L) v wL)).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL) := by
      rfl
    _ =
        ((finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp
          (finitePlaceLocalRestrictionMonoidHom
            (K := K) (L := L) (E := E) v wL)).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL) :=
      congrArg
        (fun f => f.comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := L) v wL))
        (finitePlaceDecompositionTransport_restrict_tower
          (K := K) (L := L) (E := E) v wL)
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp
          ((finitePlaceLocalRestrictionMonoidHom
            (K := K) (L := L) (E := E) v wL).comp
            (finitePlaceLocalArtinMonoidHom
              (K := K) (L := L) v wL)) := by
      rfl
    _ =
        (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp
          (finitePlaceLocalArtinMonoidHom
            (K := K) (L := E) v wE) :=
      congrArg
        (fun f => (finitePlaceLocalToGlobalMonoidHom
          (K := K) (L := E) v wE).comp f)
        (finitePlaceLocalArtinMonoidHom_restrict_tower
          (K := K) (L := L) (E := E) v wL)
    _ =
        finitePlaceArtinMonoidHomOfExtension
          (K := K) (L := E) v wE :=
      (finitePlaceArtinMonoidHomOfExtension_factor
        (K := K) (L := E) v wE).symm

/-- Finite local factors commute with restriction in an abelian
number-field tower. -/
theorem chosenFinitePlaceArtinMonoidHom_restrict_tower
    {E : Type}
    [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L]
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K)) :
    (AlgEquiv.restrictNormalHom E).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := E) v := by
  let wL :=
    chosenFinitePlaceExtension
      (L := L) v
  let wE :=
    restrictFinitePlaceExtension
      (K := K) (L := L) (E := E) v wL
  calc
    (AlgEquiv.restrictNormalHom E).comp
        (chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v) =
      finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := E) v wE :=
      finitePlaceArtinMonoidHomOfExtension_restrict_tower
        (K := K) (L := L) (E := E) v wL
    _ = chosenFinitePlaceArtinMonoidHom
        (K := K) (L := E) v :=
      finitePlaceArtinMonoidHomOfExtension_eq
        (K := K) (L := E) v wE
        (chosenFinitePlaceExtension
          (L := E) v)

end Reciprocity
end GlobalClassFieldTheory

end

end
