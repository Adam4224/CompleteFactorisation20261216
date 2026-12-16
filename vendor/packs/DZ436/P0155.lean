-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0048
public import DZ436.P0070
public import DZ436.P0001
public import DZ436.P0150
public import DZ436.P0153
public import DZ436.P0146
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.Group.Quotient
public import DZ436.P0002
public import DZ436.P0004
public import DZ436.P0104
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Padics.ProperSpace
public import DZ436.P0008
public import DZ436.P0005
public import DZ436.P0035
public import DZ436.P0151

@[expose] public section

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.MaximalUnramifiedReciprocity
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Abstract reciprocity, maximal-unramified reciprocity

The maximal-unramified norm-residue symbol is realized by the
valuation--Frobenius map whose restriction to every finite unramified
extension is the inverse of the unramified norm-quotient equivalence.  This file first proves that
finite compatibility and then records the two formulas.
-/

noncomputable section

namespace ClassFormation

open ClassFormation CyclicCohomology KummerTheory

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

namespace ValuationData

/-- On every finite unramified quotient, the maximal-unramified symbol is
the inverse of the actual reciprocity equivalence of the unramified norm-quotient equivalence.
This is the inverse-limit compatibility used to define the infinite symbol. -/
theorem maximalUnramifiedNormResidueSymbol_finiteRestriction
    (v : ValuationData D A) (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D) :
    letI : Finite (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
    ∀ a : ambientFixedAddSubgroup A K.field,
    Additive.ofMul
        (DegreeData.finiteUnramifiedRestriction D
          (K.toFiniteResidueAbstractField D) L hUnramified
          (maximalUnramifiedNormResidueSymbol v K a).toMul) =
      (v.unramifiedReciprocityEquiv hAxiom
        K L.field L.below hUnramified).symm
        (finiteNormClass A K.field L.field L.below a) := by
  let : Finite (K.field.toSubgroup ⧸
      extensionSubgroup K.field L.field L.below) := L.finite
  intro a
  exact (maximalUnramifiedNormResidueSymbol_finiteRestriction_of_generator v hAxiom
    K L hUnramified
      (D.finiteReciprocityHom A v hAxiom K L.field L.below)
      (v.unramifiedReciprocity_frobenius_image hAxiom
        K L.field L.below hUnramified) a).symm

/-- For a finite unramified extension, the restriction of the
maximal-unramified norm-residue symbol is exactly the finite abstract
norm-residue symbol.  This is the source-level bridge from maximal
unramified reciprocity to the finite reciprocity theorem. -/
theorem normResidueSymbol_finiteNormClass_eq_maximalUnramifiedRestriction
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : FiniteGaloisSubextension K.field)
    (hUnramified : L.IsUnramified D)
    (a : ambientFixedAddSubgroup A K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    D.normResidueSymbol A v hcf K L
        (finiteNormClass A K.field L.field L.below a) =
      Additive.ofMul
        (Group.Abelianization.of
          (DegreeData.finiteUnramifiedRestriction D
            (K.toFiniteResidueAbstractField D) L hUnramified
            (maximalUnramifiedNormResidueSymbol v K a).toMul)) := by
  let : Finite
      (K.field.toSubgroup ⧸
        extensionSubgroup K.field L.field L.below) := L.finite
  let hAxiom :=
    v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  let q :=
    DegreeData.finiteUnramifiedRestriction D
      (K.toFiniteResidueAbstractField D) L hUnramified
      (maximalUnramifiedNormResidueSymbol v K a).toMul
  have hrestriction :=
    maximalUnramifiedNormResidueSymbol_finiteRestriction
      v hAxiom K L hUnramified a
  have hreciprocity :
      v.unramifiedReciprocityEquiv hAxiom
          K L.field L.below hUnramified
          (Additive.ofMul q) =
        finiteNormClass A K.field L.field L.below a := by
    calc
      _ =
          v.unramifiedReciprocityEquiv hAxiom
            K L.field L.below hUnramified
            ((v.unramifiedReciprocityEquiv hAxiom
              K L.field L.below hUnramified).symm
              (finiteNormClass A K.field L.field L.below a)) :=
        congrArg
          (v.unramifiedReciprocityEquiv hAxiom
            K L.field L.below hUnramified)
          hrestriction
      _ = _ :=
        (v.unramifiedReciprocityEquiv hAxiom
          K L.field L.below hUnramified).apply_symm_apply _
  have hfinite : D.finiteReciprocityHom A v hAxiom K L.field L.below
        (Additive.ofMul q) = finiteNormClass A K.field L.field L.below a :=
    (v.unramifiedReciprocityEquiv_apply hAxiom K L.field L.below hUnramified
      (Additive.ofMul q)).symm.trans hreciprocity
  exact (congrArg (D.normResidueSymbol A v hcf K L) hfinite.symm).trans
    (D.normResidueSymbol_finiteReciprocityHom A v hcf K L q)

end ValuationData

end ClassFormation

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidue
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
# The global norm-residue symbol

For a finite abelian Galois extension `L / K`, the rational absolute
idele-class formation realizes the abstract finite norm quotient as the
actual quotient

`C_K / N_{L/K} C_L`.

The concrete cyclotomic valuation supplies the valuation data required
by abstract reciprocity.  Composing the inverse of the fixed-field
comparison, the abstract norm-residue symbol, and the compatible
Galois-group comparison gives the actual equivalence

`C_K / N_{L/K} C_L ≃ Gal(L / K)`.

The homomorphism on `C_K` is obtained from the genuine quotient map.
Consequently it is surjective and its kernel is exactly the range of
the actual ordinary idele-class norm.
-/

open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

/-- Fix the canonical class-group dictionary before forming norm quotients. -/
@[instance_reducible]
 noncomputable def globalNormResidueIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] globalNormResidueIdeleClassCommGroup

 theorem globalNormResidueIdeleClassIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] globalNormResidueIdeleClassIsMulCommutative

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- A reducible presentation of the compatible finite abstract field.
Its field projection is definitionally the concrete tower subgroup, so
dependent norm-quotient types do not require opaque unfolding. -/
noncomputable abbrev numberFieldTowerReciprocityFiniteAbstractField :
    FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) where
  field := numberFieldTowerBaseSubgroup K L
  finite := numberFieldTowerBaseSubgroupAbsoluteQuotientFinite K L

/-- The abelianization of the compatible abstract extension quotient
is the actual abelian Galois group of `L / K`. -/
noncomputable def
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup :
    Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))) ≃+
      Additive (Gal(L / K)) :=
  MulEquiv.toAdditive
    (MulEquiv.trans
      (MulEquiv.abelianizationCongr
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L))
        (Group.Abelianization.equivOfComm :
          Gal(L / K) ≃*
            Group.Abelianization (Gal(L / K))).symm)

/-- The compatible abelianized extension-quotient comparison sends the
class of an abstract automorphism to the corresponding actual
automorphism of `L / K`. -/
@[simp]
theorem
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup_of
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
        (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q) := by
  apply Additive.toMul.injective
  change
    (Group.Abelianization.equivOfComm :
        Gal(L / K) ≃*
          Group.Abelianization (Gal(L / K))).symm
        (MulEquiv.abelianizationCongr
          (numberFieldTowerExtensionQuotientEquivGaloisGroup K L)
          (Group.Abelianization.of q)) =
      numberFieldTowerExtensionQuotientEquivGaloisGroup K L q
  rw [abelianizationCongr_of]
  exact
    (Group.Abelianization.equivOfComm :
      Gal(L / K) ≃*
        Group.Abelianization (Gal(L / K))).symm_apply_apply _

/-- The abstract norm-residue map followed by the compatible actual
Galois-group comparison.  Keeping this composition behind a typed boundary
prevents the finite norm quotient from being reconstructed while composing
with the concrete quotient comparison. -/
 noncomputable def
    numberFieldTowerAbstractNormResidueGaloisEquiv :
    FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      Additive (Gal(L / K)) := by
  letI : AddCommGroup
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
    finiteNormQuotientAddCommGroup rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  exact
    @AddEquiv.trans
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
      (Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))))
      (Additive (Gal(L / K)))
      inferInstance inferInstance inferInstance
      (rationalCyclotomicDegreeData.normResidueSymbol
        rationalIdeleClassRepresentation
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        (numberFieldTowerReciprocityFiniteAbstractField K L)
        (numberFieldTowerFiniteGaloisSubextension K L))
      (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L)

/-- Evaluation of the typed abstract norm-residue/Galois comparison. -/
private theorem numberFieldTowerAbstractNormResidueGaloisEquiv_apply
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    numberFieldTowerAbstractNormResidueGaloisEquiv K L x =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) := by
  rfl

/-- The actual global norm-residue equivalence

`C_K / N_{L/K} C_L ≃ Gal(L / K)`.

Its three factors are respectively the actual fixed-field norm
comparison, the abstract norm-residue symbol built from the concrete
cyclotomic valuation, and the compatible Galois-group comparison. -/
noncomputable def globalNormResidueEquiv :
    Additive
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃+
      Additive (Gal(L / K)) := by
  exact
    (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
        K L).symm.trans
      (numberFieldTowerAbstractNormResidueGaloisEquiv K L)

/-- Evaluation after transporting an abstract finite norm class to the
ordinary idele-class norm quotient. -/
private theorem globalNormResidueEquiv_transport_apply
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbstractNormResidueGaloisEquiv K L x := by
  simp only [globalNormResidueEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]

/-- The global norm-residue equivalence on a finite abstract norm class,
after transport to the ordinary idele-class norm quotient. -/
theorem globalNormResidueEquiv_finiteNormClass
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) :=
  (globalNormResidueEquiv_transport_apply K L x).trans
    (numberFieldTowerAbstractNormResidueGaloisEquiv_apply K L x)

/-- On the genuine finite-reciprocity class of an abstract extension
automorphism, the global norm-residue equivalence is the corresponding
actual automorphism of `L / K`. -/
@[simp]
theorem globalNormResidueEquiv_finiteReciprocityHom
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L
          (rationalCyclotomicDegreeData.finiteReciprocityHom
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
                rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L).field
            (numberFieldTowerFiniteGaloisSubextension K L).below
            (hLnormal :=
              (numberFieldTowerFiniteGaloisSubextension K L).normal)
            (hLfinite :=
              (numberFieldTowerFiniteGaloisSubextension K L).finite)
            (Additive.ofMul q))) =
      Additive.ofMul
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q) := by
  let x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) :=
    rationalCyclotomicDegreeData.finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
      (numberFieldTowerReciprocityFiniteAbstractField K L)
      (numberFieldTowerFiniteGaloisSubextension K L).field
      (numberFieldTowerFiniteGaloisSubextension K L).below
      (hLnormal :=
        (numberFieldTowerFiniteGaloisSubextension K L).normal)
      (hLfinite :=
        (numberFieldTowerFiniteGaloisSubextension K L).finite)
      (Additive.ofMul q)
  change
    globalNormResidueEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      Additive.ofMul
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q)
  calc
    _ = numberFieldTowerAbstractNormResidueGaloisEquiv K L x :=
      globalNormResidueEquiv_transport_apply K L x
    _ =
        numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L)
            x) :=
      numberFieldTowerAbstractNormResidueGaloisEquiv_apply K L x
    _ =
        numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
          (Additive.ofMul (Group.Abelianization.of q)) :=
      congrArg
        (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L)
        (rationalCyclotomicDegreeData.normResidueSymbol_finiteReciprocityHom
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) q)
    _ = _ :=
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup_of K L q

/-- The inverse global reciprocity equivalence

`Gal(L / K) ≃ C_K / N_{L/K} C_L`. -/
noncomputable def globalReciprocityEquiv :
    Additive (Gal(L / K)) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) :=
  (globalNormResidueEquiv K L).symm

/-- The actual global norm-residue homomorphism on the idele class
group, obtained by composing the genuine quotient map with the global
norm-residue equivalence. -/
noncomputable def globalNormResidueMonoidHom :
    IdeleClassGroup K →* Gal(L / K) := by
  let e :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃*
        Gal(L / K) :=
    AddEquiv.toMultiplicative (globalNormResidueEquiv K L)
  exact
    e.toMonoidHom.comp
      (QuotientGroup.mk'
        (_root_.ideleClassNorm K L).range)

/-- Evaluation of the actual global norm-residue homomorphism is the
global norm-residue equivalence applied to the genuine norm quotient
class. -/
@[simp]
theorem globalNormResidueMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueMonoidHom K L c =
      Additive.toMul
        (globalNormResidueEquiv K L
          (Additive.ofMul
            (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range c))) :=
  rfl

/-- For a finite extension whose compatible abstract realization is
unramified for the cyclotomic degree datum, the actual global
norm-residue symbol is the finite restriction of the
maximal-unramified valuation symbol. -/
theorem globalNormResidueMonoidHom_eq_maximalUnramifiedRestriction
    (hUnramified :
      (numberFieldTowerFiniteGaloisSubextension K L).IsUnramified
        rationalCyclotomicDegreeData)
    (c : IdeleClassGroup K) :
    globalNormResidueMonoidHom K L c =
      numberFieldTowerExtensionQuotientEquivGaloisGroup K L
        (DegreeData.finiteUnramifiedRestriction
          rationalCyclotomicDegreeData
          (ClassFormation.FiniteAbstractField.toFiniteResidueAbstractField
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            rationalCyclotomicDegreeData)
          (numberFieldTowerFiniteGaloisSubextension K L)
          hUnramified
          (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
            rationalCyclotomicIdeleClassValuationData
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerIdeleClassEquivAmbientFixed K L
              (Additive.ofMul c))).toMul) := by
  let H :=
    numberFieldTowerReciprocityFiniteAbstractField K L
  let E :=
    numberFieldTowerFiniteGaloisSubextension K L
  let a : ambientFixedAddSubgroup rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L) :=
    numberFieldTowerIdeleClassEquivAmbientFixed K L
      (Additive.ofMul c)
  let x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) :=
    finiteNormClass rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) a
  let q : E.extensionQuotient :=
    DegreeData.finiteUnramifiedRestriction
      rationalCyclotomicDegreeData
      (ClassFormation.FiniteAbstractField.toFiniteResidueAbstractField
        H rationalCyclotomicDegreeData)
      E hUnramified
      (ClassFormation.ValuationData.maximalUnramifiedNormResidueSymbol
        rationalCyclotomicIdeleClassValuationData H a).toMul
  have hclass :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K L c
  rw [globalNormResidueMonoidHom_apply, ← hclass]
  calc
    _ = Additive.toMul
        (numberFieldTowerAbstractNormResidueGaloisEquiv K L x) :=
      congrArg Additive.toMul
        (globalNormResidueEquiv_transport_apply K L x)
    _ = Additive.toMul
        (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            H E x)) :=
      congrArg Additive.toMul
        (numberFieldTowerAbstractNormResidueGaloisEquiv_apply K L x)
    _ =
        Additive.toMul
          (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup K L
            (Additive.ofMul (Group.Abelianization.of q))) :=
      congrArg
        (fun z =>
          Additive.toMul
            (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup
              K L z))
        (ClassFormation.ValuationData.normResidueSymbol_finiteNormClass_eq_maximalUnramifiedRestriction
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          H E hUnramified a)
    _ = _ := by
      rw [numberFieldTowerAbelianizedExtensionQuotientEquivGaloisGroup_of]
      exact toMul_ofMul _

/-- An idele class has trivial global norm-residue symbol exactly when
it is an actual idele-class norm from `L`. -/
@[simp]
theorem globalNormResidueMonoidHom_eq_one_iff
    (c : IdeleClassGroup K) :
    globalNormResidueMonoidHom K L c = 1 ↔
      c ∈ (_root_.ideleClassNorm K L).range := by
  let e :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃*
        Gal(L / K) :=
    AddEquiv.toMultiplicative (globalNormResidueEquiv K L)
  change
    e (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range c) =
        1 ↔
      c ∈ (_root_.ideleClassNorm K L).range
  constructor
  · intro h
    have hq :
        QuotientGroup.mk'
            (_root_.ideleClassNorm K L).range c =
          1 := by
      apply e.injective
      exact h.trans (map_one e).symm
    exact (QuotientGroup.eq_one_iff c).1 hq
  · intro hc
    have hq :
        QuotientGroup.mk'
            (_root_.ideleClassNorm K L).range c =
          1 :=
      (QuotientGroup.eq_one_iff c).2 hc
    calc
      e (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range c) = e 1 :=
        congrArg e hq
      _ = 1 := map_one e

/-- The actual global norm-residue homomorphism is surjective. -/
theorem globalNormResidueMonoidHom_surjective :
    Function.Surjective
      (globalNormResidueMonoidHom K L) := by
  change
    Function.Surjective
      ((AddEquiv.toMultiplicative
          (globalNormResidueEquiv K L)).toMonoidHom.comp
        (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range))
  exact
    (AddEquiv.toMultiplicative
        (globalNormResidueEquiv K L)).surjective.comp
      (QuotientGroup.mk'_surjective
        (_root_.ideleClassNorm K L).range)

/-- The index of the actual idele-class norm subgroup of a finite
abelian extension is its field degree. -/
theorem ideleClassNorm_index_eq_finrank_abelian :
    (_root_.ideleClassNorm K L).range.index =
      Module.finrank K L := by
  rw [Subgroup.index_eq_card]
  calc
    Nat.card
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) =
        Nat.card
          (Additive
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range)) :=
      (Nat.card_congr Additive.toMul).symm
    _ = Nat.card (Additive (Gal(L / K))) :=
      Nat.card_congr (globalNormResidueEquiv K L).toEquiv
    _ = Nat.card (Gal(L / K)) :=
      Nat.card_congr Additive.toMul
    _ = Module.finrank K L :=
      IsGalois.card_aut_eq_finrank K L

/-- The kernel of the actual global norm-residue homomorphism is
exactly the range of the ordinary idele-class norm. -/
@[simp]
theorem globalNormResidueMonoidHom_ker :
    (globalNormResidueMonoidHom K L).ker =
      (_root_.ideleClassNorm K L).range := by
  ext c
  change
    globalNormResidueMonoidHom K L c = 1 ↔
      c ∈ (_root_.ideleClassNorm K L).range
  exact globalNormResidueMonoidHom_eq_one_iff K L c

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.TopologicalGlobalNormResidue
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
# Topological global norm-residue reciprocity

For a finite abelian extension of number fields, the genuine
idele-class norm range is open in the ordinary idele-class topology.
Hence its native quotient topology is discrete.  The finite Krull
Galois group is discrete as well, so the algebraic global norm-residue
equivalence upgrades to a homeomorphic multiplicative equivalence.

This file also bundles the quotient map and the global norm-residue map
as continuous homomorphisms, and proves that forgetting their topology
recovers the previously constructed actual global norm-residue symbol.
-/

open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

/-- Fix the canonical class-group dictionary before bundling norm-quotient maps. -/
@[instance_reducible]
 noncomputable def topologicalNormResidueIdeleClassCommGroup
    (F : Type) [Field F] [NumberField F] :
    CommGroup (IdeleClassGroup F) :=
  QuotientGroup.Quotient.commGroup (IdeleGroup.principalSubgroup F)

attribute [local instance] topologicalNormResidueIdeleClassCommGroup

 theorem topologicalNormResidueIdeleClassIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] topologicalNormResidueIdeleClassIsMulCommutative

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The native quotient topology on
`C_K / N_{L/K}(C_L)` is discrete because the genuine ordinary
idele-class norm range is open. -/
theorem ideleClassNormQuotient_discreteTopology :
    DiscreteTopology
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) := by
  apply QuotientGroup.discreteTopology
  exact
    GlobalClassFields.ideleClassNorm_range_isOpen
      (K := K) (L := L)

/-- Global norm-residue reciprocity as a homeomorphic multiplicative
equivalence between the native norm quotient and the finite Krull
Galois group.  Both directions are continuous in their genuine
topologies. -/
noncomputable def globalNormResidueContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃ₜ*
      Gal(L / K) := by
  let : DiscreteTopology
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
    ideleClassNormQuotient_discreteTopology K L
  let e :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃*
        Gal(L / K) :=
    AddEquiv.toMultiplicative
      (globalNormResidueEquiv K L)
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Evaluation of the topological norm-residue equivalence is the
existing actual norm-residue equivalence on the same quotient class. -/
@[simp]
theorem globalNormResidueContinuousMulEquiv_apply
    (c :
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :
    globalNormResidueContinuousMulEquiv K L c =
      Additive.toMul
        (globalNormResidueEquiv K L
          (Additive.ofMul c)) := by
  rfl

/-- Global reciprocity in the direction used by the class-field
correspondence,

`Gal(L / K) ≃ₜ* C_K / N_{L/K}(C_L)`.

This is the inverse of the norm-residue equivalence as a
`ContinuousMulEquiv`, so the Krull topology on the finite Galois group
and the native quotient topology on the idele-class quotient are part
of the public statement. -/
noncomputable def globalReciprocityContinuousMulEquiv :
    Gal(L / K) ≃ₜ*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (globalNormResidueContinuousMulEquiv K L).symm

/-- Evaluation of topological global reciprocity is the inverse of the
actual norm-residue equivalence, with no additional choice of an
abstract group isomorphism. -/
@[simp]
theorem globalReciprocityContinuousMulEquiv_apply
    (σ : Gal(L / K)) :
    globalReciprocityContinuousMulEquiv K L σ =
      Additive.toMul
        ((globalNormResidueEquiv K L).symm
          (Additive.ofMul σ)) := by
  rfl

/-- The genuine quotient map
`C_K → C_K / N_{L/K}(C_L)`, bundled with continuity for the native
ordinary quotient topology. -/
noncomputable def ideleClassNormQuotientContinuousMonoidHom :
    IdeleClassGroup K →ₜ*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  { QuotientGroup.mk'
      (_root_.ideleClassNorm K L).range with
    continuous_toFun := QuotientGroup.continuous_mk }

/-- The actual global norm-residue map, bundled as a continuous
homomorphism on the ordinary idele-class topology. -/
noncomputable def globalNormResidueContinuousMonoidHom :
    IdeleClassGroup K →ₜ* Gal(L / K) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
      (globalNormResidueContinuousMulEquiv K L)).comp
    (ideleClassNormQuotientContinuousMonoidHom K L)

/-- Evaluation of the continuous global norm-residue map agrees with
the existing actual global norm-residue symbol. -/
@[simp]
theorem globalNormResidueContinuousMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueContinuousMonoidHom K L c =
      globalNormResidueMonoidHom K L c := by
  rfl

/-- The existing actual global norm-residue homomorphism is continuous
for the ordinary idele-class topology and the finite Krull topology. -/
theorem globalNormResidueMonoidHom_continuous :
    Continuous (globalNormResidueMonoidHom K L) :=
  (globalNormResidueContinuousMonoidHom K L).continuous.congr
    (fun c =>
      globalNormResidueContinuousMonoidHom_apply K L c)

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalNormResidueAbelianization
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
# The global norm-residue symbol for finite Galois extensions

For an arbitrary finite Galois extension of number fields, the global
norm-residue quotient is the abelianization of the genuine Galois group:

`C_K / N_{L/K} C_L ≃ Gal(L / K)ᵃᵇ`.

The abelian specialization in `GlobalNormResidue` identifies this target
further with `Gal(L / K)`.  This file retains the abelianization and therefore
states global reciprocity at its full finite-Galois generality.
-/

open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open ClassFormation
open KummerTheory

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Idèle classes are commutative.  Keeping the mixin as a named local
instance lets norm-range quotient types elaborate before entering a
declaration body. -/
local instance
    globalNormResidueAbelianization_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- The abelianization of the compatible abstract extension quotient is the
abelianization of the actual Galois group. -/
noncomputable def
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization :
    Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))) ≃+
      Additive (Group.Abelianization (Gal(L / K))) :=
  MulEquiv.toAdditive
    (MulEquiv.abelianizationCongr
      (numberFieldTowerExtensionQuotientEquivGaloisGroup K L))

private theorem numberFieldTowerAbelianizationCongr_of
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    MulEquiv.abelianizationCongr
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L)
        (Group.Abelianization.of q) =
      Group.Abelianization.of
        (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q) :=
  abelianizationCongr_of
    (numberFieldTowerExtensionQuotientEquivGaloisGroup K L) q

/-- The comparison on abelianizations sends the class of an abstract
automorphism to the class of its actual restriction to `L`. -/
@[simp]
theorem
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization_of
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L (Additive.ofMul (Group.Abelianization.of q)) =
      Additive.ofMul
        (Group.Abelianization.of
          (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q)) := by
  exact
    congrArg Additive.ofMul
      (numberFieldTowerAbelianizationCongr_of K L q)

/-- The abstract norm-residue symbol followed by the concrete Galois
comparison.  This declaration boundary keeps the dependent quotient indices
and their instance packages from being reconstructed at each evaluation. -/
 noncomputable def
    numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv :
    FiniteNormQuotient rationalIdeleClassRepresentation
          (numberFieldTowerBaseSubgroup K L)
          (numberFieldTowerTopSubgroup L)
          (numberFieldTowerTopSubgroup_le_baseSubgroup K L) ≃+
      Additive (Group.Abelianization (Gal(L / K))) := by
  let _ : Finite _ :=
    (numberFieldTowerReciprocityFiniteAbstractField K L).finite
  let _ :
      (CyclicCohomology.extensionSubgroup
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)).Normal :=
    numberFieldTowerExtensionSubgroup_normal K L
  let _ : Finite _ :=
    (numberFieldTowerFiniteGaloisSubextension K L).finite
  letI : AddCommGroup
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :=
    finiteNormQuotientAddCommGroup rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
  exact
    @AddEquiv.trans
      (FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L))
      (Additive
        (Group.Abelianization
          (ClassFormation.FiniteGaloisSubextension.extensionQuotient
            (numberFieldTowerFiniteGaloisSubextension K L))))
      (Additive (Group.Abelianization (Gal(L / K))))
      inferInstance inferInstance inferInstance
      (rationalCyclotomicDegreeData.normResidueSymbol
        rationalIdeleClassRepresentation
        rationalCyclotomicIdeleClassValuationData
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
        (numberFieldTowerReciprocityFiniteAbstractField K L)
        (numberFieldTowerFiniteGaloisSubextension K L))
      (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L)

/-- The actual global norm-residue equivalence for a finite Galois
number-field extension:

`C_K / N_{L/K} C_L ≃ Gal(L / K)ᵃᵇ`. -/
noncomputable def globalNormResidueAbelianizationEquiv :
    Additive
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃+
      Additive (Group.Abelianization (Gal(L / K))) := by
  exact
    (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
        K L).symm.trans
      (numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv K L)

private theorem
    numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv_apply
    (x :
      FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    letI :=
      (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    letI :=
      (numberFieldTowerFiniteGaloisSubextension K L).finite
    numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv K L x =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) := by
  let hBaseFinite :=
    (numberFieldTowerReciprocityFiniteAbstractField K L).finite
  let hExtensionNormal :=
    numberFieldTowerExtensionSubgroup_normal K L
  let hRelativeFinite :=
    (numberFieldTowerFiniteGaloisSubextension K L).finite
  rfl

private theorem globalNormResidueAbelianizationEquiv_transport_apply
    (x :
      FiniteNormQuotient rationalIdeleClassRepresentation
        (numberFieldTowerBaseSubgroup K L)
        (numberFieldTowerTopSubgroup L)
        (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    globalNormResidueAbelianizationEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv K L x := by
  simp only [globalNormResidueAbelianizationEquiv, AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]

/-- The abelianized global norm-residue equivalence on a finite norm class. -/
theorem globalNormResidueAbelianizationEquiv_finiteNormClass
    (x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)) :
    letI := (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI := numberFieldTowerExtensionSubgroup_normal K L
    letI := (numberFieldTowerFiniteGaloisSubextension K L).finite
    globalNormResidueAbelianizationEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L x) =
      numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
        K L
        (rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x) := by
  exact (globalNormResidueAbelianizationEquiv_transport_apply K L x).trans
    (numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv_apply K L x)

/-- On the genuine finite-reciprocity class of an abstract extension
automorphism, the finite-Galois norm-residue equivalence gives the class of
the corresponding actual automorphism in the Galois abelianization. -/
@[simp]
theorem globalNormResidueAbelianizationEquiv_finiteReciprocityHom
    (q :
      ClassFormation.FiniteGaloisSubextension.extensionQuotient
        (numberFieldTowerFiniteGaloisSubextension K L)) :
    letI :=
      (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI :=
      numberFieldTowerExtensionSubgroup_normal K L
    letI :=
      (numberFieldTowerFiniteGaloisSubextension K L).finite
    globalNormResidueAbelianizationEquiv K L
        (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
          K L
          (rationalCyclotomicDegreeData.finiteReciprocityHom
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
                rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L).field
            (numberFieldTowerFiniteGaloisSubextension K L).below
            (hLnormal :=
              (numberFieldTowerFiniteGaloisSubextension K L).normal)
            (hLfinite :=
              (numberFieldTowerFiniteGaloisSubextension K L).finite)
            (Additive.ofMul q))) =
      Additive.ofMul
        (Group.Abelianization.of
          (numberFieldTowerExtensionQuotientEquivGaloisGroup K L q)) := by
  let hBaseFinite :=
    (numberFieldTowerReciprocityFiniteAbstractField K L).finite
  let hExtensionNormal :=
    numberFieldTowerExtensionSubgroup_normal K L
  let hRelativeFinite :=
    (numberFieldTowerFiniteGaloisSubextension K L).finite
  let x :=
    rationalCyclotomicDegreeData.finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      (rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
        rationalIdeleClassRepresentation_satisfiesClassFieldAxiom)
      (numberFieldTowerReciprocityFiniteAbstractField K L)
      (numberFieldTowerFiniteGaloisSubextension K L).field
      (numberFieldTowerFiniteGaloisSubextension K L).below
      (hLnormal :=
        (numberFieldTowerFiniteGaloisSubextension K L).normal)
      (hLfinite :=
        (numberFieldTowerFiniteGaloisSubextension K L).finite)
      (Additive.ofMul q)
  have hxNorm :
      rationalCyclotomicDegreeData.normResidueSymbol
          rationalIdeleClassRepresentation
          rationalCyclotomicIdeleClassValuationData
          rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
          (numberFieldTowerReciprocityFiniteAbstractField K L)
          (numberFieldTowerFiniteGaloisSubextension K L) x =
        Additive.ofMul (Group.Abelianization.of q) :=
    rationalCyclotomicDegreeData.normResidueSymbol_finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      (numberFieldTowerReciprocityFiniteAbstractField K L)
      (numberFieldTowerFiniteGaloisSubextension K L) q
  exact
    (globalNormResidueAbelianizationEquiv_transport_apply K L x).trans
      ((numberFieldTowerAbstractNormResidueGaloisAbelianizationEquiv_apply
          K L x).trans
        ((congrArg
            (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
              K L)
            hxNorm).trans
          (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization_of
            K L q)))

/-- The inverse global reciprocity equivalence for an arbitrary finite Galois
extension. -/
noncomputable def globalReciprocityAbelianizationEquiv :
    Additive (Group.Abelianization (Gal(L / K))) ≃+
      Additive
        (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) :=
  (globalNormResidueAbelianizationEquiv K L).symm

/-- The genuine global norm-residue homomorphism with target the
abelianization of the actual Galois group. -/
noncomputable def globalNormResidueAbelianizationMonoidHom :
    IdeleClassGroup K →*
      Group.Abelianization (Gal(L / K)) := by
  let e :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃*
        Group.Abelianization (Gal(L / K)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  exact
    e.toMonoidHom.comp
      (QuotientGroup.mk'
        (_root_.ideleClassNorm K L).range)

/-- Evaluation of the finite-Galois global norm-residue homomorphism is the
global equivalence applied to the genuine norm quotient class. -/
@[simp]
theorem globalNormResidueAbelianizationMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueAbelianizationMonoidHom K L c =
      Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (Additive.ofMul
            (QuotientGroup.mk'
              (_root_.ideleClassNorm K L).range c))) :=
  rfl

/-- Evaluate the finite-Galois symbol on the norm class of an idèle class. -/
theorem globalNormResidueAbelianizationMonoidHom_finiteNormClass
    (c : IdeleClassGroup K) :
    letI := (numberFieldTowerReciprocityFiniteAbstractField K L).finite
    letI := numberFieldTowerExtensionSubgroup_normal K L
    letI := (numberFieldTowerFiniteGaloisSubextension K L).finite
    globalNormResidueAbelianizationMonoidHom K L c =
      Additive.toMul
        (numberFieldTowerAbelianizedExtensionQuotientEquivGaloisAbelianization
          K L
          (rationalCyclotomicDegreeData.normResidueSymbol
            rationalIdeleClassRepresentation
            rationalCyclotomicIdeleClassValuationData
            rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
            (numberFieldTowerReciprocityFiniteAbstractField K L)
            (numberFieldTowerFiniteGaloisSubextension K L)
            (finiteNormClass rationalIdeleClassRepresentation
              (numberFieldTowerBaseSubgroup K L)
              (numberFieldTowerTopSubgroup L)
              (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
              (numberFieldTowerIdeleClassEquivAmbientFixed K L
                (Additive.ofMul c))))) := by
  let x : FiniteNormQuotient rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L) :=
    finiteNormClass rationalIdeleClassRepresentation
      (numberFieldTowerBaseSubgroup K L)
      (numberFieldTowerTopSubgroup L)
      (numberFieldTowerTopSubgroup_le_baseSubgroup K L)
      (numberFieldTowerIdeleClassEquivAmbientFixed K L (Additive.ofMul c))
  have hclass :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient_ideleClass
      K L c
  calc
    _ = Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (Additive.ofMul
            (QuotientGroup.mk' (_root_.ideleClassNorm K L).range c))) :=
      globalNormResidueAbelianizationMonoidHom_apply K L c
    _ = Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient
            K L x)) :=
      congrArg (fun q => Additive.toMul
        (globalNormResidueAbelianizationEquiv K L q)) hclass.symm
    _ = _ := congrArg Additive.toMul
      (globalNormResidueAbelianizationEquiv_finiteNormClass K L x)

/-- An idele class has trivial finite-Galois norm-residue symbol exactly when
it is an actual idele-class norm from `L`. -/
@[simp]
theorem globalNormResidueAbelianizationMonoidHom_eq_one_iff
    (c : IdeleClassGroup K) :
    globalNormResidueAbelianizationMonoidHom K L c = 1 ↔
      c ∈ (_root_.ideleClassNorm K L).range := by
  let e :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  change
    e (QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range c) =
        1 ↔
      c ∈ (_root_.ideleClassNorm K L).range
  constructor
  · intro h
    have hq :
        QuotientGroup.mk'
            (_root_.ideleClassNorm K L).range c =
          1 := by
      apply
        e.injective
      exact h.trans (map_one e).symm
    exact (QuotientGroup.eq_one_iff c).1 hq
  · intro hc
    have hq :
        QuotientGroup.mk'
            (_root_.ideleClassNorm K L).range c =
          1 :=
      (QuotientGroup.eq_one_iff c).2 hc
    exact
      (congrArg e hq).trans
        (map_one e)

/-- The finite-Galois global norm-residue homomorphism is surjective onto the
actual Galois abelianization. -/
theorem globalNormResidueAbelianizationMonoidHom_surjective :
    Function.Surjective
      (globalNormResidueAbelianizationMonoidHom K L) := by
  let e :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃*
        Group.Abelianization (Gal(L / K)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  intro y
  obtain ⟨q, hq⟩ := e.surjective y
  obtain ⟨c, hc⟩ :=
    QuotientGroup.mk'_surjective
      (_root_.ideleClassNorm K L).range q
  refine ⟨c, ?_⟩
  calc
    globalNormResidueAbelianizationMonoidHom K L c =
        Additive.toMul
          (globalNormResidueAbelianizationEquiv K L
            (Additive.ofMul
              (QuotientGroup.mk'
                (_root_.ideleClassNorm K L).range c))) :=
      globalNormResidueAbelianizationMonoidHom_apply K L c
    _ = e q := congrArg e hc
    _ = y := hq

/-- The finite-Galois global norm-residue symbol viewed on the idele group.

This is the genuine idele-class symbol pulled back along
`I_K → C_K`; in particular it is not a separately chosen map. -/
noncomputable def globalNormResidueAbelianizationIdeleMonoidHom :
    IdeleGroup K →*
      Group.Abelianization (Gal(L / K)) :=
  (globalNormResidueAbelianizationMonoidHom K L).comp
    (QuotientGroup.mk'
      (IdeleGroup.principalSubgroup K))

/-- Evaluation of the finite-Galois norm-residue symbol on an idele is
evaluation of the class symbol on its genuine idele class. -/
@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_apply
    (a : IdeleGroup K) :
    globalNormResidueAbelianizationIdeleMonoidHom K L a =
      globalNormResidueAbelianizationMonoidHom K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a) :=
  rfl

/-- The finite-Galois norm-residue symbol on ideles is trivial on every
principal idele. -/
@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_principalIdele
    (x : Kˣ) :
    globalNormResidueAbelianizationIdeleMonoidHom K L
        (IdeleGroup.principalIdele K x) =
      1 := by
  have hclass :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.principalIdele K x) =
        1 :=
    (QuotientGroup.eq_one_iff
      (IdeleGroup.principalIdele K x)).2
      ⟨x, rfl⟩
  calc
    globalNormResidueAbelianizationIdeleMonoidHom K L
          (IdeleGroup.principalIdele K x) =
        globalNormResidueAbelianizationMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (IdeleGroup.principalIdele K x)) :=
      globalNormResidueAbelianizationIdeleMonoidHom_apply K L _
    _ = globalNormResidueAbelianizationMonoidHom K L 1 :=
      congrArg
        (globalNormResidueAbelianizationMonoidHom K L)
        hclass
    _ = 1 := map_one _

/-- The finite-Galois norm-residue symbol remains surjective when viewed
on ideles. -/
theorem globalNormResidueAbelianizationIdeleMonoidHom_surjective :
    Function.Surjective
      (globalNormResidueAbelianizationIdeleMonoidHom K L) :=
  (globalNormResidueAbelianizationMonoidHom_surjective K L).comp
    (QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup K))

/-- An idele has trivial finite-Galois norm-residue symbol exactly when
its idele class is an actual norm from `L`. -/
@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_eq_one_iff
    (a : IdeleGroup K) :
    globalNormResidueAbelianizationIdeleMonoidHom K L a = 1 ↔
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (_root_.ideleClassNorm K L).range := by
  simpa only [
    globalNormResidueAbelianizationIdeleMonoidHom_apply] using
      globalNormResidueAbelianizationMonoidHom_eq_one_iff K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a)

/-- The kernel of the idele-level finite-Galois norm-residue symbol is the
full inverse image of the genuine idele-class norm range. -/
@[simp]
theorem globalNormResidueAbelianizationIdeleMonoidHom_ker :
    (globalNormResidueAbelianizationIdeleMonoidHom K L).ker =
      (_root_.ideleClassNorm K L).range.comap
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)) := by
  ext a
  change
    globalNormResidueAbelianizationIdeleMonoidHom K L a = 1 ↔
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K) a ∈
        (_root_.ideleClassNorm K L).range
  exact
    globalNormResidueAbelianizationIdeleMonoidHom_eq_one_iff
      K L a

/-- The kernel of the finite-Galois norm-residue homomorphism is exactly the
range of the ordinary idele-class norm. -/
@[simp]
theorem globalNormResidueAbelianizationMonoidHom_ker :
    (globalNormResidueAbelianizationMonoidHom K L).ker =
      (_root_.ideleClassNorm K L).range := by
  ext c
  change
    globalNormResidueAbelianizationMonoidHom K L c = 1 ↔
      c ∈ (_root_.ideleClassNorm K L).range
  exact
    globalNormResidueAbelianizationMonoidHom_eq_one_iff
      K L c

/-- The index of the actual norm subgroup is the order of the
abelianization of the genuine finite Galois group. -/
theorem ideleClassNorm_index_eq_galoisAbelianization_card :
    (_root_.ideleClassNorm K L).range.index =
      Nat.card (Group.Abelianization (Gal(L / K))) := by
  calc
    (_root_.ideleClassNorm K L).range.index =
        Nat.card
          (IdeleClassGroup K ⧸
            (_root_.ideleClassNorm K L).range) :=
      Subgroup.index_eq_card
        ((_root_.ideleClassNorm K L).range)
    _ =
        Nat.card
          (Additive
            (IdeleClassGroup K ⧸
              (_root_.ideleClassNorm K L).range)) :=
      (Nat.card_congr Additive.toMul).symm
    _ =
        Nat.card
          (Additive
            (Group.Abelianization (Gal(L / K)))) :=
      Nat.card_congr
        (globalNormResidueAbelianizationEquiv K L).toEquiv
    _ =
        Nat.card
          (Group.Abelianization (Gal(L / K))) :=
      Nat.card_congr Additive.toMul

section AbelianSpecialization

variable
    (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]

private theorem
    globalNormResidueAbelianizationEquiv_abelianSpecialization_apply
    (q :
      Additive
        (IdeleClassGroup F ⧸
          (_root_.ideleClassNorm F E).range)) :
    MulEquiv.toAdditive
          (Group.Abelianization.equivOfComm :
            Gal(E / F) ≃*
              Group.Abelianization (Gal(E / F))).symm
        (globalNormResidueAbelianizationEquiv F E q) =
      globalNormResidueEquiv F E q := by
  let H :=
    numberFieldTowerReciprocityFiniteAbstractField F E
  let T :=
    numberFieldTowerFiniteGaloisSubextension F E
  let hBaseFinite := H.finite
  let hExtensionNormal :=
    numberFieldTowerExtensionSubgroup_normal F E
  let hRelativeFinite := T.finite
  let hUnramified :=
    rationalCyclotomicIdeleClassValuationData.classFieldAxiom_implies_unramifiedUnitCohomology
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
  let r :=
    rationalCyclotomicDegreeData.finiteReciprocityHom
      rationalIdeleClassRepresentation
      rationalCyclotomicIdeleClassValuationData
      hUnramified H T.field T.below
      (hLnormal := T.normal)
      (hLfinite := T.finite)
  let n :=
    numberFieldTowerFiniteNormQuotientEquivIdeleClassNormQuotient F E
  let canonical :
      Gal(E / F) ≃*
        Group.Abelianization (Gal(E / F)) :=
    Group.Abelianization.equivOfComm
  have hr : Function.Surjective r :=
    rationalCyclotomicIdeleClassValuationData.abstractReciprocity_finiteReciprocityHom_surjective
      rationalIdeleClassRepresentation_satisfiesClassFieldAxiom
      hUnramified H T
  obtain ⟨x, rfl⟩ := n.surjective q
  obtain ⟨t, rfl⟩ := hr x
  have hAbelianized :=
    globalNormResidueAbelianizationEquiv_finiteReciprocityHom
      F E (Additive.toMul t)
  have hOrdinary :=
    globalNormResidueEquiv_finiteReciprocityHom
      F E (Additive.toMul t)
  calc
    MulEquiv.toAdditive canonical.symm
          (globalNormResidueAbelianizationEquiv F E (n (r t))) =
        MulEquiv.toAdditive canonical.symm
          (Additive.ofMul
            (Group.Abelianization.of
              (numberFieldTowerExtensionQuotientEquivGaloisGroup
                F E (Additive.toMul t)))) :=
      congrArg (MulEquiv.toAdditive canonical.symm) hAbelianized
    _ =
        Additive.ofMul
          (numberFieldTowerExtensionQuotientEquivGaloisGroup
            F E (Additive.toMul t)) :=
      congrArg Additive.ofMul
        (canonical.symm_apply_apply
          (numberFieldTowerExtensionQuotientEquivGaloisGroup
            F E (Additive.toMul t)))
    _ = globalNormResidueEquiv F E (n (r t)) :=
      hOrdinary.symm

/-- For an abelian extension, composing the finite-Galois equivalence with
the canonical equivalence from the Galois abelianization recovers the usual
global norm-residue equivalence. -/
theorem globalNormResidueAbelianizationEquiv_abelianSpecialization :
    (globalNormResidueAbelianizationEquiv F E).trans
        (MulEquiv.toAdditive
          (Group.Abelianization.equivOfComm :
            Gal(E / F) ≃*
              Group.Abelianization (Gal(E / F))).symm) =
      globalNormResidueEquiv F E := by
  apply AddEquiv.ext
  intro q
  exact
    globalNormResidueAbelianizationEquiv_abelianSpecialization_apply
      F E q

/-- In the canonical direction used by the global reciprocity isomorphism,
the finite-Galois construction likewise specializes to the ordinary
abelian reciprocity equivalence. -/
theorem globalReciprocityAbelianizationEquiv_abelianSpecialization :
    (MulEquiv.toAdditive
        (Group.Abelianization.equivOfComm :
          Gal(E / F) ≃*
            Group.Abelianization (Gal(E / F)))).trans
      (globalReciprocityAbelianizationEquiv F E) =
        globalReciprocityEquiv F E := by
  change
    ((globalNormResidueAbelianizationEquiv F E).trans
      (MulEquiv.toAdditive
        (Group.Abelianization.equivOfComm :
          Gal(E / F) ≃*
            Group.Abelianization (Gal(E / F))).symm)).symm =
      (globalNormResidueEquiv F E).symm
  exact
    congrArg AddEquiv.symm
      (globalNormResidueAbelianizationEquiv_abelianSpecialization F E)

private theorem
    globalNormResidueAbelianizationMonoidHom_abelianSpecialization_apply
    (c : IdeleClassGroup F) :
    (Group.Abelianization.equivOfComm :
        Gal(E / F) ≃*
          Group.Abelianization (Gal(E / F))).symm
        (globalNormResidueAbelianizationMonoidHom F E c) =
      globalNormResidueMonoidHom F E c := by
  simpa only [
    globalNormResidueAbelianizationMonoidHom_apply,
    globalNormResidueMonoidHom_apply,
    MulEquiv.toAdditive_apply_apply,
    MonoidHom.toAdditive_apply_apply,
    MulEquiv.coe_toMonoidHom,
    toMul_ofMul] using
      congrArg Additive.toMul
        (globalNormResidueAbelianizationEquiv_abelianSpecialization_apply
          F E
          (Additive.ofMul
            (QuotientGroup.mk'
              (_root_.ideleClassNorm F E).range c)))

/-- The finite-Galois norm-residue homomorphism specializes to the ordinary
abelian global Artin homomorphism after the canonical target
identification. -/
theorem
    globalNormResidueAbelianizationMonoidHom_abelianSpecialization :
    (Group.Abelianization.equivOfComm :
        Gal(E / F) ≃*
          Group.Abelianization (Gal(E / F))).symm.toMonoidHom.comp
        (globalNormResidueAbelianizationMonoidHom F E) =
      globalNormResidueMonoidHom F E := by
  apply MonoidHom.ext
  intro c
  exact
    globalNormResidueAbelianizationMonoidHom_abelianSpecialization_apply
      F E c

/-- The idele-level finite-Galois symbol has the same abelian
specialization, after pulling both class symbols back along
`I_F → C_F`. -/
theorem
    globalNormResidueAbelianizationIdeleMonoidHom_abelianSpecialization :
    (Group.Abelianization.equivOfComm :
        Gal(E / F) ≃*
          Group.Abelianization (Gal(E / F))).symm.toMonoidHom.comp
        (globalNormResidueAbelianizationIdeleMonoidHom F E) =
      (globalNormResidueMonoidHom F E).comp
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup F)) := by
  apply MonoidHom.ext
  intro a
  simpa only [
    MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom,
    globalNormResidueAbelianizationIdeleMonoidHom_apply] using
      globalNormResidueAbelianizationMonoidHom_abelianSpecialization_apply
        F E
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup F) a)

end AbelianSpecialization

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.TopologicalGlobalNormResidueAbelianization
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
# Topological global reciprocity for finite Galois extensions

For a finite Galois extension `L / K`, global norm-residue reciprocity
identifies the native idele-class norm quotient with the abelianization
of the finite Krull Galois group.  This file records the identification
as a `ContinuousMulEquiv` in both mathematical directions:

* norm-residue: `C_K / N_{L/K}(C_L) ≃ₜ* Gal(L / K)ᵃᵇ`;
* reciprocity: `Gal(L / K)ᵃᵇ ≃ₜ* C_K / N_{L/K}(C_L)`.

The evaluation lemmas below ensure that these are the already
constructed actual global symbols, rather than unrelated abstract
isomorphisms between finite groups.
-/

open scoped IsMulCommutative NumberField
open NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

variable
    (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- Keep quotient normality out of every exported declaration type. -/
local instance
    topologicalGlobalNormResidueAbelianization_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

/-- `Group.Abelianization` is an opaque quotient alias, so install its native
quotient topology explicitly before asking for topological properties. -/
local instance
    topologicalGlobalNormResidueAbelianization_galoisAbelianizationTopology :
    TopologicalSpace (Group.Abelianization (Gal(L / K))) := by
  change
    TopologicalSpace
      (Gal(L / K) ⧸ commutator (Gal(L / K)))
  infer_instance

/-- The native topology on the actual idele-class norm quotient is
discrete.  The openness used here is the genuine ordinary norm-range
theorem for the given finite Galois extension. -/
theorem ideleClassNormAbelianizationQuotient_discreteTopology :
    DiscreteTopology
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) := by
  apply QuotientGroup.discreteTopology
  exact
    GlobalClassFields.ideleClassNorm_range_isOpen
      (K := K) (L := L)

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- The abelianization of a finite Krull Galois group carries the
discrete quotient topology. -/
theorem finiteGaloisAbelianization_discreteTopology :
    DiscreteTopology
      (Group.Abelianization (Gal(L / K))) := by
  change
    DiscreteTopology
      (Gal(L / K) ⧸
        commutator (Gal(L / K)))
  apply QuotientGroup.discreteTopology
  exact isOpen_discrete _

local instance
    topologicalGlobalNormResidueAbelianization_normQuotientDiscreteTopology :
    DiscreteTopology
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  ideleClassNormAbelianizationQuotient_discreteTopology K L

local instance
    topologicalGlobalNormResidueAbelianization_galoisAbelianizationDiscreteTopology :
    DiscreteTopology (Group.Abelianization (Gal(L / K))) :=
  finiteGaloisAbelianization_discreteTopology K L

/-- The full finite-Galois norm-residue isomorphism with its native
topologies:

`C_K / N_{L/K}(C_L) ≃ₜ* Gal(L / K)ᵃᵇ`. -/
noncomputable def globalNormResidueAbelianizationContinuousMulEquiv :
    (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) ≃ₜ*
      Group.Abelianization (Gal(L / K)) := by
  let e :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm K L).range) ≃*
        Group.Abelianization (Gal(L / K)) :=
    AddEquiv.toMultiplicative
      (globalNormResidueAbelianizationEquiv K L)
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- Evaluation of the topological finite-Galois norm-residue
equivalence is the previously constructed actual norm-residue
equivalence. -/
@[simp]
theorem globalNormResidueAbelianizationContinuousMulEquiv_apply
    (c :
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :
    globalNormResidueAbelianizationContinuousMulEquiv K L c =
      Additive.toMul
        (globalNormResidueAbelianizationEquiv K L
          (Additive.ofMul c)) := by
  rfl

/-- Global reciprocity for a finite Galois extension in the direction
used by the class-field correspondence:

`Gal(L / K)ᵃᵇ ≃ₜ* C_K / N_{L/K}(C_L)`. -/
noncomputable def globalReciprocityAbelianizationContinuousMulEquiv :
    Group.Abelianization (Gal(L / K)) ≃ₜ*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  (globalNormResidueAbelianizationContinuousMulEquiv K L).symm

/-- Evaluation in the reciprocity direction is exactly the inverse
actual finite-Galois norm-residue map. -/
@[simp]
theorem globalReciprocityAbelianizationContinuousMulEquiv_apply
    (σ : Group.Abelianization (Gal(L / K))) :
    globalReciprocityAbelianizationContinuousMulEquiv K L σ =
      Additive.toMul
        ((globalNormResidueAbelianizationEquiv K L).symm
          (Additive.ofMul σ)) := by
  rfl

/-- The native quotient projection
`C_K → C_K / N_{L/K}(C_L)` as a continuous homomorphism. -/
noncomputable def
    ideleClassNormAbelianizationQuotientContinuousMonoidHom :
    IdeleClassGroup K →ₜ*
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range) :=
  { QuotientGroup.mk'
      (_root_.ideleClassNorm K L).range with
    continuous_toFun := QuotientGroup.continuous_mk }

/-- The global norm-residue symbol
`C_K → Gal(L / K)ᵃᵇ` as a continuous homomorphism in the natural
idele-class and finite Krull quotient topologies. -/
noncomputable def
    globalNormResidueAbelianizationContinuousMonoidHom :
    IdeleClassGroup K →ₜ*
      Group.Abelianization (Gal(L / K)) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
      (globalNormResidueAbelianizationContinuousMulEquiv K L)).comp
    (ideleClassNormAbelianizationQuotientContinuousMonoidHom K L)

/-- Forgetting continuity from the topological finite-Galois
norm-residue map recovers the previously constructed actual symbol. -/
@[simp]
theorem globalNormResidueAbelianizationContinuousMonoidHom_apply
    (c : IdeleClassGroup K) :
    globalNormResidueAbelianizationContinuousMonoidHom K L c =
      globalNormResidueAbelianizationMonoidHom K L c := by
  rfl

/-- The actual finite-Galois norm-residue symbol is continuous. -/
theorem globalNormResidueAbelianizationMonoidHom_continuous :
    Continuous
      (globalNormResidueAbelianizationMonoidHom K L) :=
  (globalNormResidueAbelianizationContinuousMonoidHom K L).continuous.congr
    (fun c =>
      globalNormResidueAbelianizationContinuousMonoidHom_apply
        K L c)

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Degree.PadicCyclicClosure
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Cyclic closures detected by a p-adic degree

This file isolates the topological group argument used in the
finite-place Frobenius construction.  A continuous `ℤ_p`-degree with
finite kernel detects openness of the closed subgroup generated by
any element of nonzero degree.
-/

open scoped Topology

namespace ClassFormation

noncomputable section

universe u

variable
    {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

/-- The closed subgroup topologically generated by one element. -/
def padicCyclicClosure (τ : G) : ClosedSubgroup G :=
  closedSubgroupGenerated (Set.range (fun _ : Unit => τ))

/-- The distinguished element belongs to its p-adic cyclic closure. -/
def padicCyclicClosureGenerator (τ : G) :
    padicCyclicClosure τ :=
  closedSubgroupGeneratedMap (fun _ : Unit => τ) ()

/-- A continuous p-adic degree with finite kernel makes the cyclic
closure of every element of nonzero degree open.

The degree image of the cyclic closure is compact, hence closed in
`ℤ_p`; it contains a nonzero element, hence is open.  Its relative
index in the full degree image is therefore finite.  The remaining
relative-index factor lies in the finite degree kernel. -/
theorem padicCyclicClosure_isOpen_of_degree_ne_one
    (p : ℕ) [Fact p.Prime]
    (degree : G →ₜ* Multiplicative ℤ_[p])
    [Finite degree.toMonoidHom.ker]
    (τ : G)
    (hτ : degree τ ≠ 1) :
    IsOpen ((padicCyclicClosure τ : Subgroup G) : Set G) := by
  let Γ : ClosedSubgroup G :=
    padicCyclicClosure τ
  let inclusion : Γ →ₜ* G :=
    { toMonoidHom := Γ.toSubgroup.subtype
      continuous_toFun := continuous_subtype_val }
  let restrictedDegree : Γ →ₜ* Multiplicative ℤ_[p] :=
    degree.comp inclusion
  let R : Subgroup (Multiplicative ℤ_[p]) :=
    restrictedDegree.toMonoidHom.range
  let H : AddSubgroup ℤ_[p] :=
    R.toAddSubgroup'
  have hRclosed :
      IsClosed (R : Set (Multiplicative ℤ_[p])) := by
    change
      IsClosed (Set.range restrictedDegree)
    exact
      (isCompact_range
        restrictedDegree.continuous_toFun).isClosed
  have hHclosed :
      IsClosed (H : Set ℤ_[p]) := by
    change
      IsClosed
        ((fun z : ℤ_[p] => Multiplicative.ofAdd z) ⁻¹'
          (R : Set (Multiplicative ℤ_[p])))
    exact hRclosed.preimage continuous_ofAdd
  have hHne : H ≠ ⊥ := by
    intro hbot
    let γ : Γ :=
      padicCyclicClosureGenerator τ
    have hdegreeMem :
        degree τ ∈ R := by
      exact ⟨γ, rfl⟩
    have hdegreeAddMem :
        Multiplicative.toAdd (degree τ) ∈ H := by
      rw [Subgroup.mem_toAddSubgroup']
      exact hdegreeMem
    rw [hbot] at hdegreeAddMem
    have hdegreeAddZero :
        Multiplicative.toAdd (degree τ) = 0 := by
      simpa only [AddSubgroup.mem_bot] using hdegreeAddMem
    apply hτ
    apply Multiplicative.ext
    change Multiplicative.toAdd (degree τ) = 0
    exact hdegreeAddZero
  have hHopen :
      IsOpen (H : Set ℤ_[p]) :=
    PadicInt.addSubgroup_isOpen_of_isClosed_of_ne_bot
      p H hHclosed hHne
  have hRopen :
      IsOpen (R : Set (Multiplicative ℤ_[p])) := by
    change
      IsOpen
        ((fun z : Multiplicative ℤ_[p] =>
          Multiplicative.toAdd z) ⁻¹' (H : Set ℤ_[p]))
    exact hHopen.preimage continuous_toAdd
  have hRle :
      R ≤ degree.toMonoidHom.range := by
    rintro y ⟨γ, rfl⟩
    exact ⟨γ.1, rfl⟩
  have hDegreeRangeOpen :
      IsOpen
        (degree.toMonoidHom.range :
          Set (Multiplicative ℤ_[p])) :=
    Subgroup.isOpen_mono hRle hRopen
  have hRsubgroupOpen :
      IsOpen
        (R.subgroupOf degree.toMonoidHom.range :
          Set degree.toMonoidHom.range) :=
    Subgroup.subgroupOf_isOpen
      degree.toMonoidHom.range R hRopen
  let :
      Finite
        (degree.toMonoidHom.range ⧸
          R.subgroupOf degree.toMonoidHom.range) :=
    Subgroup.quotient_finite_of_isOpen'
      degree.toMonoidHom.range
      (R.subgroupOf degree.toMonoidHom.range)
      hDegreeRangeOpen hRsubgroupOpen
  have hΓmap :
      Γ.toSubgroup.map degree.toMonoidHom = R := by
    ext z
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨⟨γ, hγ⟩, rfl⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨γ.1, γ.2, rfl⟩
  have htopmap :
      (⊤ : Subgroup G).map degree.toMonoidHom =
        degree.toMonoidHom.range := by
    ext z
    constructor
    · rintro ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, Subgroup.mem_top g, rfl⟩
  have himage :
      (Γ.toSubgroup.map degree.toMonoidHom).relIndex
          ((⊤ : Subgroup G).map degree.toMonoidHom) ≠ 0 := by
    rw [hΓmap, htopmap, Subgroup.relIndex]
    exact Subgroup.index_ne_zero_of_finite
  let T : Subgroup G :=
    (⊤ : Subgroup G) ⊓ degree.toMonoidHom.ker
  let toKernel : T → degree.toMonoidHom.ker :=
    fun x => ⟨x.1, x.2.2⟩
  let : Finite T :=
    Finite.of_injective toKernel (by
      intro x y hxy
      apply Subtype.ext
      simpa [toKernel] using
        congrArg (fun z : degree.toMonoidHom.ker => (z : G)) hxy)
  have hkernel :
      (Γ.toSubgroup ⊓ degree.toMonoidHom.ker).relIndex
          ((⊤ : Subgroup G) ⊓ degree.toMonoidHom.ker) ≠ 0 := by
    rw [Subgroup.relIndex]
    change
      ((Γ.toSubgroup ⊓ degree.toMonoidHom.ker).subgroupOf T).index ≠ 0
    exact Subgroup.index_ne_zero_of_finite
  have hrel :
      Γ.toSubgroup.relIndex (⊤ : Subgroup G) ≠ 0 := by
    rw [
      relIndex_eq_map_relIndex_mul_inf_ker_relIndex
        degree.toMonoidHom le_top]
    exact Nat.mul_ne_zero himage hkernel
  have hindex : Γ.toSubgroup.index ≠ 0 := by
    simpa only [Subgroup.relIndex_top_right] using hrel
  let : Γ.toSubgroup.FiniteIndex :=
    ⟨hindex⟩
  exact
    Γ.toSubgroup.isOpen_of_isClosed_of_finiteIndex
      Γ.isClosed'

omit [CompactSpace G] in
/-- On the cyclic closure of an element whose finite coordinate has
`p`-power order and whose `p`-adic degree is a positive integer, the
`p`-adic degree is injective.

The proof uses one carefully chosen open neighborhood.  If a limit of
integral powers has trivial `p`-adic degree, approximate it by a power
whose degree lies in `(n * p^m)ℤ_p`.  Cancellation of the nonzero
integer `n` forces the exponent to be divisible by `p^m`, so its finite
coordinate is trivial as well. -/
theorem padicCyclicClosure_degree_injective_of_primePower_finiteCoordinate
    {Q : Type*} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (p : ℕ) [Fact p.Prime]
    (finiteCoordinate : G →ₜ* Q)
    (degree : G →ₜ* Multiplicative ℤ_[p])
    (hjoint :
      Function.Injective
        (fun g : G => (finiteCoordinate g, degree g)))
    (γ : G)
    (m n : ℕ)
    (hn : 0 < n)
    (hfinite : (finiteCoordinate γ) ^ (p ^ m) = 1)
    (hdegree :
      degree γ =
        (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n) :
    Function.Injective
      ((degree.toMonoidHom.comp
        (padicCyclicClosure γ).toSubgroup.subtype) :
        padicCyclicClosure γ →
          Multiplicative ℤ_[p]) := by
  let Γ : ClosedSubgroup G :=
    padicCyclicClosure γ
  let inclusion : Γ.toSubgroup →ₜ* G :=
    { toMonoidHom := Γ.toSubgroup.subtype
      continuous_toFun := continuous_subtype_val }
  let restrictedDegree :
      Γ.toSubgroup →ₜ* Multiplicative ℤ_[p] :=
    degree.comp inclusion
  have hkernel :
      ∀ z : Γ.toSubgroup,
        restrictedDegree z = 1 →
          z = 1 := by
    intro z hzdegree
    let c : ℕ :=
      n * p ^ m
    let J : AddSubgroup ℤ_[p] :=
      (Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p])).toAddSubgroup
    have hcne : c ≠ 0 := by
      exact
        Nat.mul_ne_zero (Nat.ne_of_gt hn)
          (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    have hJrange :
        (J : Set ℤ_[p]) =
          Set.range (fun a : ℤ_[p] => a * (c : ℤ_[p])) := by
      ext x
      constructor
      · intro hx
        change
          x ∈ Ideal.span
            ({(c : ℤ_[p])} : Set ℤ_[p]) at hx
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨a, rfl⟩ := hx
        exact ⟨a, mul_comm _ _⟩
      · rintro ⟨a, rfl⟩
        change
          a * (c : ℤ_[p]) ∈
            Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p])
        rw [Ideal.mem_span_singleton]
        exact ⟨a, mul_comm _ _⟩
    have hJclosed : IsClosed (J : Set ℤ_[p]) := by
      rw [hJrange]
      exact
        (isCompact_range
          (continuous_id.mul continuous_const)).isClosed
    have hJne : J ≠ ⊥ := by
      intro hbot
      have hcMem : (c : ℤ_[p]) ∈ J := by
        change
          (c : ℤ_[p]) ∈
            Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p])
        exact Ideal.subset_span (by simp)
      rw [hbot] at hcMem
      have hc0 : (c : ℤ_[p]) = 0 := by
        simpa only [AddSubgroup.mem_bot] using hcMem
      have hc0' : c = 0 := by
        exact_mod_cast hc0
      exact hcne hc0'
    have hJopen : IsOpen (J : Set ℤ_[p]) :=
      PadicInt.addSubgroup_isOpen_of_isClosed_of_ne_bot
        p J hJclosed hJne
    let O : Set G :=
      finiteCoordinate ⁻¹' {finiteCoordinate z.1} ∩
        (fun g : G =>
          Multiplicative.toAdd (degree g)) ⁻¹'
            (J : Set ℤ_[p])
    have hOopen : IsOpen O := by
      exact
        ((isOpen_discrete
          ({finiteCoordinate z.1} : Set Q)).preimage
            finiteCoordinate.continuous_toFun).inter
          (hJopen.preimage
            (continuous_toAdd.comp
              degree.continuous_toFun))
    have hzO : z.1 ∈ O := by
      refine ⟨rfl, ?_⟩
      change
        Multiplicative.toAdd (restrictedDegree z) ∈ J
      rw [hzdegree]
      exact J.zero_mem
    have hzclosure :
        z.1 ∈
          closure
            (((Subgroup.closure
              (Set.range (fun _ : Unit => γ))) :
                Subgroup G) :
              Set G) := by
      exact z.2
    obtain ⟨y, hyO, hyGenerated⟩ :=
      mem_closure_iff.mp hzclosure O hOopen hzO
    have hrange :
        Set.range (fun _ : Unit => γ) =
          ({γ} : Set G) := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        simp
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        exact ⟨(), hx.symm⟩
    have hyZPowers :
        y ∈ Subgroup.zpowers γ := by
      rw [Subgroup.zpowers_eq_closure, ← hrange]
      exact hyGenerated
    obtain ⟨k, hk⟩ :=
      Subgroup.mem_zpowers_iff.mp hyZPowers
    have hyJ :
        Multiplicative.toAdd (degree y) ∈ J :=
      hyO.2
    have hyJ' :
        (k : ℤ_[p]) * (n : ℤ_[p]) ∈ J := by
      rw [← hk, map_zpow, hdegree] at hyJ
      simpa using hyJ
    change
      (k : ℤ_[p]) * (n : ℤ_[p]) ∈
        Ideal.span ({(c : ℤ_[p])} : Set ℤ_[p]) at hyJ'
    rw [Ideal.mem_span_singleton] at hyJ'
    obtain ⟨a, ha⟩ := hyJ'
    have hnZ : (n : ℤ_[p]) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    have hcancel :
        a * (p : ℤ_[p]) ^ m =
          (k : ℤ_[p]) := by
      apply mul_left_cancel₀ hnZ
      calc
        (n : ℤ_[p]) *
            (a * (p : ℤ_[p]) ^ m) =
            a * (c : ℤ_[p]) := by
              simp only [c, Nat.cast_mul, Nat.cast_pow]
              ring
        _ = (k : ℤ_[p]) * (n : ℤ_[p]) := by
          simpa [mul_comm] using ha.symm
        _ = (n : ℤ_[p]) * (k : ℤ_[p]) := mul_comm _ _
    have hkSpan :
        (k : ℤ_[p]) ∈
          Ideal.span
            ({(p : ℤ_[p]) ^ m} : Set ℤ_[p]) := by
      rw [Ideal.mem_span_singleton]
      exact ⟨a, by simpa [mul_comm] using hcancel.symm⟩
    have hkMod :
        PadicInt.toZModPow m (k : ℤ_[p]) = 0 := by
      rw [← PadicInt.ker_toZModPow m,
        RingHom.mem_ker] at hkSpan
      exact hkSpan
    have hkMod' :
        (k : ZMod (p ^ m)) = 0 := by
      simpa only [map_intCast] using hkMod
    have hkdiv :
        ((p ^ m : ℕ) : ℤ) ∣ k :=
      (CharP.intCast_eq_zero_iff
        (ZMod (p ^ m)) (p ^ m) k).1 hkMod'
    obtain ⟨l, hl⟩ := hkdiv
    have hfinitePower :
        finiteCoordinate y = 1 := by
      rw [← hk, map_zpow, hl]
      calc
        finiteCoordinate γ ^
              (((p ^ m : ℕ) : ℤ) * l) =
            (finiteCoordinate γ ^
              ((p ^ m : ℕ) : ℤ)) ^ l := by
                rw [zpow_mul]
        _ = 1 := by
          rw [zpow_natCast, hfinite, one_zpow]
    have hzfinite :
        finiteCoordinate z.1 = 1 := by
      exact hyO.1.symm.trans hfinitePower
    have hzG : z.1 = (1 : G) := by
      apply hjoint
      apply Prod.ext
      · simpa only [map_one] using hzfinite
      · have hzdegree' : degree z.1 = 1 := by
          dsimp [restrictedDegree, inclusion] at hzdegree
          exact hzdegree
        simpa only [map_one] using hzdegree'
    exact Subtype.ext hzG
  intro x y hxy
  have hxy' : restrictedDegree x = restrictedDegree y := by
    change degree (x : G) = degree (y : G)
    change degree (x : G) = degree (y : G) at hxy
    exact hxy
  have hquotient :
      restrictedDegree (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy', mul_inv_cancel]
  have hunit :
      x * y⁻¹ = 1 :=
    hkernel (x * y⁻¹) hquotient
  exact mul_inv_eq_one.mp hunit

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Degree.All
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Degree and valuation data

Focused aggregate for abstract fields, normalized degrees, Frobenius, norms, prime elements, and
valuation laws used by class formations.
-/

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.ClassField
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The abstract class-field correspondence

This file gives the inverse direction of the finite abelian classification:
a norm-open subgroup produces its class field.  The construction is the
inverse of the order isomorphism proved by abstract class field theory, so
the defining norm-subgroup equality and the two lattice formulas are
consequences rather than extra assumptions.
-/

noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteAbelianSubextension

variable {D : DegreeData G} {A : Rep ℤ G}

/-- The class field belonging to a norm-open subgroup. -/
noncomputable def classField
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (N : NormOpenAddSubgroup A K.field) :
    FiniteAbelianSubextension K.field :=
  (normSubgroupOrderIso v hcf K).symm (OrderDual.toDual N)

/-- The norm subgroup of the class field of `N` is `N`. -/
@[simp]
theorem classField_normSubgroup
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (N : NormOpenAddSubgroup A K.field) :
    (classField v hcf K N).normSubgroup A = N.1 := by
  calc
    (classField v hcf K N).normSubgroup A =
        (OrderDual.ofDual
          (normSubgroupOrderIso v hcf K (classField v hcf K N))).1 := by
            exact (normSubgroupOrderIso_apply
              v hcf K (classField v hcf K N)).symm
    _ = N.1 := by
      simp [classField]

/-- Taking the class field is inverse to taking the norm subgroup. -/
@[simp]
theorem classField_normSubgroupMap
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L : FiniteAbelianSubextension K.field) :
    classField v hcf K (normSubgroupMap A L) = L := by
  change (normSubgroupOrderIso v hcf K).symm
      (normSubgroupOrderIso v hcf K L) = L
  exact (normSubgroupOrderIso v hcf K).symm_apply_apply L

/-- Characterization of the unique class field having norm subgroup `N`. -/
theorem eq_classField_iff_normSubgroup_eq
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L : FiniteAbelianSubextension K.field)
    (N : NormOpenAddSubgroup A K.field) :
    L = classField v hcf K N ↔ L.normSubgroup A = N.1 := by
  constructor
  · rintro rfl
    exact classField_normSubgroup v hcf K N
  · intro h
    apply normSubgroupMap_injective v hcf K
    apply Subtype.ext
    simpa using h

/-- Inclusion of class fields is reverse inclusion of their defining norm
subgroups. -/
theorem classField_le_classField_iff
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (N₁ N₂ : NormOpenAddSubgroup A K.field) :
    classField v hcf K N₁ ≤ classField v hcf K N₂ ↔ N₂.1 ≤ N₁.1 := by
  rw [le_iff_normSubgroup_le v hcf K]
  simp

/-- A finite abelian extension lies in the class field of `N` exactly when
its norm subgroup contains `N`. -/
theorem le_classField_iff
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L : FiniteAbelianSubextension K.field)
    (N : NormOpenAddSubgroup A K.field) :
    L ≤ classField v hcf K N ↔ N.1 ≤ L.normSubgroup A := by
  rw [le_iff_normSubgroup_le v hcf K]
  simp

/-- The class field of `N` lies in `L` exactly when the norm subgroup of
`L` lies in `N`. -/
theorem classField_le_iff
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (N : NormOpenAddSubgroup A K.field)
    (L : FiniteAbelianSubextension K.field) :
    classField v hcf K N ≤ L ↔ L.normSubgroup A ≤ N.1 := by
  rw [le_iff_normSubgroup_le v hcf K]
  simp

/-- Intersection of two norm-open subgroups, with its openness produced
from finite Galois norm neighbourhoods. -/
def normOpenInf
    (K : FiniteAbstractField G)
    (N₁ N₂ : NormOpenAddSubgroup A K.field) :
    NormOpenAddSubgroup A K.field := by
  refine ⟨N₁.1 ⊓ N₂.1, ?_⟩
  rw [normTopology_addSubgroup_isOpen_iff]
  obtain ⟨E₁, hE₁⟩ :=
    (normTopology_addSubgroup_isOpen_iff A K.field N₁.1).1 N₁.2
  obtain ⟨E₂, hE₂⟩ :=
    (normTopology_addSubgroup_isOpen_iff A K.field N₂.1).1 N₂.2
  refine ⟨E₁.compositum E₂, le_inf ?_ ?_⟩
  · exact (FiniteGaloisSubextension.normSubgroup_compositum_le_left
      A E₁ E₂).trans hE₁
  · exact (FiniteGaloisSubextension.normSubgroup_compositum_le_right
      A E₁ E₂).trans hE₂

/-- Product of two norm-open subgroups, with openness produced by either
of its open factors. -/
def normOpenSup
    (K : FiniteAbstractField G)
    (N₁ N₂ : NormOpenAddSubgroup A K.field) :
    NormOpenAddSubgroup A K.field := by
  refine ⟨N₁.1 ⊔ N₂.1, ?_⟩
  rw [normTopology_addSubgroup_isOpen_iff]
  obtain ⟨E₁, hE₁⟩ :=
    (normTopology_addSubgroup_isOpen_iff A K.field N₁.1).1 N₁.2
  exact ⟨E₁, hE₁.trans le_sup_left⟩

@[simp]
theorem normOpenInf_val
    (K : FiniteAbstractField G)
    (N₁ N₂ : NormOpenAddSubgroup A K.field) :
    (normOpenInf K N₁ N₂).1 = N₁.1 ⊓ N₂.1 :=
  rfl

@[simp]
theorem normOpenSup_val
    (K : FiniteAbstractField G)
    (N₁ N₂ : NormOpenAddSubgroup A K.field) :
    (normOpenSup K N₁ N₂).1 = N₁.1 ⊔ N₂.1 :=
  rfl

/-- The class field of an intersection of norm groups is the compositum of
the two class fields. -/
theorem classField_normOpenInf
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (N₁ N₂ : NormOpenAddSubgroup A K.field) :
    classField (D := D) v hcf K (normOpenInf K N₁ N₂) =
      (classField (D := D) v hcf K N₁).compositum
        (classField (D := D) v hcf K N₂) := by
  apply normSubgroupMap_injective (D := D) v hcf K
  apply Subtype.ext
  rw [normSubgroupMap_val, normSubgroupMap_val,
    normSubgroup_compositum (D := D) v hcf K,
    classField_normSubgroup (D := D) v hcf K,
    classField_normSubgroup (D := D) v hcf K,
    classField_normSubgroup (D := D) v hcf K]
  rfl

/-- The class field of a product of norm groups is the intersection of the
two class fields. -/
theorem classField_normOpenSup
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (N₁ N₂ : NormOpenAddSubgroup A K.field) :
    classField (D := D) v hcf K (normOpenSup K N₁ N₂) =
      (classField (D := D) v hcf K N₁).intersection
        (classField (D := D) v hcf K N₂) := by
  apply normSubgroupMap_injective (D := D) v hcf K
  apply Subtype.ext
  rw [normSubgroupMap_val, normSubgroupMap_val,
    normSubgroup_intersection (D := D) v hcf K,
    classField_normSubgroup (D := D) v hcf K,
    classField_normSubgroup (D := D) v hcf K,
    classField_normSubgroup (D := D) v hcf K]
  rfl

end FiniteAbelianSubextension
end ClassFormation

end

end
