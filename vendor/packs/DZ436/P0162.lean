-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0159
public import DZ436.P0155
public import DZ436.P0152

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldConstruction
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Construction of a closed finite-index class field

This leaf fixes the finite Galois norm neighbourhood, abstract subextension,
and canonical fixed-field presentation attached to a closed finite-index
idèle-class subgroup. Norm-range and reciprocity statements live in later
leaves so their elaboration environments do not remain resident here.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- The concrete finite Galois norm neighbourhood used to construct
the class field of `H`. -/
noncomputable abbrev closedFiniteIndexClassFieldNormAmbient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  closedFiniteIndexNormAmbient (K := K) H hclosed

/-- The named norm-neighbourhood containment used by the selected
ordinary class-field construction. -/
theorem closedFiniteIndexClassFieldNormAmbient_normRange_le
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (_root_.ideleClassNorm K
      (closedFiniteIndexClassFieldNormAmbient
        (K := K) H hclosed)).range ≤ H := by
  simpa only [closedFiniteIndexClassFieldNormAmbient] using
    (closedFiniteIndexSubgroup_has_finiteGaloisNormNeighborhood
      (K := K) H hclosed)

/-- The compatible abstract base subgroup used by the selected class
field of `H`. -/
noncomputable abbrev closedFiniteIndexClassFieldBaseSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :=
  numberFieldTowerBaseSubgroup K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)

/-- A reducible finite-abstract-field package whose field projection is
definitionally the selected base subgroup.  Keeping this presentation
transparent avoids dependent quotient transports through the opaque tower
package in reciprocity consumers. -/
noncomputable abbrev
    closedFiniteIndexClassFieldReciprocityFiniteAbstractField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ClassFormation.FiniteAbstractField
      (SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ) :=
  numberFieldTowerReciprocityFiniteAbstractField K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)

/-- The finite abelian subextension selected by a closed finite-index
idèle-class subgroup. -/
noncomputable abbrev closedFiniteIndexClassFieldSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ClassFormation.FiniteAbelianSubextension
      (closedFiniteIndexClassFieldBaseSubgroup
        (K := K) H hclosed) :=
  ordinaryNormClassFieldSubextension K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed) H
    (closedFiniteIndexClassFieldNormAmbient_normRange_le
      (K := K) H hclosed)

/-- The canonical fixed-field copy of the original number field used
by the selected class field of `H`. -/
noncomputable abbrev closedFiniteIndexClassFieldBase
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  ordinaryNormClassFieldBase K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)

/-- The actual finite abelian class field selected by `H`. -/
noncomputable abbrev closedFiniteIndexClassField
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] : Type :=
  ordinaryNormClassFieldExtension K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed) H
    (closedFiniteIndexClassFieldNormAmbient_normRange_le
      (K := K) H hclosed)

/-- The canonical equivalence from the original number field to the
fixed-field base of its selected class field. -/
noncomputable abbrev closedFiniteIndexClassFieldBaseEquiv
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    K ≃ₐ[ℚ]
      closedFiniteIndexClassFieldBase
        (K := K) H hclosed :=
  ordinaryNormClassFieldBaseEquiv K
    (closedFiniteIndexClassFieldNormAmbient
      (K := K) H hclosed)
end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldNormRange
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Norm range over the canonical fixed-field base

This leaf compares the selected abstract norm subgroup with the actual
idèle-class norm range over the canonical fixed-field base.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- Opaque bridge from multiplicative subgroup transport to its additive
presentation.  Keeping this generic prevents concrete fixed-field endpoints
from being unfolded by `rw` while comparing the two presentations. -/
private theorem subgroup_map_toAddSubgroup_mulEquiv
    {G G₂ : Type*} [Group G] [Group G₂]
    (S : Subgroup G) (e : G ≃* G₂) :
    (S.map e.toMonoidHom).toAddSubgroup =
      S.toAddSubgroup.map
        (MulEquiv.toAdditive e).toAddMonoidHom := by
  exact (MonoidHom.coe_toAdditive_map e.toMonoidHom S).symm

/-- The idèle-class transport attached to the selected base equivalence.
Naming this endpoint once keeps the fixed-field instance tower out of
downstream definitional-equality checks. -/
 noncomputable def closedFiniteIndexClassFieldIdeleClassEquiv
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IdeleClassGroup K ≃*
      IdeleClassGroup
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed) :=
  ideleClassCongr
    (closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed)

/-- Additive form of the selected class-field norm-range computation, with
the concrete idèle-class endpoint hidden behind one typed definition. -/
private theorem closedFiniteIndexClassField_ideleClassNorm_range_toAddSubgroup
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (_root_.ideleClassNorm
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range.toAddSubgroup =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (closedFiniteIndexClassFieldIdeleClassEquiv
            (K := K) H hclosed)).toAddMonoidHom := by
  simpa only [closedFiniteIndexClassFieldIdeleClassEquiv,
    closedFiniteIndexClassField,
    closedFiniteIndexClassFieldBase,
    closedFiniteIndexClassFieldBaseEquiv] using
    (ordinaryNormClassField_ideleClassNorm_range K
      (closedFiniteIndexClassFieldNormAmbient
        (K := K) H hclosed) H
      (closedFiniteIndexClassFieldNormAmbient_normRange_le
        (K := K) H hclosed))

/-- The represented abstract norm subgroup as the same named actual norm
range.  This wrapper uses the lightweight named-field API, avoiding the
dependent `letI` tower in the raw fixed-field comparison theorem. -/
private theorem
    ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassField_eq_range
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      (_root_.ideleClassNorm
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range.toAddSubgroup := by
  simpa only [closedFiniteIndexClassFieldBaseSubgroup,
    closedFiniteIndexClassFieldBase,
    closedFiniteIndexClassField] using
    (ordinaryIdeleClassNormSubgroup_eq_namedNormRange
      (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
        (K := K) H hclosed)
      (closedFiniteIndexClassFieldSubextension
        (K := K) H hclosed))

/-- Over the canonical fixed-field base, the determinant-norm range of
the selected class field is the transport of `H`. -/
theorem closedFiniteIndexClassField_ideleClassNorm_range_over_base
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (_root_.ideleClassNorm
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range =
      H.map
        (ideleClassCongr
          (closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed)).toMonoidHom := by
  change
    (_root_.ideleClassNorm
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range =
      H.map
        (closedFiniteIndexClassFieldIdeleClassEquiv
          (K := K) H hclosed).toMonoidHom
  apply
    (Subgroup.toAddSubgroup :
      Subgroup
          (IdeleClassGroup
            (closedFiniteIndexClassFieldBase
              (K := K) H hclosed)) ≃o
        AddSubgroup
          (Additive
            (IdeleClassGroup
            (closedFiniteIndexClassFieldBase
                (K := K) H hclosed)))).injective
  calc
    (_root_.ideleClassNorm
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range.toAddSubgroup =
        H.toAddSubgroup.map
          (MulEquiv.toAdditive
            (closedFiniteIndexClassFieldIdeleClassEquiv
              (K := K) H hclosed)).toAddMonoidHom :=
      closedFiniteIndexClassField_ideleClassNorm_range_toAddSubgroup
        (K := K) H hclosed
    _ =
        (H.map
          (closedFiniteIndexClassFieldIdeleClassEquiv
            (K := K) H hclosed).toMonoidHom).toAddSubgroup :=
      (subgroup_map_toAddSubgroup_mulEquiv H
        (closedFiniteIndexClassFieldIdeleClassEquiv
          (K := K) H hclosed)).symm

/-- The selected subextension is a literal preimage of the transported
closed finite-index subgroup under the ordinary norm-subgroup
correspondence. -/
theorem
    ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassFieldSubextension
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (ideleClassCongr
            (closedFiniteIndexClassFieldBaseEquiv
              (K := K) H hclosed))).toAddMonoidHom := by
  change
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
      H.toAddSubgroup.map
        (MulEquiv.toAdditive
          (closedFiniteIndexClassFieldIdeleClassEquiv
            (K := K) H hclosed)).toAddMonoidHom
  calc
    ordinaryIdeleClassNormSubgroup
        (closedFiniteIndexClassFieldReciprocityFiniteAbstractField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldSubextension
          (K := K) H hclosed) =
        (_root_.ideleClassNorm
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range.toAddSubgroup :=
      ordinaryIdeleClassNormSubgroup_closedFiniteIndexClassField_eq_range
        (K := K) H hclosed
    _ =
        H.toAddSubgroup.map
          (MulEquiv.toAdditive
            (closedFiniteIndexClassFieldIdeleClassEquiv
              (K := K) H hclosed)).toAddMonoidHom :=
      closedFiniteIndexClassField_ideleClassNorm_range_toAddSubgroup
        (K := K) H hclosed
end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldOriginalField
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Transport to the original number field

This leaf installs the original-field algebra tower and transports the
canonical norm-range computation back to the original idèle class group.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- The canonical fixed-field copy, regarded as an algebra over the
original number field. -/
noncomputable instance closedFiniteIndexClassFieldBaseAlgebraOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Algebra K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed) :=
  (closedFiniteIndexClassFieldBaseEquiv
    (K := K) H hclosed).toRingHom.toAlgebra

/-- The base-field identification as an equivalence of algebras over
the original number field. -/
noncomputable def closedFiniteIndexClassFieldBaseEquivOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    K ≃ₐ[K]
      closedFiniteIndexClassFieldBase
        (K := K) H hclosed :=
  AlgEquiv.ofRingEquiv
    (f := (closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed).toRingEquiv)
    (fun _ => rfl)

/-- The selected class field, regarded as an algebra over the original
number field through its canonical fixed-field copy. -/
noncomputable instance closedFiniteIndexClassFieldAlgebraOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Algebra K
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  ((algebraMap
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed)).comp
    (algebraMap K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed))).toAlgebra

/-- The scalar map into the selected class field is the canonical base
equivalence followed by fixed-field inclusion. -/
@[simp]
theorem closedFiniteIndexClassField_algebraMap_original
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (x : K) :
    algebraMap K
        (closedFiniteIndexClassField
          (K := K) H hclosed) x =
      algebraMap
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)
        (closedFiniteIndexClassFieldBaseEquiv
          (K := K) H hclosed x) :=
  rfl

noncomputable instance
    closedFiniteIndexClassFieldBaseFiniteDimensionalOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed) :=
  (closedFiniteIndexClassFieldBaseEquivOverOriginal
    (K := K) H hclosed).toLinearEquiv.finiteDimensional

noncomputable instance closedFiniteIndexClassFieldScalarTowerOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsScalarTower K
      (closedFiniteIndexClassFieldBase
        (K := K) H hclosed)
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  IsScalarTower.of_algebraMap_eq' rfl

noncomputable instance
    closedFiniteIndexClassFieldFiniteDimensionalOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    FiniteDimensional K
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  FiniteDimensional.trans K
    (closedFiniteIndexClassFieldBase
      (K := K) H hclosed)
    (closedFiniteIndexClassField
      (K := K) H hclosed)

noncomputable instance closedFiniteIndexClassFieldIsGaloisOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsGalois K
      (closedFiniteIndexClassField
        (K := K) H hclosed) := by
  let e :=
    closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed
  apply IsGalois.of_equiv_equiv
    (F := closedFiniteIndexClassFieldBase
      (K := K) H hclosed)
    (E := closedFiniteIndexClassField
      (K := K) H hclosed)
    (f := e.symm.toRingEquiv)
    (g := RingEquiv.refl
      (closedFiniteIndexClassField
        (K := K) H hclosed))
  apply RingHom.ext
  intro x
  calc
    ((algebraMap K
        (closedFiniteIndexClassField
          (K := K) H hclosed)).comp e.symm.toRingEquiv) x =
        algebraMap K
          (closedFiniteIndexClassField
            (K := K) H hclosed) (e.symm x) := rfl
    _ = algebraMap
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)
          (closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed (e.symm x)) :=
      closedFiniteIndexClassField_algebraMap_original
        (K := K) H hclosed (e.symm x)
    _ = algebraMap
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed) x := by
      simpa only [e] using
        congrArg
          (algebraMap
            (closedFiniteIndexClassFieldBase
              (K := K) H hclosed)
            (closedFiniteIndexClassField
              (K := K) H hclosed))
          ((closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed).apply_symm_apply x)
    _ = ((RingEquiv.refl
          (closedFiniteIndexClassField
            (K := K) H hclosed)).toRingHom.comp
        (algebraMap
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed))) x := rfl

noncomputable instance
    closedFiniteIndexClassFieldIsAbelianGaloisOverOriginal
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    IsAbelianGalois K
      (closedFiniteIndexClassField
        (K := K) H hclosed) :=
  IsAbelianGalois.of_base_equiv
    (closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed).toRingEquiv
    (closedFiniteIndexClassField_algebraMap_original
      (K := K) H hclosed)

/-- The selected class field has determinant-norm range exactly `H`
in the idèle class group of the original number field. -/
theorem closedFiniteIndexClassField_ideleClassNorm_range
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    (_root_.ideleClassNorm K
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range = H := by
  let e :=
    closedFiniteIndexClassFieldBaseEquiv
      (K := K) H hclosed
  let g := (ideleClassCongr e).toMonoidHom
  have hCanonical :
      (_root_.ideleClassNorm
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range =
        H.map g := by
    simpa only [e, g] using
      (closedFiniteIndexClassField_ideleClassNorm_range_over_base
        (K := K) H hclosed)
  apply
    Subgroup.map_injective
      (f := g) (ideleClassCongr e).injective
  calc
    ((_root_.ideleClassNorm K
      (closedFiniteIndexClassField
        (K := K) H hclosed)).range).map g =
        (_root_.ideleClassNorm
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range := by
      exact
        ordinaryIdeleClassNorm_range_map_congrOfAlgEquiv
          e
          (AlgEquiv.refl
            (R := ℚ)
            (A₁ := closedFiniteIndexClassField
              (K := K) H hclosed))
          (fun x => by
            exact closedFiniteIndexClassField_algebraMap_original
              (K := K) H hclosed x)
    _ = H.map g := hCanonical
end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Degree
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Degree of a closed finite-index class field

This leaf derives the degree of the selected class field from its exact
idèle-class norm range.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- The degree of the selected class field over the original number
field is the index of its defining idèle-class subgroup. -/
theorem closedFiniteIndexClassField_finrank_eq_index
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Module.finrank K
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
      H.index := by
  calc
    Module.finrank K
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
        (_root_.ideleClassNorm K
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range.index :=
      (ideleClassNorm_index_eq_finrank_abelian K
        (closedFiniteIndexClassField
          (K := K) H hclosed)).symm
    _ = H.index :=
      congrArg Subgroup.index
        (closedFiniteIndexClassField_ideleClassNorm_range
          (K := K) H hclosed)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.QuotientTransport
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Continuous transport between equal quotient groups

Equality of normal subgroups identifies their quotient groups with the same
native quotient topology.  Eliminating the equality therefore gives the
continuous multiplicative equivalence directly; no discrete-topology
instances or domain-specific class-field tower are required.
-/

noncomputable section

namespace QuotientGroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Equal normal subgroups induce a continuous multiplicative equivalence
between their quotient groups with their native quotient topologies. -/
noncomputable def quotientContinuousMulEquivOfEq
    {N H : Subgroup G} [N.Normal] [H.Normal]
    (h : N = H) :
    G ⧸ N ≃ₜ* G ⧸ H := by
  subst H
  exact ContinuousMulEquiv.refl _

/-- Forgetting topology from `quotientContinuousMulEquivOfEq` recovers the
canonical multiplicative equivalence induced by the same equality. -/
@[simp]
theorem quotientContinuousMulEquivOfEq_apply
    {N H : Subgroup G} [N.Normal] [H.Normal]
    (h : N = H) (x : G ⧸ N) :
    quotientContinuousMulEquivOfEq h x =
      QuotientGroup.quotientMulEquivOfEq h x := by
  subst H
  refine QuotientGroup.induction_on x ?_
  intro g
  exact
    (QuotientGroup.quotientMulEquivOfEq_mk
      (G := G) (M := N) (N := N) rfl g).symm

end QuotientGroup

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.Construction
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Continuous closed finite-index class-field reciprocity

The final equivalence composes finite global reciprocity with the generic
continuous transport induced by the exact norm-range equality.  Equality
elimination preserves the native quotient topology, so no discrete topology
instances are reconstructed here.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

/-- Canonical class-group commutativity supplies normality for the two quotients. -/
theorem closedFiniteIndexTopologicalClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] closedFiniteIndexTopologicalClassGroupIsMulCommutative

variable {K : Type} [Field K] [NumberField K]

/-- Global reciprocity for the selected class field as a homeomorphic
multiplicative equivalence `Gal(L / K) ≃ₜ* C_K / H`. -/
noncomputable def
    closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Gal((closedFiniteIndexClassField
          (K := K) H hclosed) / K) ≃ₜ*
      IdeleClassGroup K ⧸ H :=
  (globalReciprocityContinuousMulEquiv K
    (closedFiniteIndexClassField
      (K := K) H hclosed)).trans
      (QuotientGroup.quotientContinuousMulEquivOfEq
        (closedFiniteIndexClassField_ideleClassNorm_range
          (K := K) H hclosed))

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.EvaluationValue
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Named value of closed finite-index reciprocity

The expanded inverse norm-residue expression is kept behind one reducible
value provider.  Public evaluation statements can therefore mention the
selected class-field instance tower once while remaining definitionally
equivalent to the historical formula.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

/-- Canonical class-group commutativity supplies normality for norm-range transport. -/
theorem closedFiniteIndexEvaluationValueClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] closedFiniteIndexEvaluationValueClassGroupIsMulCommutative

variable {K : Type} [Field K] [NumberField K]

/-- The quotient value prescribed by inverse global norm-residue reciprocity
for a Galois element of the selected closed finite-index class field. -/
noncomputable abbrev closedFiniteIndexClassFieldReciprocityValue
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (σ : Gal((closedFiniteIndexClassField
      (K := K) H hclosed) / K)) :
    IdeleClassGroup K ⧸ H :=
  QuotientGroup.quotientMulEquivOfEq
      (closedFiniteIndexClassField_ideleClassNorm_range
        (K := K) H hclosed)
    (Additive.toMul
      ((globalNormResidueEquiv K
          (closedFiniteIndexClassField
            (K := K) H hclosed)).symm
        (Additive.ofMul σ)))

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.EvaluationCore
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Generic evaluation core for transported reciprocity

This theorem works for an arbitrary finite abelian extension and subgroup
equality.  It proves the composition formula once without unfolding a
domain-specific selected-field construction.
-/

open scoped IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

/-- Canonical class-group commutativity supplies normality in the transport formula. -/
theorem closedFiniteIndexEvaluationCoreClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] closedFiniteIndexEvaluationCoreClassGroupIsMulCommutative

variable
    {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]

/-- Evaluation of global reciprocity after continuous transport along an
equality between the actual norm range and a target subgroup. -/
theorem globalReciprocityContinuousMulEquiv_trans_quotientOfEq_apply
    (H : Subgroup (IdeleClassGroup K))
    (hNorm : (_root_.ideleClassNorm K L).range = H)
    (σ : Gal(L / K)) :
    ((globalReciprocityContinuousMulEquiv K L).trans
      (QuotientGroup.quotientContinuousMulEquivOfEq hNorm)) σ =
      QuotientGroup.quotientMulEquivOfEq hNorm
        (Additive.toMul
          ((globalNormResidueEquiv K L).symm
            (Additive.ofMul σ))) := by
  calc
    _ = QuotientGroup.quotientContinuousMulEquivOfEq hNorm
        (globalReciprocityContinuousMulEquiv K L σ) := rfl
    _ = QuotientGroup.quotientMulEquivOfEq hNorm
        (globalReciprocityContinuousMulEquiv K L σ) :=
      QuotientGroup.quotientContinuousMulEquivOfEq_apply _ _
    _ = _ :=
      congrArg
        (QuotientGroup.quotientMulEquivOfEq hNorm)
        (globalReciprocityContinuousMulEquiv_apply K L σ)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.Evaluation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Evaluation of continuous closed finite-index reciprocity

The public theorem uses the named reducible value provider and specializes
the generic transported-reciprocity calculation.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable {K : Type} [Field K] [NumberField K]

/-- Evaluation of the selected class-field equivalence is the named inverse
global norm-residue value in the quotient by the defining subgroup. -/
@[simp]
theorem
    closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient_apply
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (σ : Gal((closedFiniteIndexClassField
      (K := K) H hclosed) / K)) :
    closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient
        (K := K) H hclosed σ =
      closedFiniteIndexClassFieldReciprocityValue
        (K := K) H hclosed σ :=
  globalReciprocityContinuousMulEquiv_trans_quotientOfEq_apply
    H
    (closedFiniteIndexClassField_ideleClassNorm_range
      (K := K) H hclosed)
    σ

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Algebraic.Construction
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Underlying algebraic closed finite-index reciprocity

The algebraic equivalence is obtained by forgetting topology from the named
continuous provider.  This avoids a second specialization of the full finite
global reciprocity instance tower.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

/-- Canonical class-group commutativity supplies normality of the defining subgroup. -/
theorem closedFiniteIndexAlgebraicClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] closedFiniteIndexAlgebraicClassGroupIsMulCommutative

variable {K : Type} [Field K] [NumberField K]

/-- Global reciprocity for the selected class field, stated over the original
number field and directly modulo its defining subgroup. -/
noncomputable abbrev closedFiniteIndexClassFieldGaloisEquivNormQuotient
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Gal((closedFiniteIndexClassField
          (K := K) H hclosed) / K) ≃*
      IdeleClassGroup K ⧸ H :=
  (closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient
    (K := K) H hclosed).toMulEquiv

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Topological.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Topological reciprocity for a closed finite-index class field

This facade exports the generic norm-range transport, the continuous
reciprocity composite, and its evaluation law.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.Algebraic.Evaluation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Evaluation of algebraic closed finite-index reciprocity

Since the algebraic equivalence is definitionally the underlying
multiplicative equivalence of the continuous provider, its evaluation theorem
is inherited without reconstructing the selected class-field instance tower.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

variable {K : Type} [Field K] [NumberField K]

/-- Evaluation of the direct non-topological reciprocity equivalence. -/
@[simp]
theorem closedFiniteIndexClassFieldGaloisEquivNormQuotient_apply
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (σ : Gal((closedFiniteIndexClassField
      (K := K) H hclosed) / K)) :
    closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) H hclosed σ =
      closedFiniteIndexClassFieldReciprocityValue
        (K := K) H hclosed σ :=
  closedFiniteIndexClassFieldGaloisContinuousEquivNormQuotient_apply
    (K := K) H hclosed σ

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ClosedFiniteIndexClassFieldReciprocity.GlobalNormResidue
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norm-residue evaluation for a closed finite-index class field

This leaf proves that the selected class-field reciprocity equivalence sends
the global norm-residue symbol to the corresponding quotient class.
-/

open scoped Classical IsMulCommutative NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open Reciprocity

/-- Canonical class-group commutativity supplies normality for quotient evaluation. -/
theorem closedFiniteIndexNormResidueClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] closedFiniteIndexNormResidueClassGroupIsMulCommutative

variable {K : Type} [Field K] [NumberField K]

private theorem quotientTransport_inverse_apply
    {G A : Type*} [Group G] [Group A]
    (N H : Subgroup G) [N.Normal] [H.Normal]
    (e : Additive (G ⧸ N) ≃+ Additive A)
    (h : N = H) (c : G) :
    QuotientGroup.quotientMulEquivOfEq h
        (Additive.toMul
          (e.symm
            (e (Additive.ofMul (QuotientGroup.mk' N c))))) =
      QuotientGroup.mk' H c := by
  calc
    _ = QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul
            (Additive.ofMul (QuotientGroup.mk' N c))) :=
      congrArg
        (fun z => QuotientGroup.quotientMulEquivOfEq h
          (Additive.toMul z))
        (e.symm_apply_apply _)
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk h c

/-- Under the direct class-field reciprocity equivalence, the global
norm-residue symbol of an idèle class is its quotient class modulo
`H`. -/
@[simp]
theorem
    closedFiniteIndexClassFieldGaloisEquivNormQuotient_globalNormResidue
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex]
    (c : IdeleClassGroup K) :
    closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) H hclosed
        (globalNormResidueMonoidHom K
          (closedFiniteIndexClassField
            (K := K) H hclosed) c) =
      QuotientGroup.mk' H c := by
  have hNormResidue :
      Additive.ofMul
          (globalNormResidueMonoidHom K
            (closedFiniteIndexClassField
              (K := K) H hclosed) c) =
        globalNormResidueEquiv K
          (closedFiniteIndexClassField
            (K := K) H hclosed)
          (Additive.ofMul
            (QuotientGroup.mk'
              (_root_.ideleClassNorm K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)).range c)) :=
    congrArg (fun σ => Additive.ofMul σ)
      (globalNormResidueMonoidHom_apply K
        (closedFiniteIndexClassField
          (K := K) H hclosed) c)
  calc
    _ = QuotientGroup.quotientMulEquivOfEq
          (closedFiniteIndexClassField_ideleClassNorm_range
            (K := K) H hclosed)
          (Additive.toMul
            ((globalNormResidueEquiv K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)).symm
              (Additive.ofMul
                (globalNormResidueMonoidHom K
                  (closedFiniteIndexClassField
                    (K := K) H hclosed) c)))) :=
      closedFiniteIndexClassFieldGaloisEquivNormQuotient_apply
        (K := K) H hclosed _
    _ = QuotientGroup.quotientMulEquivOfEq
          (closedFiniteIndexClassField_ideleClassNorm_range
            (K := K) H hclosed)
          (Additive.toMul
            ((globalNormResidueEquiv K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)).symm
              (globalNormResidueEquiv K
                (closedFiniteIndexClassField
                  (K := K) H hclosed)
                (Additive.ofMul
                  (QuotientGroup.mk'
                    (_root_.ideleClassNorm K
                      (closedFiniteIndexClassField
                        (K := K) H hclosed)).range c))))) :=
      congrArg
        (fun τ =>
          QuotientGroup.quotientMulEquivOfEq
              (closedFiniteIndexClassField_ideleClassNorm_range
                (K := K) H hclosed)
            (Additive.toMul
              ((globalNormResidueEquiv K
                  (closedFiniteIndexClassField
                    (K := K) H hclosed)).symm τ)))
        hNormResidue
    _ = QuotientGroup.mk' H c :=
      quotientTransport_inverse_apply
      ((_root_.ideleClassNorm K
        (closedFiniteIndexClassField
          (K := K) H hclosed)).range)
      H
      (globalNormResidueEquiv K
        (closedFiniteIndexClassField
          (K := K) H hclosed))
      (closedFiniteIndexClassField_ideleClassNorm_range
        (K := K) H hclosed)
      c

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.HilbertClassFieldRealization
section

















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/














set_option autoImplicit false

/-!
# Actual realizations of the Hilbert class fields

The big and small Hilbert norm subgroups are closed and have finite
index.  The finite-index class-field construction therefore supplies
genuine finite abelian subextensions of the rational separable closure.
This file fixes those subextensions once and for all, names their actual
relative fixed fields, and identifies their determinant-norm ranges.

The resulting degrees are the orders of the corresponding reciprocity
quotients: the narrow class number for the big Hilbert class field and
the ordinary class number for the small Hilbert class field.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open NumberField
open Reciprocity

variable {K : Type} [Field K] [NumberField K]

/-- The big-Hilbert congruence subgroup has finite index, registered at
the realization layer where the closed finite-index construction uses it. -/
instance bigHilbertClassFieldNormSubgroupFiniteIndex :
    (bigHilbertClassFieldNormSubgroup (K := K)).FiniteIndex := by
  unfold bigHilbertClassFieldNormSubgroup
  infer_instance

/-- The concrete finite Galois norm neighbourhood used to realize the
big Hilbert class field. -/
noncomputable abbrev bigHilbertClassFieldNormAmbient (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldNormAmbient
    (K := K)
    (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The concrete finite Galois norm neighbourhood used to realize the
small Hilbert class field. -/
noncomputable abbrev smallHilbertClassFieldNormAmbient (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldNormAmbient
    (K := K)
    (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The compatible abstract base subgroup for the actual big Hilbert
class-field realization. -/
noncomputable abbrev bigHilbertClassFieldBaseSubgroup (K : Type)
    [Field K] [NumberField K] :=
  closedFiniteIndexClassFieldBaseSubgroup
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The finite abelian subextension selected by the big-Hilbert norm
subgroup.  This is the actual class-field witness, rather than merely an
existence proposition. -/
noncomputable abbrev bigHilbertClassFieldSubextension (K : Type)
    [Field K] [NumberField K] :
    FiniteAbelianSubextension
      (bigHilbertClassFieldBaseSubgroup K) :=
  closedFiniteIndexClassFieldSubextension
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The compatible actual copy of the original number field occurring
as the base fixed field in the big-Hilbert realization. -/
noncomputable abbrev bigHilbertClassFieldBase (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldBase
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The actual big Hilbert class field selected inside the rational
separable closure. -/
noncomputable abbrev bigHilbertClassField (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassField
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The canonical equivalence from `K` to the actual base fixed field
used by the selected big Hilbert class field. -/
noncomputable abbrev bigHilbertClassFieldBaseEquiv :
    K ≃ₐ[ℚ] bigHilbertClassFieldBase K :=
  closedFiniteIndexClassFieldBaseEquiv
    (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
    (bigHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The big-Hilbert norm subgroup transported to the actual base fixed
field of the selected realization. -/
def bigHilbertClassFieldTransportedNormSubgroup :
    Subgroup (IdeleClassGroup (bigHilbertClassFieldBase K)) :=
  (bigHilbertClassFieldNormSubgroup (K := K)).map
    (ideleClassCongr
      (bigHilbertClassFieldBaseEquiv (K := K))).toMonoidHom

/-- The determinant-norm range of the actual big Hilbert class field is
exactly the transported big-Hilbert norm subgroup. -/
theorem bigHilbertClassField_ideleClassNorm_range :
    (_root_.ideleClassNorm
      (bigHilbertClassFieldBase K)
      (bigHilbertClassField K)).range =
      bigHilbertClassFieldTransportedNormSubgroup (K := K) := by
  simpa only [bigHilbertClassFieldTransportedNormSubgroup,
    bigHilbertClassFieldBaseEquiv, bigHilbertClassField,
    bigHilbertClassFieldBase] using
    (closedFiniteIndexClassField_ideleClassNorm_range_over_base
      (K := K) (bigHilbertClassFieldNormSubgroup (K := K))
      (bigHilbertClassFieldNormSubgroup_isClosed (K := K)))

private theorem
    closedFiniteIndexClassField_finrank_over_base_eq_index
    (H : Subgroup (IdeleClassGroup K))
    (hclosed : IsClosed (H : Set (IdeleClassGroup K)))
    [H.FiniteIndex] :
    Module.finrank
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
      H.index := by
  calc
    Module.finrank
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed) =
        (_root_.ideleClassNorm
          (closedFiniteIndexClassFieldBase
            (K := K) H hclosed)
          (closedFiniteIndexClassField
            (K := K) H hclosed)).range.index :=
      (ideleClassNorm_index_eq_finrank_abelian
        (closedFiniteIndexClassFieldBase
          (K := K) H hclosed)
        (closedFiniteIndexClassField
          (K := K) H hclosed)).symm
    _ = (H.map
          (ideleClassCongr
            (closedFiniteIndexClassFieldBaseEquiv
              (K := K) H hclosed)).toMonoidHom).index :=
      congrArg Subgroup.index
        (closedFiniteIndexClassField_ideleClassNorm_range_over_base
          (K := K) H hclosed)
    _ = H.index :=
      Subgroup.index_map_equiv H
        (ideleClassCongr
          (closedFiniteIndexClassFieldBaseEquiv
            (K := K) H hclosed))

/-- The degree of the actual big Hilbert class field is the narrow
class number. -/
theorem bigHilbertClassField_finrank_eq_narrowClassGroup_card :
    Module.finrank
        (bigHilbertClassFieldBase K)
        (bigHilbertClassField K) =
      Nat.card (RayClass.NarrowClassGroup K) := by
  calc
    Module.finrank
        (bigHilbertClassFieldBase K)
        (bigHilbertClassField K) =
        (bigHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_over_base_eq_index
        (bigHilbertClassFieldNormSubgroup (K := K))
        (bigHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ =
        Nat.card
          (IdeleClassGroup K ⧸
            bigHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (bigHilbertClassFieldNormSubgroup (K := K))
    _ = Nat.card (RayClass.NarrowClassGroup K) :=
      Nat.card_congr
        (bigHilbertClassFieldQuotientEquivNarrowClassGroup
          (K := K)).toEquiv

/-- The compatible abstract base subgroup for the actual small Hilbert
class-field realization. -/
noncomputable abbrev smallHilbertClassFieldBaseSubgroup (K : Type)
    [Field K] [NumberField K] :=
  closedFiniteIndexClassFieldBaseSubgroup
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The finite abelian subextension selected by the small-Hilbert norm
subgroup.  This named witness is the input used by principalization. -/
noncomputable abbrev smallHilbertClassFieldSubextension (K : Type)
    [Field K] [NumberField K] :
    FiniteAbelianSubextension
      (smallHilbertClassFieldBaseSubgroup K) :=
  closedFiniteIndexClassFieldSubextension
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The compatible actual copy of the original number field occurring
as the base fixed field in the small-Hilbert realization. -/
noncomputable abbrev smallHilbertClassFieldBase (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassFieldBase
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The actual small Hilbert class field selected inside the rational
separable closure. -/
noncomputable abbrev smallHilbertClassField (K : Type)
    [Field K] [NumberField K] : Type :=
  closedFiniteIndexClassField
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The canonical equivalence from `K` to the actual base fixed field
used by the selected small Hilbert class field. -/
noncomputable abbrev smallHilbertClassFieldBaseEquiv :
    K ≃ₐ[ℚ] smallHilbertClassFieldBase K :=
  closedFiniteIndexClassFieldBaseEquiv
    (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
    (smallHilbertClassFieldNormSubgroup_isClosed (K := K))

/-- The small-Hilbert norm subgroup transported to the actual base fixed
field of the selected realization. -/
def smallHilbertClassFieldTransportedNormSubgroup :
    Subgroup (IdeleClassGroup (smallHilbertClassFieldBase K)) :=
  (smallHilbertClassFieldNormSubgroup (K := K)).map
    (ideleClassCongr
      (smallHilbertClassFieldBaseEquiv (K := K))).toMonoidHom

/-- The determinant-norm range of the actual small Hilbert class field
is exactly the transported small-Hilbert norm subgroup. -/
theorem smallHilbertClassField_ideleClassNorm_range :
    (_root_.ideleClassNorm
      (smallHilbertClassFieldBase K)
      (smallHilbertClassField K)).range =
      smallHilbertClassFieldTransportedNormSubgroup (K := K) := by
  simpa only [smallHilbertClassFieldTransportedNormSubgroup,
    smallHilbertClassFieldBaseEquiv, smallHilbertClassField,
    smallHilbertClassFieldBase] using
    (closedFiniteIndexClassField_ideleClassNorm_range_over_base
      (K := K) (smallHilbertClassFieldNormSubgroup (K := K))
      (smallHilbertClassFieldNormSubgroup_isClosed (K := K)))

/-- The degree of the actual small Hilbert class field is the ordinary
class number. -/
theorem smallHilbertClassField_finrank_eq_classNumber :
    Module.finrank
        (smallHilbertClassFieldBase K)
        (smallHilbertClassField K) =
      NumberField.classNumber K := by
  calc
    Module.finrank
        (smallHilbertClassFieldBase K)
        (smallHilbertClassField K) =
        (smallHilbertClassFieldNormSubgroup (K := K)).index :=
      closedFiniteIndexClassField_finrank_over_base_eq_index
        (smallHilbertClassFieldNormSubgroup (K := K))
        (smallHilbertClassFieldNormSubgroup_isClosed (K := K))
    _ =
        Nat.card
          (IdeleClassGroup K ⧸
            smallHilbertClassFieldNormSubgroup (K := K)) :=
      Subgroup.index_eq_card
        (smallHilbertClassFieldNormSubgroup (K := K))
    _ = NumberField.classNumber K :=
      smallHilbertClassFieldQuotient_card_eq_classNumber
        (K := K)

end GlobalClassFields
end GlobalClassFieldTheory

end

end
