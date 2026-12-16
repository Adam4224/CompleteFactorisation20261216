-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0151
public import DZ436.P0070
public import DZ436.P0001
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import DZ436.P0155
public import DZ436.P0011
public import DZ436.P0048
public import DZ436.P0051
public import DZ436.P0005
public import DZ436.P0010
public import DZ436.P0057

@[expose] public section

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.NormContinuity
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Continuity of norms

For a finite extension `L / K`, the base change to `L` of a finite Galois
extension `M / K` is finite Galois.  Norm transitivity then sends its norm
subgroup into , providing the key continuity input.
-/

noncomputable section

namespace ClassFormation

open ClassFormation CyclicCohomology KummerTheory

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

/-- The norm from a finite extension is continuous for the norm topologies
of its source and target (continuity of norms). -/
theorem normTopology_norm_continuous
    (A : Rep ℤ G) (K L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hLKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)] :
    IsNormContinuous A L K (relativeNorm A K L hLK) := by
  unfold IsNormContinuous
  let : TopologicalSpace (ambientFixedAddSubgroup A L) := normTopology A L
  let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
  let : IsTopologicalAddGroup (ambientFixedAddSubgroup A L) :=
    (normFilterBasis A L).isTopologicalAddGroup
  let : IsTopologicalAddGroup (ambientFixedAddSubgroup A K) :=
    (normFilterBasis A K).isTopologicalAddGroup
  apply continuous_of_continuousAt_zero (relativeNorm A K L hLK)
  rw [ContinuousAt, map_zero]
  rw [(normFilterBasis A L).nhds_zero_hasBasis.tendsto_iff
    (normFilterBasis A K).nhds_zero_hasBasis]
  intro U hU
  rcases hU with ⟨M, rfl⟩
  let P : ClosedSubgroup G := L ⊓ M.field
  let ML : FiniteGaloisSubextension L := M.baseChange L hLK
  let hMKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K M.field M.below) := M.finite
  refine ⟨(FiniteGaloisSubextension.normSubgroup A ML : Set (ambientFixedAddSubgroup A L)),
    ⟨ML, rfl⟩, ?_⟩
  intro x hx
  change x ∈ FiniteGaloisSubextension.normSubgroup A ML at hx
  rcases hx with ⟨a, rfl⟩
  let hMLfinite : Finite
      (L.toSubgroup ⧸ extensionSubgroup L P inf_le_left) := ML.finite
  let hPKfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K P (inf_le_left.trans hLK)) :=
    FiniteGaloisSubextension.finite_extension_trans inf_le_left hLK
  let hPMfinite : Finite
      (M.field.toSubgroup ⧸
        extensionSubgroup M.field P inf_le_right) :=
    FiniteGaloisSubextension.finite_extension_over_intermediate
      (inf_le_left.trans hLK) M.below inf_le_right
  let TM : DegreeData.FiniteTower G := {
    top := P
    middle := M.field
    base := K
    top_le_middle := inf_le_right
    middle_le_base := M.below
    finiteTopQuotient := hPMfinite
    finiteBaseQuotient := hMKfinite }
  let TL : DegreeData.FiniteTower G := {
    top := P
    middle := L
    base := K
    top_le_middle := inf_le_left
    middle_le_base := hLK
    finiteTopQuotient := hMLfinite
    finiteBaseQuotient := hLKfinite }
  change relativeNorm A K L hLK
      (relativeNorm A L P inf_le_left a) ∈ FiniteGaloisSubextension.normSubgroup A M
  refine ⟨relativeNorm A M.field P inf_le_right a, ?_⟩
  calc
    relativeNorm A K M.field M.below
        (relativeNorm A M.field P inf_le_right a) =
      relativeNorm A K P (inf_le_right.trans M.below) a :=
        TM.norm_trans_apply A a
    _ = relativeNorm A K P (inf_le_left.trans hLK) a := by
      congr 2
    _ = relativeNorm A K L hLK
      (relativeNorm A L P inf_le_left a) :=
      (TL.norm_trans_apply A a).symm

end ClassFormation

end

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.NormTopologyCharacterization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The norm-topology characterization

This file supplies part (i), whose finite-index assertion uses the actual
reciprocity isomorphism of the abstract reciprocity theorem.  Parts (ii)--(iv) are proved in the
imported valuation-, norm-, and norm-topology modules.
-/

noncomputable section

namespace ClassFormation

open ClassFormation CyclicCohomology KummerTheory

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace ValuationData

variable {D : DegreeData G} {A : Rep ℤ G}

/-- The norm-subgroup basis characterization: in the norm topology, the open subgroups are
exactly the closed subgroups of finite index.  Finiteness of every defining
norm quotient is obtained from the abstract reciprocity theorem, not assumed. -/
theorem normTopology_open_iff_closed_finiteIndex
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : ClosedSubgroup G)
    [hKabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) K (le_baseField K))]
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    IsNormOpen A K H ↔
      IsNormClosed A K H ∧
        Finite (ambientFixedAddSubgroup A K ⧸ H) := by
  apply normTopology_open_iff_closed_finiteIndex_of_finite_normQuotients
    A K _ H
  intro L
  let KF : FiniteAbstractField G := ⟨K, hKabsolute⟩
  let : (extensionSubgroup K L.field L.below).Normal := L.normal
  let : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L.field L.below) := L.finite
  let : Finite (Group.Abelianization L.extensionQuotient) :=
    Finite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
  change Finite (FiniteNormQuotient A K L.field L.below)
  exact Finite.of_equiv
    (Additive (Group.Abelianization L.extensionQuotient))
    (D.abstractReciprocityEquiv A v hcf KF L).toEquiv

end ValuationData
end ClassFormation

end

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.ProfiniteAPI
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Profinite reciprocity facade

This module specializes the three principal finite reciprocity endpoints to a
bundled profinite group.  The bundle supplies the ambient topology, compactness,
separation, and total disconnectedness instances required by the generic
theorems.
-/

noncomputable section

namespace ClassFormation.Profinite

open CyclicCohomology KummerTheory

/-- The finite abelian norm-subgroup classification for a bundled profinite
group.  This is the thin specialization of the existing generic order
isomorphism; the profinite bundle supplies all ambient topological instances. -/
noncomputable def normSubgroupOrderIso
    (P : ProfiniteGrp) {D : DegreeData P} {A : Rep ℤ P}
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField P) :
    FiniteAbelianSubextension K.field ≃o
      (FiniteAbelianSubextension.NormOpenAddSubgroup A K.field)ᵒᵈ :=
  FiniteAbelianSubextension.normSubgroupOrderIso v hcf K

/-- The class field attached to a norm-open subgroup for a bundled profinite
group.  This thin specialization consumes the profinite norm-subgroup facade,
so callers do not enumerate ambient topological instances. -/
noncomputable def classField
    (P : ProfiniteGrp) {D : DegreeData P} {A : Rep ℤ P}
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField P)
    (N : FiniteAbelianSubextension.NormOpenAddSubgroup A K.field) :
    FiniteAbelianSubextension K.field :=
  (normSubgroupOrderIso P v hcf K).symm (OrderDual.toDual N)

/-- The finite norm-residue symbol for a bundled profinite group.  This is the
thin specialization of the existing generic symbol; the profinite bundle
supplies all ambient topological instances. -/
noncomputable def normResidueSymbol
    (P : ProfiniteGrp) (D : DegreeData P) (A : Rep ℤ P)
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    (K : FiniteAbstractField P) (L : FiniteGaloisSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    FiniteNormQuotient A K.field L.field L.below ≃+
      Additive (Group.Abelianization L.extensionQuotient) :=
  D.normResidueSymbol A v hcf K L

end ClassFormation.Profinite

end

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.All
section




























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

























set_option autoImplicit false

/-!
# Abstract reciprocity

Public aggregate for the class-formation reciprocity theorem and the canonical
construction and naturality of its reciprocity maps.
-/

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.All
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Abstract class field theory

Public root for abstract degree data, class formations, reciprocity, and the construction and
naturality of Artin maps. The public declarations live in the `ClassFormation` namespace. This
library is independent of local class field theory.

The representation-free degree, field, extension, and topological-generation
APIs are universe-polymorphic.  The boundary that uses Mathlib's `Rep ℤ G` is
necessarily universe zero because `Rep` currently places its coefficient ring
and acting group in the same universe; the affected source sections state that
constraint explicitly.
-/

end
