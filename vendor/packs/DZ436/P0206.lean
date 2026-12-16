-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import DZ436.P0036
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import DZ436.P0195
public import DZ436.P0202
public import DZ436.P0064
public import DZ436.P0038
public import DZ436.P0066
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.ArithmeticFrobeniusAt
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeFractionalIdeal
public import DZ436.P0199
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.NumberFieldFractionalIdealGroup
public import DZ436.P0171

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.LocalClassFieldTheory.TopologicalProfiniteCompletion
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Topological profinite completion

This module defines the profinite completion of a topological group using its
open finite-index normal subgroups. The construction records the topology on
the source group, unlike the abstract profinite completion by all finite
quotients.
-/

noncomputable section

open CategoryTheory
open scoped Pointwise

namespace LocalClassFieldTheory

universe u

/-- An open normal subgroup whose quotient has finite cardinality. -/
def OpenFiniteIndexNormalSubgroup (G : Type u) [Group G] [TopologicalSpace G] :=
  { H : OpenNormalSubgroup G // H.toSubgroup.FiniteIndex }

namespace OpenFiniteIndexNormalSubgroup

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The underlying open normal subgroup. -/
def toOpenNormalSubgroup (H : OpenFiniteIndexNormalSubgroup G) :
    OpenNormalSubgroup G :=
  H.1

/-- The finite-index witness carried by the subtype. -/
theorem finiteIndex' (H : OpenFiniteIndexNormalSubgroup G) :
    H.toOpenNormalSubgroup.toSubgroup.FiniteIndex :=
  H.2

/-- Finite-index open normal subgroups are determined by their underlying open normal subgroups. -/
@[ext]
theorem ext {H K : OpenFiniteIndexNormalSubgroup G}
    (h : H.toOpenNormalSubgroup = K.toOpenNormalSubgroup) : H = K :=
  Subtype.ext h

/-- An indexed open normal subgroup carries its finite-index witness as an instance. -/
instance (H : OpenFiniteIndexNormalSubgroup G) :
    H.toOpenNormalSubgroup.toSubgroup.FiniteIndex :=
  H.finiteIndex'

/-- Open finite-index normal subgroups are ordered by inclusion. -/
instance : PartialOrder (OpenFiniteIndexNormalSubgroup G) :=
  Subtype.partialOrder
    (fun H : OpenNormalSubgroup G => H.toSubgroup.FiniteIndex)

/-- The inclusion preorder makes open finite-index normal subgroups a small thin category. -/
instance : SmallCategory (OpenFiniteIndexNormalSubgroup G) :=
  Preorder.smallCategory _

/-- A morphism of open finite-index normal subgroups induces inclusion of the underlying subgroups. -/
theorem le_of_hom {H K : OpenFiniteIndexNormalSubgroup G} (f : H ⟶ K) :
    H.toOpenNormalSubgroup.toSubgroup ≤ K.toOpenNormalSubgroup.toSubgroup := by
  have h : H ≤ K := CategoryTheory.leOfHom f
  change H.toOpenNormalSubgroup ≤ K.toOpenNormalSubgroup at h
  exact h

end OpenFiniteIndexNormalSubgroup

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The functor of finite quotients attached to open finite-index normal
subgroups. Inclusion of subgroups induces the corresponding quotient map. -/
def openFiniteQuotientFunctor :
    OpenFiniteIndexNormalSubgroup G ⥤ FiniteGrp where
  obj H := FiniteGrp.of (G ⧸ H.toOpenNormalSubgroup.toSubgroup)
  map := fun hHK => FiniteGrp.ofHom <|
    QuotientGroup.map _ _ (.id _) (by
      simpa using OpenFiniteIndexNormalSubgroup.le_of_hom hHK)
  map_id _ := ConcreteCategory.ext <| QuotientGroup.map_id _
  map_comp f g := ConcreteCategory.ext <|
    (QuotientGroup.map_comp_map _ _ _ (.id _) (.id _)
      (by simpa using OpenFiniteIndexNormalSubgroup.le_of_hom f)
      (by simpa using OpenFiniteIndexNormalSubgroup.le_of_hom g)).symm

/-- The finite-quotient diagram, regarded in profinite groups with the
discrete topology on every finite stage. -/
noncomputable def openFiniteQuotientDiagram :
    OpenFiniteIndexNormalSubgroup G ⥤ ProfiniteGrp :=
  openFiniteQuotientFunctor G ⋙ forget₂ FiniteGrp ProfiniteGrp

/-- The finite profinite quotient attached to an open finite-index normal
subgroup. -/
noncomputable def openFiniteQuotient
    (H : OpenFiniteIndexNormalSubgroup G) : ProfiniteGrp :=
  (openFiniteQuotientDiagram G).obj H

/-- The product of all open finite quotients used to construct the completion. -/
abbrev openFiniteQuotientProduct : ProfiniteGrp :=
  ProfiniteGrp.pi (fun H : OpenFiniteIndexNormalSubgroup G =>
    openFiniteQuotient G H)

/-- The diagonal homomorphism to the product of all open finite quotients. -/
def openFiniteQuotientProductMapMonoidHom :
    G →* openFiniteQuotientProduct G where
  toFun g H := QuotientGroup.mk g
  map_one' := by
    funext H
    rfl
  map_mul' x y := by
    funext H
    rfl

/-- The diagonal map into the product of open finite quotients is continuous. -/
theorem openFiniteQuotientProductMapMonoidHom_continuous :
    Continuous (openFiniteQuotientProductMapMonoidHom G) := by
  apply continuous_pi
  intro H
  apply Continuous.mk
  intro s _
  change IsOpen ((fun g : G => (QuotientGroup.mk g : G ⧸ H.toOpenNormalSubgroup.toSubgroup)) ⁻¹' s)
  rw [← Set.biUnion_preimage_singleton QuotientGroup.mk s]
  refine isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ?_))
  convert IsOpen.leftCoset
    H.toOpenNormalSubgroup.toOpenSubgroup.isOpen' (Quotient.out i)
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  nth_rw 1 [← QuotientGroup.out_eq' i, eq_comm, QuotientGroup.eq]
  exact Iff.symm (Set.mem_smul_set_iff_inv_smul_mem)

/-- The topological profinite completion over open finite quotients, realized
as the closure of the diagonal image in their product. -/
noncomputable def TopologicalProfiniteCompletion : ProfiniteGrp :=
  ProfiniteGrp.ofClosedSubgroup
    { toSubgroup :=
        (MonoidHom.range (openFiniteQuotientProductMapMonoidHom G)).topologicalClosure
      isClosed' := Subgroup.isClosed_topologicalClosure _ }

/-- The canonical continuous homomorphism into the open-quotient completion. -/
def topologicalProfiniteCompletionMap :
    G →ₜ* TopologicalProfiniteCompletion G where
  toFun g :=
    ⟨openFiniteQuotientProductMapMonoidHom G g,
      Subgroup.le_topologicalClosure
        (MonoidHom.range (openFiniteQuotientProductMapMonoidHom G)) ⟨g, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    exact (openFiniteQuotientProductMapMonoidHom G).map_one
  map_mul' x y := by
    apply Subtype.ext
    exact (openFiniteQuotientProductMapMonoidHom G).map_mul x y
  continuous_toFun :=
    (openFiniteQuotientProductMapMonoidHom_continuous G).subtype_mk _

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.ProfiniteCompletion
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Completion by open finite quotients

This module constructs the topological profinite completion of a topological
group from its open finite-index normal subgroups.  Unlike the abstract
completion by all finite quotients, the indexing category records the topology
on the source group.  This is the completion needed for infinite local
reciprocity.

The construction uses Mathlib's category of profinite groups, products, and
closed subgroups; it does not depend on a separate copied inverse-system implementation.
-/

noncomputable section

open CategoryTheory
open scoped Pointwise

namespace LocalClassFieldTheory

universe u v w

section Completion

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The canonical map has dense image in the open-quotient completion. -/
theorem topologicalProfiniteCompletionMap_denseRange :
    DenseRange (topologicalProfiniteCompletionMap G) := by
  let S : Subgroup (openFiniteQuotientProduct G) :=
    MonoidHom.range (openFiniteQuotientProductMapMonoidHom G)
  let incl : S → S.topologicalClosure :=
    Set.inclusion (Subgroup.le_topologicalClosure S)
  have hincl : DenseRange incl :=
    (denseRange_inclusion_iff
      (Subgroup.le_topologicalClosure S :
        (S : Set (openFiniteQuotientProduct G)) ⊆
          (S.topologicalClosure : Set (openFiniteQuotientProduct G)))).2 <| by
      simp [Subgroup.topologicalClosure_coe]
  have hrange :
      Set.range (topologicalProfiniteCompletionMap G) = Set.range incl := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(openFiniteQuotientProductMapMonoidHom G).rangeRestrict g, rfl⟩
    · rintro ⟨y, rfl⟩
      rcases y.2 with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply Subtype.ext
      change (openFiniteQuotientProductMapMonoidHom G) g = y
      exact hg
  intro x
  rw [hrange]
  exact hincl x

/-- Projection of the completion to one of its defining finite quotients. -/
def topologicalProfiniteCompletionProjection
    (H : OpenFiniteIndexNormalSubgroup G) :
    TopologicalProfiniteCompletion G →ₜ* openFiniteQuotient G H where
  toFun x := x.1 H
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply H).comp continuous_subtype_val

/-- Projecting the canonical completion image of `g` gives its quotient class. -/
@[simp]
theorem topologicalProfiniteCompletionProjection_map
    (H : OpenFiniteIndexNormalSubgroup G) (g : G) :
    topologicalProfiniteCompletionProjection G H
        (topologicalProfiniteCompletionMap G g) =
      QuotientGroup.mk g :=
  rfl

/-- Every defining finite quotient is reached by the canonical projection
from the topological profinite completion. -/
theorem topologicalProfiniteCompletionProjection_surjective
    (H : OpenFiniteIndexNormalSubgroup G) :
    Function.Surjective (topologicalProfiniteCompletionProjection G H) := by
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨topologicalProfiniteCompletionMap G g,
    topologicalProfiniteCompletionProjection_map G H g⟩

/-- The kernel of the canonical completion map is the intersection of all
open finite-index normal subgroups. -/
theorem topologicalProfiniteCompletionMap_ker :
    (topologicalProfiniteCompletionMap G).ker =
      ⨅ H : OpenFiniteIndexNormalSubgroup G,
        H.toOpenNormalSubgroup.toSubgroup := by
  ext g
  rw [Subgroup.mem_iInf]
  constructor
  · intro hg H
    have hval :
        openFiniteQuotientProductMapMonoidHom G g =
          (1 : openFiniteQuotientProduct G) :=
      congrArg Subtype.val hg
    have hcoord := congrFun hval H
    exact (QuotientGroup.eq_one_iff g).mp hcoord
  · intro hg
    change topologicalProfiniteCompletionMap G g = 1
    apply Subtype.ext
    funext H
    exact (QuotientGroup.eq_one_iff g).mpr (hg H)

/-- The canonical completion map is injective exactly when the intersection
of all open finite-index normal subgroups is trivial. -/
theorem topologicalProfiniteCompletionMap_injective_iff :
    Function.Injective (topologicalProfiniteCompletionMap G) ↔
      (⨅ H : OpenFiniteIndexNormalSubgroup G,
        H.toOpenNormalSubgroup.toSubgroup) = ⊥ := by
  change Function.Injective (topologicalProfiniteCompletionMap G).toMonoidHom ↔ _
  rw [← MonoidHom.ker_eq_bot_iff, topologicalProfiniteCompletionMap_ker]

/-- A separated open finite-quotient topology gives an injective canonical
completion map. -/
theorem topologicalProfiniteCompletionMap_injective_of_iInf_eq_bot
    (h :
      (⨅ H : OpenFiniteIndexNormalSubgroup G,
        H.toOpenNormalSubgroup.toSubgroup) = ⊥) :
    Function.Injective (topologicalProfiniteCompletionMap G) :=
  (topologicalProfiniteCompletionMap_injective_iff G).2 h

/-- The finite quotient projections commute with every transition map in the
open finite-quotient diagram. -/
theorem topologicalProfiniteCompletionProjection_transition
    {H K : OpenFiniteIndexNormalSubgroup G} (f : H ⟶ K)
    (x : TopologicalProfiniteCompletion G) :
    (openFiniteQuotientDiagram G).map f
        (topologicalProfiniteCompletionProjection G H x) =
      topologicalProfiniteCompletionProjection G K x := by
  let lhs : TopologicalProfiniteCompletion G → openFiniteQuotient G K :=
    fun y =>
      (openFiniteQuotientDiagram G).map f
        (topologicalProfiniteCompletionProjection G H y)
  let rhs : TopologicalProfiniteCompletion G → openFiniteQuotient G K :=
    fun y => topologicalProfiniteCompletionProjection G K y
  have hlhs : Continuous lhs :=
    ((openFiniteQuotientDiagram G).map f).hom.continuous_toFun.comp
      (topologicalProfiniteCompletionProjection G H).continuous_toFun
  have hrhs : Continuous rhs :=
    (topologicalProfiniteCompletionProjection G K).continuous_toFun
  have heq : lhs = rhs :=
    (topologicalProfiniteCompletionMap_denseRange G).equalizer hlhs hrhs <| by
      funext g
      rfl
  exact congrFun heq x

end Completion

/-! ### Universal property -/

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The open finite-index normal subgroup obtained by pulling an open normal
subgroup of a profinite target back along a continuous homomorphism. -/
def topologicalProfiniteCompletionPreimageIndex
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) (N : OpenNormalSubgroup P) :
    OpenFiniteIndexNormalSubgroup G :=
  ⟨
    { toOpenSubgroup := N.toOpenSubgroup.comap f.toMonoidHom f.continuous_toFun
      isNormal' := by
        change ((N : Subgroup P).comap f.toMonoidHom).Normal
        infer_instance },
    by
    let q : G →* P ⧸ (N : Subgroup P) :=
      (QuotientGroup.mk' (N : Subgroup P)).comp f.toMonoidHom
    let : q.ker.FiniteIndex := Subgroup.finiteIndex_ker q
    apply Subgroup.finiteIndex_of_le (H := q.ker)
    intro g hg
    change f g ∈ N
    exact (QuotientGroup.eq_one_iff (f g)).mp hg⟩

/-- The finite-stage map induced by a continuous homomorphism to a profinite
group, after quotienting by the pulled-back open normal subgroup. -/
def topologicalProfiniteCompletionFiniteQuotientMap
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) (N : OpenNormalSubgroup P) :
    G ⧸ (topologicalProfiniteCompletionPreimageIndex P f N).toOpenNormalSubgroup.toSubgroup →*
      P ⧸ (N : Subgroup P) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (N : Subgroup P)).comp f.toMonoidHom) <| by
      intro g hg
      exact (QuotientGroup.eq_one_iff (f g)).mpr hg

/-- The finite-stage map as a continuous homomorphism between the corresponding
finite profinite quotients.

This is deliberately a `ContinuousMonoidHom`, rather than a categorical
`ProfiniteGrp` morphism: the latter forces source and target into the same
universe even though the universal property has no such mathematical
restriction. -/
def topologicalProfiniteCompletionFiniteQuotientMorphism
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) (N : OpenNormalSubgroup P) :
    openFiniteQuotient G (topologicalProfiniteCompletionPreimageIndex P f N) →ₜ*
      (P.toFiniteQuotientFunctor ⋙ forget₂ FiniteGrp ProfiniteGrp).obj N where
  toMonoidHom := topologicalProfiniteCompletionFiniteQuotientMap P f N
  continuous_toFun := by
    let : DiscreteTopology
        (openFiniteQuotient G
          (topologicalProfiniteCompletionPreimageIndex P f N)) :=
      ⟨rfl⟩
    exact continuous_of_discreteTopology

/-- The continuous projection from the open-quotient completion to an open
finite quotient of a profinite target. -/
def topologicalProfiniteCompletionFiniteProjection
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) (N : OpenNormalSubgroup P) :
    TopologicalProfiniteCompletion G →ₜ*
      (P.toFiniteQuotientFunctor ⋙ forget₂ FiniteGrp ProfiniteGrp).obj N :=
  (topologicalProfiniteCompletionFiniteQuotientMorphism P f N).comp
    (topologicalProfiniteCompletionProjection G
      (topologicalProfiniteCompletionPreimageIndex P f N))

/-- The induced finite projection sends the completion image of `g` to the class of `f g`. -/
@[simp]
theorem topologicalProfiniteCompletionFiniteProjection_map
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) (N : OpenNormalSubgroup P) (g : G) :
    topologicalProfiniteCompletionFiniteProjection P f N
        (topologicalProfiniteCompletionMap G g) =
      QuotientGroup.mk' (N : Subgroup P) (f g) :=
  rfl

/-- The finite projections induced by a map to a profinite group commute with
the transition maps between the target's open finite quotients. -/
theorem topologicalProfiniteCompletionFiniteProjection_transition
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P)
    {N M : OpenNormalSubgroup P} (i : N ⟶ M)
    (x : TopologicalProfiniteCompletion G) :
    (P.toFiniteQuotientFunctor ⋙ forget₂ FiniteGrp ProfiniteGrp).map i
        (topologicalProfiniteCompletionFiniteProjection P f N x) =
      topologicalProfiniteCompletionFiniteProjection P f M x := by
  let lhs :=
    fun y =>
      (P.toFiniteQuotientFunctor ⋙ forget₂ FiniteGrp ProfiniteGrp).map i
        (topologicalProfiniteCompletionFiniteProjection P f N y)
  let rhs :=
    fun y => topologicalProfiniteCompletionFiniteProjection P f M y
  have hlhs : Continuous lhs :=
    ((P.toFiniteQuotientFunctor ⋙ forget₂ FiniteGrp ProfiniteGrp).map i).hom.continuous_toFun.comp
      (topologicalProfiniteCompletionFiniteProjection P f N).continuous_toFun
  have hrhs : Continuous rhs :=
    (topologicalProfiniteCompletionFiniteProjection P f M).continuous_toFun
  have heq : lhs = rhs :=
    (topologicalProfiniteCompletionMap_denseRange G).equalizer hlhs hrhs <| by
      funext g
      rfl
  exact congrFun heq x

/-- The map from the open-quotient completion to the inverse limit of all
finite quotients of a profinite target. -/
noncomputable def topologicalProfiniteCompletionToFiniteQuotientLimit
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) :
    TopologicalProfiniteCompletion G →ₜ*
      ProfiniteGrp.limit (ProfiniteGrp.diagram P) where
  toFun x :=
    ⟨fun N => topologicalProfiniteCompletionFiniteProjection P f N x,
      by
        intro N M i
        exact topologicalProfiniteCompletionFiniteProjection_transition P f i x⟩
  map_one' := by
    apply Subtype.ext
    funext N
    exact (topologicalProfiniteCompletionFiniteProjection P f N).map_one
  map_mul' x y := by
    apply Subtype.ext
    funext N
    exact (topologicalProfiniteCompletionFiniteProjection P f N).map_mul x y
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro N
    exact (topologicalProfiniteCompletionFiniteProjection P f N).continuous_toFun

/-- A continuous homomorphism from `G` to a profinite group extends canonically
to the completion of `G` by its open finite quotients. -/
noncomputable def topologicalProfiniteCompletionLift
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) :
    TopologicalProfiniteCompletion G →ₜ* P :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P).symm).comp
    (topologicalProfiniteCompletionToFiniteQuotientLimit P f)

/-- The canonical lift agrees with the original homomorphism on the dense image of `G`. -/
@[simp]
theorem topologicalProfiniteCompletionLift_map
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) (g : G) :
    topologicalProfiniteCompletionLift P f
        (topologicalProfiniteCompletionMap G g) =
      f g := by
  let e := ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P
  apply e.injective
  change e (e.symm (topologicalProfiniteCompletionToFiniteQuotientLimit P f
    (topologicalProfiniteCompletionMap G g))) = e (f g)
  rw [e.apply_symm_apply]
  apply Subtype.ext
  funext N
  rfl

/-- The canonical lift composed with the completion map is the original
continuous homomorphism. -/
@[simp]
theorem topologicalProfiniteCompletionLift_comp_map
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P) :
    (topologicalProfiniteCompletionLift P f).comp
        (topologicalProfiniteCompletionMap G) = f := by
  ext g
  exact topologicalProfiniteCompletionLift_map P f g

/-- The canonical lift is the unique continuous homomorphism extending the
given map on the dense image of `G`. -/
theorem topologicalProfiniteCompletionLift_unique
    (P : ProfiniteGrp.{v}) (f : G →ₜ* P)
    (h : TopologicalProfiniteCompletion G →ₜ* P)
    (hh : h.comp (topologicalProfiniteCompletionMap G) = f) :
    h = topologicalProfiniteCompletionLift P f := by
  let lhs : TopologicalProfiniteCompletion G → P := fun x => h x
  let rhs : TopologicalProfiniteCompletion G → P :=
    fun x => topologicalProfiniteCompletionLift P f x
  have heq : lhs = rhs :=
    (topologicalProfiniteCompletionMap_denseRange G).equalizer
      h.continuous_toFun
      (topologicalProfiniteCompletionLift P f).continuous_toFun <| by
        funext g
        change h (topologicalProfiniteCompletionMap G g) =
          topologicalProfiniteCompletionLift P f
            (topologicalProfiniteCompletionMap G g)
        rw [topologicalProfiniteCompletionLift_map]
        exact DFunLike.congr_fun hh g
  apply ContinuousMonoidHom.ext
  intro x
  exact congrFun heq x

/-! ### Functorial action -/

variable {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A continuous homomorphism induces the canonical map between open-quotient
completions. -/
noncomputable def topologicalProfiniteCompletionMapHom (f : G →ₜ* H) :
    TopologicalProfiniteCompletion G →ₜ* TopologicalProfiniteCompletion H :=
  topologicalProfiniteCompletionLift (TopologicalProfiniteCompletion H)
    ((topologicalProfiniteCompletionMap H).comp f)

/-- The map induced on completions carries canonical images to canonical images. -/
@[simp]
theorem topologicalProfiniteCompletionMapHom_map
    (f : G →ₜ* H) (g : G) :
    topologicalProfiniteCompletionMapHom f
        (topologicalProfiniteCompletionMap G g) =
      topologicalProfiniteCompletionMap H (f g) :=
  topologicalProfiniteCompletionLift_map
    (TopologicalProfiniteCompletion H)
    ((topologicalProfiniteCompletionMap H).comp f) g

/-- The homomorphism induced by the identity is the identity on the completion. -/
@[simp]
theorem topologicalProfiniteCompletionMapHom_id :
    topologicalProfiniteCompletionMapHom
        (ContinuousMonoidHom.id G) =
      ContinuousMonoidHom.id (TopologicalProfiniteCompletion G) := by
  apply ContinuousMonoidHom.ext
  intro x
  let lhs : TopologicalProfiniteCompletion G →
      TopologicalProfiniteCompletion G :=
    fun y => topologicalProfiniteCompletionMapHom
      (ContinuousMonoidHom.id G) y
  let rhs : TopologicalProfiniteCompletion G →
      TopologicalProfiniteCompletion G := fun y => y
  have heq : lhs = rhs :=
    (topologicalProfiniteCompletionMap_denseRange G).equalizer
      (topologicalProfiniteCompletionMapHom
        (ContinuousMonoidHom.id G)).continuous_toFun
      continuous_id <| by
        funext g
        change topologicalProfiniteCompletionMapHom
            (ContinuousMonoidHom.id G)
              (topologicalProfiniteCompletionMap G g) =
          topologicalProfiniteCompletionMap G g
        rw [topologicalProfiniteCompletionMapHom_map]
        rfl
  exact congrFun heq x

variable {J : Type w} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]

/-- Passing to topological profinite completions preserves composition. -/
@[simp]
theorem topologicalProfiniteCompletionMapHom_comp
    (f : G →ₜ* H) (g : H →ₜ* J) :
    topologicalProfiniteCompletionMapHom (g.comp f) =
      (topologicalProfiniteCompletionMapHom g).comp
        (topologicalProfiniteCompletionMapHom f) := by
  apply ContinuousMonoidHom.ext
  intro x
  let lhs : TopologicalProfiniteCompletion G →
      TopologicalProfiniteCompletion J :=
    fun y => topologicalProfiniteCompletionMapHom (g.comp f) y
  let rhs : TopologicalProfiniteCompletion G →
      TopologicalProfiniteCompletion J :=
    fun y => topologicalProfiniteCompletionMapHom g
      (topologicalProfiniteCompletionMapHom f y)
  have heq : lhs = rhs :=
    (topologicalProfiniteCompletionMap_denseRange G).equalizer
      (topologicalProfiniteCompletionMapHom
        (g.comp f)).continuous_toFun
      ((topologicalProfiniteCompletionMapHom g).continuous_toFun.comp
        (topologicalProfiniteCompletionMapHom f).continuous_toFun) <| by
        funext x
        change topologicalProfiniteCompletionMapHom (g.comp f)
              (topologicalProfiniteCompletionMap G x) =
          topologicalProfiniteCompletionMapHom g
            (topologicalProfiniteCompletionMapHom f
              (topologicalProfiniteCompletionMap G x))
        rw [topologicalProfiniteCompletionMapHom_map,
          topologicalProfiniteCompletionMapHom_map,
          topologicalProfiniteCompletionMapHom_map]
        rfl
  exact congrFun heq x

/-- Bundled universal-arrow formulation of completion by open finite
quotients.  This is the adjunction data used by clients: maps from `G` to a
profinite group correspond to a unique continuous homomorphism out of its
completion.  The target universe is independent of the source universe. -/
structure ProfiniteCompletionUniversalProperty
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C : ProfiniteGrp.{u}) (ι : G →ₜ* C) : Prop where
  /-- The image of the canonical map `ι` is dense in the profinite completion candidate `C`. -/
  denseRange : DenseRange ι
  /-- Every continuous homomorphism from `G` to a profinite group factors uniquely through `ι`. -/
  existsUniqueLift :
    ∀ (P : ProfiniteGrp.{v}) (f : G →ₜ* P),
      ∃! lift : C →ₜ* P, lift.comp ι = f

/-- The constructed completion satisfies the bundled universal property. -/
theorem topologicalProfiniteCompletion_universalProperty :
    ProfiniteCompletionUniversalProperty G
      (TopologicalProfiniteCompletion G)
      (topologicalProfiniteCompletionMap G) where
  denseRange := topologicalProfiniteCompletionMap_denseRange G
  existsUniqueLift := by
    intro P f
    refine ⟨topologicalProfiniteCompletionLift P f,
      topologicalProfiniteCompletionLift_comp_map P f, ?_⟩
    intro lift hlift
    exact topologicalProfiniteCompletionLift_unique P f lift hlift

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.ProfiniteCompletionCriteria
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Bijectivity criteria for maps out of the open-quotient completion

The universal lift to a profinite target is onto when the original map has
dense range.  It is one-to-one when pullbacks of open normal subgroups of the
target are cofinal among the defining open finite-index normal subgroups of
the source.  These criteria isolate the purely topological part of infinite
local reciprocity from the arithmetic existence theorem.
-/

noncomputable section

open CategoryTheory

namespace LocalClassFieldTheory

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Quotienting by the exact pullback of an open normal subgroup gives an
injective map to the corresponding finite quotient of the target. -/
theorem topologicalProfiniteCompletionFiniteQuotientMap_injective
    (P : ProfiniteGrp.{u}) (f : G →ₜ* P) (N : OpenNormalSubgroup P) :
    Function.Injective
      (topologicalProfiniteCompletionFiniteQuotientMap P f N) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
      (topologicalProfiniteCompletionPreimageIndex P f N).toOpenNormalSubgroup.toSubgroup x
    change QuotientGroup.mk' (N : Subgroup P) (f g) = 1 at hx
    apply (QuotientGroup.eq_one_iff g).2
    exact (QuotientGroup.eq_one_iff (f g)).1 hx
  · exact bot_le

variable [IsTopologicalGroup G]

/-- Dense range of the original map implies surjectivity of its canonical
extension from the open-quotient completion. -/
theorem topologicalProfiniteCompletionLift_surjective_of_denseRange
    (P : ProfiniteGrp.{u}) (f : G →ₜ* P) (hf : DenseRange f) :
    Function.Surjective (topologicalProfiniteCompletionLift P f) := by
  let F := topologicalProfiniteCompletionLift P f
  have hF_dense : DenseRange F := by
    intro y
    apply closure_mono (s := Set.range f) (t := Set.range F) ?_ (hf y)
    rintro z ⟨g, rfl⟩
    exact ⟨topologicalProfiniteCompletionMap G g,
      topologicalProfiniteCompletionLift_map P f g⟩
  have hclosed : IsClosed (Set.range F) :=
    F.continuous_toFun.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hclosed]
  exact hF_dense.closure_eq

/-- Cofinality of pulled-back target quotients implies injectivity of the
canonical lift from the open-quotient completion. -/
theorem topologicalProfiniteCompletionLift_injective_of_preimage_cofinal
    (P : ProfiniteGrp.{u}) (f : G →ₜ* P)
    (hcofinal : ∀ H : OpenFiniteIndexNormalSubgroup G,
      ∃ N : OpenNormalSubgroup P,
        topologicalProfiniteCompletionPreimageIndex P f N ≤ H) :
    Function.Injective (topologicalProfiniteCompletionLift P f) := by
  change Function.Injective
    (topologicalProfiniteCompletionLift P f).toMonoidHom
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    change x = 1
    apply Subtype.ext
    funext H
    obtain ⟨N, hNH⟩ := hcofinal H
    let e := ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor P
    have hlimit :
        topologicalProfiniteCompletionToFiniteQuotientLimit P f x = 1 := by
      have he := congrArg e hx
      simpa [topologicalProfiniteCompletionLift, e] using he
    have hfinite :
        topologicalProfiniteCompletionFiniteProjection P f N x = 1 := by
      exact congrFun (congrArg Subtype.val hlimit) N
    have hpreimage :
        topologicalProfiniteCompletionProjection G
          (topologicalProfiniteCompletionPreimageIndex P f N) x = 1 := by
      have hinjective : Function.Injective
          (topologicalProfiniteCompletionFiniteQuotientMorphism P f N) := by
        change Function.Injective
          (topologicalProfiniteCompletionFiniteQuotientMap P f N)
        exact topologicalProfiniteCompletionFiniteQuotientMap_injective P f N
      change
        topologicalProfiniteCompletionFiniteQuotientMorphism P f N
            (topologicalProfiniteCompletionProjection G
              (topologicalProfiniteCompletionPreimageIndex P f N) x) = 1
        at hfinite
      apply hinjective
      simpa only [map_one] using hfinite
    let i : topologicalProfiniteCompletionPreimageIndex P f N ⟶ H :=
      hNH.hom
    have htransition :=
      topologicalProfiniteCompletionProjection_transition G i x
    have hmap :
        (ProfiniteGrp.Hom.hom ((openFiniteQuotientDiagram G).map i))
            (topologicalProfiniteCompletionProjection G
              (topologicalProfiniteCompletionPreimageIndex P f N) x) =
          (ProfiniteGrp.Hom.hom ((openFiniteQuotientDiagram G).map i))
            (1 : (openFiniteQuotientDiagram G).obj
              (topologicalProfiniteCompletionPreimageIndex P f N)) :=
      congrArg
        (ProfiniteGrp.Hom.hom ((openFiniteQuotientDiagram G).map i))
        hpreimage
    have hone :
        (ProfiniteGrp.Hom.hom ((openFiniteQuotientDiagram G).map i))
            (1 : (openFiniteQuotientDiagram G).obj
              (topologicalProfiniteCompletionPreimageIndex P f N)) =
          (1 : (openFiniteQuotientDiagram G).obj H) :=
      map_one _
    exact htransition.symm.trans (hmap.trans hone)
  · exact bot_le

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.LocalMultiplicativeCompletion
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The profinite completion of a local multiplicative group

Every nontrivial element of `Kˣ` is detected by an open finite quotient.  A
nonzero valuation is detected by a finite cyclic quotient of `ℤ`; an element
of valuation zero is detected by a finite quotient of the profinite unit
group.  Consequently the canonical map from `Kˣ` to its completion by open
finite quotients is injective.
-/

noncomputable section

universe u v

namespace LocalClassFieldTheory

open scoped ValuativeRel WithZero
open LocalFieldTheory.IsNonarchimedeanLocalField

/-- The kernel of a continuous homomorphism to a finite discrete group is an
open finite-index normal subgroup. -/
def finiteTargetKernelOpenFiniteIndexNormalSubgroup
    {G : Type u} {F : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (f : G →ₜ* F) : OpenFiniteIndexNormalSubgroup G :=
  ⟨
    { toOpenSubgroup :=
        { toSubgroup := f.toMonoidHom.ker
          isOpen' := by
            change IsOpen (f ⁻¹' {1})
            exact (isOpen_discrete {1}).preimage f.continuous_toFun }
      isNormal' := by
        infer_instance },
    Subgroup.finiteIndex_ker f.toMonoidHom⟩

/-- The normalized valuation reduced modulo `n`, as a continuous
multiplicative homomorphism.  The topology on the finite target is supplied by
the caller so that no global instance is introduced for the type tag. -/
def valuationModContinuousMonoidHom
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ)
    [TopologicalSpace (Multiplicative (ZMod n))]
    [DiscreteTopology (Multiplicative (ZMod n))] :
    Kˣ →ₜ* Multiplicative (ZMod n) where
  toMonoidHom :=
    (Int.castAddHom (ZMod n)).toMultiplicative.comp (valuationUnitsMulHom K)
  continuous_toFun := by
    exact (continuous_of_discreteTopology : Continuous
      (Int.castAddHom (ZMod n)).toMultiplicative).comp
        (valuationUnitsMulHom_continuous K)

/-- Every nontrivial element of `Kˣ` is omitted by some open finite-index
normal subgroup. -/
theorem exists_openFiniteIndexNormalSubgroup_not_mem_localMultiplicativeGroup
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : Kˣ) (hx : x ≠ 1) :
    ∃ H : OpenFiniteIndexNormalSubgroup Kˣ,
      x ∉ H.toOpenNormalSubgroup.toSubgroup := by
  let valuationExponent : ℤ := valuationMap K (Additive.ofMul x)
  by_cases hvaluation : valuationExponent = 0
  · have hvaluation' : valuationMap K (Additive.ofMul x) = 0 := by
      simpa [valuationExponent] using hvaluation
    let unitFactor : Kˣ →ₜ* LocalFieldTheory.localUnits_profinite K :=
      localUnitFactorContinuousMonoidHom K
    let ux : LocalFieldTheory.localUnits_profinite K := unitFactor x
    have hux : ux ≠ 1 := by
      intro h
      apply hx
      have hembed : integerUnitsToFieldUnits K (unitFactor x) = x := by
        change integerUnitsToFieldUnits K
          (uniformizerUnitFactor K (chosenLocalUniformizer K)
            (chosenLocalUniformizer_spec K) x) = x
        rw [integerUnitsToFieldUnits_uniformizerUnitFactor, hvaluation']
        simp
      calc
        x = integerUnitsToFieldUnits K (unitFactor x) := hembed.symm
        _ = integerUnitsToFieldUnits K ux := rfl
        _ = integerUnitsToFieldUnits K 1 := congrArg _ h
        _ = 1 := map_one (integerUnitsToFieldUnits K)
    have hone : (1 : LocalFieldTheory.localUnits_profinite K) ∈
        ({ux}ᶜ : Set (LocalFieldTheory.localUnits_profinite K)) := by
      simpa using hux.symm
    obtain ⟨N, hN⟩ :=
      ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (isOpen_compl_singleton : IsOpen
          ({ux}ᶜ : Set (LocalFieldTheory.localUnits_profinite K))) hone
    let H : OpenFiniteIndexNormalSubgroup Kˣ :=
      topologicalProfiniteCompletionPreimageIndex
        (LocalFieldTheory.localUnits_profinite K) unitFactor N
    refine ⟨H, ?_⟩
    intro hmem
    have hunit : unitFactor x ∈ N := hmem
    have hnot : unitFactor x ∈
        ({ux}ᶜ : Set (LocalFieldTheory.localUnits_profinite K)) := hN hunit
    exact hnot (by rfl)
  · let n : ℕ := valuationExponent.natAbs + 1
    let : TopologicalSpace (Multiplicative (ZMod n)) := ⊥
    let : DiscreteTopology (Multiplicative (ZMod n)) := ⟨rfl⟩
    let valuationMod : Kˣ →ₜ* Multiplicative (ZMod n) :=
      valuationModContinuousMonoidHom K n
    let H : OpenFiniteIndexNormalSubgroup Kˣ :=
      finiteTargetKernelOpenFiniteIndexNormalSubgroup valuationMod
    refine ⟨H, ?_⟩
    change valuationMod x ≠ 1
    have hcast : (valuationExponent : ZMod n) ≠ 0 := by
      intro hzero
      have hdvd : (n : ℤ) ∣ valuationExponent :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd valuationExponent n).mp hzero
      have hle := Int.natAbs_le_of_dvd_ne_zero hdvd hvaluation
      simp only [Int.natAbs_natCast, n] at hle
      omega
    change Multiplicative.ofAdd ((valuationExponent : ℤ) : ZMod n) ≠ 1
    simpa using hcast

/-- The intersection of the open finite-index normal subgroups of `Kˣ` is
trivial. -/
theorem localMultiplicativeGroup_residuallyFinite
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    (⨅ H : OpenFiniteIndexNormalSubgroup Kˣ,
      H.toOpenNormalSubgroup.toSubgroup) = ⊥ := by
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_bot]
    by_contra hne
    obtain ⟨H, hxH⟩ :=
      exists_openFiniteIndexNormalSubgroup_not_mem_localMultiplicativeGroup K x hne
    exact hxH (Subgroup.mem_iInf.mp hx H)
  · exact bot_le

/-- The canonical map from a local multiplicative group to its completion by
open finite quotients is injective. -/
theorem topologicalProfiniteCompletionMap_injective_localField
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Function.Injective (topologicalProfiniteCompletionMap Kˣ) :=
  topologicalProfiniteCompletionMap_injective_of_iInf_eq_bot Kˣ
    (localMultiplicativeGroup_residuallyFinite K)

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.AbstractProfiniteCompletionComparison
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Comparison with the abstract profinite completion

The abstract profinite completion of a group is the completion formed from all
finite-index normal subgroups, without reference to a topology.  We realize it
by applying the open-quotient construction to a discrete copy of the group.

When every finite-index normal subgroup is open in the given topology, the
open-quotient completion and the abstract completion are canonically
isomorphic as topological groups.
-/

noncomputable section

open scoped Pointwise

namespace LocalClassFieldTheory

universe u v

/-- A copy of a group equipped with the discrete topology. -/
@[ext]
structure AbstractProfiniteSource (G : Type u) where
  /-- The underlying group element. -/
  val : G

namespace AbstractProfiniteSource

variable (G : Type u)

/-- The tautological equivalence between the discrete copy and the underlying type. -/
def equiv : AbstractProfiniteSource G ≃ G where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The discrete source copy inherits the group structure of `G`. -/
instance [Group G] : Group (AbstractProfiniteSource G) := (equiv G).group

/-- The abstract profinite source carries the discrete topology. -/
instance : TopologicalSpace (AbstractProfiniteSource G) := ⊥

/-- The topology on the abstract profinite source is discrete. -/
instance : DiscreteTopology (AbstractProfiniteSource G) := ⟨rfl⟩

/-- The discrete source copy of a group is a topological group. -/
instance [Group G] : IsTopologicalGroup (AbstractProfiniteSource G) := inferInstance

/-- The tautological multiplicative equivalence from the discrete copy. -/
def mulEquiv [Group G] : AbstractProfiniteSource G ≃* G where
  toEquiv := equiv G
  map_mul' _ _ := rfl

end AbstractProfiniteSource

/-- The abstract profinite completion formed from all finite-index normal
subgroups.  This is a stable, non-`abbrev` public object; its inverse-limit
realization is available through `abstractProfiniteCompletionEquivModel`. -/
noncomputable def AbstractProfiniteCompletion
    (G : Type u) [Group G] : ProfiniteGrp :=
  TopologicalProfiniteCompletion (AbstractProfiniteSource G)

/-- Canonical comparison with the concrete open-finite-quotient model used
to construct the abstract profinite completion. -/
noncomputable def abstractProfiniteCompletionEquivModel
    (G : Type u) [Group G] :
    AbstractProfiniteCompletion G ≃ₜ*
      TopologicalProfiniteCompletion (AbstractProfiniteSource G) := by
  change TopologicalProfiniteCompletion (AbstractProfiniteSource G) ≃ₜ*
    TopologicalProfiniteCompletion (AbstractProfiniteSource G)
  exact ContinuousMulEquiv.refl _

/-- The canonical dense class map from the discrete source into the stable
abstract completion. -/
noncomputable def abstractProfiniteCompletionClass
    (G : Type u) [Group G] :
    AbstractProfiniteSource G →ₜ* AbstractProfiniteCompletion G :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (abstractProfiniteCompletionEquivModel G).symm).comp
    (topologicalProfiniteCompletionMap (AbstractProfiniteSource G))

/-- The model equivalence sends an abstract completion class to the canonical topological class. -/
@[simp] theorem abstractProfiniteCompletionEquivModel_class
    (G : Type u) [Group G] (g : AbstractProfiniteSource G) :
    abstractProfiniteCompletionEquivModel G
        (abstractProfiniteCompletionClass G g) =
      topologicalProfiniteCompletionMap (AbstractProfiniteSource G) g :=
  (abstractProfiniteCompletionEquivModel G).apply_symm_apply _

/-- The canonical class map has dense range.  Clients can use this theorem
without knowing which inverse-limit model realizes the abstract completion. -/
theorem abstractProfiniteCompletionClass_denseRange
    (G : Type u) [Group G] :
    DenseRange (abstractProfiniteCompletionClass G) := by
  let e := abstractProfiniteCompletionEquivModel G
  have he : DenseRange e.symm := e.symm.surjective.denseRange
  have hmap :=
    topologicalProfiniteCompletionMap_denseRange (AbstractProfiniteSource G)
  change DenseRange
    ((e.symm : TopologicalProfiniteCompletion (AbstractProfiniteSource G) →
        AbstractProfiniteCompletion G) ∘
      topologicalProfiniteCompletionMap (AbstractProfiniteSource G))
  exact he.comp hmap e.symm.continuous_toFun

/-- Extend a continuous homomorphism from the discrete source across the
stable abstract profinite completion.  This is the representation-independent
universal-property entry point for `AbstractProfiniteCompletion`. -/
noncomputable def abstractProfiniteCompletionLift
    (G : Type u) [Group G]
    (P : ProfiniteGrp.{v})
    (f : AbstractProfiniteSource G →ₜ* P) :
    AbstractProfiniteCompletion G →ₜ* P :=
  (topologicalProfiniteCompletionLift P f).comp
    (ContinuousMonoidHom.toContinuousMonoidHom
      (abstractProfiniteCompletionEquivModel G))

/-- The universal lift agrees with the original map on abstract completion classes. -/
@[simp] theorem abstractProfiniteCompletionLift_class
    (G : Type u) [Group G]
    (P : ProfiniteGrp.{v})
    (f : AbstractProfiniteSource G →ₜ* P)
    (g : AbstractProfiniteSource G) :
    abstractProfiniteCompletionLift G P f
        (abstractProfiniteCompletionClass G g) = f g := by
  unfold abstractProfiniteCompletionLift
  change topologicalProfiniteCompletionLift P f
      (abstractProfiniteCompletionEquivModel G
        (abstractProfiniteCompletionClass G g)) = f g
  rw [abstractProfiniteCompletionEquivModel_class,
    topologicalProfiniteCompletionLift_map]

/-- Composing the universal lift with the class map recovers the source homomorphism. -/
@[simp] theorem abstractProfiniteCompletionLift_comp_class
    (G : Type u) [Group G]
    (P : ProfiniteGrp.{v})
    (f : AbstractProfiniteSource G →ₜ* P) :
    (abstractProfiniteCompletionLift G P f).comp
        (abstractProfiniteCompletionClass G) = f := by
  ext g
  exact abstractProfiniteCompletionLift_class G P f g

/-- A continuous homomorphism out of the stable abstract completion is
determined by its values on the canonical dense class map. -/
theorem abstractProfiniteCompletionLift_unique
    (G : Type u) [Group G]
    (P : ProfiniteGrp.{v})
    (f : AbstractProfiniteSource G →ₜ* P)
    (h : AbstractProfiniteCompletion G →ₜ* P)
    (hh : h.comp (abstractProfiniteCompletionClass G) = f) :
    h = abstractProfiniteCompletionLift G P f := by
  let e := abstractProfiniteCompletionEquivModel G
  let hModel :
      TopologicalProfiniteCompletion (AbstractProfiniteSource G) →ₜ* P :=
    h.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  have hModel_comp :
      hModel.comp
          (topologicalProfiniteCompletionMap (AbstractProfiniteSource G)) = f := by
    ext g
    simpa [hModel, e, abstractProfiniteCompletionClass] using
      DFunLike.congr_fun hh g
  have hModel_eq :=
    topologicalProfiniteCompletionLift_unique P f hModel hModel_comp
  apply ContinuousMonoidHom.ext
  intro x
  have hx := DFunLike.congr_fun hModel_eq (e x)
  change h (e.symm (e x)) =
    topologicalProfiniteCompletionLift P f (e x) at hx
  rw [e.symm_apply_apply] at hx
  change h x = topologicalProfiniteCompletionLift P f (e x)
  exact hx

section Comparison

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The model-valued completion map used internally to establish continuity. -/
 def abstractProfiniteCompletionModelMapMonoidHom :
    G →* TopologicalProfiniteCompletion (AbstractProfiniteSource G) :=
  (topologicalProfiniteCompletionMap (AbstractProfiniteSource G)).toMonoidHom.comp
    (AbstractProfiniteSource.mulEquiv G).symm.toMonoidHom

/-- The abstract completion map, viewed as a homomorphism from the original group. -/
def abstractProfiniteCompletionMapMonoidHom : G →* AbstractProfiniteCompletion G :=
  (ContinuousMonoidHom.toContinuousMonoidHom
    (abstractProfiniteCompletionEquivModel G).symm).toMonoidHom.comp
    (abstractProfiniteCompletionModelMapMonoidHom G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The completion map sends `g` to the class of its discrete source copy. -/
@[simp] theorem abstractProfiniteCompletionMapMonoidHom_apply (g : G) :
    abstractProfiniteCompletionMapMonoidHom G g =
      abstractProfiniteCompletionClass G
        ((AbstractProfiniteSource.mulEquiv G).symm g) :=
  by
    change (abstractProfiniteCompletionEquivModel G).symm
        (topologicalProfiniteCompletionMap (AbstractProfiniteSource G)
          ((AbstractProfiniteSource.mulEquiv G).symm g)) =
      (abstractProfiniteCompletionEquivModel G).symm
        (topologicalProfiniteCompletionMap (AbstractProfiniteSource G)
          ((AbstractProfiniteSource.mulEquiv G).symm g))
    rfl

/-- If every finite-index normal subgroup is open, the abstract completion map
is continuous for the original topology. -/
private theorem abstractProfiniteCompletionModelMapMonoidHom_continuous
    (hOpen : ∀ H : Subgroup G, H.Normal → H.FiniteIndex → IsOpen (H : Set G)) :
    Continuous (abstractProfiniteCompletionModelMapMonoidHom G) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro H
  let e : G ≃* AbstractProfiniteSource G :=
    (AbstractProfiniteSource.mulEquiv G).symm
  let K : Subgroup G := H.toOpenNormalSubgroup.toSubgroup.comap e.toMonoidHom
  have hKnormal : K.Normal :=
    H.toOpenNormalSubgroup.toSubgroup.normal_comap e.toMonoidHom
  have hKfinite : K.FiniteIndex := by
    constructor
    rw [H.toOpenNormalSubgroup.toSubgroup.index_comap_of_surjective e.surjective]
    exact H.finiteIndex'.index_ne_zero
  have hKopen : IsOpen (K : Set G) := hOpen K hKnormal hKfinite
  apply Continuous.mk
  intro s _
  change IsOpen
    ((fun g : G =>
      (QuotientGroup.mk (e g) :
        AbstractProfiniteSource G ⧸ H.toOpenNormalSubgroup.toSubgroup)) ⁻¹' s)
  let q : G → AbstractProfiniteSource G ⧸ H.toOpenNormalSubgroup.toSubgroup :=
    fun g => QuotientGroup.mk (e g)
  change IsOpen (q ⁻¹' s)
  rw [← Set.biUnion_preimage_singleton q s]
  refine isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ?_))
  let representative : G := e.symm (Quotient.out i)
  convert IsOpen.leftCoset hKopen representative using 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  nth_rw 1 [← QuotientGroup.out_eq' i, eq_comm, QuotientGroup.eq]
  simp only [representative, Set.mem_smul_set_iff_inv_smul_mem]
  change (Quotient.out i)⁻¹ * e x ∈ H.toOpenNormalSubgroup.toSubgroup ↔
    representative⁻¹ * x ∈ K
  simp [K, representative]

/-- If every finite-index normal subgroup is open, the abstract completion map
is continuous for the original topology. -/
theorem abstractProfiniteCompletionMapMonoidHom_continuous
    (hOpen : ∀ H : Subgroup G, H.Normal → H.FiniteIndex → IsOpen (H : Set G)) :
    Continuous (abstractProfiniteCompletionMapMonoidHom G) :=
  (abstractProfiniteCompletionEquivModel G).symm.continuous_toFun.comp
    (abstractProfiniteCompletionModelMapMonoidHom_continuous G hOpen)

/-- The canonical continuous map from the topological completion to the
abstract completion. -/
def topologicalProfiniteCompletionToAbstract
    (hOpen : ∀ H : Subgroup G, H.Normal → H.FiniteIndex → IsOpen (H : Set G)) :
    TopologicalProfiniteCompletion G →ₜ* AbstractProfiniteCompletion G :=
  topologicalProfiniteCompletionLift
    (AbstractProfiniteCompletion G)
    { toMonoidHom := abstractProfiniteCompletionMapMonoidHom G
      continuous_toFun := abstractProfiniteCompletionMapMonoidHom_continuous G hOpen }

/-- The comparison map agrees with the abstract completion map on the source group. -/
theorem topologicalProfiniteCompletionToAbstract_map
    (hOpen : ∀ H : Subgroup G, H.Normal → H.FiniteIndex → IsOpen (H : Set G))
    (g : G) :
    topologicalProfiniteCompletionToAbstract G hOpen
        (topologicalProfiniteCompletionMap G g) =
      abstractProfiniteCompletionClass G
        ((AbstractProfiniteSource.mulEquiv G).symm g) := by
  unfold topologicalProfiniteCompletionToAbstract
  rw [topologicalProfiniteCompletionLift_map]
  exact abstractProfiniteCompletionMapMonoidHom_apply G g

/-- The canonical continuous map from the abstract completion to the
topological completion. -/
def abstractProfiniteCompletionToTopological :
    AbstractProfiniteCompletion G →ₜ* TopologicalProfiniteCompletion G :=
  abstractProfiniteCompletionLift G
    (TopologicalProfiniteCompletion G)
    { toMonoidHom :=
        (topologicalProfiniteCompletionMap G).toMonoidHom.comp
          (AbstractProfiniteSource.mulEquiv G).toMonoidHom
      continuous_toFun := continuous_of_discreteTopology }

/-- The reverse comparison map agrees with the topological completion map on the discrete source. -/
theorem abstractProfiniteCompletionToTopological_map
    (g : AbstractProfiniteSource G) :
    abstractProfiniteCompletionToTopological G
        (abstractProfiniteCompletionClass G g) =
      topologicalProfiniteCompletionMap G (AbstractProfiniteSource.mulEquiv G g) := by
  unfold abstractProfiniteCompletionToTopological
  rw [abstractProfiniteCompletionLift_class]
  rfl

/-- Under the condition that all finite-index normal subgroups are open, the
open-quotient completion is canonically the abstract profinite completion. -/
def topologicalProfiniteCompletion_compare_abstract
    (hOpen : ∀ H : Subgroup G, H.Normal → H.FiniteIndex → IsOpen (H : Set G)) :
    TopologicalProfiniteCompletion G ≃ₜ* AbstractProfiniteCompletion G := by
  let forward := topologicalProfiniteCompletionToAbstract G hOpen
  let backward := abstractProfiniteCompletionToTopological G
  have hleft : backward.comp forward = ContinuousMonoidHom.id _ := by
    calc
      backward.comp forward =
          topologicalProfiniteCompletionLift
            (TopologicalProfiniteCompletion G)
            (topologicalProfiniteCompletionMap G) := by
        apply topologicalProfiniteCompletionLift_unique
        ext g
        simp [backward, forward,
          topologicalProfiniteCompletionToAbstract_map,
          abstractProfiniteCompletionToTopological_map]
      _ = ContinuousMonoidHom.id _ := by
        symm
        apply topologicalProfiniteCompletionLift_unique
        rfl
  have hright : forward.comp backward = ContinuousMonoidHom.id _ := by
    calc
      forward.comp backward =
          abstractProfiniteCompletionLift G
            (AbstractProfiniteCompletion G)
            (abstractProfiniteCompletionClass G) := by
        apply abstractProfiniteCompletionLift_unique
        ext g
        simp [backward, forward,
          topologicalProfiniteCompletionToAbstract_map,
          abstractProfiniteCompletionToTopological_map]
      _ = ContinuousMonoidHom.id _ := by
        symm
        apply abstractProfiniteCompletionLift_unique
        rfl
  let e : TopologicalProfiniteCompletion G ≃* AbstractProfiniteCompletion G :=
    { toFun := forward
      invFun := backward
      left_inv := fun x => by
        have hx := congrArg (fun f => f x) hleft
        simpa using hx
      right_inv := fun y => by
        have hy := congrArg (fun f => f y) hright
        simpa using hy
      map_mul' := forward.map_mul }
  exact ContinuousMulEquiv.mk e forward.continuous_toFun backward.continuous_toFun

end Comparison

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.FiniteAbelianQuotientKernels
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Kernels attached to finite abelian subextensions

Every finite abelian subextension of the fixed separable closure determines
an open normal subgroup of the absolute topological abelianization.  This
module identifies its pullback along the absolute Artin map with the ordinary
norm subgroup.  The finite local existence theorem then shows that these
pullbacks are cofinal among the open finite-index subgroups of the local
multiplicative group.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped IsMulCommutative

open LocalFieldTheory RamificationTheory
open ClassFormation CyclicCohomology

variable (K : Type) [Field K]

/-- Restriction from the absolute topological abelianization to the Galois
group of a finite abelian subextension. -/
noncomputable def absoluteAbelianRestriction
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    localAbsoluteAbelianProfinite K →ₜ* Gal(E / K) := by
  let r : intrinsicAbsoluteGalois K →* Gal(E / K) :=
    AlgEquiv.restrictNormalHom E
  have hcomm : commutator (intrinsicAbsoluteGalois K) ≤ r.ker :=
    Group.Abelianization.commutator_le_ker r
  have hkerClosed : IsClosed (r.ker : Set (intrinsicAbsoluteGalois K)) := by
    rw [IntermediateField.restrictNormalHom_ker]
    exact IntermediateField.fixingSubgroup_isClosed E
  have hclosure :
      (commutator (intrinsicAbsoluteGalois K)).topologicalClosure ≤ r.ker :=
    (commutator (intrinsicAbsoluteGalois K)).topologicalClosure_minimal
      hcomm hkerClosed
  let q : localAbsoluteAbelianProfinite K →* Gal(E / K) :=
    QuotientGroup.lift
      (commutator (intrinsicAbsoluteGalois K)).topologicalClosure r
      (fun σ hσ ↦ MonoidHom.mem_ker.mp (hclosure hσ))
  exact
    { q with
      continuous_toFun := by
        apply (QuotientGroup.isQuotientMap_mk
          (commutator (intrinsicAbsoluteGalois K)).topologicalClosure).continuous_iff.2
        refine (InfiniteGalois.restrictNormalHom_continuous E).congr ?_
        intro σ
        rfl }

/-- States the theorem `absoluteAbelianRestriction_mk`. -/
@[simp]
theorem absoluteAbelianRestriction_mk
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (σ : intrinsicAbsoluteGalois K) :
    absoluteAbelianRestriction K E
        (QuotientGroup.mk σ : localAbsoluteAbelianProfinite K) =
      AlgEquiv.restrictNormalHom E σ :=
  rfl

/-- Restriction to a finite Galois subextension is onto after passing to the
absolute topological abelianization. -/
theorem absoluteAbelianRestriction_surjective
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    Function.Surjective (absoluteAbelianRestriction K E) := by
  intro τ
  rcases AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := E) (E := SeparableClosure K) τ with ⟨σ, rfl⟩
  exact ⟨QuotientGroup.mk σ, absoluteAbelianRestriction_mk K E σ⟩

/-- The open normal kernel attached to a finite abelian subextension. -/
noncomputable def absoluteAbelianRestrictionKernel
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    OpenNormalSubgroup (localAbsoluteAbelianProfinite K) where
  toOpenSubgroup :=
    { toSubgroup := (absoluteAbelianRestriction K E).toMonoidHom.ker
      isOpen' := by
        change IsOpen ((absoluteAbelianRestriction K E) ⁻¹' {1})
        exact (isOpen_discrete {1}).preimage
          (absoluteAbelianRestriction K E).continuous_toFun }
  isNormal' := by infer_instance

/-- States the theorem `mem_absoluteAbelianRestrictionKernel_iff`. -/
@[simp]
theorem mem_absoluteAbelianRestrictionKernel_iff
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E]
    (x : localAbsoluteAbelianProfinite K) :
    x ∈ absoluteAbelianRestrictionKernel K E ↔
      absoluteAbelianRestriction K E x = 1 :=
  Iff.rfl

/-- Pulling the restriction kernel back to the absolute Galois group gives
the fixing subgroup of the original finite subextension. -/
theorem absoluteFiniteQuotientPreimage_restrictionKernel
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    (absoluteFiniteQuotientPreimage K
      (absoluteAbelianRestrictionKernel K E)).toSubgroup =
        E.fixingSubgroup := by
  ext σ
  change absoluteAbelianRestriction K E
      (QuotientGroup.mk σ : localAbsoluteAbelianProfinite K) = 1 ↔
    σ ∈ E.fixingSubgroup
  rw [absoluteAbelianRestriction_mk,
    ← IntermediateField.restrictNormalHom_ker E]
  rfl

/-- The finite field cut out by the restriction kernel is the original
finite abelian subextension. -/
theorem absoluteFiniteQuotientField_restrictionKernel
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    absoluteFiniteQuotientField K (absoluteAbelianRestrictionKernel K E) = E := by
  change IntermediateField.fixedField
      (absoluteFiniteQuotientPreimage K
        (absoluteAbelianRestrictionKernel K E)).toSubgroup = E
  rw [absoluteFiniteQuotientPreimage_restrictionKernel,
    InfiniteGalois.fixedField_fixingSubgroup]

section LocalField

variable [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Pulling a finite restriction kernel back along the absolute local Artin
map gives exactly the norm subgroup of that finite abelian extension. -/
theorem separableAbsoluteLocalArtinMap_preimage_restrictionKernel
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    (topologicalProfiniteCompletionPreimageIndex
      (localAbsoluteAbelianProfinite K)
      (separableAbsoluteLocalArtinMap K)
      (absoluteAbelianRestrictionKernel K E)).toOpenNormalSubgroup.toSubgroup =
        localNormSubgroup K E := by
  let N := absoluteAbelianRestrictionKernel K E
  ext a
  change separableAbsoluteLocalArtinMap K a ∈ N ↔
    a ∈ localNormSubgroup K E
  have hfield : absoluteFiniteQuotientField K N = E := by
    dsimp only [N]
    exact absoluteFiniteQuotientField_restrictionKernel K E
  constructor
  · intro ha
    have hfinite : absoluteFiniteArtinMap K N a = 1 := by
      rw [← separableAbsoluteLocalArtinMap_finiteProjection K N a]
      exact (QuotientGroup.eq_one_iff
        (separableAbsoluteLocalArtinMap K a)).2 ha
    have hker : a ∈ (absoluteFiniteArtinMap K N).toMonoidHom.ker :=
      MonoidHom.mem_ker.mpr hfinite
    rw [absoluteFiniteArtinMap_ker, hfield] at hker
    exact hker
  · intro ha
    have hker : a ∈ (absoluteFiniteArtinMap K N).toMonoidHom.ker := by
      rw [absoluteFiniteArtinMap_ker, hfield]
      exact ha
    apply (QuotientGroup.eq_one_iff
      (separableAbsoluteLocalArtinMap K a)).mp
    calc
      (QuotientGroup.mk (separableAbsoluteLocalArtinMap K a) :
          localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) =
        absoluteFiniteArtinMap K N a :=
          separableAbsoluteLocalArtinMap_finiteProjection K N a
      _ = 1 := MonoidHom.mem_ker.mp hker

/-- The pullbacks of finite abelian restriction kernels are cofinal among
the open finite-index normal subgroups of `Kˣ`.  This is the arithmetic
input for injectivity of the canonical map from the topological profinite
completion. -/
theorem separableAbsoluteLocalArtinMap_preimage_cofinal
    (H : OpenFiniteIndexNormalSubgroup Kˣ) :
    ∃ N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K),
      topologicalProfiniteCompletionPreimageIndex
        (localAbsoluteAbelianProfinite K)
        (separableAbsoluteLocalArtinMap K) N ≤ H := by
  let Hnative : OpenFiniteIndexSubgroup K :=
    ⟨H.toOpenNormalSubgroup.toSubgroup,
      H.toOpenNormalSubgroup.isOpen', H.finiteIndex'⟩
  rcases finiteAbelianNormSubgroupMap_surjective K Hnative with ⟨L, hL⟩
  let E : IntermediateField K (SeparableClosure K) :=
    abstractFixedField K (SeparableClosure K) L.field
  let : Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) L.field
        (le_baseField L.field)) :=
    finiteAbelianSubextension_finite_over_absoluteBase K L
  let : FiniteDimensional K E :=
    abstractFixedField_finiteDimensional
      K (SeparableClosure K) L.field inferInstance
  let : IsAbelianGalois K E :=
    finiteAbelianSubextension_fixedField_isAbelianGalois K L
  refine ⟨absoluteAbelianRestrictionKernel K E, ?_⟩
  change
    (topologicalProfiniteCompletionPreimageIndex
      (localAbsoluteAbelianProfinite K)
      (separableAbsoluteLocalArtinMap K)
      (absoluteAbelianRestrictionKernel K E)).toOpenNormalSubgroup.toSubgroup ≤
        H.toOpenNormalSubgroup.toSubgroup
  rw [separableAbsoluteLocalArtinMap_preimage_restrictionKernel]
  have hsubgroup :
      localNormSubgroup K E = H.toOpenNormalSubgroup.toSubgroup := by
    simpa only [finiteAbelianNormSubgroupMap, finiteAbelianNormSubgroup,
      Hnative, E] using
        congrArg OpenFiniteIndexSubgroup.subgroup hL
  rw [hsubgroup]

end LocalField

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.ProfiniteLocalReciprocity
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Profinite local reciprocity

The absolute Artin map constructed from the compatible finite reciprocity
maps is transported from the fixed separable closure to Mathlib's usual
algebraic-closure absolute Galois group.  Its canonical extension to the
topological profinite completion is then automatically onto.  Injectivity
is supplied by the arithmetic cofinality consequence of the finite local
existence theorem.
-/

noncomputable section

open CategoryTheory

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Restriction to the separable closure gives the canonical topological
identification between the usual and separable absolute Galois groups. -/
noncomputable def standardToSeparableAbsoluteGaloisEquiv :
    _root_.Field.absoluteGaloisGroup K ≃ₜ* intrinsicAbsoluteGalois K :=
  RamificationTheory.Field.absoluteGaloisGroup.separableClosureContinuousMulEquiv K

/-- The induced canonical identification from the separable absolute
topological abelianization to Mathlib's usual one. -/
noncomputable def separableToStandardAbsoluteAbelianizationEquiv :
    TopologicalAbelianization (intrinsicAbsoluteGalois K) ≃ₜ*
      _root_.Field.absoluteGaloisGroupAbelianization K :=
  (topologicalAbelianizationCongr
    (standardToSeparableAbsoluteGaloisEquiv K)).symm

/-- The separable model makes the standard absolute abelianization totally disconnected. -/
noncomputable instance standardLocalAbsoluteAbelianization_totallyDisconnectedSpace :
    TotallyDisconnectedSpace
      (_root_.Field.absoluteGaloisGroupAbelianization K) :=
  Homeomorph.totallyDisconnectedSpace
    (separableToStandardAbsoluteAbelianizationEquiv K).toHomeomorph

/-- The standard absolute abelianization is compact via the separable-model equivalence. -/
noncomputable instance standardLocalAbsoluteAbelianization_compactSpace :
    CompactSpace (_root_.Field.absoluteGaloisGroupAbelianization K) :=
  Homeomorph.compactSpace
    (separableToStandardAbsoluteAbelianizationEquiv K).toHomeomorph

/-- The standard absolute abelianization is Hausdorff via the separable-model equivalence. -/
noncomputable instance standardLocalAbsoluteAbelianization_t2Space :
    T2Space (_root_.Field.absoluteGaloisGroupAbelianization K) :=
  by
    have htarget : T2Space Gal(localMaximalAbelianExtension K / K) :=
      krullTopology_t2
    have hsource : T2Space
        (TopologicalAbelianization (intrinsicAbsoluteGalois K)) :=
      @Homeomorph.t2Space _ _ _ _ htarget
        (localAbsoluteAbelianizationEquiv K).symm.toHomeomorph
    exact @Homeomorph.t2Space _ _ _ _ hsource
      (separableToStandardAbsoluteAbelianizationEquiv K).toHomeomorph

/-- The usual absolute Galois topological abelianization, packaged as a stable
profinite group. -/
noncomputable def standardLocalAbsoluteAbelianProfinite
    (K : Type) [Field K] : ProfiniteGrp :=
  ProfiniteGrp.of (_root_.Field.absoluteGaloisGroupAbelianization K)

/-- The canonical extension of the separable absolute Artin map to the
open-finite-quotient completion of the local multiplicative group. -/
noncomputable def separableProfiniteLocalReciprocityHom :
    TopologicalProfiniteCompletion Kˣ →ₜ*
      localAbsoluteAbelianProfinite K :=
  topologicalProfiniteCompletionLift
    (localAbsoluteAbelianProfinite K)
    (separableAbsoluteLocalArtinMap K)

/-- The separable reciprocity lift agrees with the Artin map on canonical completion points. -/
@[simp]
theorem separableProfiniteLocalReciprocityHom_map (a : Kˣ) :
    separableProfiniteLocalReciprocityHom K
        (topologicalProfiniteCompletionMap Kˣ a) =
      separableAbsoluteLocalArtinMap K a :=
  topologicalProfiniteCompletionLift_map
    (localAbsoluteAbelianProfinite K)
    (separableAbsoluteLocalArtinMap K) a

/-- Composing the separable reciprocity lift with the completion map recovers the Artin map. -/
@[simp]
theorem separableProfiniteLocalReciprocityHom_comp_completionMap :
    (separableProfiniteLocalReciprocityHom K).comp
        (topologicalProfiniteCompletionMap Kˣ) =
      separableAbsoluteLocalArtinMap K :=
  topologicalProfiniteCompletionLift_comp_map
    (localAbsoluteAbelianProfinite K)
    (separableAbsoluteLocalArtinMap K)

/-- The separable profinite reciprocity homomorphism is onto. -/
theorem separableProfiniteLocalReciprocityHom_surjective :
    Function.Surjective (separableProfiniteLocalReciprocityHom K) :=
  topologicalProfiniteCompletionLift_surjective_of_denseRange
    (localAbsoluteAbelianProfinite K)
    (separableAbsoluteLocalArtinMap K)
    (separableAbsoluteLocalArtinMap_denseRange K)

/-- Finite local existence makes the separable profinite reciprocity
homomorphism one-to-one. -/
theorem separableProfiniteLocalReciprocityHom_injective :
    Function.Injective (separableProfiniteLocalReciprocityHom K) :=
  topologicalProfiniteCompletionLift_injective_of_preimage_cofinal
    (localAbsoluteAbelianProfinite K)
    (separableAbsoluteLocalArtinMap K)
    (separableAbsoluteLocalArtinMap_preimage_cofinal K)

/-- Profinite local reciprocity for the fixed separable closure. -/
noncomputable def separableProfiniteLocalReciprocity :
    TopologicalProfiniteCompletion Kˣ ≃ₜ*
      localAbsoluteAbelianProfinite K :=
  { Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (separableProfiniteLocalReciprocityHom K)
        ⟨separableProfiniteLocalReciprocityHom_injective K,
          separableProfiniteLocalReciprocityHom_surjective K⟩)
      (separableProfiniteLocalReciprocityHom K).continuous_toFun with
    map_mul' := (separableProfiniteLocalReciprocityHom K).map_mul }

/-- The separable reciprocity equivalence has the same underlying map as its lifted homomorphism. -/
@[simp]
theorem separableProfiniteLocalReciprocity_apply
    (x : TopologicalProfiniteCompletion Kˣ) :
    separableProfiniteLocalReciprocity K x =
      separableProfiniteLocalReciprocityHom K x :=
  rfl

/-- The forward transport from the separable to the usual absolute
topological abelianization, as a continuous homomorphism. -/
noncomputable def separableToStandardAbsoluteAbelianizationHom :
    localAbsoluteAbelianProfinite K →ₜ*
      standardLocalAbsoluteAbelianProfinite K :=
  ContinuousMonoidHom.toContinuousMonoidHom
    (separableToStandardAbsoluteAbelianizationEquiv K)

/-- The absolute local Artin map with Mathlib's usual algebraic-closure
absolute Galois group as target. -/
noncomputable def absoluteLocalArtinMap :
    Kˣ →ₜ* standardLocalAbsoluteAbelianProfinite K :=
  (separableToStandardAbsoluteAbelianizationHom K).comp
    (separableAbsoluteLocalArtinMap K)

/-- Transporting the separable Artin map to the standard model gives the absolute Artin map. -/
@[simp]
theorem separableToStandardAbsoluteAbelianizationEquiv_symm_artinMap
    (a : Kˣ) :
    (separableToStandardAbsoluteAbelianizationEquiv K).symm
        (absoluteLocalArtinMap K a) =
      separableAbsoluteLocalArtinMap K a := by
  change
    (separableToStandardAbsoluteAbelianizationEquiv K).symm
        (separableToStandardAbsoluteAbelianizationEquiv K
          (separableAbsoluteLocalArtinMap K a)) =
      separableAbsoluteLocalArtinMap K a
  exact (separableToStandardAbsoluteAbelianizationEquiv K).symm_apply_apply _

/-- The usual absolute local Artin map has dense image. -/
theorem absoluteLocalArtinMap_denseRange :
    DenseRange (absoluteLocalArtinMap K) := by
  let e := separableToStandardAbsoluteAbelianizationEquiv K
  change DenseRange (fun a => e (separableAbsoluteLocalArtinMap K a))
  exact e.surjective.denseRange.comp
    (separableAbsoluteLocalArtinMap_denseRange K) e.continuous

/-- The canonical homomorphism from the topological profinite completion of
`K×` to the usual absolute Galois topological abelianization. -/
noncomputable def profiniteLocalReciprocityHom :
    TopologicalProfiniteCompletion Kˣ →ₜ*
      standardLocalAbsoluteAbelianProfinite K :=
  topologicalProfiniteCompletionLift
    (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K)

/-- The standard reciprocity lift agrees with the absolute Artin map on canonical completion points. -/
@[simp]
theorem profiniteLocalReciprocityHom_map (a : Kˣ) :
    profiniteLocalReciprocityHom K
        (topologicalProfiniteCompletionMap Kˣ a) =
      absoluteLocalArtinMap K a :=
  topologicalProfiniteCompletionLift_map
    (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K) a

/-- The profinite reciprocity homomorphism extends the absolute Artin map. -/
@[simp]
theorem profiniteLocalReciprocityHom_comp_completionMap :
    (profiniteLocalReciprocityHom K).comp
        (topologicalProfiniteCompletionMap Kˣ) =
      absoluteLocalArtinMap K :=
  topologicalProfiniteCompletionLift_comp_map
    (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K)

/-- Dense range of the absolute Artin map and compactness of the completion
make the profinite reciprocity homomorphism onto. -/
theorem profiniteLocalReciprocityHom_surjective :
    Function.Surjective (profiniteLocalReciprocityHom K) :=
  topologicalProfiniteCompletionLift_surjective_of_denseRange
    (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K)
      (absoluteLocalArtinMap_denseRange K)

/-- Finite target projections agree with projection of the absolute Artin
map on the dense copy of `K×`. -/
@[simp]
theorem profiniteLocalReciprocityHom_finiteProjection_map
    (N : OpenNormalSubgroup (standardLocalAbsoluteAbelianProfinite K))
    (a : Kˣ) :
    topologicalProfiniteCompletionFiniteProjection
        (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K) N
        (topologicalProfiniteCompletionMap Kˣ a) =
      QuotientGroup.mk' N.toSubgroup (absoluteLocalArtinMap K a) :=
  topologicalProfiniteCompletionFiniteProjection_map
    (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K) N a

/-- The profinite reciprocity homomorphism is the unique continuous
homomorphism extending the absolute local Artin map. -/
theorem profiniteLocalReciprocityHom_unique
    (f : TopologicalProfiniteCompletion Kˣ →ₜ*
      standardLocalAbsoluteAbelianProfinite K)
    (hf : f.comp (topologicalProfiniteCompletionMap Kˣ) =
      absoluteLocalArtinMap K) :
    f = profiniteLocalReciprocityHom K :=
  topologicalProfiniteCompletionLift_unique
    (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K) f hf

/-- The canonical lift to the usual absolute abelianization is transport of
the corresponding separable lift. -/
theorem profiniteLocalReciprocityHom_eq_transport :
    profiniteLocalReciprocityHom K =
      (separableToStandardAbsoluteAbelianizationHom K).comp
        (separableProfiniteLocalReciprocityHom K) := by
  symm
  apply profiniteLocalReciprocityHom_unique K
  apply ContinuousMonoidHom.ext
  intro a
  change
    separableToStandardAbsoluteAbelianizationEquiv K
        (separableProfiniteLocalReciprocityHom K
          (topologicalProfiniteCompletionMap Kˣ a)) =
      absoluteLocalArtinMap K a
  rw [separableProfiniteLocalReciprocityHom_map]
  rfl

/-- The canonical lift to the usual absolute abelianization is one-to-one. -/
theorem profiniteLocalReciprocityHom_injective :
    Function.Injective (profiniteLocalReciprocityHom K) := by
  rw [profiniteLocalReciprocityHom_eq_transport K]
  exact (separableToStandardAbsoluteAbelianizationEquiv K).injective.comp
    (separableProfiniteLocalReciprocityHom_injective K)

/-- **Profinite local reciprocity.** The topological profinite completion of
the local multiplicative group is canonically continuously isomorphic to the
topological abelianization of Mathlib's usual absolute Galois group. -/
noncomputable def profiniteLocalReciprocity :
    TopologicalProfiniteCompletion Kˣ ≃ₜ*
      standardLocalAbsoluteAbelianProfinite K :=
  { Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (profiniteLocalReciprocityHom K)
        ⟨profiniteLocalReciprocityHom_injective K,
          profiniteLocalReciprocityHom_surjective K⟩)
      (profiniteLocalReciprocityHom K).continuous_toFun with
    map_mul' := (profiniteLocalReciprocityHom K).map_mul }

/-- The standard reciprocity equivalence has the same underlying map as its lifted homomorphism. -/
@[simp]
theorem profiniteLocalReciprocity_apply
    (x : TopologicalProfiniteCompletion Kˣ) :
    profiniteLocalReciprocity K x =
      profiniteLocalReciprocityHom K x :=
  rfl

/-- Profinite reciprocity restricts to the absolute local Artin map on the
dense copy of the local multiplicative group. -/
@[simp]
theorem profiniteLocalReciprocity_completionMap (a : Kˣ) :
    profiniteLocalReciprocity K
        (topologicalProfiniteCompletionMap Kˣ a) =
      absoluteLocalArtinMap K a :=
  profiniteLocalReciprocityHom_map K a

/-- The absolute local Artin map is injective. -/
theorem absoluteLocalArtinMap_injective :
    Function.Injective (absoluteLocalArtinMap K) := by
  intro x y hxy
  apply topologicalProfiniteCompletionMap_injective_localField K
  apply (profiniteLocalReciprocity K).injective
  rw [profiniteLocalReciprocity_completionMap,
    profiniteLocalReciprocity_completionMap]
  exact hxy

/-- Every finite quotient projection of profinite reciprocity is the finite
projection canonically induced by the absolute local Artin map. -/
theorem profiniteLocalReciprocity_finiteProjection
    (N : OpenNormalSubgroup (standardLocalAbsoluteAbelianProfinite K))
    (x : TopologicalProfiniteCompletion Kˣ) :
    QuotientGroup.mk' N.toSubgroup (profiniteLocalReciprocity K x) =
      topologicalProfiniteCompletionFiniteProjection
        (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K) N x := by
  let lhs : TopologicalProfiniteCompletion Kˣ →
      (((standardLocalAbsoluteAbelianProfinite K).toFiniteQuotientFunctor ⋙
        forget₂ FiniteGrp ProfiniteGrp).obj N : Type) :=
    fun y => QuotientGroup.mk' N.toSubgroup (profiniteLocalReciprocity K y)
  let rhs : TopologicalProfiniteCompletion Kˣ →
      (((standardLocalAbsoluteAbelianProfinite K).toFiniteQuotientFunctor ⋙
        forget₂ FiniteGrp ProfiniteGrp).obj N : Type) :=
    fun y => topologicalProfiniteCompletionFiniteProjection
      (standardLocalAbsoluteAbelianProfinite K) (absoluteLocalArtinMap K) N y
  have hlhs : Continuous lhs := by
    let : DiscreteTopology
        (standardLocalAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :=
      QuotientGroup.discreteTopology N.isOpen'
    let q :
        (standardLocalAbsoluteAbelianProfinite K ⧸ N.toSubgroup) →ₜ*
          (((standardLocalAbsoluteAbelianProfinite K).toFiniteQuotientFunctor ⋙
            forget₂ FiniteGrp ProfiniteGrp).obj N : Type) :=
      { toFun := id
        map_one' := rfl
        map_mul' := by intro a b; rfl
        continuous_toFun := continuous_of_discreteTopology }
    exact q.continuous_toFun.comp
      (QuotientGroup.continuous_mk.comp
        (profiniteLocalReciprocity K).continuous)
  have hrhs : Continuous rhs :=
    (topologicalProfiniteCompletionFiniteProjection
      (standardLocalAbsoluteAbelianProfinite K)
      (absoluteLocalArtinMap K) N).continuous_toFun
  have heq : lhs = rhs :=
    (topologicalProfiniteCompletionMap_denseRange Kˣ).equalizer
      hlhs hrhs <| by
        funext a
        change
          QuotientGroup.mk' N.toSubgroup
              (profiniteLocalReciprocity K
                (topologicalProfiniteCompletionMap Kˣ a)) =
            topologicalProfiniteCompletionFiniteProjection
              (standardLocalAbsoluteAbelianProfinite K)
              (absoluteLocalArtinMap K) N
              (topologicalProfiniteCompletionMap Kˣ a)
        rw [profiniteLocalReciprocity_completionMap,
          profiniteLocalReciprocityHom_finiteProjection_map]
  exact congrFun heq x

/-- Profinite local reciprocity is the unique continuous multiplicative
equivalence whose composite with the completion map is the absolute Artin
map. -/
theorem profiniteLocalReciprocity_unique
    (e : TopologicalProfiniteCompletion Kˣ ≃ₜ*
      standardLocalAbsoluteAbelianProfinite K)
    (he : (ContinuousMonoidHom.toContinuousMonoidHom e).comp
        (topologicalProfiniteCompletionMap Kˣ) =
      absoluteLocalArtinMap K) :
    e = profiniteLocalReciprocity K := by
  apply ContinuousMulEquiv.ext
  intro x
  have hhom := profiniteLocalReciprocityHom_unique K
    (ContinuousMonoidHom.toContinuousMonoidHom e) he
  exact DFunLike.congr_fun hhom x

/-- Mathlib's absolute Galois abelianization is canonically the inverse limit
of its finite quotients, after transport from the fixed separable closure. -/
noncomputable def standardAbsoluteGaloisAbelianizationLimitEquiv :
    ContinuousMulEquiv (standardLocalAbsoluteAbelianProfinite K)
      (absoluteFiniteArtinLimit K) :=
  (separableToStandardAbsoluteAbelianizationEquiv K).symm.trans
    (absoluteGaloisAbelianizationLimitEquiv K)

/-- Every finite projection of the absolute Artin map is its corresponding
finite local Artin coordinate after canonical transport to the separable
closure model. -/
@[simp]
theorem absoluteLocalArtinMap_finiteProjection
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K))
    (a : Units K) :
    QuotientGroup.mk' N.toSubgroup
        ((separableToStandardAbsoluteAbelianizationEquiv K).symm
          (absoluteLocalArtinMap K a)) =
      absoluteFiniteArtinMap K N a := by
  rw [separableToStandardAbsoluteAbelianizationEquiv_symm_artinMap]
  exact separableAbsoluteLocalArtinMap_finiteProjection K N a

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.ProfiniteLocalReciprocity
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Profinite local reciprocity

For a nonarchimedean local field `K`, the profinite completion of `Kˣ` with
respect to its open finite-index normal subgroups is continuously
multiplicatively equivalent to the topological abelianization of Mathlib's
absolute Galois group of `K`.
-/

noncomputable section

namespace ClassFieldTheory

/-- **Profinite local reciprocity.** The topological profinite completion of
the multiplicative group of a nonarchimedean local field is continuously
multiplicatively equivalent to its absolute Galois abelianization. -/
theorem profiniteLocalReciprocity
    (K : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Nonempty
      (LocalClassFieldTheory.TopologicalProfiniteCompletion Kˣ ≃ₜ*
        _root_.Field.absoluteGaloisGroupAbelianization K) := by
  exact ⟨LocalClassFieldTheory.profiniteLocalReciprocity K⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.AbsoluteArtinRestriction
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
/-!
# Actual finite values of the absolute local Artin map

Projecting the absolute Artin map to a finite abelian subextension recovers
its canonical finite Artin map, not merely the same norm kernel.
-/

noncomputable section

namespace ClassFieldTower.Martinet.Shafarevich

open LocalClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem absoluteAbelianRestriction_finiteProjection
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K))
    (x : localAbsoluteAbelianProfinite K) :
    absoluteAbelianRestriction K (absoluteFiniteQuotientField K N) x =
      absoluteFiniteQuotientEquiv K N (QuotientGroup.mk x) := by
  refine QuotientGroup.induction_on x fun sigma ↦ ?_
  rw [absoluteAbelianRestriction_mk, absoluteFiniteQuotientEquiv_mk_mk]

private theorem separableAbsoluteLocalArtinMap_finiteQuotientRestriction
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) (a : Kˣ) :
    absoluteAbelianRestriction K (absoluteFiniteQuotientField K N)
        (separableAbsoluteLocalArtinMap K a) =
      abelianLocalArtinMap K (absoluteFiniteQuotientField K N) a := by
  rw [absoluteAbelianRestriction_finiteProjection]
  change absoluteFiniteQuotientEquiv K N
    (QuotientGroup.mk' N.toSubgroup (separableAbsoluteLocalArtinMap K a)) = _
  rw [separableAbsoluteLocalArtinMap_finiteProjection]
  exact (absoluteFiniteQuotientEquiv K N).apply_symm_apply _

/-- The actual absolute Artin value restricts to the actual finite abelian
local Artin value. -/
theorem separableAbsoluteLocalArtinMap_restriction
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] (a : Kˣ) :
    absoluteAbelianRestriction K E (separableAbsoluteLocalArtinMap K a) =
      abelianLocalArtinMap K E a := by
  generalize hN : absoluteAbelianRestrictionKernel K E = N
  have hfield : absoluteFiniteQuotientField K N = E := by
    rw [← hN, absoluteFiniteQuotientField_restrictionKernel]
  subst E
  exact separableAbsoluteLocalArtinMap_finiteQuotientRestriction K N a

/-- The same finite-value comparison for the usual algebraic-closure
absolute Artin map. -/
theorem absoluteLocalArtinMap_restriction
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] (a : Kˣ) :
    absoluteAbelianRestriction K E
        ((separableToStandardAbsoluteAbelianizationEquiv K).symm
          (absoluteLocalArtinMap K a)) =
      abelianLocalArtinMap K E a := by
  rw [separableToStandardAbsoluteAbelianizationEquiv_symm_artinMap]
  exact separableAbsoluteLocalArtinMap_restriction K E a

end ClassFieldTower.Martinet.Shafarevich

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.All
section


















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/















set_option autoImplicit false

/-!
# Infinite local class field theory

Public aggregate for the topological profinite completion, compatible finite
Artin maps, the absolute local Artin map, and the profinite local reciprocity
equivalence.
-/

end

-- Begin source: ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeSplitsCompletely
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Complete splitting of a finite prime
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ClassFieldTheory

universe u v

/-- A finite prime splits completely when every prime above it has
ramification index and inertia degree equal to one. -/
def FinitePrimeSplitsCompletely
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 L),
    w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧
      w.asIdeal.inertiaDeg (𝓞 K) = 1

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.All
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

end
