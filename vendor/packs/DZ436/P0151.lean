-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import DZ436.P0010
public import DZ436.P0001
public import DZ436.P0079
public import DZ436.P0008
public import DZ436.P0034
public import DZ436.P0038
public import DZ436.P0064
public import DZ436.P0074
public import DZ436.P0068
public import DZ436.P0070

@[expose] public section

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.NormTopology
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Abstract reciprocity: the norm topology

The neighbourhood basis at zero consists literally of the norm subgroups
`N_{L/K} A_L` as `L / K` ranges over finite Galois extensions.  Composita
make this family downward directed.
-/

noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

/-- The actual norm subgroup belonging to a packaged finite Galois
extension. -/
def normSubgroup (A : Rep ℤ G) (L : FiniteGaloisSubextension K) :
    AddSubgroup (ambientFixedAddSubgroup A K) := by
  letI := L.finite
  exact finiteNormSubgroup A K L.field L.below

/-- Proves the bound `normSubgroup A (L₁.compositum L₂) ≤ normSubgroup A L₁`. -/
theorem normSubgroup_compositum_le_left
    (A : Rep ℤ G) (L₁ L₂ : FiniteGaloisSubextension K) :
    normSubgroup A (L₁.compositum L₂) ≤ normSubgroup A L₁ := by
  simpa [normSubgroup] using
    ClassFormation.FiniteGaloisSubextension.finiteNormSubgroup_compositum_le_left A L₁ L₂

/-- Proves the bound `normSubgroup A (L₁.compositum L₂) ≤ normSubgroup A L₂`. -/
theorem normSubgroup_compositum_le_right
    (A : Rep ℤ G) (L₁ L₂ : FiniteGaloisSubextension K) :
    normSubgroup A (L₁.compositum L₂) ≤ normSubgroup A L₂ := by
  simpa [normSubgroup] using
    ClassFormation.FiniteGaloisSubextension.finiteNormSubgroup_compositum_le_right A L₁ L₂

end FiniteGaloisSubextension

open FiniteGaloisSubextension

/-- The additive-group filter basis formed by all finite Galois norm
subgroups. -/
@[implicit_reducible]
def normFilterBasis (A : Rep ℤ G) (K : ClosedSubgroup G) :
    AddGroupFilterBasis (ambientFixedAddSubgroup A K) :=
  addGroupFilterBasisOfComm
    {U | ∃ L : FiniteGaloisSubextension K,
      U = (normSubgroup A L : Set (ambientFixedAddSubgroup A K))}
    (by
      refine ⟨(normSubgroup A (FiniteGaloisSubextension.refl K) :
        Set (ambientFixedAddSubgroup A K)), ?_⟩
      exact ⟨FiniteGaloisSubextension.refl K, rfl⟩)
    (by
      rintro U V ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
      refine ⟨(normSubgroup A (L₁.compositum L₂) :
        Set (ambientFixedAddSubgroup A K)),
        ⟨L₁.compositum L₂, rfl⟩, ?_⟩
      intro x hx
      exact ⟨normSubgroup_compositum_le_left A L₁ L₂ hx,
        normSubgroup_compositum_le_right A L₁ L₂ hx⟩)
    (by
      rintro _ ⟨L, rfl⟩
      exact (normSubgroup A L).zero_mem)
    (by
      rintro _ ⟨L, rfl⟩
      refine ⟨(normSubgroup A L : Set (ambientFixedAddSubgroup A K)),
        ⟨L, rfl⟩, ?_⟩
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact (normSubgroup A L).add_mem ha hb)
    (by
      rintro _ ⟨L, rfl⟩
      refine ⟨(normSubgroup A L : Set (ambientFixedAddSubgroup A K)),
        ⟨L, rfl⟩, ?_⟩
      intro x hx
      exact (normSubgroup A L).neg_mem hx)

/-- The norm topology: norm subgroups form a basis at zero. -/
@[implicit_reducible]
def normTopology (A : Rep ℤ G) (K : ClosedSubgroup G) :
    TopologicalSpace (ambientFixedAddSubgroup A K) :=
  (normFilterBasis A K).topology

/-- The fixed subgroup with its norm topology recorded in the type.  This is
the public carrier model for norm-topological statements; choosing the norm
topology no longer mutates the topology instance of the underlying group. -/
def WithNormTopology (A : Rep ℤ G) (K : ClosedSubgroup G) : Type _ :=
  WithTopology
    (ambientFixedAddSubgroup A K) (normTopology A K)

/-- Installs the norm topology on the `WithNormTopology` carrier. -/
instance withNormTopology.instTopologicalSpace
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    TopologicalSpace (WithNormTopology A K) := by
  unfold WithNormTopology
  infer_instance

/--
Transports the additive commutative group structure to the `WithNormTopology` carrier.
-/
instance withNormTopology.instAddCommGroup
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    AddCommGroup (WithNormTopology A K) := by
  unfold WithNormTopology
  exact
    (WithTopology.equiv
      (ambientFixedAddSubgroup A K) (normTopology A K)).addCommGroup

/-- Forget the norm-topology wrapper without changing the underlying point. -/
def withNormTopologyEquiv (A : Rep ℤ G) (K : ClosedSubgroup G) :
    WithNormTopology A K ≃ ambientFixedAddSubgroup A K := by
  unfold WithNormTopology
  exact WithTopology.equiv (ambientFixedAddSubgroup A K) (normTopology A K)

/-- Openness in the norm topology, expressed through the type-level norm
topology model. -/
def IsNormOpen (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) : Prop :=
  @IsOpen (ambientFixedAddSubgroup A K) (normTopology A K) s

/-- Closedness in the norm topology, expressed through the type-level norm
topology model. -/
def IsNormClosed (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) : Prop :=
  @IsClosed (ambientFixedAddSubgroup A K) (normTopology A K) s

/-- Hausdorffness of the type-level norm-topology model. -/
def IsNormHausdorff (A : Rep ℤ G) (K : ClosedSubgroup G) : Prop :=
  T2Space (WithNormTopology A K)

/-- Continuity from a norm-topological fixed subgroup to an explicitly
topologized target. -/
def IsContinuousFromNormTopology
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    {β : Type*} [TopologicalSpace β]
    (f : ambientFixedAddSubgroup A K → β) : Prop :=
  @Continuous (ambientFixedAddSubgroup A K) β (normTopology A K) inferInstance f

/-- Continuity between two fixed subgroups carrying their norm topologies. -/
def IsNormContinuous
    (A : Rep ℤ G) (L K : ClosedSubgroup G)
    (f : ambientFixedAddSubgroup A L → ambientFixedAddSubgroup A K) : Prop :=
  @Continuous (ambientFixedAddSubgroup A L) (ambientFixedAddSubgroup A K)
    (normTopology A L) (normTopology A K) f

private theorem isNormOpen_iff_raw
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) :
    IsNormOpen A K s ↔
      @IsOpen (ambientFixedAddSubgroup A K) (normTopology A K) s := by
  rfl

private theorem isNormClosed_iff_raw
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (s : Set (ambientFixedAddSubgroup A K)) :
    IsNormClosed A K s ↔
      @IsClosed (ambientFixedAddSubgroup A K) (normTopology A K) s := by
  rfl

 def withNormTopologyHomeomorph
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    @Homeomorph (WithNormTopology A K) (ambientFixedAddSubgroup A K)
      (inferInstance : TopologicalSpace (WithNormTopology A K))
      (normTopology A K) := by
  unfold WithNormTopology
  exact WithTopology.homeomorph

/-- A set belongs to the defining filter basis exactly when it is one of
the finite Galois norm subgroups. -/
@[simp]
theorem mem_normFilterBasis_iff
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (U : Set (ambientFixedAddSubgroup A K)) :
    U ∈ normFilterBasis A K ↔
      ∃ L : FiniteGaloisSubextension K,
        U = (normSubgroup A L : Set (ambientFixedAddSubgroup A K)) :=
  Iff.rfl

/-- A subgroup is open in the norm topology exactly when it contains one
finite Galois norm subgroup. -/
theorem normTopology_addSubgroup_isOpen_iff
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    IsNormOpen A K H ↔
      ∃ L : FiniteGaloisSubextension K, normSubgroup A L ≤ H := by
  rw [isNormOpen_iff_raw]
  let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
  let : IsTopologicalAddGroup (ambientFixedAddSubgroup A K) :=
    (normFilterBasis A K).isTopologicalAddGroup
  constructor
  · intro hH
    have hnh : (H : Set (ambientFixedAddSubgroup A K)) ∈ nhds 0 :=
      hH.mem_nhds H.zero_mem
    rcases (normFilterBasis A K).nhds_zero_hasBasis.mem_iff.mp hnh with
      ⟨U, hU, hUH⟩
    rcases hU with ⟨L, rfl⟩
    exact ⟨L, hUH⟩
  · rintro ⟨L, hLH⟩
    apply H.isOpen_of_mem_nhds
    exact Filter.mem_of_superset
      ((normFilterBasis A K).mem_nhds_zero ⟨L, rfl⟩) hLH

/-- Every defining norm subgroup is open. -/
theorem normSubgroup_isOpen
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (L : FiniteGaloisSubextension K) :
    IsNormOpen A K (normSubgroup A L) := by
  rw [normTopology_addSubgroup_isOpen_iff]
  exact ⟨L, le_rfl⟩

/-- The subgroup of universal norms used in Hausdorffness of the norm topology. -/
def universalNormSubgroup (A : Rep ℤ G) (K : ClosedSubgroup G) :
    AddSubgroup (ambientFixedAddSubgroup A K) :=
  ⨅ L : FiniteGaloisSubextension K, normSubgroup A L

/--
Characterizes `a ∈ universalNormSubgroup A K` by the equivalent condition `∀ L :
FiniteGaloisSubextension K, a ∈ normSubgroup A L`.
-/
@[simp]
theorem mem_universalNormSubgroup_iff
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (a : ambientFixedAddSubgroup A K) :
    a ∈ universalNormSubgroup A K ↔
      ∀ L : FiniteGaloisSubextension K, a ∈ normSubgroup A L := by
  simp [universalNormSubgroup]

private theorem normTopology_hausdorff_raw
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    @T2Space (ambientFixedAddSubgroup A K) (normTopology A K) ↔
      universalNormSubgroup A K = ⊥ := by
  let B := normFilterBasis A K
  have hsInter : ⋂₀ B.sets =
      (universalNormSubgroup A K : Set (ambientFixedAddSubgroup A K)) := by
    ext a
    constructor
    · intro ha
      change a ∈ universalNormSubgroup A K
      rw [mem_universalNormSubgroup_iff]
      intro L
      exact ha (normSubgroup A L) ⟨L, rfl⟩
    · intro ha U hU
      rcases hU with ⟨L, rfl⟩
      exact (mem_universalNormSubgroup_iff A K a).1 ha L
  rw [B.t2Space_iff (t := normTopology A K) rfl, hsInter]
  constructor
  · intro h
    apply SetLike.coe_injective
    simpa using h
  · intro h
    have := congrArg
      (fun S : AddSubgroup (ambientFixedAddSubgroup A K) =>
        (S : Set (ambientFixedAddSubgroup A K))) h
    simpa using this

/-- Hausdorffness of the norm topology: the norm-topology model is Hausdorff
exactly when the universal norm subgroup is trivial. -/
theorem normTopology_hausdorff
    (A : Rep ℤ G) (K : ClosedSubgroup G) :
    IsNormHausdorff A K ↔ universalNormSubgroup A K = ⊥ := by
  let modelHomeomorph := withNormTopologyHomeomorph A K
  constructor
  · intro hmodel
    let : T2Space (WithNormTopology A K) := hmodel
    let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
    let : T2Space (ambientFixedAddSubgroup A K) :=
      modelHomeomorph.t2Space
    exact (normTopology_hausdorff_raw A K).1 inferInstance
  · intro huniversal
    let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
    let : T2Space (ambientFixedAddSubgroup A K) :=
      (normTopology_hausdorff_raw A K).2 huniversal
    exact modelHomeomorph.symm.t2Space

/-- General norm-topology lemma: once every defining norm quotient is
finite, openness is equivalent to closedness together with finite index.
the norm-subgroup basis characterization supplies the finiteness premise from the abstract reciprocity theorem. -/
theorem normTopology_open_iff_closed_finiteIndex_of_finite_normQuotients
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (hfinite : ∀ L : FiniteGaloisSubextension K,
      Finite (ambientFixedAddSubgroup A K ⧸ normSubgroup A L))
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    IsNormOpen A K H ↔
      IsNormClosed A K H ∧
        Finite (ambientFixedAddSubgroup A K ⧸ H) := by
  let : TopologicalSpace (ambientFixedAddSubgroup A K) := normTopology A K
  let : IsTopologicalAddGroup (ambientFixedAddSubgroup A K) :=
    (normFilterBasis A K).isTopologicalAddGroup
  constructor
  · intro hHmodel
    have hH := (isNormOpen_iff_raw A K H).1 hHmodel
    refine ⟨(isNormClosed_iff_raw A K H).2 (H.isClosed_of_isOpen hH), ?_⟩
    obtain ⟨L, hLH⟩ :=
      (normTopology_addSubgroup_isOpen_iff A K H).1 hHmodel
    let : Finite (ambientFixedAddSubgroup A K ⧸ normSubgroup A L) :=
      hfinite L
    let : (normSubgroup A L).FiniteIndex :=
      AddSubgroup.finiteIndex_of_finite_quotient
    let : H.FiniteIndex := AddSubgroup.finiteIndex_of_le hLH
    exact AddSubgroup.finite_quotient_of_finiteIndex
  · rintro ⟨hclosedModel, hfin⟩
    have hclosed := (isNormClosed_iff_raw A K H).1 hclosedModel
    let : Finite (ambientFixedAddSubgroup A K ⧸ H) := hfin
    let : H.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
    exact (isNormOpen_iff_raw A K H).2
      (H.isOpen_of_isClosed_of_finiteIndex hclosed)

end ClassFormation

end

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.ClassFieldCandidate
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# A finite class-field candidate from a norm-open subgroup

This file isolates the source-producing part of finite-classification surjectivity.
An open subgroup `H ≤ A_K` contains an actual finite Galois
norm subgroup.  Modulo that norm subgroup, `H` gives a concrete subgroup.
Transporting this subgroup to the additive abelianization and pulling it
back along `Q → Qᵃᵇ` gives a subgroup of the actual finite Galois quotient
which contains its commutator.  The finite Galois correspondence then cuts
out an actual finite abelian intermediate extension.

The equivalence used for the transport is an explicit argument of the
construction. A later specialization supplies it from finite reciprocity for
the reciprocity map.  No existence statement, norm-kernel equality, or
classification conclusion depending on that specialization is
asserted here.
-/

noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory
open scoped commutatorElement

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ## The finite level beneath an open norm-topology subgroup -/

omit [IsTopologicalGroup G] in
/-- The first step in the proof of the finite abelian classification theorem: an open subgroup in the
norm topology contains the norm subgroup of an actual finite Galois
extension. -/
theorem normOpenAddSubgroup_contains_finiteNormSubgroup
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hH : IsNormOpen A K H) :
    ∃ E : FiniteGaloisSubextension K, ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H :=
  (normTopology_addSubgroup_isOpen_iff A K H).1 hH

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

local instance normQuotient_extensionQuotient_finite
    (E : FiniteGaloisSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K E.field E.below) :=
  E.finite

/-- The subgroup `H / N_E` of the actual norm quotient, represented as
the image of `H` under the quotient map. -/
def normQuotientSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K)) :
    AddSubgroup (FiniteNormQuotient A K E.field E.below) := by
  letI : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  exact H.map (finiteNormClassHom A K E.field E.below)

omit [IsTopologicalGroup G] in
/-- If `N_E ⊆ H`, then `H` is exactly the full inverse image of
`H / N_E`.  This is the group-theoretic fact used in the middle of the
finite-classification surjectivity proof. -/
theorem finiteNormClass_mem_normQuotientSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (a : ambientFixedAddSubgroup A K) :
    letI : Finite (K.toSubgroup ⧸
        extensionSubgroup K E.field E.below) := E.finite
    finiteNormClass A K E.field E.below a ∈
        normQuotientSubgroup A E H ↔
      a ∈ H := by
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  constructor
  · rintro ⟨b, hb, hba⟩
    have hba' : finiteNormClass A K E.field E.below b =
        finiteNormClass A K E.field E.below a := by
      simpa [finiteNormClass] using hba
    have hzero : finiteNormClass A K E.field E.below (b - a) = 0 := by
      rw [finiteNormClass_sub, hba', sub_self]
    have hsub : b - a ∈ ClassFormation.FiniteGaloisSubextension.normSubgroup A E :=
      (finiteNormClass_eq_zero_iff A K E.field E.below (b - a)).1 hzero
    have hsubH : b - a ∈ H := hEH hsub
    have ha : a = b - (b - a) := by abel
    rw [ha]
    exact H.sub_mem hb hsubH
  · intro ha
    exact ⟨a, ha, rfl⟩

/-! ## Transport to the abelianized finite quotient -/

/-- Transport `H / N_E` through a specified finite reciprocity
equivalence and forget additive notation.  This is a genuine subgroup of
the actual abelianization `G(E/K)ᵃᵇ`.

The argument `rE` is kept explicit: this definition does not construct the
finite reciprocity equivalence. -/
def reciprocityAbelianizedSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    Subgroup (Group.Abelianization E.extensionQuotient) := by
  letI : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  exact AddSubgroup.toSubgroup'
    ((normQuotientSubgroup A E H).map rE.toAddMonoidHom)

omit [IsTopologicalGroup G] in
/-- Membership in the transported subgroup is literal membership of the
corresponding reciprocity class in the image of `H / N_E`. -/
theorem mem_reciprocityAbelianizedSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (q : Group.Abelianization E.extensionQuotient) :
    q ∈ reciprocityAbelianizedSubgroup A E H rE ↔
      ∃ z ∈ normQuotientSubgroup A E H,
        rE z = Additive.ofMul q := by
  let : Finite (K.toSubgroup ⧸
      extensionSubgroup K E.field E.below) := E.finite
  rfl

/-- The representative-level abelianized class map obtained by first
passing to `A_K / N_E` and then applying the specified equivalence. -/
def reciprocityAbelianizedClassHom
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    ambientFixedAddSubgroup A K →+
      Additive (Group.Abelianization E.extensionQuotient) :=
  rE.toAddMonoidHom.comp (finiteNormClassHom A K E.field E.below)

omit [IsTopologicalGroup G] in
/-- If `N_E ⊆ H`, the transported subgroup has exactly `H` as its
inverse image under the abelianized class map.  This is the precise
full-preimage statement used before taking the fixed field in the finite classification argument. -/
theorem reciprocityClass_mem_abelianizedSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (a : ambientFixedAddSubgroup A K) :
    Additive.toMul (reciprocityAbelianizedClassHom A E rE a) ∈
        reciprocityAbelianizedSubgroup A E H rE ↔
      a ∈ H := by
  change rE (finiteNormClass A K E.field E.below a) ∈
      (normQuotientSubgroup A E H).map rE.toAddMonoidHom ↔
    a ∈ H
  constructor
  · rintro ⟨z, hz, hza⟩
    have hzEq : z = finiteNormClass A K E.field E.below a :=
      rE.injective hza
    rw [hzEq] at hz
    exact (finiteNormClass_mem_normQuotientSubgroup_iff A E H hEH a).1 hz
  · intro ha
    refine ⟨finiteNormClass A K E.field E.below a, ?_, rfl⟩
    exact (finiteNormClass_mem_normQuotientSubgroup_iff A E H hEH a).2 ha

end FiniteGaloisSubextension

/-! ## From a subgroup above the commutator to an abelian field -/

/-- Pull a subgroup of an abelianization back to the original finite
Galois group. -/
def abelianizationPreimageSubgroup
    {Q : Type*} [Group Q] (T : Subgroup (Group.Abelianization Q)) :
    Subgroup Q :=
  T.comap (Group.Abelianization.of : Q →* Group.Abelianization Q)

/-- Every such pullback contains the commutator subgroup. -/
theorem commutator_le_abelianizationPreimageSubgroup
    {Q : Type*} [Group Q] (T : Subgroup (Group.Abelianization Q)) :
    commutator Q ≤ abelianizationPreimageSubgroup T := by
  intro q hq
  change Group.Abelianization.of q ∈ T
  have hk : q ∈
      MonoidHom.ker (Group.Abelianization.of : Q →* Group.Abelianization Q) :=
    Group.Abelianization.commutator_le_ker
      (Group.Abelianization.of : Q →* Group.Abelianization Q) hq
  rw [MonoidHom.mem_ker.mp hk]
  exact T.one_mem

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G}

local instance candidate_extensionQuotient_finite
    {G : Type*} [Group G] [TopologicalSpace G]
    {K : ClosedSubgroup G} (E : FiniteGaloisSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K E.field E.below) :=
  E.finite

/-- The actual finite abelian intermediate extension cut out by a subgroup
`S ≤ G(E/K)` containing the commutator. -/
def intermediateFiniteAbelianOfCommutatorLe
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : ClosedSubgroup G}
    (E : FiniteGaloisSubextension K)
    (S : Subgroup E.extensionQuotient)
    (hS : commutator E.extensionQuotient ≤ S) :
    FiniteAbelianSubextension K := by
  let hnormal : S.Normal :=
    Subgroup.Normal.of_commutator_le E.extensionQuotient hS
  letI : S.Normal := hnormal
  let M := E.intermediateFiniteGalois S hnormal
  refine
    { toFiniteGaloisExtension := M
      commutative := ?_ }
  let e := E.upperQuotientEquiv S
  let : IsMulCommutative (E.extensionQuotient ⧸ S) :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le).2 hS
  refine ⟨⟨?_⟩⟩
  intro x y
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  calc
    e x' * e y' = e (x' * y') := (map_mul e x' y').symm
    _ = e (y' * x') := congrArg e
      (Std.Commutative.comm
        (op := fun a b : E.extensionQuotient ⧸ S => a * b) x' y')
    _ = e y' * e x' := map_mul e y' x'

/-- The field underlying the preceding package is the literal fixed field
of `S`. -/
@[simp]
theorem intermediateFiniteAbelianOfCommutatorLe_field
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : ClosedSubgroup G}
    (E : FiniteGaloisSubextension K)
    (S : Subgroup E.extensionQuotient)
    (hS : commutator E.extensionQuotient ≤ S) :
    (intermediateFiniteAbelianOfCommutatorLe E S hS).field =
      E.intermediateField S :=
  rfl

/-- The subgroup obtained from `H / N_E` on the abelianization side,
pulled back to the actual finite Galois quotient. -/
def reciprocityPreimageSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    Subgroup E.extensionQuotient :=
  abelianizationPreimageSubgroup
    (reciprocityAbelianizedSubgroup A E H rE)

omit [IsTopologicalGroup G] in
/-- The actual subgroup used to define the intermediate field contains
the commutator, independently of any kernel assertion for `rE`. -/
theorem commutator_le_reciprocityPreimageSubgroup
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    commutator E.extensionQuotient ≤
      reciprocityPreimageSubgroup A E H rE :=
  commutator_le_abelianizationPreimageSubgroup _

omit [IsTopologicalGroup G] in
/-- The pulled-back subgroup has exactly `H` as the inverse image of the
representative-level reciprocity class.  This is the group-side form of the
full-preimage assertion used in the finite-classification surjectivity proof. -/
theorem reciprocityClass_mem_preimageSubgroup_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (a : ambientFixedAddSubgroup A K) :
    Quotient.out (Additive.toMul
        (reciprocityAbelianizedClassHom A E rE a)) ∈
        reciprocityPreimageSubgroup A E H rE ↔
      a ∈ H := by
  change Group.Abelianization.of (Quotient.out (Additive.toMul
      (reciprocityAbelianizedClassHom A E rE a))) ∈
        reciprocityAbelianizedSubgroup A E H rE ↔ a ∈ H
  rw [show Group.Abelianization.of (Quotient.out (Additive.toMul
      (reciprocityAbelianizedClassHom A E rE a))) =
        Additive.toMul (reciprocityAbelianizedClassHom A E rE a) by
      exact Quotient.out_eq' _]
  exact reciprocityClass_mem_abelianizedSubgroup_iff A E H hEH rE a

omit [IsTopologicalGroup G] in
/-- Equivalently, the representative of the transported reciprocity class
restricts trivially to the quotient cut out by the candidate precisely for
the elements of `H`. -/
theorem candidateQuotient_eq_one_iff
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (a : ambientFixedAddSubgroup A K) :
    let S := reciprocityPreimageSubgroup A E H rE
    letI : S.Normal := Subgroup.Normal.of_commutator_le E.extensionQuotient
      (commutator_le_reciprocityPreimageSubgroup A E H rE)
    QuotientGroup.mk' S
        (Quotient.out (Additive.toMul
          (reciprocityAbelianizedClassHom A E rE a))) = 1 ↔
      a ∈ H := by
  dsimp only
  let : (reciprocityPreimageSubgroup A E H rE).Normal :=
    Subgroup.Normal.of_commutator_le E.extensionQuotient
      (commutator_le_reciprocityPreimageSubgroup A E H rE)
  constructor
  · intro h
    apply (reciprocityClass_mem_preimageSubgroup_iff
      A E H hEH rE a).1
    exact (QuotientGroup.eq_one_iff _).1 h
  · intro ha
    apply (QuotientGroup.eq_one_iff _).2
    exact (reciprocityClass_mem_preimageSubgroup_iff
      A E H hEH rE a).2 ha

/-- The finite abelian intermediate extension determined by the subgroup
transported from `H / N_E`.  This is the field candidate in the
surjectivity proof of the finite abelian classification theorem.  No claim that its norm subgroup equals
`H` is made before finite reciprocity is available. -/
def classFieldCandidate
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    FiniteAbelianSubextension K :=
  intermediateFiniteAbelianOfCommutatorLe E
    (reciprocityPreimageSubgroup A E H rE)
    (commutator_le_reciprocityPreimageSubgroup A E H rE)

/-- The candidate is cut out by the explicit pulled-back subgroup, not by
an opaque correspondence object. -/
@[simp]
theorem classFieldCandidate_field
    (A : Rep ℤ G) (E : FiniteGaloisSubextension K)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    (classFieldCandidate A E H rE).field =
      E.intermediateField
        (reciprocityPreimageSubgroup A E H rE) :=
  by
    exact intermediateFiniteAbelianOfCommutatorLe_field E
      (reciprocityPreimageSubgroup A E H rE)
      (commutator_le_reciprocityPreimageSubgroup A E H rE)

end FiniteGaloisSubextension

end ClassFormation

end

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.ValuationContinuity
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Continuity of the normalized valuation

The proof uses the neighbourhoods `f ℤ̂`.  We construct the
required unramified extension of degree `f` as the fixed field of the kernel
of reduction modulo `f` after the normalized degree map `d_K`.  The norm--valuation formula then sends its norm subgroup into the prescribed neighbourhood.
-/

noncomputable section

open scoped Topology

namespace ClassFormation

open ClassFormation CyclicCohomology KummerTheory

universe u

section DegreeOnly

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- Reduction modulo `f` after the normalized degree `d_K`. -/
def unramifiedDegreeHom (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    K.toSubgroup →ₜ* Multiplicative (ZMod f) :=
  (zHatReductionMul f hf).comp (D.normalizedDegree K)

/-- The subgroup of `G_K` fixing the degree-`f` unramified extension. -/
def unramifiedDegreeKernelWithin (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    Subgroup K.toSubgroup :=
  (unramifiedDegreeHom D K f hf).toMonoidHom.ker

/-- The defining kernel equation for the reduction subgroup. -/
theorem unramifiedDegreeKernelWithin_eq_ker (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    unramifiedDegreeKernelWithin D K f hf =
      (unramifiedDegreeHom D K f hf).toMonoidHom.ker := by
  rfl

/--
The kernel of normalized degree modulo a positive integer is closed inside the finite-residue
field subgroup.
-/
theorem unramifiedDegreeKernelWithin_isClosed (D : DegreeData G)
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    IsClosed (unramifiedDegreeKernelWithin D K f hf :
      Set K.toSubgroup) := by
  change IsClosed
    ((unramifiedDegreeHom D K f hf) ⁻¹' ({1} :
      Set (Multiplicative (ZMod f))))
  exact isClosed_singleton.preimage
    (unramifiedDegreeHom D K f hf).continuous_toFun

/-- The actual fixed field of the reduction-modulo-`f` kernel of `d_K`. -/
def unramifiedExtensionOfDegree (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) : ClosedSubgroup G where
  toSubgroup :=
    (unramifiedDegreeKernelWithin D K f hf).map K.toSubgroup.subtype
  isClosed' := by
    change IsClosed
      (Subtype.val ''
        (unramifiedDegreeKernelWithin D K f hf : Set K.toSubgroup))
    exact K.field.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
      (unramifiedDegreeKernelWithin_isClosed D K f hf)

/--
Characterizes `g ∈ unramifiedExtensionOfDegree D K f hf` by the equivalent condition `∃ k :
K.toSubgroup, k ∈ unramifiedDegreeKernelWithin D K f hf ∧ k.1 = g`.
-/
@[simp]
theorem mem_unramifiedExtensionOfDegree_iff (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) (g : G) :
    g ∈ unramifiedExtensionOfDegree D K f hf ↔
      ∃ k : K.toSubgroup,
        k ∈ unramifiedDegreeKernelWithin D K f hf ∧ k.1 = g :=
  Iff.rfl

/-- Proves the bound `(unramifiedExtensionOfDegree D K f hf).toSubgroup ≤ K.toSubgroup`. -/
theorem unramifiedExtensionOfDegree_le (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (unramifiedExtensionOfDegree D K f hf).toSubgroup ≤
      K.toSubgroup := by
  rintro g ⟨k, _, rfl⟩
  exact k.2

/--
Establishes the identity `extensionSubgroup K.field (unramifiedExtensionOfDegree D K f hf)
(unramifiedExtensionOfDegree_le D K f hf) = unramifiedDegreeKernelWithin D K f hf`.
-/
theorem extensionSubgroup_unramifiedExtensionOfDegree (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    extensionSubgroup K.field (unramifiedExtensionOfDegree D K f hf)
        (unramifiedExtensionOfDegree_le D K f hf) =
      unramifiedDegreeKernelWithin D K f hf := by
  ext k
  constructor
  · intro hk
    obtain ⟨t, ht, hts⟩ := hk
    have htk : t = k := by
      apply Subtype.ext
      exact hts
    simpa [htk] using ht
  · intro hk
    exact ⟨k, hk, rfl⟩

/-- The specified map is surjective: `Function.Surjective (unramifiedDegreeHom D K f hf)`. -/
theorem unramifiedDegreeHom_surjective (D : DegreeData G)
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    Function.Surjective (unramifiedDegreeHom D K f hf) := by
  intro z
  obtain ⟨w, hw⟩ := zHatReduction_surjective f hf z.toAdd
  obtain ⟨k, hk⟩ :=
    D.normalizedDegree_surjective K (Multiplicative.ofAdd w)
  refine ⟨k, ?_⟩
  apply Multiplicative.ext
  change zHatReduction f hf (D.normalizedDegree K k).toAdd = z.toAdd
  rw [hk]
  exact hw

/--
The extension subgroup of the canonical unramified degree-`f` extension is normal.
-/
instance unramifiedExtensionOfDegree_normal (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (extensionSubgroup K.field (unramifiedExtensionOfDegree D K f hf)
      (unramifiedExtensionOfDegree_le D K f hf)).Normal := by
  rw [extensionSubgroup_unramifiedExtensionOfDegree D K f hf]
  change (unramifiedDegreeHom D K f hf).toMonoidHom.ker.Normal
  infer_instance

/-- The reduction kernel packages an actual finite Galois extension of `K`. -/
def finiteUnramifiedExtension (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) : FiniteGaloisSubextension K.field where
  field := unramifiedExtensionOfDegree D K f hf
  below := unramifiedExtensionOfDegree_le D K f hf
  normal := inferInstance
  finite := by
    rw [extensionSubgroup_unramifiedExtensionOfDegree D K f hf]
    let : NeZero f := ⟨Nat.ne_of_gt hf⟩
    let : Finite (Multiplicative (ZMod f)) := by
      change Finite (ZMod f)
      infer_instance
    let q := (unramifiedDegreeHom D K f hf).toMonoidHom
    exact Finite.of_injective
      (QuotientGroup.quotientKerEquivOfSurjective q
        (unramifiedDegreeHom_surjective D K f hf))
      (QuotientGroup.quotientKerEquivOfSurjective q
        (unramifiedDegreeHom_surjective D K f hf)).injective

/-- The extension subgroup carried by the bundled finite unramified
extension is the reduction kernel used to construct it. -/
theorem extensionSubgroup_finiteUnramifiedExtension
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (f : ℕ) (hf : 0 < f) :
    extensionSubgroup K.field (D.finiteUnramifiedExtension K f hf).field
        (D.finiteUnramifiedExtension K f hf).below =
      unramifiedDegreeKernelWithin D K f hf := by
  simpa only [finiteUnramifiedExtension] using
    extensionSubgroup_unramifiedExtensionOfDegree D K f hf

/-- The finite unramified extension is abelian: its Galois quotient is the
cyclic quotient detected by the normalized degree modulo `f`. -/
def finiteUnramifiedAbelianExtension (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) : FiniteAbelianSubextension K.field where
  toFiniteGaloisExtension := finiteUnramifiedExtension D K f hf
  commutative := by
    let :
        (extensionSubgroup K.field
          (D.finiteUnramifiedExtension K f hf).field
          (D.finiteUnramifiedExtension K f hf).below).Normal :=
      (D.finiteUnramifiedExtension K f hf).normal
    change IsMulCommutative
      (K.toSubgroup ⧸
        extensionSubgroup K.field
          (D.finiteUnramifiedExtension K f hf).field
          (D.finiteUnramifiedExtension K f hf).below)
    let q := (unramifiedDegreeHom D K f hf).toMonoidHom
    have hsub :
        extensionSubgroup K.field
            (D.finiteUnramifiedExtension K f hf).field
            (D.finiteUnramifiedExtension K f hf).below =
          q.ker := by
      rw [D.extensionSubgroup_finiteUnramifiedExtension K f hf,
        D.unramifiedDegreeKernelWithin_eq_ker K f hf]
    let e :
        (K.toSubgroup ⧸
            extensionSubgroup K.field
              (D.finiteUnramifiedExtension K f hf).field
              (D.finiteUnramifiedExtension K f hf).below) ≃*
          Multiplicative (ZMod f) :=
      (QuotientGroup.quotientMulEquivOfEq hsub).trans
        (QuotientGroup.quotientKerEquivOfSurjective q
          (unramifiedDegreeHom_surjective D K f hf))
    exact
      { is_comm.comm := fun x y => by
          apply e.injective
          rw [map_mul, map_mul, mul_comm] }

/-- Forgetting commutativity from the abelian package recovers the canonical
finite unramified Galois extension. -/
@[simp]
theorem finiteUnramifiedAbelianExtension_toFiniteGaloisExtension
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (D.finiteUnramifiedAbelianExtension K f hf).toFiniteGaloisExtension =
      D.finiteUnramifiedExtension K f hf := by
  rfl

/-- The reduction kernel contains inertia, so its fixed field is unramified. -/
theorem unramifiedExtensionOfDegree_isUnramified (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (DegreeData.AbstractExtension.mk (unramifiedExtensionOfDegree D K f hf) K.field
      (unramifiedExtensionOfDegree_le D K f hf)).IsUnramified D := by
  rw [(DegreeData.AbstractExtension.mk
    (unramifiedExtensionOfDegree D K f hf) K.field
    (unramifiedExtensionOfDegree_le D K f hf)).isUnramified_iff_inertia_le D]
  rintro g ⟨hgK, hgI⟩
  let k : K.toSubgroup := ⟨g, hgK⟩
  have hkI : k ∈ D.fieldInertiaWithin K.field := hgI
  have hkDegree : D.normalizedDegree K k = 1 := by
    have hkKer : k ∈ (D.normalizedDegree K).toMonoidHom.ker := by
      rw [D.normalizedDegree_ker K]
      exact hkI
    exact hkKer
  have hkReduction :
      k ∈ unramifiedDegreeKernelWithin D K f hf := by
    change unramifiedDegreeHom D K f hf k = 1
    change zHatReductionMul f hf (D.normalizedDegree K k) = 1
    rw [hkDegree, map_one]
  exact ⟨k, hkReduction, rfl⟩

/-- The finite extension cut out by reduction modulo `f` has positive degree
`f`. -/
theorem finiteUnramifiedExtension_degree (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (((finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension.degree : ℕ)) = f := by
  let : NeZero f := ⟨hf.ne'⟩
  let : Fintype (ZMod f) := ZMod.fintype f
  let q := (unramifiedDegreeHom D K f hf).toMonoidHom
  rw [← (finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension.extensionSubgroup_index_eq_degree]
  change (extensionSubgroup K.field
      (D.finiteUnramifiedExtension K f hf).field
      (D.finiteUnramifiedExtension K f hf).below).index = f
  rw [D.extensionSubgroup_finiteUnramifiedExtension K f hf]
  rw [D.unramifiedDegreeKernelWithin_eq_ker K f hf]
  rw [Subgroup.index_ker]
  rw [MonoidHom.range_eq_top_of_surjective q
    (unramifiedDegreeHom_surjective D K f hf)]
  calc
    Nat.card (↑(⊤ : Subgroup (Multiplicative (ZMod f)))) =
        Nat.card (Multiplicative (ZMod f)) :=
      Nat.card_congr
        { toFun := fun x ↦ x.1
          invFun := fun x ↦ ⟨x, Subgroup.mem_top x⟩
          left_inv := fun x ↦ Subtype.ext rfl
          right_inv := fun _ ↦ rfl }
    _ = Nat.card (ZMod f) :=
      Nat.card_congr
        { toFun := Multiplicative.toAdd
          invFun := Multiplicative.ofAdd
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    _ = f := Nat.card_zmod f

/-- Thus the positive relative residue degree is also `f`. -/
theorem finiteUnramifiedExtension_residueDegree (D : DegreeData G)
    [IsTopologicalGroup G] (K : FiniteResidueAbstractField D)
    (f : ℕ) (hf : 0 < f) :
    (((finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension.residueDegree D : ℕ)) = f := by
  let E := (finiteUnramifiedExtension D K f hf).toFiniteAbstractExtension
  have hE : E.IsUnramified D := by
    simpa [E, finiteUnramifiedExtension,
      FiniteGaloisSubextension.toFiniteAbstractExtension] using
      unramifiedExtensionOfDegree_isUnramified D K f hf
  rw [E.residueDegree_eq_degree_of_isUnramified D hE]
  exact finiteUnramifiedExtension_degree D K f hf

end DegreeData

end DegreeOnly

section Representation

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace ValuationData

variable {D : DegreeData G} {A : Rep ℤ G}

/-- Every neighbourhood of zero in the value group contains all `f`-fold
multiples for some `f > 0`.  This is the subspace-topology form of the
neighbourhood basis `f ℤ̂`. -/
theorem exists_nsmul_mem_of_valueGroup_mem_nhds
    (v : ValuationData D A) {U : Set v.valueGroup}
    (hU : U ∈ 𝓝 (0 : v.valueGroup)) :
    ∃ f : ℕ, 0 < f ∧ ∀ z : v.valueGroup, f • z ∈ U := by
  rcases (mem_nhds_subtype (v.valueGroup : Set ZHat)
    (0 : v.valueGroup) U).1 hU with ⟨W, hW, hWU⟩
  rcases mem_nhds_iff.mp hW with ⟨W₀, hW₀W, hW₀open, hzero⟩
  let Wm : Set ZHatMul := {z | z.toAdd ∈ W₀}
  have hWmOpen : IsOpen Wm := by
    change IsOpen W₀
    exact hW₀open
  have hone : (1 : ZHatMul) ∈ Wm := by
    change (0 : ZHat) ∈ W₀
    exact hzero
  let : TotallyDisconnectedSpace ZHatMul := by
    change TotallyDisconnectedSpace ZHat
    infer_instance
  obtain ⟨H, hHWm⟩ :=
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := ZHatMul) hWmOpen hone
  let HAdd : AddSubgroup ZHat :=
    Subgroup.toAddSubgroup' (H : Subgroup ZHatMul)
  let : Finite (ZHatMul ⧸ (H : Subgroup ZHatMul)) :=
    Subgroup.quotient_finite_of_isOpen (H : Subgroup ZHatMul)
      H.toOpenSubgroup.isOpen'
  have hindex : HAdd.index ≠ 0 := by
    change (H : Subgroup ZHatMul).index ≠ 0
    exact (H : Subgroup ZHatMul).index_ne_zero_of_finite
  let f := HAdd.index
  have hf : f ≠ 0 := hindex
  have hHAdd :
      HAdd = (zHatMulNat f).toAddMonoidHom.range := by
    simpa only [f] using
      zHatAddSubgroup_eq_mulNat_range_of_index_ne_zero HAdd hindex
  refine ⟨f, Nat.pos_of_ne_zero hf, ?_⟩
  intro z
  apply hWU
  apply hW₀W
  have hzHAdd : f • (z.1 : ZHat) ∈ HAdd := by
    rw [hHAdd]
    exact ⟨z.1, zHatMulNat_apply f z.1⟩
  have hzH : Multiplicative.ofAdd (f • (z.1 : ZHat)) ∈
      (H : Subgroup ZHatMul) := hzHAdd
  exact hHWm hzH

/-- **continuity of the normalized valuation.** The normalized valuation is continuous from the
norm topology on `A_K` to the value group with its `ℤ̂`-subspace topology. -/
theorem normTopology_valuation_continuous
    [IsTopologicalGroup G] (v : ValuationData D A)
    (K : FiniteAbstractField G) :
    IsContinuousFromNormTopology A K.field (v.valuationAt K) := by
  unfold IsContinuousFromNormTopology
  let : TopologicalSpace (ambientFixedAddSubgroup A K.field) :=
    normTopology A K.field
  let : IsTopologicalAddGroup (ambientFixedAddSubgroup A K.field) :=
    (normFilterBasis A K.field).isTopologicalAddGroup
  apply continuous_of_continuousAt_zero (v.valuationAt K)
  rw [ContinuousAt, map_zero]
  rw [(normFilterBasis A K.field).nhds_zero_hasBasis.tendsto_left_iff]
  intro U hU
  obtain ⟨f, hf, hfU⟩ := exists_nsmul_mem_of_valueGroup_mem_nhds v hU
  let Kresidue : DegreeData.FiniteResidueAbstractField D :=
    K.toFiniteResidueAbstractField D
  let L : FiniteGaloisSubextension K.field :=
    DegreeData.finiteUnramifiedExtension D Kresidue f hf
  let hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L.field L.below) := L.finite
  let hLabsoluteFinite : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) L.field (le_baseField L.field)) :=
    relativeTowerQuotientFinite (baseField G) K.field L.field L.below
      (le_baseField K.field)
  let Lfinite : FiniteAbstractField G := ⟨L.field, hLabsoluteFinite⟩
  let E : FiniteAbstractFieldExtension G :=
    { field := Lfinite
      base := K
      below := L.below
      finiteQuotient := L.finite }
  refine ⟨(FiniteGaloisSubextension.normSubgroup A L :
      Set (ambientFixedAddSubgroup A K.field)),
    ⟨L, rfl⟩, ?_⟩
  intro x hx
  change x ∈ FiniteGaloisSubextension.normSubgroup A L at hx
  rcases hx with ⟨a, rfl⟩
  have hres : (E.residueDegree D : ℕ) = f := by
    change ((L.toFiniteAbstractExtension.residueDegree D : ℕ)) = f
    simpa only [L] using
      DegreeData.finiteUnramifiedExtension_residueDegree D Kresidue f hf
  have hvaluation :
      v.valuationAt K (relativeNorm A K.field L.field L.below a) =
        f • v.valuationAt Lfinite a := by
    apply Subtype.ext
    change ((v.valuationAt K
      (relativeNorm A K.field L.field L.below a) : v.valueGroup) : ZHat) =
        f • ((v.valuationAt Lfinite a : v.valueGroup) : ZHat)
    rw [← hres]
    exact (v.normalizedValuation_tower E a).symm
  rw [hvaluation]
  exact hfU (v.valuationAt Lfinite a)

end ValuationData

end Representation

end ClassFormation

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.StandardSubgroupIntersection
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Intersecting standard norm conditions

The unramified degree-`d` factor forces the normalized valuation to be
divisible by `d`.  The totally ramified Lubin--Tate factor forces an element
to lie in `⟨ϖ⟩ U^n`.  Their intersection therefore lies in `⟨ϖ^d⟩ U^n`.
This is the elementary subgroup calculation used in local existence proofs.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

universe u

/-- The intersection of the unramified valuation condition and the
principal-unit condition is contained in the corresponding standard subgroup. -/
theorem unramifiedNormSubgroup_inf_uniformizerPrincipalSubgroup_le
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    unramifiedNormSubgroup K d ⊓
        LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n ≤
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n := by
  intro x hx
  rcases Subgroup.mem_sup.mp hx.2 with ⟨y, hy, z, hz, hyz⟩
  rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, hky⟩
  have hky' : ϖ ^ k = y := by
    simpa using hky
  change z ∈ (principalUnits K n).map
    (integerUnitsToFieldUnits K) at hz
  rcases hz with ⟨u, hu, huz⟩
  have hvz : valuationMap K (Additive.ofMul z) = 0 := by
    rw [← huz]
    exact v_integerUnitsToFieldUnits K u
  have hvx : valuationMap K (Additive.ofMul x) = k := by
    calc
      valuationMap K (Additive.ofMul x) =
          valuationMap K (Additive.ofMul (y * z)) :=
        congrArg _ hyz.symm
      _ = valuationMap K (Additive.ofMul y) +
          valuationMap K (Additive.ofMul z) :=
        valuationMap_ofMul_mul K y z
      _ = valuationMap K (Additive.ofMul (ϖ ^ k)) + 0 := by
        rw [hky', hvz]
      _ = k * 1 + 0 := by
        rw [valuationMap_ofMul_zpow, hϖ]
      _ = k := by ring
  have hdk : (d : ℤ) ∣ k := by
    rw [← hvx]
    exact (mem_unramifiedNormSubgroup_iff K d x).1 hx.1
  obtain ⟨t, ht⟩ := hdk
  have hyTarget : y ∈ Subgroup.zpowers (ϖ ^ d) := by
    rw [← hky', Subgroup.mem_zpowers_iff]
    refine ⟨t, ?_⟩
    calc
      (ϖ ^ d) ^ t = (ϖ ^ (d : ℤ)) ^ t := by
        rw [zpow_natCast]
      _ = ϖ ^ ((d : ℤ) * t) := by
        rw [zpow_mul]
      _ = ϖ ^ k := by rw [← ht]
  exact Subgroup.mem_sup.mpr
    ⟨y, hyTarget, z, ⟨u, hu, huz⟩, hyz⟩

/-- If an unramified norm condition and a principal-unit norm condition are
realized by finite Galois subextensions, their compositum has norm subgroup
contained in every subgroup containing the corresponding standard subgroup. -/
theorem finiteGaloisCompositum_normSubgroup_le_of_standard
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ)
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (hstandard : LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n ≤ H)
    (U T : ClassFormation.FiniteGaloisSubextension (intrinsicAbstractBase K))
    (hUle :
      (U.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (unramifiedNormSubgroup K d).toAddSubgroup)
    (hTle :
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup) :
    (U.compositum T).normSubgroup (intrinsicAbsoluteUnits K) ≤
      H.toAddSubgroup.map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom := by
  let A := intrinsicAbsoluteUnits K
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  intro x hx
  have hxU : x ∈ U.normSubgroup A :=
    U.normSubgroup_compositum_le_left A T hx
  have hxT : x ∈ T.normSubgroup A :=
    U.normSubgroup_compositum_le_right A T hx
  have hxUnramAdd : e.symm x ∈
      (unramifiedNormSubgroup K d).toAddSubgroup :=
    hUle ⟨x, hxU, rfl⟩
  have hxPrincipalAdd : e.symm x ∈
      (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup :=
    hTle ⟨x, hxT, rfl⟩
  have hxUnram : Additive.toMul (e.symm x) ∈
      unramifiedNormSubgroup K d := hxUnramAdd
  have hxPrincipal : Additive.toMul (e.symm x) ∈
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n := hxPrincipalAdd
  have hxStandard : Additive.toMul (e.symm x) ∈
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n :=
    unramifiedNormSubgroup_inf_uniformizerPrincipalSubgroup_le
      K ϖ d n hϖ ⟨hxUnram, hxPrincipal⟩
  have hxH : e.symm x ∈ H.toAddSubgroup := by
    change Additive.toMul (e.symm x) ∈ H
    exact hstandard hxStandard
  exact ⟨e.symm x, hxH, e.apply_symm_apply x⟩

/-- The same standard-subgroup containment while retaining both inputs and
their compositum as finite abelian subextensions. -/
theorem finiteAbelianCompositum_normSubgroup_le_of_standard
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (H : Subgroup Kˣ)
    (ϖ : Kˣ) (d n : ℕ)
    (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (hstandard : LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n ≤ H)
    (U T : ClassFormation.FiniteAbelianSubextension
      (intrinsicAbstractBase K))
    (hUle :
      (U.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (unramifiedNormSubgroup K d).toAddSubgroup)
    (hTle :
      (T.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup) :
    (U.compositum T).normSubgroup (intrinsicAbsoluteUnits K) ≤
      H.toAddSubgroup.map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).toAddMonoidHom := by
  let A := intrinsicAbsoluteUnits K
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  intro x hx
  have hxUT :
      x ∈ U.normSubgroup A ⊓ T.normSubgroup A :=
    ClassFormation.FiniteAbelianSubextension.normSubgroup_compositum_le_inf
      A U T hx
  have hxUnramAdd : e.symm x ∈
      (unramifiedNormSubgroup K d).toAddSubgroup :=
    hUle ⟨x, hxUT.1, rfl⟩
  have hxPrincipalAdd : e.symm x ∈
      (LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ 1 n).toAddSubgroup :=
    hTle ⟨x, hxUT.2, rfl⟩
  have hxStandard : Additive.toMul (e.symm x) ∈
      LocalFieldTheory.uniformizerPrincipalSubgroup K ϖ d n :=
    unramifiedNormSubgroup_inf_uniformizerPrincipalSubgroup_le
      K ϖ d n hϖ ⟨hxUnramAdd, hxPrincipalAdd⟩
  have hxH : e.symm x ∈ H.toAddSubgroup := by
    change Additive.toMul (e.symm x) ∈ H
    exact hstandard hxStandard
  exact ⟨e.symm x, hxH, e.apply_symm_apply x⟩

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.UnramifiedNormContainment
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The unramified norm containment

For the canonical unramified extension of degree d, every relative norm has
normalized valuation divisible by d. This file transports that abstract norm
subgroup from fixed coefficients to the ordinary multiplicative group of the
local field.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory

/-! The two transport lemmas below isolate propositionally equal presentations
of the ground field, making the main proof insensitive to proof terms carried
by extensionSubgroup. -/

private theorem valuationAt_coe_eq_of_closedSubgroup_eq
    {G : Type} [Group G] [TopologicalSpace G]
    {D : DegreeData G} {A : Rep ℤ G}
    (v : ValuationData D A)
    (H H' : FiniteAbstractField G)
    (hHH' : H.field = H'.field)
    (x : ambientFixedAddSubgroup A H.field)
    (x' : ambientFixedAddSubgroup A H'.field)
    (hxx' : x.1 = x'.1) :
    ((v.valuationAt H x : v.valueGroup) : ZHat) =
      ((v.valuationAt H' x' : v.valueGroup) : ZHat) := by
  have hH : H = H' := by
    cases H
    cases H'
    cases hHH'
    rfl
  subst H'
  have hx : x = x' := Subtype.ext hxx'
  subst x'
  rfl

/-- At the distinguished abstract base field, the normalized valuation is
the original henselian valuation. -/
private theorem valuationAt_baseField_coe
    {G : Type} [Group G] [TopologicalSpace G]
    {D : DegreeData G} {A : Rep ℤ G}
    (v : ValuationData D A)
    (x : ambientFixedAddSubgroup A (baseField G)) :
    ((v.valuationAt (FiniteAbstractField.base G) x : v.valueGroup) : ZHat) =
      v.toAddMonoidHom x := by
  have hdivided :=
    v.residueDegree_nsmul_dividedAt (FiniteAbstractField.base G) x
  simp at hdivided
  change v.dividedAt (FiniteAbstractField.base G) x = v.toAddMonoidHom x
  rw [hdivided]
  let : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) (baseField G) le_rfl) := by
    simpa [FiniteAbstractField.base] using (FiniteAbstractField.base G).finite
  change v.toAddMonoidHom
      (relativeNorm A (baseField G) (baseField G)
        (le_baseField (baseField G)) x) = v.toAddMonoidHom x
  have hle : le_baseField (baseField G) =
      (le_refl (baseField G).toSubgroup) :=
    Subsingleton.elim _ _
  rw [hle, relativeNorm_self]

/-- The norm subgroup of the canonical unramified extension of degree d,
transported from fixed coefficients to the ordinary multiplicative group, is
contained in the subgroup whose normalized valuation is divisible by d. -/
theorem finiteUnramifiedNormSubgroup_map_le_unramifiedNormSubgroup
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    let D := localResidueDatum K
    let Kfinite : FiniteAbstractField (intrinsicAbsoluteGalois K) :=
      intrinsicFiniteAbstractBase K
    let Kresidue := Kfinite.toFiniteResidueAbstractField D
    let U := ClassFormation.DegreeData.finiteUnramifiedExtension D
      Kresidue d hd
    (ClassFormation.FiniteGaloisSubextension.normSubgroup (intrinsicAbsoluteUnits K) U).map
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
      (unramifiedNormSubgroup K d).toAddSubgroup := by
  let G := intrinsicAbsoluteGalois K
  let A := intrinsicAbsoluteUnits K
  let D := localResidueDatum K
  let v := localHenselianValuation K
  let K₀ := intrinsicAbstractBase K
  let Kfinite : FiniteAbstractField G := intrinsicFiniteAbstractBase K
  let Kresidue := Kfinite.toFiniteResidueAbstractField D
  let U : FiniteGaloisSubextension K₀ := by
    have h :=
      ClassFormation.DegreeData.finiteUnramifiedExtension D Kresidue d hd
    change FiniteGaloisSubextension K₀ at h
    exact h
  dsimp only

  let hUfinite : Finite
      (K₀.toSubgroup ⧸ extensionSubgroup K₀ U.field U.below) :=
    U.finite
  let hK₀finite : Finite
      ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) K₀ (le_baseField K₀)) :=
    Kfinite.finite
  let hUabsoluteFinite : Finite
      ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) U.field
          (le_baseField U.field)) :=
    relativeTowerQuotientFinite (baseField G) K₀ U.field U.below
      (le_baseField K₀)
  let Ufinite : FiniteAbstractField G := ⟨U.field, hUabsoluteFinite⟩
  let EU : FiniteAbstractFieldExtension G :=
    { field := Ufinite
      base := Kfinite
      below := U.below
      finiteQuotient := U.finite }

  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  change y ∈ ClassFormation.FiniteGaloisSubextension.normSubgroup A U at hy
  rcases hy with ⟨a, rfl⟩

  have hres : (EU.residueDegree D : ℕ) = d := by
    have h :=
      ClassFormation.DegreeData.finiteUnramifiedExtension_residueDegree
        D Kresidue d hd
    change (EU.residueDegree D : ℕ) = d at h
    exact h
  have hvaluation :
      ((v.valuationAt Kfinite
        (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) =
        d • ((v.valuationAt Ufinite a : v.valueGroup) : ZHat) := by
    rw [← hres]
    exact (v.normalizedValuation_tower EU a).symm

  have hbase : K₀ = baseField G := by
    exact closedFixingSubgroup_bot_eq_baseField K (SeparableClosure K)
  let eBase : ambientFixedAddSubgroup A K₀ ≃+
      ambientFixedAddSubgroup A (baseField G) :=
    AddEquiv.addSubgroupCongr
      (congrArg (ambientFixedAddSubgroup A) hbase)
  let yBase : ambientFixedAddSubgroup A (baseField G) :=
    eBase (relativeNorm A K₀ U.field U.below a)

  let BaseFinite : FiniteAbstractField G :=
    FiniteAbstractField.base G
  have hyTransport :
      ((v.valuationAt Kfinite
        (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) =
        ((v.valuationAt BaseFinite yBase : v.valueGroup) : ZHat) := by
    apply valuationAt_coe_eq_of_closedSubgroup_eq v Kfinite BaseFinite hbase
    rfl
  have hyBase : yBase = baseFieldUnitsEquiv K
      ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
        (relativeNorm A K₀ U.field U.below a)) := by
    apply Subtype.ext
    change (relativeNorm A K₀ U.field U.below a).1 =
      ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K))
        ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
          (relativeNorm A K₀ U.field U.below a))).1
    exact congrArg Subtype.val
      ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).apply_symm_apply
        (relativeNorm A K₀ U.field U.below a)).symm
  have hnative :
      ((v.valuationAt Kfinite
        (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) =
        Int.castRingHom ZHat
          (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
              (relativeNorm A K₀ U.field U.below a))) := by
    rw [hyTransport, valuationAt_baseField_coe, hyBase]
    change localBaseValuation K
        (baseFieldUnitsEquiv K
          ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
            (relativeNorm A K₀ U.field U.below a))) = _
    exact localBaseValuation_baseFieldUnitsEquiv K _

  apply (mem_unramifiedNormSubgroup_iff K d _).2
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).1
  rw [← zHatReduction_int d hd]
  calc
    zHatReduction d hd
        (Int.castRingHom ZHat
          (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
            ((baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm
              (relativeNorm A K₀ U.field U.below a)))) =
        zHatReduction d hd
          ((v.valuationAt Kfinite
            (relativeNorm A K₀ U.field U.below a) : v.valueGroup) : ZHat) := by
      simpa only using congrArg (zHatReduction d hd) hnative.symm
    _ = 0 := by
      rw [hvaluation, map_nsmul]
      simp

/-- The canonical unramified extension of positive degree supplies a finite
Galois subextension whose transported norm subgroup consists of elements with
valuation divisible by that degree. -/
theorem exists_unramifiedFiniteGaloisExtension_normSubgroup_map_le
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    ∃ U : FiniteGaloisSubextension (intrinsicAbstractBase K),
      (U.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (unramifiedNormSubgroup K d).toAddSubgroup := by
  let A := intrinsicAbsoluteUnits K
  let B := intrinsicAbstractBase K
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let D := localResidueDatum K
  let Bfinite : FiniteAbstractField (intrinsicAbsoluteGalois K) :=
    intrinsicFiniteAbstractBase K
  let Bresidue := Bfinite.toFiniteResidueAbstractField D
  let U : FiniteGaloisSubextension B := by
    have h := D.finiteUnramifiedExtension Bresidue d hd
    change FiniteGaloisSubextension B at h
    exact h
  refine ⟨U, ?_⟩
  simpa [A, B, e, D, Bfinite, Bresidue, U] using
    (finiteUnramifiedNormSubgroup_map_le_unramifiedNormSubgroup
      K d hd)

/-- The canonical degree-`d` unramified factor, retained as a named finite
abelian subextension of the local absolute Galois group. -/
noncomputable def localFiniteUnramifiedAbelianSubextension
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    FiniteAbelianSubextension (intrinsicAbstractBase K) := by
  let D := localResidueDatum K
  let Bfinite : FiniteAbstractField (intrinsicAbsoluteGalois K) :=
    intrinsicFiniteAbstractBase K
  let Bresidue := Bfinite.toFiniteResidueAbstractField D
  exact D.finiteUnramifiedAbelianExtension Bresidue d hd

/-- The named finite unramified abelian factor satisfies the expected
valuation-divisibility norm containment. -/
theorem localFiniteUnramifiedAbelianSubextension_normSubgroup_map_le
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    let U := localFiniteUnramifiedAbelianSubextension K d hd
    (U.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (unramifiedNormSubgroup K d).toAddSubgroup := by
  let A := intrinsicAbsoluteUnits K
  let B := intrinsicAbstractBase K
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let D := localResidueDatum K
  let Bfinite : FiniteAbstractField (intrinsicAbsoluteGalois K) :=
    intrinsicFiniteAbstractBase K
  let Bresidue := Bfinite.toFiniteResidueAbstractField D
  let U := localFiniteUnramifiedAbelianSubextension K d hd
  simpa [A, B, e, D, Bfinite, Bresidue, U,
    localFiniteUnramifiedAbelianSubextension,
    FiniteAbstractField.toFiniteResidueAbstractField,
    DegreeData.finiteUnramifiedAbelianExtension,
    FiniteAbelianSubextension.normSubgroup,
    FiniteGaloisSubextension.normSubgroup] using
    (finiteUnramifiedNormSubgroup_map_le_unramifiedNormSubgroup
      K d hd)

/-- The canonical unramified extension can be retained as a finite abelian
subextension, with the same norm-subgroup containment. -/
theorem exists_unramifiedFiniteAbelianExtension_normSubgroup_map_le
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    ∃ U : FiniteAbelianSubextension (intrinsicAbstractBase K),
      (U.normSubgroup (intrinsicAbsoluteUnits K)).map
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)).symm.toAddMonoidHom ≤
        (unramifiedNormSubgroup K d).toAddSubgroup := by
  exact
    ⟨localFiniteUnramifiedAbelianSubextension K d hd,
      localFiniteUnramifiedAbelianSubextension_normSubgroup_map_le
        K d hd⟩

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.FiniteAbelianClassification
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite abelian classification by norm subgroups

The first paragraph of the finite classification proof uses the two restriction maps
from the Galois group of a compositum.  This file constructs those maps on
the actual finite quotients and proves that they are jointly injective.
This is the group-theoretic source of the implication that a reciprocity
class which restricts trivially to both subextensions is already trivial on
their compositum.
-/

noncomputable section

namespace ClassFormation

open CyclicCohomology KummerTheory

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteAbelianSubextension

variable {K : ClosedSubgroup G}

local instance extensionQuotient_normal
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K) :
    (extensionSubgroup K L.field L.below).Normal :=
  L.normal

local instance representedQuotient_finite
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L : FiniteAbelianSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K L.field L.below) :=
  L.finite

/-- Additive subgroups which are open for the explicitly declared norm
topology.  The topology is part of the predicate, so no ambient topology
instance is changed outside the finite abelian classification theorem. -/
def NormOpenAddSubgroup (A : Rep ℤ G) (K : ClosedSubgroup G) :=
  {H : AddSubgroup (ambientFixedAddSubgroup A K) //
    IsNormOpen A K (H : Set (ambientFixedAddSubgroup A K))}

/-- Norm-open subgroups inherit the literal inclusion order of their
underlying additive subgroups.  This instance is stated explicitly because
`NormOpenAddSubgroup` is an opaque boundary type, not a transparent alias. -/
instance normOpenAddSubgroupPartialOrder (A : Rep ℤ G)
    (K : ClosedSubgroup G) : PartialOrder (NormOpenAddSubgroup A K) :=
  PartialOrder.lift (fun H => H.1) (fun _ _ h => Subtype.ext h)

/-- The actual map in the finite abelian classification theorem, `L ↦ N_{L/K} A_L`, with openness
carried by the codomain rather than assumed. -/
def normSubgroupMap (A : Rep ℤ G)
    (L : FiniteAbelianSubextension K) : NormOpenAddSubgroup A K := by
  refine ⟨L.normSubgroup A, ?_⟩
  simpa [FiniteAbelianSubextension.normSubgroup,
    FiniteGaloisSubextension.normSubgroup] using
    ClassFormation.normSubgroup_isOpen A K
      L.toFiniteGaloisExtension

/-- Establishes the identity `(L.normSubgroupMap A).1 = L.normSubgroup A`. -/
@[simp]
theorem normSubgroupMap_val
    (A : Rep ℤ G) (L : FiniteAbelianSubextension K) :
    (L.normSubgroupMap A).1 = L.normSubgroup A :=
  rfl

/-- The subgroup product `N_{L₁}N_{L₂}` (a supremum in additive
notation) is open in the norm topology.  It contains the defining norm
neighbourhood attached to `L₁`. -/
theorem sup_normSubgroup_isOpen (A : Rep ℤ G)
    (L₁ L₂ : FiniteAbelianSubextension K) :
    IsNormOpen A K
      ((L₁.normSubgroup A ⊔ L₂.normSubgroup A :
        AddSubgroup (ambientFixedAddSubgroup A K)) :
        Set (ambientFixedAddSubgroup A K)) := by
  apply (normTopology_addSubgroup_isOpen_iff A K
    (L₁.normSubgroup A ⊔ L₂.normSubgroup A)).2
  refine ⟨L₁.toFiniteGaloisExtension, ?_⟩
  change L₁.normSubgroup A ≤ L₁.normSubgroup A ⊔ L₂.normSubgroup A
  exact le_sup_left

/-- The finite classification compositum argument, isolated as a private diagram chase.
The final public theorem supplies the three bijectivity facts directly from
finite reciprocity; they are not exposed as hypotheses of the classification.
-/
private theorem normSubgroup_compositum_eq_inf_of_reciprocity_bijective
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field)
    (hbij₁ : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L₁.field L₁.below))
    (hbij₂ : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below))
    (hbijP : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K (L₁.compositum L₂).field
        (L₁.compositum L₂).below)) :
    (L₁.compositum L₂).normSubgroup A =
      L₁.normSubgroup A ⊓ L₂.normSubgroup A := by
  let P := L₁.compositum L₂
  let hP₁ : P.field.toSubgroup ≤ L₁.field.toSubgroup := by
    change (L₁.field.toSubgroup ⊓ L₂.field.toSubgroup) ≤
      L₁.field.toSubgroup
    exact inf_le_left
  let hP₂ : P.field.toSubgroup ≤ L₂.field.toSubgroup := by
    change (L₁.field.toSubgroup ⊓ L₂.field.toSubgroup) ≤
      L₂.field.toSubgroup
    exact inf_le_right
  let EKK : FiniteAbstractFieldExtension G :=
    { field := K
      base := K
      below := le_rfl
      finiteQuotient := (FiniteGaloisSubextension.refl K.field).finite }
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field K.field le_rfl) :=
    (FiniteGaloisSubextension.refl K.field).finite
  apply le_antisymm
  · exact normSubgroup_compositum_le_inf A L₁ L₂
  · intro a ha
    have ha₁ : a ∈ finiteNormSubgroup A K.field L₁.field L₁.below := by
      simpa [FiniteAbelianSubextension.normSubgroup] using ha.1
    have ha₂ : a ∈ finiteNormSubgroup A K.field L₂.field L₂.below := by
      simpa [FiniteAbelianSubextension.normSubgroup] using ha.2
    let z : FiniteNormQuotient A K.field P.field P.below :=
      finiteNormClass A K.field P.field P.below a
    obtain ⟨σ, hσ⟩ := hbijP.2 z
    have hz₁ :
        abstractReciprocityNormProjection A K.field L₁.field P.field hP₁ L₁.below z =
          0 := by
      rw [abstractReciprocityNormProjection_finiteNormClass]
      exact (finiteNormClass_eq_zero_iff A K.field L₁.field L₁.below a).2 ha₁
    have hz₂ :
        abstractReciprocityNormProjection A K.field L₂.field P.field hP₂ L₂.below z =
          0 := by
      rw [abstractReciprocityNormProjection_finiteNormClass]
      exact (finiteNormClass_eq_zero_iff A K.field L₂.field L₂.below a).2 ha₂
    have hnat₁ := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EKK L₁.field P.field L₁.below P.below hP₁
    have hnat₂ := D.finiteReciprocityNaturality_restriction_norm_commutes
      A v hAxiom EKK L₂.field P.field L₂.below P.below hP₂
    rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection,
      finiteReciprocityNaturalityRestriction_sameBase_eq_restriction] at hnat₁ hnat₂
    have hres₁ :
        (abstractReciprocityRestriction K.field L₁.field P.field hP₁
          L₁.below).toAdditive
            σ = 0 := by
      apply hbij₁.1
      calc
        D.finiteReciprocityHom A v hAxiom K L₁.field L₁.below
            ((abstractReciprocityRestriction K.field L₁.field P.field hP₁
              L₁.below).toAdditive σ) =
            abstractReciprocityNormProjection A K.field L₁.field P.field hP₁
              L₁.below
                (D.finiteReciprocityHom A v hAxiom K P.field P.below σ) := by
                  exact (DFunLike.congr_fun hnat₁ σ).symm
        _ = abstractReciprocityNormProjection A K.field L₁.field P.field hP₁
              L₁.below z := congrArg _ hσ
        _ = 0 := hz₁
        _ = D.finiteReciprocityHom A v hAxiom K L₁.field L₁.below 0 :=
          (map_zero _).symm
    have hres₂ :
        (abstractReciprocityRestriction K.field L₂.field P.field hP₂
          L₂.below).toAdditive
            σ = 0 := by
      apply hbij₂.1
      calc
        D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below
            ((abstractReciprocityRestriction K.field L₂.field P.field hP₂
              L₂.below).toAdditive σ) =
            abstractReciprocityNormProjection A K.field L₂.field P.field hP₂
              L₂.below
                (D.finiteReciprocityHom A v hAxiom K P.field P.below σ) := by
                  exact (DFunLike.congr_fun hnat₂ σ).symm
        _ = abstractReciprocityNormProjection A K.field L₂.field P.field hP₂
              L₂.below z := congrArg _ hσ
        _ = 0 := hz₂
        _ = D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below 0 :=
          (map_zero _).symm
    have hleft :
        abstractReciprocityRestriction K.field L₁.field P.field hP₁
          L₁.below σ.toMul =
          1 := by
      exact congrArg Additive.toMul hres₁
    have hright :
        abstractReciprocityRestriction K.field L₂.field P.field hP₂
          L₂.below σ.toMul =
          1 := by
      exact congrArg Additive.toMul hres₂
    have hσMul : σ.toMul = 1 := by
      let k : K.field.toSubgroup := Quotient.out σ.toMul
      have hkleft : k ∈ extensionSubgroup K.field L₁.field L₁.below := by
        apply (QuotientGroup.eq_one_iff k).1
        have := hleft
        rw [← Quotient.out_eq' σ.toMul] at this
        exact this
      have hkright : k ∈ extensionSubgroup K.field L₂.field L₂.below := by
        apply (QuotientGroup.eq_one_iff k).1
        have := hright
        rw [← Quotient.out_eq' σ.toMul] at this
        exact this
      have hkP : k ∈ extensionSubgroup K.field P.field P.below := by
        apply (mem_extensionSubgroup_iff K.field P.field P.below k).2
        exact ⟨
          (mem_extensionSubgroup_iff K.field L₁.field L₁.below k).1 hkleft,
          (mem_extensionSubgroup_iff K.field L₂.field L₂.below k).1 hkright⟩
      calc
        σ.toMul = QuotientGroup.mk k := (Quotient.out_eq' σ.toMul).symm
        _ = 1 := (QuotientGroup.eq_one_iff k).2 hkP
    have hσzero : σ = 0 := by
      apply Additive.ext
      exact hσMul
    have hz : z = 0 := by
      calc
        z = D.finiteReciprocityHom A v hAxiom K P.field P.below σ := hσ.symm
        _ = D.finiteReciprocityHom A v hAxiom K P.field P.below 0 :=
          congrArg _ hσzero
        _ = 0 := map_zero _
    change a ∈ finiteNormSubgroup A K.field P.field P.below
    exact (finiteNormClass_eq_zero_iff A K.field P.field P.below a).1 hz

/-- Restriction along an inclusion of finite abelian subextensions.  The
proof-dependent raw quotient map is transported through the two named
quotient boundaries here and nowhere in its callers. -/
def restriction
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    {L₁ L₂ : FiniteAbelianSubextension K} (h₁₂ : L₁ ≤ L₂) :
    L₂.extensionQuotient →* L₁.extensionQuotient := by
  letI : (extensionSubgroup K L₁.field L₁.below).Normal := L₁.normal
  letI : (extensionSubgroup K L₂.field L₂.below).Normal := L₂.normal
  exact L₁.extensionQuotientMulEquiv.symm.toMonoidHom.comp
    ((abstractReciprocityRestriction K L₁.field L₂.field h₁₂ L₁.below).comp
      L₂.extensionQuotientMulEquiv.toMonoidHom)

/--
Establishes the identity `restriction h₁₂ (L₂.extensionQuotientMk k) = L₁.extensionQuotientMk k`.
-/
@[simp]
theorem restriction_mk
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    {L₁ L₂ : FiniteAbelianSubextension K} (h₁₂ : L₁ ≤ L₂)
    (k : K.toSubgroup) :
    restriction h₁₂ (L₂.extensionQuotientMk k) =
      L₁.extensionQuotientMk k := by
  apply L₁.extensionQuotientMulEquiv.injective
  simp [restriction]

/-- Restriction from the actual Galois quotient of `L₁L₂ / K` to that of
`L₁ / K`. -/
def compositumRestrictionLeft
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    (L₁.compositum L₂).extensionQuotient →* L₁.extensionQuotient :=
  restriction (L₁.le_compositum_left L₂)

/-- Restriction from the actual Galois quotient of `L₁L₂ / K` to that of
`L₂ / K`. -/
def compositumRestrictionRight
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    (L₁.compositum L₂).extensionQuotient →* L₂.extensionQuotient :=
  restriction (L₁.le_compositum_right L₂)

/--
Establishes the identity `compositumRestrictionLeft L₁ L₂ ((L₁.compositum L₂).extensionQuotientMk
k) = L₁.extensionQuotientMk k`.
-/
@[simp]
theorem compositumRestrictionLeft_mk
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) (k : K.toSubgroup) :
    compositumRestrictionLeft L₁ L₂
        ((L₁.compositum L₂).extensionQuotientMk k) =
      L₁.extensionQuotientMk k := by
  exact restriction_mk (L₁.le_compositum_left L₂) k

/--
Establishes the identity `compositumRestrictionRight L₁ L₂ ((L₁.compositum L₂).extensionQuotientMk
k) = L₂.extensionQuotientMk k`.
-/
@[simp]
theorem compositumRestrictionRight_mk
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) (k : K.toSubgroup) :
    compositumRestrictionRight L₁ L₂
        ((L₁.compositum L₂).extensionQuotientMk k) =
      L₂.extensionQuotientMk k := by
  exact restriction_mk (L₁.le_compositum_right L₂) k

/-- The two restriction maps from the Galois group of a compositum are
jointly injective.  This is proved on the literal quotient representatives:
an element trivial modulo both field subgroups lies in their intersection,
which is the subgroup representing the compositum. -/
theorem compositumRestriction_joint_injective
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    Function.Injective (fun q : (L₁.compositum L₂).extensionQuotient ↦
      (compositumRestrictionLeft L₁ L₂ q,
        compositumRestrictionRight L₁ L₂ q)) := by
  intro x y
  revert y
  refine (L₁.compositum L₂).extensionQuotient_inductionOn
    (motive := fun x ↦ ∀ y,
      (compositumRestrictionLeft L₁ L₂ x,
        compositumRestrictionRight L₁ L₂ x) =
          (compositumRestrictionLeft L₁ L₂ y,
            compositumRestrictionRight L₁ L₂ y) → x = y) x ?_
  intro a y
  refine (L₁.compositum L₂).extensionQuotient_inductionOn
    (motive := fun y ↦
      (compositumRestrictionLeft L₁ L₂
          ((L₁.compositum L₂).extensionQuotientMk a),
        compositumRestrictionRight L₁ L₂
          ((L₁.compositum L₂).extensionQuotientMk a)) =
        (compositumRestrictionLeft L₁ L₂ y,
          compositumRestrictionRight L₁ L₂ y) →
        (L₁.compositum L₂).extensionQuotientMk a = y) y ?_
  intro b hab
  have hleft :
      L₁.extensionQuotientMk a = L₁.extensionQuotientMk b :=
    congrArg Prod.fst hab
  have hright :
      L₂.extensionQuotientMk a = L₂.extensionQuotientMk b :=
    congrArg Prod.snd hab
  have hleftRaw := congrArg L₁.extensionQuotientMulEquiv hleft
  have hrightRaw := congrArg L₂.extensionQuotientMulEquiv hright
  simp only [L₁.extensionQuotientMk_apply] at hleftRaw
  simp only [L₂.extensionQuotientMk_apply] at hrightRaw
  apply (L₁.compositum L₂).extensionQuotientMulEquiv.injective
  simp only [FiniteAbelianSubextension.extensionQuotientMk_apply]
  apply QuotientGroup.eq.mpr
  apply (mem_extensionSubgroup_iff K (L₁.compositum L₂).field
    (L₁.compositum L₂).below _).2
  exact ⟨
    (mem_extensionSubgroup_iff K L₁.field L₁.below _).1
      (QuotientGroup.eq.mp hleftRaw),
    (mem_extensionSubgroup_iff K L₂.field L₂.below _).1
      (QuotientGroup.eq.mp hrightRaw)⟩

/-- Equivalently, the kernels of the two restrictions have trivial
intersection.  This is the literal group statement used in the first
paragraph of the proof of the finite abelian classification theorem. -/
theorem ker_compositumRestrictionLeft_inf_ker_compositumRestrictionRight
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    (L₁ L₂ : FiniteAbelianSubextension K) :
    (compositumRestrictionLeft L₁ L₂).ker ⊓
        (compositumRestrictionRight L₁ L₂).ker = ⊥ := by
  ext q
  constructor
  · intro hq
    rw [Subgroup.mem_inf] at hq
    rw [Subgroup.mem_bot]
    apply compositumRestriction_joint_injective L₁ L₂
    apply Prod.ext
    · simpa using hq.1
    · simpa using hq.2
  · intro hq
    rw [Subgroup.mem_bot] at hq
    subst q
    simp

/-! ## Recovering a field from the order of its finite quotient -/

/-- If one finite abelian extension is contained in another and their
actual Galois quotients have the same finite cardinality, then the fields
are equal.  This is the group-theoretic final step in the injectivity
finite classification argument, where equality of cardinalities comes from finite reciprocity.
-/
theorem eq_of_le_of_extensionQuotient_card_eq
    {G : Type*} [Group G] [TopologicalSpace G] {K : ClosedSubgroup G}
    {L₁ L₂ : FiniteAbelianSubextension K} (h₁₂ : L₁ ≤ L₂)
    (hcard : Nat.card L₂.extensionQuotient =
      Nat.card L₁.extensionQuotient) :
    L₁ = L₂ := by
  let r := restriction h₁₂
  have hrSurjective : Function.Surjective r := by
    simpa [r, restriction] using
      L₁.extensionQuotientMulEquiv.symm.surjective.comp
        ((abstractReciprocityRestriction_surjective K L₁.field L₂.field
          h₁₂ L₁.below).comp
            L₂.extensionQuotientMulEquiv.surjective)
  have hrBijective : Function.Bijective r :=
    (Nat.bijective_iff_surjective_and_card r).2
      ⟨hrSurjective, hcard⟩
  apply le_antisymm h₁₂
  intro g hg
  let k : K.toSubgroup := ⟨g, L₁.below hg⟩
  have hrOne : r (L₂.extensionQuotientMk k) = 1 := by
    rw [show r (L₂.extensionQuotientMk k) =
      L₁.extensionQuotientMk k by exact restriction_mk h₁₂ k]
    apply L₁.extensionQuotientMulEquiv.injective
    rw [map_one, L₁.extensionQuotientMk_apply]
    apply (QuotientGroup.eq_one_iff k).2
    exact (mem_extensionSubgroup_iff K L₁.field L₁.below k).2 hg
  have hkOne : L₂.extensionQuotientMk k = 1 := by
    apply hrBijective.1
    simpa [r] using hrOne
  have hkOneRaw := congrArg L₂.extensionQuotientMulEquiv hkOne
  simp only [L₂.extensionQuotientMk_apply, map_one] at hkOneRaw
  exact (mem_extensionSubgroup_iff K L₂.field L₂.below k).1
    ((QuotientGroup.eq_one_iff k).1 hkOneRaw)

/-- The order-reversing finite classification argument, kept private until the public
the finite abelian classification theorem supplies the compositum formula and the two reciprocity
bijectivities from finite reciprocity. -/
private theorem le_iff_normSubgroup_le_of_compositum_and_reciprocity
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field)
    (hcomp : (L₁.compositum L₂).normSubgroup A =
      L₁.normSubgroup A ⊓ L₂.normSubgroup A)
    (hbijP : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K (L₁.compositum L₂).field
        (L₁.compositum L₂).below))
    (hbij₂ : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below)) :
    L₁ ≤ L₂ ↔ L₂.normSubgroup A ≤ L₁.normSubgroup A := by
  constructor
  · exact normSubgroup_antitone A
  · intro hnorm
    let P := L₁.compositum L₂
    have hNP : P.normSubgroup A = L₂.normSubgroup A := by
      calc
        P.normSubgroup A = L₁.normSubgroup A ⊓ L₂.normSubgroup A := hcomp
        _ = L₂.normSubgroup A := inf_eq_right.mpr hnorm
    let hPfinite : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) :=
      P.finite
    let hL₂finite : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field L₂.field L₂.below) :=
      L₂.finite
    let hPNormFinite : Finite
        (FiniteNormQuotient A K.field P.field P.below) :=
      Finite.of_surjective
        (D.finiteReciprocityHom A v hAxiom K P.field P.below) hbijP.2
    let hL₂NormFinite : Finite
        (FiniteNormQuotient A K.field L₂.field L₂.below) :=
      Finite.of_surjective
        (D.finiteReciprocityHom A v hAxiom K L₂.field L₂.below) hbij₂.2
    have hnormCard :
        Nat.card (FiniteNormQuotient A K.field P.field P.below) =
          Nat.card (FiniteNormQuotient A K.field L₂.field L₂.below) := by
      apply Nat.card_congr
      exact ((finiteNormQuotientConcreteEquiv A K.field P.field P.below).trans
        ((QuotientAddGroup.quotientAddEquivOfEq (by
          simpa [FiniteAbelianSubextension.normSubgroup] using hNP)).trans
          (finiteNormQuotientConcreteEquiv A K.field L₂.field L₂.below).symm)).toEquiv
    have hPcard :
        Nat.card P.extensionQuotient =
          Nat.card (FiniteNormQuotient A K.field P.field P.below) := by
      change Nat.card (Additive P.extensionQuotient) =
        Nat.card (FiniteNormQuotient A K.field P.field P.below)
      exact Nat.card_congr (Equiv.ofBijective _ hbijP)
    have hL₂card :
        Nat.card L₂.extensionQuotient =
          Nat.card (FiniteNormQuotient A K.field L₂.field L₂.below) := by
      change Nat.card (Additive L₂.extensionQuotient) =
        Nat.card (FiniteNormQuotient A K.field L₂.field L₂.below)
      exact Nat.card_congr (Equiv.ofBijective _ hbij₂)
    have hcard : Nat.card P.extensionQuotient =
        Nat.card L₂.extensionQuotient :=
      hPcard.trans (hnormCard.trans hL₂card.symm)
    have hL₂P : L₂ = P :=
      eq_of_le_of_extensionQuotient_card_eq
        (le_compositum_right L₁ L₂) hcard
    rw [hL₂P]
    exact le_compositum_left L₁ L₂

/-- The final surjectivity step: surjectivity and order reversal turn
the unconditional inclusion for an intersection field into equality. -/
private theorem normSubgroup_intersection_eq_sup_of_surjective_and_order
    [IsTopologicalGroup G] [CompactSpace G]
    (A : Rep ℤ G) (K : ClosedSubgroup G)
    (L₁ L₂ : FiniteAbelianSubextension K)
    (hsurjective : ∀ H : AddSubgroup (ambientFixedAddSubgroup A K),
      IsNormOpen A K (H : Set (ambientFixedAddSubgroup A K)) →
        ∃ L : FiniteAbelianSubextension K, L.normSubgroup A = H)
    (horder : ∀ X Y : FiniteAbelianSubextension K,
      X ≤ Y ↔ Y.normSubgroup A ≤ X.normSubgroup A) :
    (L₁.intersection L₂).normSubgroup A =
      L₁.normSubgroup A ⊔ L₂.normSubgroup A := by
  apply le_antisymm
  · let H := L₁.normSubgroup A ⊔ L₂.normSubgroup A
    obtain ⟨L, hL⟩ := hsurjective H (sup_normSubgroup_isOpen A L₁ L₂)
    have hLL₁ : L ≤ L₁ := by
      apply (horder L L₁).2
      rw [hL]
      exact le_sup_left
    have hLL₂ : L ≤ L₂ := by
      apply (horder L L₂).2
      rw [hL]
      exact le_sup_right
    have hLintersection : L ≤ L₁.intersection L₂ :=
      le_intersection hLL₁ hLL₂
    have hnorm := normSubgroup_antitone A hLintersection
    rw [hL] at hnorm
    exact hnorm
  · exact sup_normSubgroup_le_intersection A L₁ L₂

end FiniteAbelianSubextension

namespace FiniteGaloisSubextension

variable {K : ClosedSubgroup G} [IsTopologicalGroup G]

local instance classification_extensionQuotient_finite
    (E : FiniteGaloisSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K E.field E.below) :=
  E.finite

local instance classification_abelianExtension_normal
    (M : FiniteAbelianSubextension K) :
    (extensionSubgroup K M.field M.below).Normal :=
  M.normal

local instance classification_abelianExtension_finite
    (M : FiniteAbelianSubextension K) :
    Finite (K.toSubgroup ⧸ extensionSubgroup K M.field M.below) :=
  M.finite

/-- The original finite Galois field lies below the abelian class-field
candidate cut out inside it. -/
theorem classFieldCandidate_field_le
    (E : FiniteGaloisSubextension K) (A : Rep ℤ G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient)) :
    E.field.toSubgroup ≤
      (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).field.toSubgroup := by
  rw [classFieldCandidate_field A E H rE]
  exact E.field_le_intermediateField
    (reciprocityPreimageSubgroup A E H rE)

/-- Restriction from `E/K` to its class-field candidate is trivial exactly
on the pulled-back subgroup used to define that candidate. -/
theorem classFieldCandidate_restriction_eq_one_iff
    (E : FiniteGaloisSubextension K) (A : Rep ℤ G)
    (H : AddSubgroup (ambientFixedAddSubgroup A K))
    (rE : FiniteNormQuotient A K E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (q : E.extensionQuotient) :
    abstractReciprocityRestriction K
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).field E.field
        (classFieldCandidate_field_le E A H rE)
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).below q = 1 ↔
      q ∈ reciprocityPreimageSubgroup A E H rE := by
  let S := reciprocityPreimageSubgroup A E H rE
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE
  let hEM := classFieldCandidate_field_le E A H rE
  let k : K.toSubgroup := Quotient.out q
  rw [← Quotient.out_eq' q]
  constructor
  · intro hk
    have hkM : k ∈ extensionSubgroup K M.field M.below :=
      (QuotientGroup.eq_one_iff k).1 hk
    have hkMfield : k.1 ∈ M.field.toSubgroup :=
      (mem_extensionSubgroup_iff K M.field M.below k).1 hkM
    have hkIntermediate : k.1 ∈ (E.intermediateField S).toSubgroup := by
      rw [← classFieldCandidate_field A E H rE]
      exact hkMfield
    have hkIntermediateSubgroup :
        k ∈ extensionSubgroup K (E.intermediateField S)
          (E.intermediateField_le_base S) :=
      (mem_extensionSubgroup_iff K (E.intermediateField S)
        (E.intermediateField_le_base S) k).2 hkIntermediate
    rw [E.extensionSubgroup_intermediateField_eq S] at hkIntermediateSubgroup
    exact hkIntermediateSubgroup
  · intro hkS
    have hkIntermediateSubgroup : k ∈ E.intermediateSubgroup S := hkS
    rw [← E.extensionSubgroup_intermediateField_eq S] at hkIntermediateSubgroup
    have hkIntermediate : k.1 ∈ (E.intermediateField S).toSubgroup :=
      (mem_extensionSubgroup_iff K (E.intermediateField S)
        (E.intermediateField_le_base S) k).1 hkIntermediateSubgroup
    have hkMfield : k.1 ∈ M.field.toSubgroup := by
      rw [classFieldCandidate_field A E H rE]
      exact hkIntermediate
    apply (QuotientGroup.eq_one_iff k).2
    exact (mem_extensionSubgroup_iff K M.field M.below k).2 hkMfield

/-- The finite classification surjectivity diagram chase.  The final public theorem feeds
`rE` and its compatibility from finite reciprocity, so neither appears as an
assumption of the classification endpoint. -/
private theorem classFieldCandidate_normSubgroup_eq_of_reciprocity
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (E : FiniteGaloisSubextension K.field)
    (H : AddSubgroup (ambientFixedAddSubgroup A K.field))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H)
    (rE : FiniteNormQuotient A K.field E.field E.below ≃+
      Additive (Group.Abelianization E.extensionQuotient))
    (hcompatE : ∀ q : E.extensionQuotient,
      rE.symm (Additive.ofMul (Group.Abelianization.of q)) =
        D.finiteReciprocityHom A v hAxiom K E.field E.below
          (Additive.ofMul q))
    (hbijM : Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).field
        (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).below)) :
    (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).normSubgroup A = H := by
  let S := reciprocityPreimageSubgroup A E H rE
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE
  let hEM := classFieldCandidate_field_le E A H rE
  let EKK : FiniteAbstractFieldExtension G :=
    { field := K
      base := K
      below := le_rfl
      finiteQuotient := (FiniteGaloisSubextension.refl K.field).finite }
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field K.field le_rfl) :=
    (FiniteGaloisSubextension.refl K.field).finite
  have hnat := D.finiteReciprocityNaturality_restriction_norm_commutes
    A v hAxiom EKK M.field E.field M.below E.below hEM
  rw [finiteReciprocityNaturalityNormMap_sameBase_eq_normProjection,
    finiteReciprocityNaturalityRestriction_sameBase_eq_restriction]
      at hnat
  ext a
  have haClass :=
    reciprocityClass_mem_preimageSubgroup_iff A E H hEH rE a
  let zE : FiniteNormQuotient A K.field E.field E.below :=
    finiteNormClass A K.field E.field E.below a
  let ab : Additive (Group.Abelianization E.extensionQuotient) := rE zE
  let q : E.extensionQuotient := Quotient.out ab.toMul
  let zM : FiniteNormQuotient A K.field M.field M.below :=
    finiteNormClass A K.field M.field M.below a
  have hab : Additive.ofMul (Group.Abelianization.of q) = ab := by
    apply Additive.ext
    exact Quotient.out_eq' ab.toMul
  have hrecE :
      D.finiteReciprocityHom A v hAxiom K E.field E.below
          (Additive.ofMul q) = zE := by
    rw [← hcompatE q, hab, AddEquiv.symm_apply_apply]
  have hcomm :
      D.finiteReciprocityHom A v hAxiom K M.field M.below
          ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q)) = zM := by
    calc
      D.finiteReciprocityHom A v hAxiom K M.field M.below
          ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q)) =
        abstractReciprocityNormProjection A K.field M.field E.field hEM M.below
          (D.finiteReciprocityHom A v hAxiom K E.field E.below
            (Additive.ofMul q)) := by
              exact (DFunLike.congr_fun hnat (Additive.ofMul q)).symm
      _ = abstractReciprocityNormProjection A K.field M.field E.field hEM M.below zE :=
        congrArg _ hrecE
      _ = zM := by
        rw [abstractReciprocityNormProjection_finiteNormClass]
  change a ∈ finiteNormSubgroup A K.field M.field M.below ↔ a ∈ H
  constructor
  · intro haM
    have hzM : zM = 0 :=
      (finiteNormClass_eq_zero_iff A K.field M.field M.below a).2 haM
    have hresZero :
        (abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q) = 0 := by
      apply hbijM.1
      calc
        D.finiteReciprocityHom A v hAxiom K M.field M.below
            ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
              (Additive.ofMul q)) = zM := hcomm
        _ = 0 := hzM
        _ = D.finiteReciprocityHom A v hAxiom K M.field M.below 0 :=
          (map_zero _).symm
    have hresOne :
        abstractReciprocityRestriction K.field M.field E.field hEM M.below q = 1 := by
      exact congrArg Additive.toMul hresZero
    apply haClass.1
    have hqS :=
      (classFieldCandidate_restriction_eq_one_iff E A H rE q).1
        hresOne
    convert hqS using 1; rfl
  · intro haH
    have hqS : q ∈ S := by
      apply haClass.2 at haH
      convert haH using 1; rfl
    have hresOne :
        abstractReciprocityRestriction K.field M.field E.field hEM M.below q = 1 :=
      (classFieldCandidate_restriction_eq_one_iff E A H rE q).2 hqS
    have hresZero :
        (abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
            (Additive.ofMul q) = 0 := by
      exact congrArg Additive.ofMul hresOne
    have hzM : zM = 0 := by
      calc
        zM = D.finiteReciprocityHom A v hAxiom K M.field M.below
            ((abstractReciprocityRestriction K.field M.field E.field hEM M.below).toAdditive
              (Additive.ofMul q)) := hcomm.symm
        _ = D.finiteReciprocityHom A v hAxiom K M.field M.below 0 :=
          congrArg _ hresZero
        _ = 0 := map_zero _
    exact (finiteNormClass_eq_zero_iff A K.field M.field M.below a).1 hzM

/-- The third-isomorphism quotient by `S` is literally restriction from
`E / K` to the intermediate field fixed by `S`.  This representative-level
identity connects the candidate quotient in the surjectivity construction
of the finite abelian classification theorem to restriction compatibility's restriction map. -/
theorem upperQuotientEquiv_quotientMk_eq_restriction
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : ClosedSubgroup G}
    (E : FiniteGaloisSubextension K) (S : Subgroup E.extensionQuotient)
    [hS : S.Normal] (q : E.extensionQuotient) :
    letI : (extensionSubgroup K E.field E.below).Normal := E.normal
    letI : (extensionSubgroup K (E.intermediateField S)
      (E.intermediateField_le_base S)).Normal :=
      E.intermediateField_normal S hS
    E.upperQuotientEquiv S (QuotientGroup.mk q) =
      abstractReciprocityRestriction K (E.intermediateField S) E.field
        (E.field_le_intermediateField S)
        (E.intermediateField_le_base S) q := by
  let : (extensionSubgroup K E.field E.below).Normal := E.normal
  let : (extensionSubgroup K (E.intermediateField S)
      (E.intermediateField_le_base S)).Normal :=
    E.intermediateField_normal S hS
  refine QuotientGroup.induction_on q ?_
  intro k
  exact E.upperQuotientEquiv_mk_mk S k

end FiniteGaloisSubextension
end ClassFormation

namespace ClassFormation

open CyclicCohomology KummerTheory

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace FiniteAbelianSubextension

variable {D : DegreeData G} {A : Rep ℤ G}

/-- finite reciprocity specialized to an actual finite abelian extension.
The two halves are supplied by the general Sylow surjectivity argument and
the cyclic-coordinate injectivity argument; no bijectivity premise is
exposed by the finite abelian classification theorem. -/
private theorem reciprocityEquiv_bijective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G)
    (L : FiniteAbelianSubextension K.field) :
    letI : Finite
        (K.field.toSubgroup ⧸
          extensionSubgroup K.field L.field L.below) := L.finite
    Function.Bijective
      (D.finiteReciprocityHom A v hAxiom K L.field L.below) := by
  let : (extensionSubgroup K.field L.field L.below).Normal := L.normal
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L.field L.below) := L.finite
  let : IsMulCommutative L.toFiniteGaloisExtension.extensionQuotient :=
    L.commutative
  exact ⟨
    v.abstractReciprocity_abelian_finiteReciprocityHom_injective
      hcf hAxiom K L.toFiniteGaloisExtension,
    v.abstractReciprocity_finiteReciprocityHom_surjective
      hcf hAxiom K L.toFiniteGaloisExtension⟩

/-- The first displayed formula in the finite abelian classification theorem: the norm subgroup of the compositum is
the intersection of the two norm subgroups.  This is the first paragraph
of the finite classification proof, with finite reciprocity supplying all three vertical
isomorphisms. -/
theorem normSubgroup_compositum
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    (L₁.compositum L₂).normSubgroup A =
      L₁.normSubgroup A ⊓ L₂.normSubgroup A := by
  let hAxiom := v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  exact normSubgroup_compositum_eq_inf_of_reciprocity_bijective
    D A v hAxiom K L₁ L₂
      (reciprocityEquiv_bijective
        v hcf hAxiom K L₁)
      (reciprocityEquiv_bijective
        v hcf hAxiom K L₂)
      (reciprocityEquiv_bijective
        v hcf hAxiom K (L₁.compositum L₂))

/-- The order-reversal assertion in the finite abelian classification theorem: field inclusion is exactly reverse inclusion of norm
subgroups. -/
theorem le_iff_normSubgroup_le
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    L₁ ≤ L₂ ↔ L₂.normSubgroup A ≤ L₁.normSubgroup A := by
  let hAxiom := v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  exact le_iff_normSubgroup_le_of_compositum_and_reciprocity
    D A v hAxiom K L₁ L₂
      (normSubgroup_compositum v hcf K L₁ L₂)
      (reciprocityEquiv_bijective
        v hcf hAxiom K (L₁.compositum L₂))
      (reciprocityEquiv_bijective
        v hcf hAxiom K L₂)

/-- The forward map in the finite abelian classification theorem is injective. -/
theorem normSubgroupMap_injective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    Function.Injective (normSubgroupMap A :
      FiniteAbelianSubextension K.field → NormOpenAddSubgroup A K.field) := by
  intro L₁ L₂ h
  have hnorm : L₁.normSubgroup A = L₂.normSubgroup A := by
    exact congrArg Subtype.val h
  apply le_antisymm
  · apply (le_iff_normSubgroup_le v hcf K L₁ L₂).2
    rw [hnorm]
  · apply (le_iff_normSubgroup_le v hcf K L₂ L₁).2
    rw [hnorm]

/-- The kernel equality in the surjectivity surjectivity step.  Starting
from `N_E ≤ H`, pull `H / N_E` back through the actual norm-residue symbol
of finite reciprocity and take its fixed field.  The norm subgroup of that concrete
finite abelian candidate is exactly `H`. -/
theorem classFieldCandidate_normSubgroup_eq
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (E : FiniteGaloisSubextension K.field)
    (H : AddSubgroup (ambientFixedAddSubgroup A K.field))
    (hEH : ClassFormation.FiniteGaloisSubextension.normSubgroup A E ≤ H) :
    let rE := D.normResidueSymbol A v hcf K E
    (ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE).normSubgroup A = H := by
  dsimp only
  let : (extensionSubgroup K.field E.field E.below).Normal := E.normal
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field E.field E.below) := E.finite
  let hAxiom := v.classFieldAxiom_implies_unramifiedUnitCohomology hcf
  let rE := D.normResidueSymbol A v hcf K E
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H rE
  have hcompatE (q : E.extensionQuotient) :
      rE.symm (Additive.ofMul (Group.Abelianization.of q)) =
        D.finiteReciprocityHom A v hAxiom K E.field E.below
          (Additive.ofMul q) := by
    simpa only [rE, DegreeData.normResidueSymbol, AddEquiv.symm_symm] using
      D.abstractReciprocityEquiv_apply_of A v hcf K E q
  exact
    FiniteGaloisSubextension.classFieldCandidate_normSubgroup_eq_of_reciprocity
      D A v hAxiom K E H hEH rE hcompatE
        (reciprocityEquiv_bijective
          v hcf hAxiom K M)

/-- Every open subgroup in the norm topology is the norm subgroup of an
actual finite abelian extension.  The extension is the fixed field of the
literal preimage of `H / N_E` under the norm-residue symbol of finite reciprocity.
-/
theorem normSubgroupMap_surjective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    Function.Surjective (normSubgroupMap A :
      FiniteAbelianSubextension K.field → NormOpenAddSubgroup A K.field) := by
  intro H
  obtain ⟨E, hEH⟩ := normOpenAddSubgroup_contains_finiteNormSubgroup
    A K.field H.1 H.2
  let : (extensionSubgroup K.field E.field E.below).Normal := E.normal
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field E.field E.below) := E.finite
  let rE := D.normResidueSymbol A v hcf K E
  let M := ClassFormation.FiniteGaloisSubextension.classFieldCandidate A E H.1 rE
  have hM : M.normSubgroup A = H.1 := by
    simpa only [rE, M] using
      classFieldCandidate_normSubgroup_eq
        v hcf K E H.1 hEH
  refine ⟨M, ?_⟩
  apply Subtype.ext
  exact hM

/-- The norm-subgroup map of the finite abelian classification theorem is bijective. -/
theorem normSubgroupMap_bijective
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    Function.Bijective (normSubgroupMap A :
      FiniteAbelianSubextension K.field → NormOpenAddSubgroup A K.field) :=
  ⟨normSubgroupMap_injective v hcf K,
    normSubgroupMap_surjective v hcf K⟩

/-- **the finite abelian classification theorem.** Finite abelian extensions of the base are order-isomorphic
to the opposite poset of norm-open subgroups. -/
noncomputable def normSubgroupOrderIso
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) :
    FiniteAbelianSubextension K.field ≃o (NormOpenAddSubgroup A K.field)ᵒᵈ where
  toEquiv := Equiv.ofBijective (normSubgroupMap A)
    (normSubgroupMap_bijective v hcf K)
  map_rel_iff' := by
    intro L₁ L₂
    change L₂.normSubgroup A ≤ L₁.normSubgroup A ↔ L₁ ≤ L₂
    exact (le_iff_normSubgroup_le v hcf K L₁ L₂).symm

/--
The defining evaluation formula for `normSubgroupOrderIso` is `(OrderDual.ofDual
(normSubgroupOrderIso v hcf K L)).1 = L.normSubgroup A`.
-/
@[simp]
theorem normSubgroupOrderIso_apply
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L : FiniteAbelianSubextension K.field) :
    (OrderDual.ofDual (normSubgroupOrderIso v hcf K L)).1 =
      L.normSubgroup A :=
  rfl

/-- The second displayed formula in the finite abelian classification theorem: the norm subgroup of the
intersection field is the product of the two norm subgroups (their supremum
in additive notation). -/
theorem normSubgroup_intersection
    (v : ValuationData D A) (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G)
    (L₁ L₂ : FiniteAbelianSubextension K.field) :
    (L₁.intersection L₂).normSubgroup A =
      L₁.normSubgroup A ⊔ L₂.normSubgroup A := by
  apply normSubgroup_intersection_eq_sup_of_surjective_and_order
    A K.field L₁ L₂
  · intro H hH
    let Hopen : NormOpenAddSubgroup A K.field := ⟨H, hH⟩
    obtain ⟨L, hL⟩ :=
      normSubgroupMap_surjective v hcf K Hopen
    refine ⟨L, ?_⟩
    exact congrArg Subtype.val hL
  · exact le_iff_normSubgroup_le v hcf K

end FiniteAbelianSubextension
end ClassFormation

end

end
