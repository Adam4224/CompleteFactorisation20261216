-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import DZ436.P0064
public import DZ436.P0118
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import DZ436.P0104
public import Mathlib.FieldTheory.Normal.Basic
public import DZ436.P0112
public import DZ436.P0073
public import ClassFieldTheory.Definitions.GlobalClassFieldTheory.FiniteAbelianExtension
public import DZ436.P0152
public import DZ436.P0181
public import DZ436.P0162
public import DZ436.P0155
public import DZ436.P0187

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteAbelianization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Absolute abelianization inside the separable closure

For an arbitrary field, this module identifies the topological abelianization
of the Galois group of its separable closure with the Galois group of the
maximal abelian subextension.  Working inside the separable closure makes the
construction uniform in every characteristic.
-/

noncomputable section

open scoped IsMulCommutative

variable (K : Type) [Field K]

/-- The closure of the commutator subgroup of the separable absolute Galois
group, packaged as a closed subgroup. -/
def absoluteCommutatorClosure :
    ClosedSubgroup Gal(SeparableClosure K / K) where
  toSubgroup :=
    (commutator Gal(SeparableClosure K / K)).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _

/-- The topological closure of the absolute commutator subgroup is normal. -/
instance absoluteCommutatorClosure_normal :
    (absoluteCommutatorClosure K).Normal := by
  change
    ((commutator Gal(SeparableClosure K / K)).topologicalClosure).Normal
  infer_instance

/-- The maximal abelian subextension of the separable closure. -/
def maximalAbelianExtension :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField (absoluteCommutatorClosure K).toSubgroup

/-- The maximal abelian subextension is Galois over the base field. -/
instance maximalAbelianExtension_isGalois :
    IsGalois K (maximalAbelianExtension K) := by
  apply (InfiniteGalois.normal_iff_isGalois
    (maximalAbelianExtension K)).1
  change
    (IntermediateField.fixedField
      (absoluteCommutatorClosure K).toSubgroup).fixingSubgroup.Normal
  rw [InfiniteGalois.fixingSubgroup_fixedField
    (absoluteCommutatorClosure K)]
  infer_instance

/-- The algebraic quotient equivalence from the absolute topological
abelianization to the Galois group of the maximal abelian extension. -/
noncomputable def absoluteAbelianizationMulEquivMaximalAbelianGalois :
    TopologicalAbelianization Gal(SeparableClosure K / K) ≃*
      Gal(maximalAbelianExtension K / K) :=
  InfiniteGalois.normalAutEquivQuotient (absoluteCommutatorClosure K)

/-- The algebraic equivalence sends a quotient class to restriction to the
maximal abelian extension. -/
@[simp]
theorem absoluteAbelianizationMulEquivMaximalAbelianGalois_mk
    (sigma : Gal(SeparableClosure K / K)) :
    absoluteAbelianizationMulEquivMaximalAbelianGalois K
        (QuotientGroup.mk sigma) =
      AlgEquiv.restrictNormalHom (maximalAbelianExtension K) sigma :=
  rfl

/-- The algebraic equivalence from the absolute abelianization is continuous. -/
theorem absoluteAbelianizationMulEquivMaximalAbelianGalois_continuous :
    Continuous (absoluteAbelianizationMulEquivMaximalAbelianGalois K) := by
  apply (QuotientGroup.isQuotientMap_mk
    (absoluteCommutatorClosure K).toSubgroup).continuous_iff.2
  refine (InfiniteGalois.restrictNormalHom_continuous
    (maximalAbelianExtension K)).congr ?_
  intro sigma
  exact
    (absoluteAbelianizationMulEquivMaximalAbelianGalois_mk K sigma).symm

/-- The canonical topological identification of the absolute separable
Galois group's abelianization with the maximal abelian Galois group. -/
noncomputable def absoluteTopologicalAbelianizationEquivMaximalAbelianGalois :
    TopologicalAbelianization Gal(SeparableClosure K / K) ≃ₜ*
      Gal(maximalAbelianExtension K / K) := by
  letI : T2Space Gal(maximalAbelianExtension K / K) :=
    krullTopology_t2
  let h :
      TopologicalAbelianization Gal(SeparableClosure K / K) ≃ₜ
        Gal(maximalAbelianExtension K / K) :=
    Continuous.homeoOfEquivCompactToT2
      (f := (absoluteAbelianizationMulEquivMaximalAbelianGalois K).toEquiv)
      (absoluteAbelianizationMulEquivMaximalAbelianGalois_continuous K)
  exact
    { h with
      map_mul' :=
        (absoluteAbelianizationMulEquivMaximalAbelianGalois K).map_mul }

/-- The absolute topological abelianization is totally disconnected. -/
instance absoluteTopologicalAbelianization_totallyDisconnectedSpace :
    TotallyDisconnectedSpace
      (TopologicalAbelianization Gal(SeparableClosure K / K)) :=
  Homeomorph.totallyDisconnectedSpace
    (absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K).symm.toHomeomorph

/-- The maximal abelian subextension has an abelian Galois group. -/
instance maximalAbelianExtension_isAbelianGalois :
    IsAbelianGalois K (maximalAbelianExtension K) where
  is_comm.comm sigma tau := by
    apply
      (absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K).symm.injective
    simp only [map_mul]
    exact mul_comm _ _

/-- Every finite abelian intermediate field of the separable closure is
contained in the maximal abelian extension. -/
theorem finiteAbelianIntermediateField_le_maximalAbelianExtension
    (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    E ≤ maximalAbelianExtension K := by
  rw [maximalAbelianExtension, IntermediateField.le_iff_le]
  change
    (commutator Gal(SeparableClosure K / K)).topologicalClosure ≤
      E.fixingSubgroup
  apply Subgroup.topologicalClosure_minimal
  · rw [← E.restrictNormalHom_ker]
    exact
      Group.Abelianization.commutator_le_ker
        (AlgEquiv.restrictNormalHom
          (F := K) (K₁ := SeparableClosure K) E)
  · exact E.fixingSubgroup_isClosed

/-- A selected embedding of a finite abelian extension into the maximal
abelian extension.  Naming this embedding keeps downstream finite-coordinate
arguments independent of the implementation of the separable closure. -/
noncomputable def finiteAbelianExtensionEmbeddingIntoMaximalAbelianExtension
    (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    L →ₐ[K] maximalAbelianExtension K := by
  let i : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e : L ≃ₐ[K] i.fieldRange := i.equivFieldRange
  letI : FiniteDimensional K i.fieldRange :=
    e.toLinearEquiv.finiteDimensional
  letI : IsAbelianGalois K i.fieldRange :=
    IsAbelianGalois.of_algHom e.symm.toAlgHom
  have hle : i.fieldRange ≤ maximalAbelianExtension K :=
    finiteAbelianIntermediateField_le_maximalAbelianExtension K i.fieldRange
  exact
    i.codRestrict (maximalAbelianExtension K).toSubalgebra
      (fun x => hle (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩))

/-- The finite Galois intermediate field of the maximal abelian extension
selected by a finite abelian extension. -/
noncomputable def finiteAbelianExtensionInMaximalAbelianExtension
    (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    FiniteGaloisIntermediateField K (maximalAbelianExtension K) :=
  let j := finiteAbelianExtensionEmbeddingIntoMaximalAbelianExtension K L
  { toIntermediateField := j.fieldRange
    finiteDimensional := j.equivFieldRange.toLinearEquiv.finiteDimensional
    isGalois := IsGalois.of_algEquiv j.equivFieldRange }

/-- The selected finite layer is canonically equivalent to the original
finite abelian extension. -/
noncomputable def finiteAbelianExtensionEquivInMaximalAbelianExtension
    (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] :
    L ≃ₐ[K] finiteAbelianExtensionInMaximalAbelianExtension K L :=
  (finiteAbelianExtensionEmbeddingIntoMaximalAbelianExtension K L).equivFieldRange

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.RelativeAbelianization
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false
/-!
# Relative topological abelianization

For a possibly infinite Galois extension `M/F`, this file identifies the
topological abelianization of `Gal(M/F)` with the Galois group of the
intermediate field fixed by the closed commutator subgroup.
-/

open scoped IsMulCommutative

noncomputable section

universe u v

namespace ClassFieldTower.Martinet

variable (F : Type u) (M : Type v)
variable [Field F] [Field M] [Algebra F M] [IsGalois F M]

/-- Closed commutator subgroup of a relative, possibly infinite, Galois
group. -/
def relativeCommutatorClosure : ClosedSubgroup Gal(M / F) where
  toSubgroup := (commutator Gal(M / F)).topologicalClosure
  isClosed' := Subgroup.isClosed_topologicalClosure _

local instance relativeCommutatorClosure_normal :
    (relativeCommutatorClosure F M).Normal := by
  change ((commutator Gal(M / F)).topologicalClosure).Normal
  infer_instance

/-- Maximal abelian intermediate field of a relative Galois extension. -/
def relativeMaximalAbelianSubextension : IntermediateField F M :=
  IntermediateField.fixedField (relativeCommutatorClosure F M).toSubgroup

/-- The relative maximal abelian subextension is Galois. -/
theorem relativeMaximalAbelianSubextension_isGalois :
    IsGalois F (relativeMaximalAbelianSubextension F M) := by
  apply (InfiniteGalois.normal_iff_isGalois
    (relativeMaximalAbelianSubextension F M)).1
  change (IntermediateField.fixedField
    (relativeCommutatorClosure F M).toSubgroup).fixingSubgroup.Normal
  rw [InfiniteGalois.fixingSubgroup_fixedField
    (relativeCommutatorClosure F M)]
  infer_instance

local instance relativeMaximalAbelianSubextension.instIsGalois :
    IsGalois F (relativeMaximalAbelianSubextension F M) :=
  relativeMaximalAbelianSubextension_isGalois F M

/-- Algebraic quotient equivalence for relative abelianization. -/
noncomputable def relativeAbelianizationMulEquiv :
    TopologicalAbelianization Gal(M / F) ≃*
      Gal(relativeMaximalAbelianSubextension F M / F) :=
  InfiniteGalois.normalAutEquivQuotient (relativeCommutatorClosure F M)

/-- The quotient equivalence sends a class to restriction. -/
@[simp]
theorem relativeAbelianizationMulEquiv_mk (sigma : Gal(M / F)) :
    relativeAbelianizationMulEquiv F M (QuotientGroup.mk sigma) =
      AlgEquiv.restrictNormalHom (relativeMaximalAbelianSubextension F M) sigma :=
  rfl

/-- The algebraic relative-abelianization equivalence is continuous. -/
theorem relativeAbelianizationMulEquiv_continuous :
    Continuous (relativeAbelianizationMulEquiv F M) := by
  apply (QuotientGroup.isQuotientMap_mk
    (relativeCommutatorClosure F M).toSubgroup).continuous_iff.2
  refine (InfiniteGalois.restrictNormalHom_continuous
    (relativeMaximalAbelianSubextension F M)).congr ?_
  intro sigma
  exact (relativeAbelianizationMulEquiv_mk F M sigma).symm

/-- The topological abelianization is the Galois group of the maximal
relative abelian subfield. -/
noncomputable def relativeTopologicalAbelianizationEquiv :
    TopologicalAbelianization Gal(M / F) ≃ₜ*
      Gal(relativeMaximalAbelianSubextension F M / F) := by
  let h := Continuous.homeoOfEquivCompactToT2
    (relativeAbelianizationMulEquiv_continuous F M)
  exact
    { toMulEquiv := relativeAbelianizationMulEquiv F M
      continuous_toFun := h.continuous
      continuous_invFun := h.symm.continuous }

end ClassFieldTower.Martinet

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.AbsoluteGaloisAbelianization
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Compatibility names for the absolute abelianization

The field-generic construction is owned by
`AlgebraicNumberTheory.Galois.AbsoluteAbelianization`.  This module preserves
the established local names as definitional wrappers for downstream users.
-/

noncomputable section

namespace LocalClassFieldTheory

variable (K : Type) [Field K]

/-- Compatibility name for the absolute commutator closure. -/
abbrev localAbsoluteCommutatorClosure :
    ClosedSubgroup (intrinsicAbsoluteGalois K) :=
  absoluteCommutatorClosure K

/-- Compatibility instance for normality of the absolute commutator closure. -/
instance localAbsoluteCommutatorClosure_normal :
    (localAbsoluteCommutatorClosure K).Normal :=
  absoluteCommutatorClosure_normal K

/-- Compatibility name for the maximal abelian subextension. -/
abbrev localMaximalAbelianExtension :
    IntermediateField K (SeparableClosure K) :=
  maximalAbelianExtension K

/-- Compatibility instance for the Galois structure on the maximal abelian
subextension. -/
instance localMaximalAbelianExtension_isGalois :
    IsGalois K (localMaximalAbelianExtension K) :=
  maximalAbelianExtension_isGalois K

/-- Compatibility name for the underlying multiplicative equivalence. -/
noncomputable abbrev localAbsoluteAbelianizationMulEquiv :
    TopologicalAbelianization (intrinsicAbsoluteGalois K) ≃*
      Gal(localMaximalAbelianExtension K / K) :=
  absoluteAbelianizationMulEquivMaximalAbelianGalois K

/-- The compatibility equivalence sends a quotient class to restriction. -/
@[simp]
theorem localAbsoluteAbelianizationMulEquiv_mk
    (sigma : intrinsicAbsoluteGalois K) :
    localAbsoluteAbelianizationMulEquiv K (QuotientGroup.mk sigma) =
      AlgEquiv.restrictNormalHom (localMaximalAbelianExtension K) sigma :=
  absoluteAbelianizationMulEquivMaximalAbelianGalois_mk K sigma

/-- Compatibility form of continuity of the multiplicative equivalence. -/
theorem localAbsoluteAbelianizationMulEquiv_continuous :
    Continuous (localAbsoluteAbelianizationMulEquiv K) :=
  absoluteAbelianizationMulEquivMaximalAbelianGalois_continuous K

/-- Compatibility name for the canonical topological equivalence. -/
noncomputable abbrev localAbsoluteAbelianizationEquiv :
    TopologicalAbelianization (intrinsicAbsoluteGalois K) ≃ₜ*
      Gal(localMaximalAbelianExtension K / K) :=
  absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K

/-- Compatibility instance for total disconnectedness. -/
instance localAbsoluteTopologicalAbelianization_totallyDisconnectedSpace :
    TotallyDisconnectedSpace
      (TopologicalAbelianization (intrinsicAbsoluteGalois K)) :=
  absoluteTopologicalAbelianization_totallyDisconnectedSpace K

/-- Compatibility instance for the abelian Galois structure. -/
instance localMaximalAbelianExtension_isAbelianGalois :
    IsAbelianGalois K (localMaximalAbelianExtension K) :=
  maximalAbelianExtension_isAbelianGalois K

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.AbsoluteFiniteQuotients
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Finite quotients of the absolute abelianized Galois group

Every open normal subgroup of the profinite topological abelianization of
the absolute Galois group determines a finite abelian subextension of the
fixed separable closure.  The corresponding finite quotient is canonically
identified, as a topological group, with the actual Galois group of that
subextension.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory

variable (K : Type) [Field K]

/-- The absolute topological abelianization, regarded as a stable profinite
group. -/
noncomputable def localAbsoluteAbelianProfinite : ProfiniteGrp :=
  ProfiniteGrp.of
    (TopologicalAbelianization (intrinsicAbsoluteGalois K))

local instance localAbsoluteAbelianProfiniteCommGroup :
    CommGroup (localAbsoluteAbelianProfinite K) := by
  change CommGroup (TopologicalAbelianization (intrinsicAbsoluteGalois K))
  infer_instance

/-- The quotient map from the absolute Galois group to its topological
abelianization. -/
def localAbsoluteAbelianizationQuotientMap :
    intrinsicAbsoluteGalois K →*
      localAbsoluteAbelianProfinite K :=
  QuotientGroup.mk'
    (commutator (intrinsicAbsoluteGalois K)).topologicalClosure

/-- The open normal preimage in the absolute Galois group of an open normal
subgroup of its topological abelianization. -/
def absoluteFiniteQuotientPreimage
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    OpenNormalSubgroup (intrinsicAbsoluteGalois K) where
  toSubgroup := N.toSubgroup.comap
    (localAbsoluteAbelianizationQuotientMap K)
  isOpen' := N.isOpen'.preimage QuotientGroup.continuous_mk
  isNormal' := by infer_instance

/-- The same preimage, packaged as a closed subgroup for infinite Galois
correspondence. -/
def absoluteFiniteQuotientClosedPreimage
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    ClosedSubgroup (intrinsicAbsoluteGalois K) where
  toSubgroup := (absoluteFiniteQuotientPreimage K N).toSubgroup
  isClosed' := Subgroup.isClosed_of_isOpen _
    (absoluteFiniteQuotientPreimage K N).isOpen'

/-- The closed preimage of an open normal subgroup in the abelianization is normal. -/
instance absoluteFiniteQuotientClosedPreimage_normal
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    (absoluteFiniteQuotientClosedPreimage K N).Normal := by
  change (absoluteFiniteQuotientPreimage K N).toSubgroup.Normal
  infer_instance

/-- The finite subextension cut out by an open normal subgroup of the
absolute topological abelianization. -/
def absoluteFiniteQuotientField
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField
    (absoluteFiniteQuotientPreimage K N).toSubgroup

/-- The fixed field attached to an open finite abelian quotient is Galois over `K`. -/
instance absoluteFiniteQuotientField_isGalois
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    IsGalois K (absoluteFiniteQuotientField K N) := by
  apply (InfiniteGalois.normal_iff_isGalois
    (absoluteFiniteQuotientField K N)).1
  change
    (IntermediateField.fixedField
      (absoluteFiniteQuotientClosedPreimage K N).toSubgroup).fixingSubgroup.Normal
  rw [InfiniteGalois.fixingSubgroup_fixedField
    (absoluteFiniteQuotientClosedPreimage K N)]
  infer_instance

/-- The fixed field attached to an open finite quotient is finite-dimensional over `K`. -/
instance absoluteFiniteQuotientField_finiteDimensional
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    FiniteDimensional K (absoluteFiniteQuotientField K N) := by
  apply (InfiniteGalois.isOpen_iff_finite
    (absoluteFiniteQuotientField K N)).1
  change IsOpen
    ((IntermediateField.fixedField
      (absoluteFiniteQuotientClosedPreimage K N).toSubgroup).fixingSubgroup :
      Set (intrinsicAbsoluteGalois K))
  rw [InfiniteGalois.fixingSubgroup_fixedField
    (absoluteFiniteQuotientClosedPreimage K N)]
  exact (absoluteFiniteQuotientPreimage K N).isOpen'

/-- The topological commutator closure is contained in every pulled-back
open normal subgroup. -/
theorem localAbsoluteCommutatorClosure_le_finiteQuotientPreimage
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    (commutator (intrinsicAbsoluteGalois K)).topologicalClosure ≤
      (absoluteFiniteQuotientPreimage K N).toSubgroup := by
  intro σ hσ
  change localAbsoluteAbelianizationQuotientMap K σ ∈ N
  have hmk : localAbsoluteAbelianizationQuotientMap K σ = 1 :=
    (QuotientGroup.eq_one_iff σ).2 hσ
  rw [hmk]
  exact N.one_mem

/-- Pullback followed by image under the abelianization quotient recovers
the original open normal subgroup. -/
theorem finiteQuotientPreimage_map_eq
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    (absoluteFiniteQuotientPreimage K N).toSubgroup.map
        (localAbsoluteAbelianizationQuotientMap K) =
      N.toSubgroup := by
  change
    (N.toSubgroup.comap (localAbsoluteAbelianizationQuotientMap K)).map
        (localAbsoluteAbelianizationQuotientMap K) = N.toSubgroup
  exact Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective
      (commutator (intrinsicAbsoluteGalois K)).topologicalClosure)
    N.toSubgroup

/-- Mapping the quotient preimage into the abelianization produces a normal subgroup. -/
instance absoluteFiniteQuotientPreimageMap_normal
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    ((absoluteFiniteQuotientPreimage K N).toSubgroup.map
      (localAbsoluteAbelianizationQuotientMap K)).Normal := by
  rw [finiteQuotientPreimage_map_eq K N]
  exact N.isNormal'

/-- The algebraic finite quotient identification, obtained from the third
isomorphism theorem and infinite Galois correspondence. -/
noncomputable def absoluteFiniteQuotientMulEquiv
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    localAbsoluteAbelianProfinite K ⧸ N.toSubgroup ≃*
      Gal(absoluteFiniteQuotientField K N / K) :=
  (QuotientGroup.quotientMulEquivOfEq
      (finiteQuotientPreimage_map_eq K N).symm).trans
    ((QuotientGroup.quotientQuotientEquivQuotient
      (commutator (intrinsicAbsoluteGalois K)).topologicalClosure
      (absoluteFiniteQuotientPreimage K N).toSubgroup
      (localAbsoluteCommutatorClosure_le_finiteQuotientPreimage K N)).trans
        (InfiniteGalois.normalAutEquivQuotient
          (absoluteFiniteQuotientClosedPreimage K N)))

/-- The canonical topological finite quotient identification. -/
noncomputable def absoluteFiniteQuotientEquiv
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    localAbsoluteAbelianProfinite K ⧸ N.toSubgroup ≃ₜ*
      Gal(absoluteFiniteQuotientField K N / K) := by
  letI : DiscreteTopology
      (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology N.isOpen'
  exact
    { absoluteFiniteQuotientMulEquiv K N with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- On representatives, the finite quotient identification is literal
restriction to the corresponding fixed field. -/
@[simp]
theorem absoluteFiniteQuotientEquiv_mk_mk
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K))
    (σ : intrinsicAbsoluteGalois K) :
    absoluteFiniteQuotientEquiv K N
        (QuotientGroup.mk
          (QuotientGroup.mk σ : localAbsoluteAbelianProfinite K)) =
      AlgEquiv.restrictNormalHom (absoluteFiniteQuotientField K N) σ := by
  let q := QuotientGroup.quotientQuotientEquivQuotient
    (commutator (intrinsicAbsoluteGalois K)).topologicalClosure
    (absoluteFiniteQuotientPreimage K N).toSubgroup
    (localAbsoluteCommutatorClosure_le_finiteQuotientPreimage K N)
  let e := InfiniteGalois.normalAutEquivQuotient
    (absoluteFiniteQuotientClosedPreimage K N)
  have hcast := QuotientGroup.quotientMulEquivOfEq_mk
    (finiteQuotientPreimage_map_eq K N).symm
    (QuotientGroup.mk σ : localAbsoluteAbelianProfinite K)
  have hquot := QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk
    (commutator (intrinsicAbsoluteGalois K)).topologicalClosure
    (absoluteFiniteQuotientPreimage K N).toSubgroup
    (localAbsoluteCommutatorClosure_le_finiteQuotientPreimage K N) σ
  have hrestrict := InfiniteGalois.normalAutEquivQuotient_apply
    (absoluteFiniteQuotientClosedPreimage K N) σ
  exact (congrArg (fun z => e (q z)) hcast).trans
    ((congrArg e hquot).trans hrestrict)

/-- The fixed field attached to a finite quotient of the abelianization is abelian Galois. -/
instance absoluteFiniteQuotientField_isAbelianGalois
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    IsAbelianGalois K (absoluteFiniteQuotientField K N) := by
  let : N.toSubgroup.Normal := N.isNormal'
  have hquotient_comm
      (x y : localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :
      x * y = y * x := by
    refine QuotientGroup.induction_on x ?_
    intro a
    refine QuotientGroup.induction_on y ?_
    intro b
    change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
    have hab : a * b = b * a := mul_comm _ _
    exact congrArg QuotientGroup.mk hab
  refine { is_comm.comm := fun σ τ => ?_ }
  ·
    exact (absoluteFiniteQuotientEquiv K N).symm.injective (by
      simp only [map_mul]
      exact hquotient_comm
        ((absoluteFiniteQuotientEquiv K N).symm σ)
        ((absoluteFiniteQuotientEquiv K N).symm τ))

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.AbsoluteFiniteQuotientTransitions
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Transition maps between absolute finite quotients

The canonical finite quotient identifications commute with quotient
transition on the profinite side and restriction on the Galois side.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory
open RamificationTheory

variable {K : Type} [Field K]

/-- Pullback of open normal subgroups is monotone. -/
theorem absoluteFiniteQuotientPreimage_mono
    {N M : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)}
    (hNM : N ≤ M) :
    absoluteFiniteQuotientPreimage K N ≤
      absoluteFiniteQuotientPreimage K M := by
  intro σ hσ
  exact hNM hσ

/-- Inclusion of open normal subgroups reverses the corresponding fixed
fields. -/
theorem absoluteFiniteQuotientField_antitone
    {N M : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)}
    (hNM : N ≤ M) :
    absoluteFiniteQuotientField K M ≤
      absoluteFiniteQuotientField K N := by
  intro x hx
  change x ∈ IntermediateField.fixedField
    (absoluteFiniteQuotientPreimage K M).toSubgroup at hx
  change x ∈ IntermediateField.fixedField
    (absoluteFiniteQuotientPreimage K N).toSubgroup
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro σ hσ
  exact hx σ (absoluteFiniteQuotientPreimage_mono hNM hσ)

/-- The canonical transition map between two finite quotients. -/
noncomputable def absoluteFiniteQuotientTransition
    {N M : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)}
    (hNM : N ≤ M) :
    localAbsoluteAbelianProfinite K ⧸ N.toSubgroup →ₜ*
      localAbsoluteAbelianProfinite K ⧸ M.toSubgroup := by
  letI : DiscreteTopology
      (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology N.isOpen'
  let f : localAbsoluteAbelianProfinite K ⧸ N.toSubgroup →*
      localAbsoluteAbelianProfinite K ⧸ M.toSubgroup :=
    QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id _)
      (fun x hx => hNM hx)
  exact
    { f with
      continuous_toFun := continuous_of_discreteTopology }

/-- States the theorem `absoluteFiniteQuotientTransition_mk`. -/
@[simp]
theorem absoluteFiniteQuotientTransition_mk
    {N M : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)}
    (hNM : N ≤ M) (x : localAbsoluteAbelianProfinite K) :
    absoluteFiniteQuotientTransition hNM (QuotientGroup.mk x) =
      QuotientGroup.mk x := by
  rfl

/-- Under the finite quotient identifications, quotient transition is
exactly restriction of automorphisms to the smaller fixed field. -/
theorem absoluteFiniteQuotientEquiv_transition
    {N M : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)}
    (hNM : N ≤ M) :
    (intermediateFieldRestrictContinuous K
      (absoluteFiniteQuotientField K M)
      (absoluteFiniteQuotientField K N)
      (absoluteFiniteQuotientField_antitone hNM)).comp
        (ContinuousMonoidHom.toContinuousMonoidHom
          (absoluteFiniteQuotientEquiv K N)) =
      (ContinuousMonoidHom.toContinuousMonoidHom
        (absoluteFiniteQuotientEquiv K M)).comp
          (absoluteFiniteQuotientTransition hNM) := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup x
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective
    (commutator (intrinsicAbsoluteGalois K)).topologicalClosure p
  change intermediateFieldRestrictNormalHom
      (absoluteFiniteQuotientField K M)
      (absoluteFiniteQuotientField K N)
      (absoluteFiniteQuotientField_antitone hNM)
      (absoluteFiniteQuotientEquiv K N
        (QuotientGroup.mk
          (QuotientGroup.mk σ : localAbsoluteAbelianProfinite K))) =
    absoluteFiniteQuotientEquiv K M
      (absoluteFiniteQuotientTransition hNM
        (QuotientGroup.mk
          (QuotientGroup.mk σ : localAbsoluteAbelianProfinite K)))
  let r := intermediateFieldRestrictNormalHom
    (absoluteFiniteQuotientField K M)
    (absoluteFiniteQuotientField K N)
    (absoluteFiniteQuotientField_antitone hNM)
  have hrestrict :
      r (AlgEquiv.restrictNormalHom (absoluteFiniteQuotientField K N) σ) =
        AlgEquiv.restrictNormalHom (absoluteFiniteQuotientField K M) σ := by
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    exact (intermediateFieldRestrictNormalHom_apply_val
        (absoluteFiniteQuotientField K M)
        (absoluteFiniteQuotientField K N)
        (absoluteFiniteQuotientField_antitone hNM)
        (AlgEquiv.restrictNormalHom
          (absoluteFiniteQuotientField K N) σ) y).trans
      ((AlgEquiv.restrictNormal_commutes σ
        (absoluteFiniteQuotientField K N)
        (IntermediateField.inclusion
          (absoluteFiniteQuotientField_antitone hNM) y)).trans
        (AlgEquiv.restrictNormal_commutes σ
          (absoluteFiniteQuotientField K M) y).symm)
  have hright := (congrArg (absoluteFiniteQuotientEquiv K M)
      (absoluteFiniteQuotientTransition_mk hNM
        (QuotientGroup.mk σ : localAbsoluteAbelianProfinite K))).trans
    (absoluteFiniteQuotientEquiv_mk_mk K M σ)
  exact (congrArg r (absoluteFiniteQuotientEquiv_mk_mk K N σ)).trans
    (hrestrict.trans hright.symm)

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.AbsoluteArtin
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The absolute local Artin map from compatible finite quotients

Finite local reciprocity supplies a surjective Artin map at every open
finite quotient of the absolute topological abelianization.  This module
assembles those maps into the absolute Artin map and records its finite-stage
compatibility.
-/

noncomputable section

open CategoryTheory

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The finite Artin coordinate at an open normal subgroup of the absolute
topological abelianization. -/
noncomputable def absoluteFiniteArtinMap
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    Kˣ →ₜ* (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :=
  (ContinuousMonoidHom.toContinuousMonoidHom
      (absoluteFiniteQuotientEquiv K N).symm).comp
    (abelianLocalArtinMap K (absoluteFiniteQuotientField K N))

/-- Every finite coordinate of the absolute Artin map is onto. -/
theorem absoluteFiniteArtinMap_surjective
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    Function.Surjective (absoluteFiniteArtinMap K N) :=
  (absoluteFiniteQuotientEquiv K N).symm.surjective.comp
    (abelianLocalArtinMap_surjective K
      (absoluteFiniteQuotientField K N))

/-- The kernel of a finite absolute Artin coordinate is the ordinary norm
subgroup of its corresponding finite abelian fixed field. -/
theorem absoluteFiniteArtinMap_ker
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) :
    (absoluteFiniteArtinMap K N).toMonoidHom.ker =
      localNormSubgroup K (absoluteFiniteQuotientField K N) := by
  rw [← abelianLocalArtinMap_ker K (absoluteFiniteQuotientField K N)]
  ext a
  simp only [MonoidHom.mem_ker, absoluteFiniteArtinMap]
  constructor
  · intro ha
    apply (absoluteFiniteQuotientEquiv K N).symm.injective
    simpa using ha
  · intro ha
    simpa using congrArg (absoluteFiniteQuotientEquiv K N).symm ha

/-- Finite absolute Artin coordinates commute with quotient transition. -/
theorem absoluteFiniteArtinMap_transition
    {N M : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)}
    (hNM : N ≤ M) :
    (absoluteFiniteQuotientTransition hNM).comp
        (absoluteFiniteArtinMap K N) =
      absoluteFiniteArtinMap K M := by
  apply ContinuousMonoidHom.ext
  intro a
  apply (absoluteFiniteQuotientEquiv K M).injective
  change
    absoluteFiniteQuotientEquiv K M
        (absoluteFiniteQuotientTransition hNM
          ((absoluteFiniteQuotientEquiv K N).symm
            (abelianLocalArtinMap K
              (absoluteFiniteQuotientField K N) a))) =
      absoluteFiniteQuotientEquiv K M
        ((absoluteFiniteQuotientEquiv K M).symm
          (abelianLocalArtinMap K
            (absoluteFiniteQuotientField K M) a))
  calc
    _ = intermediateFieldRestrictContinuous K
          (absoluteFiniteQuotientField K M)
          (absoluteFiniteQuotientField K N)
          (absoluteFiniteQuotientField_antitone hNM)
          (absoluteFiniteQuotientEquiv K N
            ((absoluteFiniteQuotientEquiv K N).symm
              (abelianLocalArtinMap K
                (absoluteFiniteQuotientField K N) a))) := by
        exact (DFunLike.congr_fun
          (absoluteFiniteQuotientEquiv_transition (K := K) hNM)
          ((absoluteFiniteQuotientEquiv K N).symm
            (abelianLocalArtinMap K
              (absoluteFiniteQuotientField K N) a))).symm
    _ = intermediateFieldRestrictContinuous K
          (absoluteFiniteQuotientField K M)
          (absoluteFiniteQuotientField K N)
          (absoluteFiniteQuotientField_antitone hNM)
          (abelianLocalArtinMap K
            (absoluteFiniteQuotientField K N) a) := by
        rw [(absoluteFiniteQuotientEquiv K N).apply_symm_apply]
    _ = abelianLocalArtinMap K
          (absoluteFiniteQuotientField K M) a :=
        DFunLike.congr_fun
          (abelianLocalArtinMap_restrict K
            (absoluteFiniteQuotientField K M)
            (absoluteFiniteQuotientField K N)
            (absoluteFiniteQuotientField_antitone hNM)) a
    _ = _ := by
        rw [(absoluteFiniteQuotientEquiv K M).apply_symm_apply]

/-- The compatible cone of finite Artin coordinates, valued in the inverse
limit of all open finite quotients of the absolute abelianized Galois group. -/
noncomputable def absoluteFiniteArtinLimit : ProfiniteGrp :=
  ProfiniteGrp.limit
    ((localAbsoluteAbelianProfinite K).toFiniteQuotientFunctor ⋙
      forget₂ FiniteGrp ProfiniteGrp)

/-- The topological abelianization of the absolute Galois group is
canonically the inverse limit of all of its finite quotients. -/
noncomputable def absoluteGaloisAbelianizationLimitEquiv :
    localAbsoluteAbelianProfinite K ≃ₜ*
      absoluteFiniteArtinLimit K :=
  ProfiniteGrp.continuousMulEquivLimittoFiniteQuotientFunctor
    (localAbsoluteAbelianProfinite K)

/-- Defines `absoluteFiniteArtinLimitMap`. -/
noncomputable def absoluteFiniteArtinLimitMap :
    Kˣ →ₜ* (absoluteFiniteArtinLimit K : Type) where
  toFun a :=
    ⟨fun N => absoluteFiniteArtinMap K N a, by
      intro N M i
      change
        absoluteFiniteQuotientTransition (K := K)
            (CategoryTheory.leOfHom i)
            (absoluteFiniteArtinMap K N a) =
          absoluteFiniteArtinMap K M a
      exact DFunLike.congr_fun
        (absoluteFiniteArtinMap_transition K
          (CategoryTheory.leOfHom i)) a⟩
  map_one' := by
    apply Subtype.ext
    funext N
    exact (absoluteFiniteArtinMap K N).map_one
  map_mul' x y := by
    apply Subtype.ext
    funext N
    exact (absoluteFiniteArtinMap K N).map_mul x y
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro N
    let : DiscreteTopology
        (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :=
      QuotientGroup.discreteTopology N.isOpen'
    let q :
        (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) →ₜ*
          (((localAbsoluteAbelianProfinite K).toFiniteQuotientFunctor ⋙
            forget₂ FiniteGrp ProfiniteGrp).obj N : Type) :=
      { toFun := id
        map_one' := rfl
        map_mul' := by intro x y; rfl
        continuous_toFun := continuous_of_discreteTopology }
    exact q.continuous_toFun.comp
      (absoluteFiniteArtinMap K N).continuous_toFun

/-- States the theorem `absoluteFiniteArtinLimitMap_apply`. -/
@[simp]
theorem absoluteFiniteArtinLimitMap_apply
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) (a : Kˣ) :
    (absoluteFiniteArtinLimitMap K a).1 N =
      absoluteFiniteArtinMap K N a :=
  rfl

/-- Surjectivity at every finite Artin coordinate makes the assembled cone
dense in the inverse limit. -/
theorem absoluteFiniteArtinLimitMap_denseRange :
    DenseRange (absoluteFiniteArtinLimitMap K) := by
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨⟨spc, hspc⟩, uDefaultSpec⟩
  rw [← hsv] at uDefaultSpec
  rcases (isOpen_pi_iff.mp hsO) _ uDefaultSpec with ⟨J, fJ, hJ1, hJ2⟩
  let M := iInf (fun (j : J) => j.1.1.1)
  have hM : M.Normal :=
    Subgroup.normal_iInf_normal fun j => j.1.isNormal'
  have hMOpen :
      IsOpen (M : Set (localAbsoluteAbelianProfinite K)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => i.1.1.isOpen'
  let m : OpenNormalSubgroup (localAbsoluteAbelianProfinite K) :=
    { M with isOpen' := hMOpen }
  rcases absoluteFiniteArtinMap_surjective K m (spc m) with
    ⟨origin, horigin⟩
  use absoluteFiniteArtinLimitMap K origin
  refine ⟨?_, origin, rfl⟩
  rw [← hsv]
  apply hJ2
  intro a a_in_J
  let M_to_Na : m ⟶ a :=
    (iInf_le (fun (j : J) => j.1.1.1) ⟨a, a_in_J⟩).hom
  rw [← (absoluteFiniteArtinLimitMap K origin).property M_to_Na]
  change
    ((localAbsoluteAbelianProfinite K).toFiniteQuotientFunctor ⋙
      forget₂ FiniteGrp ProfiniteGrp).map M_to_Na
        (absoluteFiniteArtinMap K m origin) ∈ _
  rw [horigin]
  exact Set.mem_of_eq_of_mem (hspc M_to_Na) (hJ1 a a_in_J).2

/-- The absolute local Artin map into the topological abelianization of the
absolute Galois group of the fixed separable closure. -/
noncomputable def separableAbsoluteLocalArtinMap :
    Kˣ →ₜ* localAbsoluteAbelianProfinite K :=
  ((absoluteGaloisAbelianizationLimitEquiv K).symm :
      _ →ₜ* localAbsoluteAbelianProfinite K).comp
    (absoluteFiniteArtinLimitMap K)

/-- Projection of the absolute local Artin map to an open finite quotient is
the corresponding finite local Artin coordinate. -/
@[simp]
theorem separableAbsoluteLocalArtinMap_finiteProjection
    (N : OpenNormalSubgroup (localAbsoluteAbelianProfinite K)) (a : Kˣ) :
    QuotientGroup.mk' N.toSubgroup
        (separableAbsoluteLocalArtinMap K a) =
      absoluteFiniteArtinMap K N a := by
  let e := absoluteGaloisAbelianizationLimitEquiv K
  let y := absoluteFiniteArtinLimitMap K a
  have h := congrArg (fun z => z.1 N) (e.apply_symm_apply y)
  change
    QuotientGroup.mk' N.toSubgroup (e.symm y) =
      absoluteFiniteArtinMap K N a at h
  simpa [separableAbsoluteLocalArtinMap, e, y] using h

/-- The absolute local Artin map has dense image. -/
theorem separableAbsoluteLocalArtinMap_denseRange :
    DenseRange (separableAbsoluteLocalArtinMap K) := by
  let e := absoluteGaloisAbelianizationLimitEquiv K
  change DenseRange
    (fun a => e.symm (absoluteFiniteArtinLimitMap K a))
  exact e.symm.surjective.denseRange.comp
    (absoluteFiniteArtinLimitMap_denseRange K) e.symm.continuous

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Infinite.FiniteReciprocityDiagram
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite reciprocity as an isomorphism of diagrams

The open normal subgroups of the absolute abelianized Galois group index
three covariant finite diagrams: its finite quotients, the corresponding
finite abelian Galois groups, and the corresponding norm quotients.  This
file packages the canonical finite-stage identifications as natural
isomorphisms.
-/

noncomputable section

open CategoryTheory

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
 abbrev AbsoluteFiniteIndex :=
  OpenNormalSubgroup (localAbsoluteAbelianProfinite K)

noncomputable local instance finiteDiagramNormQuotientTopologicalSpace
    (E L : Type) [Field E] [Field L] [Algebra E L]
    [TopologicalSpace E] :
    TopologicalSpace (NormQuotient E L) := by
  change TopologicalSpace (Eˣ ⧸ localNormSubgroup E L)
  infer_instance

local instance finiteDiagramNormQuotientIsTopologicalGroup
    (L : Type) [Field L] [Algebra K L] :
    IsTopologicalGroup (NormQuotient K L) := by
  change IsTopologicalGroup (Kˣ ⧸ localNormSubgroup K L)
  infer_instance

/-- The finite quotients of the absolute abelianized Galois group, carrying
their quotient topologies and the canonical quotient transition maps. -/
noncomputable def absoluteFiniteQuotientDiagram :
    AbsoluteFiniteIndex K ⥤ ProfiniteGrp where
  obj N := ProfiniteGrp.of
    (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup)
  map f := ProfiniteGrp.ofHom <|
    absoluteFiniteQuotientTransition (leOfHom f)
  map_id N := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro x
    rfl
  map_comp {X Y Z} f g := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro x
    rfl
/-- The finite abelian Galois groups cut out by open normal subgroups of the
absolute abelianized Galois group, with restriction as transition map. -/
noncomputable def finiteAbelianGaloisDiagram :
    AbsoluteFiniteIndex K ⥤ ProfiniteGrp where
  obj N := ProfiniteGrp.of
    (Gal(absoluteFiniteQuotientField K N / K))
  map {N M} f := ProfiniteGrp.ofHom <|
    intermediateFieldRestrictContinuous K
      (absoluteFiniteQuotientField K M)
      (absoluteFiniteQuotientField K N)
      (absoluteFiniteQuotientField_antitone (leOfHom f))
  map_id N := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro sigma
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact intermediateFieldRestrictNormalHom_apply_val
      (absoluteFiniteQuotientField K N)
      (absoluteFiniteQuotientField K N) le_rfl sigma x
  map_comp {N M L} f g := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro sigma
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change
      (absoluteFiniteQuotientField K L).val
        (intermediateFieldRestrictNormalHom
          (absoluteFiniteQuotientField K L)
          (absoluteFiniteQuotientField K N) _ sigma x) =
      (absoluteFiniteQuotientField K L).val
        (intermediateFieldRestrictNormalHom
          (absoluteFiniteQuotientField K L)
          (absoluteFiniteQuotientField K M) _
          (intermediateFieldRestrictNormalHom
            (absoluteFiniteQuotientField K M)
            (absoluteFiniteQuotientField K N) _ sigma) x)
    rw [intermediateFieldRestrictNormalHom_apply_val]
    rw [intermediateFieldRestrictNormalHom_apply_val]
    rw [intermediateFieldRestrictNormalHom_apply_val]
    apply congrArg (fun y : absoluteFiniteQuotientField K N =>
      (absoluteFiniteQuotientField K N).val (sigma y))
    apply Subtype.ext
    rfl

/-- At every finite stage, the quotient of the absolute abelianized Galois
group is canonically the Galois group of its fixed field; these
identifications commute with all transition maps. -/
noncomputable def absoluteFiniteQuotientNaturalIso :
    absoluteFiniteQuotientDiagram K ≅ finiteAbelianGaloisDiagram K :=
  NatIso.ofComponents
    (fun N => ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso
      (absoluteFiniteQuotientEquiv K N))
    (fun {N M} f => by
      apply ProfiniteGrp.hom_ext
      apply ContinuousMonoidHom.ext
      intro x
      exact DFunLike.congr_fun
        (absoluteFiniteQuotientEquiv_transition
          (K := K) (leOfHom f)).symm x)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Inclusion of open normal subgroups gives the corresponding inclusion of
finite norm subgroups. -/
theorem absoluteFiniteNormSubgroup_mono
    {N M : AbsoluteFiniteIndex K} (hNM : N ≤ M) :
    localNormSubgroup K (absoluteFiniteQuotientField K N) ≤
      localNormSubgroup K (absoluteFiniteQuotientField K M) := by
  let E := absoluteFiniteQuotientField K M
  let F := absoluteFiniteQuotientField K N
  let hEF : E ≤ F :=
    absoluteFiniteQuotientField_antitone (K := K) hNM
  let EAlgebra : Algebra E F :=
    RingHom.toAlgebra (IntermediateField.inclusion hEF).toRingHom
  let : SMul E F :=
    @Algebra.toSMul _ _ _ _ EAlgebra
  let : Module E F :=
    @Algebra.toModule _ _ _ _ EAlgebra
  let : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional E F := FiniteDimensional.right K E F
  change localNormSubgroup K F ≤ localNormSubgroup K E
  exact LocalFieldTheory.normSubgroup_le_of_tower K E F

/-- The first isomorphism theorem for a finite coordinate of the absolute
Artin map, with its kernel identified with the corresponding norm subgroup. -/
noncomputable def absoluteFiniteArtinQuotientEquiv
    (N : AbsoluteFiniteIndex K) :
    NormQuotient K (absoluteFiniteQuotientField K N) ≃ₜ*
      (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) := by
  letI : DiscreteTopology
      (NormQuotient K (absoluteFiniteQuotientField K N)) :=
    normQuotient_discrete K (absoluteFiniteQuotientField K N)
  letI : DiscreteTopology
      (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology N.isOpen'
  let e : NormQuotient K (absoluteFiniteQuotientField K N) ≃*
      (localAbsoluteAbelianProfinite K ⧸ N.toSubgroup) :=
    normQuotientEquivOfSurjective
      (absoluteFiniteArtinMap K N).toMonoidHom
      (absoluteFiniteArtinMap_surjective K N)
      (absoluteFiniteArtinMap_ker K N)
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- States the theorem `absoluteFiniteArtinQuotientEquiv_mk`. -/
@[simp]
theorem absoluteFiniteArtinQuotientEquiv_mk
    (N : AbsoluteFiniteIndex K) (a : Kˣ) :
    absoluteFiniteArtinQuotientEquiv K N
        (normClass K
          (absoluteFiniteQuotientField K N) a) =
      absoluteFiniteArtinMap K N a := by
  exact normQuotientEquivOfSurjective_normClass
    (absoluteFiniteArtinMap K N).toMonoidHom
    (absoluteFiniteArtinMap_surjective K N)
    (absoluteFiniteArtinMap_ker K N) a

/-- The transition map on norm quotients induced by a tower of fixed fields. -/
noncomputable def normQuotientTransition
    {N M : AbsoluteFiniteIndex K} (hNM : N ≤ M) :
    NormQuotient K (absoluteFiniteQuotientField K N) →ₜ*
      NormQuotient K (absoluteFiniteQuotientField K M) := by
  letI : DiscreteTopology
      (NormQuotient K (absoluteFiniteQuotientField K N)) :=
    normQuotient_discrete K (absoluteFiniteQuotientField K N)
  let f : NormQuotient K (absoluteFiniteQuotientField K N) →*
      NormQuotient K (absoluteFiniteQuotientField K M) :=
    normQuotientMapOfLE K
      (absoluteFiniteQuotientField K N)
      (absoluteFiniteQuotientField K M)
      (absoluteFiniteNormSubgroup_mono K hNM)
  exact
    { f with
      continuous_toFun := continuous_of_discreteTopology }

/-- States the theorem `normQuotientTransition_mk`. -/
@[simp]
theorem normQuotientTransition_mk
    {N M : AbsoluteFiniteIndex K} (hNM : N ≤ M) (a : Kˣ) :
    normQuotientTransition K hNM
        (normClass K
          (absoluteFiniteQuotientField K N) a) =
      normClass K
        (absoluteFiniteQuotientField K M) a := by
  exact normQuotientMapOfLE_normClass K
    (absoluteFiniteQuotientField K N)
    (absoluteFiniteQuotientField K M)
    (absoluteFiniteNormSubgroup_mono K hNM) a

/-- The finite norm quotients indexed by open normal subgroups, with the
canonical quotient maps induced by inclusions of norm subgroups. -/
noncomputable def normQuotientDiagram :
    AbsoluteFiniteIndex K ⥤ ProfiniteGrp where
  obj N := ProfiniteGrp.ofContinuousMulEquiv
    (G := (absoluteFiniteQuotientDiagram K).obj N)
    (absoluteFiniteArtinQuotientEquiv K N).symm
  map f := ConcreteCategory.ofHom (C := ProfiniteGrp)
    (normQuotientTransition K (leOfHom f))
  map_id N := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro x
    change normQuotientTransition K (leOfHom (𝟙 N)) x = x
    refine NormQuotient.inductionOn
      (K := K) (L := absoluteFiniteQuotientField K N)
      (motive := fun q =>
        normQuotientTransition K (leOfHom (𝟙 N)) q = q) x ?_
    intro a
    exact normQuotientTransition_mk K (leOfHom (𝟙 N)) a
  map_comp f g := by
    apply ProfiniteGrp.hom_ext
    apply ContinuousMonoidHom.ext
    intro x
    refine NormQuotient.inductionOn
      (K := K)
      (motive := fun q =>
        normQuotientTransition K (leOfHom (f ≫ g)) q =
          normQuotientTransition K (leOfHom g)
            (normQuotientTransition K (leOfHom f) q)) x ?_
    intro a
    rw [normQuotientTransition_mk, normQuotientTransition_mk,
      normQuotientTransition_mk]

/-- The finite Artin first-isomorphism identifications form a natural
isomorphism from norm quotients to finite absolute Galois quotients. -/
noncomputable def finiteArtinQuotientNaturalIso :
    normQuotientDiagram K ≅ absoluteFiniteQuotientDiagram K :=
  NatIso.ofComponents
    (fun N => by
      let e :
          ((normQuotientDiagram K).obj N : Type) ≃ₜ*
            ((absoluteFiniteQuotientDiagram K).obj N : Type) :=
        { (absoluteFiniteArtinQuotientEquiv K N) with
          continuous_toFun := by
            change Continuous (absoluteFiniteArtinQuotientEquiv K N)
            exact (absoluteFiniteArtinQuotientEquiv K N).continuous
          continuous_invFun := by
            change Continuous (absoluteFiniteArtinQuotientEquiv K N).symm
            exact (absoluteFiniteArtinQuotientEquiv K N).symm.continuous }
      exact ProfiniteGrp.ContinuousMulEquiv.toProfiniteGrpIso e)
    (fun {N M} f => by
      apply ProfiniteGrp.hom_ext
      apply ContinuousMonoidHom.ext
      intro x
      refine QuotientGroup.induction_on x ?_
      intro a
      simp only
      change absoluteFiniteArtinQuotientEquiv K M
          (normQuotientTransition K (leOfHom f)
            (normClass K
              (absoluteFiniteQuotientField K N) a)) =
        absoluteFiniteQuotientTransition (leOfHom f)
          (absoluteFiniteArtinQuotientEquiv K N
            (normClass K
              (absoluteFiniteQuotientField K N) a))
      rw [normQuotientTransition_mk]
      rw [absoluteFiniteArtinQuotientEquiv_mk]
      rw [absoluteFiniteArtinQuotientEquiv_mk]
      exact DFunLike.congr_fun
        (absoluteFiniteArtinMap_transition
          (K := K) (leOfHom f)).symm a)

/-- Finite local reciprocity, simultaneously at every open finite quotient:
norm quotients are naturally isomorphic to the corresponding finite abelian
Galois groups. -/
noncomputable def finiteReciprocityNaturalIso :
    normQuotientDiagram K ≅ finiteAbelianGaloisDiagram K :=
  (finiteArtinQuotientNaturalIso K).trans
    (absoluteFiniteQuotientNaturalIso K)


end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.NormalFieldRange
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ranges of embeddings of normal extensions

This file records the intrinsic image of a normal field extension inside an
ambient field: every embedding over the base has the same intermediate-field
range.
-/

namespace AlgHom

/-- Two embeddings of a normal extension into a common ambient field have the
same intermediate-field range. -/
theorem fieldRange_eq_of_normal
    {F L Ω : Type*} [Field F] [Field L] [Field Ω]
    [Algebra F L] [Algebra F Ω] [Normal F L]
    (f g : L →ₐ[F] Ω) :
    f.fieldRange = g.fieldRange := by
  have fieldRange_le_of_normal
      (u v : L →ₐ[F] Ω) : u.fieldRange ≤ v.fieldRange := by
    let : Normal F v.fieldRange :=
      (AlgEquiv.transfer_normal v.equivFieldRange).mp
        (inferInstance : Normal F L)
    have hrange :
        (u.comp v.equivFieldRange.symm.toAlgHom).fieldRange =
          v.fieldRange :=
      AlgHom.fieldRange_of_normal _
    intro x hx
    rw [← hrange]
    rcases AlgHom.mem_fieldRange.mp hx with ⟨y, rfl⟩
    exact AlgHom.mem_fieldRange.mpr ⟨v.equivFieldRange y, by simp⟩
  exact le_antisymm
    (fieldRange_le_of_normal f g) (fieldRange_le_of_normal g f)

end AlgHom

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassFieldRealization
section





















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


















set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Actual ray class fields

For a modulus `m` of a number field `K`, its ray congruence subgroup
`C_K^m` is closed and has finite index.  The finite-index class-field
construction therefore selects an actual finite abelian extension whose
determinant-norm range is exactly `C_K^m`.

The construction first occurs over the canonical fixed-field copy of `K`
inside the rational separable closure.  We then install the canonical
scalar structure from the original field, identify the norm range over
that original field, and obtain the genuine reciprocity equivalence

`Gal(K^m / K) ≃ C_K / C_K^m`.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open ClassFormation
open LocalClassFieldTheory
open NumberField
open Reciprocity
open CyclicCohomology

variable {K : Type} [Field K] [NumberField K]

/-- The concrete finite Galois norm neighbourhood used to select the
ray class field attached to `m`. -/
noncomputable abbrev rayClassFieldNormAmbient
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) : Type :=
  closedFiniteIndexClassFieldNormAmbient
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The compatible abstract base subgroup used by the selected ray
class-field realization. -/
noncomputable abbrev rayClassFieldBaseSubgroup
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :=
  closedFiniteIndexClassFieldBaseSubgroup
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The finite abelian subextension selected by the ray congruence
subgroup `C_K^m`. -/
noncomputable abbrev rayClassFieldSubextension
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    FiniteAbelianSubextension
      (rayClassFieldBaseSubgroup K m) :=
  closedFiniteIndexClassFieldSubextension
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The canonical fixed-field copy of the original number field in the
selected ray class-field realization. -/
noncomputable abbrev rayClassFieldBase
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) : Type :=
  closedFiniteIndexClassFieldBase
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- A chosen finite ray-class-field realization attached to `m`, selected
inside the rational separable closure.  Its intrinsic realization in the
fixed separable closure of `K` is `rayClassFieldSubfield`. -/
noncomputable abbrev rayClassField
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) : Type :=
  closedFiniteIndexClassField
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The canonical equivalence from `K` to the fixed-field base of its
selected ray class field. -/
noncomputable abbrev rayClassFieldBaseEquiv
    (m : RayClass.Modulus K) :
    K ≃ₐ[ℚ] rayClassFieldBase K m :=
  closedFiniteIndexClassFieldBaseEquiv
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The ray congruence subgroup transported to the fixed-field base of
the selected realization. -/
def rayClassFieldTransportedCongruenceSubgroup
    (m : RayClass.Modulus K) :
    Subgroup
      (IdeleClassGroup (rayClassFieldBase K m)) :=
  (RayClass.Modulus.congruenceSubgroup m).map
    (ideleClassCongr
      (rayClassFieldBaseEquiv (K := K) m)).toMonoidHom

/-- The determinant-norm range over the fixed-field base of the
selected ray class field is the transported ray congruence subgroup. -/
theorem rayClassField_ideleClassNorm_range
    (m : RayClass.Modulus K) :
    (_root_.ideleClassNorm
      (rayClassFieldBase K m)
      (rayClassField K m)).range =
      rayClassFieldTransportedCongruenceSubgroup
        (K := K) m := by
  simpa only [rayClassFieldTransportedCongruenceSubgroup,
    rayClassFieldBaseEquiv, rayClassField, rayClassFieldBase] using
    (closedFiniteIndexClassField_ideleClassNorm_range_over_base
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m))

/-- The fixed-field base of the selected ray class field, regarded as
an algebra over the original number field. -/
noncomputable abbrev rayClassFieldBaseAlgebraOverOriginal
    (m : RayClass.Modulus K) :
    Algebra K (rayClassFieldBase K m) :=
  closedFiniteIndexClassFieldBaseAlgebraOverOriginal
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The canonical fixed-field identification as an equivalence over
the original number field. -/
noncomputable abbrev rayClassFieldBaseEquivOverOriginal
    (m : RayClass.Modulus K) :
    K ≃ₐ[K] rayClassFieldBase K m :=
  closedFiniteIndexClassFieldBaseEquivOverOriginal
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The selected ray class field as an algebra over the original
number field. -/
noncomputable abbrev rayClassFieldAlgebraOverOriginal
    (m : RayClass.Modulus K) :
    Algebra K (rayClassField K m) :=
  closedFiniteIndexClassFieldAlgebraOverOriginal
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The scalar map into the ray class field is the canonical base
equivalence followed by fixed-field inclusion. -/
@[simp]
theorem rayClassField_algebraMap_original
    (m : RayClass.Modulus K) (x : K) :
    algebraMap K (rayClassField K m) x =
      algebraMap
        (rayClassFieldBase K m)
        (rayClassField K m)
        (rayClassFieldBaseEquiv (K := K) m x) := by
  simpa only [rayClassField, rayClassFieldBase,
    rayClassFieldBaseEquiv] using
    (closedFiniteIndexClassField_algebraMap_original
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m) x)

/-- A chosen embedding of the finite ray-class-field realization into the
fixed separable closure of its original base field. -/
noncomputable def rayClassFieldEmbedding
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    rayClassField K m →ₐ[K] SeparableClosure K :=
  IsSepClosed.lift

/-- The intrinsic ray class field as an intermediate field of the fixed
separable closure of `K`. -/
noncomputable def rayClassFieldSubfield
    (K : Type) [Field K] [NumberField K]
    (m : RayClass.Modulus K) :
    IntermediateField K (SeparableClosure K) :=
  (rayClassFieldEmbedding K m).fieldRange

/-- Every embedding of the chosen finite ray-class-field realization into
the fixed separable closure has the intrinsic ray-class-field range. -/
theorem rayClassFieldSubfield_eq_fieldRange
    (m : RayClass.Modulus K)
    (f : rayClassField K m →ₐ[K] SeparableClosure K) :
    rayClassFieldSubfield K m = f.fieldRange :=
  AlgHom.fieldRange_eq_of_normal
    (rayClassFieldEmbedding K m) f

/-- Over the original number field, the determinant-norm range of the
selected ray class field is exactly `C_K^m`. -/
theorem rayClassField_ideleClassNorm_range_over_original
    (m : RayClass.Modulus K) :
    (_root_.ideleClassNorm K (rayClassField K m)).range =
      RayClass.Modulus.congruenceSubgroup m := by
  simpa only [rayClassField] using
    (closedFiniteIndexClassField_ideleClassNorm_range
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m))

/-- A finite abelian extension is isomorphic over `K` to the selected
ray class field of modulus `m` exactly when its genuine idèle-class
norm range is `C_K^m`.  This is the actual-field uniqueness statement
for ray class fields. -/
theorem
    nonempty_algEquiv_rayClassField_iff_ideleClassNorm_range_eq
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (m : RayClass.Modulus K) :
    Nonempty (L ≃ₐ[K] rayClassField K m) ↔
      (_root_.ideleClassNorm K L).range =
        RayClass.Modulus.congruenceSubgroup m := by
  rw [
    nonempty_algEquiv_iff_ideleClassNorm_range_eq,
    rayClassField_ideleClassNorm_range_over_original]

/-- Increasing the modulus decreases the actual determinant-norm
range of the selected ray class field.  This is the norm-subgroup
form of the contravariant inclusion of ray class fields. -/
theorem rayClassField_ideleClassNorm_range_antitone
    {m n : RayClass.Modulus K}
    (hmn : m ≤ n) :
    (_root_.ideleClassNorm K (rayClassField K n)).range ≤
      (_root_.ideleClassNorm K (rayClassField K m)).range := by
  calc
    (_root_.ideleClassNorm K (rayClassField K n)).range =
        RayClass.Modulus.congruenceSubgroup n :=
      rayClassField_ideleClassNorm_range_over_original
        (K := K) n
    _ ≤ RayClass.Modulus.congruenceSubgroup m :=
      rayClassCongruenceSubgroup_antitone
        (K := K) hmn
    _ = (_root_.ideleClassNorm K (rayClassField K m)).range :=
      (rayClassField_ideleClassNorm_range_over_original
        (K := K) m).symm

/-- Divisibility of moduli produces an embedding between the selected
ray-class-field types over the original number field.  Literal containment
inside the fixed separable closure is instead stated by
`rayClassFieldSubfield_mono`. -/
theorem rayClassField_nonempty_algHom_of_le
    {m n : RayClass.Modulus K}
    (hmn : m ≤ n) :
    Nonempty
      (rayClassField K m →ₐ[K]
        rayClassField K n) :=
  finiteAbelianExtension_nonempty_algHom_of_normRange_le
    (K := K)
    (rayClassField K m)
    (rayClassField K n)
    (rayClassField_ideleClassNorm_range_antitone
      (K := K) hmn)

/-- Divisibility of moduli gives literal inclusion of the corresponding
intrinsic ray class fields inside the fixed separable closure. -/
theorem rayClassFieldSubfield_mono
    {m n : RayClass.Modulus K}
    (hmn : m ≤ n) :
    rayClassFieldSubfield K m ≤ rayClassFieldSubfield K n := by
  let f : rayClassField K m →ₐ[K] rayClassField K n :=
    Classical.choice
      (rayClassField_nonempty_algHom_of_le (K := K) hmn)
  calc
    rayClassFieldSubfield K m =
        ((rayClassFieldEmbedding K n).comp f).fieldRange :=
      rayClassFieldSubfield_eq_fieldRange
        (K := K) m ((rayClassFieldEmbedding K n).comp f)
    _ ≤ (rayClassFieldEmbedding K n).fieldRange := by
      intro x hx
      rcases AlgHom.mem_fieldRange.mp hx with ⟨y, rfl⟩
      exact AlgHom.mem_fieldRange.mpr ⟨f y, rfl⟩
    _ = rayClassFieldSubfield K n := rfl

/-- A finite abelian extension embeds in the selected ray class field
of modulus `m` exactly when `m` is a defining modulus for its genuine
idèle-class norm subgroup. -/
theorem
    nonempty_algHom_to_rayClassField_iff_isDefiningModulus
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (m : RayClass.Modulus K) :
    Nonempty (L →ₐ[K] rayClassField K m) ↔
      IsDefiningModulus
        ((_root_.ideleClassNorm K L).range) m := by
  change
    Nonempty (L →ₐ[K] rayClassField K m) ↔
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range
  rw [
    nonempty_algHom_iff_ideleClassNorm_range_le,
    rayClassField_ideleClassNorm_range_over_original]

/-- Actual containment in a narrow ray class field is equivalent to
divisibility by the exact narrow finite conductor. -/
theorem
    nonempty_algHom_to_rayClassField_narrowOfFinite_iff_narrowFiniteConductor_le
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (n : RayClass.FiniteModulus K) :
    Nonempty
        (L →ₐ[K]
          rayClassField K (RayClass.Modulus.narrowOfFinite n)) ↔
      ideleClassNormNarrowFiniteConductor (K := K) (L := L) ≤ n := by
  rw [nonempty_algHom_to_rayClassField_iff_isDefiningModulus]
  constructor
  · intro hm
    simpa only [ideleClassNormNarrowFiniteConductor,
      RayClass.Modulus.finitePart_narrowOfFinite] using
      (ideleClassNormConductorialSubgroup
        (K := K) (L := L)).narrowFiniteConductor_le hm
  · intro hn
    exact
      isDefiningModulus_mono
        ((_root_.ideleClassNorm K L).range)
        (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
          (K := K) (L := L))
        ⟨hn, Finset.subset_univ _⟩

/-- The ray class field of the exact narrow finite conductor genuinely
contains the given finite abelian extension. -/
theorem
    finiteAbelianExtension_nonempty_algHom_to_conductorRayClassField
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    Nonempty
      (L →ₐ[K]
        rayClassField K
          (RayClass.Modulus.narrowOfFinite
            (ideleClassNormNarrowFiniteConductor
              (K := K) (L := L)))) :=
  (nonempty_algHom_to_rayClassField_iff_isDefiningModulus
    (K := K) L
    (RayClass.Modulus.narrowOfFinite
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)))).2
    (ideleClassNorm_narrowFiniteConductor_isDefiningModulus
      (K := K) (L := L))

/-- Every finite abelian extension is genuinely contained in a ray
class field over the original base. -/
theorem finiteAbelianExtension_exists_rayClassFieldEmbedding
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    ∃ m : RayClass.Modulus K,
      Nonempty (L →ₐ[K] rayClassField K m) :=
  ⟨RayClass.Modulus.narrowOfFinite
      (ideleClassNormNarrowFiniteConductor
        (K := K) (L := L)),
    finiteAbelianExtension_nonempty_algHom_to_conductorRayClassField
      (K := K) L⟩

/-- The exact narrow finite conductor is the greatest common divisor
of the finite parts of the moduli of the actual ray class fields
containing a finite abelian extension. -/
theorem
    ideleClassNorm_narrowFiniteConductor_is_gcd_of_rayClassField_embeddings
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] :
    (∀ m : RayClass.Modulus K,
        Nonempty (L →ₐ[K] rayClassField K m) →
          ideleClassNormNarrowFiniteConductor
              (K := K) (L := L) ≤ m.finitePart) ∧
      (∀ d : RayClass.FiniteModulus K,
        (∀ m : RayClass.Modulus K,
          Nonempty (L →ₐ[K] rayClassField K m) →
            d ≤ m.finitePart) →
          d ≤ ideleClassNormNarrowFiniteConductor
            (K := K) (L := L)) := by
  have hgcd :=
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).narrowFiniteConductor_is_gcd
  constructor
  · intro m hm
    simpa only [ideleClassNormNarrowFiniteConductor] using
      hgcd.1 m
        ((nonempty_algHom_to_rayClassField_iff_isDefiningModulus
          (K := K) L m).1 hm)
  · intro d hd
    simpa only [ideleClassNormNarrowFiniteConductor] using
      hgcd.2 d (fun m hm =>
        hd m
          ((nonempty_algHom_to_rayClassField_iff_isDefiningModulus
            (K := K) L m).2 hm))

/-- Global reciprocity for the selected ray class field as a
homeomorphic multiplicative equivalence

`Gal(K^m / K) ≃ₜ* C_K / C_K^m`.

The topology is the genuine finite Krull topology on the Galois group
and the native quotient topology on the ray class group. -/
noncomputable def
    rayClassFieldGaloisContinuousMulEquivRayClassGroup
    (m : RayClass.Modulus K) :
    Gal((rayClassField K m) / K) ≃ₜ*
      RayClass.RayClassGroup m := by
  letI : DiscreteTopology (RayClass.RayClassGroup m) :=
    QuotientGroup.discreteTopology
      (RayClass.isOpen_congruenceSubgroup m)
  exact
    { closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) (RayClass.Modulus.congruenceSubgroup m)
        (RayClass.isClosed_congruenceSubgroup m) with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The underlying map of topological ray-class reciprocity is the
general closed-finite-index reciprocity equivalence. -/
@[simp]
theorem
    rayClassFieldGaloisContinuousMulEquivRayClassGroup_apply
    (m : RayClass.Modulus K)
    (σ : Gal((rayClassField K m) / K)) :
    rayClassFieldGaloisContinuousMulEquivRayClassGroup
        (K := K) m σ =
      closedFiniteIndexClassFieldGaloisEquivNormQuotient
        (K := K) (RayClass.Modulus.congruenceSubgroup m)
        (RayClass.isClosed_congruenceSubgroup m) σ := by
  rfl

/-- On an idèle-class representative, topological ray-class
reciprocity sends its genuine global norm-residue symbol to its ray
class modulo `C_K^m`. -/
@[simp]
theorem
    rayClassFieldGaloisContinuousMulEquivRayClassGroup_globalNormResidue
    (m : RayClass.Modulus K)
    (c : IdeleClassGroup K) :
    rayClassFieldGaloisContinuousMulEquivRayClassGroup
        (K := K) m
        (Reciprocity.globalNormResidueMonoidHom
          K (rayClassField K m) c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup m) c := by
  rw [rayClassFieldGaloisContinuousMulEquivRayClassGroup_apply]
  simpa only [rayClassField] using
    (closedFiniteIndexClassFieldGaloisEquivNormQuotient_globalNormResidue
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m) c)

/-- The degree of the selected ray class field is the order of the ray
class group. -/
theorem rayClassField_finrank_eq_rayClassGroup_card
    (m : RayClass.Modulus K) :
    Module.finrank K (rayClassField K m) =
      Nat.card (RayClass.RayClassGroup m) := by
  calc
    Module.finrank K (rayClassField K m) =
        (RayClass.Modulus.congruenceSubgroup m).index :=
      by
        simpa only [rayClassField] using
          (closedFiniteIndexClassField_finrank_eq_index
            (K := K) (RayClass.Modulus.congruenceSubgroup m)
            (RayClass.isClosed_congruenceSubgroup m))
    _ =
        Nat.card
          (IdeleClassGroup K ⧸
            RayClass.Modulus.congruenceSubgroup m) :=
      Subgroup.index_eq_card
        (RayClass.Modulus.congruenceSubgroup m)
    _ =
        Nat.card (RayClass.RayClassGroup m) :=
      rfl

/-- Global reciprocity identifies the genuine Galois group of the
selected ray class field with the ray class group `C_K / C_K^m`. -/
noncomputable abbrev rayClassFieldGaloisEquivRayClassGroup
    (m : RayClass.Modulus K) :
    Gal((rayClassField K m) / K) ≃*
      RayClass.RayClassGroup m :=
  closedFiniteIndexClassFieldGaloisEquivNormQuotient
    (K := K) (RayClass.Modulus.congruenceSubgroup m)
    (RayClass.isClosed_congruenceSubgroup m)

/-- The subfield of the ray class field fixed by a prescribed ray-class
subgroup, transported through the genuine reciprocity equivalence. -/
noncomputable def rayClassSubgroupFixedField
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    IntermediateField K (rayClassField K m) :=
  IntermediateField.fixedField
    (H.map (rayClassFieldGaloisEquivRayClassGroup (K := K) m).symm.toMonoidHom)

/-- The fixed field, embedded in the chosen separable closure of the original
number field. -/
noncomputable def rayClassSubgroupSubfield
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    IntermediateField K (SeparableClosure K) :=
  (rayClassSubgroupFixedField (K := K) m H).map
    (rayClassFieldEmbedding K m)

/-- The fixed field is a finite abelian extension of the original field. -/
noncomputable def rayClassSubgroupSubextension
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    ClassFieldTheory.FiniteAbelianExtension K := by
  let F := rayClassSubgroupFixedField (K := K) m H
  let j := rayClassFieldEmbedding K m
  let E := F.map j
  have hfin : FiniteDimensional K E :=
    (IntermediateField.equivMap F j).toLinearEquiv.finiteDimensional
  have hab : IsAbelianGalois K E :=
    IsAbelianGalois.of_algHom
      (IntermediateField.equivMap F j).symm.toAlgHom
  exact ⟨E, hfin, hab⟩

/-- The ray class group acts on the subfield fixed by `H` by restricting
the reciprocity action on the full ray class field. -/
noncomputable def rayClassSubgroupFixedFieldArtin
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    RayClass.RayClassGroup m →*
      (rayClassSubgroupFixedField (K := K) m H ≃ₐ[K]
        rayClassSubgroupFixedField (K := K) m H) :=
  (AlgEquiv.restrictNormalHom
      (rayClassSubgroupFixedField (K := K) m H)).comp
    (rayClassFieldGaloisEquivRayClassGroup (K := K) m).symm.toMonoidHom

/-- The restricted reciprocity action reaches every automorphism of
the fixed field. -/
theorem rayClassSubgroupFixedFieldArtin_surjective
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    Function.Surjective (rayClassSubgroupFixedFieldArtin (K := K) m H) := by
  intro τ
  obtain ⟨σ, hσ⟩ :=
    AlgEquiv.restrictNormalHom_surjective (E := rayClassField K m) τ
  refine ⟨rayClassFieldGaloisEquivRayClassGroup (K := K) m σ, ?_⟩
  simpa [rayClassSubgroupFixedFieldArtin] using hσ

/-- The exact kernel of the fixed-field reciprocity action is `H`. -/
theorem rayClassSubgroupFixedFieldArtin_ker
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    (rayClassSubgroupFixedFieldArtin (K := K) m H).ker = H := by
  let e := rayClassFieldGaloisEquivRayClassGroup (K := K) m
  let F := rayClassSubgroupFixedField (K := K) m H
  have hfix : F.fixingSubgroup = H.map e.symm.toMonoidHom := by
    exact IntermediateField.fixingSubgroup_fixedField
      (H.map e.symm.toMonoidHom)
  ext x
  change e.symm x ∈ (AlgEquiv.restrictNormalHom F).ker ↔ x ∈ H
  rw [F.restrictNormalHom_ker, hfix]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (e.symm.injective hxy) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

 theorem rayClassGroup_mul_comm
    (m : RayClass.Modulus K)
    (x y : RayClass.RayClassGroup m) : x * y = y * x := by
  refine QuotientGroup.induction_on x ?_
  intro a
  refine QuotientGroup.induction_on y ?_
  intro b
  simpa only [← QuotientGroup.mk_mul, QuotientGroup.mk'_apply] using
    congrArg (QuotientGroup.mk' (RayClass.Modulus.congruenceSubgroup m))
      (mul_comm a b)

/-- Inversion of ray classes is a homomorphism because idèle classes
commute. This form does not require a commutative-group instance on the
quotient presentation. -/
 def rayClassGroupInvHom (m : RayClass.Modulus K) :
    RayClass.RayClassGroup m →* RayClass.RayClassGroup m where
  toFun := Inv.inv
  map_one' := inv_one
  map_mul' x y := by
    rw [mul_inv_rev]
    exact rayClassGroup_mul_comm (K := K) m y⁻¹ x⁻¹

/-- Arithmetic reciprocity on the fixed field, transported to the chosen
subextension of the separable closure of `K`. The ambient ray-class
equivalence is geometrically normalized, so its input is inverted. -/
noncomputable def rayClassSubgroupArtin
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    RayClass.RayClassGroup m →*
      (rayClassSubgroupSubextension (K := K) m H ≃ₐ[K]
        rayClassSubgroupSubextension (K := K) m H) :=
  (AlgEquiv.autCongr
      (IntermediateField.equivMap
        (rayClassSubgroupFixedField (K := K) m H)
        (rayClassFieldEmbedding K m))).toMonoidHom.comp
    ((rayClassSubgroupFixedFieldArtin (K := K) m H).comp
      (rayClassGroupInvHom (K := K) m))

/-- The transported reciprocity map is surjective. -/
theorem rayClassSubgroupArtin_surjective
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    Function.Surjective (rayClassSubgroupArtin (K := K) m H) := by
  let F := rayClassSubgroupFixedField (K := K) m H
  let j := rayClassFieldEmbedding K m
  let α := AlgEquiv.autCongr (IntermediateField.equivMap F j)
  change Function.Surjective
    (α.toMonoidHom.comp
      ((rayClassSubgroupFixedFieldArtin (K := K) m H).comp
        (rayClassGroupInvHom (K := K) m)))
  exact (α.surjective.comp
    (rayClassSubgroupFixedFieldArtin_surjective (K := K) m H)).comp
      (fun x => ⟨x⁻¹, inv_inv x⟩)

/-- The transported reciprocity map has exactly the prescribed kernel. -/
theorem rayClassSubgroupArtin_ker
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    (rayClassSubgroupArtin (K := K) m H).ker = H := by
  let F := rayClassSubgroupFixedField (K := K) m H
  let j := rayClassFieldEmbedding K m
  let α := AlgEquiv.autCongr (IntermediateField.equivMap F j)
  let a := rayClassSubgroupFixedFieldArtin (K := K) m H
  ext x
  change α (a x⁻¹) = 1 ↔ x ∈ H
  have hx : a x⁻¹ = 1 ↔ x⁻¹ ∈ H := by
    change x⁻¹ ∈ a.ker ↔ x⁻¹ ∈ H
    rw [rayClassSubgroupFixedFieldArtin_ker (K := K) m H]
  constructor
  · intro h
    exact H.inv_mem_iff.mp
      (hx.mp (α.injective (h.trans (map_one α).symm)))
  · intro h
    simp only [hx.mpr (H.inv_mem_iff.mpr h), map_one]

/-- The fixed subextension has a norm subgroup containing the ray
congruence subgroup. This is the defining-modulus input for its
unramifiedness away from the modulus. -/
theorem rayClassSubgroupSubextension_norm_range
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m)) :
    RayClass.Modulus.congruenceSubgroup m ≤
      (_root_.ideleClassNorm K
        (rayClassSubgroupSubextension (K := K) m H)).range := by
  let F := rayClassSubgroupFixedField (K := K) m H
  let j := rayClassFieldEmbedding K m
  let E := rayClassSubgroupSubextension (K := K) m H
  let f : E →ₐ[K] rayClassField K m :=
    (IntermediateField.val F).comp
      (IntermediateField.equivMap F j).symm.toAlgHom
  have hle :
      (_root_.ideleClassNorm K (rayClassField K m)).range ≤
        (_root_.ideleClassNorm K E).range :=
    ideleClassNorm_range_le_of_algHom (K := K) E (rayClassField K m) f
  calc
    RayClass.Modulus.congruenceSubgroup m =
        (_root_.ideleClassNorm K (rayClassField K m)).range :=
      (rayClassField_ideleClassNorm_range_over_original m).symm
    _ ≤ (_root_.ideleClassNorm K E).range := hle
    _ = (_root_.ideleClassNorm K
        (rayClassSubgroupSubextension (K := K) m H)).range := rfl

/-- Under ray-class reciprocity, the actual global norm-residue symbol
is the ray class of its idèle-class representative. -/
@[simp]
theorem rayClassFieldGaloisEquivRayClassGroup_globalNormResidue
    (m : RayClass.Modulus K)
    (c : IdeleClassGroup K) :
    rayClassFieldGaloisEquivRayClassGroup
        (K := K) m
        (globalNormResidueMonoidHom K
          (rayClassField K m) c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup m) c := by
  simpa only [rayClassField, rayClassFieldGaloisEquivRayClassGroup] using
    (closedFiniteIndexClassFieldGaloisEquivNormQuotient_globalNormResidue
      (K := K) (RayClass.Modulus.congruenceSubgroup m)
      (RayClass.isClosed_congruenceSubgroup m) c)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticRayClassFieldReciprocity
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Arithmetic reciprocity for actual ray class fields

This is the canonical topological isomorphism
`Gal(Kᵐ/K) ≃ₜ* C_K/C_Kᵐ` with arithmetic Frobenius
normalization.  It uses the actual selected ray class field, its exact
idèle norm range, the finite Krull topology, and the native ray-class
quotient topology.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField
open Reciprocity

theorem arithmeticRayClassIdeleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] arithmeticRayClassIdeleClassGroupIsMulCommutative

variable {K : Type} [Field K] [NumberField K]

/-- Arithmetic reciprocity followed by transport between equal norm
quotients sends a norm-residue symbol to its represented quotient class. -/
private theorem
    arithmeticReciprocity_quotientMulEquivOfEq_globalNormResidue
    {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (H : Subgroup (IdeleClassGroup F))
    (h : (_root_.ideleClassNorm F E).range = H)
    (c : IdeleClassGroup F) :
    QuotientGroup.quotientMulEquivOfEq h
        (arithmeticGlobalReciprocityContinuousMulEquiv F E
          (arithmeticGlobalNormResidueMonoidHom F E c)) =
      QuotientGroup.mk' H c := by
  let e := arithmeticGlobalReciprocityContinuousMulEquiv F E
  let q :=
    QuotientGroup.mk'
      (_root_.ideleClassNorm F E).range c
  have hsymm :
      e.symm q = arithmeticGlobalNormResidueMonoidHom F E c :=
    arithmeticGlobalReciprocityContinuousMulEquiv_symm_mk F E c
  have he :
      e (arithmeticGlobalNormResidueMonoidHom F E c) = q := by
    calc
      e (arithmeticGlobalNormResidueMonoidHom F E c) =
          e (e.symm q) :=
        congrArg (fun σ => e σ) hsymm.symm
      _ = q := e.apply_symm_apply q
  calc
    QuotientGroup.quotientMulEquivOfEq h
        (arithmeticGlobalReciprocityContinuousMulEquiv F E
          (arithmeticGlobalNormResidueMonoidHom F E c)) =
        QuotientGroup.quotientMulEquivOfEq h q :=
      congrArg (fun x => QuotientGroup.quotientMulEquivOfEq h x) he
    _ = QuotientGroup.mk' H c :=
      QuotientGroup.quotientMulEquivOfEq_mk h c

/-- Arithmetic global reciprocity for the actual selected ray class
field, bundled with both native topologies. -/
noncomputable def
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup
    (m : RayClass.Modulus K) :
    Gal((rayClassField K m) / K) ≃ₜ*
      RayClass.RayClassGroup m := by
  letI normQuotientDiscreteTopology : DiscreteTopology
      (IdeleClassGroup K ⧸
        (_root_.ideleClassNorm
          K (rayClassField K m)).range) :=
    ideleClassNormQuotient_discreteTopology
      K (rayClassField K m)
  letI rayClassGroupDiscreteTopology : DiscreteTopology
      (RayClass.RayClassGroup m) :=
    QuotientGroup.discreteTopology
      (RayClass.isOpen_congruenceSubgroup m)
  let quotientTransport :
      (IdeleClassGroup K ⧸
          (_root_.ideleClassNorm
            K (rayClassField K m)).range) ≃ₜ*
        RayClass.RayClassGroup m :=
    { QuotientGroup.quotientMulEquivOfEq
        (rayClassField_ideleClassNorm_range_over_original
          (K := K) m) with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact
    (arithmeticGlobalReciprocityContinuousMulEquiv
      K (rayClassField K m)).trans
        quotientTransport

/-- Pointwise evaluation of arithmetic ray-class reciprocity separates
global reciprocity from the transport between the equal norm quotients. -/
private theorem
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup_apply
    (m : RayClass.Modulus K)
    (σ : Gal((rayClassField K m) / K)) :
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup
        (K := K) m σ =
      QuotientGroup.quotientMulEquivOfEq
        (rayClassField_ideleClassNorm_range_over_original
          (K := K) m)
        (arithmeticGlobalReciprocityContinuousMulEquiv
          K (rayClassField K m) σ) := by
  rfl

/-- Arithmetic ray-class reciprocity sends the arithmetic global
norm-residue symbol of an idèle class to its literal ray class. -/
@[simp]
theorem
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup_globalNormResidue
    (m : RayClass.Modulus K)
    (c : IdeleClassGroup K) :
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup
        (K := K) m
        (arithmeticGlobalNormResidueMonoidHom
          K (rayClassField K m) c) =
      QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup m) c := by
  calc
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup
        (K := K) m
        (arithmeticGlobalNormResidueMonoidHom
          K (rayClassField K m) c) =
      QuotientGroup.quotientMulEquivOfEq
          (rayClassField_ideleClassNorm_range_over_original
            (K := K) m)
          (arithmeticGlobalReciprocityContinuousMulEquiv
            K (rayClassField K m)
            (arithmeticGlobalNormResidueMonoidHom
              K (rayClassField K m) c)) :=
      arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup_apply
        (K := K) m _
    _ = QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m) c :=
      arithmeticReciprocity_quotientMulEquivOfEq_globalNormResidue
        (RayClass.Modulus.congruenceSubgroup m)
        (rayClassField_ideleClassNorm_range_over_original
          (K := K) m) c

/-- Inverse arithmetic ray reciprocity sends a represented ray class
back to the arithmetic global norm-residue symbol. -/
@[simp]
theorem
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup_symm_mk
    (m : RayClass.Modulus K)
    (c : IdeleClassGroup K) :
    (arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup
      (K := K) m).symm
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m) c) =
      arithmeticGlobalNormResidueMonoidHom
        K (rayClassField K m) c := by
  let e :=
    arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup
      (K := K) m
  apply e.injective
  calc
    e (e.symm
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m) c)) =
        QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m) c :=
      e.apply_symm_apply _
    _ = e
          (arithmeticGlobalNormResidueMonoidHom
            K (rayClassField K m) c) :=
      (arithmeticRayClassFieldGaloisContinuousMulEquivRayClassGroup_globalNormResidue
        (K := K) m c).symm

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.FullConductorRayClassField
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Full conductors and ray class field containment

This module identifies the full conductor of a finite abelian extension
as the least modulus of a selected ray class field into which the extension
embeds.  The proof combines the ray-field embedding criterion with the
minimality theorem for the full conductor.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField

variable {K : Type} [Field K] [NumberField K]

/-- A finite abelian extension embeds in the selected ray class field
exactly when the modulus is at least its full conductor. -/
theorem nonempty_algHom_to_rayClassField_iff_fullConductor_le
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L]
    (m : RayClass.Modulus K) :
    Nonempty (L →ₐ[K] rayClassField K m) ↔
      (ideleClassNormConductorialSubgroup
        (K := K) (L := L)).fullConductor ≤ m := by
  rw [nonempty_algHom_to_rayClassField_iff_isDefiningModulus]
  exact
    (ideleClassNormConductorialSubgroup
      (K := K) (L := L)).isDefiningModulus_iff_fullConductor_le m

end GlobalClassFields
end GlobalClassFieldTheory

end

end
