-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0074
public import DZ436.P0076
public import DZ436.P0055
public import DZ436.P0179
public import DZ436.P0151
public import DZ436.P0064
public import DZ436.P0156
public import DZ436.P0097
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldContinuousNaturality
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
# Continuous fixed-field naturality diagrams

The algebraic norm--restriction and transfer--inclusion diagrams are upgraded
here to diagrams of continuous homomorphisms.  Every finite fixed field uses
the spectral norm extended from the original local field.  Thus no source is
made discrete merely to obtain continuity.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped NNReal ValuativeRel
open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation LocalClassFieldTheory

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]

/-- The quotient topology on the algebraic abelianization.  Its underlying
quotient is opaque to typeclass search, so expose the canonical topology
locally while constructing the continuous finite maps. -/
 local instance abelianizationQuotientTopologicalSpace
    (G : Type*) [Group G] [TopologicalSpace G] :
    TopologicalSpace (Group.Abelianization G) := by
  change TopologicalSpace (G ⧸ commutator G)
  exact QuotientGroup.instTopologicalSpace (commutator G)

/-! ## Multiplicative forms of the algebraic arrows -/

/-- The fixed-field norm-residue symbol on the native multiplicative unit
group.  This is the multiplicative form of
`abstractFixedFieldNormResidueSymbol`. -/
noncomputable def abstractFixedFieldNormResidueMonoidHom
    (D : DegreeData (Gal(Ω / k)))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom (galoisAmbientUnitsRep k Ω))
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    (abstractFixedField k Ω K)ˣ →*
      Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK /
          abstractFixedField k Ω K) :=
  MonoidHom.toAdditive.symm
    (abstractFixedFieldNormResidueSymbol
      k Ω D v hcf K L hLK)

/-- The ordinary fixed-field norm on native multiplicative unit groups. -/
def abstractFixedFieldNormUnitsMonoidHom
    (K K' : ClosedSubgroup (Gal(Ω / k)))
    (hK'K : K'.toSubgroup ≤ K.toSubgroup) :
    (abstractRelativeFixedField k Ω hK'K)ˣ →*
      (abstractFixedField k Ω K)ˣ :=
  MonoidHom.toAdditive.symm
    (abstractFixedFieldNormUnits k Ω K K' hK'K)

/-- Inclusion of native multiplicative fixed-field unit groups. -/
def abstractFixedFieldUnitsInclusionMonoidHom
    (K K' : ClosedSubgroup (Gal(Ω / k)))
    (hK'K : K'.toSubgroup ≤ K.toSubgroup) :
    (abstractFixedField k Ω K)ˣ →*
      (abstractFixedField k Ω K')ˣ :=
  MonoidHom.toAdditive.symm
    (abstractFixedFieldUnitsInclusion k Ω K K' hK'K)

/-- Restriction on native multiplicative finite abelianizations. -/
noncomputable def abstractFixedFieldAbelianizedRestrictionMonoidHom
    (K K' L L' : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal] :
    Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hL'K' /
          abstractFixedField k Ω K') →*
      Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK /
          abstractFixedField k Ω K) :=
  MonoidHom.toAdditive.symm
    (abstractFixedFieldAbelianizedRestriction
      k Ω K K' L L' hLK hL'K' hK'K hL'L)

/-- Transfer on native multiplicative finite abelianizations. -/
noncomputable def abstractFixedFieldAbelianizedTransferMonoidHom
    (K K' L : ClosedSubgroup (Gal(Ω / k)))
    (hLK' : L.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal :
      (extensionSubgroup K L (hLK'.trans hK'K)).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸
        extensionSubgroup K L (hLK'.trans hK'K))] :
    letI : (extensionSubgroup K' L hLK').Normal :=
      transferNormNaturality_intermediateExtension_normal
        K K' L hLK' hK'K
    letI : Finite
        (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
      FiniteGaloisSubextension.finite_extension_over_intermediate
        (hLK'.trans hK'K) hK'K hLK'
    Group.Abelianization
        Gal(abstractRelativeFixedField k Ω
            (hLK'.trans hK'K) /
          abstractFixedField k Ω K) →*
      Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK' /
          abstractFixedField k Ω K') :=
  MonoidHom.toAdditive.symm
    (abstractFixedFieldAbelianizedTransfer
      k Ω K K' L hLK' hK'K)

/-! ## The norm kernel -/

/-- Under the concrete fixed-unit equivalence, the finite abstract norm
subgroup pulls back to the ordinary field-norm subgroup. -/
theorem abstractFixedFieldUnitsEquiv_finiteNormSubgroup_preimage
    [IsSepClosed Ω]
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    (finiteNormSubgroup (galoisAmbientUnitsRep k Ω)
        K L hLK).comap
      (abstractFixedFieldUnitsEquivGaloisFixed
        k Ω K).toAddMonoidHom =
      additiveNormSubgroup
        (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK) := by
  let uK := abstractFixedFieldUnitsEquivGaloisFixed k Ω K
  let uL := abstractRelativeFixedFieldUnitsEquivGaloisFixed
    k Ω K L hLK
  ext x
  constructor
  · intro hx
    change uK x ∈ finiteNormSubgroup
      (galoisAmbientUnitsRep k Ω) K L hLK at hx
    rcases hx with ⟨b, hb⟩
    let y : Additive (abstractRelativeFixedField k Ω hLK)ˣ :=
      uL.symm b
    have hy : uL y = b := uL.apply_symm_apply b
    have hnorm :=
      relativeNorm_abstractFixedFieldUnit_eq_normUnits
        k Ω K L hLK (Additive.toMul y)
    rw [show Additive.ofMul (Additive.toMul y) = y by rfl, hy] at hnorm
    change Additive.toMul x ∈ (LocalFieldTheory.normUnits
      (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK)).range
    refine ⟨Additive.toMul y, ?_⟩
    apply Additive.ofMul.injective
    apply uK.injective
    exact hnorm.symm.trans hb
  · intro hx
    change Additive.toMul x ∈ (LocalFieldTheory.normUnits
      (abstractFixedField k Ω K)
      (abstractRelativeFixedField k Ω hLK)).range at hx
    rcases hx with ⟨y, hy⟩
    change uK x ∈ finiteNormSubgroup
      (galoisAmbientUnitsRep k Ω) K L hLK
    refine ⟨uL (Additive.ofMul y), ?_⟩
    rw [relativeNorm_abstractFixedFieldUnit_eq_normUnits
      k Ω K L hLK y]
    exact congrArg uK (congrArg Additive.ofMul hy)

/-- The kernel of the additive fixed-field norm-residue symbol is the
ordinary norm subgroup, written additively. -/
theorem abstractFixedFieldNormResidueSymbol_ker
    (D : DegreeData (Gal(Ω / k)))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom (galoisAmbientUnitsRep k Ω))
    [IsSepClosed Ω]
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    (abstractFixedFieldNormResidueSymbol
      k Ω D v hcf K L hLK).ker =
      additiveNormSubgroup
        (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK) := by
  let A := galoisAmbientUnitsRep k Ω
  let KF : FiniteAbstractField (Gal(Ω / k)) :=
    ⟨K, hKabsolute⟩
  let E : FiniteGaloisSubextension K :=
    ⟨L, hLK, hnormal, hfinite⟩
  let q := abstractExtensionQuotientEquivGaloisGroup
    k Ω K L hLK hnormal
  let e := (D.normResidueSymbol A v hcf KF E).trans
    (MulEquiv.toAdditive q.abelianizationCongr)
  let uK := abstractFixedFieldUnitsEquivGaloisFixed k Ω K
  calc
    (abstractFixedFieldNormResidueSymbol
        k Ω D v hcf K L hLK).ker =
        (finiteNormSubgroup A K L hLK).comap
          uK.toAddMonoidHom := by
      ext x
      change e
          (finiteNormClass A K L hLK (uK x)) = 0 ↔
        uK x ∈ finiteNormSubgroup A K L hLK
      rw [e.map_eq_zero_iff]
      exact finiteNormClass_eq_zero_iff A K L hLK (uK x)
    _ = additiveNormSubgroup
          (abstractFixedField k Ω K)
          (abstractRelativeFixedField k Ω hLK) :=
      abstractFixedFieldUnitsEquiv_finiteNormSubgroup_preimage
        k Ω K L hLK

/-- The kernel of the multiplicative fixed-field norm-residue homomorphism
is the ordinary norm subgroup. -/
theorem abstractFixedFieldNormResidueMonoidHom_ker
    (D : DegreeData (Gal(Ω / k)))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom (galoisAmbientUnitsRep k Ω))
    [IsSepClosed Ω]
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    (abstractFixedFieldNormResidueMonoidHom
      k Ω D v hcf K L hLK).ker =
      localNormSubgroup
        (abstractFixedField k Ω K)
        (abstractRelativeFixedField k Ω hLK) := by
  change (abstractFixedFieldNormResidueSymbol
    k Ω D v hcf K L hLK).ker.toSubgroup = _
  rw [abstractFixedFieldNormResidueSymbol_ker
    k Ω D v hcf K L hLK]
  rfl

/-! ## Continuous arrows -/

/-- The fixed-field norm-residue symbol, bundled as a genuinely continuous
homomorphism for the spectral topology on the source field. -/
noncomputable def abstractFixedFieldNormResidueMap
    [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    [IsSepClosed Ω]
    (D : DegreeData (Gal(Ω / k)))
    (v : ValuationData D (galoisAmbientUnitsRep k Ω))
    (hcf : SatisfiesClassFieldAxiom (galoisAmbientUnitsRep k Ω))
    (K L : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    [hnormal : (extensionSubgroup K L hLK).Normal]
    [hfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    letI : FiniteDimensional k (abstractFixedField k Ω K) :=
      abstractFixedField_finiteDimensional k Ω K hKabsolute
    letI : NontriviallyNormedField (abstractFixedField k Ω K) :=
      finiteExtensionSpectralNormedField k (abstractFixedField k Ω K)
    (abstractFixedField k Ω K)ˣ →ₜ*
      Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK /
          abstractFixedField k Ω K) := by
  let F := abstractFixedField k Ω K
  let E := abstractRelativeFixedField k Ω hLK
  letI : FiniteDimensional k F :=
    abstractFixedField_finiteDimensional k Ω K hKabsolute
  letI : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField k F
  letI : CompleteSpace F := finiteExtensionSpectralCompleteSpace k F
  letI : ValuativeRel F := finiteExtensionSpectralValuativeRel k F
  letI : IsNonarchimedeanLocalField F :=
    finiteExtensionSpectralIsNonarchimedeanLocalField k F
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L hLK hKabsolute hfinite
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois k Ω K L hLK hnormal
  letI : DiscreteTopology (Group.Abelianization Gal(E / F)) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  let f := abstractFixedFieldNormResidueMonoidHom
    k Ω D v hcf K L hLK
  refine { f with continuous_toFun := ?_ }
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt, map_one,
    @nhds_discrete (Group.Abelianization Gal(E / F)) _ _, Filter.tendsto_pure]
  have hopen : IsOpen (f.ker : Set Fˣ) := by
    rw [abstractFixedFieldNormResidueMonoidHom_ker
      k Ω D v hcf K L hLK]
    exact localNormSubgroup_isOpen F E
  exact hopen.mem_nhds (by simp)

/-- The ordinary norm on fixed-field units, continuously bundled for the
two spectral topologies extended from the original local field. -/
noncomputable def abstractFixedFieldNormUnitsMap
    [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (K K' : ClosedSubgroup (Gal(Ω / k)))
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))]
    [hK'absolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K'
          (le_baseField K'))]
    [hK'Kfinite : Finite
      (K.toSubgroup ⧸ extensionSubgroup K K' hK'K)] :
    letI : FiniteDimensional k (abstractFixedField k Ω K) :=
      abstractFixedField_finiteDimensional k Ω K hKabsolute
    letI : FiniteDimensional k
        (abstractRelativeFixedField k Ω hK'K) :=
      abstractFixedField_finiteDimensional k Ω K' hK'absolute
    letI : NontriviallyNormedField (abstractFixedField k Ω K) :=
      finiteExtensionSpectralNormedField k (abstractFixedField k Ω K)
    letI : NontriviallyNormedField
        (abstractRelativeFixedField k Ω hK'K) :=
      finiteExtensionSpectralNormedField k
        (abstractRelativeFixedField k Ω hK'K)
    (abstractRelativeFixedField k Ω hK'K)ˣ →ₜ*
      (abstractFixedField k Ω K)ˣ := by
  let F := abstractFixedField k Ω K
  let F' := abstractRelativeFixedField k Ω hK'K
  letI : FiniteDimensional k F :=
    abstractFixedField_finiteDimensional k Ω K hKabsolute
  letI : FiniteDimensional k F' :=
    abstractFixedField_finiteDimensional k Ω K' hK'absolute
  letI : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField k F
  letI : NontriviallyNormedField F' :=
    finiteExtensionSpectralNormedField k F'
  letI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq' rfl
  letI : FiniteDimensional F F' :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K K' hK'K hKabsolute hK'Kfinite
  letI : CompleteSpace F := finiteExtensionSpectralCompleteSpace k F
  letI : NormedAlgebra F F' :=
    finiteExtensionSpectralNormedAlgebra k F F'
  let f := abstractFixedFieldNormUnitsMonoidHom
    k Ω K K' hK'K
  refine { f with continuous_toFun := ?_ }
  change Continuous (LocalFieldTheory.normUnits F F')
  exact normUnits_continuous_of_finiteDimensional F F'

/-- Inclusion of fixed-field units, continuously bundled for the two
spectral topologies extended from the original local field. -/
noncomputable def abstractFixedFieldUnitsInclusionMap
    [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (K K' : ClosedSubgroup (Gal(Ω / k)))
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))]
    [hK'absolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K'
          (le_baseField K'))] :
    letI : FiniteDimensional k (abstractFixedField k Ω K) :=
      abstractFixedField_finiteDimensional k Ω K hKabsolute
    letI : FiniteDimensional k (abstractFixedField k Ω K') :=
      abstractFixedField_finiteDimensional k Ω K' hK'absolute
    letI : NontriviallyNormedField (abstractFixedField k Ω K) :=
      finiteExtensionSpectralNormedField k (abstractFixedField k Ω K)
    letI : NontriviallyNormedField (abstractFixedField k Ω K') :=
      finiteExtensionSpectralNormedField k (abstractFixedField k Ω K')
    (abstractFixedField k Ω K)ˣ →ₜ*
      (abstractFixedField k Ω K')ˣ := by
  let F := abstractFixedField k Ω K
  let F' := abstractFixedField k Ω K'
  letI : FiniteDimensional k F :=
    abstractFixedField_finiteDimensional k Ω K hKabsolute
  letI : FiniteDimensional k F' :=
    abstractFixedField_finiteDimensional k Ω K' hK'absolute
  letI : NontriviallyNormedField F :=
    finiteExtensionSpectralNormedField k F
  letI : NontriviallyNormedField F' :=
    finiteExtensionSpectralNormedField k F'
  letI : NontriviallyNormedField k :=
    localFieldNontriviallyNormedField k
  letI : IsUltrametricDist k := localFieldIsUltrametricDist k
  letI : CompleteSpace k := inferInstance
  letI : NormedSpace k F := spectralNorm.normedSpace k F
  letI : NormedSpace k F' := spectralNorm.normedSpace k F'
  let f := abstractFixedFieldUnitsInclusionMonoidHom
    k Ω K K' hK'K
  refine { f with continuous_toFun := ?_ }
  exact Continuous.units_map _
    (IntermediateField.inclusion
      (abstractFixedField_le k Ω hK'K)).toLinearMap.continuous_of_finiteDimensional

/-- Abelianized restriction, continuously bundled for the finite native
Krull quotient topologies. -/
noncomputable def abstractFixedFieldAbelianizedRestrictionMap
    (K K' L L' : ClosedSubgroup (Gal(Ω / k)))
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    (hL'L : L'.toSubgroup ≤ L.toSubgroup)
    [hLnormal : (extensionSubgroup K L hLK).Normal]
    [hL'normal : (extensionSubgroup K' L' hL'K').Normal]
    [hL'K'finite : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    [hK'absolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K'
          (le_baseField K'))] :
    Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hL'K' /
          abstractFixedField k Ω K') →ₜ*
      Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK /
          abstractFixedField k Ω K) := by
  let F' := abstractFixedField k Ω K'
  let E' := abstractRelativeFixedField k Ω hL'K'
  letI : FiniteDimensional F' E' :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K' L' hL'K' hK'absolute hL'K'finite
  letI : IsGalois F' E' :=
    abstractRelativeFixedField_isGalois
      k Ω K' L' hL'K' hL'normal
  letI : DiscreteTopology (Group.Abelianization Gal(E' / F')) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  let f := abstractFixedFieldAbelianizedRestrictionMonoidHom
    k Ω K K' L L' hLK hL'K' hK'K hL'L
  exact { f with continuous_toFun := continuous_of_discreteTopology }

/-- Abelianized transfer, continuously bundled for the finite native Krull
quotient topologies. -/
noncomputable def abstractFixedFieldAbelianizedTransferMap
    (K K' L : ClosedSubgroup (Gal(Ω / k)))
    (hLK' : L.toSubgroup ≤ K'.toSubgroup)
    (hK'K : K'.toSubgroup ≤ K.toSubgroup)
    [hLnormal :
      (extensionSubgroup K L (hLK'.trans hK'K)).Normal]
    [hLfinite : Finite
      (K.toSubgroup ⧸
        extensionSubgroup K L (hLK'.trans hK'K))]
    [hKabsolute : Finite
      ((baseField (Gal(Ω / k))).toSubgroup ⧸
        extensionSubgroup (baseField (Gal(Ω / k))) K
          (le_baseField K))] :
    letI : (extensionSubgroup K' L hLK').Normal :=
      transferNormNaturality_intermediateExtension_normal
        K K' L hLK' hK'K
    letI : Finite
        (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
      FiniteGaloisSubextension.finite_extension_over_intermediate
        (hLK'.trans hK'K) hK'K hLK'
    Group.Abelianization
        Gal(abstractRelativeFixedField k Ω
            (hLK'.trans hK'K) /
          abstractFixedField k Ω K) →ₜ*
      Group.Abelianization
        Gal(abstractRelativeFixedField k Ω hLK' /
          abstractFixedField k Ω K') := by
  letI : (extensionSubgroup K' L hLK').Normal :=
    transferNormNaturality_intermediateExtension_normal
      K K' L hLK' hK'K
  letI : Finite
      (K'.toSubgroup ⧸ extensionSubgroup K' L hLK') :=
    FiniteGaloisSubextension.finite_extension_over_intermediate
      (hLK'.trans hK'K) hK'K hLK'
  let F := abstractFixedField k Ω K
  let E := abstractRelativeFixedField k Ω
    (hLK'.trans hK'K)
  letI : FiniteDimensional F E :=
    abstractRelativeFixedField_finiteDimensional
      k Ω K L (hLK'.trans hK'K) hKabsolute hLfinite
  letI : IsGalois F E :=
    abstractRelativeFixedField_isGalois
      k Ω K L (hLK'.trans hK'K) hLnormal
  letI : DiscreteTopology (Group.Abelianization Gal(E / F)) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  let f := abstractFixedFieldAbelianizedTransferMonoidHom
    k Ω K K' L hLK' hK'K
  exact { f with continuous_toFun := continuous_of_discreteTopology }

/-! ## Continuous norm--restriction square -/

namespace LocalFixedFieldNormRestrictionSquare

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The lower horizontal norm-residue arrow as a continuous homomorphism. -/
noncomputable def lowerNormResidueMap
    (T : LocalFixedFieldNormRestrictionSquare k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.lowerBase T.lowerAbsoluteFinite
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.lowerBase)
    (abstractFixedField k (SeparableClosure k) T.lowerBase)ˣ →ₜ*
      Group.Abelianization
        Gal(abstractRelativeFixedField k (SeparableClosure k)
            T.lowerTop_le_lowerBase /
          abstractFixedField k (SeparableClosure k) T.lowerBase) := by
  letI := T.lowerNormal
  letI := T.lowerFinite
  letI := T.lowerAbsoluteFinite
  exact abstractFixedFieldNormResidueMap
    k (SeparableClosure k)
    (localResidueDatum k) (localHenselianValuation k)
    (separableClosureUnits_isClassFormation k)
    T.lowerBase T.lowerTop T.lowerTop_le_lowerBase

/-- Forgetting continuity recovers the lower algebraic norm-residue map. -/
@[simp] theorem lowerNormResidueMap_toMonoidHom
    (T : LocalFixedFieldNormRestrictionSquare k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.lowerBase T.lowerAbsoluteFinite
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.lowerBase)
    (lowerNormResidueMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (lowerNormResidueSymbol T) := rfl

/-- The upper horizontal norm-residue arrow as a continuous homomorphism. -/
noncomputable def upperNormResidueMap
    (T : LocalFixedFieldNormRestrictionSquare k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.upperBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.upperBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.upperBase)
    (abstractFixedField k (SeparableClosure k) T.upperBase)ˣ →ₜ*
      Group.Abelianization
        Gal(abstractRelativeFixedField k (SeparableClosure k)
            T.upperTop_le_upperBase /
          abstractFixedField k (SeparableClosure k) T.upperBase) := by
  letI := T.upperNormal
  letI := T.upperFinite
  letI := upperAbsoluteFinite T
  exact abstractFixedFieldNormResidueMap
    k (SeparableClosure k)
    (localResidueDatum k) (localHenselianValuation k)
    (separableClosureUnits_isClassFormation k)
    T.upperBase T.upperTop T.upperTop_le_upperBase

/-- Forgetting continuity recovers the upper algebraic norm-residue map. -/
@[simp] theorem upperNormResidueMap_toMonoidHom
    (T : LocalFixedFieldNormRestrictionSquare k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.upperBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.upperBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.upperBase)
    (upperNormResidueMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (upperNormResidueSymbol T) := rfl

/-- The vertical ordinary norm arrow as a continuous homomorphism. -/
noncomputable def normUnitsMap
    (T : LocalFixedFieldNormRestrictionSquare k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.lowerBase T.lowerAbsoluteFinite
    letI : FiniteDimensional k
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.lowerBase)
    letI : NontriviallyNormedField
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase)
    (abstractRelativeFixedField k (SeparableClosure k)
        T.upperBase_le_lowerBase)ˣ →ₜ*
      (abstractFixedField k (SeparableClosure k) T.lowerBase)ˣ := by
  letI := T.lowerAbsoluteFinite
  letI := upperAbsoluteFinite T
  letI := T.baseFinite
  exact abstractFixedFieldNormUnitsMap
    k (SeparableClosure k)
    T.lowerBase T.upperBase T.upperBase_le_lowerBase

/-- Forgetting continuity recovers the algebraic norm on units. -/
@[simp] theorem normUnitsMap_toMonoidHom
    (T : LocalFixedFieldNormRestrictionSquare k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.lowerBase T.lowerAbsoluteFinite
    letI : FiniteDimensional k
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.lowerBase)
    letI : NontriviallyNormedField
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase)
    (normUnitsMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (normUnits T) := rfl

/-- The vertical abelianized restriction arrow as a continuous
homomorphism. -/
noncomputable def abelianizedRestrictionMap
    (T : LocalFixedFieldNormRestrictionSquare k) :=
  letI := T.lowerNormal
  letI := T.upperNormal
  letI := T.upperFinite
  letI := upperAbsoluteFinite T
  abstractFixedFieldAbelianizedRestrictionMap
    k (SeparableClosure k)
    T.lowerBase T.upperBase T.lowerTop T.upperTop
    T.lowerTop_le_lowerBase T.upperTop_le_upperBase
    T.upperBase_le_lowerBase T.upperTop_le_lowerTop

/-- Forgetting continuity recovers algebraic abelianized restriction. -/
@[simp] theorem abelianizedRestrictionMap_toMonoidHom
    (T : LocalFixedFieldNormRestrictionSquare k) :
    (abelianizedRestrictionMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (abelianizedRestriction T) := rfl

/-- Norm--restriction naturality as a commuting square of continuous
homomorphisms. -/
theorem norm_restriction_commutes_continuous
    (T : LocalFixedFieldNormRestrictionSquare k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.lowerBase T.lowerAbsoluteFinite
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.upperBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
    letI : FiniteDimensional k
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.lowerBase)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.upperBase) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.upperBase)
    letI : NontriviallyNormedField
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase) :=
      finiteExtensionSpectralNormedField k
        (abstractRelativeFixedField k (SeparableClosure k)
          T.upperBase_le_lowerBase)
    (abelianizedRestrictionMap T).comp (upperNormResidueMap T) =
      (lowerNormResidueMap T).comp (normUnitsMap T) := by
  let : FiniteDimensional k
      (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
    abstractFixedField_finiteDimensional
      k (SeparableClosure k) T.lowerBase T.lowerAbsoluteFinite
  let : FiniteDimensional k
      (abstractFixedField k (SeparableClosure k) T.upperBase) :=
    abstractFixedField_finiteDimensional
      k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
  let : FiniteDimensional k
      (abstractRelativeFixedField k (SeparableClosure k)
        T.upperBase_le_lowerBase) :=
    abstractFixedField_finiteDimensional
      k (SeparableClosure k) T.upperBase (upperAbsoluteFinite T)
  let : NontriviallyNormedField
      (abstractFixedField k (SeparableClosure k) T.lowerBase) :=
    finiteExtensionSpectralNormedField k
      (abstractFixedField k (SeparableClosure k) T.lowerBase)
  let : NontriviallyNormedField
      (abstractFixedField k (SeparableClosure k) T.upperBase) :=
    finiteExtensionSpectralNormedField k
      (abstractFixedField k (SeparableClosure k) T.upperBase)
  let : NontriviallyNormedField
      (abstractRelativeFixedField k (SeparableClosure k)
        T.upperBase_le_lowerBase) :=
    finiteExtensionSpectralNormedField k
      (abstractRelativeFixedField k (SeparableClosure k)
        T.upperBase_le_lowerBase)
  apply ContinuousMonoidHom.ext
  intro x
  change Additive.toMul
      (abelianizedRestriction T
        (upperNormResidueSymbol T (Additive.ofMul x))) =
    Additive.toMul
      (lowerNormResidueSymbol T
        (normUnits T (Additive.ofMul x)))
  exact congrArg Additive.toMul
    (DFunLike.congr_fun (norm_restriction_commutes T)
      (Additive.ofMul x))

end LocalFixedFieldNormRestrictionSquare

/-! ## Continuous transfer--inclusion square -/

namespace LocalFixedFieldTransferTower

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- The total horizontal norm-residue arrow as a continuous homomorphism. -/
noncomputable def baseNormResidueMap
    (T : LocalFixedFieldTransferTower k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.base) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.base T.baseAbsoluteFinite
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.base) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.base)
    (abstractFixedField k (SeparableClosure k) T.base)ˣ →ₜ*
      Group.Abelianization
        Gal(abstractRelativeFixedField k (SeparableClosure k)
            (T.top_le_intermediate.trans T.intermediate_le_base) /
          abstractFixedField k (SeparableClosure k) T.base) := by
  letI := T.totalNormal
  letI := T.totalFinite
  letI := T.baseAbsoluteFinite
  exact abstractFixedFieldNormResidueMap
    k (SeparableClosure k)
    (localResidueDatum k) (localHenselianValuation k)
    (separableClosureUnits_isClassFormation k)
    T.base T.top
    (T.top_le_intermediate.trans T.intermediate_le_base)

/-- Forgetting continuity recovers the total algebraic norm-residue map. -/
@[simp] theorem baseNormResidueMap_toMonoidHom
    (T : LocalFixedFieldTransferTower k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.base) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.base T.baseAbsoluteFinite
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.base) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.base)
    (baseNormResidueMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (baseNormResidueSymbol T) := rfl

/-- The intermediate horizontal norm-residue arrow as a continuous
homomorphism. -/
noncomputable def intermediateNormResidueMap
    (T : LocalFixedFieldTransferTower k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.intermediate
          (intermediateAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.intermediate)
    (abstractFixedField k (SeparableClosure k) T.intermediate)ˣ →ₜ*
      Group.Abelianization
        Gal(abstractRelativeFixedField k (SeparableClosure k)
            T.top_le_intermediate /
          abstractFixedField k (SeparableClosure k) T.intermediate) := by
  letI := intermediateNormal T
  letI := intermediateFinite T
  letI := intermediateAbsoluteFinite T
  exact abstractFixedFieldNormResidueMap
    k (SeparableClosure k)
    (localResidueDatum k) (localHenselianValuation k)
    (separableClosureUnits_isClassFormation k)
    T.intermediate T.top T.top_le_intermediate

/-- Forgetting continuity recovers the intermediate norm-residue map. -/
@[simp] theorem intermediateNormResidueMap_toMonoidHom
    (T : LocalFixedFieldTransferTower k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.intermediate
          (intermediateAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.intermediate)
    (intermediateNormResidueMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (intermediateNormResidueSymbol T) := rfl

/-- The vertical inclusion of fixed-field units as a continuous
homomorphism. -/
noncomputable def unitsInclusionMap
    (T : LocalFixedFieldTransferTower k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.base) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.base T.baseAbsoluteFinite
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.intermediate
          (intermediateAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.base) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.base)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.intermediate)
    (abstractFixedField k (SeparableClosure k) T.base)ˣ →ₜ*
      (abstractFixedField k (SeparableClosure k) T.intermediate)ˣ := by
  letI := T.baseAbsoluteFinite
  letI := intermediateAbsoluteFinite T
  exact abstractFixedFieldUnitsInclusionMap
    k (SeparableClosure k)
    T.base T.intermediate T.intermediate_le_base

/-- Forgetting continuity recovers algebraic inclusion of fixed-field units. -/
@[simp] theorem unitsInclusionMap_toMonoidHom
    (T : LocalFixedFieldTransferTower k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.base) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.base T.baseAbsoluteFinite
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.intermediate
          (intermediateAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.base) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.base)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.intermediate)
    (unitsInclusionMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (unitsInclusion T) := rfl

/-- The vertical abelianized transfer arrow as a continuous homomorphism. -/
noncomputable def abelianizedTransferMap
    (T : LocalFixedFieldTransferTower k) :=
  letI := T.totalNormal
  letI := T.totalFinite
  letI := T.baseAbsoluteFinite
  abstractFixedFieldAbelianizedTransferMap
    k (SeparableClosure k)
    T.base T.intermediate T.top
    T.top_le_intermediate T.intermediate_le_base

/-- Forgetting continuity recovers algebraic abelianized transfer. -/
@[simp] theorem abelianizedTransferMap_toMonoidHom
    (T : LocalFixedFieldTransferTower k) :
    (abelianizedTransferMap T).toMonoidHom =
      MonoidHom.toAdditive.symm (abelianizedTransfer T) := rfl

/-- Transfer--inclusion naturality as a commuting square of continuous
homomorphisms. -/
theorem transfer_inclusion_commutes_continuous
    (T : LocalFixedFieldTransferTower k) :
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.base) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.base T.baseAbsoluteFinite
    letI : FiniteDimensional k
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      abstractFixedField_finiteDimensional
        k (SeparableClosure k) T.intermediate
          (intermediateAbsoluteFinite T)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.base) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.base)
    letI : NontriviallyNormedField
        (abstractFixedField k (SeparableClosure k) T.intermediate) :=
      finiteExtensionSpectralNormedField k
        (abstractFixedField k (SeparableClosure k) T.intermediate)
    (abelianizedTransferMap T).comp (baseNormResidueMap T) =
      (intermediateNormResidueMap T).comp (unitsInclusionMap T) := by
  let : FiniteDimensional k
      (abstractFixedField k (SeparableClosure k) T.base) :=
    abstractFixedField_finiteDimensional
      k (SeparableClosure k) T.base T.baseAbsoluteFinite
  let : FiniteDimensional k
      (abstractFixedField k (SeparableClosure k) T.intermediate) :=
    abstractFixedField_finiteDimensional
      k (SeparableClosure k) T.intermediate
        (intermediateAbsoluteFinite T)
  let : NontriviallyNormedField
      (abstractFixedField k (SeparableClosure k) T.base) :=
    finiteExtensionSpectralNormedField k
      (abstractFixedField k (SeparableClosure k) T.base)
  let : NontriviallyNormedField
      (abstractFixedField k (SeparableClosure k) T.intermediate) :=
    finiteExtensionSpectralNormedField k
      (abstractFixedField k (SeparableClosure k) T.intermediate)
  apply ContinuousMonoidHom.ext
  intro x
  change Additive.toMul
      (abelianizedTransfer T
        (baseNormResidueSymbol T (Additive.ofMul x))) =
    Additive.toMul
      (intermediateNormResidueSymbol T
        (unitsInclusion T (Additive.ofMul x)))
  exact congrArg Additive.toMul
    (DFunLike.congr_fun (transfer_inclusion_commutes T)
      (Additive.ofMul x))

end LocalFixedFieldTransferTower

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.FiniteUnramifiedField
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The standard finite unramified local extension

The abstract local class formation already constructs, for every positive
`d`, a canonical finite unramified abelian subextension of the local absolute
Galois group.  This file takes its actual fixed field in the chosen separable
closure and equips that field with the existing spectral local-field
structure.

No second Frobenius is introduced.  The canonical lift on this field is the
existing `arithmeticFrobeniusOfUnramifiedValuation`.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open ClassFormation LocalFieldTheory

/-- The actual fixed field of the canonical degree-`d` unramified factor. -/
abbrev localFiniteUnramifiedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    IntermediateField K (SeparableClosure K) :=
  abstractFixedField K (SeparableClosure K)
    (localFiniteUnramifiedAbelianSubextension K d hd).field

/-- The standard unramified fixed field is finite over its base. -/
noncomputable instance localFiniteUnramifiedField_finiteDimensional
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    FiniteDimensional K (localFiniteUnramifiedField K d hd) :=
  abstractFixedField_finiteDimensional K (SeparableClosure K)
    (localFiniteUnramifiedAbelianSubextension K d hd).field
    (finiteAbelianSubextension_finite_over_absoluteBase K
      (localFiniteUnramifiedAbelianSubextension K d hd))

/-- The standard unramified fixed field is abelian Galois over its base. -/
noncomputable instance localFiniteUnramifiedField_isAbelianGalois
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    IsAbelianGalois K (localFiniteUnramifiedField K d hd) :=
  finiteAbelianSubextension_fixedField_isAbelianGalois K
    (localFiniteUnramifiedAbelianSubextension K d hd)

/-- The canonical spectral norm on the standard unramified fixed field. -/
noncomputable instance localFiniteUnramifiedField_nontriviallyNormedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    NontriviallyNormedField (localFiniteUnramifiedField K d hd) :=
  finiteExtensionSpectralNormedField K
    (localFiniteUnramifiedField K d hd)

/-- The valuation relation induced by the canonical spectral norm. -/
noncomputable instance localFiniteUnramifiedField_valuativeRel
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    ValuativeRel (localFiniteUnramifiedField K d hd) :=
  finiteExtensionSpectralValuativeRel K
    (localFiniteUnramifiedField K d hd)

/-- A standard finite unramified fixed field is again a local field. -/
noncomputable instance localFiniteUnramifiedField_isNonarchimedeanLocalField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    IsNonarchimedeanLocalField (localFiniteUnramifiedField K d hd) :=
  finiteExtensionSpectralIsNonarchimedeanLocalField K
    (localFiniteUnramifiedField K d hd)

/-- The spectral valuation is the extension of the valuation on `K`. -/
noncomputable instance localFiniteUnramifiedField_valuationHasExtension
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation (localFiniteUnramifiedField K d hd)) :=
  finiteExtensionSpectralValuation_hasExtension K
    (localFiniteUnramifiedField K d hd)

/-- The fixed field has the degree prescribed by the abstract unramified
factor. -/
theorem localFiniteUnramifiedField_finrank
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    Module.finrank K (localFiniteUnramifiedField K d hd) = d := by
  let G := intrinsicAbsoluteGalois K
  let D := localResidueDatum K
  let B : FiniteAbstractField G :=
    intrinsicFiniteAbstractBase K
  let Bresidue := B.toFiniteResidueAbstractField D
  let U := localFiniteUnramifiedAbelianSubextension K d hd
  have hdegree :
      (U.toFiniteGaloisExtension.toFiniteAbstractExtension.degree : ℕ) = d := by
    have h := D.finiteUnramifiedExtension_degree Bresidue d hd
    change
      (U.toFiniteGaloisExtension.toFiniteAbstractExtension.degree : ℕ) = d at h
    exact h
  calc
    Module.finrank K (localFiniteUnramifiedField K d hd) =
        (abstractFixedField K (SeparableClosure K)
          U.field).fixingSubgroup.index :=
      IntermediateField.finrank_eq_fixingSubgroup_index
        (F := K) (SeparableClosure K)
        (abstractFixedField K (SeparableClosure K) U.field)
    _ = U.field.toSubgroup.index := by
      rw [InfiniteGalois.fixingSubgroup_fixedField U.field]
    _ = (CyclicCohomology.extensionSubgroup
          (intrinsicAbstractBase K) U.field U.below).index := by
      change U.field.toSubgroup.index =
        (U.field.toSubgroup.subgroupOf
          (intrinsicAbstractBase K).toSubgroup).index
      rw [show (intrinsicAbstractBase K).toSubgroup = ⊤ by
        simpa [G] using congrArg ClosedSubgroup.toSubgroup
          (closedFixingSubgroup_bot_eq_baseField K (SeparableClosure K))]
      rw [← Subgroup.relIndex_top_right]
      rfl
    _ = (U.toFiniteGaloisExtension.toFiniteAbstractExtension.degree : ℕ) :=
      U.toFiniteGaloisExtension.toFiniteAbstractExtension.extensionSubgroup_index_eq_degree
    _ = d := hdegree

/-- The literal residue extension of the standard fixed field also has
degree `d`. -/
theorem localFiniteUnramifiedField_residue_finrank
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    @Module.finrank 𝓀[K]
      𝓀[localFiniteUnramifiedField K d hd] _ _
        (IsLocalRing.ResidueField.instModule
          (R := 𝒪[K])
          (S := 𝒪[localFiniteUnramifiedField K d hd])) = d := by
  let G := intrinsicAbsoluteGalois K
  let D := localResidueDatum K
  let B : FiniteAbstractField G :=
    intrinsicFiniteAbstractBase K
  let Bresidue := B.toFiniteResidueAbstractField D
  let U := localFiniteUnramifiedAbelianSubextension K d hd
  let H : FiniteAbstractField G :=
    ⟨U.field, finiteAbelianSubextension_finite_over_absoluteBase K U⟩
  let EU : FiniteAbstractFieldExtension G :=
    { field := H
      base := B
      below := U.below
      finiteQuotient := U.finite }
  have hrelative : (EU.residueDegree D : ℕ) = d := by
    have h := D.finiteUnramifiedExtension_residueDegree Bresidue d hd
    change (EU.residueDegree D : ℕ) = d at h
    exact h
  have hbase : (B.residueDegree D : ℕ) = 1 := by
    exact intrinsicFiniteAbstractBase_residueDegree_eq_one K
  have habsolute : (H.residueDegree D : ℕ) = d := by
    let ER := EU.toFiniteResidueAbstractExtension D
    have htower := ER.residueDegree_mul_absoluteResidueDegree D
    change
      (EU.residueDegree D : ℕ) * (B.residueDegree D : ℕ) =
        (H.residueDegree D : ℕ) at htower
    rw [hrelative, hbase, mul_one] at htower
    exact htower.symm
  have hcomparison :=
    localResidueDatum_residueDegree_eq_residueFinrank K H
  change
    (H.residueDegree D : ℕ) =
      @Module.finrank 𝓀[K]
        𝓀[localFiniteUnramifiedField K d hd] _ _
          (IsLocalRing.ResidueField.instModule
            (R := 𝒪[K])
            (S := 𝒪[localFiniteUnramifiedField K d hd])) at hcomparison
  exact hcomparison.symm.trans habsolute

/-- The standard fixed field is unramified for the actual local valuations. -/
noncomputable instance localFiniteUnramifiedField_isUnramifiedValuedExtension
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K
      (localFiniteUnramifiedField K d hd) where
  maximalIdeal_ramificationIdx_eq_one := by
    have hfund :=
      maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank K
        (localFiniteUnramifiedField K d hd)
    have hmax : (𝓂[K] : Ideal 𝒪[K]) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField
        (IsLocalRing.maximalIdeal.isMaximal 𝒪[K])
        (IsDiscreteValuationRing.not_isField 𝒪[K])
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hmax,
      localFiniteUnramifiedField_residue_finrank K d hd,
      localFiniteUnramifiedField_finrank K d hd] at hfund
    apply Nat.eq_of_mul_eq_mul_right hd
    simpa only [one_mul] using hfund

/-- On the standard degree-`d` fixed field, the existing arithmetic
Frobenius has order exactly `d`. -/
theorem localFiniteUnramifiedField_arithmeticFrobenius_order
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (d : ℕ) (hd : 0 < d) :
    orderOf
        (arithmeticFrobeniusOfUnramifiedValuation K
          (localFiniteUnramifiedField K d hd)) =
      d := by
  rw [orderOf_arithmeticFrobeniusOfUnramifiedValuation,
    localFiniteUnramifiedField_finrank K d hd]

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.LubinTateUniformizerDiagonal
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
# The unramified--Lubin--Tate diagonal field for an explicit uniformizer

This module constructs the diagonal descent field attached to an arbitrary
explicit uniformizer.  The unramified factor has the exact order of the inverse
finite Lubin--Tate unit action.  Arithmetic Frobenius on that factor and the
inverse unit action on the Lubin--Tate level therefore glue to one automorphism
of their compositum.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.IsNonarchimedeanLocalField
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open LubinTate

theorem explicitLocalCompleteDVFValuation_hasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    (LocalFieldTheory.localCompleteDVF K).valuation.HasExtension
      (LocalFieldTheory.localCompleteDVF L).valuation := by
  apply Valuation.HasExtension.ofComapInteger
  ext x
  change
    ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
  exact Valuation.HasExtension.val_map_le_one_iff
    (ValuativeRel.valuation K) (ValuativeRel.valuation L) x

/-- With its spectral valuation, the finite Lubin--Tate level attached to an
explicit uniformizer has residue degree one over the local base field. -/
theorem lubinTateLevel_spectral_inertiaDeg_eq_one
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) :
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : NontriviallyNormedField T :=
      finiteExtensionSpectralNormedField K T
    letI : ValuativeRel T :=
      finiteExtensionSpectralValuativeRel K T
    letI : IsNonarchimedeanLocalField T :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K T
    letI : Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation T) :=
      finiteExtensionSpectralValuation_hasExtension K T
    letI :
        (LocalFieldTheory.localCompleteDVF K).valuation.HasExtension
          (LocalFieldTheory.localCompleteDVF T).valuation :=
      explicitLocalCompleteDVFValuation_hasExtension K T
    (LocalFieldTheory.localCompleteDVF T).maximalIdeal.inertiaDeg
      (LocalFieldTheory.localCompleteDVF K).valuationSubring = 1 := by
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : NontriviallyNormedField T :=
    finiteExtensionSpectralNormedField K T
  let : ValuativeRel T :=
    finiteExtensionSpectralValuativeRel K T
  let : IsNonarchimedeanLocalField T :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K T
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation T) :=
    finiteExtensionSpectralValuation_hasExtension K T
  let base := (standardLocalField K).toCompleteDVF
  let chosen := standardLubinTateLevelCompleteDVF hπ n
  let spectral := LocalFieldTheory.localCompleteDVF T
  let : base.valuation.HasExtension spectral.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension K T
  have hValuationRing :
      chosen.valuation.valuationSubring =
        spectral.valuation.valuationSubring :=
    valuationSubring_eq_of_finite_separable base chosen spectral.valuation
  have hdegree :
      degree base.toDVF chosen.toDVF =
        ramificationIndex base.toDVF chosen.toDVF *
          residueDegree base.toDVF chosen.toDVF :=
    standardLubinTateLevelCompleteDVF_fundamentalIdentity hπ n
  have hramification :
      ramificationIndex base.toDVF chosen.toDVF =
        degree base.toDVF chosen.toDVF :=
    standardLubinTateLevel_ramificationIndex_eq_degree hπ n
  have hdegreePos : 0 < degree base.toDVF chosen.toDVF := by
    change 0 < Module.finrank K T
    exact Module.finrank_pos
  have hresidue :
      residueDegree base.toDVF chosen.toDVF = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hdegreePos
    simpa [hramification] using hdegree.symm
  change chosen.maximalIdeal.inertiaDeg base.valuationSubring = 1 at hresidue
  let e : chosen.valuationSubring ≃ₐ[base.valuationSubring]
      spectral.valuationSubring :=
    { toFun := fun x => ⟨x.val, by
        rw [← hValuationRing]
        exact x.property⟩
      invFun := fun x => ⟨x.val, by
        rw [hValuationRing]
        exact x.property⟩
      left_inv := fun x => by
        apply Subtype.ext
        rfl
      right_inv := fun x => by
        apply Subtype.ext
        rfl
      map_mul' := fun x y => by
        apply Subtype.ext
        rfl
      map_add' := fun x y => by
        apply Subtype.ext
        rfl
      commutes' := fun x => by
        apply Subtype.ext
        rfl }
  have hmap :
      chosen.maximalIdeal.map e = spectral.maximalIdeal :=
    IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv
  have hinertia :
      spectral.maximalIdeal.inertiaDeg base.valuationSubring =
        chosen.maximalIdeal.inertiaDeg base.valuationSubring := by
    rw [Ideal.inertiaDeg_eq_of_isMaximal base.maximalIdeal spectral.maximalIdeal,
      Ideal.inertiaDeg_eq_of_isMaximal base.maximalIdeal chosen.maximalIdeal]
    exact
      (Ideal.Quotient.algEquivOfEqMap base.maximalIdeal e
        hmap.symm).toLinearEquiv.finrank_eq.symm
  change spectral.maximalIdeal.inertiaDeg base.valuationSubring = 1
  exact hinertia.trans hresidue

private theorem explicitLocalCompleteDVF_ramificationIdx_eq_one_of_top
    (K M U : Type) [Field K] [Field M] [Field U]
    [Algebra K M] [Algebra K U] [Algebra M U] [IsScalarTower K M U]
    (base : CompleteDVF K) (middle : CompleteDVF M)
    (total : CompleteDVF U)
    [base.valuation.HasExtension middle.valuation]
    [base.valuation.HasExtension total.valuation]
    [middle.valuation.HasExtension total.valuation]
    [FiniteDimensional M U] [Algebra.IsSeparable M U]
    (htop :
      total.maximalIdeal.ramificationIdx base.valuationSubring = 1) :
    middle.maximalIdeal.ramificationIdx base.valuationSubring = 1 := by
  let : IsScalarTower base.valuationSubring middle.valuationSubring
      total.valuationSubring :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      change
        algebraMap K U (x : K) =
          algebraMap M U (algebraMap K M (x : K))
      exact IsScalarTower.algebraMap_apply K M U (x : K))
  let : Algebra middle.valuationSubring U :=
    ((algebraMap total.valuationSubring U).comp
      (algebraMap middle.valuationSubring total.valuationSubring)).toAlgebra
  let : IsScalarTower middle.valuationSubring
      total.valuationSubring U :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite middle.valuationSubring
      total.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable middle total
  let : Module.IsTorsionFree middle.valuationSubring
      total.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      middle total
  let : Module.Free middle.valuationSubring
      total.valuationSubring :=
    Module.free_of_finite_type_torsion_free'
  have hdiv :
      middle.maximalIdeal.ramificationIdx base.valuationSubring ∣
        total.maximalIdeal.ramificationIdx base.valuationSubring :=
    middle.maximalIdeal.ramificationIdx_below_dvd total.maximalIdeal
  rw [htop] at hdiv
  exact Nat.eq_one_of_dvd_one hdiv

private theorem
    localFiniteUnramifiedField_inf_lubinTateLevelField_ramificationIdx
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (d : ℕ) (hd : 0 < d) (n : ℕ) :
    let U := localFiniteUnramifiedField K d hd
    let T := standardLubinTateLevelField hπ n
    let M := U ⊓ T
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : FiniteDimensional K M :=
      FiniteDimensional.of_injective
        (M.inclusion (show M ≤ U from inf_le_left)).toLinearMap
        (M.inclusion (show M ≤ U from inf_le_left)).injective
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField K M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel K M
    letI : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K M
    letI : Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension K M
    let base := LocalFieldTheory.localCompleteDVF K
    let middle := LocalFieldTheory.localCompleteDVF M
    letI : base.valuation.HasExtension middle.valuation :=
      explicitLocalCompleteDVFValuation_hasExtension K M
    middle.maximalIdeal.ramificationIdx base.valuationSubring = 1 := by
  let U := localFiniteUnramifiedField K d hd
  let T := standardLubinTateLevelField hπ n
  let M := U ⊓ T
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : FiniteDimensional K M :=
    FiniteDimensional.of_injective
      (M.inclusion (show M ≤ U from inf_le_left)).toLinearMap
      (M.inclusion (show M ≤ U from inf_le_left)).injective
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField K M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel K M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K M
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension K M
  let : Algebra M U :=
    (M.inclusion (show M ≤ U from inf_le_left)).toRingHom.toAlgebra
  let : IsScalarTower K M U :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Valuation.HasExtension (ValuativeRel.valuation M)
      (ValuativeRel.valuation U) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower K M U
  let : FiniteDimensional M U :=
    FiniteDimensional.right K M U
  let : Algebra.IsSeparable M U :=
    Algebra.isSeparable_tower_top_of_isSeparable
      (F := K) (L := M) (E := U)
  let base := LocalFieldTheory.localCompleteDVF K
  let middle := LocalFieldTheory.localCompleteDVF M
  let unramified := LocalFieldTheory.localCompleteDVF U
  let : base.valuation.HasExtension middle.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension K M
  let : base.valuation.HasExtension unramified.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension K U
  let : middle.valuation.HasExtension unramified.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension M U
  have hramificationUnramified :
      unramified.maximalIdeal.ramificationIdx base.valuationSubring = 1 := by
    change
      (IsLocalRing.maximalIdeal
          (ValuativeRel.valuation U).integer).ramificationIdx
        (ValuativeRel.valuation K).integer = 1
    exact unramifiedValuation_ramificationIdx_eq_one K U
  exact explicitLocalCompleteDVF_ramificationIdx_eq_one_of_top
    K M U base middle unramified hramificationUnramified

private theorem
    localFiniteUnramifiedField_inf_lubinTateLevelField_inertiaDeg
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (d : ℕ) (hd : 0 < d) (n : ℕ) :
    let U := localFiniteUnramifiedField K d hd
    let T := standardLubinTateLevelField hπ n
    let M := U ⊓ T
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    letI : FiniteDimensional K M :=
      FiniteDimensional.of_injective
        (M.inclusion (show M ≤ U from inf_le_left)).toLinearMap
        (M.inclusion (show M ≤ U from inf_le_left)).injective
    letI : NontriviallyNormedField M :=
      finiteExtensionSpectralNormedField K M
    letI : ValuativeRel M :=
      finiteExtensionSpectralValuativeRel K M
    letI : IsNonarchimedeanLocalField M :=
      finiteExtensionSpectralIsNonarchimedeanLocalField K M
    letI : Valuation.HasExtension (ValuativeRel.valuation K)
        (ValuativeRel.valuation M) :=
      finiteExtensionSpectralValuation_hasExtension K M
    let base := LocalFieldTheory.localCompleteDVF K
    let middle := LocalFieldTheory.localCompleteDVF M
    letI : base.valuation.HasExtension middle.valuation :=
      explicitLocalCompleteDVFValuation_hasExtension K M
    middle.maximalIdeal.inertiaDeg base.valuationSubring = 1 := by
  let U := localFiniteUnramifiedField K d hd
  let T := standardLubinTateLevelField hπ n
  let M := U ⊓ T
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : FiniteDimensional K M :=
    FiniteDimensional.of_injective
      (M.inclusion (show M ≤ U from inf_le_left)).toLinearMap
      (M.inclusion (show M ≤ U from inf_le_left)).injective
  let : NontriviallyNormedField T :=
    finiteExtensionSpectralNormedField K T
  let : ValuativeRel T :=
    finiteExtensionSpectralValuativeRel K T
  let : IsNonarchimedeanLocalField T :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K T
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation T) :=
    finiteExtensionSpectralValuation_hasExtension K T
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField K M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel K M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K M
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension K M
  let : Algebra M T :=
    (M.inclusion (show M ≤ T from inf_le_right)).toRingHom.toAlgebra
  let : IsScalarTower K M T :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Valuation.HasExtension (ValuativeRel.valuation M)
      (ValuativeRel.valuation T) :=
    finiteExtensionSpectralValuation_hasExtension_of_tower K M T
  let base := LocalFieldTheory.localCompleteDVF K
  let middle := LocalFieldTheory.localCompleteDVF M
  let total := LocalFieldTheory.localCompleteDVF T
  let : base.valuation.HasExtension middle.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension K M
  let : base.valuation.HasExtension total.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension K T
  let : middle.valuation.HasExtension total.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension M T
  let : IsScalarTower base.valuationSubring middle.valuationSubring
      total.valuationSubring :=
    IsScalarTower.of_algebraMap_eq' rfl
  have htotal :
      total.maximalIdeal.inertiaDeg base.valuationSubring = 1 := by
    exact lubinTateLevel_spectral_inertiaDeg_eq_one K hπ n
  have hinertiaDvd :
      middle.maximalIdeal.inertiaDeg base.valuationSubring ∣
        total.maximalIdeal.inertiaDeg base.valuationSubring :=
    middle.maximalIdeal.inertiaDeg_below_dvd total.maximalIdeal
  rw [htotal] at hinertiaDvd
  exact Nat.eq_one_of_dvd_one hinertiaDvd

/-- A canonical finite unramified field and the Lubin--Tate level attached to
an explicit uniformizer have trivial intersection in the chosen separable
closure. -/
theorem localFiniteUnramifiedField_inf_lubinTateLevelField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (d : ℕ) (hd : 0 < d) (n : ℕ) :
    localFiniteUnramifiedField K d hd ⊓
        standardLubinTateLevelField hπ n =
      ⊥ := by
  let U := localFiniteUnramifiedField K d hd
  let T := standardLubinTateLevelField hπ n
  let M := U ⊓ T
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : FiniteDimensional K M :=
    FiniteDimensional.of_injective
      (M.inclusion (show M ≤ U from inf_le_left)).toLinearMap
      (M.inclusion (show M ≤ U from inf_le_left)).injective
  let : NontriviallyNormedField M :=
    finiteExtensionSpectralNormedField K M
  let : ValuativeRel M :=
    finiteExtensionSpectralValuativeRel K M
  let : IsNonarchimedeanLocalField M :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K M
  let : Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation M) :=
    finiteExtensionSpectralValuation_hasExtension K M
  let base := LocalFieldTheory.localCompleteDVF K
  let middle := LocalFieldTheory.localCompleteDVF M
  let : base.valuation.HasExtension middle.valuation :=
    explicitLocalCompleteDVFValuation_hasExtension K M
  have hramificationMiddle :
      middle.maximalIdeal.ramificationIdx base.valuationSubring = 1 := by
    exact
      localFiniteUnramifiedField_inf_lubinTateLevelField_ramificationIdx
        K hπ d hd n
  have hinertiaMiddle :
      middle.maximalIdeal.inertiaDeg base.valuationSubring = 1 := by
    exact
      localFiniteUnramifiedField_inf_lubinTateLevelField_inertiaDeg
        K hπ d hd n
  let : Module.Finite base.valuationSubring middle.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable base middle
  let : Module.IsTorsionFree base.valuationSubring
      middle.valuationSubring :=
    moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      base middle
  let : Module.Free base.valuationSubring middle.valuationSubring :=
    Module.free_of_finite_type_torsion_free'
  have hbaseMaximalIdeal_ne :
      (base.maximalIdeal : Ideal base.valuationSubring) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (IsLocalRing.maximalIdeal.isMaximal base.valuationSubring)
      (IsDiscreteValuationRing.not_isField base.valuationSubring)
  have hdegree :=
    maximalIdeal_ramificationIdx_mul_inertiaDeg_eq_finrank K M
  change
    base.maximalIdeal.ramificationIdx' middle.maximalIdeal *
        middle.maximalIdeal.inertiaDeg base.valuationSubring =
      Module.finrank K M at hdegree
  rw [Ideal.ramificationIdx'_eq_ramificationIdx
      base.maximalIdeal middle.maximalIdeal hbaseMaximalIdeal_ne,
    hramificationMiddle, hinertiaMiddle, one_mul] at hdegree
  change M = ⊥
  exact IntermediateField.finrank_eq_one_iff.mp hdegree.symm

/-- A canonical finite unramified field is linearly disjoint from the finite
Lubin--Tate level attached to an explicit uniformizer. -/
theorem localFiniteUnramifiedField_linearDisjoint_lubinTateLevelField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (d : ℕ) (hd : 0 < d) (n : ℕ) :
    (localFiniteUnramifiedField K d hd).LinearDisjoint
      (standardLubinTateLevelField hπ n) := by
  let : FiniteDimensional K (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  apply IntermediateField.LinearDisjoint.of_inf_eq_bot
  exact localFiniteUnramifiedField_inf_lubinTateLevelField
    K hπ d hd n

/-- The compositum on which arithmetic Frobenius and the inverse unit action
for an explicit uniformizer are combined.  The unramified degree is exactly
the order of the unit action. -/
abbrev lubinTateUniformizerDiagonalCompositumField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    IntermediateField K (SeparableClosure K) :=
  let T := standardLubinTateLevelField hπ n
  letI : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let σ : Gal(T / K) :=
    (standardLubinTateUnitParameterEquivGal
      (standardLocalField K) hπ n
      (standardLubinTateUnitParameterClass
        (standardLocalField K) n u))⁻¹
  let d := orderOf σ
  localFiniteUnramifiedField K d (orderOf_pos σ) ⊔ T

/-- The explicit-uniformizer diagonal compositum is finite over the base
field. -/
theorem lubinTateUniformizerDiagonalCompositumField_finiteDimensional
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    FiniteDimensional K
      (lubinTateUniformizerDiagonalCompositumField K hπ n u) := by
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let σ : Gal(T / K) :=
    (standardLubinTateUnitParameterEquivGal
      (standardLocalField K) hπ n
      (standardLubinTateUnitParameterClass
        (standardLocalField K) n u))⁻¹
  let d := orderOf σ
  let hd : 0 < d := orderOf_pos σ
  let U := localFiniteUnramifiedField K d hd
  let C := U ⊔ T
  change FiniteDimensional K C
  exact U.finiteDimensional_sup T

/-- The explicit-uniformizer diagonal compositum is Galois over the base
field. -/
theorem lubinTateUniformizerDiagonalCompositumField_isGalois
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    IsGalois K
      (lubinTateUniformizerDiagonalCompositumField K hπ n u) := by
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let σ : Gal(T / K) :=
    (standardLubinTateUnitParameterEquivGal
      (standardLocalField K) hπ n
      (standardLubinTateUnitParameterClass
        (standardLocalField K) n u))⁻¹
  let d := orderOf σ
  let hd : 0 < d := orderOf_pos σ
  let U := localFiniteUnramifiedField K d hd
  let C := U ⊔ T
  let : IsGalois K U := inferInstance
  let : IsGalois K T :=
    standardLubinTateLevelField_isGalois
      (F := standardLocalField K) hπ n
  let : Algebra.IsSeparable K C := inferInstance
  change IsGalois K C
  exact
    { to_isSeparable := inferInstance
      to_normal := inferInstance }

private theorem explicitRestrictNormalHom_toAlgAut_eq_one
    (K C : Type) [Field K] [Field C] [Algebra K C]
    (B : IntermediateField K C) [Normal K B]
    (δ : Gal(C / B)) :
    AlgEquiv.restrictNormalHom B
        (MulSemiringAction.toAlgAut Gal(C / B) K C δ) =
      1 := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [AlgEquiv.restrictNormalHom_apply]
  exact δ.commutes x

private theorem explicitRestrictNormalHom_mul_inv_eq_one
    (K C : Type) [Field K] [Field C] [Algebra K C]
    (A : IntermediateField K C) [Normal K A]
    (σ τ : Gal(C / K)) (ρ : Gal(A / K))
    (hσ : AlgEquiv.restrictNormalHom A σ = ρ)
    (hτ : AlgEquiv.restrictNormalHom A τ = ρ) :
    AlgEquiv.restrictNormalHom A (σ * τ⁻¹) = 1 := by
  rw [map_mul_inv, hσ, hτ, mul_inv_cancel]

private theorem explicit_mem_fixingSubgroup_of_restrictNormalHom_eq_one
    (K C : Type) [Field K] [Field C] [Algebra K C]
    (A : IntermediateField K C) [Normal K A]
    (σ : Gal(C / K))
    (hσ : AlgEquiv.restrictNormalHom A σ = 1) :
    σ ∈ A.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let y : A := ⟨x, hx⟩
  have hy := congrArg (fun τ : Gal(A / K) => τ y) hσ
  have hyval := congrArg Subtype.val hy
  rw [AlgEquiv.restrictNormalHom_apply] at hyval
  simpa [y] using hyval

private theorem explicit_eq_one_of_mem_fixingSubgroup_of_sup_eq_top
    (K C : Type) [Field K] [Field C] [Algebra K C]
    (A B : IntermediateField K C) (σ : Gal(C / K))
    (hA : σ ∈ A.fixingSubgroup) (hB : σ ∈ B.fixingSubgroup)
    (hSup : A ⊔ B = ⊤) :
    σ = 1 := by
  have hFixSup : σ ∈ (A ⊔ B).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨hA, hB⟩
  rw [hSup, IntermediateField.fixingSubgroup_top] at hFixSup
  exact Subgroup.mem_bot.mp hFixSup

private theorem explicitAlgEquiv_eq_of_restrict_eq_of_sup_eq_top
    (K C : Type) [Field K] [Field C] [Algebra K C]
    (A B : IntermediateField K C) [Normal K A] [Normal K B]
    (σ τ : Gal(C / K))
    (hA : AlgEquiv.restrictNormalHom A σ =
      AlgEquiv.restrictNormalHom A τ)
    (hB : AlgEquiv.restrictNormalHom B σ =
      AlgEquiv.restrictNormalHom B τ)
    (hSup : A ⊔ B = ⊤) :
    σ = τ := by
  let δ := σ * τ⁻¹
  have hδA : AlgEquiv.restrictNormalHom A δ = 1 := by
    exact explicitRestrictNormalHom_mul_inv_eq_one
      K C A σ τ (AlgEquiv.restrictNormalHom A σ) rfl hA.symm
  have hδB : AlgEquiv.restrictNormalHom B δ = 1 := by
    exact explicitRestrictNormalHom_mul_inv_eq_one
      K C B σ τ (AlgEquiv.restrictNormalHom B σ) rfl hB.symm
  have hFixA : δ ∈ A.fixingSubgroup :=
    explicit_mem_fixingSubgroup_of_restrictNormalHom_eq_one
      K C A δ hδA
  have hFixB : δ ∈ B.fixingSubgroup :=
    explicit_mem_fixingSubgroup_of_restrictNormalHom_eq_one
      K C B δ hδB
  have hδ : δ = 1 :=
    explicit_eq_one_of_mem_fixingSubgroup_of_sup_eq_top
      K C A B δ hFixA hFixB hSup
  exact mul_inv_eq_one.mp hδ

private theorem explicit_orderOf_eq_of_restrict_orders_of_sup_eq_top
    (K C : Type) [Field K] [Field C] [Algebra K C]
    (A B : IntermediateField K C) [Normal K A] [Normal K B]
    [Finite (Gal(A / K))] [Finite (Gal(B / K))]
    (σ : Gal(C / K)) (σA : Gal(A / K)) (σB : Gal(B / K)) (d : ℕ)
    (hA : AlgEquiv.restrictNormalHom A σ = σA)
    (hB : AlgEquiv.restrictNormalHom B σ = σB)
    (hAOrder : orderOf σA = d) (hBOrder : orderOf σB = d)
    (hSup : A ⊔ B = ⊤) :
    orderOf σ = d := by
  have hLower : d ∣ orderOf σ := by
    rw [← hAOrder, ← hA]
    exact orderOf_map_dvd (AlgEquiv.restrictNormalHom A) σ
  have hPowA :
      AlgEquiv.restrictNormalHom A (σ ^ d) = 1 := by
    rw [map_pow, hA, ← hAOrder, pow_orderOf_eq_one]
  have hPowB :
      AlgEquiv.restrictNormalHom B (σ ^ d) = 1 := by
    rw [map_pow, hB, ← hBOrder, pow_orderOf_eq_one]
  have hFixA : σ ^ d ∈ A.fixingSubgroup :=
    explicit_mem_fixingSubgroup_of_restrictNormalHom_eq_one
      K C A (σ ^ d) hPowA
  have hFixB : σ ^ d ∈ B.fixingSubgroup :=
    explicit_mem_fixingSubgroup_of_restrictNormalHom_eq_one
      K C B (σ ^ d) hPowB
  have hPow : σ ^ d = 1 :=
    explicit_eq_one_of_mem_fixingSubgroup_of_sup_eq_top
      K C A B (σ ^ d) hFixA hFixB hSup
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hPow) hLower

private theorem exists_explicitAlgEquiv_with_disjoint_restrictions
    (K C : Type) [Field K] [Field C] [Algebra K C]
    (A B : IntermediateField K C)
    [Normal K A] [Normal K B] [Normal K C]
    [FiniteDimensional K A] [FiniteDimensional B C] [IsGalois B C]
    (hInf : A ⊓ B = ⊥) (σA : Gal(A / K)) (σB : Gal(B / K)) :
    ∃ σ : Gal(C / K),
      AlgEquiv.restrictNormalHom A σ = σA ∧
        AlgEquiv.restrictNormalHom B σ = σB := by
  obtain ⟨σ₀, hσ₀⟩ :=
    (AlgEquiv.restrictNormalHom_surjective
      (F := K) (K₁ := B) (E := C)) σB
  let error : Gal(A / K) :=
    σA * (AlgEquiv.restrictNormalHom A σ₀)⁻¹
  obtain ⟨δ, hδ⟩ :=
    (IntermediateField.restrictRestrictAlgEquivMapHom_surjective
      (F := K) (E := C) A B hInf) error
  let δK : Gal(C / K) :=
    MulSemiringAction.toAlgAut Gal(C / B) K C δ
  have hδA : AlgEquiv.restrictNormalHom A δK = error := by
    change AlgEquiv.restrictNormalHom A δK = error at hδ
    exact hδ
  have hδB : AlgEquiv.restrictNormalHom B δK = 1 :=
    explicitRestrictNormalHom_toAlgAut_eq_one K C B δ
  refine ⟨δK * σ₀, ?_, ?_⟩
  · rw [map_mul, hδA]
    simp [error]
  · rw [map_mul, hδB, hσ₀, one_mul]

 theorem exists_lubinTateUniformizerDiagonalAutomorphism
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    let σT : Gal(T / K) :=
      (standardLubinTateUnitParameterEquivGal
        (standardLocalField K) hπ n
        (standardLubinTateUnitParameterClass
          (standardLocalField K) n u))⁻¹
    let d := orderOf σT
    let hd : 0 < d := orderOf_pos σT
    let U := localFiniteUnramifiedField K d hd
    let C := U ⊔ T
    let hUC : U ≤ C := le_sup_left
    let hTC : T ≤ C := le_sup_right
    let A := U.restrict hUC
    let B := T.restrict hTC
    let eU : U ≃ₐ[K] A := IntermediateField.restrictAlgEquiv hUC
    let eT : T ≃ₐ[K] B := IntermediateField.restrictAlgEquiv hTC
    letI : IsGalois K A := IsGalois.of_algEquiv eU
    letI : IsGalois K B := IsGalois.of_algEquiv eT
    let φ :=
      arithmeticFrobeniusOfUnramifiedValuation K U
    let σA : Gal(A / K) := (eU.symm.trans φ).trans eU
    let σB : Gal(B / K) := (eT.symm.trans σT).trans eT
    ∃ σ : Gal(C / K),
      AlgEquiv.restrictNormalHom A σ = σA ∧
        AlgEquiv.restrictNormalHom B σ = σB := by
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let σT : Gal(T / K) :=
    (standardLubinTateUnitParameterEquivGal
      (standardLocalField K) hπ n
      (standardLubinTateUnitParameterClass
        (standardLocalField K) n u))⁻¹
  let d := orderOf σT
  let hd : 0 < d := orderOf_pos σT
  let U := localFiniteUnramifiedField K d hd
  let C := U ⊔ T
  let hUC : U ≤ C := le_sup_left
  let hTC : T ≤ C := le_sup_right
  let A := U.restrict hUC
  let B := T.restrict hTC
  let eU : U ≃ₐ[K] A := IntermediateField.restrictAlgEquiv hUC
  let eT : T ≃ₐ[K] B := IntermediateField.restrictAlgEquiv hTC
  let : IsGalois K U := inferInstance
  let : IsGalois K T :=
    standardLubinTateLevelField_isGalois
      (F := standardLocalField K) hπ n
  let : IsGalois K A := IsGalois.of_algEquiv eU
  let : IsGalois K B := IsGalois.of_algEquiv eT
  let : FiniteDimensional K C :=
    lubinTateUniformizerDiagonalCompositumField_finiteDimensional
      K hπ n u
  let : IsGalois K C :=
    lubinTateUniformizerDiagonalCompositumField_isGalois
      K hπ n u
  let : FiniteDimensional B C :=
    FiniteDimensional.right K B C
  let : IsGalois B C :=
    IsGalois.tower_top_of_isGalois K B C
  let φ :=
    arithmeticFrobeniusOfUnramifiedValuation K U
  let σA : Gal(A / K) := (eU.symm.trans φ).trans eU
  let σB : Gal(B / K) := (eT.symm.trans σT).trans eT
  have hInf : U ⊓ T = ⊥ :=
    localFiniteUnramifiedField_inf_lubinTateLevelField
      K hπ d hd n
  have hInf' : A ⊓ B = ⊥ := by
    rw [← IntermediateField.lift_inj,
      IntermediateField.lift_bot,
      IntermediateField.lift_inf,
      IntermediateField.lift_restrict hUC,
      IntermediateField.lift_restrict hTC,
      hInf]
  exact exists_explicitAlgEquiv_with_disjoint_restrictions
    K C A B hInf' σA σB

/-- The diagonal automorphism whose restriction to the unramified factor is
arithmetic Frobenius and whose restriction to the explicit-uniformizer
Lubin--Tate level is the inverse unit action. -/
noncomputable def lubinTateUniformizerDiagonalAutomorphism
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    Gal((lubinTateUniformizerDiagonalCompositumField K hπ n u) / K) :=
  Classical.choose
    (exists_lubinTateUniformizerDiagonalAutomorphism K hπ n u)

/-- The explicit-uniformizer diagonal automorphism restricts to arithmetic
Frobenius on its unramified factor. -/
theorem lubinTateUniformizerDiagonalAutomorphism_restrict_unramified
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    let σT : Gal(T / K) :=
      (standardLubinTateUnitParameterEquivGal
        (standardLocalField K) hπ n
        (standardLubinTateUnitParameterClass
          (standardLocalField K) n u))⁻¹
    let d := orderOf σT
    let hd : 0 < d := orderOf_pos σT
    let U := localFiniteUnramifiedField K d hd
    let C := U ⊔ T
    let hUC : U ≤ C := le_sup_left
    let A := U.restrict hUC
    let eU : U ≃ₐ[K] A := IntermediateField.restrictAlgEquiv hUC
    letI : IsGalois K A := IsGalois.of_algEquiv eU
    let φA : Gal(A / K) :=
      (eU.symm.trans
        (arithmeticFrobeniusOfUnramifiedValuation K U)).trans eU
    AlgEquiv.restrictNormalHom A
        (lubinTateUniformizerDiagonalAutomorphism K hπ n u) =
      φA :=
  (Classical.choose_spec
    (exists_lubinTateUniformizerDiagonalAutomorphism K hπ n u)).1

/-- The explicit-uniformizer diagonal automorphism restricts to the inverse
finite Lubin--Tate unit action on its ramified level. -/
theorem lubinTateUniformizerDiagonalAutomorphism_restrict_level
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    let σT : Gal(T / K) :=
      (standardLubinTateUnitParameterEquivGal
        (standardLocalField K) hπ n
        (standardLubinTateUnitParameterClass
          (standardLocalField K) n u))⁻¹
    let d := orderOf σT
    let hd : 0 < d := orderOf_pos σT
    let U := localFiniteUnramifiedField K d hd
    let C := U ⊔ T
    let hTC : T ≤ C := le_sup_right
    let B := T.restrict hTC
    let eT : T ≃ₐ[K] B := IntermediateField.restrictAlgEquiv hTC
    letI : IsGalois K B := IsGalois.of_algEquiv eT
    let σB : Gal(B / K) := (eT.symm.trans σT).trans eT
    AlgEquiv.restrictNormalHom B
        (lubinTateUniformizerDiagonalAutomorphism K hπ n u) =
      σB :=
  (Classical.choose_spec
    (exists_lubinTateUniformizerDiagonalAutomorphism K hπ n u)).2

/-- The two factor restrictions uniquely determine the diagonal automorphism. -/
theorem lubinTateUniformizerDiagonalAutomorphism_unique
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ)
    (σ : Gal((lubinTateUniformizerDiagonalCompositumField K hπ n u) / K))
    (hσUnramified :
      let T := standardLubinTateLevelField hπ n
      letI : FiniteDimensional K T :=
        standardLubinTateLevelField_finiteDimensional hπ n
      let σT : Gal(T / K) :=
        (standardLubinTateUnitParameterEquivGal
          (standardLocalField K) hπ n
          (standardLubinTateUnitParameterClass
            (standardLocalField K) n u))⁻¹
      let d := orderOf σT
      let hd : 0 < d := orderOf_pos σT
      let U := localFiniteUnramifiedField K d hd
      let C := U ⊔ T
      let hUC : U ≤ C := le_sup_left
      let A := U.restrict hUC
      let eU : U ≃ₐ[K] A := IntermediateField.restrictAlgEquiv hUC
      letI : IsGalois K A := IsGalois.of_algEquiv eU
      let φA : Gal(A / K) :=
        (eU.symm.trans
          (arithmeticFrobeniusOfUnramifiedValuation K U)).trans eU
      AlgEquiv.restrictNormalHom A σ = φA)
    (hσLevel :
      let T := standardLubinTateLevelField hπ n
      letI : FiniteDimensional K T :=
        standardLubinTateLevelField_finiteDimensional hπ n
      let σT : Gal(T / K) :=
        (standardLubinTateUnitParameterEquivGal
          (standardLocalField K) hπ n
          (standardLubinTateUnitParameterClass
            (standardLocalField K) n u))⁻¹
      let d := orderOf σT
      let hd : 0 < d := orderOf_pos σT
      let U := localFiniteUnramifiedField K d hd
      let C := U ⊔ T
      let hTC : T ≤ C := le_sup_right
      let B := T.restrict hTC
      let eT : T ≃ₐ[K] B := IntermediateField.restrictAlgEquiv hTC
      letI : IsGalois K B := IsGalois.of_algEquiv eT
      let σB : Gal(B / K) := (eT.symm.trans σT).trans eT
      AlgEquiv.restrictNormalHom B σ = σB) :
    σ = lubinTateUniformizerDiagonalAutomorphism K hπ n u := by
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let σT : Gal(T / K) :=
    (standardLubinTateUnitParameterEquivGal
      (standardLocalField K) hπ n
      (standardLubinTateUnitParameterClass
        (standardLocalField K) n u))⁻¹
  let d := orderOf σT
  let hd : 0 < d := orderOf_pos σT
  let U := localFiniteUnramifiedField K d hd
  let C := U ⊔ T
  let hUC : U ≤ C := le_sup_left
  let hTC : T ≤ C := le_sup_right
  let A := U.restrict hUC
  let B := T.restrict hTC
  let eU : U ≃ₐ[K] A := IntermediateField.restrictAlgEquiv hUC
  let eT : T ≃ₐ[K] B := IntermediateField.restrictAlgEquiv hTC
  let : IsGalois K A := IsGalois.of_algEquiv eU
  let : IsGalois K B := IsGalois.of_algEquiv eT
  let φA : Gal(A / K) :=
    (eU.symm.trans
      (arithmeticFrobeniusOfUnramifiedValuation K U)).trans eU
  let σB : Gal(B / K) := (eT.symm.trans σT).trans eT
  let chosen := lubinTateUniformizerDiagonalAutomorphism K hπ n u
  have hσA : AlgEquiv.restrictNormalHom A σ = φA := by
    change AlgEquiv.restrictNormalHom A σ = φA at hσUnramified
    exact hσUnramified
  have hσB : AlgEquiv.restrictNormalHom B σ = σB := by
    change AlgEquiv.restrictNormalHom B σ = σB at hσLevel
    exact hσLevel
  have hchosenA : AlgEquiv.restrictNormalHom A chosen = φA := by
    have h :=
      lubinTateUniformizerDiagonalAutomorphism_restrict_unramified K hπ n u
    change AlgEquiv.restrictNormalHom A chosen = φA at h
    exact h
  have hchosenB : AlgEquiv.restrictNormalHom B chosen = σB := by
    have h := lubinTateUniformizerDiagonalAutomorphism_restrict_level K hπ n u
    change AlgEquiv.restrictNormalHom B chosen = σB at h
    exact h
  have hSup : A ⊔ B = ⊤ := by
    rw [← IntermediateField.lift_inj,
      IntermediateField.lift_top,
      IntermediateField.lift_sup,
      IntermediateField.lift_restrict hUC,
      IntermediateField.lift_restrict hTC]
  exact explicitAlgEquiv_eq_of_restrict_eq_of_sup_eq_top
    K C A B σ chosen (hσA.trans hchosenA.symm)
      (hσB.trans hchosenB.symm) hSup

private theorem lubinTateUniformizerDiagonalAutomorphism_order
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    let T := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K T :=
      standardLubinTateLevelField_finiteDimensional hπ n
    let σT : Gal(T / K) :=
      (standardLubinTateUnitParameterEquivGal
        (standardLocalField K) hπ n
        (standardLubinTateUnitParameterClass
          (standardLocalField K) n u))⁻¹
    orderOf (lubinTateUniformizerDiagonalAutomorphism K hπ n u) =
      orderOf σT := by
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let σT : Gal(T / K) :=
    (standardLubinTateUnitParameterEquivGal
      (standardLocalField K) hπ n
      (standardLubinTateUnitParameterClass
        (standardLocalField K) n u))⁻¹
  let d := orderOf σT
  let hd : 0 < d := orderOf_pos σT
  let U := localFiniteUnramifiedField K d hd
  let C := U ⊔ T
  let hUC : U ≤ C := le_sup_left
  let hTC : T ≤ C := le_sup_right
  let A := U.restrict hUC
  let B := T.restrict hTC
  let eU : U ≃ₐ[K] A := IntermediateField.restrictAlgEquiv hUC
  let eT : T ≃ₐ[K] B := IntermediateField.restrictAlgEquiv hTC
  let : IsGalois K U := inferInstance
  let : IsGalois K T :=
    standardLubinTateLevelField_isGalois
      (F := standardLocalField K) hπ n
  let : IsGalois K A := IsGalois.of_algEquiv eU
  let : IsGalois K B := IsGalois.of_algEquiv eT
  let φ :=
    arithmeticFrobeniusOfUnramifiedValuation K U
  let σA : Gal(A / K) := (eU.symm.trans φ).trans eU
  let σB : Gal(B / K) := (eT.symm.trans σT).trans eT
  let σ := lubinTateUniformizerDiagonalAutomorphism K hπ n u
  let transportU : Gal(U / K) ≃* Gal(A / K) :=
    { AlgEquiv.equivCongr eU eU with
      map_mul' := by
        intro g h
        ext x
        simp }
  let transportT : Gal(T / K) ≃* Gal(B / K) :=
    { AlgEquiv.equivCongr eT eT with
      map_mul' := by
        intro g h
        ext x
        simp }
  have hσAOrder : orderOf σA = d := by
    rw [show σA = transportU φ by rfl, transportU.orderOf_eq,
      localFiniteUnramifiedField_arithmeticFrobenius_order K d hd]
  have hσBOrder : orderOf σB = d := by
    rw [show σB = transportT σT by rfl, transportT.orderOf_eq]
  have hrestrictA :
      AlgEquiv.restrictNormalHom A σ = σA := by
    have h :=
      lubinTateUniformizerDiagonalAutomorphism_restrict_unramified K hπ n u
    change AlgEquiv.restrictNormalHom A σ = σA at h
    exact h
  have hrestrictB :
      AlgEquiv.restrictNormalHom B σ = σB := by
    have h := lubinTateUniformizerDiagonalAutomorphism_restrict_level K hπ n u
    change AlgEquiv.restrictNormalHom B σ = σB at h
    exact h
  have hSup : A ⊔ B = ⊤ := by
    rw [← IntermediateField.lift_inj,
      IntermediateField.lift_top,
      IntermediateField.lift_sup,
      IntermediateField.lift_restrict hUC,
      IntermediateField.lift_restrict hTC]
  exact explicit_orderOf_eq_of_restrict_orders_of_sup_eq_top
    K C A B σ σA σB d hrestrictA hrestrictB hσAOrder hσBOrder hSup

/-- The field fixed by the explicit-uniformizer diagonal automorphism. -/
def lubinTateUniformizerDiagonalFixedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    IntermediateField K
      (lubinTateUniformizerDiagonalCompositumField K hπ n u) :=
  IntermediateField.fixedField
    (Subgroup.zpowers
      (lubinTateUniformizerDiagonalAutomorphism K hπ n u))

/-- Diagonal fixed points remove the auxiliary unramified factor: the
fixed field has exactly the degree of the explicit-uniformizer Lubin--Tate
level. -/
theorem lubinTateUniformizerDiagonalFixedField_finrank
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {π : (standardLocalField K).valuationSubring}
    (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer
      (π : K))
    (n : ℕ) (u : (standardLocalField K).valuationSubringˣ) :
    Module.finrank K
        (lubinTateUniformizerDiagonalFixedField K hπ n u) =
      Module.finrank K (standardLubinTateLevelField hπ n) := by
  let T := standardLubinTateLevelField hπ n
  let : FiniteDimensional K T :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let σT : Gal(T / K) :=
    (standardLubinTateUnitParameterEquivGal
      (standardLocalField K) hπ n
      (standardLubinTateUnitParameterClass
        (standardLocalField K) n u))⁻¹
  let d := orderOf σT
  let hd : 0 < d := orderOf_pos σT
  let U := localFiniteUnramifiedField K d hd
  let C := U ⊔ T
  let σ := lubinTateUniformizerDiagonalAutomorphism K hπ n u
  let E := lubinTateUniformizerDiagonalFixedField K hπ n u
  let : FiniteDimensional K C :=
    lubinTateUniformizerDiagonalCompositumField_finiteDimensional
      K hπ n u
  let : FiniteDimensional E C :=
    FiniteDimensional.right K E C
  let : Module.Free E C := Module.Free.of_divisionRing E C
  have hEC : Module.finrank E C = d := by
    change Module.finrank
      (IntermediateField.fixedField (Subgroup.zpowers σ)) C = d
    rw [IntermediateField.finrank_fixedField_eq_card,
      Nat.card_zpowers]
    simpa [T, σT, d, C, σ] using
      lubinTateUniformizerDiagonalAutomorphism_order K hπ n u
  have hKC :
      Module.finrank K C = d * Module.finrank K T := by
    rw [show C = U ⊔ T by rfl,
      (localFiniteUnramifiedField_linearDisjoint_lubinTateLevelField
        K hπ d hd n).finrank_sup,
      localFiniteUnramifiedField_finrank K d hd]
  have hTower := Module.finrank_mul_finrank K E C
  rw [hEC, hKC] at hTower
  apply Nat.eq_of_mul_eq_mul_right hd
  exact hTower.trans (Nat.mul_comm d (Module.finrank K T))

end LocalClassFieldTheory

end

end
