-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0096
public import DZ436.P0099
public import DZ436.P0083
public import DZ436.P0001
public import DZ436.P0072
public import DZ436.P0062
public import DZ436.P0105
public import DZ436.P0087
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.Support
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.BaseChange
public import DZ436.P0058

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceAction
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# The action at a chosen finite place

This file exposes the decomposition-group action and the direct local
cohomology endpoint used by the integral induced-block construction. Keeping
this localization boundary in a lower leaf prevents downstream transport
proofs from elaborating it together with the tensor-block API.
-/

open scoped NumberField ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

/-- The decomposition group at the chosen extension of a finite place. -/
abbrev ChosenFinitePlaceDecompositionGroup
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) w₀).1

/-- Integer units in the chosen localized completion. -/
abbrev ChosenFinitePlaceLocalizedIntegerUnits
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  𝒪[ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀]ˣ

/-- Field units in the chosen localized completion. -/
abbrev ChosenFinitePlaceLocalizedFieldUnits
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  (ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀)ˣ

/-- The decomposition-group action on the chosen local integer units.

The named action is the boundary at which dependent induced-module
declarations stop expanding the chosen-localization construction. -/
@[implicit_reducible]
noncomputable def
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction
      (ChosenFinitePlaceDecompositionGroup
        (K := K) (L := L) w₀)
      (ChosenFinitePlaceLocalizedIntegerUnits
        (K := K) (L := L) w₀) :=
  decompositionGroupLocalizedIntegerUnitsAction
    (vK := HeightOneSpectrum.adicAbv K w₀)
    (hvK := RayClass.adicAbv_isNontrivial w₀)
    (hvKna :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)
    (w := chosenFinitePlaceExtension (L := L) w₀)

/-- The decomposition-group action on the chosen local field units. -/
@[implicit_reducible]
noncomputable def chosenFinitePlaceDecompositionGroupLocalUnitsAction
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction
      (ChosenFinitePlaceDecompositionGroup
        (K := K) (L := L) w₀)
      (ChosenFinitePlaceLocalizedFieldUnits
        (K := K) (L := L) w₀) :=
  decompositionGroupLocalUnitsAction
    (HeightOneSpectrum.adicAbv K w₀)
    (RayClass.adicAbv_isNontrivial w₀)
    (chosenFinitePlaceExtension (L := L) w₀)

/-- The induced module of integer units at the chosen finite place. -/
abbrev ChosenFinitePlaceInducedIntegerUnits
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  @InducedModule
    (G := L ≃ₐ[K] L)
    (B := ChosenFinitePlaceLocalizedIntegerUnits
      (K := K) (L := L) w₀)
    inferInstance
    (ChosenFinitePlaceDecompositionGroup
      (K := K) (L := L) w₀)
    inferInstance
    (chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀)

/-- The local multiplicative block attached to the chosen finite place. -/
abbrev ChosenFinitePlaceLocalPlaceBlock
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  LocalPlaceBlock
    (HeightOneSpectrum.adicAbv K w₀)
    (RayClass.adicAbv_isNontrivial w₀)
    (chosenFinitePlaceExtension (L := L) w₀)

/-- The global action on the chosen induced integer-unit block. -/
@[implicit_reducible]
noncomputable def chosenFinitePlaceInducedIntegerUnitsAction
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (ChosenFinitePlaceInducedIntegerUnits
        (K := K) (L := L) w₀) := by
  letI : MulDistribMulAction
      (ChosenFinitePlaceDecompositionGroup
        (K := K) (L := L) w₀)
      (ChosenFinitePlaceLocalizedIntegerUnits
        (K := K) (L := L) w₀) :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀
  exact inducedMulDistribMulAction
    (ChosenFinitePlaceDecompositionGroup
      (K := K) (L := L) w₀)

/-- The global action on the chosen local multiplicative block. -/
@[implicit_reducible]
noncomputable def chosenFinitePlaceLocalPlaceBlockAction
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction (L ≃ₐ[K] L)
      (ChosenFinitePlaceLocalPlaceBlock
        (K := K) (L := L) w₀) := by
  letI : MulDistribMulAction
      (ChosenFinitePlaceDecompositionGroup
        (K := K) (L := L) w₀)
      (ChosenFinitePlaceLocalizedFieldUnits
        (K := K) (L := L) w₀) :=
    chosenFinitePlaceDecompositionGroupLocalUnitsAction
      (K := K) (L := L) w₀
  exact inducedMulDistribMulAction
    (ChosenFinitePlaceDecompositionGroup
      (K := K) (L := L) w₀)

set_option maxHeartbeats 500000 in
omit [NumberField L] in
/-- On the actual chosen localization, the decomposition-group action on
integer units is the pullback of the local Galois action along the canonical
decomposition equivalence. Both sides are evaluated with the valued-field
and integral-closure data used by `LocalInduction`. -/
theorem
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction_smul_eq_pullback
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    let vK := HeightOneSpectrum.adicAbv K w₀
    let w := chosenFinitePlaceExtension (L := L) w₀
    let E := ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) w₀
    let eLocal :=
      decompositionGroupEquivAlgebraicLocalizationAut
        vK
        (RayClass.adicAbv_isNontrivial w₀)
        w
    letI : MulDistribMulAction
        (Gal(E / vK.Completion)) 𝒪[E]ˣ :=
      galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
        vK.Completion E
    ∀ (σ : absoluteValueDecompositionGroup K w.1)
      (x : 𝒪[E]ˣ),
      (chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀).smul σ x =
        (MulDistribMulAction.compHom
          𝒪[E]ˣ eLocal.toMonoidHom).smul σ x := by
  unfold chosenFinitePlaceDecompositionGroupIntegerUnitsAction
  dsimp
  intro σ x
  rfl

omit [NumberField L] in
/-- The actual completion selected over a finite place has trivial low-degree
Herbrand cohomology on its integer units whenever that local extension is
unramified. All valued-local-field and integer-ring structures here are the
canonical instances exported by `ChosenLocalization`. -/
theorem chosenFinitePlaceLocalizedIntegerUnits_unramifiedHerbrand_subsingleton
    (w₀ : HeightOneSpectrum (𝓞 K))
    (g : Gal(
      ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀ /
      ChosenFinitePlaceBaseCompletion (K := K) w₀))
    (hg : ∀ τ : Gal(
      ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀ /
      ChosenFinitePlaceBaseCompletion (K := K) w₀),
      τ ∈ Subgroup.zpowers g)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w₀) :
    letI : MulDistribMulAction
        (Gal(
          ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀ /
          ChosenFinitePlaceBaseCompletion (K := K) w₀))
        𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀]ˣ :=
      galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
        (ChosenFinitePlaceBaseCompletion (K := K) w₀)
        (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀)
    Subsingleton
        (HerbrandH0
          (Gal(
            ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀ /
            ChosenFinitePlaceBaseCompletion (K := K) w₀))
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀]ˣ) ∧
      Subsingleton
        (HerbrandHMinusOne
          (Gal(
            ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀ /
            ChosenFinitePlaceBaseCompletion (K := K) w₀))
          𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀]ˣ g) := by
  let vK := HeightOneSpectrum.adicAbv K w₀
  let E := ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀
  let :
      IsNonarchimedeanLocalField.IsUnramifiedValuedExtension
        vK.Completion E := by
    simpa [ChosenFinitePlaceIsUnramified] using hunram
  exact
    unramifiedLocalIntegerUnitsHerbrand_subsingleton
      vK.Completion E g hg

end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlockEquiv
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The chosen integral tensor equivalence

This file constructs the equivalence between the chosen integral tensor block
and the induced module of chosen local integer units.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

/-- Outside a finite exceptional set, the actual integral tensor-unit
subgroup at a finite place is the induced module of the
integer units at the chosen extension. -/
noncomputable def
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    relativeLocalTensorDecompositionIntegralUnitSubgroup
        (K := K) (L := L) w₀ ≃*
      ChosenFinitePlaceInducedIntegerUnits
        (K := K) (L := L) w₀ :=
  by
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K
          (chosenFinitePlaceExtension (L := L) w₀).1)
        𝒪[ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) w₀]ˣ :=
      chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀
    exact
      (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivPiUnits
        (K := K) (L := L) w₀).trans
        (completionProductIntegerUnitsEquivInducedModule
          (K := K) (L := L)
          (HeightOneSpectrum.adicAbv K w₀)
          (RayClass.adicAbv_isNontrivial w₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)
          (chosenFinitePlaceExtension (L := L) w₀))
end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlockTensorSmul
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Equivariance of the integral tensor block

This file proves equivariance of the finite-place tensor-unit block under the
restricted global Galois action.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

omit [NumberField L] in
/-- The local-place block equivalence intertwines the restricted integral
tensor action with the global Galois action. -/
theorem
    finitePlaceTensorUnitsEquivLocalPlaceBlock_restricted_smul
    (w₀ : HeightOneSpectrum (𝓞 K))
    (τ : L ≃ₐ[K] L)
    (x : relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) w₀) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w₀
    finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) w₀
        (chosenFinitePlaceExtension (L := L) w₀)
        (((τ • x :
            relativeLocalTensorDecompositionIntegralUnitSubgroup
              (K := K) (L := L) w₀)) :
          (w₀.adicCompletion K ⊗[K] L)ˣ) =
      τ •
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) w₀
          (chosenFinitePlaceExtension (L := L) w₀)
          (x : (w₀.adicCompletion K ⊗[K] L)ˣ) := by
  let :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w₀
  let tensorUnitsAction :=
    scalarTensorUnitsAction
      (K := K) (L := L) (A := w₀.adicCompletion K)
  calc
    finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) w₀
        (chosenFinitePlaceExtension (L := L) w₀)
        (((τ • x :
            relativeLocalTensorDecompositionIntegralUnitSubgroup
              (K := K) (L := L) w₀)) :
          (w₀.adicCompletion K ⊗[K] L)ˣ) =
      finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) w₀
        (chosenFinitePlaceExtension (L := L) w₀)
        (τ • (x : (w₀.adicCompletion K ⊗[K] L)ˣ)) :=
      congrArg
        (finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) w₀
          (chosenFinitePlaceExtension (L := L) w₀))
        (relativeLocalTensorDecompositionIntegralUnitSubgroupAction_coe
          (K := K) (L := L) w₀ τ x)
    _ = τ •
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) w₀
          (chosenFinitePlaceExtension (L := L) w₀)
          (x : (w₀.adicCompletion K ⊗[K] L)ˣ) :=
      finitePlaceTensorUnitsEquivLocalPlaceBlock_smul
        (K := K) (L := L) w₀
        (chosenFinitePlaceExtension (L := L) w₀) τ
        (x : (w₀.adicCompletion K ⊗[K] L)ˣ)

end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlockInclusion
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Inclusion of the chosen integral induced block

This file embeds the chosen induced module of local integer units into the
ordinary local multiplicative block and proves injectivity.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

/-- Inclusion of the chosen integral block into the ordinary chosen
local multiplicative block. -/
noncomputable def chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    ChosenFinitePlaceInducedIntegerUnits
        (K := K) (L := L) w₀ →
      ChosenFinitePlaceLocalPlaceBlock
        (K := K) (L := L) w₀ :=
  by
    letI : MulDistribMulAction
        (absoluteValueDecompositionGroup K
          (chosenFinitePlaceExtension (L := L) w₀).1)
        𝒪[ChosenFinitePlaceLocalizedCompletion
          (K := K) (L := L) w₀]ˣ :=
      chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀
    change
      InducedModule
          (B := ChosenFinitePlaceLocalizedIntegerUnits
            (K := K) (L := L) w₀)
          (ChosenFinitePlaceDecompositionGroup
            (K := K) (L := L) w₀) →
        ChosenFinitePlaceLocalPlaceBlock
          (K := K) (L := L) w₀
    exact
      (inducedIntegerUnitsToLocalPlaceBlock
          (HeightOneSpectrum.adicAbv K w₀)
          (RayClass.adicAbv_isNontrivial w₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K w₀)
          (chosenFinitePlaceExtension (L := L) w₀)).toFun

set_option maxHeartbeats 500000 in
omit [NumberField L] in
/-- The chosen finite-place integral induced block embeds into its
unrestricted local-place block. -/
theorem chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_injective
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Function.Injective
      (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
        (K := K) (L := L) w₀) := by
  let vK := HeightOneSpectrum.adicAbv K w₀
  let u := chosenFinitePlaceExtension (L := L) w₀
  let hvK : vK.IsNontrivial := RayClass.adicAbv_isNontrivial w₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K w₀
  unfold chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
  exact inducedIntegerUnitsToLocalPlaceBlock_injective
    vK hvK hvKna u
end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlockEquivApply
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Compatibility of the chosen integral equivalence and inclusion

This file compares the integral-block inclusion with the finite-place tensor
equivalence on underlying field units.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

omit [NumberField L] in
/-- The integral-block inclusion is compatible with the pre-existing
local-block equivalence on underlying field units. -/
theorem
    chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_equiv_apply
    (w₀ : HeightOneSpectrum (𝓞 K))
    (x : relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) w₀) :
    chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
        (K := K) (L := L) w₀
        (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
          (K := K) (L := L) w₀ x) =
      finitePlaceTensorUnitsEquivLocalPlaceBlock
        (K := K) (L := L) w₀
        (chosenFinitePlaceExtension (L := L) w₀)
        (x : (w₀.adicCompletion K ⊗[K] L)ˣ) := by
  let vK := HeightOneSpectrum.adicAbv K w₀
  let u := chosenFinitePlaceExtension (L := L) w₀
  let hvK : vK.IsNontrivial := RayClass.adicAbv_isNontrivial w₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K w₀
  let := decompositionGroupLocalUnitsAction vK hvK u
  apply
    (inducedRightCosetCoordinates
      (absoluteValueDecompositionGroup K u.1)).injective
  funext q
  apply Units.ext
  rfl
end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlockInducedSmul
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Equivariance of the induced integral block

This file proves that the inclusion of the chosen integral induced block is
equivariant for the global Galois action.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

omit [NumberField L] in
/-- The embedding of the chosen integral induced block is equivariant for
the full global Galois action. -/
theorem chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_smul
    (w₀ : HeightOneSpectrum (𝓞 K))
    (τ : L ≃ₐ[K] L) :
    ∀ f : ChosenFinitePlaceInducedIntegerUnits
        (K := K) (L := L) w₀,
    chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
        (K := K) (L := L) w₀
        ((chosenFinitePlaceInducedIntegerUnitsAction
          (K := K) (L := L) w₀).smul τ f) =
      (chosenFinitePlaceLocalPlaceBlockAction
        (K := K) (L := L) w₀).smul τ
        (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
          (K := K) (L := L) w₀ f) := by
  intro f
  rfl

end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlaceIntegralBlock
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Equivariance facade for the integral induced block

This file combines the independent induced-block and tensor-block equivariance
lemmas into the transport used by the cohomology layer.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

omit [NumberField L] in
/-- The integral tensor-to-induced-module equivalence is equivariant for
the full global Galois action. -/
theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits_smul
    (w₀ : HeightOneSpectrum (𝓞 K))
    (τ : L ≃ₐ[K] L)
    (x : relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) w₀) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w₀
    letI :=
      chosenFinitePlaceInducedIntegerUnitsAction
        (K := K) (L := L) w₀
    relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
        (K := K) (L := L) w₀ (τ • x) =
      τ •
        (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
          (K := K) (L := L) w₀ x) := by
  let :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w₀
  let :=
    chosenFinitePlaceInducedIntegerUnitsAction
      (K := K) (L := L) w₀
  let :=
    chosenFinitePlaceLocalPlaceBlockAction
      (K := K) (L := L) w₀
  apply
    chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_injective
      (K := K) (L := L) w₀
  calc
    chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
          (K := K) (L := L) w₀
          (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
            (K := K) (L := L) w₀
            ((relativeLocalTensorDecompositionIntegralUnitSubgroupAction
              (K := K) (L := L) w₀).smul τ x)) =
        finitePlaceTensorUnitsEquivLocalPlaceBlock
          (K := K) (L := L) w₀
          (chosenFinitePlaceExtension (L := L) w₀)
          (((relativeLocalTensorDecompositionIntegralUnitSubgroupAction
              (K := K) (L := L) w₀).smul τ x :
              relativeLocalTensorDecompositionIntegralUnitSubgroup
                (K := K) (L := L) w₀) :
            (w₀.adicCompletion K ⊗[K] L)ˣ) :=
      chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_equiv_apply
        (K := K) (L := L) w₀
        ((relativeLocalTensorDecompositionIntegralUnitSubgroupAction
          (K := K) (L := L) w₀).smul τ x)
    _ =
        (chosenFinitePlaceLocalPlaceBlockAction
          (K := K) (L := L) w₀).smul τ
          (finitePlaceTensorUnitsEquivLocalPlaceBlock
            (K := K) (L := L) w₀
            (chosenFinitePlaceExtension (L := L) w₀)
            (x : (w₀.adicCompletion K ⊗[K] L)ˣ)) :=
      finitePlaceTensorUnitsEquivLocalPlaceBlock_restricted_smul
        (K := K) (L := L) w₀ τ x
    _ =
        (chosenFinitePlaceLocalPlaceBlockAction
          (K := K) (L := L) w₀).smul τ
          (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
            (K := K) (L := L) w₀
            (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
              (K := K) (L := L) w₀ x)) :=
      congrArg
        (fun z :
            ChosenFinitePlaceLocalPlaceBlock
              (K := K) (L := L) w₀ =>
          (chosenFinitePlaceLocalPlaceBlockAction
            (K := K) (L := L) w₀).smul τ z)
        (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_equiv_apply
          (K := K) (L := L) w₀ x).symm
    _ =
        chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock
          (K := K) (L := L) w₀
          ((chosenFinitePlaceInducedIntegerUnitsAction
            (K := K) (L := L) w₀).smul τ
            (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
              (K := K) (L := L) w₀ x)) :=
      (chosenFinitePlaceIntegralInducedBlockToLocalPlaceBlock_smul
        (K := K) (L := L) w₀ τ
        (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
          (K := K) (L := L) w₀ x)).symm

end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.ChosenPlace
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Integral induced blocks at the chosen finite place

This file specializes the integral induced-block construction to the actual
chosen localization above a finite place and proves its unramified Tate
cohomology consequences.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open HilbertRamification
open LocalClassFieldTheory
open LocalFieldTheory
open CyclicCohomology.ProfiniteCohomology.Herbrand
open CyclicCohomology

variable
    {K : Type} {L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

section ChosenFinitePlace

omit [NumberField L] in
 noncomputable def chosenFinitePlaceDecompositionGroupEquivProvider
    (w₀ : HeightOneSpectrum (𝓞 K)) :=
  decompositionGroupEquivAlgebraicLocalizationAut
    (HeightOneSpectrum.adicAbv K w₀)
    (RayClass.adicAbv_isNontrivial w₀)
    (chosenFinitePlaceExtension (L := L) w₀)

omit [NumberField L] in
@[implicit_reducible]
 noncomputable def
    chosenFinitePlaceLocalizedIntegerUnitsGaloisActionProvider
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    MulDistribMulAction
      (Gal(
        ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀ /
        ChosenFinitePlaceBaseCompletion (K := K) w₀))
      𝒪[ChosenFinitePlaceLocalizedCompletion
        (K := K) (L := L) w₀]ˣ :=
  galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
    (ChosenFinitePlaceBaseCompletion (K := K) w₀)
    (ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) w₀)

omit [NumberField L] in
@[implicit_reducible]
 noncomputable def chosenFinitePlaceDecompositionGroupFintypeProvider
    (w₀ : HeightOneSpectrum (𝓞 K)) :
    Fintype
      (absoluteValueDecompositionGroup K
        (chosenFinitePlaceExtension (L := L) w₀).1) :=
  Fintype.ofFinite _

private theorem zpowers_generator_map
    {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    ∀ y : H, y ∈ Subgroup.zpowers (e g) := by
  intro y
  have hmem : e.symm y ∈ Subgroup.zpowers g :=
    hg (e.symm y)
  have himage : e (e.symm y) ∈
      (Subgroup.zpowers g).map e.toMonoidHom :=
    ⟨e.symm y, hmem, rfl⟩
  rw [MonoidHom.map_zpowers] at himage
  simpa using himage

private theorem subsingleton_of_equiv_of_equiv
    {A B C : Type*}
    (eAB : A ≃ B) (eBC : B ≃ C)
    (hC : Subsingleton C) :
    Subsingleton A :=
  ⟨fun _ _ ↦
    eAB.injective
      (eBC.injective (@Subsingleton.elim C hC _ _))⟩

/-- Forget multiplication using the dictionaries already present in the equivalence. -/
 def underlyingEquivOfMulEquiv
    {A B : Type*} {mulA : Mul A} {mulB : Mul B}
    (e : @MulEquiv A B mulA mulB) : A ≃ B :=
  e.toEquiv

private theorem apply_of_zpowers_generator_map
    {G H : Type*} [Group G] [Group H]
    {P : H → Prop}
    (e : G ≃* H) (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    (hP : ∀ h : H,
      (∀ y : H, y ∈ Subgroup.zpowers h) → P h) :
    P (e g) :=
  hP (e g) (zpowers_generator_map e g hg)

private theorem herbrandH0_subsingleton_of_action_and_group_equiv
    {G H A X : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    [CommGroup A] [MulDistribMulAction H A] [Mul X]
    (eGroup : G ≃* H)
    (eAction :
      X ≃*
        letI : MulDistribMulAction G A :=
          MulDistribMulAction.compHom A eGroup.toMonoidHom
        HerbrandH0 G A)
    (hH : Subsingleton (HerbrandH0 H A)) :
    Subsingleton X := by
  let : MulDistribMulAction G A :=
    MulDistribMulAction.compHom A eGroup.toMonoidHom
  let eChange :=
    herbrandH0CompMulEquiv (A := A) eGroup
  exact subsingleton_of_equiv_of_equiv
    eAction.toEquiv eChange.toEquiv hH

private theorem herbrandHMinusOne_subsingleton_of_action_and_group_equiv
    {G H A X : Type*}
    [Group G] [Fintype G] [Group H] [Fintype H]
    [CommGroup A] [MulDistribMulAction H A] [Mul X]
    (eGroup : G ≃* H) (g : G)
    (eAction :
      X ≃*
        letI : MulDistribMulAction G A :=
          MulDistribMulAction.compHom A eGroup.toMonoidHom
        HerbrandHMinusOne G A g)
    (hH : Subsingleton
      (HerbrandHMinusOne H A (eGroup g))) :
    Subsingleton X := by
  let : MulDistribMulAction G A :=
    MulDistribMulAction.compHom A eGroup.toMonoidHom
  let eChange :=
    herbrandHMinusOneCompMulEquiv
      (A := A) eGroup g
  exact subsingleton_of_equiv_of_equiv
    eAction.toEquiv eChange.toEquiv hH

omit [NumberField L] in
private theorem
    chosenFinitePlaceDecompositionGroupIntegerUnits_unramifiedHerbrand_subsingleton
    (w₀ : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w₀) :
    let E := ChosenFinitePlaceLocalizedCompletion
      (K := K) (L := L) w₀
    let H := absoluteValueDecompositionGroup K
      (chosenFinitePlaceExtension (L := L) w₀).1
    letI : Fintype H :=
      chosenFinitePlaceDecompositionGroupFintypeProvider
        (K := K) (L := L) w₀
    letI : MulDistribMulAction H 𝒪[E]ˣ :=
      chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀
    Subsingleton (HerbrandH0 H 𝒪[E]ˣ) ∧
      Subsingleton
        (HerbrandHMinusOne H 𝒪[E]ˣ
          (subgroupGeneratorOfGenerator H σ hσ)) := by
  let vK := HeightOneSpectrum.adicAbv K w₀
  let w := chosenFinitePlaceExtension (L := L) w₀
  let E := ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀
  let H := absoluteValueDecompositionGroup K w.1
  let eLocal :=
    chosenFinitePlaceDecompositionGroupEquivProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction
      (Gal(E / vK.Completion)) 𝒪[E]ˣ :=
    chosenFinitePlaceLocalizedIntegerUnitsGaloisActionProvider
      (K := K) (L := L) w₀
  let : Fintype H :=
    chosenFinitePlaceDecompositionGroupFintypeProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction H 𝒪[E]ˣ :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀
  let δ := subgroupGeneratorOfGenerator H σ hσ
  have hlocal :=
    apply_of_zpowers_generator_map eLocal δ
      (subgroupGeneratorOfGenerator_generates H σ hσ)
      (fun g hg ↦
        chosenFinitePlaceLocalizedIntegerUnits_unramifiedHerbrand_subsingleton
          (K := K) (L := L) w₀ g hg hunram)
  have hsmul :
      ∀ (h : H) (x : 𝒪[E]ˣ),
        (MulEquiv.refl 𝒪[E]ˣ)
            ((chosenFinitePlaceDecompositionGroupIntegerUnitsAction
              (K := K) (L := L) w₀).smul h x) =
          (MulDistribMulAction.compHom
            𝒪[E]ˣ eLocal.toMonoidHom).smul h
              ((MulEquiv.refl 𝒪[E]ˣ) x) := by
    intro h x
    exact
      chosenFinitePlaceDecompositionGroupIntegerUnitsAction_smul_eq_pullback
        (K := K) (L := L) w₀ h x
  let eActionH0 :=
    @herbrandH0EquivariantMulEquiv
      H 𝒪[E]ˣ 𝒪[E]ˣ _ _ _ _
      (chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀)
      (MulDistribMulAction.compHom 𝒪[E]ˣ eLocal.toMonoidHom)
      (MulEquiv.refl 𝒪[E]ˣ) hsmul
  let eActionHMinusOne :=
    @herbrandHMinusOneEquivariantMulEquiv
      H 𝒪[E]ˣ 𝒪[E]ˣ _ _ _ _
      (chosenFinitePlaceDecompositionGroupIntegerUnitsAction
        (K := K) (L := L) w₀)
      (MulDistribMulAction.compHom 𝒪[E]ˣ eLocal.toMonoidHom)
      (MulEquiv.refl 𝒪[E]ˣ) hsmul δ
  let eGroupH0 := herbrandH0CompMulEquiv (A := 𝒪[E]ˣ) eLocal
  let eGroupHMinusOne :=
    herbrandHMinusOneCompMulEquiv (A := 𝒪[E]ˣ) eLocal δ
  exact
    ⟨subsingleton_of_equiv_of_equiv
        (underlyingEquivOfMulEquiv eActionH0)
        (underlyingEquivOfMulEquiv eGroupH0) hlocal.1,
      subsingleton_of_equiv_of_equiv
        (underlyingEquivOfMulEquiv eActionHMinusOne)
        (underlyingEquivOfMulEquiv eGroupHMinusOne) hlocal.2⟩

omit [NumberField L] in
/-- At an unramified chosen finite extension, the actual integral tensor
subgroup has trivial degree-zero Herbrand cohomology. -/
theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroup_unramifiedHerbrandH0_subsingleton
    (w₀ : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w₀) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w₀
    Subsingleton
      (HerbrandH0 (L ≃ₐ[K] L)
        (relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w₀)) := by
  let :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w₀
  let E := ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀
  let H := absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) w₀).1
  let : Fintype H :=
    chosenFinitePlaceDecompositionGroupFintypeProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction H 𝒪[E]ˣ :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀
  have hdecomp :=
    chosenFinitePlaceDecompositionGroupIntegerUnits_unramifiedHerbrand_subsingleton
      (K := K) (L := L) w₀ σ hσ hunram
  let eTensor := herbrandH0EquivariantMulEquiv
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
      (K := K) (L := L) w₀)
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits_smul
      (K := K) (L := L) w₀)
  let eShapiro :=
    inducedHerbrandH0EquivOfFiniteCyclic (B := 𝒪[E]ˣ) H σ hσ
  refine ⟨fun x y ↦ eTensor.injective ?_⟩
  refine eShapiro.injective ?_
  exact @Subsingleton.elim _ hdecomp.1 _ _

omit [NumberField L] in
/-- At an unramified chosen finite extension, the actual integral tensor
subgroup has trivial degree-minus-one Herbrand cohomology. -/
theorem
    relativeLocalTensorDecompositionIntegralUnitSubgroup_unramifiedHerbrandHMinusOne_subsingleton
    (w₀ : HeightOneSpectrum (𝓞 K))
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) w₀) :
    letI :=
      relativeLocalTensorDecompositionIntegralUnitSubgroupAction
        (K := K) (L := L) w₀
    Subsingleton
      (HerbrandHMinusOne (L ≃ₐ[K] L)
        (relativeLocalTensorDecompositionIntegralUnitSubgroup
          (K := K) (L := L) w₀) σ) := by
  let :=
    relativeLocalTensorDecompositionIntegralUnitSubgroupAction
      (K := K) (L := L) w₀
  let E := ChosenFinitePlaceLocalizedCompletion
    (K := K) (L := L) w₀
  let H := absoluteValueDecompositionGroup K
    (chosenFinitePlaceExtension (L := L) w₀).1
  let : Fintype H :=
    chosenFinitePlaceDecompositionGroupFintypeProvider
      (K := K) (L := L) w₀
  let : MulDistribMulAction H 𝒪[E]ˣ :=
    chosenFinitePlaceDecompositionGroupIntegerUnitsAction
      (K := K) (L := L) w₀
  let δ := subgroupGeneratorOfGenerator H σ hσ
  have hdecomp :=
    chosenFinitePlaceDecompositionGroupIntegerUnits_unramifiedHerbrand_subsingleton
      (K := K) (L := L) w₀ σ hσ hunram
  let eTensor := herbrandHMinusOneEquivariantMulEquiv
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits
      (K := K) (L := L) w₀)
    (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivInducedIntegerUnits_smul
      (K := K) (L := L) w₀)
    σ
  let eShapiro :=
    inducedHerbrandHMinusOneEquivOfFiniteCyclic (B := 𝒪[E]ˣ) H σ hσ
  refine ⟨fun x y ↦ eTensor.injective ?_⟩
  refine eShapiro.injective ?_
  exact @Subsingleton.elim _ hdecomp.2 _ _

end ChosenFinitePlace

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.FiniteIntegralNormPreimage
section




















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

















set_option autoImplicit false

/-!
# Integral finite-place preimages of local tensor norms

If a finite local component is both a determinant norm and a local
integer unit, its determinant-norm preimage can be chosen integral in
every factor of the canonical local tensor decomposition.  This is the local restricted-product
input needed to assemble pointwise local norm preimages globally.
-/

open scoped NumberField TensorProduct ValuativeRel NNReal
open NumberField IsDedekindDomain

noncomputable section


open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField
open ValuationTheory.Completion

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

universe u

omit [NumberField L] [IsGalois K L] in
/-- The finite-place completion comparison restricts to an inclusion of
integer-unit groups: an integral unit on the adic-completion side has an
integer-unit preimage on the absolute-value-completion side. -/
theorem exists_finitePlaceCompletionIntegerUnit_of_unitsEquiv_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x₀ :
      (HeightOneSpectrum.adicAbv K v₀).Completionˣ)
    (x : (v₀.adicCompletion K)ˣ)
    (hx :
      finitePlaceCompletionUnitsContinuousMulEquiv v₀ x₀ = x)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
    letI : Valued vK.Completion ℝ≥0 :=
      finitePlaceCompletionValued vK hvKna
    letI : ValuativeRel vK.Completion :=
      finitePlaceCompletionValuativeRel vK hvKna
    ∃ x₀O : 𝒪[vK.Completion]ˣ,
      integerUnitsToFieldUnits vK.Completion x₀O = x₀ := by
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let : Valued vK.Completion ℝ≥0 :=
    finitePlaceCompletionValued vK hvKna
  let : ValuativeRel vK.Completion :=
    finitePlaceCompletionValuativeRel vK hvKna
  rw [Submonoid.mem_units_iff] at hxUnit
  have hx₀norm :
      ‖(x₀ : vK.Completion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K)) hx
    have hnorm :
        ‖finitePlaceCompletionRingHom v₀
            (x₀ : vK.Completion)‖ =
          ‖(x₀ : vK.Completion)‖ :=
      (finitePlaceCompletionRingHom_isometry v₀).norm_map_of_map_zero
        (map_zero (finitePlaceCompletionRingHom v₀)) _
    rw [← hnorm]
    rw [show finitePlaceCompletionRingHom v₀
          (x₀ : vK.Completion) = (x : v₀.adicCompletion K) by
      exact hval]
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hxUnit.1
  have hx₀invnorm :
      ‖((x₀⁻¹ : vK.Completionˣ) : vK.Completion)‖ ≤ 1 := by
    have hval :=
      congrArg
        (fun q : (v₀.adicCompletion K)ˣ =>
          (q : v₀.adicCompletion K))
        (congrArg Inv.inv hx)
    have hnorm :
        ‖finitePlaceCompletionRingHom v₀
            ((x₀⁻¹ : vK.Completionˣ) : vK.Completion)‖ =
          ‖((x₀⁻¹ : vK.Completionˣ) : vK.Completion)‖ :=
      (finitePlaceCompletionRingHom_isometry v₀).norm_map_of_map_zero
        (map_zero (finitePlaceCompletionRingHom v₀)) _
    rw [← hnorm]
    rw [show finitePlaceCompletionRingHom v₀
          ((x₀⁻¹ : vK.Completionˣ) : vK.Completion) =
        ((x⁻¹ : (v₀.adicCompletion K)ˣ) :
          v₀.adicCompletion K) by
      exact hval]
    exact norm_le_one_of_mem_adicCompletionIntegers v₀ hxUnit.2
  let x₀O : 𝒪[vK.Completion]ˣ :=
    { val :=
        ⟨x₀,
          (finitePlaceCompletion_mem_integers_iff_norm_le_one
            vK hvKna (x₀ : vK.Completion)).2 hx₀norm⟩
      inv :=
        ⟨x₀⁻¹,
          by
            simpa using
              (finitePlaceCompletion_mem_integers_iff_norm_le_one
                vK hvKna
                ((x₀⁻¹ : vK.Completionˣ) :
                  vK.Completion)).2 hx₀invnorm⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  refine ⟨x₀O, ?_⟩
  apply Units.ext
  rfl

/-- If the norm of an extension-field unit comes from a base valuation-ring
unit, then the extension-field unit has normalized valuation zero. -/
theorem v_eq_zero_of_normUnits_eq_integerUnitsToFieldUnits
    (F E : Type u)
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [Valuation.HasExtension
      (ValuativeRel.valuation F) (ValuativeRel.valuation E)]
    [IsIntegralClosure 𝒪[E] 𝒪[F] E]
    (xO : 𝒪[F]ˣ)
    (y : Eˣ)
    (hy :
      LocalFieldTheory.normUnits F E y =
        integerUnitsToFieldUnits F xO) :
    v E (Additive.ofMul y) = 0 := by
  have hNormValuation :=
    v_normUnits_eq_residue_finrank_mul_of_isGalois F E y
  rw [hy, v_integerUnitsToFieldUnits] at hNormValuation
  have hf :
      (Module.finrank 𝓀[F] 𝓀[E] : Int) ≠ 0 := by
    exact_mod_cast
      (Module.finrank_pos :
        0 < Module.finrank 𝓀[F] 𝓀[E]).ne'
  exact
    (mul_eq_zero.mp hNormValuation.symm).resolve_left hf

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- A unit of a localized completion whose underlying element and inverse
have norm at most one determines an integer unit in the full completion. -/
theorem exists_absoluteValueCompletionIntegerUnit_of_localizedCompletion_norm_bounds
    (vK : AbsoluteValue K ℝ)
    (hvK : vK.IsNontrivial)
    (hvKna : IsNonarchimedean (vK : K → ℝ))
    (w : AbsoluteValueExtension vK L)
    (y : (LocalizedCompletion vK w)ˣ)
    (hy : ‖(y : LocalizedCompletion vK w)‖ ≤ 1)
    (hyInv :
      ‖((y⁻¹ : (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w)‖ ≤ 1) :
    ∃ yO :
        (absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w))ˣ,
      ((Units.map
        (absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w)).subtype yO :
          w.1.Completionˣ) :
        w.1.Completion) =
      ((y : LocalizedCompletion vK w) :
        w.1.Completion) := by
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let eW :=
    localizedCompletionEquivCompletion vK hvK w
  let yW : w.1.Completionˣ :=
    Units.mapEquiv eW.toMulEquiv y
  have hyWMem :
      (yW : w.1.Completion) ∈
        absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w) := by
    rw [mem_absoluteValueCompletionIntegers_iff]
    change ‖eW (y : LocalizedCompletion vK w)‖ ≤ 1
    change ‖(y : LocalizedCompletion vK w)‖ ≤ 1
    exact hy
  have hyWInvMem :
      ((yW⁻¹ : w.1.Completionˣ) : w.1.Completion) ∈
        absoluteValueCompletionIntegers w.1
          (absoluteValueExtension_isNonarchimedean
            vK hvKna w) := by
    rw [mem_absoluteValueCompletionIntegers_iff]
    change
      ‖eW
        (((y⁻¹ : (LocalizedCompletion vK w)ˣ) :
          LocalizedCompletion vK w))‖ ≤ 1
    change
      ‖((y⁻¹ : (LocalizedCompletion vK w)ˣ) :
        LocalizedCompletion vK w)‖ ≤ 1
    exact hyInv
  let yO :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          vK hvKna w))ˣ :=
    { val := ⟨yW, hyWMem⟩
      inv := ⟨yW⁻¹, by simpa using hyWInvMem⟩
      val_inv := by
        apply Subtype.ext
        simp
      inv_val := by
        apply Subtype.ext
        simp }
  refine ⟨yO, ?_⟩
  rfl

/-- A family of completion-integer units supported at one extension of a
finite place. -/
noncomputable def singleFinitePlaceIntegralUnitFamily
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ) :
    ∀ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      (absoluteValueCompletionIntegers u.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          u))ˣ := by
  classical
  exact fun u =>
    dite (w = u)
      (fun h => h ▸ y)
      (fun _ => 1)

/-- The integral local tensor unit represented by a unit in one completion
factor and by one in every other factor. -/
noncomputable def singleRelativeLocalTensorDecompositionIntegralUnit
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ) :
    relativeLocalTensorDecompositionIntegralUnitSubgroup
      (K := K) (L := L) v₀ :=
  (relativeLocalTensorDecompositionIntegralUnitSubgroupEquivPiUnits
    (K := K) (L := L) v₀).symm
      (singleFinitePlaceIntegralUnitFamily
        (K := K) (L := L) v₀ w y)

omit [NumberField L] [IsGalois K L] in
/-- The component of a singly supported integral tensor unit is the
corresponding member of its defining completion-unit family. -/
theorem finitePlaceLocalTensorDecompositionUnitsComponent_single
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ)
    (u :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L) :
    finitePlaceLocalTensorDecompositionUnitsComponent
        (K := K) (L := L) v₀ u
        (singleRelativeLocalTensorDecompositionIntegralUnit
          (K := K) (L := L) v₀ w y) =
      Units.map
        (absoluteValueCompletionIntegers u.1
          (absoluteValueExtension_isNonarchimedean
            (HeightOneSpectrum.adicAbv K v₀)
            (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
            u)).subtype
        (singleFinitePlaceIntegralUnitFamily
          (K := K) (L := L) v₀ w y u) := by
  have h :=
    congrFun
      ((relativeLocalTensorDecompositionIntegralUnitSubgroupEquivPiUnits
        (K := K) (L := L) v₀).apply_symm_apply
          (singleFinitePlaceIntegralUnitFamily
            (K := K) (L := L) v₀ w y)) u
  apply Units.ext
  exact congrArg Subtype.val
    (congrArg Units.val h)

omit [NumberField L] [IsGalois K L] in
/-- A singly supported integral tensor unit is integral in every completion
factor, together with its inverse. -/
theorem singleRelativeLocalTensorDecompositionIntegralUnit_isIntegral
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ) :
    RelativeLocalTensorDecompositionIntegralUnitAt
      (K := K) (L := L) v₀
      (singleRelativeLocalTensorDecompositionIntegralUnit
        (K := K) (L := L) v₀ w y) :=
  (mem_relativeLocalTensorDecompositionIntegralUnitSubgroup_iff
    (K := K) (L := L) v₀
    (singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y)).1
    (singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y).property

omit [NumberField L] [IsGalois K L] in
/-- The product of component norms of a singly supported integral tensor
unit is the norm of its supported component. -/
theorem prod_norm_finitePlaceLocalTensorDecompositionUnitsComponent_single_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ)
    (x₀ :
      (HeightOneSpectrum.adicAbv K v₀).Completionˣ)
    [Fintype
      (AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)]
    [∀ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      Algebra
        (HeightOneSpectrum.adicAbv K v₀).Completion
        u.1.Completion]
    [∀ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      Module.Finite
        (HeightOneSpectrum.adicAbv K v₀).Completion
        u.1.Completion]
    (hNorm :
      Algebra.norm
          (HeightOneSpectrum.adicAbv K v₀).Completion
          ((Units.map
            (absoluteValueCompletionIntegers w.1
              (absoluteValueExtension_isNonarchimedean
                (HeightOneSpectrum.adicAbv K v₀)
                (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
                w)).subtype y :
              w.1.Completionˣ) :
            w.1.Completion) =
        (x₀ : (HeightOneSpectrum.adicAbv K v₀).Completion)) :
    (∏ u :
        AbsoluteValueExtension
          (HeightOneSpectrum.adicAbv K v₀) L,
      Algebra.norm
        (HeightOneSpectrum.adicAbv K v₀).Completion
        (finitePlaceLocalTensorDecompositionUnitsComponent
          (K := K) (L := L) v₀ u
          (singleRelativeLocalTensorDecompositionIntegralUnit
            (K := K) (L := L) v₀ w y) :
          u.1.Completion)) =
      (x₀ : (HeightOneSpectrum.adicAbv K v₀).Completion) := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let z :
      (v₀.adicCompletion K ⊗[K] L)ˣ :=
    singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y
  have hComponents :
      ∀ u : AbsoluteValueExtension vK L,
        finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v₀ u z =
          Units.map
            (absoluteValueCompletionIntegers u.1
              (absoluteValueExtension_isNonarchimedean
                vK hvKna u)).subtype
            (singleFinitePlaceIntegralUnitFamily
              (K := K) (L := L) v₀ w y u) :=
    finitePlaceLocalTensorDecompositionUnitsComponent_single
      (K := K) (L := L) v₀ w y
  rw [Finset.prod_eq_single w]
  · rw [hComponents]
    have hSelf :
        singleFinitePlaceIntegralUnitFamily
            (K := K) (L := L) v₀ w y w =
          y := by
      change
        dite (w = w)
            (fun h => h ▸ y)
            (fun _ => 1) =
          y
      rw [dite_eq_left rfl]
    rw [hSelf]
    exact hNorm
  · intro u _ hu
    rw [hComponents]
    have hwu : w ≠ u := Ne.symm hu
    have hAway :
        singleFinitePlaceIntegralUnitFamily
            (K := K) (L := L) v₀ w y u =
          1 := by
      change
        dite (w = u)
            (fun h => h ▸ y)
            (fun _ => 1) =
          1
      rw [dite_eq_right hwu]
    rw [hAway]
    simp
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

omit [NumberField L] in
/-- The determinant norm of a singly supported integral tensor unit is the
norm of its unique nontrivial completion component. -/
theorem localTensorDetNorm_singleRelativeLocalTensorDecompositionIntegralUnit_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (w :
      AbsoluteValueExtension
        (HeightOneSpectrum.adicAbv K v₀) L)
    (y :
      (absoluteValueCompletionIntegers w.1
        (absoluteValueExtension_isNonarchimedean
          (HeightOneSpectrum.adicAbv K v₀)
          (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
          w))ˣ)
    (x₀ :
      (HeightOneSpectrum.adicAbv K v₀).Completionˣ)
    (hNorm :
      let vK := HeightOneSpectrum.adicAbv K v₀
      letI hK :=
        AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
      letI : SMul K w.1.Completion := hK.toSMul
      letI : Algebra vK.Completion w.1.Completion :=
        AbsoluteValue.completionAlgebra vK w.1 w.2
      Algebra.norm vK.Completion
        ((Units.map
          (absoluteValueCompletionIntegers w.1
            (absoluteValueExtension_isNonarchimedean
              vK
              (HeightOneSpectrum.isNonarchimedean_adicAbv K v₀)
              w)).subtype y :
            w.1.Completionˣ) :
          w.1.Completion) =
        (x₀ : vK.Completion)) :
    localTensorDetNorm
        (K := K) (L := L)
        (HeightOneSpectrum.adicAbv K v₀)
        ((finitePlaceLocalTensorUnitsEquiv
          (K := K) (L := L) v₀).symm
          (singleRelativeLocalTensorDecompositionIntegralUnit
            (K := K) (L := L) v₀ w y)) =
      x₀ := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let hvK := RayClass.adicAbv_isNontrivial v₀
  let hK :=
    AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  dsimp only at hNorm
  let :=
    completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : ∀ u : AbsoluteValueExtension vK L,
      Algebra vK.Completion u.1.Completion :=
    fun u =>
      AbsoluteValue.completionAlgebra vK u.1 u.2
  let : ∀ u : AbsoluteValueExtension vK L,
      Module.Finite vK.Completion u.1.Completion :=
    fun u =>
      completionModuleFinite vK hvK u
  let z :
      (v₀.adicCompletion K ⊗[K] L)ˣ :=
    singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w y
  let zA :
      (LocalTensorAlgebra (L := L) vK)ˣ :=
    (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v₀).symm z
  have hNormProduct :=
    RelativeIdeleGroup.localNorm_units_eq_prod
      vK hvK zA
  have hProduct :
      (∏ u : AbsoluteValueExtension vK L,
        Algebra.norm vK.Completion
          (finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v₀ u z :
              u.1.Completion)) =
        (x₀ : vK.Completion) :=
    prod_norm_finitePlaceLocalTensorDecompositionUnitsComponent_single_eq
      (K := K) (L := L) v₀ w y x₀ hNorm
  apply Units.ext
  change
    ((Units.map (Algebra.norm vK.Completion) zA :
        vK.Completionˣ) : vK.Completion) =
      (x₀ : vK.Completion)
  rw [hNormProduct]
  have hComponentEq :
      ∀ u : AbsoluteValueExtension vK L,
        completionTensorDecomposition_left
              (K := K) (L := L) vK hvK
              (zA : LocalTensorAlgebra (L := L) vK) u =
          (finitePlaceLocalTensorDecompositionUnitsComponent
            (K := K) (L := L) v₀ u z :
              u.1.Completion) := by
    intro u
    rfl
  simpa only [hComponentEq] using hProduct

set_option maxHeartbeats 500000 in
omit [NumberField L] in
private theorem exists_localizedCompletionNormPreimage_with_norm_bounds
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x : (v₀.adicCompletion K)ˣ)
    (hxNorm :
      x ∈ (_root_.localTensorNorm
        (K := K) (L := L) v₀).range)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let w := chosenFinitePlaceExtension (L := L) v₀
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    let E := LocalizedCompletion vK w
    ∃ x₀ : vK.Completionˣ,
      ∃ y : Eˣ,
        LocalFieldTheory.normUnits vK.Completion E y = x₀ ∧
          finitePlaceCompletionUnitsContinuousMulEquiv v₀ x₀ = x ∧
            ‖(y : E)‖ ≤ 1 ∧
              ‖((y⁻¹ : Eˣ) : E)‖ ≤ 1 := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let w := chosenFinitePlaceExtension (L := L) v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  let : FiniteDimensional vK.Completion E :=
    localizedCompletionModuleFinite vK hvK w
  let : IsGalois vK.Completion E :=
    HilbertRamification.algebraicLocalization_isGalois vK w
  let : NontriviallyNormedField vK.Completion :=
    absoluteValueExtension_completionNontriviallyNormedField vK hvK
  let : LocallyCompactSpace vK.Completion :=
    AbsoluteValue.Completion.locallyCompactSpace
      (finitePlaceCompletionBaseMap_isometry v₀)
  let : IsUltrametricDist vK.Completion :=
    completionIsUltrametricDist vK hvKna
  let : Valued vK.Completion ℝ≥0 :=
    finitePlaceCompletionValued vK hvKna
  let vC : Valuation vK.Completion ℝ≥0 := Valued.v
  let : vC.IsNontrivial :=
    (inferInstance :
      (NormedField.valuation (K := vK.Completion)).IsNontrivial)
  let : ValuativeRel vK.Completion :=
    finitePlaceCompletionValuativeRel vK hvKna
  let : vC.Compatible :=
    Valuation.Compatible.ofValuation vC
  let : ValuativeRel.IsNontrivial vK.Completion :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vC).2 inferInstance
  let vB := ValuativeRel.valuation vK.Completion
  let : vB.IsNontrivial := inferInstance
  let : IsValuativeTopology vK.Completion :=
    isValuativeTopology_of_valued_ofValuation
      vK.Completion ℝ≥0
  let : IsNonarchimedeanLocalField vK.Completion :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let : FiniteDimensional vK.Completion w.1.Completion :=
    completionModuleFinite vK hvK w
  let : ContinuousSMul vK.Completion w.1.Completion :=
    continuousSMul_of_algebraMap _ _
      (AbsoluteValue.completionMap_isometry vK w.1 w.2).continuous
  let : LocallyCompactSpace w.1.Completion :=
    LocallyCompactSpace.of_finiteDimensional_of_complete
      vK.Completion w.1.Completion
  let eE : E ≃ᵢ w.1.Completion :=
    { toEquiv :=
        (localizedCompletionEquivCompletion vK hvK w).toEquiv
      isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl }
  let : LocallyCompactSpace E :=
    (eE.toHomeomorph.locallyCompactSpace_iff).2 inferInstance
  let : IsUltrametricDist E :=
    localizedCompletionIsUltrametricDist vK w hvKna
  let : Valued E ℝ≥0 :=
    localizedCompletionFinitePlaceValued vK w hvKna
  let : ValuativeRel E :=
    localizedCompletionFinitePlaceValuativeRel vK w hvKna
  let vENorm : Valuation E ℝ≥0 := Valued.v
  let : vENorm.Compatible :=
    Valuation.Compatible.ofValuation vENorm
  let vE := ValuativeRel.valuation E
  let : Valuation.HasExtension vB vE :=
    localizedCompletionValuationHasExtension vK w hvKna
  let : vE.IsNontrivial :=
    Valuation.IsNontrivial.of_hasExtension vB vE
  let : ValuativeRel.IsNontrivial E :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vE).2 inferInstance
  let : IsValuativeTopology E :=
    isValuativeTopology_of_valued_ofValuation E ℝ≥0
  let : IsNonarchimedeanLocalField E :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }
  let : Algebra 𝒪[vK.Completion] E :=
    Algebra.ofSubsemiring 𝒪[vK.Completion]
  let : IsIntegralClosure 𝒪[E] 𝒪[vK.Completion] E :=
    localizedCompletionIsIntegralClosureWithExtension
      vK w hvK hvKna
  let : Module.Finite 𝒪[vK.Completion] 𝒪[E] :=
    integerRing_moduleFinite_of_isIntegralClosure
      vK.Completion E
  let e :=
    finitePlaceCompletionUnitsContinuousMulEquiv v₀
  have hxChosen :
      x ∈ chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v₀ := by
    rw [← finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
      (K := K) (L := L) v₀]
    exact hxNorm
  change
    x ∈ (localNormSubgroup vK.Completion E).map
      e.toMonoidHom at hxChosen
  rcases hxChosen with ⟨x₀, hx₀, hx₀map⟩
  have hx₀' :
      x₀ ∈ localNormSubgroup vK.Completion E :=
    hx₀
  rcases
      MonoidHom.mem_range.mp hx₀' with
    ⟨y, hy⟩
  have hx₀val :
      e x₀ = x :=
    hx₀map
  obtain ⟨x₀O, hx₀O⟩ :=
    exists_finitePlaceCompletionIntegerUnit_of_unitsEquiv_eq
      (K := K) v₀ x₀ x hx₀val hxUnit
  have hyValuation :
      v E (Additive.ofMul y) = 0 := by
    apply
      v_eq_zero_of_normUnits_eq_integerUnitsToFieldUnits
        vK.Completion E x₀O y
    exact hy.trans hx₀O.symm
  have hyValuationMap :
      valuationMap E (Additive.ofMul y) = 0 :=
    hyValuation
  let yO : 𝒪[E]ˣ :=
    integerUnitOfValuationMapZero E y hyValuationMap
  have hyO :
      integerUnitsToFieldUnits E yO = y :=
    integerUnitOfValuationMapZero_spec E y hyValuationMap
  have hyMem : (y : E) ∈ 𝒪[E] := by
    have hval :=
      congrArg (fun q : Eˣ => (q : E)) hyO
    rw [← hval]
    exact yO.val.property
  have hyInvMem :
      ((y⁻¹ : Eˣ) : E) ∈ 𝒪[E] := by
    have hInv :
        integerUnitsToFieldUnits E (yO⁻¹) = y⁻¹ := by
      rw [map_inv, hyO]
    have hval :=
      congrArg (fun q : Eˣ => (q : E)) hInv
    rw [← hval]
    exact (yO⁻¹).val.property
  have hyNorm : ‖(y : E)‖ ≤ 1 :=
    (localizedCompletion_mem_integers_iff_norm_le_one
      vK w hvKna (y : E)).1 hyMem
  have hyInvNorm : ‖((y⁻¹ : Eˣ) : E)‖ ≤ 1 :=
    (localizedCompletion_mem_integers_iff_norm_le_one
      vK w hvKna _).1 hyInvMem
  exact ⟨x₀, y, hy, hx₀val, hyNorm, hyInvNorm⟩

omit [NumberField L] in
private theorem exists_singleFinitePlaceIntegralUnit_norm_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x : (v₀.adicCompletion K)ˣ)
    (hxNorm :
      x ∈ (_root_.localTensorNorm
        (K := K) (L := L) v₀).range)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    let vK := HeightOneSpectrum.adicAbv K v₀
    let w := chosenFinitePlaceExtension (L := L) v₀
    let hvKna : IsNonarchimedean (vK : K → ℝ) :=
      HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
    letI : SMul K w.1.Completion := hK.toSMul
    letI : Algebra vK.Completion w.1.Completion :=
      AbsoluteValue.completionAlgebra vK w.1 w.2
    ∃ x₀ : vK.Completionˣ,
      ∃ yO :
          (absoluteValueCompletionIntegers w.1
            (absoluteValueExtension_isNonarchimedean
              vK hvKna w))ˣ,
        Algebra.norm vK.Completion
            ((Units.map
              (absoluteValueCompletionIntegers w.1
                (absoluteValueExtension_isNonarchimedean
                  vK hvKna w)).subtype yO :
                w.1.Completionˣ) :
              w.1.Completion) =
            (x₀ : vK.Completion) ∧
          finitePlaceCompletionUnitsContinuousMulEquiv v₀ x₀ = x := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let w := chosenFinitePlaceExtension (L := L) v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := LocalizedCompletion vK w
  obtain ⟨x₀, y, hy, hx₀val, hyNorm, hyInvNorm⟩ :=
    exists_localizedCompletionNormPreimage_with_norm_bounds
      (K := K) (L := L) v₀ x hxNorm hxUnit
  obtain ⟨yO, hyO⟩ :=
    exists_absoluteValueCompletionIntegerUnit_of_localizedCompletion_norm_bounds
      (K := K) (L := L) vK hvK hvKna w y hyNorm hyInvNorm
  let eW :=
    localizedCompletionEquivCompletion vK hvK w
  have hNormTransport :
      Algebra.norm vK.Completion
          ((y : E) : w.1.Completion) =
        (x₀ : vK.Completion) := by
    change
      Algebra.norm vK.Completion
          (eW (y : E)) =
        (x₀ : vK.Completion)
    rw [Algebra.norm_eq_of_algEquiv eW]
    exact congrArg Units.val hy
  have hNorm :
      Algebra.norm vK.Completion
          ((Units.map
            (absoluteValueCompletionIntegers w.1
              (absoluteValueExtension_isNonarchimedean
                vK hvKna w)).subtype yO :
              w.1.Completionˣ) :
            w.1.Completion) =
        (x₀ : vK.Completion) := by
    calc
      _ = Algebra.norm vK.Completion
          ((y : E) : w.1.Completion) :=
        congrArg (Algebra.norm vK.Completion) hyO
      _ = (x₀ : vK.Completion) := hNormTransport
  exact ⟨x₀, yO, hNorm, hx₀val⟩

omit [NumberField L] in
/-- A local integer unit in the finite tensor-norm image has a preimage
which is integral, together with its inverse, in every factor of the
canonical local tensor decomposition. -/
theorem exists_localTensorDecompositionIntegralUnit_localTensorNorm_eq
    (v₀ : HeightOneSpectrum (𝓞 K))
    (x : (v₀.adicCompletion K)ˣ)
    (hxNorm :
      x ∈ (_root_.localTensorNorm
        (K := K) (L := L) v₀).range)
    (hxUnit :
      x ∈ (v₀.adicCompletionIntegers K).units) :
    ∃ z : (v₀.adicCompletion K ⊗[K] L)ˣ,
      _root_.localTensorNorm
          (K := K) (L := L) v₀ z = x ∧
        RelativeLocalTensorDecompositionIntegralUnitAt
          (K := K) (L := L) v₀ z := by
  classical
  let vK := HeightOneSpectrum.adicAbv K v₀
  let w := chosenFinitePlaceExtension (L := L) v₀
  let hvK : vK.IsNontrivial :=
    RayClass.adicAbv_isNontrivial v₀
  let hvKna : IsNonarchimedean (vK : K → ℝ) :=
    HeightOneSpectrum.isNonarchimedean_adicAbv K v₀
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := K) w.1
  let : SMul K w.1.Completion := hK.toSMul
  let : Algebra vK.Completion w.1.Completion :=
    AbsoluteValue.completionAlgebra vK w.1 w.2
  obtain ⟨x₀, yWO, hNorm, hx₀val⟩ :=
    exists_singleFinitePlaceIntegralUnit_norm_eq
      (K := K) (L := L) v₀ x hxNorm hxUnit
  let z : (v₀.adicCompletion K ⊗[K] L)ˣ :=
    singleRelativeLocalTensorDecompositionIntegralUnit
      (K := K) (L := L) v₀ w yWO
  have hzIntegral :
      RelativeLocalTensorDecompositionIntegralUnitAt
        (K := K) (L := L) v₀ z :=
    singleRelativeLocalTensorDecompositionIntegralUnit_isIntegral
      (K := K) (L := L) v₀ w yWO
  refine ⟨z, ?_, hzIntegral⟩
  let zA :
      (LocalTensorAlgebra (L := L) vK)ˣ :=
    (finitePlaceLocalTensorUnitsEquiv
      (K := K) (L := L) v₀).symm z
  have hTensorNormSingle :
      localTensorDetNorm
          (K := K) (L := L) vK
          ((finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v₀).symm
            (singleRelativeLocalTensorDecompositionIntegralUnit
              (K := K) (L := L) v₀ w yWO)) =
        x₀ :=
      localTensorDetNorm_singleRelativeLocalTensorDecompositionIntegralUnit_eq
        (K := K) (L := L) v₀ w yWO x₀ hNorm
  have hTensorNorm :
      localTensorDetNorm
          (K := K) (L := L) vK zA = x₀ := by
    simpa only [zA, z] using hTensorNormSingle
  let e :=
    finitePlaceCompletionUnitsContinuousMulEquiv v₀
  calc
    _root_.localTensorNorm
        (K := K) (L := L) v₀ z =
      _root_.localTensorNorm
          (K := K) (L := L) v₀
          (finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v₀ zA) := by
        congr 1
        exact
          ((finitePlaceLocalTensorUnitsEquiv
            (K := K) (L := L) v₀).apply_symm_apply z).symm
    _ =
      e
        (localTensorDetNorm
          (K := K) (L := L) vK zA) :=
      (finitePlaceLocalTensorNorm_commutes
        (K := K) (L := L) v₀ zA).symm
    _ = e x₀ := congrArg e hTensorNorm
    _ = x := hx₀val

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.SPlaces.OutsideIntegralInduced.All
section















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/












set_option autoImplicit false

/-!
# Integral induced blocks away from the exceptional places

This is the public import entry point for the local integral induced-block
construction and its chosen-finite-place specialization.
-/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Norm
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Absolute and relative norms of ideles

This module exposes the absolute norm on the idele group and assembles
compatible local determinant-norm preimages into a global relative idele.
-/

open scoped NumberField TensorProduct RestrictedProduct
open NumberField IsDedekindDomain

noncomputable section


variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
/-- Assemble compatible local determinant-norm preimages into an actual
relative idele.  The only restricted-product input is simultaneous
basis-integrality of the finite preimage and its inverse at almost every
finite place. -/
theorem exists_relativeIdele_norm_eq_of_localTensorPreimages
    (a : IdeleGroup K)
    (zInfinite :
      ∀ w : InfinitePlace K,
        (w.Completion ⊗[K] L)ˣ)
    (zFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        (w.adicCompletion K ⊗[K] L)ˣ)
    (hInfinite :
      ∀ w : InfinitePlace K,
        infiniteTensorDetNorm (K := K) (L := L) w
            (zInfinite w) =
          IdeleGroup.infiniteComponent w a)
    (hFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        _root_.localTensorNorm
            (K := K) (L := L) w (zFinite w) =
          IdeleGroup.finiteComponent w a)
    (hIntegral :
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        RelativeBasisIntegralUnitAt
          (K := K) (L := L) w (zFinite w)) :
    ∃ z : RelativeIdeleGroup K L,
      RelativeIdeleGroup.norm K L z = a := by
  let d : RelativeLocalIdeleData (K := K) (L := L) :=
    { infinite := zInfinite
      finite := zFinite
      eventually_integral := fun i =>
        hIntegral.mono fun w hw =>
          relativeBasisIntegralAt_repr_mem
            (K := K) (L := L) w _ hw.1 i
      eventually_inverse_integral := fun i =>
        hIntegral.mono fun w hw =>
          relativeBasisIntegralAt_repr_mem
            (K := K) (L := L) w _ hw.2 i }
  refine
    ⟨relativeIdeleOfLocalData (K := K) (L := L) d, ?_⟩
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      IdeleGroup.infiniteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeIdeleOfLocalData
              (K := K) (L := L) d)) =
        IdeleGroup.infiniteComponent w a
    rw [RelativeIdeleGroup.infiniteComponent_norm,
      relativeIdeleOfLocalData_infiniteComponent]
    exact hInfinite w
  · apply RestrictedProduct.ext
    intro w
    change
      IdeleGroup.finiteComponent w
          (RelativeIdeleGroup.norm K L
            (relativeIdeleOfLocalData
              (K := K) (L := L) d)) =
        IdeleGroup.finiteComponent w a
    rw [RelativeIdeleGroup.finiteComponent_norm,
      relativeIdeleOfLocalData_finiteComponent]
    exact hFinite w

omit [NumberField L] [IsGalois K L] in
/-- Membership in every local norm image, together with a restricted
choice of finite local preimages, implies membership in the image of the
global relative-idele norm. -/
theorem idele_mem_relativeNorm_range_of_localNorms_with_integralPreimages
    (a : IdeleGroup K)
    (hInfinite :
      ∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w)
    (zFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        (w.adicCompletion K ⊗[K] L)ˣ)
    (hFinite :
      ∀ w : HeightOneSpectrum (𝓞 K),
        _root_.localTensorNorm
            (K := K) (L := L) w (zFinite w) =
          IdeleGroup.finiteComponent w a)
    (hIntegral :
      ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
        RelativeBasisIntegralUnitAt
          (K := K) (L := L) w (zFinite w)) :
    a ∈ (RelativeIdeleGroup.norm K L).range := by
  have hInfinite' :
      ∀ w : InfinitePlace K,
        ∃ z : (w.Completion ⊗[K] L)ˣ,
          infiniteTensorDetNorm (K := K) (L := L) w z =
            IdeleGroup.infiniteComponent w a := by
    intro w
    simpa [infiniteTensorNormSubgroup] using hInfinite w
  choose zInfinite hNorm using hInfinite'
  obtain ⟨z, hz⟩ :=
    exists_relativeIdele_norm_eq_of_localTensorPreimages
      (K := K) (L := L) a zInfinite zFinite hNorm hFinite hIntegral
  exact ⟨z, hz⟩

omit [NumberField L] [IsGalois K L] in
/-- Every global relative-idele norm belongs to each finite local
determinant-norm image. -/
theorem finiteComponent_mem_localTensorNorm_range_of_mem_relativeNorm_range
    (a : IdeleGroup K)
    (ha : a ∈ (RelativeIdeleGroup.norm K L).range)
    (w : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup.finiteComponent w a ∈
      (_root_.localTensorNorm
        (K := K) (L := L) w).range := by
  obtain ⟨z, rfl⟩ := ha
  exact
    ⟨RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w z,
      (RelativeIdeleGroup.finiteComponent_norm
        (K := K) (L := L) w z).symm⟩

omit [NumberField L] [IsGalois K L] in
/-- Every global relative-idele norm belongs to each infinite local
determinant-norm image. -/
theorem infiniteComponent_mem_infiniteTensorNormSubgroup_of_mem_relativeNorm_range
    (a : IdeleGroup K)
    (ha : a ∈ (RelativeIdeleGroup.norm K L).range)
    (w : InfinitePlace K) :
    IdeleGroup.infiniteComponent w a ∈
      infiniteTensorNormSubgroup
        (K := K) (L := L) w := by
  obtain ⟨z, rfl⟩ := ha
  exact
    ⟨RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w z,
      (RelativeIdeleGroup.infiniteComponent_norm
        (K := K) (L := L) w z).symm⟩

/-- **Local-to-global norm criterion for ideles.**  An idele is an
actual global relative-idele norm if and only if all of its finite and
infinite components belong to the corresponding determinant-norm
images.  The restrictedness of the global preimage is automatic: at the
cofinitely many places where the given idele is a local integer unit, the
finite local preimage is chosen valuation-integral and is therefore
basis-integral away from the fixed discriminant support. -/
theorem mem_relativeIdeleNorm_range_iff_localTensorNorms
    (a : IdeleGroup K) :
    a ∈ (RelativeIdeleGroup.norm K L).range ↔
      (∀ w : InfinitePlace K,
        IdeleGroup.infiniteComponent w a ∈
          infiniteTensorNormSubgroup
            (K := K) (L := L) w) ∧
      (∀ w : HeightOneSpectrum (𝓞 K),
        IdeleGroup.finiteComponent w a ∈
          (_root_.localTensorNorm
            (K := K) (L := L) w).range) := by
  constructor
  · intro ha
    exact
      ⟨fun w =>
          infiniteComponent_mem_infiniteTensorNormSubgroup_of_mem_relativeNorm_range
            (K := K) (L := L) a ha w,
        fun w =>
          finiteComponent_mem_localTensorNorm_range_of_mem_relativeNorm_range
            (K := K) (L := L) a ha w⟩
  · rintro ⟨hInfinite, hFinite⟩
    have hChoice :
        ∀ w : HeightOneSpectrum (𝓞 K),
          ∃ z : (w.adicCompletion K ⊗[K] L)ˣ,
            _root_.localTensorNorm
                (K := K) (L := L) w z =
              IdeleGroup.finiteComponent w a ∧
            (IdeleGroup.finiteComponent w a ∈
                (w.adicCompletionIntegers K).units →
              RelativeLocalTensorDecompositionIntegralUnitAt
                (K := K) (L := L) w z) := by
      intro w
      by_cases hwUnit :
          IdeleGroup.finiteComponent w a ∈
            (w.adicCompletionIntegers K).units
      · obtain ⟨z, hz, hzIntegral⟩ :=
          exists_localTensorDecompositionIntegralUnit_localTensorNorm_eq
            (K := K) (L := L) w
            (IdeleGroup.finiteComponent w a)
            (hFinite w) hwUnit
        exact ⟨z, hz, fun _ => hzIntegral⟩
      · obtain ⟨z, hz⟩ := hFinite w
        exact ⟨z, hz, fun h => (hwUnit h).elim⟩
    choose zFinite hFiniteNorm hFiniteIntegral using hChoice
    have hEventuallyUnit :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          IdeleGroup.finiteComponent w a ∈
            (w.adicCompletionIntegers K).units := by
      simpa [IdeleGroup.finiteComponent_apply] using
        FiniteIdeleGroup.eventually_mem_localUnits a.2
    have hIntegral :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          RelativeBasisIntegralUnitAt
            (K := K) (L := L) w (zFinite w) := by
      filter_upwards [
        hEventuallyUnit,
        (integralTensorComparisonBadPlaces
          (K := K) (L := L)).eventually_cofinite_notMem] with
          w hwUnit hwBad
      exact
        localTensorDecompositionIntegralUnit_imp_relativeBasisIntegralUnitAt_of_notMem
          (K := K) (L := L) w hwBad
          (hFiniteIntegral w hwUnit)
    exact
      idele_mem_relativeNorm_range_of_localNorms_with_integralPreimages
        (K := K) (L := L) a hInfinite zFinite hFiniteNorm hIntegral

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Relative.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-! # Relative ideles, tensor norms, and support -/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The norm on ordinary ideles

The relative idele group carries the determinant norm.  The
scalar-extension equivalence with the ordinary ideles of the extension
field transports that existing norm to the usual map
`N_{L/K} : I_L → I_K`.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The ordinary idele norm `N_{L/K} : I_L → I_K`, transported from
the determinant norm on the relative idele group. -/
noncomputable def norm :
    IdeleGroup L →* IdeleGroup K :=
  (RelativeIdeleGroup.norm K L).comp
    (relativeIdeleBaseChangeMulEquiv
      (K := K) (L := L)).symm.toMonoidHom

@[simp]
theorem norm_relativeIdeleBaseChangeMulEquiv
    (z : RelativeIdeleGroup K L) :
    norm K L
        (relativeIdeleBaseChangeMulEquiv
          (K := K) (L := L) z) =
      RelativeIdeleGroup.norm K L z := by
  simp [norm]

/-- On principal ideles, the ordinary idele norm is induced by the
field norm. -/
@[simp]
theorem norm_principalIdele
    (x : Lˣ) :
    norm K L (principalIdele L x) =
      principalIdele K (Units.map (Algebra.norm K) x) := by
  rw [← relativeIdeleBaseChangeMulEquiv_principalIdele
    (K := K) (L := L) x]
  rw [norm_relativeIdeleBaseChangeMulEquiv,
    RelativeIdeleGroup.norm_principalIdele]

end IdeleGroup

universe u v

variable
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- The ordinary idele-class norm `N_{L/K} : C_L → C_K`. -/
noncomputable def ideleClassNorm :
    IdeleClassGroup L →* IdeleClassGroup K :=
  QuotientGroup.map
    (IdeleGroup.principalSubgroup L)
    (IdeleGroup.principalSubgroup K)
    (IdeleGroup.norm K L)
    (by
      rintro _ ⟨x, rfl⟩
      exact
        ⟨Units.map (Algebra.norm K) x,
          (IdeleGroup.norm_principalIdele K L x).symm⟩)

@[simp]
theorem ideleClassNorm_mk
    (a : IdeleGroup L) :
    ideleClassNorm K L
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L) a) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L a) :=
  rfl

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.NormComparison
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Relative and ordinary idele-class norms

The determinant norm on relative ideles and the ordinary idele norm give
the same map after the canonical scalar-extension equivalence
`C(𝔸_K ⊗_K L) ≃ C_L`.  This comparison lets the cohomological results
proved in relative coordinates be stated with the usual norm
`N_{L/K} : C_L → C_K`.
-/

open scoped NumberField
open NumberField

noncomputable section

namespace RelativeIdeleGroup

universe u v w

variable
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [NumberField K]
    [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    [FiniteDimensional K L] [FiniteDimensional K M]

/-- A field embedding into an ambient finite extension, descended from
relative ideles to the existing relative idele class groups. -/
noncomputable def classEmbedding
    (f : L →ₐ[K] M) :
    RelativeIdeleGroup.ClassGroup K L →*
      RelativeIdeleGroup.ClassGroup K M :=
  QuotientGroup.map
    (RelativeIdeleGroup.principalSubgroup K L)
    (RelativeIdeleGroup.principalSubgroup K M)
    (RelativeIdeleGroup.ideleEmbedding f)
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨Units.map f x, ?_⟩
      apply Units.ext
      rfl)

omit [FiniteDimensional K L] [FiniteDimensional K M] in
@[simp]
theorem classEmbedding_mk
    (f : L →ₐ[K] M)
    (a : RelativeIdeleGroup K L) :
    classEmbedding f
        (QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L) a) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (RelativeIdeleGroup.ideleEmbedding f a) :=
  rfl

/-- The Galois product formula after descent to relative idele classes. -/
theorem classInclusion_ideleClassNorm_eq_prod_conjugates
    [IsGalois K L]
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classInclusion K L
        (RelativeIdeleGroup.classNorm K L c) =
      ∏ σ : L ≃ₐ[K] L, σ • c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (RelativeIdeleGroup.inclusion K L
          (RelativeIdeleGroup.norm K L a)) =
      ∏ σ : L ≃ₐ[K] L,
        QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K L)
          (σ • a)
  rw [RelativeIdeleGroup.inclusion_norm_eq_prod_conjugates]
  exact map_prod
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K L))
    (fun σ : L ≃ₐ[K] L => σ • a)
    Finset.univ

variable [Algebra L M] [IsScalarTower K L M] [IsGalois K M]

local instance fixingSubextensionQuotientFintype :
    Fintype
      ((M ≃ₐ[K] M) ⧸
        RelativeIdeleGroup.fixingSubextension
          (K := K) (L := L) (M := M)) :=
  Fintype.ofFinite _

/-- The embedded-subextension norm formula after descent to relative
idele classes.  No normality of `L / K` is assumed. -/
theorem classInclusion_ideleClassNorm_eq_prod_embeddings
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) =
      ∏ f : L →ₐ[K] M,
        RelativeIdeleGroup.classEmbedding f c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K M)
        (RelativeIdeleGroup.inclusion K M
          (RelativeIdeleGroup.norm K L a)) =
      ∏ f : L →ₐ[K] M,
        QuotientGroup.mk'
          (RelativeIdeleGroup.principalSubgroup K M)
          (RelativeIdeleGroup.ideleEmbedding f a)
  rw [RelativeIdeleGroup.inclusion_norm_eq_prod_embeddings]
  exact map_prod
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup K M))
    (fun f : L →ₐ[K] M =>
      RelativeIdeleGroup.ideleEmbedding f a)
    Finset.univ

/-- Coset form of the embedded-subextension norm formula on relative
idele classes. -/
theorem classInclusion_ideleClassNorm_eq_prod_galoisCosets
    (c : RelativeIdeleGroup.ClassGroup K L) :
    RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) =
      ∏ q :
          (M ≃ₐ[K] M) ⧸
            RelativeIdeleGroup.fixingSubextension
              (K := K) (L := L) (M := M),
        RelativeIdeleGroup.classEmbedding
          (RelativeIdeleGroup.cosetEquivEmbedding q) c := by
  calc
    RelativeIdeleGroup.classInclusion K M
        (RelativeIdeleGroup.classNorm K L c) =
        ∏ f : L →ₐ[K] M,
          RelativeIdeleGroup.classEmbedding f c :=
      RelativeIdeleGroup.classInclusion_ideleClassNorm_eq_prod_embeddings c
    _ =
        ∏ q :
            (M ≃ₐ[K] M) ⧸
              RelativeIdeleGroup.fixingSubextension
                (K := K) (L := L) (M := M),
          RelativeIdeleGroup.classEmbedding
            (RelativeIdeleGroup.cosetEquivEmbedding q) c := by
      exact
        ((RelativeIdeleGroup.cosetEquivEmbedding
          (K := K) (L := L) (M := M)).prod_comp
            (fun f ↦ RelativeIdeleGroup.classEmbedding f c)).symm

end RelativeIdeleGroup

variable
    {K L : Type*}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]

omit [IsGalois K L] in
/-- The relative determinant norm is the ordinary idele-class norm after
the canonical base-change equivalence. -/
@[simp]
theorem ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
    (c : RelativeIdeleGroup.ClassGroup K L) :
    _root_.ideleClassNorm K L
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) c) =
      RelativeIdeleGroup.classNorm K L c := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (IdeleGroup.norm K L
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := L) a)) =
      QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (RelativeIdeleGroup.norm K L a)
  rw [IdeleGroup.norm_relativeIdeleBaseChangeMulEquiv]

omit [IsGalois K L] in
/-- The ordinary and relative presentations define the same norm subgroup
of `C_K`. -/
theorem ordinaryIdeleClassNorm_range_eq_relative :
    (_root_.ideleClassNorm K L).range =
      (RelativeIdeleGroup.classNorm K L).range := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    refine
      ⟨(relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L)).symm d, ?_⟩
    simpa using
      (ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
        (K := K) (L := L)
        ((relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L)).symm d)).symm
  · rintro ⟨d, rfl⟩
    exact
      ⟨relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := L) d,
        ordinaryIdeleClassNorm_relativeIdeleClassBaseChange
          (K := K) (L := L) d⟩

end

end
