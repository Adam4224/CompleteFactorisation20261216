-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0164
public import DZ436.P0163
public import DZ436.P0161
public import DZ436.P0156
public import DZ436.P0104
public import DZ436.P0034
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.Galois.Abelian
public import DZ436.P0055
public import DZ436.P0135
public import DZ436.P0154
public import DZ436.P0079
public import DZ436.P0052
public import DZ436.P0013
public import DZ436.P0021
public import DZ436.P0009
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitFrobeniusFixed
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: higher units fix the primitive point

If `a` is congruent to one modulo `T^(n+1)`, the completed the completed theta-intertwining theorem
Frobenius attached to `a` acts trivially on the standard primitive
`(n+1)`-division point.
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

noncomputable local instance equalCharacteristicHigherUnitFixedBaseAlgebra
    (F : LocalField K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedFrobeniusFixedBaseAlgebra F

/-- States the theorem `equalCharacteristicCompletedFrobeniusAlgEquiv_primitiveRoot_fixed_of_mem_higherUnit`. -/
theorem
    equalCharacteristicCompletedFrobeniusAlgEquiv_primitiveRoot_fixed_of_mem_higherUnit
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    equalCharacteristicCompletedFrobeniusAlgEquiv F a n
        (equalCharacteristicCompletedPrimitiveRoot F n) =
      equalCharacteristicCompletedPrimitiveRoot F n := by
  have hainv : a⁻¹ ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n :=
    (equalCharacteristicLubinTateHigherUnitSubgroup F n).inv_mem ha
  have hdvd : PowerSeries.X ^ (n + 1) ∣
      ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) - 1 := by
    rw [← Ideal.mem_span_singleton]
    exact
      (mem_equalCharacteristicLubinTateHigherUnitSubgroup F n a⁻¹).1 hainv
  have hcoeff : ∀ j < n + 1,
      PowerSeries.coeff j
          ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) =
        PowerSeries.coeff j (1 : F.residueField⟦X⟧) := by
    intro j hj
    have hz := PowerSeries.X_pow_dvd_iff.mp hdvd j hj
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  have hbracket :
      equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicCompletedLevelResidueHom F n)
          (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
          ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧)
          (equalCharacteristicCompletedPrimitiveRoot F n) =
        equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicCompletedLevelResidueHom F n)
          (equalCharacteristicCompletedLevelUniformizer F n) (n + 1) 1
          (equalCharacteristicCompletedPrimitiveRoot F n) :=
    DFunLike.congr_fun
      (equalCharacteristicLubinTateAmbientBracket_eq_of_coeff_eq F
        (equalCharacteristicCompletedLevelResidueHom F n)
        (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
        ((a⁻¹ : F.residueField⟦X⟧ˣ) : F.residueField⟦X⟧) 1 hcoeff)
      (equalCharacteristicCompletedPrimitiveRoot F n)
  rw [equalCharacteristicCompletedFrobeniusAlgEquiv_apply]
  change equalCharacteristicCompletedFrobeniusLiftEquiv F n a⁻¹
      (equalCharacteristicCompletedPrimitiveRoot F n) = _
  rw [equalCharacteristicCompletedFrobeniusLiftEquiv_primitiveRoot,
    equalCharacteristicCompletedUnitRoot]
  exact hbracket.trans
    (equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion F
      (equalCharacteristicCompletedLevelResidueHom F n)
      (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
      (equalCharacteristicCompletedPrimitiveRoot F n)
      (equalCharacteristicCompletedPrimitiveRoot_torsion F n))

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitLevelMapFixed
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: higher-unit Frobenius fixes the standard level map
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

/-- Two ring homomorphisms out of a power-basis extension agree pointwise
once they agree on the base field and on the power-basis generator. -/
private theorem ringHom_apply_eq_of_powerBasis
    {B L C : Type*} [Field B] [Field L] [Algebra B L] [Field C]
    (pb : PowerBasis B L) (delta : C →+* C) (f : L →+* C)
    (hgen : delta (f pb.gen) = f pb.gen)
    (hbase : ∀ b : B,
      delta (f (algebraMap B L b)) = f (algebraMap B L b))
    (x : L) :
    delta (f x) = f x := by
  let phi : L →+* C := delta.comp f
  let : Algebra B C := (f.comp (algebraMap B L)).toAlgebra
  let phiAlg : L →ₐ[B] C :=
    { phi with commutes' := hbase }
  let fAlg : L →ₐ[B] C :=
    { f with commutes' := fun _ => rfl }
  have h : phiAlg = fAlg := pb.algHom_ext hgen
  exact DFunLike.congr_fun h x

@[reducible] noncomputable local instance equalCharacteristicHigherUnitMapBaseAlgebra
    (F : LocalField K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedLevelBaseAlgebra F

@[reducible] noncomputable local instance equalCharacteristicHigherUnitMapLevelAlgebra
    (F : LocalField K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelLaurentAlgebra F n

local instance equalCharacteristicHigherUnitMapScalarTower
    (F : LocalField K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

 noncomputable def higherUnitLevelMapRingHom
    (F : LocalField K) [CharP K F.residueCharacteristic] (n : ℕ) :
    equalCharacteristicLubinTateLevelField F n →+*
      equalCharacteristicCompletedLevelField F n :=
  (equalCharacteristicLubinTateLevelFieldToCompleted F n).toRingHom

private theorem higherUnitLevelMapRingHom_apply
    (F : LocalField K) [CharP K F.residueCharacteristic] (n : ℕ)
    (x : equalCharacteristicLubinTateLevelField F n) :
    higherUnitLevelMapRingHom F n x =
      equalCharacteristicLubinTateLevelFieldToCompleted F n x :=
  rfl

/-- The canonical finite-level embedding into the completed level, regarded
as a ring homomorphism.  This is the lightweight interface used by consumers
that do not need to reconstruct its concrete algebra structures. -/
noncomputable def equalCharacteristicLubinTateLevelFieldToCompletedRingHom
    (F : LocalField K) [CharP K F.residueCharacteristic] (n : ℕ) :
    equalCharacteristicLubinTateLevelField F n →+*
      equalCharacteristicCompletedLevelField F n :=
  higherUnitLevelMapRingHom F n

/-- States the theorem `equalCharacteristicLubinTateLevelFieldToCompletedRingHom_algebraMap`. -/
@[simp]
theorem equalCharacteristicLubinTateLevelFieldToCompletedRingHom_algebraMap
    (F : LocalField K) [CharP K F.residueCharacteristic]
    (n : ℕ) (b : F.residueField⸨X⸩) :
    equalCharacteristicLubinTateLevelFieldToCompletedRingHom F n
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n) b) =
      algebraMap F.residueField⸨X⸩
        (equalCharacteristicCompletedLevelField F n) b := by
  change (equalCharacteristicLubinTateLevelFieldToCompleted F n)
    (algebraMap F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) b) = _
  exact (equalCharacteristicLubinTateLevelFieldToCompleted F n).commutes b

 noncomputable def higherUnitFrobeniusRingHom
    (F : LocalField K) [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedLevelField F n →+*
      equalCharacteristicCompletedLevelField F n :=
  (equalCharacteristicCompletedFrobeniusAlgEquiv F a n).toRingEquiv.toRingHom

private theorem higherUnitFrobeniusRingHom_apply
    (F : LocalField K) [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : equalCharacteristicCompletedLevelField F n) :
    higherUnitFrobeniusRingHom F a n x =
      equalCharacteristicCompletedFrobeniusAlgEquiv F a n x :=
  rfl

private theorem higherUnitLevelMapRingHom_gen
    (F : LocalField K) [CharP K F.residueCharacteristic] (n : ℕ) :
    higherUnitLevelMapRingHom F n
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicCompletedPrimitiveRoot F n := by
  change (equalCharacteristicLubinTateLevelFieldToCompleted F n)
    (equalCharacteristicLubinTateLevelPowerBasis F n).gen = _
  rw [equalCharacteristicLubinTateLevelPowerBasis,
    IntermediateField.adjoin.powerBasis_gen,
    equalCharacteristicLubinTateLevelFieldToCompleted_generator]

private theorem higherUnitFrobeniusRingHom_levelMap_algebraMap
    (F : LocalField K) [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ) (b : F.residueField⸨X⸩) :
    higherUnitFrobeniusRingHom F a n
        (higherUnitLevelMapRingHom F n
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicLubinTateLevelField F n) b)) =
      higherUnitLevelMapRingHom F n
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n) b) := by
  rw [higherUnitFrobeniusRingHom_apply,
    higherUnitLevelMapRingHom_apply]
  rw [(equalCharacteristicLubinTateLevelFieldToCompleted F n).commutes b]
  exact (equalCharacteristicCompletedFrobeniusAlgEquiv F a n).commutes b

private theorem higherUnitLevelMap_fixed_core
    (F : LocalField K) [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n)
    (x : equalCharacteristicLubinTateLevelField F n) :
    higherUnitFrobeniusRingHom F a n (higherUnitLevelMapRingHom F n x) =
      higherUnitLevelMapRingHom F n x := by
  apply ringHom_apply_eq_of_powerBasis
    (equalCharacteristicLubinTateLevelPowerBasis F n)
    (higherUnitFrobeniusRingHom F a n)
    (higherUnitLevelMapRingHom F n)
  · rw [higherUnitLevelMapRingHom_gen,
      higherUnitFrobeniusRingHom_apply]
    exact
      equalCharacteristicCompletedFrobeniusAlgEquiv_primitiveRoot_fixed_of_mem_higherUnit
        F a n ha
  · exact higherUnitFrobeniusRingHom_levelMap_algebraMap F a n

/-- States the theorem `equalCharacteristicCompletedFrobeniusAlgEquiv_comp_levelFieldToCompleted_of_mem_higherUnit`. -/
theorem
    equalCharacteristicCompletedFrobeniusAlgEquiv_comp_levelFieldToCompleted_of_mem_higherUnit
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n)
    (x : equalCharacteristicLubinTateLevelField F n) :
    equalCharacteristicCompletedFrobeniusAlgEquiv F a n
        (equalCharacteristicLubinTateLevelFieldToCompleted F n x) =
      equalCharacteristicLubinTateLevelFieldToCompleted F n x := by
  have h := higherUnitLevelMap_fixed_core F a n ha x
  rw [higherUnitFrobeniusRingHom_apply,
    higherUnitLevelMapRingHom_apply] at h
  exact h

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitFixedFieldMembership
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: the standard level lies in the higher-unit fixed field
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

noncomputable local instance equalCharacteristicHigherUnitMembershipBaseAlgebra
    (F : LocalField K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedFrobeniusFixedBaseAlgebra F

noncomputable local instance equalCharacteristicHigherUnitMembershipLevelAlgebra
    (F : LocalField K) (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedFrobeniusFixedLevelAlgebra F n

local instance equalCharacteristicHigherUnitMembershipScalarTower
    (F : LocalField K) (n : ℕ) :
    IsScalarTower F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- States the theorem `equalCharacteristicLubinTateLevelFieldToCompleted_mem_fixedField_of_mem_higherUnit`. -/
theorem
    equalCharacteristicLubinTateLevelFieldToCompleted_mem_fixedField_of_mem_higherUnit
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n)
    (x : equalCharacteristicLubinTateLevelField F n) :
    equalCharacteristicLubinTateLevelFieldToCompleted F n x ∈
      equalCharacteristicCompletedFrobeniusFixedField F a n := by
  rw [equalCharacteristicCompletedFrobeniusFixedField,
    IntermediateField.mem_fixedField_iff]
  intro sigma hsigma
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hsigma
  have hfixed :
      equalCharacteristicLubinTateLevelFieldToCompleted F n x ∈
        MulAction.fixedBy (equalCharacteristicCompletedLevelField F n)
          (equalCharacteristicCompletedFrobeniusAlgEquiv F a n) := by
    rw [MulAction.mem_fixedBy]
    exact
      equalCharacteristicCompletedFrobeniusAlgEquiv_comp_levelFieldToCompleted_of_mem_higherUnit
        F a n ha x
  exact MulAction.mem_fixedBy_zpow hfixed j

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitFixedFieldEmbedding
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: the standard level embedded in the higher-unit fixed field

For a coefficient unit in `U^(n+1)`, the standard completed-level embedding
lands in the completed theta-intertwining theorem fixed field.  This leaf packages its canonical
codomain restriction for the finite-dimensional comparison.
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

attribute [local instance]
  equalCharacteristicCompletedFrobeniusFixedBaseAlgebra
  equalCharacteristicLubinTateLevelFieldAlgebra
  equalCharacteristicLubinTateLevelFieldSMul
  equalCharacteristicLubinTateLevelFieldModule
  equalCharacteristicCompletedFrobeniusFixedFieldAlgebra
  equalCharacteristicCompletedFrobeniusFixedFieldSMul
  equalCharacteristicCompletedFrobeniusFixedFieldModule

/-- The canonical standard-level embedding into the fixed field attached to
a higher unit, regarded as a ring homomorphism.  This lightweight helper
keeps the codomain restriction independent of algebra-instance search. -/
noncomputable def
    equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnitRingHom
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    equalCharacteristicLubinTateLevelField F n →+*
      equalCharacteristicCompletedFrobeniusFixedField F a n :=
  (equalCharacteristicLubinTateLevelFieldToCompletedRingHom F n).codRestrict
    (equalCharacteristicCompletedFrobeniusFixedFieldSubring F a n)
    (equalCharacteristicLubinTateLevelFieldToCompleted_mem_fixedField_of_mem_higherUnit
      F a n ha)

/-- The canonical standard-level algebra embedding into the fixed field
attached to a higher unit. -/
noncomputable def equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnit
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    @AlgHom
      F.residueField⸨X⸩
      ↥(equalCharacteristicLubinTateLevelField F n)
      ↥(equalCharacteristicCompletedFrobeniusFixedField F a n)
      inferInstance
      inferInstance
      inferInstance
      (equalCharacteristicLubinTateLevelFieldAlgebra F n)
      (equalCharacteristicCompletedFrobeniusFixedFieldAlgebra F a n) :=
  AlgHom.mk
    (equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnitRingHom
      F a n ha)
    (fun b => Subtype.ext
      (equalCharacteristicLubinTateLevelFieldToCompletedRingHom_algebraMap F n b))

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitFixedFieldSurjective
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: surjectivity of the higher-unit fixed-field embedding

The standard level and the fixed field have the same finite degree
`(q - 1) q^n`; hence the canonical injective embedding is surjective.
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

attribute [local instance]
  equalCharacteristicCompletedFrobeniusFixedBaseAlgebra
  equalCharacteristicCompletedFrobeniusFixedFieldAlgebra
  equalCharacteristicCompletedFrobeniusFixedFieldSMul
  equalCharacteristicCompletedFrobeniusFixedFieldModule

private theorem ringHom_surjective_of_finrank_eq
    {B E L : Type*}
    [Field B] [Field E] [Field L]
    [Algebra B E] [Algebra B L]
    [FiniteDimensional B E] [FiniteDimensional B L]
    (f : E →+* L)
    (hcomm : ∀ b : B,
      f (algebraMap B E b) = algebraMap B L b)
    (hdim : Module.finrank B E = Module.finrank B L) :
    Function.Surjective f := by
  let fAlg : E →ₐ[B] L :=
    { f with commutes' := hcomm }
  exact
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := fAlg.toLinearMap) hdim).mp fAlg.injective

/-- The canonical standard-level embedding onto the higher-unit fixed field
is surjective. -/
theorem equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnit_surjective
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    Function.Surjective
      (equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnit
        F a n ha) := by
  change Function.Surjective
    (equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnitRingHom
      F a n ha)
  let f :=
    equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnitRingHom
      F a n ha
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
    FiniteDimensional.of_finrank_pos (by
      rw [equalCharacteristicCompletedFrobeniusFixedField_finrank]
      exact Nat.mul_pos
        (Nat.sub_pos_of_lt
          (Finite.one_lt_card : 1 < Nat.card F.residueField))
        (Nat.pow_pos Nat.card_pos))
  have hdim : Module.finrank F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) =
      Module.finrank F.residueField⸨X⸩
        (equalCharacteristicCompletedFrobeniusFixedField F a n) := by
    rw [equalCharacteristicLubinTateLevelField_finrank,
      equalCharacteristicCompletedFrobeniusFixedField_finrank]
  exact ringHom_surjective_of_finrank_eq f (by
    intro b
    apply Subtype.ext
    exact equalCharacteristicLubinTateLevelFieldToCompletedRingHom_algebraMap F n b) hdim

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitFixedFieldEquiv
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: the standard level is the higher-unit fixed field

The standard-level embedding is an equivalence because its source and target
have the same degree `(q - 1) q^n`.
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

attribute [local instance]
  equalCharacteristicCompletedFrobeniusFixedBaseAlgebra
  equalCharacteristicLubinTateLevelFieldAlgebra
  equalCharacteristicLubinTateLevelFieldSMul
  equalCharacteristicLubinTateLevelFieldModule
  equalCharacteristicCompletedFrobeniusFixedFieldAlgebra
  equalCharacteristicCompletedFrobeniusFixedFieldSMul
  equalCharacteristicCompletedFrobeniusFixedFieldModule

/-- Defines `equalCharacteristicLubinTateLevelFieldEquivFixedFieldOfHigherUnit`. -/
noncomputable def
    equalCharacteristicLubinTateLevelFieldEquivFixedFieldOfHigherUnit
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ) (n : ℕ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    @AlgEquiv
      F.residueField⸨X⸩
      ↥(equalCharacteristicLubinTateLevelField F n)
      ↥(equalCharacteristicCompletedFrobeniusFixedField F a n)
      inferInstance
      inferInstance
      inferInstance
      (equalCharacteristicLubinTateLevelFieldAlgebra F n)
      (equalCharacteristicCompletedFrobeniusFixedFieldAlgebra F a n) :=
  AlgEquiv.ofBijective
    (equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnit F a n ha)
    ⟨fun _ _ h =>
      (equalCharacteristicLubinTateLevelFieldToCompletedRingHom F n).injective
        (congrArg Subtype.val h),
      equalCharacteristicLubinTateLevelFieldToFixedFieldOfHigherUnit_surjective
        F a n ha⟩

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.HigherUnitsNorm
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: higher units are norms from the standard level

The fixed-field norm `N(-pi_delta) = aT` from the completed theta-intertwining theorem is transported through
the standard-level equivalence.  Cancelling the already known norm `T`
then puts every level-`n+1` higher unit in the standard norm subgroup.
-/

noncomputable section


open scoped LaurentSeries PowerSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory
open LocalFieldTheory

variable {K : Type} [Field K]

attribute [local instance]
  equalCharacteristicCompletedFrobeniusFixedBaseAlgebra
  equalCharacteristicLubinTateLevelFieldAlgebra
  equalCharacteristicLubinTateLevelFieldSMul
  equalCharacteristicLubinTateLevelFieldModule
  equalCharacteristicCompletedFrobeniusFixedFieldAlgebra
  equalCharacteristicCompletedFrobeniusFixedFieldSMul
  equalCharacteristicCompletedFrobeniusFixedFieldModule

/-- The sharp higher-unit inclusion in LubinTate the explicit norm-subgroup computation. -/
theorem
    equalCharacteristicPowerSeriesUnitToLaurentFieldUnit_mem_normSubgroup_of_mem_higherUnit
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ)
    (ha : a ∈ equalCharacteristicLubinTateHigherUnitSubgroup F n) :
    equalCharacteristicPowerSeriesUnitToLaurentFieldUnit F a ∈
      equalCharacteristicLubinTateNormSubgroup F n := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
    FiniteDimensional.of_finrank_pos (by
      rw [equalCharacteristicCompletedFrobeniusFixedField_finrank]
      exact Nat.mul_pos
        (Nat.sub_pos_of_lt
          (Finite.one_lt_card : 1 < Nat.card F.residueField))
        (Nat.pow_pos Nat.card_pos))
  have hprime : -equalCharacteristicCompletedFrobeniusPrimeElement F a n ≠ 0 := by
    intro hzero
    have hnorm := equalCharacteristicCompletedFrobenius_norm_neg_primeElement F a n
    rw [hzero, Algebra.norm_zero] at hnorm
    exact equalCharacteristicChangedLaurentUniformizer_ne_zero F a hnorm.symm
  let y : (equalCharacteristicCompletedFrobeniusFixedField F a n)ˣ :=
    Units.mk0 (-equalCharacteristicCompletedFrobeniusPrimeElement F a n) hprime
  have hyNorm : normUnits F.residueField⸨X⸩
      (equalCharacteristicCompletedFrobeniusFixedField F a n) y =
      equalCharacteristicChangedLaurentUniformizerUnit F a := by
    apply Units.ext
    exact equalCharacteristicCompletedFrobenius_norm_neg_primeElement F a n
  have hyMem :
      normUnits F.residueField⸨X⸩
          (equalCharacteristicCompletedFrobeniusFixedField F a n) y ∈
        localNormSubgroup F.residueField⸨X⸩
          (equalCharacteristicCompletedFrobeniusFixedField F a n) :=
    ⟨y, rfl⟩
  rw [hyNorm] at hyMem
  let e := equalCharacteristicLubinTateLevelFieldEquivFixedFieldOfHigherUnit
    F a n ha
  have hchanged : equalCharacteristicChangedLaurentUniformizerUnit F a ∈
      equalCharacteristicLubinTateNormSubgroup F n := by
    change equalCharacteristicChangedLaurentUniformizerUnit F a ∈
      localNormSubgroup F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n)
    rw [← LocalFieldTheory.normSubgroup_algEquiv F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n)
      (equalCharacteristicCompletedFrobeniusFixedField F a n) e]
    exact hyMem
  have hunit : equalCharacteristicChangedLaurentUnit F a ∈
      equalCharacteristicLubinTateNormSubgroup F n :=
    (equalCharacteristicChangedLaurentUniformizerUnit_mem_normSubgroup_iff
      F n a).1 hchanged
  simpa only [equalCharacteristicPowerSeriesUnitToLaurentFieldUnit_apply]
    using hunit

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.StandardSubgroupNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: the sharp standard subgroup consists of norms

The higher-unit norm calculation and the uniformizer norm combine to give
the division-level inclusion `(T⁻¹) × U^(n+1) ≤ N(L_n/K)`.
-/

noncomputable section


open scoped LaurentSeries PowerSeries ValuativeRel

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

/-- The canonical field principal-unit subgroup `U^(n+1)` consists of
norms from the standard level. -/
theorem equalCharacteristicLubinTate_fieldPrincipalUnits_le_normSubgroup
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    LocalFieldTheory.fieldPrincipalUnits F.residueField⸨X⸩ (n + 1) ≤
      equalCharacteristicLubinTateNormSubgroup F n := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  rw [← equalCharacteristicLubinTateHigherUnitSubgroup_map_toLaurentField_eq]
  rintro x ⟨a, ha, rfl⟩
  exact
    equalCharacteristicPowerSeriesUnitToLaurentFieldUnit_mem_normSubgroup_of_mem_higherUnit
      F n a ha

/-- The sharp standard subgroup `(T⁻¹) × U^(n+1)` is contained in the norm
subgroup. -/
theorem
    equalCharacteristicLubinTate_uniformizerPrincipalSubgroup_le_normSubgroup
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    LocalFieldTheory.uniformizerPrincipalSubgroup F.residueField⸨X⸩
        ((equalCharacteristicLaurentUniformizerUnit F)⁻¹) 1 (n + 1) ≤
      equalCharacteristicLubinTateNormSubgroup F n := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  rw [LocalFieldTheory.uniformizerPrincipalSubgroup]
  apply sup_le
  · simpa using
      equalCharacteristicLubinTate_normalizedUniformizer_zpowers_le_normSubgroup
        F n
  · exact
      equalCharacteristicLubinTate_fieldPrincipalUnits_le_normSubgroup F n

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.LevelAbelian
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
# The uniformizer norm identity: abelian equal-characteristic Lubin--Tate level fields

The finite unit parameters constructed previously exhaust the automorphisms
of a level field.  To prove commutativity genuinely, we express each truncated
bracket as evaluation of a polynomial over the Laurent-series base.  Algebra
maps therefore commute with brackets.  Multiplicativity of the genuine
truncated brackets on division points and commutativity of power-series
multiplication then show that any two parameter automorphisms commute on the
power-basis generator, hence everywhere.
-/

noncomputable section


open scoped PowerSeries LaurentSeries Polynomial

universe u v w

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- Since the finite parameter injection and the Galois group have the same
cardinality, every level-field automorphism comes from a parameter. -/
theorem equalCharacteristicLubinTateUnitParameterToGal_surjective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Function.Surjective
      (equalCharacteristicLubinTateUnitParameterToGal F n) := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : Finite
      (Gal((equalCharacteristicLubinTateLevelField F n) /
        F.residueField⸨X⸩)) :=
    equalCharacteristicLubinTateLevelField_galFinite F n
  have hcard :
      Nat.card (Gal((equalCharacteristicLubinTateLevelField F n) /
          F.residueField⸨X⸩)) ≤
        Nat.card (equalCharacteristicLubinTateUnitParameter F n) := by
    rw [equalCharacteristicLubinTateLevelField_natCard_gal,
      equalCharacteristicLubinTateLevelField_finrank,
      equalCharacteristicLubinTateUnitParameter_natCard]
  have hbijective : Function.Bijective
      (equalCharacteristicLubinTateUnitParameterToGal F n) :=
    Function.Injective.bijective_of_nat_card_le
      (equalCharacteristicLubinTateUnitParameterToGal_injective F n) hcard
  exact hbijective.2

/-- Explicit exhaustion statement for the automorphisms of a level field. -/
theorem equalCharacteristicLubinTateLevelField_exists_unitParameter
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ)
    (σ : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩)) :
    ∃ a : equalCharacteristicLubinTateUnitParameter F n,
      σ = equalCharacteristicLubinTateUnitParameterAlgEquiv F n a := by
  obtain ⟨a, ha⟩ :=
    equalCharacteristicLubinTateUnitParameterToGal_surjective F n σ
  exact ⟨a, ha.symm⟩

/-- The polynomial over the Laurent-series base whose evaluation is a
truncated Lubin--Tate bracket. -/
noncomputable def equalCharacteristicLubinTateBracketPolynomial
    (F : LocalField.{u, v} K)
    (m : ℕ) (a : F.residueField⟦X⟧) :
    Polynomial F.residueField⸨X⸩ :=
  ∑ i ∈ Finset.range m,
    Polynomial.C
        (algebraMap F.residueField F.residueField⸨X⸩
          (PowerSeries.coeff i a)) *
      equalCharacteristicLubinTatePiPolynomialIterate F i

/-- Evaluating the bracket polynomial in any ambient field gives the genuine
truncated bracket. -/
theorem equalCharacteristicLubinTateBracketPolynomial_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    {A : Type w} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A)
    (m : ℕ) (a : F.residueField⟦X⟧) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicLubinTateBracketPolynomial F m a) =
      equalCharacteristicLubinTateAmbientBracket F
        (φ.comp (algebraMap F.residueField F.residueField⸨X⸩))
        (φ (equalCharacteristicLaurentUniformizer F)) m a x := by
  rw [equalCharacteristicLubinTateBracketPolynomial,
    Polynomial.eval₂_finsetSum,
    equalCharacteristicLubinTateAmbientBracket_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C,
    equalCharacteristicLubinTatePiPolynomialIterate_eval₂]
  rfl

/-- A truncated bracket, regarded as an endomorphism of the simple level
field.  Its membership proof is the previously established closure of the
level field under brackets. -/
noncomputable def equalCharacteristicLubinTateLevelBracket
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n m : ℕ) (a : F.residueField⟦X⟧)
    (x : equalCharacteristicLubinTateLevelField F n) :
    equalCharacteristicLubinTateLevelField F n :=
  ⟨equalCharacteristicLubinTateAmbientBracket F
      (equalCharacteristicSeparableCoefficientHom F)
      (equalCharacteristicSeparableUniformizer F) m a x.1,
    equalCharacteristicLubinTateAmbientBracket_mem_levelField_of_mem
      F n m a x.2⟩

/-- States the theorem `equalCharacteristicLubinTateLevelBracket_coe`. -/
@[simp]
theorem equalCharacteristicLubinTateLevelBracket_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n m : ℕ) (a : F.residueField⟦X⟧)
    (x : equalCharacteristicLubinTateLevelField F n) :
    (equalCharacteristicLubinTateLevelBracket F n m a x :
      SeparableClosure F.residueField⸨X⸩) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) m a x.1 :=
  rfl

/-- Inside the level field, a truncated bracket is evaluation of its bracket
polynomial. -/
theorem equalCharacteristicLubinTateLevelBracket_eq_aeval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n m : ℕ) (a : F.residueField⟦X⟧)
    (x : equalCharacteristicLubinTateLevelField F n) :
    equalCharacteristicLubinTateLevelBracket F n m a x =
      Polynomial.aeval x
        (equalCharacteristicLubinTateBracketPolynomial F m a) := by
  let ι : equalCharacteristicLubinTateLevelField F n →ₐ[F.residueField⸨X⸩]
      SeparableClosure F.residueField⸨X⸩ :=
    IsScalarTower.toAlgHom F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n)
      (SeparableClosure F.residueField⸨X⸩)
  apply ι.injective
  change ι (equalCharacteristicLubinTateLevelBracket F n m a x) =
    ι (Polynomial.aeval x
      (equalCharacteristicLubinTateBracketPolynomial F m a))
  rw [← Polynomial.aeval_algHom_apply (f := ι)]
  change
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) m a x.1 =
      Polynomial.eval₂ (equalCharacteristicSeparableBaseHom F) x.1
        (equalCharacteristicLubinTateBracketPolynomial F m a)
  rw [equalCharacteristicLubinTateBracketPolynomial_eval₂]
  rfl

/-- Algebra endomorphisms of the level field commute with its bracket
polynomials. -/
theorem equalCharacteristicLubinTateLevelBracket_map
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n m : ℕ) (a : F.residueField⟦X⟧)
    (σ : equalCharacteristicLubinTateLevelField F n →ₐ[F.residueField⸨X⸩]
      equalCharacteristicLubinTateLevelField F n)
    (x : equalCharacteristicLubinTateLevelField F n) :
    σ (equalCharacteristicLubinTateLevelBracket F n m a x) =
      equalCharacteristicLubinTateLevelBracket F n m a (σ x) := by
  calc
    σ (equalCharacteristicLubinTateLevelBracket F n m a x) =
        σ (Polynomial.aeval x
          (equalCharacteristicLubinTateBracketPolynomial F m a)) :=
      congrArg σ
        (equalCharacteristicLubinTateLevelBracket_eq_aeval F n m a x)
    _ = Polynomial.aeval (σ x)
        (equalCharacteristicLubinTateBracketPolynomial F m a) :=
      (Polynomial.aeval_algHom_apply σ x
        (equalCharacteristicLubinTateBracketPolynomial F m a)).symm
    _ = equalCharacteristicLubinTateLevelBracket F n m a (σ x) :=
      (equalCharacteristicLubinTateLevelBracket_eq_aeval F n m a (σ x)).symm

/-- The power-basis generator is the chosen primitive point in the ambient
separable closure. -/
@[simp]
theorem equalCharacteristicLubinTateLevelPowerBasis_gen_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    ((equalCharacteristicLubinTateLevelPowerBasis F n).gen :
      SeparableClosure F.residueField⸨X⸩) =
        chosenEqualCharacteristicLubinTatePrimitiveRoot F n :=
  rfl

/-- Bracketing the power-basis generator with a parameter series gives the
corresponding parameter root. -/
theorem equalCharacteristicLubinTateLevelBracket_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateLevelBracket F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n a)
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTateUnitParameterLevelRoot F n a := by
  apply Subtype.ext
  rfl

/-- A parameter automorphism sends any parameter root by applying that
parameter's bracket to the automorphism's generator image. -/
theorem equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_levelRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a b : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
        (equalCharacteristicLubinTateUnitParameterLevelRoot F n b) =
      equalCharacteristicLubinTateLevelBracket F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (equalCharacteristicLubinTateUnitParameterLevelRoot F n a) := by
  calc
    equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
        (equalCharacteristicLubinTateUnitParameterLevelRoot F n b) =
        equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
          (equalCharacteristicLubinTateLevelBracket F n (n + 1)
            (equalCharacteristicLubinTateUnitParameterSeries F n b)
            (equalCharacteristicLubinTateLevelPowerBasis F n).gen) :=
      congrArg (equalCharacteristicLubinTateUnitParameterAlgEquiv F n a)
        (equalCharacteristicLubinTateLevelBracket_gen F n b).symm
    _ = equalCharacteristicLubinTateLevelBracket F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen) :=
      equalCharacteristicLubinTateLevelBracket_map F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (equalCharacteristicLubinTateUnitParameterAlgEquiv F n a).toAlgHom
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen
    _ = equalCharacteristicLubinTateLevelBracket F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (equalCharacteristicLubinTateUnitParameterLevelRoot F n a) := by
      rw [equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen]

/-- Commutativity of power-series multiplication makes the two possible
iterated parameter brackets agree on the primitive point. -/
theorem equalCharacteristicLubinTateUnitParameterLevelBracket_comm
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a b : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateLevelBracket F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (equalCharacteristicLubinTateUnitParameterLevelRoot F n a) =
      equalCharacteristicLubinTateLevelBracket F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n a)
        (equalCharacteristicLubinTateUnitParameterLevelRoot F n b) := by
  apply Subtype.ext
  change
    equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n a)
        (equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n b)
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n))
  rw [← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
      F (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (equalCharacteristicLubinTateUnitParameterSeries F n a)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n),
    ← equalCharacteristicLubinTateAmbientBracket_mul_apply_of_torsion
      F (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n a)
        (equalCharacteristicLubinTateUnitParameterSeries F n b)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n),
    mul_comm]

/-- Any two automorphisms arising from finite unit parameters commute. -/
theorem equalCharacteristicLubinTateUnitParameterAlgEquiv_comm
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a b : equalCharacteristicLubinTateUnitParameter F n) :
    equalCharacteristicLubinTateUnitParameterAlgEquiv F n a *
        equalCharacteristicLubinTateUnitParameterAlgEquiv F n b =
      equalCharacteristicLubinTateUnitParameterAlgEquiv F n b *
        equalCharacteristicLubinTateUnitParameterAlgEquiv F n a := by
  apply MulSemiringAction.toAlgHom_injective F.residueField⸨X⸩
    (equalCharacteristicLubinTateLevelField F n)
  apply (equalCharacteristicLubinTateLevelPowerBasis F n).algHom_ext
  change
    equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
        (equalCharacteristicLubinTateUnitParameterAlgEquiv F n b
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen) =
      equalCharacteristicLubinTateUnitParameterAlgEquiv F n b
        (equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen)
  rw [equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen,
    equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen,
    equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_levelRoot,
    equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_levelRoot]
  exact equalCharacteristicLubinTateUnitParameterLevelBracket_comm F n a b

/-- The full finite-level Galois group is commutative. -/
theorem equalCharacteristicLubinTateLevelField_gal_comm
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ)
    (σ τ : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩)) :
    σ * τ = τ * σ := by
  obtain ⟨a, rfl⟩ := equalCharacteristicLubinTateLevelField_exists_unitParameter F n σ
  obtain ⟨b, rfl⟩ := equalCharacteristicLubinTateLevelField_exists_unitParameter F n τ
  exact equalCharacteristicLubinTateUnitParameterAlgEquiv_comm F n a b

/-- The Galois group of the explicit level field is a commutative group. -/
instance equalCharacteristicLubinTateLevelField_isMulCommutative
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    IsMulCommutative
      (Gal((equalCharacteristicLubinTateLevelField F n) /
        F.residueField⸨X⸩)) :=
  ⟨⟨equalCharacteristicLubinTateLevelField_gal_comm F n⟩⟩

/-- Every explicit equal-characteristic Lubin--Tate level extension is
abelian Galois over the Laurent-series base. -/
instance equalCharacteristicLubinTateLevelField_isAbelianGalois
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    IsAbelianGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) where
  toIsGalois := equalCharacteristicLubinTateLevelField_isGalois F n
  toIsMulCommutative :=
    equalCharacteristicLubinTateLevelField_isMulCommutative F n

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Ramification.GaloisAction
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Galois action at an equal-characteristic Lubin--Tate level

This module identifies the action of every finite-level Galois automorphism on
the chosen primitive division point with the corresponding truncated
Lubin--Tate bracket.
-/

noncomputable section

open scoped LaurentSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LubinTate.EqualCharacteristic

universe u v

variable {K : Type u} [Field K]

/-- Equal-characteristic Lubin--Tate action frontier: every automorphism of
the explicit level-`n+1` field acts on
the primitive generator through a unique visible unit-parameter bracket. -/
theorem equalCharacteristicLubinTate_galoisAction_eq_bracket_unique
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ)
    (σ : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩)) :
    ∃! a : equalCharacteristicLubinTateUnitParameter F n,
      σ (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
  obtain ⟨a, hσ⟩ :=
    equalCharacteristicLubinTateLevelField_exists_unitParameter F n σ
  have ha :
      σ (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
    calc
      σ (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
          equalCharacteristicLubinTateUnitParameterAlgEquiv F n a
            (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
              rw [hσ]
      _ = equalCharacteristicLubinTateUnitParameterLevelRoot F n a :=
        equalCharacteristicLubinTateUnitParameterAlgEquiv_apply_gen F n a
      _ = equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen :=
        (equalCharacteristicLubinTateLevelBracket_gen F n a).symm
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply equalCharacteristicLubinTateUnitParameterLevelRoot_injective F n
  rw [← equalCharacteristicLubinTateLevelBracket_gen F n b,
    ← equalCharacteristicLubinTateLevelBracket_gen F n a]
  exact hb.symm.trans ha

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.NormIndex
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Lubin--Tate application: index of the explicit level norm subgroup

The equality between the norm-subgroup index and the extension degree uses
finite local reciprocity.  It therefore belongs to the concrete local class
field theory application layer, not to the reusable Lubin--Tate library.
-/

noncomputable section

open scoped LaurentSeries ValuativeRel

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory

variable {K : Type} [Field K]

private theorem normSubgroup_index_eq_finrank_of_isAbelianGalois
    {B E : Type} [Field B] [Field E] [Algebra B E]
    (hab : IsAbelianGalois B E)
    (hfd : FiniteDimensional B E)
    [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] :
    (localNormSubgroup B E).index = Module.finrank B E := by
  let : IsAbelianGalois B E := hab
  let : FiniteDimensional B E := hfd
  rw [Subgroup.index_eq_card]
  exact LocalClassFieldTheory.card_normQuotient_eq_finrank_of_isAbelianGalois B E

/-- The norm subgroup of the level-`n+1` Lubin--Tate extension has index
`(q - 1) q^n`, its extension degree. -/
theorem equalCharacteristicLubinTateNormSubgroup_index
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    (equalCharacteristicLubinTateNormSubgroup F n).index =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  let B := F.residueField⸨X⸩
  let E := equalCharacteristicLubinTateLevelField F n
  let : ValuativeRel B := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField B :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  let : Algebra B E := equalCharacteristicLubinTateLevelAlgebra F n
  change (localNormSubgroup B E).index = _
  calc
    (localNormSubgroup B E).index = Module.finrank B E :=
      normSubgroup_index_eq_finrank_of_isAbelianGalois
        (equalCharacteristicLubinTateLevelField_isAbelianGalois F n)
        (equalCharacteristicLubinTateLevelField_finiteDimensional F n)
    _ = (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
      equalCharacteristicLubinTateLevelField_finrank F n

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Ramification.PrimitivePoint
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
# The chosen complete valuation and primitive Lubin--Tate point

This module constructs the actual complete discrete valuation on an explicit
finite equal-characteristic Lubin--Tate level.  It proves that the chosen
primitive point generates the integral closure and is a uniformizer.
-/

noncomputable section

open scoped LaurentSeries Pointwise PowerSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open LubinTate.EqualCharacteristic
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v y

variable {K : Type u} [Field K]

private theorem isEisensteinAt_map_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {f : Polynomial R} {I : Ideal R}
    (hf : f.IsEisensteinAt I) :
    (f.map e).IsEisensteinAt (I.map e) := by
  have hmem_iff (J : Ideal R) (x : R) :
      e.toRingHom x ∈ J.map e.toRingHom ↔ x ∈ J := by
    constructor
    · intro hx
      rcases
          (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).1 hx with
        ⟨y, hy, hey⟩
      exact e.injective hey ▸ hy
    · exact Ideal.mem_map_of_mem e.toRingHom
  constructor
  · rw [Polynomial.leadingCoeff_map_of_injective e.injective]
    change e.toRingHom f.leadingCoeff ∉ I.map e.toRingHom
    rw [hmem_iff I]
    exact hf.leading
  · intro i hi
    rw [Polynomial.natDegree_map_eq_of_injective e.injective] at hi
    rw [Polynomial.coeff_map]
    change e.toRingHom (f.coeff i) ∈ I.map e.toRingHom
    rw [hmem_iff I]
    exact hf.mem hi
  · rw [Polynomial.coeff_map, ← Ideal.map_pow]
    change e.toRingHom (f.coeff 0) ∉ (I ^ 2).map e.toRingHom
    rw [hmem_iff (I ^ 2)]
    exact hf.notMem

private theorem
    isIntegral_mem_adjoin_of_powerBasis_minpoly_isEisensteinAt
    {R K L : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [IsFractionRing R K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (B : PowerBasis K L) (pi : R) (hpi : Irreducible pi)
    (hBint : IsIntegral R B.gen)
    (hei : (minpoly R B.gen).IsEisensteinAt
      (Ideal.span ({pi} : Set R)))
    {z : L} (hzint : IsIntegral R z) :
    z ∈ Algebra.adjoin R ({B.gen} : Set L) := by
  have hdiscInt :
      IsIntegral R (Algebra.discr K B.basis) :=
    Algebra.discr_isIntegral K (fun i => by
      simpa using hBint.pow (i : ℕ))
  obtain ⟨d, hd⟩ :=
    IsIntegrallyClosed.isIntegral_iff.mp hdiscInt
  have hd0 : d ≠ 0 := by
    intro hd0
    have hdisc0 : Algebra.discr K B.basis ≠ 0 :=
      Algebra.discr_not_zero_of_basis K B.basis
    apply hdisc0
    rw [← hd, hd0, map_zero]
  obtain ⟨m, unit, hdu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd0 hpi
  have H :=
    Algebra.discr_mul_isIntegral_mem_adjoin K hBint hzint
  rw [← hd, hdu, map_mul, map_pow] at H
  have Hpow :
      pi ^ m • z ∈ Algebra.adjoin R ({B.gen} : Set L) := by
    have HR :
        ((↑unit : R) * pi ^ m) • z ∈
          Algebra.adjoin R ({B.gen} : Set L) := by
      rw [← IsScalarTower.algebraMap_smul K]
      simpa [map_mul, map_pow] using H
    have Hu :=
      Subalgebra.smul_mem
        (Algebra.adjoin R ({B.gen} : Set L)) HR (↑(unit⁻¹) : R)
    simpa [smul_smul, ← mul_assoc] using Hu
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp hpi)
    hBint hzint Hpow hei

private theorem
    integralClosure_adjoin_eq_top_of_powerBasis_minpoly_isEisensteinAt
    {R K L A : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Field L] [CommRing A]
    [Algebra R K] [Algebra K L] [Algebra R L]
    [Algebra R A] [Algebra A L]
    [IsScalarTower R K L] [IsScalarTower R A L]
    [IsFractionRing R K] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsIntegralClosure A R L]
    (B : PowerBasis K L) (pi : R) (hpi : Irreducible pi)
    (a : A) (ha : algebraMap A L a = B.gen)
    (hmap_injective : Function.Injective (algebraMap A L))
    (hBint : IsIntegral R B.gen)
    (hei : (minpoly R B.gen).IsEisensteinAt
      (Ideal.span ({pi} : Set R))) :
    Algebra.adjoin R ({a} : Set A) = ⊤ := by
  apply top_unique
  intro z _hz
  let j : A →ₐ[R] L := IsScalarTower.toAlgHom R A L
  have hzint : IsIntegral R (j z) :=
    IsIntegralClosure.isIntegral_iff.mpr ⟨z, rfl⟩
  have hzfield :
      j z ∈ Algebra.adjoin R ({B.gen} : Set L) :=
    isIntegral_mem_adjoin_of_powerBasis_minpoly_isEisensteinAt
      B pi hpi hBint hei hzint
  have hmap :
      (Algebra.adjoin R ({a} : Set A)).map j =
        Algebra.adjoin R ({B.gen} : Set L) := by
    rw [AlgHom.map_adjoin_singleton]
    congr 2
  rw [← hmap] at hzfield
  rcases hzfield with ⟨y, hy, hyz⟩
  have hya : y = z := hmap_injective hyz
  exact hya ▸ hy

section ChosenRamificationTarget

variable {K₀ : Type} [Field K₀]

/-- The canonical complete discrete valuation on the equal-characteristic
Laurent-series base used by the explicit Lubin--Tate level construction. -/
noncomputable def equalCharacteristicLubinTateBaseCompleteDVF
    (F : LocalField.{0, v} K₀) :
    ValuationTheory.DiscreteValuationField.CompleteDVF.{0, 0}
      F.residueField⸨X⸩ := by
  letI : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  letI : IsNonarchimedeanLocalField F.residueField⸨X⸩ :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  exact LocalFieldTheory.localCompleteDVF F.residueField⸨X⸩

/-- The valuation packaged by the chosen Laurent-series base is the canonical
valuation induced by the equal-characteristic valuative relation. -/
theorem equalCharacteristicLubinTateBaseCompleteDVF_valuation_eq
    (F : LocalField.{0, v} K₀) :
    (equalCharacteristicLubinTateBaseCompleteDVF F).valuation =
      letI : ValuativeRel F.residueField⸨X⸩ :=
        equalCharacteristicLaurentValuativeRel F
      ValuativeRel.valuation F.residueField⸨X⸩ := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField F.residueField⸨X⸩ :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  change
    (LocalFieldTheory.localCompleteDVF F.residueField⸨X⸩).valuation =
      ValuativeRel.valuation F.residueField⸨X⸩
  unfold LocalFieldTheory.localCompleteDVF
  unfold ValuationTheory.Valuations.completeDVFOfCompleteValuedField
  rfl

/-- Identity on Laurent-series elements identifies the canonical valuative
integer ring with the valuation ring packaged by the chosen complete DVF. -/
 noncomputable def
    equalCharacteristicLaurentValuativeIntegerEquivLubinTateBaseValuationSubring
    (F : LocalField.{0, v} K₀) :
    letI : ValuativeRel F.residueField⸨X⸩ :=
      equalCharacteristicLaurentValuativeRel F
    (ValuativeRel.valuation F.residueField⸨X⸩).integer ≃+*
      (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring := by
  letI : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  let hval :=
    equalCharacteristicLubinTateBaseCompleteDVF_valuation_eq F
  exact
    { toFun := fun x => ⟨x, by
        change
          (equalCharacteristicLubinTateBaseCompleteDVF F).valuation
              (x : F.residueField⸨X⸩) ≤ 1
        rw [hval]
        exact x.property⟩
      invFun := fun x => ⟨x, by
        change
          ValuativeRel.valuation F.residueField⸨X⸩
              (x : F.residueField⸨X⸩) ≤ 1
        rw [← hval]
        exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

/-- Power series are exactly the valuation ring of the chosen
equal-characteristic Laurent-series base. -/
noncomputable def
    equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring
    (F : LocalField.{0, v} K₀) :
    F.residueField⟦X⟧ ≃+*
      (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring := by
  letI : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  exact
    (powerSeriesEquivLaurentValuativeInteger F.residueField).trans
      (equalCharacteristicLaurentValuativeIntegerEquivLubinTateBaseValuationSubring
        F)

/-- The power-series/valuation-ring equivalence is the usual inclusion after
coercion to the Laurent-series field. -/
@[simp]
theorem
    equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring_coe
    (F : LocalField.{0, v} K₀) (f : F.residueField⟦X⟧) :
    ((equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F f :
        (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring) :
      F.residueField⸨X⸩) =
        (f : F.residueField⸨X⸩) := by
  rfl

/-- The Laurent parameter `T`, now regarded as an element of the valuation
ring packaged by the chosen base complete DVF. -/
noncomputable def equalCharacteristicLubinTateBaseUniformizerInteger
    (F : LocalField.{0, v} K₀) :
    (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring :=
  equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F
    (PowerSeries.X : F.residueField⟦X⟧)

/-- The chosen base valuation-ring parameter has Laurent-series value `T`. -/
@[simp]
theorem equalCharacteristicLubinTateBaseUniformizerInteger_coe
    (F : LocalField.{0, v} K₀) :
    (equalCharacteristicLubinTateBaseUniformizerInteger F :
      F.residueField⸨X⸩) =
        equalCharacteristicLaurentUniformizer F := by
  rw [equalCharacteristicLubinTateBaseUniformizerInteger,
    equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring_coe]
  rfl

/-- The Laurent parameter is irreducible in the valuation ring packaged by
the chosen base complete DVF. -/
theorem equalCharacteristicLubinTateBaseUniformizerInteger_irreducible
    (F : LocalField.{0, v} K₀) :
    Irreducible (equalCharacteristicLubinTateBaseUniformizerInteger F) := by
  exact
    PowerSeries.X_irreducible.map
      (equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F)

/-- The integral primitive division polynomial, with its coefficients
transported from `κ[[T]]` to the chosen base valuation ring. -/
noncomputable def
    equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring
    (F : LocalField.{0, v} K₀) (n : ℕ) :
    Polynomial
      (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring :=
  (equalCharacteristicLubinTateIntegralPrimitivePolynomial F n).map
    (equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F)

/-- The primitive division polynomial remains monic after transport to the
chosen base valuation ring. -/
theorem
    equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring_monic
    (F : LocalField.{0, v} K₀) (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring
      F n).Monic :=
  (equalCharacteristicLubinTateIntegralPrimitivePolynomial_monic F n).map _

/-- Mapping the valuation-ring primitive polynomial into the Laurent-series
field recovers the original primitive division polynomial. -/
theorem
    equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring_map
    (F : LocalField.{0, v} K₀) (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring
        F n).map
          (algebraMap
            (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
            F.residueField⸨X⸩) =
      equalCharacteristicLubinTatePrimitivePolynomial F n := by
  rw [equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring,
    Polynomial.map_map,
    ← equalCharacteristicLubinTateIntegralPrimitivePolynomial_map]
  congr 1

 theorem equalCharacteristicLubinTateLevelCompleteDVFData_exists
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    ∃ target :
        ValuationTheory.DiscreteValuationField.CompleteDVF.{0, 0}
          (equalCharacteristicLubinTateLevelField F n),
      ∃ hExt :
          (equalCharacteristicLubinTateBaseCompleteDVF F).valuation.HasExtension
            target.valuation,
        letI :
            (equalCharacteristicLubinTateBaseCompleteDVF F).valuation.HasExtension
              target.valuation := hExt
        IsIntegralClosure target.valuationSubring
            (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
            (equalCharacteristicLubinTateLevelField F n) ∧
          ValuationTheory.DiscreteValuationField.ValuedExtension.degree
              (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
              target.toDVF =
            ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
                (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
                target.toDVF *
              ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
                (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
                target.toDVF := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : IsGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_isGalois F n
  exact
    ValuationTheory.DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := F.residueField⸨X⸩)
      (L := equalCharacteristicLubinTateLevelField F n)
      (equalCharacteristicLubinTateBaseCompleteDVF F)

/-- A complete-DVF structure on the explicit equal-characteristic
Lubin--Tate level field, chosen from its actual integral closure over
`κ((T))`. -/
noncomputable def equalCharacteristicLubinTateLevelCompleteDVF
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    ValuationTheory.DiscreteValuationField.CompleteDVF.{0, 0}
      (equalCharacteristicLubinTateLevelField F n) :=
  Classical.choose
    (equalCharacteristicLubinTateLevelCompleteDVFData_exists F n)

/-- The chosen level valuation extends the canonical Laurent-series base
valuation. -/
theorem equalCharacteristicLubinTateLevelCompleteDVF_hasExtension
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTateBaseCompleteDVF F).valuation.HasExtension
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation :=
  Classical.choose
    (Classical.choose_spec
      (equalCharacteristicLubinTateLevelCompleteDVFData_exists F n))

/-- Provides the canonical extension instance for the chosen
equal-characteristic Lubin--Tate level valuation. -/
noncomputable instance
    equalCharacteristicLubinTateLevelCompleteDVF_hasExtensionInstance
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTateBaseCompleteDVF F).valuation.HasExtension
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation :=
  equalCharacteristicLubinTateLevelCompleteDVF_hasExtension F n

/-- The valuation ring of the chosen level target is the actual integral
closure of the Laurent-series base valuation ring. -/
theorem equalCharacteristicLubinTateLevelCompleteDVF_isIntegralClosure
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsIntegralClosure
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
      (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
      (equalCharacteristicLubinTateLevelField F n) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (equalCharacteristicLubinTateLevelCompleteDVFData_exists F n))).1

/-- The chosen integral-closure valuation realizes the fundamental identity
for the explicit finite Lubin--Tate level. -/
theorem equalCharacteristicLubinTateLevelCompleteDVF_fundamentalIdentity
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
        (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF =
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
          (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF *
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
          (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF :=
  (Classical.choose_spec
    (Classical.choose_spec
      (equalCharacteristicLubinTateLevelCompleteDVFData_exists F n))).2

/-- The power-basis generator is integral over the chosen base valuation
ring.  Its witness is the transported integral primitive polynomial, not a
field-level integrality surrogate. -/
theorem
    equalCharacteristicLubinTateLevelPowerBasis_gen_isIntegral_over_baseValuationSubring
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsIntegral
      (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
      (equalCharacteristicLubinTateLevelPowerBasis F n).gen := by
  let P :=
    equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring F n
  refine
    ⟨P,
      equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring_monic
        F n, ?_⟩
  calc
    Polynomial.aeval
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen P =
        Polynomial.aeval
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen
          (P.map
            (algebraMap
              (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
              F.residueField⸨X⸩)) := by
            symm
            exact Polynomial.aeval_map_algebraMap
              F.residueField⸨X⸩
              (equalCharacteristicLubinTateLevelPowerBasis F n).gen P
    _ = Polynomial.aeval
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen
        (equalCharacteristicLubinTatePrimitivePolynomial F n) := by
          rw [
            equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring_map]
    _ = Polynomial.aeval
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen
        (minpoly F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen) := by
          rw [equalCharacteristicLubinTateLevelPowerBasis_minpoly]
    _ = 0 :=
      minpoly.aeval F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen

/-- The chosen primitive Lubin--Tate division point belongs to the actual
integral-closure valuation ring selected on the level field. -/
theorem
    equalCharacteristicLubinTateLevelPowerBasis_gen_mem_valuationSubring
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTateLevelPowerBasis F n).gen ∈
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation.valuationSubring := by
  let :
      IsIntegralClosure
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
        (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelCompleteDVF_isIntegralClosure F n
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A :=
          (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring)
        (R :=
          (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring)
        (B := equalCharacteristicLubinTateLevelField F n)).1
        (equalCharacteristicLubinTateLevelPowerBasis_gen_isIntegral_over_baseValuationSubring
          F n) with
    ⟨x, hx⟩
  change
    (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen ≤ 1
  rw [← hx]
  exact x.property

/-- The primitive level-`n+1` division point as an element of the chosen
target valuation ring.  Its norm computation below proves that this element
is a uniformizer. -/
noncomputable def equalCharacteristicLubinTatePrimitivePointInteger
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring :=
  ⟨(equalCharacteristicLubinTateLevelPowerBasis F n).gen,
    equalCharacteristicLubinTateLevelPowerBasis_gen_mem_valuationSubring F n⟩

/-- The valuation-ring primitive point has the original power-basis generator
as its underlying level-field element. -/
@[simp]
theorem equalCharacteristicLubinTatePrimitivePointInteger_coe
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePointInteger F n).val =
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen :=
  rfl

/-- The transported integral primitive polynomial is Eisenstein at the
chosen Laurent uniformizer. -/
theorem
    equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring_isEisensteinAt
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring
      F n).IsEisensteinAt
        (Ideal.span
          ({equalCharacteristicLubinTateBaseUniformizerInteger F} :
            Set
              (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring)) := by
  have h :=
    isEisensteinAt_map_ringEquiv
      (equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F)
      (equalCharacteristicLubinTateIntegralPrimitivePolynomial_isEisensteinAt
        F n)
  change
    (equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring
      F n).IsEisensteinAt
        (Ideal.map
          (equalCharacteristicPowerSeriesEquivLubinTateBaseValuationSubring F)
          (Ideal.span ({PowerSeries.X} : Set F.residueField⟦X⟧))) at h
  convert h using 1
  rw [Ideal.map_span]
  simp [equalCharacteristicLubinTateBaseUniformizerInteger]

/-- The integral minimal polynomial of the primitive point is the transported
Lubin--Tate primitive polynomial. -/
theorem equalCharacteristicLubinTatePrimitivePoint_minpoly
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    minpoly
        (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
        (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
      equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring
        F n := by
  apply Polynomial.map_injective
    (algebraMap
      (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
      F.residueField⸨X⸩)
    (fun x y h => Subtype.ext h)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions'
      F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelPowerBasis_gen_isIntegral_over_baseValuationSubring
        F n),
    equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring_map,
    equalCharacteristicLubinTateLevelPowerBasis_minpoly]

/-- The primitive Lubin--Tate point generates the entire chosen integral
closure over the Laurent-series valuation ring. -/
theorem equalCharacteristicLubinTatePrimitivePointInteger_adjoin_eq_top
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    Algebra.adjoin
        (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
        ({equalCharacteristicLubinTatePrimitivePointInteger F n} :
          Set
            (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring) =
      ⊤ := by
  let :
      FiniteDimensional F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let :
      IsGalois F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_isGalois F n
  let :
      IsScalarTower
        (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (equalCharacteristicLubinTateLevelField F n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let :
      IsIntegralClosure
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (equalCharacteristicLubinTateBaseCompleteDVF F).valuationSubring
        (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelCompleteDVF_isIntegralClosure F n
  apply
    integralClosure_adjoin_eq_top_of_powerBasis_minpoly_isEisensteinAt
      (equalCharacteristicLubinTateLevelPowerBasis F n)
      (equalCharacteristicLubinTateBaseUniformizerInteger F)
      (equalCharacteristicLubinTateBaseUniformizerInteger_irreducible F)
      (equalCharacteristicLubinTatePrimitivePointInteger F n)
      (by rfl)
      (fun x y h => Subtype.ext h)
      (equalCharacteristicLubinTateLevelPowerBasis_gen_isIntegral_over_baseValuationSubring
        F n)
  simpa only [equalCharacteristicLubinTatePrimitivePoint_minpoly F n] using
    equalCharacteristicLubinTatePrimitivePolynomialInBaseValuationSubring_isEisensteinAt
      F n

/-- Finite separability gives uniqueness of the chosen complete valuation
extension on the explicit level field. -/
theorem
    equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueValuationExtension
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.HasUniqueValuationExtension.{0, 0, 0, 0, y}
      (base := equalCharacteristicLubinTateBaseCompleteDVF F)
      (target := equalCharacteristicLubinTateLevelCompleteDVF F n) := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let : IsGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_isGalois F n
  exact
    (ValuationTheory.DiscreteValuationField.ValuedExtension.hasUniqueValuationExtension_of_finite_separable
        (equalCharacteristicLubinTateBaseCompleteDVF F)
        (equalCharacteristicLubinTateLevelCompleteDVF F n) :
      ValuationTheory.DiscreteValuationField.ValuedExtension.HasUniqueValuationExtension.{0, 0, 0, 0, y}
        (base := equalCharacteristicLubinTateBaseCompleteDVF F)
        (target := equalCharacteristicLubinTateLevelCompleteDVF F n))

/-- Uniqueness after forgetting completeness, in the form required by the
real lower ramification groups. -/
theorem
    equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0, 0, 0, 0, y}
      (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
      (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF :=
  equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueValuationExtension F n

private theorem addVal_prod_valuationSubringAut
    {K₁ L₁ : Type} [Field K₁] [Field L₁] [Algebra K₁ L₁]
    [FiniteDimensional K₁ L₁] [IsGalois K₁ L₁]
    (base : DVF.{0, 0} K₁) (target : DVF.{0, 0} L₁)
    [base.valuation.HasExtension target.valuation]
    (huniq :
      RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0, 0, 0, 0, 0}
        base target)
    (a : target.valuationSubring) :
    IsDiscreteValuationRing.addVal target.valuationSubring
        (∏ sigma : Gal(L₁/K₁),
          valuationSubringAutOfUniqueExtension
            (base := base) (target := target) huniq sigma a) =
      Nat.card Gal(L₁/K₁) •
        IsDiscreteValuationRing.addVal target.valuationSubring a := by
  classical
  have hprod : ∀ s : Finset Gal(L₁/K₁),
      IsDiscreteValuationRing.addVal target.valuationSubring
          (∏ sigma ∈ s,
            valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a) =
        ∑ sigma ∈ s,
          IsDiscreteValuationRing.addVal target.valuationSubring
            (valuationSubringAutOfUniqueExtension
              (base := base) (target := target) huniq sigma a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert sigma s hs ih =>
        rw [Finset.prod_insert hs, Finset.sum_insert hs,
          IsDiscreteValuationRing.addVal_mul, ih]
  simpa [IsDiscreteValuationRing.addVal_ringEquiv,
    Nat.card_eq_fintype_card] using
    hprod Finset.univ

section PrimitivePointUniformizer

noncomputable local instance
    equalCharacteristicLubinTateLevelField_finiteDimensional_forUniformizer
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_finiteDimensional F n

noncomputable local instance
    equalCharacteristicLubinTateLevelField_isGalois_forUniformizer
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_isGalois F n

theorem
    equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension_zero
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0, 0, 0, 0, 0}
      (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
      (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF :=
  equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension F n

/-- The image of the Laurent parameter in a Lubin--Tate level has additive
valuation equal to the ramification index. -/
theorem equalCharacteristicLubinTateBaseUniformizerInteger_map_addVal
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (integerMap
          (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
          (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF
          (equalCharacteristicLubinTateBaseUniformizerInteger F)) =
      (ramificationIndex
        (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
        (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF : ℕ∞) := by
  exact
    addVal_integerMap_eq_ramificationIndex_of_irreducible
      (equalCharacteristicLubinTateBaseCompleteDVF F)
      (equalCharacteristicLubinTateLevelCompleteDVF F n)
      (equalCharacteristicLubinTateBaseUniformizerInteger_irreducible F)

/-- The norm identity for the negative primitive point, lifted to the chosen
valuation rings as the product of its full Galois orbit. -/
theorem equalCharacteristicLubinTateBaseUniformizer_orbitProduct
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    let base := equalCharacteristicLubinTateBaseCompleteDVF F
    let target := equalCharacteristicLubinTateLevelCompleteDVF F n
    integerMap base.toDVF target.toDVF
        (equalCharacteristicLubinTateBaseUniformizerInteger F) =
      ∏ sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
          F.residueField⸨X⸩),
        valuationSubringAutOfUniqueExtension
          (base := base.toDVF) (target := target.toDVF)
          (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension_zero
            F n)
          sigma (-equalCharacteristicLubinTatePrimitivePointInteger F n) := by
  classical
  dsimp only
  apply Subtype.ext
  simp only [integerMap_apply,
    equalCharacteristicLubinTateBaseUniformizerInteger_coe]
  change
    algebraMap F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n)
        (equalCharacteristicLaurentUniformizer F) =
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation.valuationSubring.subtype
          (∏ sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
              F.residueField⸨X⸩),
            valuationSubringAutOfUniqueExtension
              (base :=
                (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
              (target :=
                (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
              (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension_zero
                F n)
              sigma (-equalCharacteristicLubinTatePrimitivePointInteger F n))
  rw [map_prod]
  calc
    algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (equalCharacteristicLaurentUniformizer F) =
        algebraMap F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)
          (Algebra.norm F.residueField⸨X⸩
            (-equalCharacteristicLubinTateLevelGenerator F n)) := by
              rw [equalCharacteristicLubinTate_norm_neg_levelGenerator]
    _ = ∏ sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
          F.residueField⸨X⸩),
        sigma (-equalCharacteristicLubinTateLevelGenerator F n) :=
      Algebra.norm_eq_prod_automorphisms
        F.residueField⸨X⸩
        (-equalCharacteristicLubinTateLevelGenerator F n)
    _ = ∏ sigma : Gal((equalCharacteristicLubinTateLevelField F n) /
          F.residueField⸨X⸩),
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation.valuationSubring.subtype
            (valuationSubringAutOfUniqueExtension
              (base :=
                (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF)
              (target :=
                (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF)
              (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension_zero
                F n)
              sigma (-equalCharacteristicLubinTatePrimitivePointInteger F n)) := by
      apply Finset.prod_congr rfl
      intro sigma _hsigma
      change
        sigma (-equalCharacteristicLubinTateLevelGenerator F n) =
          sigma (-(equalCharacteristicLubinTateLevelPowerBasis F n).gen)
      rfl

/-- The chosen primitive Lubin--Tate division point has normalized additive
valuation one in the integral-closure valuation ring. -/
theorem equalCharacteristicLubinTatePrimitivePointInteger_addVal
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (equalCharacteristicLubinTatePrimitivePointInteger F n) = 1 := by
  let base := equalCharacteristicLubinTateBaseCompleteDVF F
  let target := equalCharacteristicLubinTateLevelCompleteDVF F n
  let e := ramificationIndex base.toDVF target.toDVF
  let d := degree base.toDVF target.toDVF
  let lambda := equalCharacteristicLubinTatePrimitivePointInteger F n
  have hbase :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (integerMap base.toDVF target.toDVF
            (equalCharacteristicLubinTateBaseUniformizerInteger F)) =
        (e : ℕ∞) := by
    exact equalCharacteristicLubinTateBaseUniformizerInteger_map_addVal F n
  have horbit :=
    equalCharacteristicLubinTateBaseUniformizer_orbitProduct F n
  have hadd := congrArg
    (IsDiscreteValuationRing.addVal target.valuationSubring) horbit
  have hnorm :
      (e : ℕ∞) =
        Nat.card Gal((equalCharacteristicLubinTateLevelField F n) /
            F.residueField⸨X⸩) •
          IsDiscreteValuationRing.addVal target.valuationSubring lambda := by
    rw [hbase] at hadd
    rw [addVal_prod_valuationSubringAut
      base.toDVF target.toDVF
      (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension_zero
        F n)] at hadd
    simpa [lambda] using hadd
  have hcard :
      Nat.card Gal((equalCharacteristicLubinTateLevelField F n) /
          F.residueField⸨X⸩) = d := by
    simpa [d, degree] using
      (IsGalois.card_aut_eq_finrank F.residueField⸨X⸩
        (equalCharacteristicLubinTateLevelField F n))
  have hnorm' :
      (e : ℕ∞) =
        (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring lambda := by
    rw [hcard] at hnorm
    simpa [nsmul_eq_mul] using hnorm
  have hdpos : 0 < d := by
    rw [← hcard]
    exact Nat.card_pos
  have hdne : d ≠ 0 := Nat.ne_of_gt hdpos
  have hfund :
      d = e * residueDegree base.toDVF target.toDVF := by
    simpa [d, e] using
      equalCharacteristicLubinTateLevelCompleteDVF_fundamentalIdentity F n
  have hene : e ≠ 0 := by
    intro he
    apply hdne
    rw [hfund, he, zero_mul]
  have hfne : residueDegree base.toDVF target.toDVF ≠ 0 := by
    intro hf
    apply hdne
    rw [hfund, hf, mul_zero]
  have hele : e ≤ d := by
    rw [hfund]
    exact Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hfne)
  have hvne :
      IsDiscreteValuationRing.addVal target.valuationSubring lambda ≠ 0 := by
    intro hv
    have hecoe : (e : ℕ∞) ≠ 0 := by
      exact_mod_cast hene
    apply hecoe
    simpa [hv] using hnorm'
  have hdcoe : (d : ℕ∞) ≠ 0 := by
    exact_mod_cast hdne
  have hmul_le :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring lambda ≤
      (d : ℕ∞) * 1 := by
    rw [← hnorm']
    have hcast : (e : ℕ∞) ≤ (d : ℕ∞) := by
      exact_mod_cast hele
    simpa using hcast
  have hvle :
      IsDiscreteValuationRing.addVal target.valuationSubring lambda ≤ 1 :=
    (ENat.mul_le_mul_left_iff hdcoe (ENat.natCast_ne_top d)).1 hmul_le
  have honele :
      1 ≤ IsDiscreteValuationRing.addVal target.valuationSubring lambda :=
    Order.one_le_iff_ne_zero.mpr hvne
  exact le_antisymm hvle honele

/-- The chosen primitive point is irreducible in the integral-closure
valuation ring. -/
theorem equalCharacteristicLubinTatePrimitivePointInteger_irreducible
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    Irreducible (equalCharacteristicLubinTatePrimitivePointInteger F n) := by
  let target := equalCharacteristicLubinTateLevelCompleteDVF F n
  let lambda := equalCharacteristicLubinTatePrimitivePointInteger F n
  obtain ⟨varpi, hvarpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  have hv :
      IsDiscreteValuationRing.addVal target.valuationSubring lambda =
        IsDiscreteValuationRing.addVal target.valuationSubring varpi := by
    rw [equalCharacteristicLubinTatePrimitivePointInteger_addVal,
      IsDiscreteValuationRing.addVal_uniformizer hvarpi]
  exact
    ((IsDiscreteValuationRing.addVal_eq_iff_associated lambda varpi).1 hv).symm.irreducible
      hvarpi

/-- The chosen primitive Lubin--Tate division point is a uniformizer of the
explicit level field with its integral-closure valuation. -/
theorem equalCharacteristicLubinTatePrimitivePoint_isUniformizer
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation.IsUniformizer
      (equalCharacteristicLubinTatePrimitivePointInteger F n).val := by
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (equalCharacteristicLubinTateLevelCompleteDVF F n).valuation)
    (equalCharacteristicLubinTatePrimitivePointInteger_irreducible F n).maximalIdeal_eq

end PrimitivePointUniformizer

/-- After passing the primitive point to the chosen valuation ring, its
Galois displacement is still the evaluation of the genuine Lubin--Tate
bracket polynomial for `a - 1`.  The normalized valuation is computed below
from the first nonzero visible coefficient. -/
theorem
    equalCharacteristicLubinTatePrimitivePointInteger_displacement_coe_eq_aeval
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ)
    (σ : Gal((equalCharacteristicLubinTateLevelField F n) /
      F.residueField⸨X⸩))
    (a : equalCharacteristicLubinTateUnitParameter F n)
    (ha :
      σ (equalCharacteristicLubinTateLevelPowerBasis F n).gen =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a)
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen) :
    (RamificationTheory.HilbertRamification.Higher.valuationSubringAutOfUniqueExtension
            (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension
              F n)
            σ (equalCharacteristicLubinTatePrimitivePointInteger F n) -
        equalCharacteristicLubinTatePrimitivePointInteger F n :
      (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring).val =
        Polynomial.aeval
          (equalCharacteristicLubinTateLevelPowerBasis F n).gen
          (equalCharacteristicLubinTateBracketPolynomial F (n + 1)
            (equalCharacteristicLubinTateUnitParameterSeries F n a - 1)) := by
  let x := (equalCharacteristicLubinTateLevelPowerBasis F n).gen
  have hone :
      equalCharacteristicLubinTateLevelBracket F n (n + 1) 1 x = x := by
    apply Subtype.ext
    change
      equalCharacteristicLubinTateAmbientBracket F
          (equalCharacteristicSeparableCoefficientHom F)
          (equalCharacteristicSeparableUniformizer F) (n + 1) 1
          (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
        chosenEqualCharacteristicLubinTatePrimitiveRoot F n
    exact
      equalCharacteristicLubinTateAmbientBracket_one_apply_of_torsion F
        (equalCharacteristicSeparableCoefficientHom F)
        (equalCharacteristicSeparableUniformizer F) (n + 1)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
        (chosenEqualCharacteristicLubinTatePrimitiveRoot_torsion F n)
  change
    σ x - x =
      Polynomial.aeval x
        (equalCharacteristicLubinTateBracketPolynomial F (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a - 1))
  rw [ha,
    ← equalCharacteristicLubinTateLevelBracket_eq_aeval F n (n + 1)
      (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) x]
  calc
    equalCharacteristicLubinTateLevelBracket F n (n + 1)
          (equalCharacteristicLubinTateUnitParameterSeries F n a) x - x =
        equalCharacteristicLubinTateLevelBracket F n (n + 1)
            (equalCharacteristicLubinTateUnitParameterSeries F n a) x -
          equalCharacteristicLubinTateLevelBracket F n (n + 1) 1 x := by
            rw [hone]
    _ = equalCharacteristicLubinTateLevelBracket F n (n + 1)
        (equalCharacteristicLubinTateUnitParameterSeries F n a - 1) x := by
      apply Subtype.ext
      change
        equalCharacteristicLubinTateAmbientBracket F
              (equalCharacteristicSeparableCoefficientHom F)
              (equalCharacteristicSeparableUniformizer F) (n + 1)
              (equalCharacteristicLubinTateUnitParameterSeries F n a)
              (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) -
            equalCharacteristicLubinTateAmbientBracket F
              (equalCharacteristicSeparableCoefficientHom F)
              (equalCharacteristicSeparableUniformizer F) (n + 1) 1
              (chosenEqualCharacteristicLubinTatePrimitiveRoot F n) =
          equalCharacteristicLubinTateAmbientBracket F
            (equalCharacteristicSeparableCoefficientHom F)
            (equalCharacteristicSeparableUniformizer F) (n + 1)
            (equalCharacteristicLubinTateUnitParameterSeries F n a - 1)
            (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)
      exact
        (congrArg
          (fun f :
              AddMonoid.End
                (SeparableClosure F.residueField⸨X⸩) =>
            f (chosenEqualCharacteristicLubinTatePrimitiveRoot F n))
          (equalCharacteristicLubinTateAmbientBracket_sub F
            (equalCharacteristicSeparableCoefficientHom F)
            (equalCharacteristicSeparableUniformizer F) (n + 1)
            (equalCharacteristicLubinTateUnitParameterSeries F n a) 1)).symm

section PrimitivePointDisplacementValuation

noncomputable local instance
    equalCharacteristicLubinTateLevelField_finiteDimensional_forDisplacementValuation
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_finiteDimensional F n

noncomputable local instance
    equalCharacteristicLubinTateLevelField_isGalois_forDisplacementValuation
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsGalois F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelField_isGalois F n

/-- In the chosen level valuation, the Laurent parameter has additive
valuation equal to the explicit Lubin--Tate degree `(q - 1)q^n`. -/
theorem equalCharacteristicLubinTateBaseUniformizerInteger_map_addVal_eq_degree
    (F : LocalField.{0, v} K₀)
    [CharP K₀ F.residueCharacteristic]
    (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (equalCharacteristicLubinTateLevelCompleteDVF F n).valuationSubring
        (integerMap
          (equalCharacteristicLubinTateBaseCompleteDVF F).toDVF
          (equalCharacteristicLubinTateLevelCompleteDVF F n).toDVF
          (equalCharacteristicLubinTateBaseUniformizerInteger F)) =
      ((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n : ℕ) := by
  let base := equalCharacteristicLubinTateBaseCompleteDVF F
  let target := equalCharacteristicLubinTateLevelCompleteDVF F n
  have horbit :=
    equalCharacteristicLubinTateBaseUniformizer_orbitProduct F n
  have hadd := congrArg
    (IsDiscreteValuationRing.addVal target.valuationSubring) horbit
  rw [addVal_prod_valuationSubringAut
    base.toDVF target.toDVF
    (equalCharacteristicLubinTateLevelCompleteDVF_hasUniqueDVFValuationExtension_zero
      F n)] at hadd
  rw [(IsDiscreteValuationRing.addVal target.valuationSubring).map_neg,
    equalCharacteristicLubinTatePrimitivePointInteger_addVal] at hadd
  rw [nsmul_one, Nat.card_eq_fintype_card] at hadd
  calc
    _ = (Fintype.card Gal((equalCharacteristicLubinTateLevelField F n) /
        F.residueField⸨X⸩) : ℕ∞) := hadd
    _ = ((Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n : ℕ) := by
      congr 1
      rw [← Nat.card_eq_fintype_card]
      exact
        (IsGalois.card_aut_eq_finrank F.residueField⸨X⸩
          (equalCharacteristicLubinTateLevelField F n)).trans
          (equalCharacteristicLubinTateLevelField_finrank F n)


end PrimitivePointDisplacementValuation

end ChosenRamificationTarget

end LubinTate

end

end
