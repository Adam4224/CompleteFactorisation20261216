-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0058
public import DZ436.P0053
public import DZ436.P0080
public import DZ436.P0073
public import DZ436.P0116
public import DZ436.P0032
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.BaseChange
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.GaloisNorm
public import DZ436.P0105
public import DZ436.P0111
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.LocalComponent
public import DZ436.P0101
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.NormProperties
public import DZ436.P0129
public import DZ436.P0122
public import DZ436.P0119
public import ClassFieldTheory.AlgebraicNumberTheory.Ramification.FiniteRamifiedPrimes
public import DZ436.P0052
public import DZ436.P0021
public import Mathlib.Algebra.BigOperators.Finprod
public import DZ436.P0112
public import DZ436.P0062
public import DZ436.P0083
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.SinglePlace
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
# Ideles supported at one place

Local-to-global diagrams use the canonical embedding of a local multiplicative
group into the idele group. This file constructs
that embedding at finite places and the corresponding one-component
relative idele.
-/

open scoped NumberField Classical TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

variable {K : Type*} [Field K] [NumberField K]

/-- The dependent archimedean value which is `x` at `v` and `1`
elsewhere. -/
 def infinitePlaceValue
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    (w : InfinitePlace K) → w.Completionˣ :=
  Pi.mulSingle
    (M := fun u : InfinitePlace K ↦ u.Completionˣ)
    v x

omit [NumberField K] in
@[simp]
 theorem infinitePlaceValue_same
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    infinitePlaceValue v x v = x := by
  exact Pi.mulSingle_eq_same
    (M := fun u : InfinitePlace K ↦ u.Completionˣ) v x

omit [NumberField K] in
@[simp]
 theorem infinitePlaceValue_of_ne
    (v w : InfinitePlace K)
    (x : v.Completionˣ)
    (h : w ≠ v) :
    infinitePlaceValue v x w = 1 := by
  exact Pi.mulSingle_eq_of_ne
    (M := fun u : InfinitePlace K ↦ u.Completionˣ) h x

/-- The idele whose `v`-component is prescribed and whose other
components are `1`, for an archimedean place `v`. -/
def infinitePlaceIdele
    (v : InfinitePlace K) :
    v.Completionˣ →* IdeleGroup K where
  toFun x :=
    (ContinuousMulEquiv.piUnits.symm
      (infinitePlaceValue v x), 1)
  map_one' := by
    have hvalue : infinitePlaceValue v 1 = 1 := by
      funext w
      by_cases hw : w = v
      · subst w
        exact infinitePlaceValue_same v 1
      · exact infinitePlaceValue_of_ne v w 1 hw
    apply Prod.ext
    · change
        ContinuousMulEquiv.piUnits.symm
            (infinitePlaceValue v 1) = 1
      rw [hvalue, map_one]
    · simp
  map_mul' x y := by
    have hvalue :
        infinitePlaceValue v (x * y) =
          infinitePlaceValue v x * infinitePlaceValue v y := by
      funext w
      by_cases hw : w = v
      · subst w
        simp
      · simp [infinitePlaceValue_of_ne v w x hw,
          infinitePlaceValue_of_ne v w y hw,
          infinitePlaceValue_of_ne v w (x * y) hw]
    apply Prod.ext
    · change
        ContinuousMulEquiv.piUnits.symm
            (infinitePlaceValue v (x * y)) =
          ContinuousMulEquiv.piUnits.symm
              (infinitePlaceValue v x) *
            ContinuousMulEquiv.piUnits.symm
              (infinitePlaceValue v y)
      rw [hvalue, map_mul]
    · simp

/-- Inserting a unit at one archimedean place is continuous. -/
theorem continuous_infinitePlaceIdele
    (v : InfinitePlace K) :
    Continuous (infinitePlaceIdele v) := by
  change Continuous
    (fun x : v.Completionˣ ↦
      (ContinuousMulEquiv.piUnits.symm
        (infinitePlaceValue v x), 1))
  have hvalue :
      Continuous
        (fun x : v.Completionˣ ↦
          infinitePlaceValue v x) := by
    simpa only [infinitePlaceValue] using
      (continuous_mulSingle
        (A := fun u : InfinitePlace K ↦ u.Completionˣ) v)
  exact
    (ContinuousMulEquiv.piUnits.symm.continuous.comp
      hvalue).prodMk continuous_const

/-- The continuous homomorphism inserting a unit at one archimedean place. -/
def infinitePlaceIdeleContinuous
    (v : InfinitePlace K) :
    v.Completionˣ →ₜ* IdeleGroup K where
  __ := infinitePlaceIdele v
  continuous_toFun := continuous_infinitePlaceIdele v

@[simp]
theorem infinitePlaceIdeleContinuous_apply
    (v : InfinitePlace K) (x : v.Completionˣ) :
    infinitePlaceIdeleContinuous v x =
      infinitePlaceIdele v x :=
  rfl

/-- An archimedean one-place idele recovers its prescribed component
at the supporting place. -/
@[simp]
theorem infinitePlaceIdele_infiniteComponent_same
    (v : InfinitePlace K)
    (x : v.Completionˣ) :
    IdeleGroup.infiniteComponent v
        (infinitePlaceIdele v x) = x := by
  change
    ContinuousMulEquiv.piUnits
        (ContinuousMulEquiv.piUnits.symm
          (infinitePlaceValue v x)) v = x
  rw [ContinuousMulEquiv.piUnits.apply_symm_apply]
  exact infinitePlaceValue_same v x

/-- An archimedean one-place idele has component one at every other
archimedean place. -/
@[simp]
theorem infinitePlaceIdele_infiniteComponent_of_ne
    (v w : InfinitePlace K)
    (x : v.Completionˣ)
    (h : w ≠ v) :
    IdeleGroup.infiniteComponent w
        (infinitePlaceIdele v x) = 1 := by
  change
    ContinuousMulEquiv.piUnits
        (ContinuousMulEquiv.piUnits.symm
          (infinitePlaceValue v x)) w = 1
  rw [ContinuousMulEquiv.piUnits.apply_symm_apply]
  exact infinitePlaceValue_of_ne v w x h

/-- An archimedean one-place idele has component one at every finite
place. -/
@[simp]
theorem infinitePlaceIdele_finiteComponent
    (v : InfinitePlace K)
    (w : HeightOneSpectrum (𝓞 K))
    (x : v.Completionˣ) :
    IdeleGroup.finiteComponent w
        (infinitePlaceIdele v x) = 1 := by
  rfl

/-- Insert one archimedean-place element and then pass to the idele
class group. -/
def infinitePlaceIdeleClass
    (v : InfinitePlace K) :
    v.Completionˣ →* IdeleClassGroup K :=
  (QuotientGroup.mk'
    (IdeleGroup.principalSubgroup K)).comp
      (infinitePlaceIdele v)

/-- The dependent local value which is `x` at `v` and `1` elsewhere. -/
 def finitePlaceValue
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletion K)ˣ :=
  if h : w = v then h.symm ▸ x else 1

@[simp]
private theorem finitePlaceValue_same
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceValue v x v = x := by
  simp [finitePlaceValue]

@[simp]
 theorem finitePlaceValue_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (h : w ≠ v) :
    finitePlaceValue v x w = 1 := by
  simp [finitePlaceValue, h]

/-- The idele whose `v`-component is prescribed and whose other
components are `1`. -/
def finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* IdeleGroup K where
  toFun x :=
    (1,
      ⟨finitePlaceValue v x, by
        have hAway :
            ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
              w ≠ v := by
          rw [Filter.eventually_cofinite]
          simp
        filter_upwards [hAway] with w hw
        rw [finitePlaceValue_of_ne v w x hw]
        exact Subgroup.one_mem _⟩)
  map_one' := by
    apply Prod.ext
    · rfl
    · apply RestrictedProduct.ext
      intro w
      change finitePlaceValue v 1 w = (1 : (w.adicCompletion K)ˣ)
      by_cases hw : w = v
      · subst w
        simp
      · simp [finitePlaceValue_of_ne v w 1 hw]
  map_mul' x y := by
    apply Prod.ext
    · simp
    · apply RestrictedProduct.ext
      intro w
      change finitePlaceValue v (x * y) w =
        finitePlaceValue v x w * finitePlaceValue v y w
      by_cases hw : w = v
      · subst w
        simp
      · simp [finitePlaceValue_of_ne v w x hw,
          finitePlaceValue_of_ne v w y hw,
          finitePlaceValue_of_ne v w (x * y) hw]

/-- A finite-place idele recovers its prescribed component at the
supporting place. -/
@[simp]
theorem finitePlaceIdele_finiteComponent_same
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    IdeleGroup.finiteComponent v
        (finitePlaceIdele v x) = x :=
  finitePlaceValue_same v x

/-- A finite-place idele has component one at every other finite place. -/
@[simp]
theorem finitePlaceIdele_finiteComponent_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (h : w ≠ v) :
    IdeleGroup.finiteComponent w
        (finitePlaceIdele v x) = 1 :=
  finitePlaceValue_of_ne v w x h

/-- A finite-place idele has component one at every infinite place. -/
@[simp]
theorem finitePlaceIdele_infiniteComponent
    (v : HeightOneSpectrum (𝓞 K))
    (w : InfinitePlace K)
    (x : (v.adicCompletion K)ˣ) :
    IdeleGroup.infiniteComponent w
        (finitePlaceIdele v x) = 1 := by
  rfl

/-- Insert one finite-place element and then pass to the idele class
group. -/
def finitePlaceIdeleClass
    (v : HeightOneSpectrum (𝓞 K)) :
    (v.adicCompletion K)ˣ →* IdeleClassGroup K :=
  (QuotientGroup.mk'
    (IdeleGroup.principalSubgroup K)).comp
      (finitePlaceIdele v)

end IdeleGroup

namespace RelativeIdeleGroup

section Relative

variable
    {K : Type*} [Field K] [NumberField K]
    {L : Type*} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

/-- The dependent archimedean tensor value which is `z` at `v` and
`1` elsewhere. -/
 def relativeInfinitePlaceValue
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ)
    (w : InfinitePlace K) :
    (w.Completion ⊗[K] L)ˣ :=
  if h : w = v then h.symm ▸ z else 1

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
@[simp]
private theorem relativeInfinitePlaceValue_same
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    relativeInfinitePlaceValue (L := L) v z v = z := by
  simp [relativeInfinitePlaceValue]

omit [NumberField K] [NumberField L] [FiniteDimensional K L] in
@[simp]
private theorem relativeInfinitePlaceValue_of_ne
    (v w : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ)
    (h : w ≠ v) :
    relativeInfinitePlaceValue (L := L) v z w = 1 := by
  simp [relativeInfinitePlaceValue, h]

/-- Restricted local tensor data supported at one archimedean place. -/
 noncomputable def relativeInfinitePlaceData
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeLocalIdeleData (K := K) (L := L) where
  infinite w := relativeInfinitePlaceValue (L := L) v z w
  finite _ := 1
  eventually_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_integral i
    filter_upwards [hBase] with w hw
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    exact hw
  eventually_inverse_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_inverse_integral i
    filter_upwards [hBase] with w hw
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    exact hw

/-- A relative idele supported at the single archimedean place `v`. -/
def relativeInfinitePlaceIdele
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup K L :=
  relativeIdeleOfLocalData
    (K := K) (L := L)
    (relativeInfinitePlaceData (K := K) (L := L) v z)

omit [NumberField L] in
/-- A relative archimedean one-place idele recovers its prescribed
tensor component at the supporting place. -/
@[simp]
theorem relativeInfinitePlaceIdele_infiniteComponent_same
    (v : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) v
        (relativeInfinitePlaceIdele (K := K) (L := L) v z) =
      z := by
  rw [relativeInfinitePlaceIdele,
    relativeIdeleOfLocalData_infiniteComponent]
  exact relativeInfinitePlaceValue_same (L := L) v z

omit [NumberField L] in
/-- A relative archimedean one-place idele has component one at every
other archimedean place. -/
@[simp]
theorem relativeInfinitePlaceIdele_infiniteComponent_of_ne
    (v w : InfinitePlace K)
    (z : (v.Completion ⊗[K] L)ˣ)
    (h : w ≠ v) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeInfinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeInfinitePlaceIdele,
    relativeIdeleOfLocalData_infiniteComponent]
  exact relativeInfinitePlaceValue_of_ne (L := L) v w z h

omit [NumberField L] in
/-- A relative archimedean one-place idele has component one at every
finite place. -/
@[simp]
theorem relativeInfinitePlaceIdele_finiteComponent
    (v : InfinitePlace K)
    (w : HeightOneSpectrum (𝓞 K))
    (z : (v.Completion ⊗[K] L)ˣ) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeInfinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeInfinitePlaceIdele,
    relativeIdeleOfLocalData_finiteComponent]
  rfl

/-- The dependent local tensor value which is `z` at `v` and `1`
elsewhere. -/
 def relativeFinitePlaceValue
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ)
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletion K ⊗[K] L)ˣ :=
  if h : w = v then h.symm ▸ z else 1

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
private theorem relativeFinitePlaceValue_same
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    relativeFinitePlaceValue (L := L) v z v = z := by
  simp [relativeFinitePlaceValue]

omit [NumberField L] [FiniteDimensional K L] in
@[simp]
 theorem relativeFinitePlaceValue_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ)
    (h : w ≠ v) :
    relativeFinitePlaceValue (L := L) v z w = 1 := by
  simp [relativeFinitePlaceValue, h]

/-- Restricted local data supported at one finite place. -/
 noncomputable def relativeFinitePlaceData
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeLocalIdeleData (K := K) (L := L) where
  infinite _ := 1
  finite w := relativeFinitePlaceValue (L := L) v z w
  eventually_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_integral i
    have hAway :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          w ≠ v := by
      rw [Filter.eventually_cofinite]
      simp
    filter_upwards [hBase, hAway] with w hw hne
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    simpa [relativeFinitePlaceValue_of_ne
      (L := L) v w z hne] using hw
  eventually_inverse_integral i := by
    have hBase :=
      (relativeIdeleToLocalData
        (K := K) (L := L)
        (1 : RelativeIdeleGroup K L)).eventually_inverse_integral i
    have hAway :
        ∀ᶠ w : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
          w ≠ v := by
      rw [Filter.eventually_cofinite]
      simp
    filter_upwards [hBase, hAway] with w hw hne
    have hOne :
        (relativeIdeleToLocalData
          (K := K) (L := L)
          (1 : RelativeIdeleGroup K L)).finite w = 1 := by
      change
        RelativeIdeleGroup.finiteComponent
            (K := K) (L := L) w
            (1 : RelativeIdeleGroup K L) = 1
      exact map_one _
    rw [hOne] at hw
    simpa [relativeFinitePlaceValue_of_ne
      (L := L) v w z hne] using hw

/-- A relative idele supported at the single finite place `v`. -/
def relativeFinitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup K L :=
  relativeIdeleOfLocalData
    (K := K) (L := L)
    (relativeFinitePlaceData (K := K) (L := L) v z)

omit [NumberField L] in
/-- A relative finite-place idele recovers its prescribed tensor component
at the supporting place. -/
@[simp]
theorem relativeFinitePlaceIdele_finiteComponent_same
    (v : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) v
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      z := by
  rw [relativeFinitePlaceIdele,
    relativeIdeleOfLocalData_finiteComponent]
  exact relativeFinitePlaceValue_same (L := L) v z

omit [NumberField L] in
/-- A relative finite-place idele has component one at every other finite
place. -/
@[simp]
theorem relativeFinitePlaceIdele_finiteComponent_of_ne
    (v w : HeightOneSpectrum (𝓞 K))
    (z : (v.adicCompletion K ⊗[K] L)ˣ)
    (h : w ≠ v) :
    RelativeIdeleGroup.finiteComponent
        (K := K) (L := L) w
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeFinitePlaceIdele,
    relativeIdeleOfLocalData_finiteComponent]
  exact relativeFinitePlaceValue_of_ne (L := L) v w z h

omit [NumberField L] in
/-- A relative finite-place idele has component one at every infinite
place. -/
@[simp]
theorem relativeFinitePlaceIdele_infiniteComponent
    (v : HeightOneSpectrum (𝓞 K))
    (w : InfinitePlace K)
    (z : (v.adicCompletion K ⊗[K] L)ˣ) :
    RelativeIdeleGroup.infiniteComponent
        (K := K) (L := L) w
        (relativeFinitePlaceIdele (K := K) (L := L) v z) =
      1 := by
  rw [relativeFinitePlaceIdele,
    relativeIdeleOfLocalData_infiniteComponent]
  rfl

end Relative

end RelativeIdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.LocalConductor
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Local conductor subgroups in the idele class group

This file records the one-place higher-unit subgroups used to compare
ray-class moduli with local conductors.  The constructions are
idele- and ray-class data and do not depend on the existence of a
global class field.
-/

open scoped NumberField

noncomputable section

namespace RayClass

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The image in `C_K` of the `n`-th higher-unit group at `v`. -/
def localHigherUnitClassSubgroup
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    Subgroup (IdeleClassGroup K) :=
  (localHigherUnitGroup v n).map
    (IdeleGroup.finitePlaceIdeleClass v)

/-- A one-place higher-unit condition is contained in the corresponding
global ray congruence subgroup. -/
theorem localHigherUnitClassSubgroup_le_congruenceSubgroup
    (m : Modulus K)
    (v : HeightOneSpectrum (𝓞 K)) :
    localHigherUnitClassSubgroup v (m.finitePart v) ≤
      m.congruenceSubgroup := by
  rintro _ ⟨x, hx, rfl⟩
  change
    IdeleGroup.finitePlaceIdeleClass v x ∈
      m.congruenceSubgroup
  rw [Modulus.congruenceSubgroup]
  refine ⟨IdeleGroup.finitePlaceIdele v x, ?_, rfl⟩
  apply Subgroup.mem_sup_left
  rw [Modulus.mem_ideleCongruenceSubgroup_iff]
  refine
    ⟨m.infiniteCongruenceSubgroup.one_mem, ?_⟩
  rw [mem_finiteCongruenceSubgroup_iff]
  intro w
  change
    IdeleGroup.finiteComponent w
        (IdeleGroup.finitePlaceIdele v x) ∈
      localHigherUnitGroup w (m.finitePart w)
  by_cases hw : w = v
  · subst w
    rw [IdeleGroup.finitePlaceIdele_finiteComponent_same]
    change
      x ∈
        (localHigherUnitGroup v (m.finitePart v) :
          Set (v.adicCompletion K)ˣ)
    exact hx
  · rw [
      IdeleGroup.finitePlaceIdele_finiteComponent_of_ne
        v w x hw]
    exact (localHigherUnitGroup w (m.finitePart w)).one_mem

end RayClass

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.InfiniteOnePlaceBaseNorm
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
# Norms of base units supported at one infinite place

For an infinite place `W` of an extension field, a unit of the
completion at the place below `W` can be extended to `W` and inserted
as a one-place idele.  Its ordinary idele norm remains supported at the
place below `W`; the surviving component is the corresponding local
degree power.
-/

open scoped BigOperators NumberField NumberField.LiesOver
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

/-- Extend a unit of the completion below `W` to the completion at
`W`. -/
noncomputable def infinitePlaceBaseUnitExtension
    (W : InfinitePlace L) :
    ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ →*
      W.Completionˣ := by
  letI : W.1.LiesOver
      (_root_.infinitePlaceBelow (K := K) W).1 :=
    ⟨rfl⟩
  exact
    Units.map
      (AbsoluteValue.Completion.map (_root_.infinitePlaceBelow (K := K) W).1 W.1).toMonoidHom

/-- The actual completion map carries negative one to negative one. -/
@[simp]
theorem infinitePlaceBaseUnitExtension_neg_one
    (W : InfinitePlace L) :
    infinitePlaceBaseUnitExtension
        (K := K) (L := L) W
        (-1 :
          ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ) =
      (-1 : W.Completionˣ) := by
  let : W.1.LiesOver
      (_root_.infinitePlaceBelow (K := K) W).1 :=
    ⟨rfl⟩
  apply Units.ext
  simp [infinitePlaceBaseUnitExtension]

/-- The degree of the completed extension at `W` over the completion
at the place below it. -/
noncomputable def infinitePlaceCompletionDegree
    (W : InfinitePlace L) : ℕ := by
  let v := _root_.infinitePlaceBelow (K := K) W
  letI : W.1.LiesOver v.1 := ⟨rfl⟩
  exact Module.finrank v.Completion W.Completion

/-- The idele norm of a base-completion unit supported at one
extension infinite place is the corresponding local-degree power
supported at the place below it. -/
theorem norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension
    (W : InfinitePlace L)
    (x :
      ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ) :
    norm K L
        (infinitePlaceIdele W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdele
        (_root_.infinitePlaceBelow (K := K) W)
        (x ^ infinitePlaceCompletionDegree
          (K := K) (L := L) W) := by
  classical
  let v := _root_.infinitePlaceBelow (K := K) W
  let W₀ :
      {U : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) U = v} :=
    ⟨W, rfl⟩
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext r
    change
      infiniteComponent r
          (norm K L
            (infinitePlaceIdele W
              (infinitePlaceBaseUnitExtension
                (K := K) (L := L) W x))) =
        infiniteComponent r
          (infinitePlaceIdele v
            (x ^ infinitePlaceCompletionDegree
              (K := K) (L := L) W))
    by_cases hr : r = v
    · subst r
      rw [infiniteComponent_norm_eq_prod,
        infinitePlaceIdele_infiniteComponent_same]
      rw [Finset.prod_eq_single W₀]
      · rw [infinitePlaceIdele_infiniteComponent_same]
        let : W.1.LiesOver v.1 := ⟨rfl⟩
        have hmap :
            algebraMap v.Completion W.Completion =
              AbsoluteValue.Completion.map v.1 W.1 := by
          ext y
          exact AbsoluteValue.Completion.algebraMap_apply_of_liesOver v.1 W.1 y
        change
          LocalFieldTheory.normUnits v.Completion W.Completion
              (Units.map
                (AbsoluteValue.Completion.map v.1 W.1).toMonoidHom
                x) =
            x ^ Module.finrank v.Completion W.Completion
        rw [← hmap]
        simpa [
          LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits,
          MonoidHom.id_apply] using
          (LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
            (K := v.Completion) (L := W.Completion) x)
      · intro U _ hU
        have hUW : U.1 ≠ W := by
          intro h
          apply hU
          exact Subtype.ext h
        rw [
          infinitePlaceIdele_infiniteComponent_of_ne
            W U.1
            (infinitePlaceBaseUnitExtension
              (K := K) (L := L) W x)
            hUW,
          map_one]
      · simp
    · rw [
        infiniteComponent_norm_eq_prod,
        infinitePlaceIdele_infiniteComponent_of_ne
          v r
          (x ^ infinitePlaceCompletionDegree
            (K := K) (L := L) W)
          hr]
      apply Finset.prod_eq_one
      intro U _
      have hUW : U.1 ≠ W := by
        intro h
        apply hr
        calc
          r = _root_.infinitePlaceBelow (K := K) U.1 :=
            U.2.symm
          _ = v := by rw [h]
      rw [
        infinitePlaceIdele_infiniteComponent_of_ne
          W U.1
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)
          hUW,
        map_one]
  · apply RestrictedProduct.ext
    intro q
    change
      finiteComponent q
          (norm K L
            (infinitePlaceIdele W
              (infinitePlaceBaseUnitExtension
                (K := K) (L := L) W x))) =
        finiteComponent q
          (infinitePlaceIdele v
            (x ^ infinitePlaceCompletionDegree
              (K := K) (L := L) W))
    rw [finiteComponent_norm_eq_prod,
      infinitePlaceIdele_finiteComponent]
    apply Finset.prod_eq_one
    intro U _
    rw [infinitePlaceIdele_finiteComponent, map_one]

/-- If the chosen infinite place is unramified over the base, the
completed extension has degree one, so the norm of the extended
one-place idele is exactly the original one-place idele. -/
theorem norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isUnramified
    (W : InfinitePlace L)
    (hW : W.IsUnramified K)
    (x :
      ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ) :
    norm K L
        (infinitePlaceIdele W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdele
        (_root_.infinitePlaceBelow (K := K) W) x := by
  let v := _root_.infinitePlaceBelow (K := K) W
  let : W.1.LiesOver v.1 := ⟨rfl⟩
  have hDegree :
      Module.finrank v.Completion W.Completion = 1 :=
    InfinitePlace.IsUnramified.finrank_eq_one
      v hW
  rw [
    norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension,
    show infinitePlaceCompletionDegree
        (K := K) (L := L) W = 1 by
      simpa only [infinitePlaceCompletionDegree, v] using hDegree,
    pow_one]

/-- A real infinite place upstairs is unramified over every lower
number field, so the one-place norm of an extended base unit is
unchanged. -/
theorem norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isReal
    (W : InfinitePlace L)
    (hWReal : W.IsReal)
    (x :
      ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ) :
    norm K L
        (infinitePlaceIdele W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdele
        (_root_.infinitePlaceBelow (K := K) W) x := by
  apply
    norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isUnramified
      (K := K) (L := L) W
  exact InfinitePlace.isUnramified_iff.mpr (Or.inl hWReal)

/-- The degree-one one-place norm equality descends verbatim to the
actual idele class groups. -/
theorem ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isUnramified
    (W : InfinitePlace L)
    (hW : W.IsUnramified K)
    (x :
      ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ) :
    _root_.ideleClassNorm K L
        (infinitePlaceIdeleClass W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdeleClass
        (_root_.infinitePlaceBelow (K := K) W) x := by
  change
    _root_.ideleClassNorm K L
        (QuotientGroup.mk'
          (principalSubgroup L)
          (infinitePlaceIdele W
            (infinitePlaceBaseUnitExtension
              (K := K) (L := L) W x))) =
      QuotientGroup.mk'
        (principalSubgroup K)
        (infinitePlaceIdele
          (_root_.infinitePlaceBelow (K := K) W) x)
  rw [
    _root_.ideleClassNorm_mk,
    norm_infinitePlaceIdele_infinitePlaceBaseUnitExtension_of_isUnramified
      (K := K) (L := L) W hW x]

/-- Idele-class form of the one-place norm equality at a real place
upstairs. -/
theorem ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isReal
    (W : InfinitePlace L)
    (hWReal : W.IsReal)
    (x :
      ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ) :
    _root_.ideleClassNorm K L
        (infinitePlaceIdeleClass W
          (infinitePlaceBaseUnitExtension
            (K := K) (L := L) W x)) =
      infinitePlaceIdeleClass
        (_root_.infinitePlaceBelow (K := K) W) x := by
  apply
    ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isUnramified
      (K := K) (L := L) W
  exact InfinitePlace.isUnramified_iff.mpr (Or.inl hWReal)

/-- At a real place upstairs, the idele-class norm of the one-place
negative-one class is the one-place negative-one class below. -/
theorem ideleClassNorm_infinitePlaceIdeleClass_neg_one_of_isReal
    (W : InfinitePlace L)
    (hWReal : W.IsReal) :
    _root_.ideleClassNorm K L
        (infinitePlaceIdeleClass W (-1 : W.Completionˣ)) =
      infinitePlaceIdeleClass
        (_root_.infinitePlaceBelow (K := K) W)
        (-1 :
          ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ) := by
  rw [← infinitePlaceBaseUnitExtension_neg_one
    (K := K) (L := L) W]
  exact
    ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isReal
      (K := K) (L := L) W hWReal
      (-1 :
        ((_root_.infinitePlaceBelow (K := K) W).Completion)ˣ)

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.OnePlaceBaseNorm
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
# Norms of base units supported at one finite place

For a finite place `v` of an extension field, embed a unit of the
completion at the place below `v` into the completion at `v`, and
support it only at `v`.  Its ordinary idele norm is supported only at
the place below `v`; the surviving component is the corresponding
local-degree power.
-/

open scoped BigOperators NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace IdeleGroup

open AlgebraicNumberTheory.Valuations

universe u v

variable
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

/-- The map from units of the completion below `v` to units of the
completion at `v`, using the actual finite-place completion map. -/
noncomputable def finitePlaceBaseUnitExtension
    (v : HeightOneSpectrum (𝓞 L)) :
    ((_root_.finitePlaceBelow (K := K) v).adicCompletion K)ˣ →*
      (v.adicCompletion L)ˣ :=
  Units.map
    (finitePlaceAdicCompletionMap
      K L
      (_root_.finitePlaceBelow (K := K) v)
      ⟨v, rfl⟩).toMonoidHom

/-- The degree of the actual completed extension at `v` over the
completion at the place below `v`. -/
noncomputable def finitePlaceCompletionDegree
    (v : HeightOneSpectrum (𝓞 L)) : ℕ := by
  let q := _root_.finitePlaceBelow (K := K) v
  let W :
      {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = q} :=
    ⟨v, rfl⟩
  letI : Algebra (q.adicCompletion K) (v.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L q W).toAlgebra
  letI : Module.Finite (q.adicCompletion K) (v.adicCompletion L) :=
    finitePlaceAdicCompletionMap_moduleFinite K L q W
  exact Module.finrank (q.adicCompletion K) (v.adicCompletion L)

/-- The completed local degree at an actual finite place is positive. -/
theorem finitePlaceCompletionDegree_pos
    (v : HeightOneSpectrum (𝓞 L)) :
    0 <
      finitePlaceCompletionDegree
        (K := K) (L := L) v := by
  let q := _root_.finitePlaceBelow (K := K) v
  let W :
      {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = q} :=
    ⟨v, rfl⟩
  let : Algebra (q.adicCompletion K) (v.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L q W).toAlgebra
  let : Module.Finite (q.adicCompletion K) (v.adicCompletion L) :=
    finitePlaceAdicCompletionMap_moduleFinite K L q W
  change
    0 <
      Module.finrank
        (q.adicCompletion K) (v.adicCompletion L)
  exact Module.finrank_pos

omit [FiniteDimensional K L] in
/-- The idele norm of a base-completion unit supported at one extension
place is the corresponding local-degree power supported at the place
below it. -/
theorem norm_finitePlaceIdele_finitePlaceBaseUnitExtension
    (v : HeightOneSpectrum (𝓞 L))
    (x :
      ((_root_.finitePlaceBelow (K := K) v).adicCompletion K)ˣ) :
    norm K L
        (finitePlaceIdele v
          (finitePlaceBaseUnitExtension
            (K := K) (L := L) v x)) =
      finitePlaceIdele
        (_root_.finitePlaceBelow (K := K) v)
        (x ^ finitePlaceCompletionDegree
          (K := K) (L := L) v) := by
  classical
  let q := _root_.finitePlaceBelow (K := K) v
  let W₀ :
      {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = q} :=
    ⟨v, rfl⟩
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      infiniteComponent w
          (norm K L
            (finitePlaceIdele v
              (finitePlaceBaseUnitExtension
                (K := K) (L := L) v x))) =
        infiniteComponent w
          (finitePlaceIdele q
            (x ^ finitePlaceCompletionDegree
              (K := K) (L := L) v))
    rw [infiniteComponent_norm_eq_prod]
    rw [finitePlaceIdele_infiniteComponent]
    apply Finset.prod_eq_one
    intro W _
    rw [finitePlaceIdele_infiniteComponent]
    exact map_one _
  · apply Subtype.ext
    funext r
    change
      finiteComponent r
          (norm K L
            (finitePlaceIdele v
              (finitePlaceBaseUnitExtension
                (K := K) (L := L) v x))) =
        finiteComponent r
          (finitePlaceIdele q
            (x ^ finitePlaceCompletionDegree
              (K := K) (L := L) v))
    by_cases hr : r = q
    · subst r
      rw [finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_same]
      rw [Finset.prod_eq_single W₀]
      · rw [finitePlaceIdele_finiteComponent_same]
        let :
            Algebra (q.adicCompletion K) (v.adicCompletion L) :=
          (finitePlaceAdicCompletionMap K L q W₀).toAlgebra
        let : Module.Finite (q.adicCompletion K) (v.adicCompletion L) :=
          finitePlaceAdicCompletionMap_moduleFinite K L q W₀
        have hmap :
            algebraMap (q.adicCompletion K) (v.adicCompletion L) =
              finitePlaceAdicCompletionMap K L q W₀ :=
          RingHom.algebraMap_toAlgebra _
        change
          LocalFieldTheory.normUnits
              (q.adicCompletion K) (v.adicCompletion L)
              (Units.map
                (finitePlaceAdicCompletionMap K L q W₀).toMonoidHom x) =
            x ^ Module.finrank (q.adicCompletion K) (v.adicCompletion L)
        rw [← hmap]
        simpa [
          LocalFieldTheory.IsNonarchimedeanLocalField.mapBaseUnitsToExtensionUnits,
          MonoidHom.id_apply] using
          (LocalFieldTheory.IsNonarchimedeanLocalField.normUnits_algebraMap_base
            (K := q.adicCompletion K) (L := v.adicCompletion L) x)
      · intro W _ hW
        have hWv : W.1 ≠ v := by
          intro h
          apply hW
          exact Subtype.ext h
        rw [
          finitePlaceIdele_finiteComponent_of_ne
            v W.1
            (finitePlaceBaseUnitExtension
              (K := K) (L := L) v x)
            hWv,
          map_one]
      · simp
    · rw [
        finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_of_ne
          q r
          (x ^ finitePlaceCompletionDegree
            (K := K) (L := L) v)
          hr]
      apply Finset.prod_eq_one
      intro W _
      have hWv : W.1 ≠ v := by
        intro h
        apply hr
        calc
          r = _root_.finitePlaceBelow (K := K) W.1 :=
            W.2.symm
          _ = q := by rw [h]
      rw [
        finitePlaceIdele_finiteComponent_of_ne
          v W.1
          (finitePlaceBaseUnitExtension
            (K := K) (L := L) v x)
          hWv,
        map_one]

omit [FiniteDimensional K L] in
/-- The ordinary idele norm of an arbitrary unit supported at one
upper finite place is supported at the place below, with surviving
component equal to the genuine completed local norm. -/
theorem norm_finitePlaceIdele_eq_finitePlaceIdele_normUnits
    (v : HeightOneSpectrum (𝓞 K))
    (W :
      {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v})
    (y : (W.1.adicCompletion L)ˣ) :
    letI :
        Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v W).toAlgebra
    norm K L (finitePlaceIdele W.1 y) =
      finitePlaceIdele v
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L) y) := by
  classical
  let :
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L v W).toAlgebra
  apply Prod.ext
  · apply ContinuousMulEquiv.piUnits.injective
    funext w
    change
      infiniteComponent w
          (norm K L (finitePlaceIdele W.1 y)) =
        infiniteComponent w
          (finitePlaceIdele v
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.1.adicCompletion L) y))
    rw [infiniteComponent_norm_eq_prod]
    rw [finitePlaceIdele_infiniteComponent]
    apply Finset.prod_eq_one
    intro W' _
    rw [finitePlaceIdele_infiniteComponent]
    exact map_one _
  · apply Subtype.ext
    funext r
    change
      finiteComponent r
          (norm K L (finitePlaceIdele W.1 y)) =
        finiteComponent r
          (finitePlaceIdele v
            (LocalFieldTheory.normUnits
              (v.adicCompletion K) (W.1.adicCompletion L) y))
    by_cases hr : r = v
    · subst r
      rw [finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_same]
      rw [Finset.prod_eq_single W]
      · rw [finitePlaceIdele_finiteComponent_same]
      · intro W' _ hW'
        have hne : W'.1 ≠ W.1 := by
          intro h
          apply hW'
          exact Subtype.ext h
        rw [
          finitePlaceIdele_finiteComponent_of_ne W.1 W'.1 y hne,
          map_one]
      · simp
    · rw [
        finiteComponent_norm_eq_prod,
        finitePlaceIdele_finiteComponent_of_ne
          v r
          (LocalFieldTheory.normUnits
            (v.adicCompletion K) (W.1.adicCompletion L) y)
          hr]
      apply Finset.prod_eq_one
      intro W' _
      have hne : W'.1 ≠ W.1 := by
        intro h
        apply hr
        calc
          r = _root_.finitePlaceBelow (K := K) W'.1 :=
            W'.2.symm
          _ = v := by rw [h, W.2]
      rw [
        finitePlaceIdele_finiteComponent_of_ne W.1 W'.1 y hne,
        map_one]

omit [FiniteDimensional K L] in
/-- Passing the preceding one-place norm identity to ordinary idele
classes gives the norm--restriction input used in the global
reciprocity square. -/
theorem ideleClassNorm_finitePlaceIdeleClass_eq_normUnits
    (v : HeightOneSpectrum (𝓞 K))
    (W :
      {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v})
    (y : (W.1.adicCompletion L)ˣ) :
    letI :
        Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v W).toAlgebra
    _root_.ideleClassNorm K L
        (finitePlaceIdeleClass W.1 y) =
      finitePlaceIdeleClass v
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L) y) := by
  classical
  let :
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    (finitePlaceAdicCompletionMap K L v W).toAlgebra
  rw [
    finitePlaceIdeleClass,
    MonoidHom.coe_comp,
    Function.comp_apply,
    _root_.ideleClassNorm_mk,
    norm_finitePlaceIdele_eq_finitePlaceIdele_normUnits]
  rfl

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.All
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
# Ideles in finite extensions of number fields

Public aggregate for base change, extension, and norm maps on ideles and
idele classes.
-/

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteIdeleArtin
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
# The finite-place product of local Artin homomorphisms

For a finite abelian extension of number fields `L / K`, the local
Artin factors of an idele are trivial at all but finitely many finite
places.  This file forms their `finprod` directly in the actual global
Galois group.
-/

open scoped Classical IsMulCommutative NumberField NNReal ValuativeRel
open NumberField IsDedekindDomain
open IdeleGroup RelativeIdeleGroup

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

open AlgebraicNumberTheory.Valuations
open Function

variable {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- A finitely supported product may be regrouped over the fibers of an
arbitrary indexing map. -/
theorem finprod_fibers_eq_sigma
    {α β G : Type*} [CommMonoid G]
    (g : α → β) (f : α → G)
    (hf : HasFiniteMulSupport f) :
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
      ∏ᶠ x : α, f x := by
  classical
  let s := hf.toFinset
  have hFiber (b : β) :
      (∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ x ∈ s with g x = b, f x := by
    rw [finprod_eq_prod_of_mulSupport_subset
      (fun x : {x : α // g x = b} => f x.1)
      (s := s.subtype fun x => g x = b)]
    · simp only [Finset.prod_subtype_eq_prod_filter]
    · intro x hx
      change x ∈ s.subtype (fun x => g x = b)
      change f x.1 ≠ 1 at hx
      exact Finset.mem_subtype.mpr (hf.mem_toFinset.2 hx)
  calc
    (∏ᶠ b : β,
        ∏ᶠ x : {x : α // g x = b}, f x.1) =
        ∏ᶠ b : β,
          ∏ x ∈ s with g x = b, f x :=
      finprod_congr hFiber
    _ = ∏ x ∈ s, f x := by
      rw [finprod_eq_prod_of_mulSupport_subset _
        (s.mulSupport_of_fiberwise_prod_subset_image f g)]
      exact
        Finset.prod_fiberwise_of_maps_to
          (t := s.image g)
          (fun x hx => Finset.mem_image_of_mem g hx) f
    _ = ∏ᶠ x : α, f x :=
      (finprod_eq_prod f hf).symm

/-- A local norm of an integral unit at a finite place is again an
integral unit at the place below. -/
theorem normUnits_mem_finitePlaceIntegerUnits
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (v : HeightOneSpectrum (𝓞 K))
    (w : AbsoluteValueExtension
      (HeightOneSpectrum.adicAbv K v) M)
    (x :
      ((finitePlaceExtensionCentre
        (K := K) (L := M) v w).adicCompletion M)ˣ)
    (hx :
      x ∈
        ((finitePlaceExtensionCentre
          (K := K) (L := M) v w).adicCompletionIntegers M).units) :
    letI : Algebra (v.adicCompletion K)
        ((finitePlaceExtensionCentre
          (K := K) (L := M) v w).adicCompletion M) :=
      (finitePlaceAdicCompletionMap K M v
        ⟨finitePlaceExtensionCentre (K := K) (L := M) v w,
          finitePlaceBelow_finitePlaceExtensionCentre
            (K := K) (L := M) v w⟩).toAlgebra
    LocalFieldTheory.normUnits
        (v.adicCompletion K)
        ((finitePlaceExtensionCentre
          (K := K) (L := M) v w).adicCompletion M) x ∈
      (v.adicCompletionIntegers K).units := by
  let W : {W : HeightOneSpectrum (𝓞 M) //
      _root_.finitePlaceBelow (K := K) W = v} :=
    ⟨finitePlaceExtensionCentre (K := K) (L := M) v w,
      finitePlaceBelow_finitePlaceExtensionCentre
        (K := K) (L := M) v w⟩
  let : Algebra (v.adicCompletion K)
      ((finitePlaceExtensionCentre
        (K := K) (L := M) v w).adicCompletion M) :=
    (finitePlaceAdicCompletionMap K M v W).toAlgebra
  let z : (W.1.adicCompletionIntegers M).units := ⟨x, hx⟩
  simpa only [W, z, Subgroup.coe_subtype] using
    IdeleGroup.finitePlace_normUnits_mem_integerUnits
      (K := K) (L := M) v W z

/-- The finite local Artin factors of an idele have finite multiplicative
support.  This is the support input for applying homomorphisms to the
finite-place global Artin product. -/
theorem finitePlaceArtinFactors_hasFiniteMulSupport
    (a : IdeleGroup K) :
    HasFiniteMulSupport
      (fun v : HeightOneSpectrum (𝓞 K) =>
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (IdeleGroup.finiteComponent v a)) := by
  let S : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | a.2 v ∉ (v.adicCompletionIntegers K).units}
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ W : HeightOneSpectrum (𝓞 L),
      W.asIdeal.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal}
  have hS : S.Finite :=
    Filter.eventually_cofinite.mp
      (FiniteIdeleGroup.eventually_mem_localUnits a.2)
  have hT : T.Finite :=
    AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)
  rw [HasFiniteMulSupport]
  apply (hS.union hT).subset
  rw [mulSupport_subset_iff']
  intro v hv
  have hvS : v ∉ S := by
    intro hvS
    exact hv (Set.mem_union_left T hvS)
  have hvT : v ∉ T := by
    intro hvT
    exact hv (Set.mem_union_right S hvT)
  have hNorm :
      IdeleGroup.finiteComponent v a ∈
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
    apply
      adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedAt
          (K := K) (L := L) v (by
            by_contra hram
            apply hvT
            change
              ∃ W : HeightOneSpectrum (𝓞 L),
                W.asIdeal.LiesOver v.asIdeal ∧
                  ¬ Algebra.IsUnramifiedAt
                    (𝓞 K) W.asIdeal
            exact
              ⟨finitePlaceExtensionCentre
                  (K := K) (L := L) v
                  (chosenFinitePlaceExtension
                    (L := L) v),
                finitePlaceExtensionCentre_liesOver
                  (K := K) (L := L) v
                  (chosenFinitePlaceExtension
                    (L := L) v),
                hram⟩))
    simpa only [S, Set.mem_ofPred_eq, not_not,
      IdeleGroup.finiteComponent_apply] using hvS
  rw [← chosenFinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v] at hNorm
  exact MonoidHom.mem_ker.mp hNorm

/-- At an unramified finite place, the chosen local Artin map kills
integral idele components. -/
theorem chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
    (v : HeightOneSpectrum (𝓞 K))
    (a : IdeleGroup K)
    (ha :
      IdeleGroup.finiteComponent v a ∈
        (v.adicCompletionIntegers K).units)
    (hunram :
      Algebra.IsUnramifiedAt (𝓞 K)
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension
            (L := L) v)).asIdeal) :
    chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (IdeleGroup.finiteComponent v a) = 1 := by
  have hNorm :
      IdeleGroup.finiteComponent v a ∈
        chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
    apply
      adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v
        (chosenFinitePlaceIsUnramified_of_isUnramifiedAt
          (K := K) (L := L) v hunram)
    exact ha
  rw [← chosenFinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v] at hNorm
  exact MonoidHom.mem_ker.mp hNorm

private theorem chosenFinitePlaceArtinMonoidHom_eq_one_of_mem_localNorm
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ)
    (hx : x ∈ chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v) :
    chosenFinitePlaceArtinMonoidHom (K := K) (L := L) v x = 1 := by
  rw [← chosenFinitePlaceArtinMonoidHom_ker
    (K := K) (L := L) v] at hx
  exact MonoidHom.mem_ker.mp hx

/-- The product over all finite places of the actual local Artin
homomorphisms.  Its value on an idele is a finite product because the
idele is locally integral almost everywhere and the extension is
unramified away from a finite set. -/
noncomputable def finitePlaceGlobalArtinMonoidHom :
    IdeleGroup K →* (L ≃ₐ[K] L) where
  toFun a :=
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (IdeleGroup.finiteComponent v a)
  map_one' := by
    simp only [map_one]
    exact finprod_one
  map_mul' a b := by
    simp only [map_mul]
    exact
      finprod_mul_distrib
        (finitePlaceArtinFactors_hasFiniteMulSupport
          (K := K) (L := L) a)
        (finitePlaceArtinFactors_hasFiniteMulSupport
          (K := K) (L := L) b)

/-- The finite-place global Artin homomorphism is continuous for the
restricted-product topology on ideles and the finite Krull topology on
the Galois group. -/
theorem finitePlaceGlobalArtinMonoidHom_continuous :
    Continuous
      (finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)) := by
  classical
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ W : HeightOneSpectrum (𝓞 L),
      W.asIdeal.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal}
  have hT : T.Finite :=
    AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    hT.toFinset
  let U : Set (IdeleGroup K) :=
    (IdeleGroup.supportedAt (K := K) (S : Set _) : Set _) ∩
      {a | ∀ v ∈ S,
        IdeleGroup.finiteComponent v a ∈
          chosenFinitePlaceLocalNormSubgroup
            (K := K) (L := L) v}
  have hUopen : IsOpen U := by
    have hLocalOpen : IsOpen
        {a : IdeleGroup K | ∀ v ∈ S,
          IdeleGroup.finiteComponent v a ∈
            chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v} := by
      rw [show
        {a : IdeleGroup K | ∀ v ∈ S,
          IdeleGroup.finiteComponent v a ∈
            chosenFinitePlaceLocalNormSubgroup
              (K := K) (L := L) v} =
          ⋂ v ∈ S,
            (IdeleGroup.finiteComponent v) ⁻¹'
              (chosenFinitePlaceLocalNormSubgroup
                (K := K) (L := L) v : Set _) by
        ext a
        simp]
      exact isOpen_biInter_finset fun v _ =>
        (chosenFinitePlaceLocalNormSubgroup_isOpen
          (K := K) (L := L) v).preimage
            (IdeleGroup.finiteComponentContinuous v).continuous
    exact (IdeleGroup.isOpen_supportedAt S).inter hLocalOpen
  have hUone : (1 : IdeleGroup K) ∈ U := by
    constructor
    · exact (IdeleGroup.supportedAt
        (K := K) (S : Set _)).one_mem
    · intro v _
      rw [map_one]
      exact
        (chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v).one_mem
  have hUker :
      U ⊆
        (finitePlaceGlobalArtinMonoidHom
          (K := K) (L := L)) ⁻¹' {1} := by
    intro a ha
    change finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L) a = 1
    apply finprod_eq_one_of_forall_eq_one
    intro v
    by_cases hv : v ∈ S
    · have hvNorm := ha.2 v hv
      rw [← chosenFinitePlaceArtinMonoidHom_ker
        (K := K) (L := L) v] at hvNorm
      exact MonoidHom.mem_ker.mp hvNorm
    · have hvT : v ∉ T := by
        simp only [S, Set.Finite.mem_toFinset] at hv
        exact hv
      have haIntegral :
          IdeleGroup.finiteComponent v a ∈
            (v.adicCompletionIntegers K).units := by
        exact
          (IdeleGroup.mem_supportedAt_iff
            (K := K) (S : Set _) a).mp ha.1 v hv
      apply
        chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
          (K := K) (L := L) v a haIntegral
      by_contra hram
      apply hvT
      exact
        ⟨finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension
              (L := L) v),
          finitePlaceExtensionCentre_liesOver
            (K := K) (L := L) v
            (chosenFinitePlaceExtension
              (L := L) v),
          hram⟩
  apply continuous_of_continuousAt_one _
  rw [continuousAt_def, map_one]
  intro V hV
  apply Filter.mem_of_superset (hUopen.mem_nhds hUone)
  intro a ha
  have hmap : finitePlaceGlobalArtinMonoidHom
      (K := K) (L := L) a = 1 :=
    Set.mem_preimage.mp (hUker ha)
  change finitePlaceGlobalArtinMonoidHom
      (K := K) (L := L) a ∈ V
  simpa only [hmap] using mem_of_mem_nhds hV

/-- The finite Artin product after an idele norm is the `finprod`, over
base finite places, of the products of the corresponding local norm
factors at all finite places upstairs. -/
theorem finitePlaceGlobalArtinMonoidHom_norm_eq_finprod_fibers
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ v : HeightOneSpectrum (𝓞 K),
        Fintype {W : HeightOneSpectrum (𝓞 M) //
          finitePlaceBelow (K := K) W = v} :=
      fun v => by
        let vK := HeightOneSpectrum.adicAbv K v
        let hvK : vK.IsNontrivial :=
          RayClass.adicAbv_isNontrivial v
        letI :=
          completionTensorDecomposition_extensionFintype
            (K := K) (L := M) vK hvK
        exact
          Fintype.ofEquiv (AbsoluteValueExtension vK M)
            (finitePlaceExtensionEquivAbove
              (K := K) (L := M) v)
    letI : ∀ v : HeightOneSpectrum (𝓞 K),
        ∀ W : {W : HeightOneSpectrum (𝓞 M) //
          finitePlaceBelow (K := K) W = v},
          Algebra (v.adicCompletion K)
            (W.1.adicCompletion M) :=
      fun v W =>
        (finitePlaceAdicCompletionMap
          K M v W).toAlgebra
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ∏ W : {W : HeightOneSpectrum (𝓞 M) //
            finitePlaceBelow (K := K) W = v},
          chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v
            (LocalFieldTheory.normUnits
              (v.adicCompletion K)
              (W.1.adicCompletion M)
              (IdeleGroup.finiteComponent W.1 a)) := by
  classical
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      Fintype {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v} :=
    fun v => by
      let vK := HeightOneSpectrum.adicAbv K v
      let hvK : vK.IsNontrivial :=
        RayClass.adicAbv_isNontrivial v
      letI :=
        completionTensorDecomposition_extensionFintype
          (K := K) (L := M) vK hvK
      exact
        Fintype.ofEquiv (AbsoluteValueExtension vK M)
          (finitePlaceExtensionEquivAbove
            (K := K) (L := M) v)
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      ∀ W : {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v},
        Algebra (v.adicCompletion K)
          (W.1.adicCompletion M) :=
    fun v W =>
      (finitePlaceAdicCompletionMap
        K M v W).toAlgebra
  rw [finitePlaceGlobalArtinMonoidHom]
  apply finprod_congr
  intro v
  rw [IdeleGroup.finiteComponent_norm_eq_prod]
  rw [map_prod]

private theorem finitePlaceNormArtinFactor_eq_one_of_component_unit_of_unramified
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M)
    (W : HeightOneSpectrum (𝓞 M))
    (hComponentUnit :
      IdeleGroup.finiteComponent W a ∈
        (W.adicCompletionIntegers M).units)
    (hunram : ChosenFinitePlaceIsUnramified
      (K := K) (L := L) (finitePlaceBelow (K := K) W)) :
    let v := finitePlaceBelow (K := K) W
    letI : Algebra (v.adicCompletion K) (W.adicCompletion M) :=
      (finitePlaceAdicCompletionMap K M v ⟨W, rfl⟩).toAlgebra
    chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (LocalFieldTheory.normUnits
          (v.adicCompletion K)
          (W.adicCompletion M)
          (IdeleGroup.finiteComponent W a)) = 1 := by
  let v := finitePlaceBelow (K := K) W
  let Wv :
      {Q : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) Q = v} :=
    ⟨W, rfl⟩
  let z : (W.adicCompletionIntegers M).units :=
    ⟨IdeleGroup.finiteComponent W a, hComponentUnit⟩
  let : Algebra (v.adicCompletion K) (W.adicCompletion M) :=
    (finitePlaceAdicCompletionMap K M v Wv).toAlgebra
  have hNormUnit :
      LocalFieldTheory.normUnits
          (v.adicCompletion K)
          (W.adicCompletion M)
          (IdeleGroup.finiteComponent W a) ∈
        (v.adicCompletionIntegers K).units := by
    simpa only [z, Subgroup.coe_subtype] using
      IdeleGroup.finitePlace_normUnits_mem_integerUnits
        (K := K) (L := M) v Wv z
  apply
    chosenFinitePlaceArtinMonoidHom_eq_one_of_mem_localNorm
      (K := K) (L := L) v
  apply
    adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
      (K := K) (L := L) v hunram
  exact hNormUnit

/-- The local Artin factors obtained after an idele norm have finite
multiplicative support. -/
theorem finitePlaceNormArtinFactors_hasFiniteMulSupport
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    HasFiniteMulSupport
      (fun W : HeightOneSpectrum (𝓞 M) =>
        let v :=
          finitePlaceBelow (K := K) W
        letI : Algebra (v.adicCompletion K)
            (W.adicCompletion M) :=
          (finitePlaceAdicCompletionMap
            K M v ⟨W, rfl⟩).toAlgebra
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          (LocalFieldTheory.normUnits
            (v.adicCompletion K)
            (W.adicCompletion M)
            (IdeleGroup.finiteComponent W a))) := by
  let S : Set (HeightOneSpectrum (𝓞 M)) :=
    {W | a.2 W ∉ (W.adicCompletionIntegers M).units}
  let T : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | ∃ V : HeightOneSpectrum (𝓞 L),
      V.asIdeal.LiesOver v.asIdeal ∧
        ¬ Algebra.IsUnramifiedAt (𝓞 K) V.asIdeal}
  let U : Set (HeightOneSpectrum (𝓞 M)) :=
    {W | finitePlaceBelow (K := K) W ∈ T}
  have hS : S.Finite :=
    Filter.eventually_cofinite.mp
      (FiniteIdeleGroup.eventually_mem_localUnits a.2)
  have hT : T.Finite :=
    AlgebraicNumberTheory.Ramification.finite_ramified_base_heightOne_primes
      (𝓞 K) (𝓞 L)
  have hU : U.Finite := by
    exact
      Set.Finite.preimage_finitePlaceBelow
        (K := K) (L := M) hT
  rw [HasFiniteMulSupport]
  apply (hS.union hU).subset
  rw [mulSupport_subset_iff']
  intro W hW
  have hWS : W ∉ S := by
    intro hWS
    exact hW (Set.mem_union_left U hWS)
  have hWU : W ∉ U := by
    intro hWU
    exact hW (Set.mem_union_right S hWU)
  let v :=
    finitePlaceBelow (K := K) W
  have hComponentUnit :
      IdeleGroup.finiteComponent W a ∈
        (W.adicCompletionIntegers M).units := by
    simpa only [S, Set.mem_ofPred_eq, not_not,
      IdeleGroup.finiteComponent_apply] using hWS
  have hvT : v ∉ T := by
    intro hvT
    apply hWU
    exact hvT
  apply
    finitePlaceNormArtinFactor_eq_one_of_component_unit_of_unramified
      (K := K) (L := L) a W hComponentUnit
  apply chosenFinitePlaceIsUnramified_of_isUnramifiedAt
    (K := K) (L := L) v
  by_contra hram
  apply hvT
  exact
    ⟨finitePlaceExtensionCentre
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      finitePlaceExtensionCentre_liesOver
        (K := K) (L := L) v
        (chosenFinitePlaceExtension (L := L) v),
      hram⟩

/-- The finite Artin product after an idele norm, indexed directly by
the actual finite places upstairs.  This is the flattened finite-place
form of the local norm--restriction identity used in the global square. -/
theorem finitePlaceGlobalArtinMonoidHom_norm_eq_finprod
    {M : Type}
    [Field M] [NumberField M] [Algebra K M]
    (a : IdeleGroup M) :
    letI : ∀ W : HeightOneSpectrum (𝓞 M),
        Algebra
          ((finitePlaceBelow
            (K := K) W).adicCompletion K)
          (W.adicCompletion M) :=
      fun W =>
        (finitePlaceAdicCompletionMap
          K M
          (finitePlaceBelow (K := K) W)
          ⟨W, rfl⟩).toAlgebra
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
      ∏ᶠ W : HeightOneSpectrum (𝓞 M),
        chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L)
          (finitePlaceBelow (K := K) W)
          (LocalFieldTheory.normUnits
            ((finitePlaceBelow
              (K := K) W).adicCompletion K)
            (W.adicCompletion M)
            (IdeleGroup.finiteComponent W a)) := by
  classical
  let : ∀ W : HeightOneSpectrum (𝓞 M),
      Algebra
        ((finitePlaceBelow
          (K := K) W).adicCompletion K)
        (W.adicCompletion M) :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K M
        (finitePlaceBelow (K := K) W)
        ⟨W, rfl⟩).toAlgebra
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      Fintype {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v} :=
    fun v => by
      let vK := HeightOneSpectrum.adicAbv K v
      let hvK : vK.IsNontrivial :=
        RayClass.adicAbv_isNontrivial v
      letI :=
        completionTensorDecomposition_extensionFintype
          (K := K) (L := M) vK hvK
      exact
        Fintype.ofEquiv (AbsoluteValueExtension vK M)
          (finitePlaceExtensionEquivAbove
            (K := K) (L := M) v)
  let : ∀ v : HeightOneSpectrum (𝓞 K),
      ∀ W : {W : HeightOneSpectrum (𝓞 M) //
        finitePlaceBelow (K := K) W = v},
        Algebra (v.adicCompletion K)
          (W.1.adicCompletion M) :=
    fun v W =>
      (finitePlaceAdicCompletionMap
        K M v W).toAlgebra
  let g :
      HeightOneSpectrum (𝓞 M) →
        HeightOneSpectrum (𝓞 K) :=
    finitePlaceBelow (K := K)
  let f :
      HeightOneSpectrum (𝓞 M) →
        (L ≃ₐ[K] L) :=
    fun W =>
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) (g W)
        (LocalFieldTheory.normUnits
          ((g W).adicCompletion K)
          (W.adicCompletion M)
          (IdeleGroup.finiteComponent W a))
  have hf : HasFiniteMulSupport f := by
    simpa only [f, g] using
      finitePlaceNormArtinFactors_hasFiniteMulSupport
        (K := K) (L := L) a
  calc
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K M a) =
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ∏ W : {W : HeightOneSpectrum (𝓞 M) //
              g W = v},
            chosenFinitePlaceArtinMonoidHom
              (K := K) (L := L) v
              (LocalFieldTheory.normUnits
                (v.adicCompletion K)
                (W.1.adicCompletion M)
                (IdeleGroup.finiteComponent W.1 a)) := by
      simpa only [g] using
        finitePlaceGlobalArtinMonoidHom_norm_eq_finprod_fibers
          (K := K) (L := L) a
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ∏ᶠ W : {W : HeightOneSpectrum (𝓞 M) //
              g W = v},
            f W.1 := by
      apply finprod_congr
      intro v
      rw [finprod_eq_prod_of_fintype]
      apply Finset.prod_congr rfl
      intro W _
      rcases W with ⟨W, hW⟩
      subst v
      simp only [f, g]
    _ = ∏ᶠ W : HeightOneSpectrum (𝓞 M), f W :=
      finprod_fibers_eq_sigma g f hf
    _ = ∏ᶠ W : HeightOneSpectrum (𝓞 M),
          chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L)
            (finitePlaceBelow (K := K) W)
            (LocalFieldTheory.normUnits
              ((finitePlaceBelow (K := K) W).adicCompletion K)
              (W.adicCompletion M)
              (IdeleGroup.finiteComponent W a)) := by
      apply finprod_congr
      intro W
      simp only [f, g]

/-- The finite part of the Artin norm--restriction field diamond.
Restriction of the upper finite Artin product is the lower finite Artin product
after the ordinary idele norm. -/
theorem finitePlaceGlobalArtinMonoidHom_norm_restriction
    {K' L' : Type}
    [Field K'] [NumberField K']
    [Field L'] [NumberField L']
    [Algebra K K'] [Algebra K' L'] [Algebra K L']
    [IsScalarTower K K' L']
    [Algebra L L'] [IsScalarTower K L L']
    [IsAbelianGalois K' L'] :
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K)).comp
        (finitePlaceGlobalArtinMonoidHom
          (K := K') (L := L')) =
      (finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)).comp
        (IdeleGroup.norm K K') := by
  apply MonoidHom.ext
  intro a
  let : ∀ W : HeightOneSpectrum (𝓞 K'),
      Algebra
        ((finitePlaceBelow
          (K := K) W).adicCompletion K)
        (W.adicCompletion K') :=
    fun W =>
      (finitePlaceAdicCompletionMap
        K K'
        (finitePlaceBelow (K := K) W)
        ⟨W, rfl⟩).toAlgebra
  change
    ((AlgEquiv.restrictNormalHom L).comp
        (AlgEquiv.restrictScalarsHom K))
        (∏ᶠ W : HeightOneSpectrum (𝓞 K'),
          chosenFinitePlaceArtinMonoidHom
            (K := K') (L := L') W
            (IdeleGroup.finiteComponent W a)) =
      finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (IdeleGroup.norm K K' a)
  rw [finitePlaceGlobalArtinMonoidHom_norm_eq_finprod]
  rw [MonoidHom.map_finprod
    ((AlgEquiv.restrictNormalHom L).comp
      (AlgEquiv.restrictScalarsHom K))
    (finitePlaceArtinFactors_hasFiniteMulSupport
      (K := K') (L := L') a)]
  apply finprod_congr
  intro W
  exact
    DFunLike.congr_fun
      (chosenFinitePlaceArtinMonoidHom_norm_restriction
        (K := K) (L := L) W)
      (IdeleGroup.finiteComponent W a)

/-- On an idele supported at one finite place, the finite global product
is exactly that local Artin factor. -/
@[simp]
theorem finitePlaceGlobalArtinMonoidHom_finitePlaceIdele
    (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    finitePlaceGlobalArtinMonoidHom
        (K := K) (L := L)
        (finitePlaceIdele v x) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x := by
  change
    (∏ᶠ w : HeightOneSpectrum (𝓞 K),
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) w
        (IdeleGroup.finiteComponent w (finitePlaceIdele v x))) =
      chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x
  rw [finprod_eq_single _ v]
  · rw [finitePlaceIdele_finiteComponent_same]
  · intro w hw
    rw [finitePlaceIdele_finiteComponent_of_ne v w x hw,
      map_one]

end Reciprocity
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.FinitePrime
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
# Normalized finite-prime ideles

This file defines the idele supported at one finite place with normalized
local order one, and computes its associated fractional ideal and ideal
class. These constructions are independent of class field theory.
-/

open scoped NumberField

noncomputable section

namespace IdeleGroup

open NumberField IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K]

/-- The idele supported at `v` whose normalized local order is one. -/
def finitePrimeIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup K :=
  finitePlaceIdele v (FiniteIdeleGroup.chosenLocalOrderSection v 1)

/-- The fractional ideal of the normalized one-place prime idele is the
corresponding prime ideal. -/
@[simp]
theorem fractionalIdeal_finitePrimeIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    fractionalIdeal (finitePrimeIdele v) =
      FractionalIdealGroup.prime v := by
  apply FractionalIdealGroup.ext_count
  intro w
  change
    FractionalIdeal.count K w
        ((FiniteIdeleGroup.fractionalIdeal
          (finitePrimeIdele v).2 :
            FractionalIdealGroup K) :
          FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.count K w
        ((FractionalIdealGroup.prime v :
            FractionalIdealGroup K) :
          FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K)
  rw [FiniteIdeleGroup.fractionalIdeal]
  change
    FractionalIdeal.count K w
        (((FractionalIdealGroup.factorization
          (FiniteIdeleGroup.valuationVector
            (finitePrimeIdele v).2) :
              FractionalIdealGroup K) :
            FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K)) =
      FractionalIdeal.count K w
        (v.asIdeal :
          FractionalIdeal
            (nonZeroDivisors (𝓞 K)) K)
  rw [FractionalIdealGroup.count_factorization,
    FiniteIdeleGroup.valuationVector_apply]
  by_cases hw : w = v
  · subst w
    rw [← finiteComponent_apply, finitePrimeIdele,
      finitePlaceIdele_finiteComponent_same,
      FiniteIdeleGroup.localOrder_chosenLocalOrderSection,
      FractionalIdeal.count_self]
  · rw [← finiteComponent_apply, finitePrimeIdele,
      finitePlaceIdele_finiteComponent_of_ne
        v w (FiniteIdeleGroup.chosenLocalOrderSection v 1) hw,
      map_one]
    change
      0 =
        FractionalIdeal.count K w
          (v.asIdeal :
            FractionalIdeal
              (nonZeroDivisors (𝓞 K)) K)
    rw [FractionalIdeal.count_maximal_coprime K w (Ne.symm hw)]

/-- The ordinary ideal class of the normalized one-place prime idele is the
class of the corresponding prime ideal. -/
@[simp]
theorem idealClass_finitePrimeIdele
    (v : HeightOneSpectrum (𝓞 K)) :
    idealClass (finitePrimeIdele v) =
      ClassGroup.mk K (FractionalIdealGroup.prime v) := by
  change
    ClassGroup.mk K (fractionalIdeal (finitePrimeIdele v)) =
      ClassGroup.mk K (FractionalIdealGroup.prime v)
  rw [fractionalIdeal_finitePrimeIdele]

end IdeleGroup

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.PositiveArchimedeanSection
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
# Positive archimedean section of the idele norm

This module constructs an idele supported at one infinite place whose absolute
norm is a prescribed inverse.  Its finite components are trivial and all of
its infinite components lie in the standard positive subgroups.
-/

open scoped Classical IsMulCommutative NNReal NumberField Topology
open NumberField IsDedekindDomain
open NumberField.Units.dirichletUnitTheorem

noncomputable section

universe u

namespace IdeleGroup

variable {K : Type u} [Field K] [NumberField K]

/-- A positive real unit placed in an archimedean completion.  At a complex
place it is first regarded as a complex unit. -/
 noncomputable def positiveArchimedeanLocalComponent
    (v : InfinitePlace K) :
    ℝ≥0ˣ →* v.Completionˣ := by
  by_cases hv : v.IsReal
  · exact
      (Units.mapEquiv
        (InfinitePlace.Completion.ringEquivRealOfIsReal
          hv).symm.toMulEquiv).toMonoidHom.comp
        (Units.map NNReal.toRealHom.toMonoidHom)
  · have hvc : v.IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp hv
    exact
      (Units.mapEquiv
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex
          hvc).symm.toMulEquiv).toMonoidHom.comp
        ((Units.map Complex.ofRealHom.toMonoidHom).comp
          (Units.map NNReal.toRealHom.toMonoidHom))

/-- The positive local archimedean component, with its natural continuity. -/
 noncomputable def positiveArchimedeanLocalComponentContinuous
    (v : InfinitePlace K) :
    ℝ≥0ˣ →ₜ* v.Completionˣ where
  __ := positiveArchimedeanLocalComponent v
  continuous_toFun := by
    by_cases hv : v.IsReal
    · have hcompletion :
          Continuous
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hv).symm.toMulEquiv) := by
        exact
          (RayClass.realCompletionContinuousMulEquiv v hv).symm.continuous.units_map
            (InfinitePlace.Completion.ringEquivRealOfIsReal
              hv).symm.toMonoidHom
      apply
        (hcompletion.comp
          (NNReal.continuous_coe.units_map
            NNReal.toRealHom.toMonoidHom)).congr
      intro r
      simp only [positiveArchimedeanLocalComponent,
        dite_eq_left hv]
      congr 2
    · have hvc : v.IsComplex :=
        InfinitePlace.not_isReal_iff_isComplex.mp hv
      have hcompletion :
          Continuous
            (Units.mapEquiv
              (InfinitePlace.Completion.ringEquivComplexOfIsComplex
                hvc).symm.toMulEquiv) := by
        exact
          (RayClass.complexCompletionContinuousMulEquiv v hvc).symm.continuous.units_map
            (InfinitePlace.Completion.ringEquivComplexOfIsComplex
              hvc).symm.toMonoidHom
      apply
        (hcompletion.comp
          ((Complex.continuous_ofReal.units_map
              Complex.ofRealHom.toMonoidHom).comp
            (NNReal.continuous_coe.units_map
              NNReal.toRealHom.toMonoidHom))).congr
      intro r
      simp only [positiveArchimedeanLocalComponent,
        dite_eq_right hv]
      congr 2

omit [NumberField K] in
@[simp]
private theorem positiveArchimedeanLocalComponentContinuous_apply
    (v : InfinitePlace K) (r : ℝ≥0ˣ) :
    positiveArchimedeanLocalComponentContinuous v r =
      positiveArchimedeanLocalComponent v r :=
  rfl

omit [NumberField K] in
private theorem positiveArchimedeanLocalComponent_nnnorm
    (v : InfinitePlace K) (r : ℝ≥0ˣ) :
    ‖((positiveArchimedeanLocalComponent v r :
        v.Completionˣ) : v.Completion)‖₊ =
      (r : ℝ≥0) := by
  by_cases hv : v.IsReal
  · let e : v.Completion ≃+* ℝ :=
      InfinitePlace.Completion.ringEquivRealOfIsReal hv
    have hcomponent :
        Units.mapEquiv e.toMulEquiv
            (positiveArchimedeanLocalComponent v r) =
          Units.map NNReal.toRealHom.toMonoidHom r := by
      simp only [positiveArchimedeanLocalComponent,
        dite_eq_left hv, MonoidHom.comp_apply]
      change
        Units.mapEquiv e.toMulEquiv
            (Units.mapEquiv e.symm.toMulEquiv
              (Units.map NNReal.toRealHom.toMonoidHom r)) =
          Units.map NNReal.toRealHom.toMonoidHom r
      exact
        (Units.mapEquiv e.toMulEquiv).apply_symm_apply
          (Units.map NNReal.toRealHom.toMonoidHom r)
    have hvalue :
        e
            ((positiveArchimedeanLocalComponent v r :
              v.Completionˣ) : v.Completion) =
          ((r : ℝ≥0ˣ) : ℝ) := by
      simpa [e] using congrArg Units.val hcomponent
    apply NNReal.eq
    simp only [coe_nnnorm]
    calc
      ‖((positiveArchimedeanLocalComponent v r :
          v.Completionˣ) : v.Completion)‖ =
          ‖e
            ((positiveArchimedeanLocalComponent v r :
              v.Completionˣ) : v.Completion)‖ :=
        ((InfinitePlace.Completion.isometryEquivRealOfIsReal
          hv).isometry.norm_map_of_map_zero
          (map_zero e) _).symm
      _ = ‖((r : ℝ≥0ˣ) : ℝ)‖ := by rw [hvalue]
      _ = ((r : ℝ≥0ˣ) : ℝ) :=
        Real.norm_of_nonneg (r : ℝ≥0).coe_nonneg
  · have hvc : v.IsComplex :=
      InfinitePlace.not_isReal_iff_isComplex.mp hv
    let e : v.Completion ≃+* ℂ :=
      InfinitePlace.Completion.ringEquivComplexOfIsComplex hvc
    have hcomponent :
        Units.mapEquiv e.toMulEquiv
            (positiveArchimedeanLocalComponent v r) =
          Units.map Complex.ofRealHom.toMonoidHom
            (Units.map NNReal.toRealHom.toMonoidHom r) := by
      simp only [positiveArchimedeanLocalComponent,
        dite_eq_right hv, MonoidHom.comp_apply]
      change
        Units.mapEquiv e.toMulEquiv
            (Units.mapEquiv e.symm.toMulEquiv
              (Units.map Complex.ofRealHom.toMonoidHom
                (Units.map NNReal.toRealHom.toMonoidHom r))) =
          Units.map Complex.ofRealHom.toMonoidHom
            (Units.map NNReal.toRealHom.toMonoidHom r)
      exact
        (Units.mapEquiv e.toMulEquiv).apply_symm_apply
          (Units.map Complex.ofRealHom.toMonoidHom
            (Units.map NNReal.toRealHom.toMonoidHom r))
    have hvalue :
        e
            ((positiveArchimedeanLocalComponent v r :
              v.Completionˣ) : v.Completion) =
          (((r : ℝ≥0ˣ) : ℝ) : ℂ) := by
      simpa [e] using congrArg Units.val hcomponent
    apply NNReal.eq
    simp only [coe_nnnorm]
    calc
      ‖((positiveArchimedeanLocalComponent v r :
          v.Completionˣ) : v.Completion)‖ =
          ‖e
            ((positiveArchimedeanLocalComponent v r :
              v.Completionˣ) : v.Completion)‖ :=
        ((InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          hvc).isometry.norm_map_of_map_zero
          (map_zero e) _).symm
      _ = ‖(((r : ℝ≥0ˣ) : ℝ) : ℂ)‖ := by rw [hvalue]
      _ = ‖((r : ℝ≥0ˣ) : ℝ)‖ := Complex.norm_real _
      _ = ((r : ℝ≥0ˣ) : ℝ) :=
        Real.norm_of_nonneg (r : ℝ≥0).coe_nonneg

omit [NumberField K] in
private theorem positiveArchimedeanLocalComponent_mem_positive
    (v : InfinitePlace K) (r : ℝ≥0ˣ) :
    positiveArchimedeanLocalComponent v r ∈
      RayClass.infinitePositiveSubgroup v := by
  rw [RayClass.mem_infinitePositiveSubgroup_iff]
  intro hv
  let e : v.Completion ≃+* ℝ :=
    InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have hcomponent :
      Units.mapEquiv e.toMulEquiv
          (positiveArchimedeanLocalComponent v r) =
        Units.map NNReal.toRealHom.toMonoidHom r := by
    simp only [positiveArchimedeanLocalComponent,
      dite_eq_left hv, MonoidHom.comp_apply]
    change
      Units.mapEquiv e.toMulEquiv
          (Units.mapEquiv e.symm.toMulEquiv
            (Units.map NNReal.toRealHom.toMonoidHom r)) =
        Units.map NNReal.toRealHom.toMonoidHom r
    exact
      (Units.mapEquiv e.toMulEquiv).apply_symm_apply
        (Units.map NNReal.toRealHom.toMonoidHom r)
  have hvalue :
      e
          ((positiveArchimedeanLocalComponent v r :
            v.Completionˣ) : v.Completion) =
        ((r : ℝ≥0ˣ) : ℝ) := by
    simpa [e] using congrArg Units.val hcomponent
  change
    0 < e
      ((positiveArchimedeanLocalComponent v r :
        v.Completionˣ) : v.Completion)
  rw [hvalue]
  exact NNReal.coe_pos.mpr
    (pos_iff_ne_zero.mpr r.ne_zero)

/-- The positive root needed to compensate for the multiplicity of the
chosen infinite place. -/
 noncomputable def positiveArchimedeanRoot :
    ℝ≥0ˣ →* ℝ≥0ˣ :=
  Units.map
    (NNReal.rpowMonoidHom
      (((w₀ (K := K)).mult : ℝ)⁻¹))

/-- The positive root map used in the archimedean section is continuous. -/
 noncomputable def positiveArchimedeanRootContinuous :
    ℝ≥0ˣ →ₜ* ℝ≥0ˣ where
  __ := positiveArchimedeanRoot (K := K)
  continuous_toFun :=
    (NNReal.continuous_rpow_const
      (inv_nonneg.mpr (Nat.cast_nonneg _))).units_map
        (NNReal.rpowMonoidHom
          (((w₀ (K := K)).mult : ℝ)⁻¹))

/-- The positive archimedean idele over a number field.  Its finite part is
one, and its sole nontrivial infinite component has been normalized so that
the total archimedean norm is the input. -/
noncomputable def positiveArchimedeanSection
    (K : Type u) [Field K] [NumberField K] :
    ℝ≥0ˣ →* IdeleGroup K :=
  (IdeleGroup.infinitePlaceIdele
      (w₀ (K := K))).comp
    ((positiveArchimedeanLocalComponent
        (w₀ (K := K))).comp
      (positiveArchimedeanRoot (K := K)))

/-- The positive archimedean section as a continuous homomorphism. -/
noncomputable def positiveArchimedeanSectionContinuous
    (K : Type u) [Field K] [NumberField K] :
    ℝ≥0ˣ →ₜ* IdeleGroup K :=
  (IdeleGroup.infinitePlaceIdeleContinuous
      (w₀ (K := K))).comp
    ((positiveArchimedeanLocalComponentContinuous
        (w₀ (K := K))).comp
      (positiveArchimedeanRootContinuous (K := K)))

@[simp]
theorem positiveArchimedeanSectionContinuous_apply
    (r : ℝ≥0ˣ) :
    positiveArchimedeanSectionContinuous K r =
      positiveArchimedeanSection K r :=
  rfl

/-- The positive archimedean section is continuous. -/
theorem continuous_positiveArchimedeanSection :
    Continuous (positiveArchimedeanSection K) :=
  (positiveArchimedeanSectionContinuous K).continuous_toFun

@[simp]
private theorem positiveArchimedeanSection_infiniteComponent_same
    (r : ℝ≥0ˣ) :
    IdeleGroup.infiniteComponent (w₀ (K := K))
        (positiveArchimedeanSection K r) =
      positiveArchimedeanLocalComponent
        (w₀ (K := K))
        (positiveArchimedeanRoot (K := K) r) := by
  change
    IdeleGroup.infiniteComponent (w₀ (K := K))
        (IdeleGroup.infinitePlaceIdele
          (w₀ (K := K))
          (positiveArchimedeanLocalComponent
            (w₀ (K := K))
            (positiveArchimedeanRoot (K := K) r))) = _
  rw [IdeleGroup.infinitePlaceIdele_infiniteComponent_same]

@[simp]
private theorem positiveArchimedeanSection_infiniteComponent_of_ne
    (r : ℝ≥0ˣ) (v : InfinitePlace K)
    (hv : v ≠ w₀ (K := K)) :
    IdeleGroup.infiniteComponent v
        (positiveArchimedeanSection K r) =
      1 := by
  change
    IdeleGroup.infiniteComponent v
        (IdeleGroup.infinitePlaceIdele
          (w₀ (K := K))
          (positiveArchimedeanLocalComponent
            (w₀ (K := K))
            (positiveArchimedeanRoot (K := K) r))) = 1
  exact
    IdeleGroup.infinitePlaceIdele_infiniteComponent_of_ne
      (w₀ (K := K)) v _ hv

/-- Every finite component of the positive archimedean idele is one. -/
@[simp]
theorem positiveArchimedeanSection_finiteComponent
    (r : ℝ≥0ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleGroup.finiteComponent v
        (positiveArchimedeanSection K r) =
      1 := by
  change
    IdeleGroup.finiteComponent v
        (IdeleGroup.infinitePlaceIdele
          (w₀ (K := K))
          (positiveArchimedeanLocalComponent
            (w₀ (K := K))
            (positiveArchimedeanRoot (K := K) r))) = 1
  rw [IdeleGroup.infinitePlaceIdele_finiteComponent]

/-- Every infinite component of the positive archimedean idele lies in the
standard positive subgroup. -/
theorem positiveArchimedeanSection_infiniteComponent_mem_positive
    (r : ℝ≥0ˣ) (v : InfinitePlace K) :
    IdeleGroup.infiniteComponent v
        (positiveArchimedeanSection K r) ∈
      RayClass.infinitePositiveSubgroup v := by
  by_cases hv : v = w₀ (K := K)
  · subst v
    rw [positiveArchimedeanSection_infiniteComponent_same]
    exact
      positiveArchimedeanLocalComponent_mem_positive
        (w₀ (K := K))
        (positiveArchimedeanRoot (K := K) r)
  · rw [positiveArchimedeanSection_infiniteComponent_of_ne
      r v hv]
    exact Subgroup.one_mem _

/-- The positive archimedean idele has absolute idele norm `r⁻¹`. -/
@[simp]
theorem positiveArchimedeanSection_absoluteNorm
    (r : ℝ≥0ˣ) :
    IdeleGroup.absoluteNorm
        (positiveArchimedeanSection K r) =
      r⁻¹ := by
  have hlocal :=
    positiveArchimedeanLocalComponent_nnnorm
      (w₀ (K := K))
      (positiveArchimedeanRoot (K := K) r)
  have hlocal' :
      ‖((positiveArchimedeanLocalComponent
          (w₀ (K := K))
          (positiveArchimedeanRoot (K := K) r) :
            (w₀ (K := K)).Completionˣ) :
          (w₀ (K := K)).Completion)‖₊ =
        (r : ℝ≥0) ^
          (((w₀ (K := K)).mult : ℝ)⁻¹) := by
    simpa [positiveArchimedeanRoot] using hlocal
  have hinfinite :
      InfiniteIdeleGroup.archimedeanNorm
          (positiveArchimedeanSection K r).1 =
        r := by
    rw [InfiniteIdeleGroup.archimedeanNorm_apply]
    classical
    rw [Finset.prod_eq_single (w₀ (K := K))]
    · apply Units.ext
      change
        ‖((IdeleGroup.infiniteComponent (w₀ (K := K))
            (positiveArchimedeanSection K r) :
              (w₀ (K := K)).Completionˣ) :
            (w₀ (K := K)).Completion)‖₊ ^
            (w₀ (K := K)).mult =
          (r : ℝ≥0)
      rw [positiveArchimedeanSection_infiniteComponent_same,
        hlocal']
      exact
        NNReal.rpow_inv_natCast_pow
          (r : ℝ≥0) InfinitePlace.mult_ne_zero
    · intro v _ hv
      have hcomponent :
          InfiniteIdeleGroup.component v
              (positiveArchimedeanSection K r).1 =
            1 := by
        change
          IdeleGroup.infiniteComponent v
              (positiveArchimedeanSection K r) = 1
        exact
          positiveArchimedeanSection_infiniteComponent_of_ne
            r v hv
      rw [hcomponent, map_one, one_pow]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [IdeleGroup.absoluteNorm_apply]
  change
    FiniteIdeleGroup.absoluteNorm (1 : FiniteIdeleGroup K) *
        (InfiniteIdeleGroup.archimedeanNorm
          (positiveArchimedeanSection K r).1)⁻¹ =
      r⁻¹
  rw [map_one, hinfinite, one_mul]

/-- Multiplying an idele by its positive archimedean correction produces an
idele of absolute norm one. -/
noncomputable def positiveArchimedeanNormOneCorrection
    (K : Type u) [Field K] [NumberField K]
    (a : IdeleGroup K) :
    IdeleGroup.normOneSubgroup (K := K) :=
  ⟨a * positiveArchimedeanSection K (IdeleGroup.absoluteNorm a), by
    change
      IdeleGroup.absoluteNorm
          (a * positiveArchimedeanSection K
            (IdeleGroup.absoluteNorm a)) =
        1
    rw [map_mul, positiveArchimedeanSection_absoluteNorm]
    exact mul_inv_cancel (IdeleGroup.absoluteNorm a)⟩

/-- The underlying idele of the norm-one correction is its defining product. -/
@[simp]
theorem positiveArchimedeanNormOneCorrection_coe
    (a : IdeleGroup K) :
    (positiveArchimedeanNormOneCorrection K a : IdeleGroup K) =
      a * positiveArchimedeanSection K (IdeleGroup.absoluteNorm a) :=
  rfl

/-- Every idele is its norm-one correction multiplied by the inverse of the
positive archimedean section. -/
theorem eq_positiveArchimedeanNormOneCorrection_mul_section_inv
    (a : IdeleGroup K) :
    a =
      (positiveArchimedeanNormOneCorrection K a : IdeleGroup K) *
        (positiveArchimedeanSection K
          (IdeleGroup.absoluteNorm a))⁻¹ := by
  rw [positiveArchimedeanNormOneCorrection_coe]
  exact (mul_inv_cancel_right a
    (positiveArchimedeanSection K
      (IdeleGroup.absoluteNorm a))).symm


end IdeleGroup

end

end
