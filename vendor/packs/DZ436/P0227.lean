-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0191
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import DZ436.P0226
public import DZ436.P0211
public import DZ436.P0215
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Order.Monotone.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0205
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayLocalHigherUnitGroup
public import DZ436.P0073
public import DZ436.P0083
public import DZ436.P0181
public import DZ436.P0212
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import DZ436.P0222

@[expose] public section

-- Begin source: ClassFieldTheory.Theorems.HasseArf.RealLowerRamificationGroupCanonical
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Canonical real lower ramification groups

The real-index filtration is decreasing directly from the antitonicity of
powers of the maximal ideal. No choice of a local extension is needed.
-/

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The public real lower groups of a finite Abelian local extension form a
decreasing filtration of its canonical decomposition group. -/
theorem realLowerRamificationGroup_canonical_antitone
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Antitone (ClassFieldTheory.realLowerRamificationGroup K
      (ValuativeRel.valuation L).valuationSubring) := by
  intro s t hst σ hσ x
  have hexp : (Int.ceil (s + 1)).toNat ≤ (Int.ceil (t + 1)).toNat :=
    Int.toNat_le_toNat (Int.ceil_le_ceil (add_le_add_left hst 1))
  exact (Ideal.pow_le_pow_right
    (I := IsLocalRing.maximalIdeal (ValuativeRel.valuation L).valuationSubring)
    hexp) (hσ x)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.UpperRamificationGroupAntitone
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-! # Antitonicity of the canonical upper filtration -/

namespace ClassFieldTheory

/-- The public canonical upper ramification filtration decreases with its
real upper index. -/
theorem upperRamificationGroup_antitone
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    Antitone (upperRamificationGroup K L) := by
  intro s t hst
  have hpsi : inverseHerbrandFunction K L s ≤ inverseHerbrandFunction K L t := by
    apply (herbrandFunction_canonical_strictMono K L).le_iff_le.mp
    rw [herbrandFunction_inverseHerbrandFunction K L s,
      herbrandFunction_inverseHerbrandFunction K L t]
    exact hst
  exact (realLowerRamificationGroup_canonical_antitone K L) hpsi

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.UpperRamificationGroupAfter
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The right-limit upper ramification group
-/

namespace ClassFieldTheory

/-- The right-limit upper group lies in the group at the limiting index. -/
theorem upperRamificationGroupAfter_le
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) :
    upperRamificationGroupAfter K L t ≤ upperRamificationGroup K L t := by
  apply iSup_le
  intro s
  exact upperRamificationGroup_antitone K L (le_of_lt s.property)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.IsUpperRamificationJumpInt
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Integrality of upper ramification jumps

The public upper filtration is transported to the existing local upper
filtration in the implementation layer, including its right limit.
-/

namespace ClassFieldTheory

/-- Every actual upper ramification jump of a finite Abelian local extension
is an integer, including the possible endpoint `-1`. -/
theorem isUpperRamificationJump_int
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    {t : ℝ} (ht : IsUpperRamificationJump K L t) :
    ∃ z : ℤ, t = (z : ℝ) := by
  have hsource : RamificationTheory.LocalField.IsLocalUpperRamificationJump K L t := by
    intro heq
    apply ht
    apply (Subgroup.map_injective
      (((ValuativeRel.valuation L).valuationSubring).decompositionSubgroup K).subtype_injective)
    calc
      (upperRamificationGroup K L t).map
          (((ValuativeRel.valuation L).valuationSubring).decompositionSubgroup K).subtype =
          RamificationTheory.LocalField.localUpperRamificationGroup K L t :=
        HasseArf.upperRamificationGroup_map_subtype_eq_localUpperRamificationGroup
          K L t
      _ = RamificationTheory.LocalField.localUpperRamificationGroupAfter K L t := heq
      _ = (upperRamificationGroupAfter K L t).map
          (((ValuativeRel.valuation L).valuationSubring).decompositionSubgroup K).subtype :=
        (HasseArf.upperRamificationGroupAfter_map_subtype_eq_localUpperRamificationGroupAfter
          K L t).symm
  exact HasseArf.isLocalUpperRamificationJump_int K L hsource

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.HasseArf
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Hasse--Arf theorem

Let `L/K` be a finite abelian extension of nonarchimedean local fields, with
the valuation of `L` extending that of `K`.  If `n` is a jump in the lower
ramification filtration, the corresponding upper index is the Herbrand
value `φ(n)`.  Hasse--Arf says that this upper index is an integer.

This is the standard equivalent integral-lower-jump formulation of the
theorem.  It avoids postulating an opaque predicate for upper jumps: the
lower groups and the Herbrand value are defined explicitly in
`ClassFieldTheory.Definitions.HasseArf` modules from Mathlib's valuation-subring
data.
-/

noncomputable section

namespace ClassFieldTheory

/-- **Hasse--Arf.** For a finite abelian extension of nonarchimedean local
fields, the Herbrand image of every lower ramification jump is integral.

Here the lower filtration is attached to the canonical valuation subring of
`L`.  The `Valuation.HasExtension` assumption records compatibility of the
canonical valuations on `K` and `L`; it is data about the extension, not a
ramification or integrality conclusion. -/
theorem hasseArf
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    {n : ℕ}
    (hn : IsLowerRamificationJump K
      (ValuativeRel.valuation L).valuationSubring n) :
    ∃ z : ℤ,
      herbrandFunctionAtLowerIndex K
        (ValuativeRel.valuation L).valuationSubring n = (z : ℚ) :=
  letI : Small.{0} K := LocalFieldTheory.nonarchimedeanLocalField_small K
  letI : Small.{0} L := LocalFieldTheory.nonarchimedeanLocalField_small L
  letI : Algebra (Shrink.{0} K) (Shrink.{0} L) := HasseArf.shrinkAlgebra K L
  letI : FiniteDimensional (Shrink.{0} K) (Shrink.{0} L) :=
    HasseArf.shrink_finiteDimensional K L
  letI : IsAbelianGalois (Shrink.{0} K) (Shrink.{0} L) :=
    HasseArf.shrink_isAbelianGalois K L
  letI : ValuativeRel (Shrink.{0} K) := LocalFieldTheory.shrinkLocalFieldValuativeRel K
  letI : ValuativeRel (Shrink.{0} L) := LocalFieldTheory.shrinkLocalFieldValuativeRel L
  letI : IsNonarchimedeanLocalField (Shrink.{0} K) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField K
  letI : IsNonarchimedeanLocalField (Shrink.{0} L) :=
    LocalFieldTheory.shrinkLocalField_isNonarchimedeanLocalField L
  letI : Valuation.HasExtension
      (LocalFieldTheory.shrinkLocalFieldValuation K)
      (LocalFieldTheory.shrinkLocalFieldValuation L) := by
    have hcomm (a : Shrink.{0} K) :
        Shrink.ringEquiv L (algebraMap (Shrink.{0} K) (Shrink.{0} L) a) =
          algebraMap K L (Shrink.ringEquiv K a) := by
      have h := congrArg
        (fun F : K →+* Shrink.{0} L => F (Shrink.ringEquiv K a))
        (HasseArf.shrinkAlgebra_commutes K L)
      simpa using congrArg (Shrink.ringEquiv L) h
    exact LocalFieldTheory.hasExtension_comap_ringEquivs
      (Shrink.ringEquiv K) (Shrink.ringEquiv L) hcomm
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)
  letI : Valuation.HasExtension
      (ValuativeRel.valuation (Shrink.{0} K))
      (ValuativeRel.valuation (Shrink.{0} L)) := by
    have hK :
        (LocalFieldTheory.shrinkLocalFieldValuation K).IsEquiv
          (ValuativeRel.valuation (Shrink.{0} K)) :=
      letI : (LocalFieldTheory.shrinkLocalFieldValuation K).Compatible :=
        Valuation.Compatible.ofValuation _
      ValuativeRel.isEquiv _ _
    have hL :
        (LocalFieldTheory.shrinkLocalFieldValuation L).IsEquiv
          (ValuativeRel.valuation (Shrink.{0} L)) :=
      letI : (LocalFieldTheory.shrinkLocalFieldValuation L).Compatible :=
        Valuation.Compatible.ofValuation _
      ValuativeRel.isEquiv _ _
    exact LocalFieldTheory.hasExtension_of_isEquiv
      (LocalFieldTheory.shrinkLocalFieldValuation K)
      (ValuativeRel.valuation (Shrink.{0} K))
      (LocalFieldTheory.shrinkLocalFieldValuation L)
      (ValuativeRel.valuation (Shrink.{0} L)) hK hL
  by
    have hn' : IsLowerRamificationJump (Shrink.{0} K)
        (ValuativeRel.valuation (Shrink.{0} L)).valuationSubring n :=
      (HasseArf.shrink_isLowerRamificationJump_iff K L n).mpr hn
    obtain ⟨z, hz⟩ := HasseArf.hasseArf_canonical
      (Shrink.{0} K) (Shrink.{0} L) hn'
    refine ⟨z, ?_⟩
    rw [← HasseArf.shrink_herbrandFunctionAtLowerIndex_eq K L n]
    exact hz

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.HerbrandFunctionAtLowerIndexNatOfJump
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Natural Herbrand values at lower ramification jumps

The finite-sum Herbrand value is nonnegative at every integral lower index.
For a finite Abelian extension of nonarchimedean local fields, Hasse--Arf
therefore makes the value at each lower jump a natural number.
-/

namespace ClassFieldTheory

universe u v

/-- The rational Herbrand value at any integral lower index is nonnegative. -/
private theorem herbrandFunctionAtLowerIndex_nonneg
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (n : ℕ) :
    0 ≤ herbrandFunctionAtLowerIndex K A n := by
  unfold herbrandFunctionAtLowerIndex
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro i hi
    exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _

/-- At an integral lower ramification jump of a finite Abelian local
extension, the rational Herbrand value is a natural number. -/
theorem herbrandFunctionAtLowerIndex_eq_nat_of_isLowerRamificationJump
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    {n : ℕ}
    (hn : IsLowerRamificationJump K
      (ValuativeRel.valuation L).valuationSubring n) :
    ∃ m : ℕ,
      herbrandFunctionAtLowerIndex K
        (ValuativeRel.valuation L).valuationSubring n = (m : ℚ) := by
  obtain ⟨z, hz⟩ := ClassFieldTheory.hasseArf K L hn
  have hznonneg : 0 ≤ z := by
    have hnonneg := herbrandFunctionAtLowerIndex_nonneg K
      (ValuativeRel.valuation L).valuationSubring n
    rw [hz] at hnonneg
    exact_mod_cast hnonneg
  refine ⟨z.toNat, ?_⟩
  calc
    herbrandFunctionAtLowerIndex K
        (ValuativeRel.valuation L).valuationSubring n = (z : ℚ) := hz
    _ = ((z.toNat : ℕ) : ℚ) := by
      exact_mod_cast (Int.natCast_toNat_eq_self.mpr hznonneg).symm

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.HerbrandFunctionAtLowerIndexDifference
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Herbrand-function increment at integral lower indices

The sum starts at index one: the increment from `n` to `n + 1` is the
cardinality of the next lower group divided by that of the zeroth group.
-/

namespace ClassFieldTheory

universe u v

/-- The difference of successive rational Herbrand values is the
normalized size of the next lower ramification group. -/
theorem herbrandFunctionAtLowerIndex_difference
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (A : ValuationSubring L) (n : ℕ) :
    herbrandFunctionAtLowerIndex K A (n + 1) -
        herbrandFunctionAtLowerIndex K A n =
      (Nat.card (lowerRamificationGroup K A (n + 1)) : ℚ) /
        Nat.card (lowerRamificationGroup K A 0) := by
  rw [herbrandFunctionAtLowerIndex_succ]
  ring

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HasseArf.HerbrandFunctionAtLowerIndexStrictMono
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Strict growth of the integral-index Herbrand function

For a finite extension, each lower ramification group is finite and
nonempty. Thus every increment of the rational Herbrand function is
strictly positive. This does not assert integrality of its values.
-/

namespace ClassFieldTheory

universe u v

/-- The rational Herbrand function at nonnegative integral lower indices is
strictly increasing for a finite field extension. -/
theorem herbrandFunctionAtLowerIndex_strictMono
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : ValuationSubring L) :
    StrictMono (herbrandFunctionAtLowerIndex K A) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [herbrandFunctionAtLowerIndex_succ]
  have hnum : 0 < (Nat.card (lowerRamificationGroup K A (n + 1)) : ℚ) := by
    exact_mod_cast Nat.card_pos (α := lowerRamificationGroup K A (n + 1))
  have hden : 0 < (Nat.card (lowerRamificationGroup K A 0) : ℚ) := by
    exact_mod_cast Nat.card_pos (α := lowerRamificationGroup K A 0)
  exact lt_add_of_pos_right _ (div_pos hnum hden)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.AbelianConductorFiniteNormCriterion
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Finite conductor exponents and local norms

The finite exponent of the conductor is characterized by the determinant
norm from `K_v ⊗[K] L`. This formulation does not choose a place of `L`
above `v`; the implementation proves that the tensor norm image agrees
with the norm group of a chosen local field extension.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- The conductor exponent at `v` is at most `n` exactly when the `n`-th
higher-unit group lies in the finite-place tensor norm image. -/
theorem IsAbelianConductor.finiteExponent_le_iff_higherUnit_le_tensorNorm
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {c : RayClassModulus K}
    (hc : IsAbelianConductor K L c)
    (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    c.finitePart v ≤ n ↔
      rayLocalHigherUnitGroup v n ≤
        (Units.map (Algebra.norm (v.adicCompletion K)) :
          (v.adicCompletion K ⊗[K] L)ˣ →*
            (v.adicCompletion K)ˣ).range := by
  let H :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
      (K := K) (L := L)
  let d : RayClassModulus K :=
    { finitePart := H.fullConductor.finitePart
      infinitePart := H.fullConductor.infinitePart }
  have hd : IsAbelianConductor K L d :=
    normFullConductor_isAbelianConductor K L
  have hcd : c = d := by
    apply le_antisymm
    · exact (hc d).mp ((hd d).mpr le_rfl)
    · exact (hd c).mp ((hc c).mpr le_rfl)
  have hsource :
      H.fullConductor.finitePart v =
        GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v := by
    rw [abelianFullConductor_finiteExponent_eq_localConductorExponent
      (K := K) (L := L) v]
    exact
      (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent_eq_localConductorExponent
        (K := K) (L := L) v).symm
  have hcoeff :
      c.finitePart v =
        GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent
          (K := K) (L := L) v := by
    rw [hcd]
    simpa only [d] using hsource
  have hnorm :
      (Units.map (Algebra.norm (v.adicCompletion K)) :
        (v.adicCompletion K ⊗[K] L)ˣ →*
          (v.adicCompletion K)ˣ).range =
        _root_.chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := L) v := by
    simpa only [_root_.localTensorNorm] using
      (finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup
        (K := K) (L := L) v)
  rw [hcoeff, hnorm]
  rw [rayLocalHigherUnitGroup_eq_rayClass v n]
  constructor
  · intro hn
    exact
      (RayClass.localHigherUnitGroup_antitone v hn).trans
        (GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent_spec
          (K := K) (L := L) v)
  · intro hn
    exact
      GlobalClassFieldTheory.GlobalClassFields.ideleClassNormLocalHigherUnitExponent_min
        (K := K) (L := L) v hn

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.AbelianConductorFiniteExponentIsLeast
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The finite conductor exponent is a genuine local minimum

The local norm condition is satisfied at the conductor exponent and at
every larger exponent, and at no smaller exponent.  The norm is taken from
the whole completion tensor algebra, with no arbitrary place above `v`.
-/

open scoped NumberField TensorProduct
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- The conductor exponent is the least index whose higher-unit group lies
in the finite-place tensor norm image. In particular this set is nonempty. -/
theorem IsAbelianConductor.finiteExponent_isLeast_tensorNorm
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {c : RayClassModulus K}
    (hc : IsAbelianConductor K L c)
    (v : HeightOneSpectrum (𝓞 K)) :
    IsLeast (α := ℕ) {n |
      rayLocalHigherUnitGroup v n ≤
        (Units.map (Algebra.norm (v.adicCompletion K)) :
          (v.adicCompletion K ⊗[K] L)ˣ →*
            (v.adicCompletion K)ˣ).range} (c.finitePart v) := by
  constructor
  · exact (hc.finiteExponent_le_iff_higherUnit_le_tensorNorm v
      (c.finitePart v)).mp le_rfl
  · intro n hn
    exact (hc.finiteExponent_le_iff_higherUnit_le_tensorNorm v n).mpr hn

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.ExistsAbelianConductor
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Existence of the abelian conductor

The conductor of a finite abelian extension is the least modulus whose ray
class field contains that extension. The older theorem name
`embedsInRayClassField_iff_conductor_le` remains available for compatibility;
its conclusion is an existence statement, so this name reflects its type.
-/

namespace ClassFieldTheory

/-- A finite abelian extension of number fields has a conductor. -/
theorem exists_abelianConductor
    (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    ∃ c : RayClassModulus K, IsAbelianConductor K L c :=
  embedsInRayClassField_iff_conductor_le K L

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.ExistsUniqueAbelianConductor
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Unique existence of the abelian conductor

Existence of a least ray-class-field modulus and uniqueness of any modulus
with the same universal property combine into a unique-existence statement.
-/

namespace ClassFieldTheory

/-- The conductor of a finite abelian extension of number fields exists
uniquely. -/
theorem existsUnique_abelianConductor
    (K : Type) [Field K] [NumberField K]
    (L : Type) [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    ∃! c : RayClassModulus K, IsAbelianConductor K L c := by
  obtain ⟨c, hc⟩ := exists_abelianConductor K L
  exact ⟨c, hc, fun d hd => hd.unique hc⟩

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.AbelianConductorRealRamification
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Real places in the public abelian conductor
-/

open scoped NumberField

noncomputable section

namespace ClassFieldTheory

/-- A real place belongs to the public conductor precisely when it ramifies
(complexifies) in the extension. -/
theorem IsAbelianConductor.mem_infinitePart_iff_realRamified
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    {c : RayClassModulus K}
    (hc : IsAbelianConductor K L c)
    (v : RayClassRealPlace K) :
    v ∈ c.infinitePart ↔ ¬ v.1.IsUnramifiedIn L := by
  let H := GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
    (K := K) (L := L)
  have heq : c =
      ({ finitePart := H.fullConductor.finitePart
         infinitePart := H.fullConductor.infinitePart } : RayClassModulus K) :=
    hc.unique (normFullConductor_isAbelianConductor K L)
  rw [heq]
  change v ∈ H.fullConductor.infinitePart ↔ _
  rw [GlobalClassFieldTheory.GlobalClassFields.ideleClassNormFullConductor_infinitePart_eq_realRamificationLocus]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.AbelianConductorFiniteSupport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite support of the conductor

The finite support is exactly the set of base primes ramified somewhere
upstairs. This does not identify an arbitrary defining ray modulus with the
minimal conductor.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- A finite prime occurs in the conductor precisely when some prime above
it is ramified. -/
theorem IsAbelianConductor.mem_finiteSupport_iff_exists_ramified
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L]
    {c : RayClassModulus K}
    (hc : IsAbelianConductor K L c)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ c.finitePart.support ↔
      ∃ W : HeightOneSpectrum (𝓞 L),
        W.asIdeal.LiesOver v.asIdeal ∧
          ¬ Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
  constructor
  · intro hv
    by_contra hnone
    have hall : ∀ W : HeightOneSpectrum (𝓞 L),
        W.asIdeal.LiesOver v.asIdeal →
          Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal := by
      intro W hW
      by_contra hn
      exact hnone ⟨W, hW, hn⟩
    exact (Finsupp.mem_support_iff.mp hv)
      ((hc.finiteExponent_eq_zero_iff_unramified v).mpr hall)
  · rintro ⟨W, hW, hn⟩
    apply Finsupp.mem_support_iff.mpr
    intro hz
    exact hn ((hc.finiteExponent_eq_zero_iff_unramified v).mp hz W hW)

end ClassFieldTheory

end

end
