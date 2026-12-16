-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0211
public import DZ436.P0203
public import DZ436.P0201
public import DZ436.P0202
public import DZ436.P0198
public import DZ436.P0197
public import DZ436.P0179
public import DZ436.P0196
public import DZ436.P0151
public import DZ436.P0038
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Order.Hom.Basic
public import DZ436.P0220
public import DZ436.P0054
public import DZ436.P0137
public import DZ436.P0135
public import DZ436.P0188
public import DZ436.P0031
public import DZ436.P0055
public import DZ436.P0072
public import DZ436.P0036
public import DZ436.P0064
public import DZ436.P0074
public import DZ436.P0076
public import DZ436.P0194
public import DZ436.P0215
public import DZ436.P0059
public import DZ436.P0068
public import DZ436.P0004
public import DZ436.P0098
public import DZ436.P0065
public import DZ436.P0118
public import DZ436.P0106
public import DZ436.P0011
public import DZ436.P0193
public import DZ436.P0099
public import DZ436.P0171
public import DZ436.P0180
public import DZ436.P0132
public import Mathlib.FieldTheory.Galois.Basic
public import DZ436.P0205
public import DZ436.P0206

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.ShrinkLocalClassification
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite abelian local classification in arbitrary universes

The concrete classification for a small local field transfers to an arbitrary
nonarchimedean local field. The transfer respects the actual field-norm subgroup.
-/

noncomputable section

namespace LocalFieldTheory

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The finite abelian classification after moving through the small
representative of `K`. -/
def shrinkFiniteAbelianFieldNormSubgroupOrderIso :
    ClassFieldTheory.FiniteAbelianLocalExtension K ≃o
      (ClassFieldTheory.OpenFiniteIndexSubgroup K)ᵒᵈ := by
  letI : Small.{0} K := nonarchimedeanLocalField_small K
  letI : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
  letI : IsNonarchimedeanLocalField (Shrink.{0} K) :=
    shrinkLocalField_isNonarchimedeanLocalField K
  exact (shrinkChosenFiniteAbelianOrderIso K).trans
    ((LocalClassFieldTheory.finiteAbelianFieldNormSubgroupOrderIso (Shrink.{0} K)).trans
      (shrinkOpenFiniteIndexOrderIso K).dual)

/-- The transported order equivalence sends a finite abelian field to its
actual field-norm subgroup. -/
theorem shrinkFiniteAbelianFieldNormSubgroupOrderIso_apply
    (E : ClassFieldTheory.FiniteAbelianLocalExtension K) :
    (OrderDual.ofDual (shrinkFiniteAbelianFieldNormSubgroupOrderIso K E)).1 =
      E.normSubgroup := by
  let : Small.{0} K := nonarchimedeanLocalField_small K
  let : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
  let : IsNonarchimedeanLocalField (Shrink.{0} K) :=
    shrinkLocalField_isNonarchimedeanLocalField K
  let F := shrinkChosenFiniteAbelianField K E
  have hsmall := LocalClassFieldTheory.finiteAbelianFieldNormSubgroupOrderIso_apply
    (Shrink.{0} K) F
  have hnorm := shrinkChosenFiniteAbelian_normSubgroup_map K E
  have heq :
      (Units.mapEquiv (Shrink.ringEquiv K).symm.toMulEquiv).toMonoidHom =
        (shrinkUnitsContinuousMulEquiv K).symm.toMulEquiv.toMonoidHom := by
    ext x
    rfl
  rw [heq] at hnorm
  change ((OrderDual.ofDual
    (LocalClassFieldTheory.finiteAbelianFieldNormSubgroupOrderIso
      (Shrink.{0} K) F)).1.map
        (shrinkUnitsContinuousMulEquiv K).toMulEquiv.toMonoidHom) = E.normSubgroup
  rw [hsmall]
  change (F.normSubgroup.map
    (shrinkUnitsContinuousMulEquiv K).toMulEquiv.toMonoidHom) = E.normSubgroup
  rw [← hnorm]
  exact (shrinkUnitsContinuousMulEquiv K).toMulEquiv.mapSubgroup.apply_symm_apply
    E.normSubgroup

end LocalFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.All
section



































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
































set_option autoImplicit false

/-!
# Finite local existence theorem

The ordinary norm-subgroup assignment is an order embedding into the
opposite poset of native open finite-index subgroups.  Kummer theory in
characteristic zero and transported Lubin--Tate levels in positive
characteristic prove the existing characteristic-specific order
isomorphisms.  The canonical standard Lubin--Tate construction now also
provides a characteristic-independent finite abelian factor with its exact
norm subgroup.
-/

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalExistenceOrderIso
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Order classification in finite abelian local existence

This module states the classification form of local existence for a
nonarchimedean local field `K`.  Finite abelian intermediate fields of
`SeparableClosure K` are ordered by field inclusion, whereas open
finite-index subgroups of `Kˣ` are ordered contravariantly.  The statement
also records that the order isomorphism sends each extension to its actual
field-norm subgroup.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- Finite abelian local extensions correspond contravariantly to open
finite-index norm subgroups. -/
theorem finiteAbelianLocalExistence_orderIso
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
  ∃ e : FiniteAbelianLocalExtension K ≃o
        (OpenFiniteIndexSubgroup K)ᵒᵈ,
      ∀ E : FiniteAbelianLocalExtension K,
        (OrderDual.ofDual (e E)).1 = E.normSubgroup := by
  exact ⟨LocalFieldTheory.shrinkFiniteAbelianFieldNormSubgroupOrderIso K,
    LocalFieldTheory.shrinkFiniteAbelianFieldNormSubgroupOrderIso_apply K⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.LocalClassFieldTheory.FiniteAbelianLocalExistence
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Finite abelian local existence

This module states the existence half of finite abelian local class field
theory.  Both sides of the correspondence are expressed directly with
Mathlib objects: intermediate fields of `SeparableClosure K` and subgroups
of `Kˣ`.  No implementation-specific class-formation object appears in the
statement.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- Every open finite-index subgroup of `Kˣ` is the norm subgroup of a
finite abelian subextension. -/
theorem finiteAbelianLocalExistence
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∀ H : OpenFiniteIndexSubgroup K,
      ∃ E : FiniteAbelianLocalExtension K,
        E.normSubgroup = H.1 := by
  obtain ⟨e, he⟩ := finiteAbelianLocalExistence_orderIso K
  intro H
  refine ⟨e.symm (OrderDual.toDual H), ?_⟩
  have h := he (e.symm (OrderDual.toDual H))
  rw [e.apply_symm_apply] at h
  exact h.symm

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.PowerResidueTameFormula
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Tame local power-residue formula

This file constructs reduction of local roots of unity, proves its injectivity,
identifies the arithmetic-Frobenius root quotient with the finite-field power
residue symbol, and derives the tame formula for the local Hilbert symbol.
-/

open scoped Classical ValuativeRel

noncomputable section

namespace LocalClassFieldTheory
namespace Kummer

open KummerTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every field-valued `n`-th root of unity has normalized valuation zero. -/
theorem nthRootsSubgroup_valuationMap_eq_zero
    (n : ℕ+) (z : nthRootsSubgroup K (n : ℕ)) :
    valuationMap K (Additive.ofMul z.1) = 0 := by
  have hpow := valuationMap_ofMul_pow K z.1 (n : ℕ)
  have hzero :
      ((n : ℕ) : ℤ) * valuationMap K (Additive.ofMul z.1) = 0 := by
    rw [z.2, valuationMap_ofMul_one] at hpow
    exact hpow.symm
  exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast n.ne_zero)

/-- The canonical valuation-ring unit underlying a local `n`-th root of
unity. -/
noncomputable def nthRootIntegerUnit
    (n : ℕ+) (z : nthRootsSubgroup K (n : ℕ)) : 𝒪[K]ˣ :=
  integerUnitOfValuationMapZero K z.1
    (nthRootsSubgroup_valuationMap_eq_zero K n z)

@[simp]
theorem integerUnitsToFieldUnits_nthRootIntegerUnit
    (n : ℕ+) (z : nthRootsSubgroup K (n : ℕ)) :
    integerUnitsToFieldUnits K (nthRootIntegerUnit K n z) = z.1 :=
  integerUnitOfValuationMapZero_spec K z.1
    (nthRootsSubgroup_valuationMap_eq_zero K n z)

theorem nthRootIntegerUnit_pow
    (n : ℕ+) (z : nthRootsSubgroup K (n : ℕ)) :
    nthRootIntegerUnit K n z ^ (n : ℕ) = 1 := by
  apply integerUnitsToFieldUnits_injective K
  rw [map_pow, integerUnitsToFieldUnits_nthRootIntegerUnit, z.2, map_one]

/-- Reduction of roots of unity from a nonarchimedean local field to its
residue field. -/
noncomputable def localNthRootsReduction
    (n : ℕ+) :
    nthRootsSubgroup K (n : ℕ) →* rootsOfUnity (n : ℕ) 𝓀[K] where
  toFun z :=
    ⟨integerUnitsToResidueUnits K (nthRootIntegerUnit K n z), by
      change
        integerUnitsToResidueUnits K (nthRootIntegerUnit K n z) ^
            (n : ℕ) = 1
      rw [← map_pow, nthRootIntegerUnit_pow, map_one]⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    rfl
  map_mul' := by
    intro z w
    apply Subtype.ext
    apply Units.ext
    rfl

@[simp]
theorem localNthRootsReduction_apply
    (n : ℕ+) (z : nthRootsSubgroup K (n : ℕ)) :
    (localNthRootsReduction K n z).1 =
      integerUnitsToResidueUnits K (nthRootIntegerUnit K n z) :=
  rfl

/-- Reduction of roots of unity commutes with extension of valued fields. -/
theorem localNthRootsReduction_nthRootsSubgroupMap
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (n : ℕ+) (z : nthRootsSubgroup K (n : ℕ)) :
    localNthRootsReduction L n
        (nthRootsSubgroupMap K L (n : ℕ) z) =
      ⟨residueUnitsMapOfValuationExtension K L
          (localNthRootsReduction K n z).1,
        by
          change
            residueUnitsMapOfValuationExtension K L
                (localNthRootsReduction K n z).1 ^ (n : ℕ) = 1
          rw [← map_pow, (localNthRootsReduction K n z).2, map_one]⟩ := by
  apply Subtype.ext
  change
    integerUnitsToResidueUnits L
        (nthRootIntegerUnit L n
          (nthRootsSubgroupMap K L (n : ℕ) z)) =
      residueUnitsMapOfValuationExtension K L
        (integerUnitsToResidueUnits K (nthRootIntegerUnit K n z))
  rw [residueUnitsMap_integerUnitsToResidueUnits]
  congr 1
  apply Units.ext
  apply Subtype.ext
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An `n`-th root of the image of a valuation-ring unit again has normalized
valuation zero. -/
theorem valuationMap_eq_zero_of_pow_eq_map_integerUnit
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (n : ℕ+) (u : 𝒪[K]ˣ) (beta : Lˣ)
    (hbetaPow :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom
          (integerUnitsToFieldUnits K u)) :
    valuationMap L (Additive.ofMul beta) = 0 := by
  have hfieldUnits :
      Units.map (algebraMap K L).toMonoidHom
          (integerUnitsToFieldUnits K u) =
        integerUnitsToFieldUnits L
          (integerUnitsMapOfValuationExtension K L u) := by
    apply Units.ext
    rfl
  have hbaseValuationMap :
      valuationMap L
          (Additive.ofMul
            (Units.map (algebraMap K L).toMonoidHom
              (integerUnitsToFieldUnits K u))) = 0 := by
    rw [hfieldUnits, valuationMap_apply, v_integerUnitsToFieldUnits]
  have hpow := valuationMap_ofMul_pow L beta (n : ℕ)
  rw [hbetaPow, hbaseValuationMap] at hpow
  exact (mul_eq_zero.mp hpow.symm).resolve_left (by
    exact_mod_cast n.ne_zero)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The canonical valuation-ring lift of such a root has the prescribed
`n`-th power. -/
theorem integerUnitOfValuationMapZero_pow_eq_integerUnitsMap
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (n : ℕ+) (u : 𝒪[K]ˣ) (beta : Lˣ)
    (hbetaPow :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom
          (integerUnitsToFieldUnits K u)) :
    integerUnitOfValuationMapZero L beta
        (valuationMap_eq_zero_of_pow_eq_map_integerUnit
          K L n u beta hbetaPow) ^ (n : ℕ) =
      integerUnitsMapOfValuationExtension K L u := by
  apply integerUnitsToFieldUnits_injective L
  calc
    integerUnitsToFieldUnits L
        (integerUnitOfValuationMapZero L beta
          (valuationMap_eq_zero_of_pow_eq_map_integerUnit
            K L n u beta hbetaPow) ^ (n : ℕ)) =
        beta ^ (n : ℕ) := by
      rw [map_pow, integerUnitOfValuationMapZero_spec]
    _ = Units.map (algebraMap K L).toMonoidHom
        (integerUnitsToFieldUnits K u) := hbetaPow
    _ = integerUnitsToFieldUnits L
        (integerUnitsMapOfValuationExtension K L u) := by
      apply Units.ext
      rfl

/-- Arithmetic Frobenius divided by the original integer unit reduces to its
`q - 1` power, where `q` is the base residue-field cardinality. -/
theorem residue_arithmeticFrobenius_integerUnitQuotient
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L]
    (u : 𝒪[L]ˣ) :
    residueUnitsConcreteEquiv L
        (integerUnitsToResidueUnits L
          (Units.mapEquiv
              (galoisGroupIntegerRingEquivOfIsIntegralClosure K L
                (arithmeticFrobeniusOfUnramifiedValuation K L)).toMulEquiv
              u / u)) =
      (residueUnitsConcreteEquiv L (integerUnitsToResidueUnits L u)) ^
        (Nat.card 𝓀[K] - 1) := by
  let : Fintype 𝓀[K] := Fintype.ofFinite _
  let phi : Gal(L / K) :=
    arithmeticFrobeniusOfUnramifiedValuation K L
  let uBar : 𝓀[L]ˣ :=
    residueUnitsConcreteEquiv L (integerUnitsToResidueUnits L u)
  let uFrobenius : 𝒪[L]ˣ :=
    Units.mapEquiv
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L phi).toMulEquiv u
  have hFrobeniusResidue :
      residueUnitsConcreteEquiv L
          (integerUnitsToResidueUnits L uFrobenius) =
        uBar ^ Nat.card 𝓀[K] := by
    calc
      residueUnitsConcreteEquiv L
          (integerUnitsToResidueUnits L uFrobenius) =
          Units.mapEquiv
            (galoisGroupResidueFieldEquivOfIsIntegralClosure K L phi).toMulEquiv
            uBar := by
        apply Units.ext
        have hval := congrArg Units.val
          (galoisGroupResidueFieldEquivOfIsIntegralClosure_integerUnitsToResidueUnits
            K L phi u).symm
        simpa only [uFrobenius, uBar, residueUnitsConcreteEquiv_apply,
          Units.coe_mapEquiv] using hval
      _ = uBar ^ Nat.card 𝓀[K] := by
        apply Units.ext
        change
          galoisGroupResidueAlgEquivOfIsIntegralClosure K L phi
              (uBar : 𝓀[L]) =
            (uBar : 𝓀[L]) ^ Nat.card 𝓀[K]
        simpa only [phi] using
          galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
            K L (uBar : 𝓀[L])
  have hcardPos : 0 < Nat.card 𝓀[K] := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨0⟩
  change
    residueUnitsConcreteEquiv L
        (integerUnitsToResidueUnits L (uFrobenius / u)) =
      uBar ^ (Nat.card 𝓀[K] - 1)
  calc
    residueUnitsConcreteEquiv L
        (integerUnitsToResidueUnits L (uFrobenius / u)) =
        residueUnitsConcreteEquiv L
            (integerUnitsToResidueUnits L uFrobenius) / uBar := by
      simp only [map_div, uBar]
    _ = uBar ^ Nat.card 𝓀[K] / uBar := by
      rw [hFrobeniusResidue]
    _ = uBar ^ (Nat.card 𝓀[K] - 1) := by
      have hcard :
          Nat.card 𝓀[K] = (Nat.card 𝓀[K] - 1) + 1 :=
        (Nat.sub_add_cancel hcardPos).symm
      rw [hcard, pow_succ]
      simp

/-- If `n` is a valuation-ring unit, reduction is injective on the local
`n`-th roots of unity. -/
theorem localNthRootsReduction_injective
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1) :
    Function.Injective (localNthRootsReduction K n) := by
  intro z w hzw
  let zO : 𝒪[K]ˣ := nthRootIntegerUnit K n z
  let wO : 𝒪[K]ˣ := nthRootIntegerUnit K n w
  have hzPow : zO ^ (n : ℕ) = 1 := by
    simpa only [zO] using nthRootIntegerUnit_pow K n z
  have hwPow : wO ^ (n : ℕ) = 1 := by
    simpa only [wO] using nthRootIntegerUnit_pow K n w
  let f : Polynomial 𝒪[K] := Polynomial.X ^ (n : ℕ) - 1
  have hzRoot : f.IsRoot (zO : 𝒪[K]) := by
    rw [Polynomial.IsRoot.def]
    dsimp only [f]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    apply sub_eq_zero.mpr
    change (zO : 𝒪[K]) ^ (n : ℕ) = 1
    exact congrArg Units.val hzPow
  have hwRoot : f.IsRoot (wO : 𝒪[K]) := by
    rw [Polynomial.IsRoot.def]
    dsimp only [f]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    apply sub_eq_zero.mpr
    change (wO : 𝒪[K]) ^ (n : ℕ) = 1
    exact congrArg Units.val hwPow
  have hresUnits :
      residueUnitsConcreteEquiv K (integerUnitsToResidueUnits K wO) =
        residueUnitsConcreteEquiv K (integerUnitsToResidueUnits K zO) := by
    change
      (localNthRootsReduction K n w).1 =
        (localNthRootsReduction K n z).1
    exact congrArg Subtype.val hzw.symm
  have hres :
      IsLocalRing.residue 𝒪[K] (wO : 𝒪[K]) =
        IsLocalRing.residue 𝒪[K] (zO : 𝒪[K]) := by
    calc
      IsLocalRing.residue 𝒪[K] (wO : 𝒪[K]) =
          ((residueUnitsConcreteEquiv K
            (integerUnitsToResidueUnits K wO) : 𝓀[K]ˣ) : 𝓀[K]) :=
        (integerUnitsToResidueUnits_apply K wO).symm
      _ = ((residueUnitsConcreteEquiv K
            (integerUnitsToResidueUnits K zO) : 𝓀[K]ˣ) : 𝓀[K]) :=
        congrArg Units.val hresUnits
      _ = IsLocalRing.residue 𝒪[K] (zO : 𝒪[K]) :=
        integerUnitsToResidueUnits_apply K zO
  have hnUnit : IsUnit ((n : ℕ) : 𝒪[K]) := by
    apply
      (Valuation.integer.integers
        (ValuativeRel.valuation K)).isUnit_iff_valuation_eq_one.mpr
    change ValuativeRel.valuation K ((n : ℕ) : K) = 1
    exact hn
  have hzUnit : IsUnit (zO : 𝒪[K]) := zO.isUnit
  have hderiv : IsUnit (f.derivative.eval (zO : 𝒪[K])) := by
    simpa [f, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Polynomial.eval_mul] using
      hnUnit.mul (hzUnit.pow ((n : ℕ) - 1))
  have hwz : (wO : 𝒪[K]) = (zO : 𝒪[K]) :=
    eq_of_simple_roots_of_residue_eq hzRoot hwRoot hres hderiv
  have hO : zO = wO := by
    apply Units.ext
    exact hwz.symm
  apply Subtype.ext
  calc
    z.1 = integerUnitsToFieldUnits K zO := by
      simpa only [zO] using
        (integerUnitsToFieldUnits_nthRootIntegerUnit K n z).symm
    _ = integerUnitsToFieldUnits K wO := congrArg _ hO
    _ = w.1 := by
      simpa only [wO] using
        integerUnitsToFieldUnits_nthRootIntegerUnit K n w

/-- Away from the residue characteristic, reduction identifies the local
and residue-field `n`-th roots of unity. -/
noncomputable def localNthRootsReductionEquiv
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    nthRootsSubgroup K (n : ℕ) ≃* rootsOfUnity (n : ℕ) 𝓀[K] := by
  letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  letI : Fintype (rootsOfUnity (n : ℕ) 𝓀[K]) := Fintype.ofFinite _
  have hsource :
      Fintype.card (nthRootsSubgroup K (n : ℕ)) = (n : ℕ) := by
    obtain ⟨zeta, hzeta⟩ := hmu
    have hzetaPrimitive : IsPrimitiveRoot zeta (n : ℕ) :=
      (mem_primitiveRoots n.pos).1 hzeta
    rw [← Nat.card_eq_fintype_card]
    calc
      Nat.card (nthRootsSubgroup K (n : ℕ)) =
          Nat.card (rootsOfUnity (n : ℕ) K) :=
        Nat.card_congr
          (nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)).toEquiv
      _ = (n : ℕ) := hzetaPrimitive.card_rootsOfUnity
  have htargetLe :
      Fintype.card (rootsOfUnity (n : ℕ) 𝓀[K]) ≤ (n : ℕ) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_rootsOfUnity 𝓀[K] (n : ℕ)
  have hsourceLe :
      Fintype.card (nthRootsSubgroup K (n : ℕ)) ≤
        Fintype.card (rootsOfUnity (n : ℕ) 𝓀[K]) :=
    Fintype.card_le_of_injective (localNthRootsReduction K n)
      (localNthRootsReduction_injective K n hn)
  have htarget :
      Fintype.card (rootsOfUnity (n : ℕ) 𝓀[K]) = (n : ℕ) := by
    apply Nat.le_antisymm htargetLe
    calc
      (n : ℕ) = Fintype.card (nthRootsSubgroup K (n : ℕ)) := hsource.symm
      _ ≤ Fintype.card (rootsOfUnity (n : ℕ) 𝓀[K]) := hsourceLe
  apply MulEquiv.ofBijective (localNthRootsReduction K n)
  apply (Fintype.bijective_iff_injective_and_card
    (localNthRootsReduction K n)).2
  exact ⟨localNthRootsReduction_injective K n hn,
    hsource.trans htarget.symm⟩

/-- If `K` contains the `n`-th roots of unity and `n` is a local unit, then
`n` divides the order of the residue-field unit group. -/
theorem dvd_residueCard_sub_one_of_primitiveRoots
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    (n : ℕ) ∣ Nat.card 𝓀[K] - 1 := by
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hroots :
      Nat.card (rootsOfUnity (n : ℕ) 𝓀[K]) = (n : ℕ) := by
    calc
      Nat.card (rootsOfUnity (n : ℕ) 𝓀[K]) =
          Nat.card (nthRootsSubgroup K (n : ℕ)) :=
        Nat.card_congr
          (localNthRootsReductionEquiv K n hn hmu).symm.toEquiv
      _ = Nat.card (rootsOfUnity (n : ℕ) K) :=
        Nat.card_congr
          (nthRootsSubgroupEquivRootsOfUnity K (n : ℕ)).toEquiv
      _ = (n : ℕ) := by
        obtain ⟨zeta, hzeta⟩ := hmu
        exact ((mem_primitiveRoots n.pos).1 hzeta).card_rootsOfUnity
  have hdvd :=
    Subgroup.card_dvd_of_injective
      (rootsOfUnity (n : ℕ) 𝓀[K]).subtype Subtype.val_injective
  rw [hroots, Nat.card_units] at hdvd
  exact hdvd

/-- For an `n`-th root of a base integer unit, the residue of its arithmetic
Frobenius quotient is the base residue unit raised to `(q - 1) / n`. -/
theorem residue_arithmeticFrobenius_kummerRootQuotient
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L]
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u : 𝒪[K]ˣ) (beta : Lˣ)
    (hbetaPow :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom
          (integerUnitsToFieldUnits K u)) :
    let betaO :=
      integerUnitOfValuationMapZero L beta
        (valuationMap_eq_zero_of_pow_eq_map_integerUnit
          K L n u beta hbetaPow)
    residueUnitsConcreteEquiv L
        (integerUnitsToResidueUnits L
          (Units.mapEquiv
              (galoisGroupIntegerRingEquivOfIsIntegralClosure K L
                (arithmeticFrobeniusOfUnramifiedValuation K L)).toMulEquiv
              betaO / betaO)) =
      residueUnitsConcreteEquiv L
          (residueUnitsMapOfValuationExtension K L
            (integerUnitsToResidueUnits K u)) ^
        ((Nat.card 𝓀[K] - 1) / (n : ℕ)) := by
  let betaO : 𝒪[L]ˣ :=
    integerUnitOfValuationMapZero L beta
      (valuationMap_eq_zero_of_pow_eq_map_integerUnit
        K L n u beta hbetaPow)
  let betaBar : 𝓀[L]ˣ :=
    residueUnitsConcreteEquiv L (integerUnitsToResidueUnits L betaO)
  let uBar : 𝓀[L]ˣ :=
    residueUnitsConcreteEquiv L
      (residueUnitsMapOfValuationExtension K L
        (integerUnitsToResidueUnits K u))
  have hdvd : (n : ℕ) ∣ Nat.card 𝓀[K] - 1 :=
    dvd_residueCard_sub_one_of_primitiveRoots K n hn hmu
  let m := (Nat.card 𝓀[K] - 1) / (n : ℕ)
  have hcard : Nat.card 𝓀[K] - 1 = (n : ℕ) * m := by
    exact (Nat.div_mul_cancel hdvd).symm.trans (Nat.mul_comm _ _)
  have hbetaOPow :
      betaO ^ (n : ℕ) = integerUnitsMapOfValuationExtension K L u := by
    simpa only [betaO] using
      integerUnitOfValuationMapZero_pow_eq_integerUnitsMap
        K L n u beta hbetaPow
  have hbetaBarPow : betaBar ^ (n : ℕ) = uBar := by
    calc
      betaBar ^ (n : ℕ) =
          residueUnitsConcreteEquiv L
            (integerUnitsToResidueUnits L (betaO ^ (n : ℕ))) := by
        rw [map_pow, map_pow]
      _ = residueUnitsConcreteEquiv L
          (integerUnitsToResidueUnits L
            (integerUnitsMapOfValuationExtension K L u)) := by
        rw [hbetaOPow]
      _ = uBar := by
        rw [← residueUnitsMap_integerUnitsToResidueUnits K L u]
  change
    residueUnitsConcreteEquiv L
        (integerUnitsToResidueUnits L
          (Units.mapEquiv
              (galoisGroupIntegerRingEquivOfIsIntegralClosure K L
                (arithmeticFrobeniusOfUnramifiedValuation K L)).toMulEquiv
              betaO / betaO)) = uBar ^ m
  calc
    residueUnitsConcreteEquiv L
        (integerUnitsToResidueUnits L
          (Units.mapEquiv
              (galoisGroupIntegerRingEquivOfIsIntegralClosure K L
                (arithmeticFrobeniusOfUnramifiedValuation K L)).toMulEquiv
              betaO / betaO)) =
        betaBar ^ (Nat.card 𝓀[K] - 1) := by
      simpa only [betaBar] using
        residue_arithmeticFrobenius_integerUnitQuotient K L betaO
    _ = betaBar ^ ((n : ℕ) * m) := by rw [hcard]
    _ = (betaBar ^ (n : ℕ)) ^ m := by rw [pow_mul]
    _ = uBar ^ m := by rw [hbetaBarPow]

/-- The finite-field tame power-residue symbol, lifted canonically to the
local `n`-th roots of unity. -/
noncomputable def localTamePowerResidueSymbol
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u : 𝒪[K]ˣ) :
    nthRootsSubgroup K (n : ℕ) := by
  letI : Fintype 𝓀[K] := Fintype.ofFinite _
  exact
    (localNthRootsReductionEquiv K n hn hmu).symm
      (AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol
        𝓀[K] n
        (by
          rw [← Nat.card_eq_fintype_card]
          exact dvd_residueCard_sub_one_of_primitiveRoots K n hn hmu)
        (integerUnitsToResidueUnits K u))

/-- Reduction of the lifted tame symbol is the literal finite-field
power-residue symbol. -/
theorem localNthRootsReductionEquiv_localTamePowerResidueSymbol
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u : 𝒪[K]ˣ) :
    letI : Fintype 𝓀[K] := Fintype.ofFinite _
    localNthRootsReductionEquiv K n hn hmu
        (localTamePowerResidueSymbol K n hn hmu u) =
      AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol
        𝓀[K] n
        (by
          rw [← Nat.card_eq_fintype_card]
          exact dvd_residueCard_sub_one_of_primitiveRoots K n hn hmu)
        (integerUnitsToResidueUnits K u) := by
  let : Fintype 𝓀[K] := Fintype.ofFinite _
  exact (localNthRootsReductionEquiv K n hn hmu).apply_symm_apply _

/-- The tame power-residue symbol embedded in an unramified extension is the
root quotient of an `n`-th root by arithmetic Frobenius. -/
theorem nthRootsSubgroupMap_localTamePowerResidueSymbol_eq_arithmeticFrobenius_rootQuotient
    (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L]
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u : 𝒪[K]ˣ) (beta : Lˣ)
    (hbetaPow :
      beta ^ (n : ℕ) =
        Units.map (algebraMap K L).toMonoidHom
          (integerUnitsToFieldUnits K u)) :
    (nthRootsSubgroupMap K L (n : ℕ)
        (localTamePowerResidueSymbol K n hn hmu u)).1 =
      rootQuotient (K := K) (L := L) beta
        (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  let : Fintype 𝓀[K] := Fintype.ofFinite _
  let phi : Gal(L / K) :=
    arithmeticFrobeniusOfUnramifiedValuation K L
  have hbetaPowFixed :
      ∀ sigma : Gal(L / K), sigma • (beta ^ (n : ℕ)) = beta ^ (n : ℕ) := by
    intro sigma
    rw [hbetaPow]
    exact RadicalDatum.smul_algebraMap_unit
      (K := K) (L := L) sigma (integerUnitsToFieldUnits K u)
  let quotientRoot : nthRootsSubgroup L (n : ℕ) :=
    ⟨rootQuotient (K := K) (L := L) beta phi, by
      exact rootQuotient_mem_nthRootsSubgroup_of_pow_fixed
        (K := K) (L := L) hbetaPowFixed phi⟩
  have hnL : ValuativeRel.valuation L ((n : ℕ) : L) = 1 := by
    have hmap :=
      (Valuation.HasExtension.val_map_eq_one_iff
        (ValuativeRel.valuation K) (ValuativeRel.valuation L)
        ((n : ℕ) : K)).2 hn
    simpa only [map_natCast] using hmap
  let betaO : 𝒪[L]ˣ :=
    integerUnitOfValuationMapZero L beta
      (valuationMap_eq_zero_of_pow_eq_map_integerUnit
        K L n u beta hbetaPow)
  let betaFrobeniusO : 𝒪[L]ˣ :=
    Units.mapEquiv
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L phi).toMulEquiv
      betaO
  let quotientO : 𝒪[L]ˣ := betaFrobeniusO / betaO
  have hbetaOField : integerUnitsToFieldUnits L betaO = beta := by
    simpa only [betaO] using
      integerUnitOfValuationMapZero_spec L beta
        (valuationMap_eq_zero_of_pow_eq_map_integerUnit
          K L n u beta hbetaPow)
  have hbetaFrobeniusOField :
      integerUnitsToFieldUnits L betaFrobeniusO =
        phi • integerUnitsToFieldUnits L betaO := by
    apply Units.ext
    rfl
  have hquotientOField :
      integerUnitsToFieldUnits L quotientO =
        rootQuotient (K := K) (L := L) beta phi := by
    calc
      integerUnitsToFieldUnits L quotientO =
          integerUnitsToFieldUnits L betaFrobeniusO /
            integerUnitsToFieldUnits L betaO := by
        change
          integerUnitsToFieldUnits L (betaFrobeniusO / betaO) =
            integerUnitsToFieldUnits L betaFrobeniusO /
              integerUnitsToFieldUnits L betaO
        exact map_div (integerUnitsToFieldUnits L) betaFrobeniusO betaO
      _ = phi • integerUnitsToFieldUnits L betaO /
          integerUnitsToFieldUnits L betaO := by
        rw [hbetaFrobeniusOField]
      _ = phi • beta / beta := by rw [hbetaOField]
      _ = rootQuotient (K := K) (L := L) beta phi := rfl
  have hquotientIntegerUnit :
      nthRootIntegerUnit L n quotientRoot = quotientO := by
    apply integerUnitsToFieldUnits_injective L
    rw [integerUnitsToFieldUnits_nthRootIntegerUnit]
    simpa only [quotientRoot] using hquotientOField.symm
  have hquotientResidue :
      residueUnitsConcreteEquiv L
          (integerUnitsToResidueUnits L quotientO) =
        residueUnitsMapOfValuationExtension K L
            (residueUnitsConcreteEquiv K
              (integerUnitsToResidueUnits K u)) ^
          ((Nat.card 𝓀[K] - 1) / (n : ℕ)) := by
    change
      residueUnitsConcreteEquiv L
          (integerUnitsToResidueUnits L quotientO) =
        residueUnitsConcreteEquiv L
            (residueUnitsMapOfValuationExtension K L
              (integerUnitsToResidueUnits K u)) ^
          ((Nat.card 𝓀[K] - 1) / (n : ℕ))
    simpa only [quotientO, betaFrobeniusO, betaO, phi] using
      residue_arithmeticFrobenius_kummerRootQuotient
        K L n hn hmu u beta hbetaPow
  have htameReduction :
      localNthRootsReduction K n
          (localTamePowerResidueSymbol K n hn hmu u) =
        AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol
          𝓀[K] n
          (by
            rw [← Nat.card_eq_fintype_card]
            exact dvd_residueCard_sub_one_of_primitiveRoots K n hn hmu)
          (integerUnitsToResidueUnits K u) := by
    change
      localNthRootsReductionEquiv K n hn hmu
          (localTamePowerResidueSymbol K n hn hmu u) = _
    exact
      localNthRootsReductionEquiv_localTamePowerResidueSymbol
        K n hn hmu u
  have htameReductionValue :
      (localNthRootsReduction K n
          (localTamePowerResidueSymbol K n hn hmu u)).1 =
        residueUnitsConcreteEquiv K
            (integerUnitsToResidueUnits K u) ^
          ((Nat.card 𝓀[K] - 1) / (n : ℕ)) := by
    have hvalue := congrArg Subtype.val htameReduction
    calc
      (localNthRootsReduction K n
          (localTamePowerResidueSymbol K n hn hmu u)).1 =
          residueUnitsConcreteEquiv K
              (integerUnitsToResidueUnits K u) ^
            ((Fintype.card 𝓀[K] - 1) / (n : ℕ)) := by
        rw [← AlgebraicNumberTheory.PowerResidueSymbols.finiteFieldPowerResidueSymbol_apply]
        exact hvalue
      _ = residueUnitsConcreteEquiv K
            (integerUnitsToResidueUnits K u) ^
          ((Nat.card 𝓀[K] - 1) / (n : ℕ)) := by
        rw [Nat.card_eq_fintype_card]
  let tameRoot : nthRootsSubgroup L (n : ℕ) :=
    nthRootsSubgroupMap K L (n : ℕ)
      (localTamePowerResidueSymbol K n hn hmu u)
  have htameQuotientReduction :
      localNthRootsReduction L n tameRoot =
        localNthRootsReduction L n quotientRoot := by
    rw [show tameRoot =
      nthRootsSubgroupMap K L (n : ℕ)
        (localTamePowerResidueSymbol K n hn hmu u) from rfl]
    rw [localNthRootsReduction_nthRootsSubgroupMap]
    apply Subtype.ext
    change
      residueUnitsMapOfValuationExtension K L
          (localNthRootsReduction K n
            (localTamePowerResidueSymbol K n hn hmu u)).1 =
        integerUnitsToResidueUnits L
          (nthRootIntegerUnit L n quotientRoot)
    rw [hquotientIntegerUnit, htameReductionValue, map_pow]
    simpa only [residueUnitsConcreteEquiv_apply] using
      hquotientResidue.symm
  have hroot : tameRoot = quotientRoot :=
    localNthRootsReduction_injective L n hnL htameQuotientReduction
  simpa only [tameRoot, quotientRoot, phi] using
    congrArg Subtype.val hroot

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- If `n` is a valuation-ring unit, then its image in the local field is
nonzero.  This supplies the characteristic hypothesis required by the chosen
simple Kummer extension without adding a redundant assumption to the tame
formula. -/
theorem natCast_ne_zero_of_valuation_eq_one
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1) :
    ((n : ℕ) : K) ≠ 0 := by
  intro hn0
  have hzero :
      ValuativeRel.valuation K (0 : K) = 1 := by
    simpa only [hn0] using hn
  exact zero_ne_one ((ValuativeRel.valuation K).map_zero.symm.trans hzero)

/-- For a valuation-ring unit `u`, the Hilbert symbol with the chosen inverse
prime element in the first slot is the tame residue symbol of `u`.  The proof
constructs the unramified certificate for the chosen simple Kummer extension
from its unit radical and then uses the arithmetic-Frobenius normalization of
the local Artin map. -/
theorem
    localHilbertSymbol_inverseIntegerRingUniformizerFieldUnit_integerUnit_eq_tame
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u : 𝒪[K]ˣ) :
    localHilbertSymbol K n
        (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
        (inverseIntegerRingUniformizerFieldUnit K)
        (integerUnitsToFieldUnits K u) =
      localTamePowerResidueSymbol K n hn hmu u := by
  let hnK : ((n : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_valuation_eq_one K n hn
  let b : Kˣ := integerUnitsToFieldUnits K u
  let E := chosenSimpleKummerExtension K n hnK b
  let beta : Eˣ := chosenSimpleKummerRootUnit K n hnK b
  let : FiniteDimensional K E :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K E :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : NontriviallyNormedField E :=
    finiteExtensionSpectralNormedField K E
  let : ValuativeRel E :=
    finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : Algebra 𝒪[K] E := Algebra.ofSubsemiring 𝒪[K]
  let : IsIntegralClosure 𝒪[E] 𝒪[K] E :=
    localCompleteDVF_integerRing_isIntegralClosure K E
  let : Module.Finite 𝒪[K] 𝒪[E] :=
    localCompleteDVF_integerRing_moduleFinite K E
  have hbetaPowUnits :
      beta ^ (n : ℕ) = Units.map (algebraMap K E).toMonoidHom b := by
    simpa only [E, beta] using
      chosenSimpleKummerRootUnit_pow K n hnK b
  have hbetaPow :
      (beta : E) ^ (n : ℕ) = algebraMap K E (b : K) := by
    exact congrArg Units.val hbetaPowUnits
  have hbVal : ValuativeRel.valuation K (b : K) = 1 := by
    apply valuation_eq_one_of_valuationMap_eq_zero K
    rw [valuationMap_apply]
    simpa only [b] using v_integerUnitsToFieldUnits K u
  have hbetaVal : ValuativeRel.valuation E (beta : E) = 1 := by
    apply valuation_eq_one_of_valuationMap_eq_zero E
    exact
      valuationMap_eq_zero_of_pow_eq_map_integerUnit
        K E n u beta (by simpa only [b] using hbetaPowUnits)
  have hgenIntermediate :
      IntermediateField.adjoin K {(beta : E)} = ⊤ := by
    simpa only [E, beta] using
      chosenSimpleKummerExtension_adjoin_root_eq_top K n hnK b
  have hgen : Algebra.adjoin K {(beta : E)} = ⊤ := by
    apply
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (beta : E))).mp
    exact hgenIntermediate
  let : IsUnramifiedValuedExtension K E :=
    isUnramifiedValuedExtension_of_unit_kummer_generator
      n (b : K) (beta : E) hbVal hn hbetaVal hbetaPow hgen
  let piInv : Kˣ := inverseIntegerRingUniformizerFieldUnit K
  have hArtin :
      chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b piInv =
        arithmeticFrobeniusOfUnramifiedValuation K E := by
    change abelianLocalArtinMonoidHom K E piInv = _
    rw [abelianLocalArtinMonoidHom_eq_frobenius_zpow,
      valuationMap_apply, v_inverseIntegerRingUniformizerFieldUnit, zpow_one]
  have hHilbertVal := congrArg Subtype.val
    (localHilbertSymbol_map_eq_rootQuotient K n hnK hmu piInv b)
  have hTameVal :=
    nthRootsSubgroupMap_localTamePowerResidueSymbol_eq_arithmeticFrobenius_rootQuotient
      K E n hn hmu u beta (by simpa only [b] using hbetaPowUnits)
  change localHilbertSymbol K n hnK hmu piInv b =
    localTamePowerResidueSymbol K n hn hmu u
  apply nthRootsSubgroupMap_injective K E (n : ℕ)
  apply Subtype.ext
  calc
    (nthRootsSubgroupMap K E (n : ℕ)
        (localHilbertSymbol K n hnK hmu piInv b)).1 =
        rootQuotient (K := K) (L := E) beta
          (chosenSimpleKummerNormResidueAutomorphism
            K n hnK hmu b piInv) := by
      simpa only [E, beta] using hHilbertVal
    _ = rootQuotient (K := K) (L := E) beta
          (arithmeticFrobeniusOfUnramifiedValuation K E) := by
      rw [hArtin]
    _ = (nthRootsSubgroupMap K E (n : ℕ)
        (localTamePowerResidueSymbol K n hn hmu u)).1 := hTameVal.symm

/-- Tame local Hilbert-symbol formula in the unit-first convention.  It is the
skew-symmetric form of the preceding arithmetic-Frobenius calculation. -/
theorem
    localHilbertSymbol_integerUnit_inverseIntegerRingUniformizerFieldUnit_eq_tame_inv
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u : 𝒪[K]ˣ) :
    localHilbertSymbol K n
        (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
        (integerUnitsToFieldUnits K u)
        (inverseIntegerRingUniformizerFieldUnit K) =
      (localTamePowerResidueSymbol K n hn hmu u)⁻¹ := by
  calc
    localHilbertSymbol K n
        (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
        (integerUnitsToFieldUnits K u)
        (inverseIntegerRingUniformizerFieldUnit K) =
        (localHilbertSymbol K n
          (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
          (inverseIntegerRingUniformizerFieldUnit K)
          (integerUnitsToFieldUnits K u))⁻¹ :=
      localHilbertSymbol_skew K n
        (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
        (integerUnitsToFieldUnits K u)
        (inverseIntegerRingUniformizerFieldUnit K)
    _ = (localTamePowerResidueSymbol K n hn hmu u)⁻¹ :=
      congrArg Inv.inv
        (localHilbertSymbol_inverseIntegerRingUniformizerFieldUnit_integerUnit_eq_tame
          K n hn hmu u)

/-- The local Hilbert symbol is compatible with arbitrary integral powers in
its second argument. -/
theorem localHilbertSymbol_zpow_right
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (a b : Kˣ) (m : ℤ) :
    localHilbertSymbol K n hnK hmu a (b ^ m) =
      localHilbertSymbol K n hnK hmu a b ^ m := by
  calc
    localHilbertSymbol K n hnK hmu a (b ^ m) =
        maximalLocalKummerPairingRightHom K n hnK hmu a (b ^ m) := by
      simpa only [localHilbertSymbolHom_apply] using
        (maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom
          K n hnK hmu a (b ^ m)).symm
    _ = maximalLocalKummerPairingRightHom K n hnK hmu a b ^ m := by
      rw [map_zpow]
    _ = localHilbertSymbol K n hnK hmu a b ^ m := by
      rw [maximalLocalKummerPairingRightHom_eq_localHilbertSymbolHom,
        localHilbertSymbolHom_apply]

/-- In the tame case, the local Hilbert symbol of two valuation-ring units is
trivial.  The chosen simple Kummer extension generated by the second unit is
unramified, so the first unit has trivial local Artin symbol. -/
theorem localHilbertSymbol_integerUnit_integerUnit_eq_one
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u v : 𝒪[K]ˣ) :
    localHilbertSymbol K n
        (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
        (integerUnitsToFieldUnits K u)
        (integerUnitsToFieldUnits K v) = 1 := by
  let hnK : ((n : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_valuation_eq_one K n hn
  let a : Kˣ := integerUnitsToFieldUnits K u
  let b : Kˣ := integerUnitsToFieldUnits K v
  let E := chosenSimpleKummerExtension K n hnK b
  let beta : Eˣ := chosenSimpleKummerRootUnit K n hnK b
  let : FiniteDimensional K E :=
    chosenSimpleKummerExtension_finiteDimensional K n hnK b
  let : IsAbelianGalois K E :=
    chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu b
  let : NontriviallyNormedField E :=
    finiteExtensionSpectralNormedField K E
  let : ValuativeRel E :=
    finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E :=
    finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Valuation.HasExtension
      (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : Algebra 𝒪[K] E := Algebra.ofSubsemiring 𝒪[K]
  let : IsIntegralClosure 𝒪[E] 𝒪[K] E :=
    localCompleteDVF_integerRing_isIntegralClosure K E
  let : Module.Finite 𝒪[K] 𝒪[E] :=
    localCompleteDVF_integerRing_moduleFinite K E
  have hbetaPowUnits :
      beta ^ (n : ℕ) = Units.map (algebraMap K E).toMonoidHom b := by
    simpa only [E, beta] using
      chosenSimpleKummerRootUnit_pow K n hnK b
  have hbetaPow :
      (beta : E) ^ (n : ℕ) = algebraMap K E (b : K) := by
    exact congrArg Units.val hbetaPowUnits
  have hbVal : ValuativeRel.valuation K (b : K) = 1 := by
    apply valuation_eq_one_of_valuationMap_eq_zero K
    rw [valuationMap_apply]
    simpa only [b] using v_integerUnitsToFieldUnits K v
  have hbetaVal : ValuativeRel.valuation E (beta : E) = 1 := by
    apply valuation_eq_one_of_valuationMap_eq_zero E
    exact
      valuationMap_eq_zero_of_pow_eq_map_integerUnit
        K E n v beta (by simpa only [b] using hbetaPowUnits)
  have hgenIntermediate :
      IntermediateField.adjoin K {(beta : E)} = ⊤ := by
    simpa only [E, beta] using
      chosenSimpleKummerExtension_adjoin_root_eq_top K n hnK b
  have hgen : Algebra.adjoin K {(beta : E)} = ⊤ := by
    apply
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic (beta : E))).mp
    exact hgenIntermediate
  let : IsUnramifiedValuedExtension K E :=
    isUnramifiedValuedExtension_of_unit_kummer_generator
      n (b : K) (beta : E) hbVal hn hbetaVal hbetaPow hgen
  have haVal : valuationMap K (Additive.ofMul a) = 0 := by
    rw [valuationMap_apply]
    simpa only [a] using v_integerUnitsToFieldUnits K u
  have hArtin :
      chosenSimpleKummerNormResidueAutomorphism K n hnK hmu b a = 1 := by
    change abelianLocalArtinMonoidHom K E a = 1
    rw [abelianLocalArtinMonoidHom_eq_frobenius_zpow, haVal, zpow_zero]
  have hHilbertVal := congrArg Subtype.val
    (localHilbertSymbol_map_eq_rootQuotient K n hnK hmu a b)
  change localHilbertSymbol K n hnK hmu a b = 1
  apply nthRootsSubgroupMap_injective K E (n : ℕ)
  apply Subtype.ext
  calc
    (nthRootsSubgroupMap K E (n : ℕ)
        (localHilbertSymbol K n hnK hmu a b)).1 =
        rootQuotient (K := K) (L := E) beta
          (chosenSimpleKummerNormResidueAutomorphism
            K n hnK hmu b a) := by
      simpa only [E, beta] using hHilbertVal
    _ = rootQuotient (K := K) (L := E) beta 1 := by
      rw [hArtin]
    _ = 1 := rootQuotient_one beta
    _ = (nthRootsSubgroupMap K E (n : ℕ)
        (1 : nthRootsSubgroup K (n : ℕ))).1 := by simp

/-- General tame local Hilbert-symbol formula with a valuation-ring unit in
the first slot.  Decomposing the second argument into its unit factor and the
chosen valuation-one prime power reduces the calculation to the unit-unit
vanishing and the inverse-prime special case above. -/
theorem localHilbertSymbol_tame_formula
    (n : ℕ+)
    (hn : ValuativeRel.valuation K ((n : ℕ) : K) = 1)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (u : 𝒪[K]ˣ) (x : Kˣ) :
    localHilbertSymbol K n
        (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
        (integerUnitsToFieldUnits K u) x =
      localTamePowerResidueSymbol K n hn hmu u ^
        (-valuationMap K (Additive.ofMul x)) := by
  let piInv : Kˣ := inverseIntegerRingUniformizerFieldUnit K
  have hpiInv : valuationMap K (Additive.ofMul piInv) = 1 := by
    simpa only [piInv, valuationMap_apply] using
      v_inverseIntegerRingUniformizerFieldUnit K
  let xUnit : 𝒪[K]ˣ := uniformizerUnitFactor K piInv hpiInv x
  have hxDecomp :
      integerUnitsToFieldUnits K xUnit *
          piInv ^ valuationMap K (Additive.ofMul x) = x := by
    simpa only [xUnit] using
      uniformizerUnitFactor_mul_uniformizer_zpow K piInv hpiInv x
  calc
    localHilbertSymbol K n
        (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
        (integerUnitsToFieldUnits K u) x =
        localHilbertSymbol K n
          (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
          (integerUnitsToFieldUnits K u)
          (integerUnitsToFieldUnits K xUnit *
            piInv ^ valuationMap K (Additive.ofMul x)) := by
      rw [hxDecomp]
    _ = localHilbertSymbol K n
          (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
          (integerUnitsToFieldUnits K u)
          (integerUnitsToFieldUnits K xUnit) *
        localHilbertSymbol K n
          (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
          (integerUnitsToFieldUnits K u)
          (piInv ^ valuationMap K (Additive.ofMul x)) := by
      rw [localHilbertSymbol_mul_right]
    _ = 1 *
        localHilbertSymbol K n
          (natCast_ne_zero_of_valuation_eq_one K n hn) hmu
          (integerUnitsToFieldUnits K u) piInv ^
            valuationMap K (Additive.ofMul x) := by
      rw [localHilbertSymbol_integerUnit_integerUnit_eq_one
          K n hn hmu u xUnit,
        localHilbertSymbol_zpow_right K n
          (natCast_ne_zero_of_valuation_eq_one K n hn) hmu]
    _ = (localTamePowerResidueSymbol K n hn hmu u)⁻¹ ^
          valuationMap K (Additive.ofMul x) := by
      rw [one_mul]
      simpa only [piInv] using congrArg
        (fun z : nthRootsSubgroup K (n : ℕ) =>
          z ^ valuationMap K (Additive.ofMul x))
        (localHilbertSymbol_integerUnit_inverseIntegerRingUniformizerFieldUnit_eq_tame_inv
          K n hn hmu u)
    _ = localTamePowerResidueSymbol K n hn hmu u ^
          (-valuationMap K (Additive.ofMul x)) := by
      exact inv_zpow' _ _

end Kummer
end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.All
section



























































/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
























































set_option autoImplicit false

/-!
# Finite local reciprocity

Exhaustive aggregate for the finite-level reciprocity equivalence, the continuous local Artin map,
its norm kernel and surjectivity, and the local class-formation construction beneath them.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.All
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Finite local reciprocity

Public focused entry point for finite local reciprocity, local conductors, the
local Artin map, and the unconditional finite local existence order
isomorphism.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.KummerNormPowerClassDegree
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Chosen Kummer radical: norm index and power-class degree

Implementation-level comparisons for the chosen simple Kummer extension. The
reader-facing Hilbert-symbol theorems state these results without exposing this
particular choice of a radical in their types.
-/

noncomputable section

namespace ClassFieldTheory.LocalClassFieldTheory.Kummer

/-- The unit-norm image of a possibly reducible Kummer algebra has index
equal to the degree of the chosen simple radical field, not necessarily `n`. -/
theorem kummerAlgebraNormSubgroup_index_eq_chosenRadicalDegree
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    (kummerAlgebraNormSubgroup K n a).index =
      Module.finrank K (KummerTheory.chosenSimpleKummerExtension K n hnK a) := by
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let : FiniteDimensional K E :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional K n hnK a
  let : IsAbelianGalois K E :=
    KummerTheory.chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu a
  have hnorm : kummerAlgebraNormSubgroup K n a = fieldNormSubgroup K E := by
    apply Subgroup.ext
    intro b
    change
      (∃ y : (KummerAlgebra K n a)ˣ,
        Units.map (Algebra.norm K) y = b) ↔
      (∃ z : Eˣ, Units.map (Algebra.norm K) z = b)
    have hcomparison :=
      LocalClassFieldTheory.Kummer.adjoinRoot_norm_iff_chosenSimpleKummerNorm
        K n hnK hmu a b
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz⟩ := hcomparison.mp ⟨y, congrArg Units.val hy⟩
      refine ⟨z, ?_⟩
      apply Units.ext
      exact hz
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy⟩ := hcomparison.mpr ⟨z, congrArg Units.val hz⟩
      refine ⟨y, ?_⟩
      apply Units.ext
      exact hy
  change (kummerAlgebraNormSubgroup K n a).index = Module.finrank K E
  rw [hnorm]
  exact LocalCFT.fieldNormSubgroup_index_eq_finrank K E

private theorem chosenRoot_pow_mem_base_iff_powerClass_pow_eq_one
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) (m : ℕ) :
    let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
    let β := KummerTheory.chosenSimpleKummerRootUnit K n hnK a
    ((β ^ m : Eˣ) : E) ∈ Set.range (algebraMap K E) ↔
      (powerClass K n a) ^ m = 1 := by
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let β : Eˣ := KummerTheory.chosenSimpleKummerRootUnit K n hnK a
  let ι : Kˣ →* Eˣ := Units.map (algebraMap K E).toMonoidHom
  have hβ : β ^ (n : ℕ) = ι a :=
    KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK a
  have hι : Function.Injective ι :=
    Units.map_injective (algebraMap K E).injective
  constructor
  · rintro ⟨b, hb⟩
    have hbne : b ≠ 0 := by
      intro hz
      have hzero : ((β ^ m : Eˣ) : E) = 0 := by
        simpa only [hz, map_zero] using hb.symm
      exact (β ^ m).ne_zero hzero
    let bu : Kˣ := Units.mk0 b hbne
    have hβm : β ^ m = ι bu := by
      apply Units.ext
      exact hb.symm
    have ha : a ^ m = bu ^ (n : ℕ) := by
      apply hι
      calc
        ι (a ^ m) = (ι a) ^ m := map_pow ι a m
        _ = (β ^ (n : ℕ)) ^ m := by rw [hβ]
        _ = (β ^ m) ^ (n : ℕ) := pow_right_comm β (n : ℕ) m
        _ = (ι bu) ^ (n : ℕ) := by rw [hβm]
        _ = ι (bu ^ (n : ℕ)) := (map_pow ι bu (n : ℕ)).symm
    rw [← map_pow (powerClass K n) a m]
    exact (QuotientGroup.eq_one_iff (a ^ m)).2 ⟨bu, ha.symm⟩
  · intro hclass
    have ha : a ^ m ∈ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range :=
      (QuotientGroup.eq_one_iff (a ^ m)).1
        ((map_pow (powerClass K n) a m).symm.trans hclass)
    obtain ⟨bu, hbu⟩ := ha
    have hbu' : bu ^ (n : ℕ) = a ^ m := hbu
    let u : Eˣ := β ^ m / ι bu
    have hu : u ^ (n : ℕ) = 1 := by
      have hnum : (β ^ m) ^ (n : ℕ) = ι (a ^ m) := by
        calc
          (β ^ m) ^ (n : ℕ) = (β ^ (n : ℕ)) ^ m := pow_right_comm β m (n : ℕ)
          _ = (ι a) ^ m := by rw [hβ]
          _ = ι (a ^ m) := (map_pow ι a m).symm
      have hden : (ι bu) ^ (n : ℕ) = ι (a ^ m) := by
        rw [← map_pow, hbu']
      change (β ^ m / ι bu) ^ (n : ℕ) = 1
      rw [div_pow, hnum, hden, div_self']
    obtain ⟨ζ, hζ⟩ :=
      KummerTheory.nthRootsOfUnityInBase_of_primitiveRoots
        (K := K) (L := E) n hmu u hu
    refine ⟨(ζ * bu : Kˣ), ?_⟩
    have hβm : β ^ m = ι (ζ * bu) := by
      calc
        β ^ m = u * ι bu := by
          dsimp only [u]
          exact (div_mul_cancel (β ^ m) (ι bu)).symm
        _ = ι ζ * ι bu := by rw [hζ]
        _ = ι (ζ * bu) := (map_mul ι ζ bu).symm
    exact (congrArg Units.val hβm).symm

/-- A chosen simple Kummer extension has degree equal to the order of its
defining power class. This includes the reducible case `a = 1`. -/
theorem chosenSimpleKummerExtension_finrank_eq_powerClassOrder
    (K : Type) [Field K] (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    Module.finrank K (KummerTheory.chosenSimpleKummerExtension K n hnK a) =
      orderOf (powerClass K n a) := by
  let E := KummerTheory.chosenSimpleKummerExtension K n hnK a
  let β : Eˣ := KummerTheory.chosenSimpleKummerRootUnit K n hnK a
  let ι : Kˣ →* Eˣ := Units.map (algebraMap K E).toMonoidHom
  let : FiniteDimensional K E :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional K n hnK a
  let : IsAbelianGalois K E :=
    KummerTheory.chosenSimpleKummerExtension_isAbelianGalois K n hnK hmu a
  have hβ : β ^ (n : ℕ) = ι a :=
    KummerTheory.chosenSimpleKummerRootUnit_pow K n hnK a
  have hβint : IsIntegral K (β : E) := by
    apply IsIntegral.of_pow n.pos
    have h := congrArg Units.val hβ
    have hpow : (β : E) ^ (n : ℕ) = (ι a : E) := by
      simpa only [Units.val_pow_eq_pow_val] using h
    rw [hpow]
    change IsIntegral K (algebraMap K E (a : K))
    exact isIntegral_algebraMap
  have htop : IntermediateField.adjoin K {(β : E)} = ⊤ :=
    KummerTheory.chosenSimpleKummerExtension_adjoin_root_eq_top K n hnK a
  have hdegree : Module.finrank K E = (minpoly K (β : E)).natDegree := by
    calc
      Module.finrank K E =
          Module.finrank K (IntermediateField.adjoin K {(β : E)}) := by
            rw [htop]
            exact (IntermediateField.finrank_top').symm
      _ = (minpoly K (β : E)).natDegree :=
        IntermediateField.adjoin.finrank hβint
  let d := orderOf (powerClass K n a)
  let e := Module.finrank K E
  have hclass_n : (powerClass K n a) ^ (n : ℕ) = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (a ^ (n : ℕ))).2 ⟨a, rfl⟩
  have hdpos : 0 < d :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨(n : ℕ), n.pos, hclass_n⟩).orderOf_pos
  have hβd : ((β ^ d : Eˣ) : E) ∈ Set.range (algebraMap K E) :=
    (chosenRoot_pow_mem_base_iff_powerClass_pow_eq_one K n hnK hmu a d).2
      (pow_orderOf_eq_one (powerClass K n a))
  obtain ⟨c, hc⟩ := hβd
  have hpolyroot : Polynomial.aeval (β : E)
      (Polynomial.X ^ d - Polynomial.C c) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr hc.symm
  have hdegree_le : e ≤ d := by
    rw [show e = (minpoly K (β : E)).natDegree from hdegree]
    calc
      (minpoly K (β : E)).natDegree ≤
          (Polynomial.X ^ d - Polynomial.C c).natDegree :=
        Polynomial.natDegree_le_of_dvd
          (minpoly.dvd K (β : E) hpolyroot)
          (Polynomial.X_pow_sub_C_ne_zero hdpos c)
      _ = d := Polynomial.natDegree_X_pow_sub_C (n := d) c
  let χ := KummerTheory.chosenSimpleKummerRootCharacter K n hnK hmu a
  have hcard : Nat.card Gal(E/K) = e :=
    IsGalois.card_aut_eq_finrank K E
  have hquot_pow (σ : Gal(E/K)) :
      KummerTheory.rootQuotient (K := K) (L := E) β σ ^ e = 1 := by
    have hσ : σ ^ e = 1 := by
      rw [← hcard]
      exact pow_card_eq_one'
    have hχ : (χ σ) ^ e = 1 := by
      rw [← map_pow, hσ, map_one]
    have hval := congrArg Subtype.val hχ
    rw [KummerTheory.chosenSimpleKummerRootCharacter_apply] at hval
    exact hval
  have hβe_fixed (σ : Gal(E/K)) :
      Units.map σ.toMonoidHom (β ^ e) = β ^ e := by
    have hσβ : Units.map σ.toMonoidHom β =
        KummerTheory.rootQuotient (K := K) (L := E) β σ * β := by
      simp only [KummerTheory.rootQuotient]
      rw [div_mul_cancel]
      simp only [AlgEquiv.smul_units_def]
      apply Units.ext
      rfl
    calc
      Units.map σ.toMonoidHom (β ^ e) = (Units.map σ.toMonoidHom β) ^ e :=
        map_pow (Units.map σ.toMonoidHom) β e
      _ = (KummerTheory.rootQuotient (K := K) (L := E) β σ * β) ^ e := by
        rw [hσβ]
      _ = (KummerTheory.rootQuotient (K := K) (L := E) β σ) ^ e * β ^ e :=
        mul_pow _ _ _
      _ = β ^ e := by rw [hquot_pow σ, one_mul]
  have hβe : ((β ^ e : Eˣ) : E) ∈ Set.range (algebraMap K E) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed
      (((β ^ e : Eˣ) : E))).2
    intro σ
    have hval := congrArg Units.val (hβe_fixed σ)
    change σ (((β ^ e : Eˣ) : E)) = ((β ^ e : Eˣ) : E) at hval
    exact hval
  have hclass_e : (powerClass K n a) ^ e = 1 :=
    (chosenRoot_pow_mem_base_iff_powerClass_pow_eq_one K n hnK hmu a e).1 hβe
  have hdvd : d ∣ e := orderOf_dvd_of_pow_eq_one hclass_e
  have hdegree_ge : d ≤ e := Nat.le_of_dvd Module.finrank_pos hdvd
  exact Nat.le_antisymm hdegree_le hdegree_ge

end ClassFieldTheory.LocalClassFieldTheory.Kummer

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Kummer.All
section

















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/














set_option autoImplicit false

/-!
# Local Kummer reciprocity

Aggregate for the local Hilbert symbol, its laws, and the maximal local Kummer
pairing, including the tame power-residue formula.
-/

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Local class field theory

This is the canonical root of the complete local class field theory library.
It reaches every supported implementation layer. Clients that need a smaller
dependency closure should import the semantic owner aggregate for the result
they use:

- `LocalClassFieldTheory.Finite.LocalReciprocity` for finite reciprocity;
- `LocalClassFieldTheory.Finite.Existence` for finite existence;
- `LocalClassFieldTheory.Infinite` for absolute and profinite reciprocity;
- `LocalClassFieldTheory.Kummer` for the local Kummer pairing;
- `LocalClassFieldTheory.LubinTateApplication` for Lubin--Tate applications.

The principal declarations live in the `LocalClassFieldTheory` namespace.
The abstract class-formation layer uses the `ClassFormation` namespace.

## Headline API

The finite reciprocity isomorphism and continuous Artin map:
- `LocalClassFieldTheory.localReciprocityEquiv`
- `LocalClassFieldTheory.localArtinMap`
- `LocalClassFieldTheory.localArtinMap_surjective`
- `LocalClassFieldTheory.localArtinMap_ker`

Finite local existence:
- `LocalClassFieldTheory.finiteAbelianNormSubgroupOrderIso`

Absolute and profinite reciprocity:
- `LocalClassFieldTheory.absoluteLocalArtinMap`
- `LocalClassFieldTheory.profiniteLocalReciprocity`
-/

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraNormIndex
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Norm index of a Kummer algebra

The degree of `K[X] / (X^n - a)` is always `n`, but its norm image can
have smaller index.  Over a nonarchimedean local field containing the
`n`-th roots of unity, the index is instead the degree of the simple
field generated by an `n`-th root of `a`.
-/

noncomputable section

namespace ClassFieldTheory

/-- The unit-norm image of a possibly reducible Kummer algebra has index
equal to the degree of a simple radical field, not necessarily `n`. -/
theorem kummerAlgebraNormSubgroup_index_eq_radicalDegree
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) (a : Kˣ) :
    ∃ β : SeparableClosure K,
      β ^ (n : ℕ) = algebraMap K (SeparableClosure K) (a : K) ∧
      (kummerAlgebraNormSubgroup K n a).index =
        Module.finrank K (IntermediateField.adjoin K {β}) := by
  exact ⟨KummerTheory.chosenSimpleKummerRoot K n hnK a,
    KummerTheory.chosenSimpleKummerRoot_pow K n hnK a,
    LocalClassFieldTheory.Kummer.kummerAlgebraNormSubgroup_index_eq_chosenRadicalDegree
      K n hnK hmu a⟩

end ClassFieldTheory

end

end
