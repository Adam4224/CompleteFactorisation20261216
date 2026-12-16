-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0015
public import DZ436.P0021
public import DZ436.P0017
public import Mathlib.RingTheory.Norm.Transitivity
public import DZ436.P0022
public import DZ436.P0019
public import ValuedFieldTheory.Valuation.AbsoluteValue.Nonarchimedean
public import Mathlib.Analysis.Normed.Algebra.GelfandMazur
public import Mathlib.NumberTheory.Ostrowski

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormula
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# the finite norm-formula theorem

Algebraic facts about the finite norm formula used in the explicit proof of
The algebraic-extension norm formula, together with restriction of a valued field tower to an
intermediate field.
-/

noncomputable section

universe u v w x y z

namespace AlgebraicNumberTheory
namespace Valuations

private theorem normFormula_real_natPow_rpow_inv_mul_cancel
    {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (a ^ n) ^ (1 / ((m * n : ℕ) : ℝ)) = a ^ (1 / (m : ℝ)) := by
  by_cases ha0 : a = 0
  · have hmn_ne : ((m * n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)
    have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hm
    rw [ha0, zero_pow (Nat.ne_of_gt hn),
      Real.zero_rpow (one_div_ne_zero hmn_ne),
      Real.zero_rpow (one_div_ne_zero hm_ne)]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h => ha0 h.symm)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
    have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hm
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    congr 1
    field_simp [hm_ne, hn_ne]
    norm_num [Nat.cast_mul, mul_comm]

/-- the finite norm-formula theorem, finite absolute-value norm-formula algebraic source: the
candidate `|N_{L/K}(x)|^(1/[L:K])` reduces to the same constant-term
formula as the spectral construction in the complete case.

This is purely algebraic and does not use Henselianity.  The remaining
the finite norm-formula theorem work is to identify the unique Henselian extension with this
candidate absolute value. -/
theorem normFormula_finiteExtensionNormFormulaValue_eq_minpoly_coeff_zero_rpow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    finiteExtensionNormFormulaValue v x =
      v ((minpoly K x).coeff 0) ^
        (1 / ((minpoly K x).natDegree : ℝ)) := by
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional hxint
  let : FiniteDimensional (IntermediateField.adjoin K ({x} : Set L)) L :=
    FiniteDimensional.right K (IntermediateField.adjoin K ({x} : Set L)) L
  have hd_pos : 0 < (minpoly K x).natDegree :=
    minpoly.natDegree_pos hxint
  have hr_pos :
      0 < Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L :=
    Module.finrank_pos
      (R := IntermediateField.adjoin K ({x} : Set L)) (M := L)
  have hnorm :
      v (Algebra.norm K x) =
        v ((minpoly K x).coeff 0) ^
          Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L := by
    rw [Algebra.norm_eq_norm_adjoin K x, map_pow]
    have hgen :
        Algebra.norm K (IntermediateField.AdjoinSimple.gen K x) =
          (-1 : K) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0 := by
      simpa [IntermediateField.adjoin.powerBasis_gen,
        IntermediateField.minpoly_gen, IntermediateField.adjoin.powerBasis_dim]
        using
          (Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
            (IntermediateField.adjoin.powerBasis hxint))
    rw [hgen, v.map_mul, v.map_pow, AbsoluteValue.map_neg]
    simp
  rw [finiteExtensionNormFormulaValue, hnorm]
  rw [← Module.finrank_mul_finrank K
      (IntermediateField.adjoin K ({x} : Set L)) L,
    IntermediateField.adjoin.finrank hxint]
  exact normFormula_real_natPow_rpow_inv_mul_cancel
    (v.nonneg ((minpoly K x).coeff 0)) hd_pos hr_pos

/-- the finite norm-formula theorem, finite absolute-value norm-formula base-extension source:
the candidate `|N_{L/K}(x)|^(1/[L:K])` restricts to the original
absolute value on the base field.

This verifies the extension part of the finite root-form formula without
using completeness or Henselianity. -/
theorem normFormula_finiteExtensionNormFormulaValue_algebraMap
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (a : K) :
    finiteExtensionNormFormulaValue v (algebraMap K L a) = v a := by
  have hn : 0 < Module.finrank K L :=
    Module.finrank_pos (R := K) (M := L)
  rw [finiteExtensionNormFormulaValue, Algebra.norm_algebraMap, v.map_pow]
  simpa using
    (normFormula_real_natPow_rpow_inv_mul_cancel
      (a := v a) (m := 1) (n := Module.finrank K L)
      (v.nonneg a) (by norm_num) hn)

/-- the finite norm-formula theorem, finite absolute-value norm-formula source: raising the
candidate `|N_{L/K}(x)|^(1/[L:K])` to `[L : K]` recovers
`|N_{L/K}(x)|`. -/
theorem normFormula_finiteExtensionNormFormulaValue_pow_finrank_eq_norm
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    finiteExtensionNormFormulaValue v x ^ Module.finrank K L =
      v (Algebra.norm K x) := by
  have hn : Module.finrank K L ≠ 0 :=
    Nat.ne_of_gt (Module.finrank_pos (R := K) (M := L))
  simpa [finiteExtensionNormFormulaValue, one_div] using
    (Real.rpow_inv_natCast_pow (v.nonneg (Algebra.norm K x)) hn)

/-- the finite norm-formula theorem, finite absolute-value norm-formula zero source:
the norm-formula candidate vanishes exactly at zero. -/
theorem normFormula_finiteExtensionNormFormulaValue_eq_zero_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    finiteExtensionNormFormulaValue v x = 0 ↔ x = 0 := by
  have hn : (1 / (Module.finrank K L : ℝ)) ≠ 0 := by
    exact ne_of_gt (one_div_pos.mpr (by
      exact_mod_cast (Module.finrank_pos (R := K) (M := L))))
  have hpow :
      v (Algebra.norm K x) ^ (1 / (Module.finrank K L : ℝ)) = 0 ↔
        v (Algebra.norm K x) = 0 :=
    Real.rpow_eq_zero (v.nonneg (Algebra.norm K x)) hn
  have hnorm : v (Algebra.norm K x) = 0 ↔ x = 0 := by
    rw [v.eq_zero]
    exact Algebra.norm_eq_zero_iff
  simpa [finiteExtensionNormFormulaValue] using hpow.trans hnorm

/-- the finite norm-formula theorem, finite absolute-value norm-formula multiplicative source:
the norm-formula candidate is multiplicative. -/
theorem normFormula_finiteExtensionNormFormulaValue_mul
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x y : L) :
    finiteExtensionNormFormulaValue v (x * y) =
      finiteExtensionNormFormulaValue v x *
        finiteExtensionNormFormulaValue v y := by
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue,
    finiteExtensionNormFormulaValue,
    show Algebra.norm K (x * y) = Algebra.norm K x * Algebra.norm K y from
      map_mul (Algebra.norm K) x y,
    v.map_mul]
  exact Real.mul_rpow
    (v.nonneg (Algebra.norm K x)) (v.nonneg (Algebra.norm K y))

/-- the finite norm-formula theorem, finite absolute-value norm-formula inverse source:
the norm-formula candidate sends inverses to inverses. -/
theorem normFormula_finiteExtensionNormFormulaValue_inv
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    finiteExtensionNormFormulaValue v x⁻¹ =
      (finiteExtensionNormFormulaValue v x)⁻¹ := by
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue,
    show Algebra.norm K x⁻¹ = (Algebra.norm K x)⁻¹ from
      Algebra.norm_inv (K := K) x,
    map_inv₀ v (Algebra.norm K x)]
  exact Real.inv_rpow (v.nonneg (Algebra.norm K x))
    (1 / (Module.finrank K L : ℝ))

/-- the finite norm-formula theorem, finite absolute-value norm-formula division source:
the norm-formula candidate is compatible with division. -/
theorem normFormula_finiteExtensionNormFormulaValue_div
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x y : L) :
    finiteExtensionNormFormulaValue v (x / y) =
      finiteExtensionNormFormulaValue v x /
        finiteExtensionNormFormulaValue v y := by
  rw [div_eq_mul_inv, normFormula_finiteExtensionNormFormulaValue_mul,
    normFormula_finiteExtensionNormFormulaValue_inv, div_eq_mul_inv]

/-- the finite norm-formula theorem, finite absolute-value norm-formula closed-unit/minpoly
source: the candidate is at most one exactly when the constant
coefficient of the minimal polynomial has base absolute value at most one. -/
theorem normFormula_finiteExtensionNormFormulaValue_le_one_iff_minpoly_coeff_zero_le_one
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    finiteExtensionNormFormulaValue v x ≤ 1 ↔
      v ((minpoly K x).coeff 0) ≤ 1 := by
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hd : 0 < (1 / ((minpoly K x).natDegree : ℝ)) := by
    exact one_div_pos.mpr (by
      exact_mod_cast (minpoly.natDegree_pos hxint))
  rw [normFormula_finiteExtensionNormFormulaValue_eq_minpoly_coeff_zero_rpow]
  simpa using
    (Real.rpow_le_rpow_iff
      (v.nonneg ((minpoly K x).coeff 0)) zero_le_one hd)

/-- the finite norm-formula theorem, finite norm-formula/integrality source in the reverse
direction: integrality over the base closed-unit valuation ring forces the
finite norm-formula candidate to be at most one. -/
theorem normFormula_finiteExtensionNormFormulaValue_le_one_of_isIntegral
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {x : L}
    (hx : IsIntegral
      (absoluteValueValuationSubring v hnonarch) x) :
    finiteExtensionNormFormulaValue v x ≤ 1 := by
  let V := absoluteValueValuationSubring v hnonarch
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hmin :
      minpoly K x = (minpoly V x).map (algebraMap V K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hx
  have hconst : v ((minpoly K x).coeff 0) ≤ 1 := by
    rw [hmin, Polynomial.coeff_map]
    exact
      (mem_absoluteValueValuationSubring_iff
        v hnonarch (((minpoly V x).coeff 0 : V) : K)).1
        ((minpoly V x).coeff 0).property
  exact
    (normFormula_finiteExtensionNormFormulaValue_le_one_iff_minpoly_coeff_zero_le_one
      v x).2 hconst

end Valuations
end AlgebraicNumberTheory

namespace DiscreteValuationField

namespace Valuation

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
variable {ΓK : Type v} [LinearOrderedCommGroupWithZero ΓK]

/-- Restricting a valuation on the top of a field tower to the middle field
preserves the fact that it extends the bottom valuation. -/
theorem comap_to_middle_hasExtension_of_top_hasExtension
    {M : Type y} [Field M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M]
    {ΓM : Type z} [LinearOrderedCommGroupWithZero ΓM]
    (vK : _root_.Valuation K ΓK) (vM : _root_.Valuation M ΓM)
    [vK.HasExtension vM] :
    vK.HasExtension (vM.comap (algebraMap L M)) := by
  apply _root_.Valuation.HasExtension.ofComapInteger
  ext a
  simp only [Subring.mem_comap]
  change
    vM (algebraMap L M ((algebraMap K L) a)) ≤ 1 ↔
      vK a ≤ 1
  rw [← IsScalarTower.algebraMap_apply K L M a]
  exact _root_.Valuation.HasExtension.val_map_le_one_iff
    (vR := vK) (vA := vM) a

end Valuation
end DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaIntegralClosure
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# the actual integral closure is a valuation ring

The factorization form of Hensel's lemma forces the endpoint coefficient
estimate for every irreducible polynomial.  Applied to the norm-formula value,
this says that every algebraic element or its inverse is integral over the
base valuation ring.  Thus the actual integral closure, rather than an
assumed target ring, satisfies the valuation-ring dichotomy.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

open scoped Polynomial

/-- A closed unit for the finite norm-formula value is integral over the base
valuation ring, using only the primitive factorization definition's primitive factorization property. -/
theorem normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    {x : L} (hx : finiteExtensionNormFormulaValue v x ≤ 1) :
    IsIntegral
      (absoluteValueValuationSubring v hnonarch) x := by
  let V := absoluteValueValuationSubring v hnonarch
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hconst : v ((minpoly K x).coeff 0) ≤ 1 :=
    (normFormula_finiteExtensionNormFormulaValue_le_one_iff_minpoly_coeff_zero_le_one
      v x).1 hx
  have hcoeff : ∀ i : ℕ, v ((minpoly K x).coeff i) ≤ 1 :=
    normFormula_monic_coeff_abs_le_one_of_const_abs_le_one_of_henselFactorization
      v hnonarch hv (minpoly.irreducible hxint) (minpoly.monic hxint) hconst
  rcases
      exists_polynomial_over_absoluteValueUnitBallSubringAsValuationSubring_of_coeff_abs_le_one
        v hnonarch (minpoly K x) hcoeff with
    ⟨F, hFmap, hFdegree, _hcoeff⟩
  have hφinj : Function.Injective (algebraMap V K) := by
    intro a b hab
    exact Subtype.ext hab
  have hFmonic : F.Monic := by
    apply Polynomial.monic_of_injective hφinj
    rw [hFmap]
    exact minpoly.monic hxint
  have hFdegree_ne : F.natDegree ≠ 0 := by
    rw [hFdegree]
    exact Nat.ne_of_gt (minpoly.natDegree_pos hxint)
  have hroot : (Polynomial.aeval x) F = 0 := by
    have hmaproot :
        (Polynomial.aeval x) (F.map (algebraMap V K)) = 0 := by
      rw [hFmap]
      exact minpoly.aeval K x
    rwa [Polynomial.aeval_map_algebraMap K x F] at hmaproot
  exact IsIntegral.of_aeval_monic hFmonic hFdegree_ne (by
    rw [hroot]
    exact isIntegral_zero)

/-- In a finite extension, every element or its inverse belongs to the actual
integral closure of the base valuation ring. -/
theorem normFormula_finite_integralClosure_mem_or_inv_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    x ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring ∨
      x⁻¹ ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring := by
  by_cases hx : finiteExtensionNormFormulaValue v x ≤ 1
  · left
    exact
      normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hx
  · right
    have hx_gt : 1 < finiteExtensionNormFormulaValue v x :=
      lt_of_not_ge hx
    have hx_pos : 0 < finiteExtensionNormFormulaValue v x :=
      zero_lt_one.trans hx_gt
    have hinv : finiteExtensionNormFormulaValue v x⁻¹ ≤ 1 := by
      rw [normFormula_finiteExtensionNormFormulaValue_inv]
      exact (inv_le_one₀ hx_pos).2 hx_gt.le
    exact
      normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hinv

/-- the finite norm-formula theorem, source-producing algebraic endpoint: for an arbitrary
algebraic extension, the actual integral closure of the Henselian valuation
ring satisfies the valuation-ring dichotomy.  Each element is handled inside
the finite simple subextension that it generates. -/
theorem normFormula_algebraic_integralClosure_mem_or_inv_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    x ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring ∨
      x⁻¹ ∈ (integralClosure
        (absoluteValueValuationSubring v hnonarch) L).toSubring := by
  let V := absoluteValueValuationSubring v hnonarch
  let E := IntermediateField.adjoin K ({x} : Set L)
  let xE : E :=
    ⟨x, IntermediateField.subset_adjoin K ({x} : Set L)
      (Set.mem_singleton x)⟩
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional hxint
  have hfinite :=
    normFormula_finite_integralClosure_mem_or_inv_of_henselFactorization
      (K := K) (L := E) v hnonarch hv xE
  rcases hfinite with hxE | hxEinv
  · left
    have hxEint : IsIntegral V xE := hxE
    have hmap := hxEint.map
      ((IntermediateField.val E).restrictScalars V)
    have hxintV : IsIntegral V x := by
      simpa [E, xE] using hmap
    exact (mem_integralClosure_iff (R := V) (A := L)).2 hxintV
  · right
    have hxEinvint : IsIntegral V xE⁻¹ := hxEinv
    have hmap := hxEinvint.map
      ((IntermediateField.val E).restrictScalars V)
    have hxinvintV : IsIntegral V x⁻¹ := by
      simpa [E, xE] using hmap
    exact (mem_integralClosure_iff (R := V) (A := L)).2 hxinvintV

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaAbsoluteValue
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# the finite norm-formula absolute value

The factorization form of Hensel's lemma makes the closed unit ball of the
finite norm-formula value equal to the integral elements over the base
valuation ring.  This supplies the strong triangle inequality and hence the
absolute value without completeness or separatedness assumptions.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

/-- The closed unit ball of the finite norm-formula value is closed under
addition, using only the primitive factorization form of Hensel's lemma. -/
theorem normFormula_finiteExtensionNormFormulaValue_add_le_one_of_le_one_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    {x y : L}
    (hx : finiteExtensionNormFormulaValue v x ≤ 1)
    (hy : finiteExtensionNormFormulaValue v y ≤ 1) :
    finiteExtensionNormFormulaValue v (x + y) ≤ 1 := by
  exact normFormula_finiteExtensionNormFormulaValue_le_one_of_isIntegral
    v hnonarch
    (IsIntegral.add
      (normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hx)
      (normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv hy))

/-- The finite norm-formula value satisfies the strong nonarchimedean triangle
inequality under the primitive factorization form of Hensel's lemma. -/
theorem normFormula_finiteExtensionNormFormulaValue_strong_triangle_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x y : L) :
    finiteExtensionNormFormulaValue v (x + y) ≤
      max (finiteExtensionNormFormulaValue v x)
        (finiteExtensionNormFormulaValue v y) := by
  have hle_left :
      ∀ {x y : L},
        finiteExtensionNormFormulaValue v y ≤
          finiteExtensionNormFormulaValue v x →
        finiteExtensionNormFormulaValue v (x + y) ≤
          finiteExtensionNormFormulaValue v x := by
    intro x y hyx
    by_cases hx0 : x = 0
    · rw [hx0, zero_add]
      simpa [hx0,
        (normFormula_finiteExtensionNormFormulaValue_eq_zero_iff v
          (0 : L)).2 rfl] using hyx
    · have hxne :
          finiteExtensionNormFormulaValue v x ≠ 0 := by
        intro hxzero
        exact hx0
          ((normFormula_finiteExtensionNormFormulaValue_eq_zero_iff v x).1
            hxzero)
      have hxpos : 0 < finiteExtensionNormFormulaValue v x :=
        lt_of_le_of_ne
          (finiteExtensionNormFormulaValue_nonneg v x)
          (fun h => hxne h.symm)
      have hone :
          finiteExtensionNormFormulaValue v (1 : L) ≤ 1 := by
        rw [← (show algebraMap K L (1 : K) = (1 : L) by simp),
          normFormula_finiteExtensionNormFormulaValue_algebraMap]
        simp
      have hydiv :
          finiteExtensionNormFormulaValue v (y / x) ≤ 1 := by
        rw [normFormula_finiteExtensionNormFormulaValue_div]
        exact (div_le_one hxpos).2 hyx
      have hadd :
          finiteExtensionNormFormulaValue v (1 + y / x) ≤ 1 :=
        normFormula_finiteExtensionNormFormulaValue_add_le_one_of_le_one_of_henselFactorization
          v hnonarch hv hone hydiv
      have hdecomp : x + y = x * (1 + y / x) := by
        rw [mul_add, mul_one, mul_div_cancel₀ y hx0]
      calc
        finiteExtensionNormFormulaValue v (x + y)
            = finiteExtensionNormFormulaValue v (x * (1 + y / x)) := by
              rw [hdecomp]
        _ = finiteExtensionNormFormulaValue v x *
              finiteExtensionNormFormulaValue v (1 + y / x) := by
              rw [normFormula_finiteExtensionNormFormulaValue_mul]
        _ ≤ finiteExtensionNormFormulaValue v x * 1 :=
              mul_le_mul_of_nonneg_left hadd
                (finiteExtensionNormFormulaValue_nonneg v x)
        _ = finiteExtensionNormFormulaValue v x := by simp
  rcases le_total (finiteExtensionNormFormulaValue v y)
      (finiteExtensionNormFormulaValue v x) with hyx | hxy
  · exact (hle_left hyx).trans
      (le_max_left (finiteExtensionNormFormulaValue v x)
        (finiteExtensionNormFormulaValue v y))
  · have hyx_add :
        finiteExtensionNormFormulaValue v (y + x) ≤
          finiteExtensionNormFormulaValue v y :=
      hle_left hxy
    calc
      finiteExtensionNormFormulaValue v (x + y)
          = finiteExtensionNormFormulaValue v (y + x) := by rw [add_comm]
      _ ≤ finiteExtensionNormFormulaValue v y := hyx_add
      _ ≤ max (finiteExtensionNormFormulaValue v x)
            (finiteExtensionNormFormulaValue v y) :=
          le_max_right _ _

/-- the finite norm-formula theorem finite norm formula bundled as an absolute value, assuming
only the primitive factorization form of Hensel's lemma on the base valuation
ring. -/
noncomputable def normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch)) :
    AbsoluteValue L ℝ where
  toFun := finiteExtensionNormFormulaValue v
  map_mul' x y := normFormula_finiteExtensionNormFormulaValue_mul v x y
  nonneg' x := finiteExtensionNormFormulaValue_nonneg v x
  eq_zero' x := normFormula_finiteExtensionNormFormulaValue_eq_zero_iff v x
  add_le' x y := by
    have hstrong :=
      normFormula_finiteExtensionNormFormulaValue_strong_triangle_of_henselFactorization
        v hnonarch hv x y
    have hx_nonneg : 0 ≤ finiteExtensionNormFormulaValue v x :=
      finiteExtensionNormFormulaValue_nonneg v x
    have hy_nonneg : 0 ≤ finiteExtensionNormFormulaValue v y :=
      finiteExtensionNormFormulaValue_nonneg v y
    exact hstrong.trans
      (max_le
        (le_add_of_nonneg_right hy_nonneg)
        (le_add_of_nonneg_left hx_nonneg))

/-- The bundled finite norm-formula absolute value is pointwise the construction's
displayed value. -/
theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv x =
      finiteExtensionNormFormulaValue v x :=
  rfl

/-- The bundled norm-formula absolute value restricts to the original base
absolute value. -/
theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : K) :
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv (algebraMap K L x) = v x :=
  normFormula_finiteExtensionNormFormulaValue_algebraMap v x

/-- The bundled finite norm-formula absolute value is nonarchimedean. -/
theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch)) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv) := by
  refine LubinTate.Valuations.nonarchimedean_of_strong_triangle
    (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
      (K := K) (L := L) v hnonarch hv) ?_
  intro x y
  exact
    normFormula_finiteExtensionNormFormulaValue_strong_triangle_of_henselFactorization
      v hnonarch hv x y

/-- The closed unit ball of the bundled norm formula consists exactly of the
elements integral over the base valuation ring. -/
theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_mem_valuationSubring_iff_isIntegral
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (x : L) :
    x ∈ absoluteValueValuationSubring
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
          (K := K) (L := L) v hnonarch hv)
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
          (K := K) (L := L) v hnonarch hv) ↔
      IsIntegral
        (absoluteValueValuationSubring v hnonarch) x := by
  rw [mem_absoluteValueValuationSubring_iff,
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply]
  constructor
  · exact
      normFormula_finiteExtensionNormFormulaValue_isIntegral_of_le_one_of_henselFactorization
        v hnonarch hv
  · exact normFormula_finiteExtensionNormFormulaValue_le_one_of_isIntegral
      v hnonarch

/-- The valuation ring of the bundled finite norm formula is the actual
integral closure of the base valuation ring in `L`. -/
theorem normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_valuationSubring_eq_integralClosure
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch)) :
    (absoluteValueValuationSubring
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
          (K := K) (L := L) v hnonarch hv)
        (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
          (K := K) (L := L) v hnonarch hv)).toSubring =
      (integralClosure
        (R := absoluteValueValuationSubring
          v hnonarch) L).toSubring := by
  ext x
  exact
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_mem_valuationSubring_iff_isIntegral
      (K := K) (L := L) v hnonarch hv x

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.NormFormulaExtension
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# algebraic extension and integral closure

This file packages the explicit algebraic-extension statement.  A
valuation is represented by its valuation subring, so uniqueness is literal
equality of valuation subrings (equivalently, equivalence of valuations).
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

/-- the primitive factorization definition for the valuation subring attached to a nonarchimedean
absolute value, reduced to the exact factorization property used below. -/
theorem henselianValuation_iff_henselFactorization
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
        (absoluteValueValuationSubring
          v hnonarch).valuation ↔
      ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
        (absoluteValueValuationSubring v hnonarch) := by
  simp only [ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization,
    ValuationSubring.valuationSubring_valuation]

/-- the finite norm-formula theorem: a Henselian nonarchimedean valuation has exactly one
extension to every algebraic extension, and the valuation ring of that
extension is the actual integral closure of the base valuation ring.

The extension is expressed by its valuation subring.  The first conjunct says
that its canonical valuation extends the base valuation; the second is the
integral-closure identification. -/
theorem normFormula_algebraic_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation) :
    let V := absoluteValueValuationSubring v hnonarch
    ∃! W : ValuationSubring L,
      V.valuation.HasExtension W.valuation ∧
        W.toSubring = (integralClosure V L).toSubring := by
  let V := absoluteValueValuationSubring v hnonarch
  have hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty V :=
    (henselianValuation_iff_henselFactorization v hnonarch).1 hhens
  have hvalV :
      ∀ z : L,
        z ∈ (integralClosure V L).toSubring ∨
          z⁻¹ ∈ (integralClosure V L).toSubring :=
    normFormula_algebraic_integralClosure_mem_or_inv_of_henselFactorization
      v hnonarch hv
  have hval :
      ∀ z : L,
        z ∈ (integralClosure V.valuation.valuationSubring L).toSubring ∨
          z⁻¹ ∈
            (integralClosure V.valuation.valuationSubring L).toSubring := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact hvalV
  let B : ValuationSubring L :=
    ValuationTheory.DiscreteValuationField.Valuation.integralClosureValuationSubringOfMemOrInv
      (L := L) V.valuation hval
  have hBext : V.valuation.HasExtension B.valuation :=
    ValuationTheory.DiscreteValuationField.Valuation.integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) V.valuation hval
  have hBclosure : B.toSubring = (integralClosure V L).toSubring := by
    change
      (integralClosure V.valuation.valuationSubring L).toSubring =
        (integralClosure V L).toSubring
    rw [ValuationSubring.valuationSubring_valuation]
  refine ⟨B, ⟨hBext, hBclosure⟩, ?_⟩
  intro W hW
  let : V.valuation.HasExtension W.valuation := hW.1
  simpa only [ValuationSubring.valuationSubring_valuation] using
    DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
      (K := K) (L := L) V hval W.valuation

/-- Exact extension of nonarchimedean absolute values supplies extension of
the canonical valuations of their closed unit balls. -/
theorem absoluteValueValuation_hasExtension_of_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w)
    (hext : ∀ a : K, w (algebraMap K L a) = v a) :
    let V := absoluteValueValuationSubring v hv
    let W := absoluteValueValuationSubring w hw
    V.valuation.HasExtension W.valuation := by
  let V := absoluteValueValuationSubring v hv
  let W := absoluteValueValuationSubring w hw
  apply _root_.Valuation.HasExtension.ofComapInteger
  rw [ValuationSubring.integer_valuation, ValuationSubring.integer_valuation]
  have hcomap :=
    comap_absoluteValueUnitBallSubring_eq_of_extends
      v w hv hw hext
  ext x
  change algebraMap K L x ∈ absoluteValueUnitBallSubring w hw ↔
    x ∈ absoluteValueUnitBallSubring v hv
  constructor
  · intro hx
    have hx' : x ∈ Subring.comap (algebraMap K L)
        (absoluteValueUnitBallSubring w hw) := hx
    rw [hcomap] at hx'
    exact hx'
  · intro hx
    have hx' : x ∈ Subring.comap (algebraMap K L)
        (absoluteValueUnitBallSubring w hw) := by
      rw [hcomap]
      exact hx
    exact hx'

/-- Equality of the closed unit balls of an extension absolute value and the
finite norm-formula absolute value forces pointwise equality.  The normalization
is recovered by taking the field norm, so equivalence of valuations is
upgraded to equality of the chosen absolute values. -/
theorem normFormula_finite_normFormulaAbsoluteValue_eq_of_valuationSubring_eq_of_henselFactorization
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch))
    (w : AbsoluteValue L ℝ) (hwnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue w)
    (hw_ext : ∀ a : K, w (algebraMap K L a) = v a)
    (hsub :
      absoluteValueValuationSubring w hwnonarch =
        absoluteValueValuationSubring
          (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
            (K := K) (L := L) v hnonarch hv)
          (normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
            (K := K) (L := L) v hnonarch hv)) :
    w =
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv := by
  ext x
  let rAbs :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
      (K := K) (L := L) v hnonarch hv
  let hrnonarch :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
      (K := K) (L := L) v hnonarch hv
  by_cases hx : x = 0
  · simp [hx]
  · let n := Module.finrank K L
    have hn_pos : 0 < n := Module.finrank_pos (R := K) (M := L)
    have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
    have hnorm_ne : Algebra.norm K x ≠ 0 :=
      (Algebra.norm_ne_zero_iff).2 hx
    have hbase_norm_ne : algebraMap K L (Algebra.norm K x) ≠ 0 :=
      (map_ne_zero (algebraMap K L)).2 hnorm_ne
    have hxpow_ne : x ^ n ≠ 0 := pow_ne_zero n hx
    let z := x ^ n / algebraMap K L (Algebra.norm K x)
    have hz_ne : z ≠ 0 := by
      dsimp [z]
      exact div_ne_zero hxpow_ne hbase_norm_ne
    have hvnorm_ne : v (Algebra.norm K x) ≠ 0 := by
      intro hzero
      exact hnorm_ne ((v.eq_zero).1 hzero)
    have hr_pow : rAbs x ^ n = v (Algebra.norm K x) := by
      simp [rAbs,
        normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply,
        normFormula_finiteExtensionNormFormulaValue_pow_finrank_eq_norm,
        n]
    have hrz : rAbs z = 1 := by
      dsimp [z]
      rw [map_div₀, AbsoluteValue.map_pow]
      rw [hr_pow]
      rw [show rAbs (algebraMap K L (Algebra.norm K x)) =
          v (Algebra.norm K x) from by
        simpa [rAbs] using
          normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
            (K := K) (L := L) v hnonarch hv (Algebra.norm K x)]
      exact div_self hvnorm_ne
    have hrzinv : rAbs z⁻¹ = 1 := by
      rw [map_inv₀, hrz]
      simp
    have hzR :
        z ∈ absoluteValueValuationSubring
          rAbs hrnonarch := by
      rw [mem_absoluteValueValuationSubring_iff]
      exact le_of_eq hrz
    have hzinvR :
        z⁻¹ ∈ absoluteValueValuationSubring
          rAbs hrnonarch := by
      rw [mem_absoluteValueValuationSubring_iff]
      exact le_of_eq hrzinv
    have hzW :
        z ∈ absoluteValueValuationSubring
          w hwnonarch := by
      simpa [rAbs, hrnonarch, hsub] using hzR
    have hzinvW :
        z⁻¹ ∈ absoluteValueValuationSubring
          w hwnonarch := by
      simpa [rAbs, hrnonarch, hsub] using hzinvR
    have hwz_le : w z ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        w hwnonarch z).1 hzW
    have hwzinv_le : w z⁻¹ ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        w hwnonarch z⁻¹).1 hzinvW
    have hwz_pos : 0 < w z := by
      exact lt_of_le_of_ne (w.nonneg z) (by
        intro hzero
        exact hz_ne ((w.eq_zero).1 hzero.symm))
    have hwz_ge : 1 ≤ w z := by
      have hwinv : (w z)⁻¹ ≤ 1 := by
        simpa [map_inv₀] using hwzinv_le
      exact (inv_le_one₀ hwz_pos).1 hwinv
    have hwz_eq : w z = 1 := le_antisymm hwz_le hwz_ge
    have hwz_value :
        w z = w x ^ n / v (Algebra.norm K x) := by
      dsimp [z]
      rw [map_div₀, AbsoluteValue.map_pow, hw_ext]
    have hw_pow : w x ^ n = v (Algebra.norm K x) :=
      (div_eq_one_iff_eq hvnorm_ne).1 (hwz_value ▸ hwz_eq)
    have hpow_eq : w x ^ n = rAbs x ^ n :=
      hw_pow.trans hr_pow.symm
    exact (pow_left_inj₀ (w.nonneg x) (rAbs.nonneg x) hn_ne).1 hpow_eq

/-- The finite-degree part of the finite norm-formula theorem: the unique extended absolute value
is the norm formula `|N(x)|^(1/[L:K])`. -/
theorem normFormula_finite_extension_norm_formula
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hhens : ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation) :
    let hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
        (absoluteValueValuationSubring v hnonarch) :=
      (henselianValuation_iff_henselFactorization v hnonarch).1 hhens
    let extended :=
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
        (K := K) (L := L) v hnonarch hv
    LubinTate.Valuations.NonarchimedeanAbsoluteValue extended ∧
      (∀ a : K, extended (algebraMap K L a) = v a) ∧
        (∀ x : L, extended x =
          v (Algebra.norm K x) ^ (1 / (Module.finrank K L : ℝ))) ∧
          ∀ w : AbsoluteValue L ℝ,
            LubinTate.Valuations.NonarchimedeanAbsoluteValue w →
              (∀ a : K, w (algebraMap K L a) = v a) →
                w = extended := by
  let V := absoluteValueValuationSubring v hnonarch
  let hv : ValuationTheory.DiscreteValuationField.HenselFactorizationProperty V :=
    (henselianValuation_iff_henselFactorization v hnonarch).1 hhens
  let extended :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization
      (K := K) (L := L) v hnonarch hv
  let hextendedNonarch :=
    normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_nonarchimedean
      (K := K) (L := L) v hnonarch hv
  refine ⟨hextendedNonarch, ?_, ?_, ?_⟩
  · exact
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
        (K := K) (L := L) v hnonarch hv
  · intro x
    exact
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_apply
        (K := K) (L := L) v hnonarch hv x
  · intro w hwnonarch hw_ext
    let W := absoluteValueValuationSubring w hwnonarch
    let R := absoluteValueValuationSubring
      extended hextendedNonarch
    let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have hvalV :
        ∀ z : L,
          z ∈ (integralClosure V L).toSubring ∨
            z⁻¹ ∈ (integralClosure V L).toSubring :=
      normFormula_algebraic_integralClosure_mem_or_inv_of_henselFactorization
        v hnonarch hv
    have hval :
        ∀ z : L,
          z ∈ (integralClosure V.valuation.valuationSubring L).toSubring ∨
            z⁻¹ ∈
              (integralClosure V.valuation.valuationSubring L).toSubring := by
      rw [ValuationSubring.valuationSubring_valuation]
      exact hvalV
    let : V.valuation.HasExtension W.valuation :=
      absoluteValueValuation_hasExtension_of_extends
        v w hnonarch hwnonarch hw_ext
    have hW :=
      DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
        (K := K) (L := L) V hval W.valuation
    have hextendedBase : ∀ a : K, extended (algebraMap K L a) = v a :=
      normFormula_finite_normFormulaAbsoluteValue_of_henselFactorization_extends_base
        (K := K) (L := L) v hnonarch hv
    let : V.valuation.HasExtension R.valuation :=
      absoluteValueValuation_hasExtension_of_extends
        v extended hnonarch hextendedNonarch hextendedBase
    have hR :=
      DiscreteValuationField.Valuation.normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
        (K := K) (L := L) V hval R.valuation
    have hsub : W = R := by
      simpa only [ValuationSubring.valuationSubring_valuation] using
        hW.trans hR.symm
    exact
      normFormula_finite_normFormulaAbsoluteValue_eq_of_valuationSubring_eq_of_henselFactorization
        (K := K) (L := L) v hnonarch hv w hwnonarch hw_ext
        (by simpa [W, R, extended, hextendedNonarch] using hsub)

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.Henselian.Complete
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Complete nonarchimedean absolute values are Henselian

The localization reduction in the ramification-localization argument passes to the completion
of a rank-one nonarchimedean absolute value.  the factorization form of Hensel's lemma already supplies the
degree-controlled factorization statement for every complete
nonarchimedean absolute value.  This file records the direct the primitive factorization definition
consequence used in the henselianity criterion.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

/-- A complete nonarchimedean absolute value satisfies the factorization
form of Hensel's lemma from the primitive factorization definition. -/
theorem henselFactorization_of_complete
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationTheory.DiscreteValuationField.HenselFactorizationProperty
      (absoluteValueValuationSubring v hnonarch) := by
  intro f gbar hbar hprimitive hfactor hcoprime
  obtain ⟨G, H, hGH, hGdegree, hGresidue, hHresidue⟩ :=
    henselFactorization_complete_exists_factorization
      v hcomplete hnonarch hprimitive hfactor hcoprime
  have hproduct : gbar * hbar ≠ 0 := by
    rw [← hfactor]
    exact hprimitive
  have hgbar : gbar ≠ 0 := left_ne_zero_of_mul hproduct
  have hhbar : hbar ≠ 0 := right_ne_zero_of_mul hproduct
  have hG : G ≠ 0 := by
    intro hzero
    subst G
    simp at hGresidue
    exact hgbar hGresidue.symm
  have hH : H ≠ 0 := by
    intro hzero
    subst H
    simp at hHresidue
    exact hhbar hHresidue.symm
  have hdegree :
      H.natDegree = f.natDegree - gbar.natDegree := by
    rw [hGH, Polynomial.natDegree_mul hG hH, hGdegree,
      Nat.add_sub_cancel_left]
  exact ⟨G, H, hGdegree, hdegree.le, hGH, hGresidue, hHresidue⟩

/-- A complete nonarchimedean absolute value is Henselian in the exact sense
of the primitive factorization definition. -/
theorem henselianValuation_of_complete
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    ValuationTheory.DiscreteValuationField.HenselianValuationByFactorization
      (absoluteValueValuationSubring
        v hnonarch).valuation := by
  rw [henselianValuation_iff_henselFactorization v hnonarch]
  exact henselFactorization_of_complete v hcomplete hnonarch

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.Ostrowski
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ostrowski classification for complete valued fields

A complete field with an archimedean real-valued absolute value is isomorphic
to ℝ or ℂ, with the absolute value obtained from the standard norm by a
positive exponent at most one.
-/

noncomputable section

open Filter

namespace AbsoluteValue

private theorem ostrowski_isNonarchimedean_of_charP_pos
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) {p : ℕ}
    [CharP K p] (hp : p ≠ 0) :
    IsNonarchimedean (v : K → ℝ) := by
  rw [isNonarchimedean_iff_bounded_nat]
  refine ⟨(p : ℝ), fun n => ?_⟩
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  calc
    v (n : K) = v ((n % p : ℕ) : K) := by
      congr 1
      exact CharP.natCast_eq_natCast_mod K p n
    _ ≤ ((n % p : ℕ) : ℝ) := v.apply_nat_le_self (n % p)
    _ ≤ (p : ℝ) := by
      exact_mod_cast (Nat.mod_lt n hp_pos).le

/-- An archimedean absolute value forces characteristic zero.  Otherwise
the preceding finite-residue-class bound would make it
nonarchimedean in the strong triangle sense. -/
theorem charZero_of_not_isNonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    CharZero K := by
  obtain ⟨p, hpchar⟩ := CharP.exists K
  have : CharP K p := hpchar
  rcases CharP.char_is_prime_or_zero K p with hprime | hp0
  · exact (harch
      (ostrowski_isNonarchimedean_of_charP_pos
        (K := K) v hprime.ne_zero)).elim
  · have : CharP K 0 := by
      simpa [hp0] using hpchar
    exact CharP.charP_to_charZero K

 instance ostrowski_withAbsCharZero
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ) :
    CharZero (WithAbs v) :=
  ((WithAbs.equiv v).toRingHom.charZero_iff
    (WithAbs.equiv v).injective).mpr inferInstance

/-- The restriction of an absolute value on a characteristic-zero field to the
prime field `ℚ`. -/
 noncomputable def ostrowski_restrictRatAbsoluteValue
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ) :
    AbsoluteValue ℚ ℝ :=
  v.comp (f := Rat.castHom K) Rat.cast_injective

@[simp]
private theorem ostrowski_restrictRatAbsoluteValue_apply
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ) (q : ℚ) :
    ostrowski_restrictRatAbsoluteValue (K := K) v q = v (q : K) :=
  rfl

/-- If the restriction to `ℚ` is nonarchimedean, then so is the original
absolute value. -/
private theorem ostrowski_isNonarchimedean_of_restrictRat
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (h : IsNonarchimedean
      (ostrowski_restrictRatAbsoluteValue (K := K) v : ℚ → ℝ)) :
    IsNonarchimedean (v : K → ℝ) := by
  rw [isNonarchimedean_iff_bounded_nat] at h ⊢
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  simpa using hC n

/-- Hence an archimedean absolute value restricts to an archimedean
absolute value on `ℚ`. -/
private theorem ostrowski_restrictRat_not_isNonarchimedean
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    ¬ IsNonarchimedean
      (ostrowski_restrictRatAbsoluteValue (K := K) v : ℚ → ℝ) := by
  intro hnonarch
  exact harch
    (ostrowski_isNonarchimedean_of_restrictRat
      (K := K) v hnonarch)

/-- The archimedean restriction to ℚ is equivalent to the real absolute value. -/
private theorem ostrowski_restrictRat_isEquiv_real_of_not_isNonarchimedean
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    (ostrowski_restrictRatAbsoluteValue (K := K) v).IsEquiv
      Rat.AbsoluteValue.real := by
  have harch_rat :=
    ostrowski_restrictRat_not_isNonarchimedean
      (K := K) v harch
  refine Rat.AbsoluteValue.equiv_real_of_unbounded ?_
  intro hbounded
  exact harch_rat ((isNonarchimedean_iff_bounded_nat _).2 ⟨1, hbounded⟩)

/-- Concrete exponent form of the previous statement: after raising the
restricted absolute value to a positive power, it is the usual absolute value
on `ℚ`. -/
private theorem ostrowski_restrictRat_exists_rpow_eq_real_of_not_isNonarchimedean
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ q : ℚ,
        (ostrowski_restrictRatAbsoluteValue (K := K) v q) ^ c =
          Rat.AbsoluteValue.real q := by
  rcases (AbsoluteValue.isEquiv_iff_exists_rpow_eq).mp
      (ostrowski_restrictRat_isEquiv_real_of_not_isNonarchimedean
        (K := K) v harch) with
    ⟨c, hc_pos, hc⟩
  refine ⟨c, hc_pos, fun q => ?_⟩
  exact congrFun hc q

/-- Exponent form of the rational restriction: on `ℚ`, a
archimedean absolute value is the usual absolute value raised to an
exponent `s ∈ (0, 1]`. -/
private theorem ostrowski_restrictRat_exists_real_rpow_eq_of_not_isNonarchimedean
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ q : ℚ,
        ostrowski_restrictRatAbsoluteValue (K := K) v q =
          Rat.AbsoluteValue.real q ^ s := by
  rcases ostrowski_restrictRat_exists_rpow_eq_real_of_not_isNonarchimedean
      (K := K) v harch with
    ⟨c, hc_pos, hc⟩
  refine ⟨c⁻¹, inv_pos.mpr hc_pos, ?_, fun q => ?_⟩
  · have htwo_le :
        (2 : ℝ) ^ c⁻¹ ≤ (2 : ℝ) ^ (1 : ℝ) := by
      have happly :
          ostrowski_restrictRatAbsoluteValue (K := K) v (2 : ℚ) ≤ (2 : ℝ) :=
        (ostrowski_restrictRatAbsoluteValue (K := K) v).apply_nat_le_self 2
      have hq :=
        (Real.rpow_inv_eq
          ((Rat.AbsoluteValue.real).nonneg (2 : ℚ))
          ((ostrowski_restrictRatAbsoluteValue (K := K) v).nonneg (2 : ℚ))
          hc_pos.ne').2 (hc (2 : ℚ)).symm
      rw [← hq] at happly
      simpa [Rat.AbsoluteValue.real_eq_abs, Real.rpow_one] using happly
    exact (Real.rpow_le_rpow_left_iff one_lt_two).mp htwo_le
  · have hq :=
      (Real.rpow_inv_eq
        ((Rat.AbsoluteValue.real).nonneg q)
        ((ostrowski_restrictRatAbsoluteValue (K := K) v).nonneg q)
        hc_pos.ne').2 (hc q).symm
    exact hq.symm

/-- A positive rational whose s-power is smaller than a prescribed bound. -/
 theorem ostrowski_exists_rat_pos_rpow_lt
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ δ : ℚ, (0 : ℚ) < δ ∧ ((δ : ℝ) ^ s < ε) := by
  let η : ℝ := ε ^ s⁻¹
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε s⁻¹
  obtain ⟨δ, hδ0, hδη⟩ := exists_rat_btwn hη_pos
  refine ⟨δ, ?_, ?_⟩
  · exact_mod_cast hδ0
  · have hδ_nonneg : 0 ≤ (δ : ℝ) := le_of_lt hδ0
    have hlt : ((δ : ℝ) ^ s) < η ^ s :=
      Real.rpow_lt_rpow hδ_nonneg hδη hs
    have hηpow : η ^ s = ε := by
      dsimp [η]
      rw [← Real.rpow_mul (le_of_lt hε)]
      rw [inv_mul_cancel₀ hs.ne', Real.rpow_one]
    simpa [hηpow] using hlt

/-- If the restriction of the absolute value to `ℚ` is the usual absolute
value raised to `s`, then the prime-field embedding into `WithAbs v` has the
same snowflaked norm. -/
 theorem ostrowski_ratCast_withAbs_norm_eq_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (s : ℝ)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s)
    (q : ℚ) :
    ‖Rat.castHom (WithAbs v) q‖ = ‖(q : ℝ)‖ ^ s := by
  change v (q : K) = ‖(q : ℝ)‖ ^ s
  rw [← ostrowski_restrictRatAbsoluteValue_apply (K := K) v q, hnorm q]
  rw [Rat.AbsoluteValue.real_eq_abs, Real.norm_eq_abs, Rat.cast_abs]

/-- A rational Cauchy sequence for the usual absolute value is still Cauchy
after transport through a prime-field embedding whose norm is `|·|^s`, for
`s > 0`. -/
 def ostrowski_ratCauSeqMapWithAbs_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s)
    (u : CauSeq ℚ (abs : ℚ → ℚ)) :
    CauSeq (WithAbs v) (norm : WithAbs v → ℝ) where
  val n := Rat.castHom (WithAbs v) (u n)
  property := by
    intro ε hε
    obtain ⟨δ, hδ0, hδε⟩ := ostrowski_exists_rat_pos_rpow_lt hs hε
    obtain ⟨N, hN⟩ := u.2 δ hδ0
    refine ⟨N, fun j hj => ?_⟩
    have hsource : abs (u j - u N) < δ := hN j hj
    have hsource_real : ((abs (u j - u N) : ℚ) : ℝ) < (δ : ℝ) := by
      exact_mod_cast hsource
    have hpow :
        ((abs (u j - u N) : ℚ) : ℝ) ^ s < (δ : ℝ) ^ s :=
      Real.rpow_lt_rpow (by positivity) hsource_real hs
    calc
      ‖Rat.castHom (WithAbs v) (u j) -
          Rat.castHom (WithAbs v) (u N)‖
          = ‖Rat.castHom (WithAbs v) (u j - u N)‖ := by
            rw [map_sub]
      _ = ‖((u j - u N : ℚ) : ℝ)‖ ^ s :=
          ostrowski_ratCast_withAbs_norm_eq_of_real_rpow
            (K := K) v s hnorm (u j - u N)
      _ = ((abs (u j - u N) : ℚ) : ℝ) ^ s := by
          rw [Real.norm_eq_abs, Rat.cast_abs]
      _ < ε := hpow.trans hδε

@[simp]
 theorem ostrowski_ratCauSeqMapWithAbs_zero_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    ostrowski_ratCauSeqMapWithAbs_of_real_rpow
      (K := K) v s hs hnorm (0 : CauSeq ℚ (abs : ℚ → ℚ)) = 0 := by
  ext n
  change Rat.castHom (WithAbs v) 0 = 0
  exact (Rat.castHom (WithAbs v)).map_zero

@[simp]
 theorem ostrowski_ratCauSeqMapWithAbs_one_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    ostrowski_ratCauSeqMapWithAbs_of_real_rpow
      (K := K) v s hs hnorm (1 : CauSeq ℚ (abs : ℚ → ℚ)) = 1 := by
  ext n
  change Rat.castHom (WithAbs v) 1 = 1
  exact (Rat.castHom (WithAbs v)).map_one

@[simp]
 theorem ostrowski_ratCauSeqMapWithAbs_add_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s)
    (u t : CauSeq ℚ (abs : ℚ → ℚ)) :
    ostrowski_ratCauSeqMapWithAbs_of_real_rpow
      (K := K) v s hs hnorm (u + t) =
        ostrowski_ratCauSeqMapWithAbs_of_real_rpow
          (K := K) v s hs hnorm u +
        ostrowski_ratCauSeqMapWithAbs_of_real_rpow
          (K := K) v s hs hnorm t := by
  ext n
  change Rat.castHom (WithAbs v) (u n + t n) =
    Rat.castHom (WithAbs v) (u n) + Rat.castHom (WithAbs v) (t n)
  exact (Rat.castHom (WithAbs v)).map_add (u n) (t n)

@[simp]
 theorem ostrowski_ratCauSeqMapWithAbs_mul_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s)
    (u t : CauSeq ℚ (abs : ℚ → ℚ)) :
    ostrowski_ratCauSeqMapWithAbs_of_real_rpow
      (K := K) v s hs hnorm (u * t) =
        ostrowski_ratCauSeqMapWithAbs_of_real_rpow
          (K := K) v s hs hnorm u *
        ostrowski_ratCauSeqMapWithAbs_of_real_rpow
          (K := K) v s hs hnorm t := by
  ext n
  change Rat.castHom (WithAbs v) (u n * t n) =
    Rat.castHom (WithAbs v) (u n) * Rat.castHom (WithAbs v) (t n)
  exact (Rat.castHom (WithAbs v)).map_mul (u n) (t n)

 theorem ostrowski_ratCauSeqMapWithAbs_equiv_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s)
    {u t : CauSeq ℚ (abs : ℚ → ℚ)} (hut : u ≈ t) :
    ostrowski_ratCauSeqMapWithAbs_of_real_rpow
      (K := K) v s hs hnorm u ≈
        ostrowski_ratCauSeqMapWithAbs_of_real_rpow
          (K := K) v s hs hnorm t := by
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ := ostrowski_exists_rat_pos_rpow_lt hs hε
  obtain ⟨N, hN⟩ := hut δ hδ0
  refine ⟨N, fun j hj => ?_⟩
  have hsource : abs ((u - t) j) < δ := hN j hj
  have hsource_real : ((abs ((u - t) j) : ℚ) : ℝ) < (δ : ℝ) := by
    exact_mod_cast hsource
  have hpow :
      ((abs ((u - t) j) : ℚ) : ℝ) ^ s < (δ : ℝ) ^ s :=
    Real.rpow_lt_rpow (by positivity) hsource_real hs
  calc
    ‖((ostrowski_ratCauSeqMapWithAbs_of_real_rpow
        (K := K) v s hs hnorm u -
      ostrowski_ratCauSeqMapWithAbs_of_real_rpow
        (K := K) v s hs hnorm t) j)‖
        = ‖Rat.castHom (WithAbs v) ((u - t) j)‖ := by
          change ‖Rat.castHom (WithAbs v) (u j) - Rat.castHom (WithAbs v) (t j)‖ =
            ‖Rat.castHom (WithAbs v) (u j - t j)‖
          exact (congrArg (fun z : WithAbs v => ‖z‖)
            ((Rat.castHom (WithAbs v)).map_sub (u j) (t j))).symm
    _ = ‖(((u - t) j : ℚ) : ℝ)‖ ^ s :=
        ostrowski_ratCast_withAbs_norm_eq_of_real_rpow
          (K := K) v s hnorm ((u - t) j)
    _ = ((abs ((u - t) j) : ℚ) : ℝ) ^ s := by
        rw [Real.norm_eq_abs, Rat.cast_abs]
    _ < ε := hpow.trans hδε

/-- Completeness expressed through rational Cauchy sequences. -/
 theorem ostrowski_cauSeq_isComplete_withAbs_of_complete
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v)) :
    CauSeq.IsComplete (WithAbs v) (norm : WithAbs v → ℝ) := by
  let : CompleteSpace (WithAbs v) :=
    hcomplete
  refine ⟨fun s => ?_⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (CauSeq.cauchySeq s)
  refine ⟨a, ?_⟩
  rw [Metric.tendsto_atTop] at ha
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun j hj => ?_⟩
  simpa [dist_eq_norm] using hN j hj

/-- Cauchy-completion form of the normalized closure-of-`ℚ` map.  This is the
same mathematical bridge as `ostrowski_ratCompletionEmbedding_of_normalized`,
but it uses the Cauchy model that underlies mathlib's `ℝ`. -/
private theorem ostrowski_real_mk_tendsto_ratCauSeq
    (s : CauSeq ℚ (abs : ℚ → ℚ)) :
    Tendsto (fun n => (s n : ℝ)) atTop (nhds (Real.mk s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn hε
  have hδq : (0 : ℚ) < δ := by exact_mod_cast hδ0
  obtain ⟨N, hN⟩ := s.cauchy₂ hδq
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hnear :
      |Real.mk s - (s n : ℝ)| ≤ (δ : ℝ) :=
    Real.mk_near_of_forall_near
      (f := s) (x := (s n : ℝ)) (ε := (δ : ℝ))
      ⟨N, fun j hj => ?_⟩
  · exact hnear.trans_lt hδε
  · have hsource : abs (s j - s n) < δ := hN j hj n hn
    have hsource_real : ((abs (s j - s n) : ℚ) : ℝ) < (δ : ℝ) := by
      exact_mod_cast hsource
    rw [← Rat.cast_sub, ← Rat.cast_abs]
    exact hsource_real.le

/-- Cauchy-completion form of the non-normalized closure-of-`ℚ` map when the
restriction to `ℚ` is `|·|^s`. -/
 noncomputable def ostrowski_ratCauSeqCompletionEmbedding_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    CauSeq.Completion.Cauchy (abs : ℚ → ℚ) →+* WithAbs v := by
  letI : CauSeq.IsComplete (WithAbs v) (norm : WithAbs v → ℝ) :=
    ostrowski_cauSeq_isComplete_withAbs_of_complete v hcomplete
  exact
    { toFun := fun x =>
        Quotient.liftOn x
          (fun u =>
            CauSeq.lim
              (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
                (K := K) v s hs hnorm u))
          (fun u t hut =>
            CauSeq.lim_eq_lim_of_equiv
              (ostrowski_ratCauSeqMapWithAbs_equiv_of_real_rpow
                (K := K) v s hs hnorm hut))
      map_zero' := by
        change CauSeq.lim
          (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
            (K := K) v s hs hnorm (0 : CauSeq ℚ (abs : ℚ → ℚ))) = 0
        rw [ostrowski_ratCauSeqMapWithAbs_zero_of_real_rpow]
        change CauSeq.lim (CauSeq.const (norm : WithAbs v → ℝ) 0) = 0
        rw [CauSeq.lim_const]
      map_one' := by
        change CauSeq.lim
          (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
            (K := K) v s hs hnorm (1 : CauSeq ℚ (abs : ℚ → ℚ))) = 1
        rw [ostrowski_ratCauSeqMapWithAbs_one_of_real_rpow]
        change CauSeq.lim (CauSeq.const (norm : WithAbs v → ℝ) 1) = 1
        rw [CauSeq.lim_const]
      map_add' := by
        intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro u t
        change CauSeq.lim
          (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
            (K := K) v s hs hnorm (u + t)) =
          CauSeq.lim
            (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
              (K := K) v s hs hnorm u) +
          CauSeq.lim
            (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
              (K := K) v s hs hnorm t)
        rw [ostrowski_ratCauSeqMapWithAbs_add_of_real_rpow,
          ← CauSeq.lim_add]
      map_mul' := by
        intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro u t
        change CauSeq.lim
          (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
            (K := K) v s hs hnorm (u * t)) =
          CauSeq.lim
            (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
              (K := K) v s hs hnorm u) *
          CauSeq.lim
            (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
              (K := K) v s hs hnorm t)
        rw [ostrowski_ratCauSeqMapWithAbs_mul_of_real_rpow,
          ← CauSeq.lim_mul_lim] }

/-- The non-normalized closure-of-`ℚ` map transported to the Cauchy model of
the real numbers. -/
 noncomputable def ostrowski_realEmbedding_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    ℝ →+* WithAbs v :=
  (ostrowski_ratCauSeqCompletionEmbedding_of_real_rpow
    (K := K) v hcomplete s hs hnorm).comp Real.ringEquivCauchy.toRingHom

@[simp]
private theorem ostrowski_ratCauSeqCompletionEmbedding_norm_mk_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s)
    (u : CauSeq ℚ (abs : ℚ → ℚ)) :
    ‖ostrowski_ratCauSeqCompletionEmbedding_of_real_rpow
      (K := K) v hcomplete s hs hnorm (CauSeq.Completion.mk u)‖ =
      ‖Real.mk u‖ ^ s := by
  let : CauSeq.IsComplete (WithAbs v) (norm : WithAbs v → ℝ) :=
    ostrowski_cauSeq_isComplete_withAbs_of_complete v hcomplete
  change ‖CauSeq.lim
      (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
        (K := K) v s hs hnorm u)‖ = ‖Real.mk u‖ ^ s
  have hK :
      Tendsto
        (fun n =>
          ‖ostrowski_ratCauSeqMapWithAbs_of_real_rpow
            (K := K) v s hs hnorm u n‖)
        atTop
        (nhds ‖CauSeq.lim
          (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
            (K := K) v s hs hnorm u)‖) :=
    tendsto_norm.comp
      (CauSeq.tendsto_limit
        (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
          (K := K) v s hs hnorm u))
  have hK' :
      Tendsto (fun n => ‖(u n : ℝ)‖ ^ s) atTop
        (nhds ‖CauSeq.lim
          (ostrowski_ratCauSeqMapWithAbs_of_real_rpow
            (K := K) v s hs hnorm u)‖) := by
    convert hK using 1
    ext n
    change ‖(u n : ℝ)‖ ^ s = ‖Rat.castHom (WithAbs v) (u n)‖
    exact (ostrowski_ratCast_withAbs_norm_eq_of_real_rpow
      (K := K) v s hnorm (u n)).symm
  have hRnorm :
      Tendsto (fun n => ‖(u n : ℝ)‖) atTop (nhds ‖Real.mk u‖) :=
    tendsto_norm.comp (ostrowski_real_mk_tendsto_ratCauSeq u)
  have hR :
      Tendsto (fun n => ‖(u n : ℝ)‖ ^ s) atTop (nhds (‖Real.mk u‖ ^ s)) :=
    hRnorm.rpow_const (Or.inr hs.le)
  exact tendsto_nhds_unique hK' hR

private theorem ostrowski_realEmbedding_norm_eq_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s)
    (r : ℝ) :
    ‖ostrowski_realEmbedding_of_real_rpow
      (K := K) v hcomplete s hs hnorm r‖ = ‖r‖ ^ s := by
  induction r using Real.ind_mk with
  | h u =>
      change ‖ostrowski_ratCauSeqCompletionEmbedding_of_real_rpow
        (K := K) v hcomplete s hs hnorm (CauSeq.Completion.mk u)‖ =
        ‖Real.mk u‖ ^ s
      exact ostrowski_ratCauSeqCompletionEmbedding_norm_mk_of_real_rpow
        (K := K) v hcomplete s hs hnorm u

/-- Algebra package for the embedded copy of `ℝ` obtained from the
non-normalized completion-of-`ℚ` construction.  Its scalar norm is
`‖algebraMap r‖ = ‖r‖^s`, not the usual `NormedAlgebra` scalar norm when
`s < 1`. -/
@[reducible]
 noncomputable def ostrowski_realAlgebra_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    Algebra ℝ (WithAbs v) :=
  (ostrowski_realEmbedding_of_real_rpow
    (K := K) v hcomplete s hs hnorm).toAlgebra

private theorem ostrowski_realAlgebra_norm_algebraMap_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    letI : Algebra ℝ (WithAbs v) :=
      ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
    ∀ r : ℝ, ‖algebraMap ℝ (WithAbs v) r‖ = ‖r‖ ^ s := by
  let : Algebra ℝ (WithAbs v) :=
    ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
  intro r
  change ‖ostrowski_realEmbedding_of_real_rpow
    (K := K) v hcomplete s hs hnorm r‖ = ‖r‖ ^ s
  exact ostrowski_realEmbedding_norm_eq_of_real_rpow
    (K := K) v hcomplete s hs hnorm r

section RealRpowGelfandMazur

open Polynomial
open Bornology Filter Set Topology

variable {F : Type*} [NormedField F] [Algebra ℝ F]

/-- If the scalar embedding has norm `‖r‖^s` with `s > 0`, it is continuous.
This replaces the usual `NormedAlgebra` continuity in the non-normalized
Ostrowski step. -/
private theorem ostrowski_continuous_algebraMap_of_real_rpow
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s) :
    Continuous (algebraMap ℝ F) := by
  rw [Metric.continuous_iff]
  intro r ε hε
  obtain ⟨δ, hδ0, hδε⟩ := ostrowski_exists_rat_pos_rpow_lt hs hε
  refine ⟨(δ : ℝ), by exact_mod_cast hδ0, fun y hy => ?_⟩
  have hdist : ‖y - r‖ < (δ : ℝ) := by
    simpa [Real.dist_eq, dist_eq_norm] using hy
  have hpow : ‖y - r‖ ^ s < (δ : ℝ) ^ s :=
    Real.rpow_lt_rpow (norm_nonneg _) hdist hs
  calc
    dist (algebraMap ℝ F y) (algebraMap ℝ F r)
        = ‖algebraMap ℝ F (y - r)‖ := by
          rw [dist_eq_norm, map_sub]
    _ = ‖y - r‖ ^ s := hnorm (y - r)
    _ < ε := hpow.trans hδε

private theorem ostrowski_tendsto_norm_rpow_cobounded_atTop
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ => ‖r‖ ^ s) (cobounded ℝ) atTop :=
  (tendsto_rpow_atTop hs).comp tendsto_norm_cobounded_atTop

private theorem ostrowski_tendsto_norm_rpow_fst_atTop
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun y : ℝ × ℝ => ‖y.1‖ ^ s) (cobounded ℝ ×ˢ ⊤) atTop :=
  (tendsto_rpow_atTop hs).comp
    (by
      rw [tendsto_norm_atTop_iff_cobounded]
      exact tendsto_fst)

private theorem ostrowski_tendsto_norm_rpow_snd_atTop
    {s : ℝ} (hs : 0 < s) (S : Set ℝ) :
    Tendsto (fun y : ℝ × ℝ => ‖y.2‖ ^ s) (𝓟 S ×ˢ cobounded ℝ) atTop :=
  (tendsto_rpow_atTop hs).comp
    (by
      rw [tendsto_norm_atTop_iff_cobounded]
      exact tendsto_snd)

/-- The quadratic test function from the real Gelfand-Mazur proof, written
without assuming a usual `NormedAlgebra ℝ F` structure. -/
 abbrev ostrowski_realRpowPhi (x : F) (u : ℝ × ℝ) : F :=
  x ^ 2 - algebraMap ℝ F u.1 * x + algebraMap ℝ F u.2

private theorem ostrowski_continuous_realRpowPhi
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (x : F) :
    Continuous (ostrowski_realRpowPhi (F := F) x) := by
  have hcont_alg : Continuous (algebraMap ℝ F) :=
    ostrowski_continuous_algebraMap_of_real_rpow
      (F := F) hs hnorm
  exact ((continuous_const.pow 2).sub
    ((hcont_alg.comp continuous_fst).mul continuous_const)).add
      (hcont_alg.comp continuous_snd)

private theorem ostrowski_aeval_eq_realRpowPhi
    (x : F) (u : ℝ × ℝ) :
    aeval x (X ^ 2 - C u.1 * X + C u.2) =
      ostrowski_realRpowPhi (F := F) x u := by
  simp [ostrowski_realRpowPhi]

/-- The connectedness estimate used in the real Gelfand-Mazur argument. -/
private theorem ostrowski_norm_eq_of_isMinOn_of_forall_le
    {X E : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [SeminormedAddCommGroup E] {f : X → E} {M : ℝ} {x : X}
    (hM : 0 < M) (hx : ‖f x‖ = M) (h : IsMinOn (‖f ·‖) univ x)
    (hf : Continuous f)
    (H : ∀ {y} z, ‖f y‖ = M →
      ∀ n > 0, ‖f z‖ ≤ M * (1 + (‖f z - f y‖ / M) ^ n))
    (y : X) :
    ‖f y‖ = M := by
  suffices {y | ‖f y‖ = M} = univ by
    simpa only [← this, hx] using! mem_univ y
  refine IsClopen.eq_univ ⟨isClosed_eq (by fun_prop) (by fun_prop), ?_⟩
    (nonempty_of_mem hx)
  rw [isOpen_iff_eventually]
  intro w hw
  filter_upwards [mem_map.mp <| hf.tendsto w (Metric.ball_mem_nhds (f w) hM)] with u hu
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, ← div_lt_one₀ hM] at hu
  refine le_antisymm ?_ (hx ▸ isMinOn_univ_iff.mp h u)
  suffices Tendsto
      (fun n : ℕ => M * (1 + (‖f u - f w‖ / M) ^ n))
      atTop (𝓝 (M * (1 + 0))) by
    refine ge_of_tendsto (by simpa) ?_
    filter_upwards [Ioi_mem_atTop 0] with n hn
    exact H u hw n hn
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu
    |>.const_add 1 |>.const_mul M

/-- A lower bound for values of even-degree monic polynomials at `x`, assuming
the quadratic test function has lower bound `M`. -/
private theorem ostrowski_le_aeval_of_isMonicOfDegree_real_rpow
    {x : F} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z : ℝ × ℝ, M ≤ ‖ostrowski_realRpowPhi (F := F) x z‖)
    {p : ℝ[X]} {n : ℕ} (hp : IsMonicOfDegree p (2 * n)) :
    M ^ n ≤ ‖aeval x p‖ := by
  induction n generalizing p with
  | zero => simp_all
  | succ n ih =>
      rw [mul_add, mul_one] at hp
      obtain ⟨f₁, f₂, hf₁, hf₂, H⟩ :=
        hp.eq_isMonicOfDegree_two_mul_isMonicOfDegree
      obtain ⟨a, b, hab⟩ := isMonicOfDegree_two_iff'.mp hf₁
      rw [H, aeval_mul, norm_mul, mul_comm, pow_succ, hab,
        ostrowski_aeval_eq_realRpowPhi (F := F) x (a, b)]
      exact mul_le_mul (ih hf₂) (h (a, b)) hM (norm_nonneg _)

/-- If the quadratic test function has a positive minimum, then its norm is
constant.  This is the algebraic part of the real Gelfand-Mazur proof and does
not need the usual `NormedAlgebra` inequality. -/
private theorem ostrowski_norm_realRpowPhi_eq_of_isMinOn
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    {x : F} {z : ℝ × ℝ}
    (h : IsMinOn (‖ostrowski_realRpowPhi (F := F) x ·‖) univ z)
    (H : ‖ostrowski_realRpowPhi (F := F) x z‖ ≠ 0)
    (w : ℝ × ℝ) :
    ‖ostrowski_realRpowPhi (F := F) x w‖ =
      ‖ostrowski_realRpowPhi (F := F) x z‖ := by
  set M : ℝ := ‖ostrowski_realRpowPhi (F := F) x z‖ with hM
  have hM₀ : 0 < M := by positivity
  refine ostrowski_norm_eq_of_isMinOn_of_forall_le
    hM₀ hM.symm h
    (ostrowski_continuous_realRpowPhi (F := F) hs hnorm x)
    (fun {w} u hw n hn => ?_) w
  have HH :
      M * (1 + (‖ostrowski_realRpowPhi (F := F) x u -
        ostrowski_realRpowPhi (F := F) x w‖ / M) ^ n) =
        (M ^ n + ‖ostrowski_realRpowPhi (F := F) x u -
          ostrowski_realRpowPhi (F := F) x w‖ ^ n) / M ^ (n - 1) := by
    simp only [field, div_pow, ← pow_succ', Nat.sub_add_cancel hn]
  rw [HH, le_div_iff₀ (by positivity)]
  clear HH
  let q (y : ℝ × ℝ) : ℝ[X] := X ^ 2 - C y.1 * X + C y.2
  have hq (y : ℝ × ℝ) : IsMonicOfDegree (q y) 2 :=
    isMonicOfDegree_sub_add_two ..
  have hsub : q w - q u = (C u.1 - C w.1) * X + C w.2 - C u.2 := by
    simp only [q]
    ring
  have hdvd : q u ∣ q w ^ n - (q w - q u) ^ n := by
    nth_rewrite 1 [← sub_sub_self (q w) (q u)]
    exact sub_dvd_pow_sub_pow ..
  have H' : ((q w - q u) ^ n).natDegree < 2 * n := by
    rw [hsub]
    compute_degree
    grind
  obtain ⟨p, hp, hrel⟩ :=
    ((hq w).pow n).of_dvd_sub (by grind) (hq u) H' hdvd
  clear H' hdvd hsub
  rw [show 2 * n - 2 = 2 * (n - 1) by grind] at hp
  grw [ostrowski_le_aeval_of_isMonicOfDegree_real_rpow
    (F := F) hM₀.le (isMinOn_univ_iff.mp h) hp]
  rw [← sub_eq_iff_eq_add, eq_comm, mul_comm] at hrel
  apply_fun (‖aeval x ·‖) at hrel
  rw [map_mul, norm_mul, map_sub,
    ostrowski_aeval_eq_realRpowPhi (F := F) x u] at hrel
  rw [hrel, norm_sub_rev (ostrowski_realRpowPhi (F := F) x u)]
  exact (norm_sub_le ..).trans <| by
    simp [q, ostrowski_aeval_eq_realRpowPhi, hw]

/-- The one-variable minimization input for the non-normalized real
Gelfand-Mazur proof. -/
private theorem ostrowski_exists_isMinOn_norm_sub_algebraMap_of_real_rpow
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (x : F) :
    ∃ z : ℝ, IsMinOn (fun r : ℝ => ‖x - algebraMap ℝ F r‖) univ z := by
  have hcont_alg : Continuous (algebraMap ℝ F) :=
    ostrowski_continuous_algebraMap_of_real_rpow
      (F := F) hs hnorm
  have htend :
      Tendsto (fun r : ℝ => ‖x - algebraMap ℝ F r‖)
        (cobounded ℝ) atTop := by
    have hbase :
        Tendsto (fun r : ℝ => ‖r‖ ^ s - ‖x‖)
          (cobounded ℝ) atTop :=
      tendsto_atTop_add_const_right _ _
        (ostrowski_tendsto_norm_rpow_cobounded_atTop hs)
    refine tendsto_atTop_mono' _ ?_ hbase
    filter_upwards with r
    calc
      ‖r‖ ^ s - ‖x‖ = ‖algebraMap ℝ F r‖ - ‖x‖ := by
        rw [hnorm r]
      _ ≤ ‖algebraMap ℝ F r - x‖ := norm_sub_norm_le _ _
      _ = ‖x - algebraMap ℝ F r‖ := by rw [norm_sub_rev]
  simp only [isMinOn_univ_iff]
  refine (show Continuous fun r : ℝ => ‖x - algebraMap ℝ F r‖ from
    (continuous_const.sub hcont_alg).norm).exists_forall_le_of_isBounded 0 ?_
  simpa [isBounded_def, compl_ofPred, Ioi]
    using htend (Ioi_mem_atTop ‖x - algebraMap ℝ F (0 : ℝ)‖)

/-- The quadratic test function is cobounded under the scalar norm
`‖algebraMap r‖ = ‖r‖^s`. -/
private theorem ostrowski_tendsto_realRpowPhi_cobounded
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    {x : F} {c : ℝ} (hc₀ : 0 < c)
    (hbd : ∀ r : ℝ, c ≤ ‖x - algebraMap ℝ F r‖) :
    Tendsto (ostrowski_realRpowPhi (F := F) x ·)
      (cobounded (ℝ × ℝ)) (cobounded F) := by
  simp_rw [ostrowski_realRpowPhi, sub_add]
  refine tendsto_const_sub_cobounded _ |>.comp ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine Tendsto.coprod_of_prod_top_right (α := ℝ) (fun S hS => ?_) ?_
  · rw [← isCobounded_def, ← isBounded_compl_iff] at hS
    obtain ⟨M, hM_pos, hM⟩ : ∃ M > 0, ∀ y ∈ Sᶜ, ‖y‖ ≤ M :=
      hS.exists_pos_norm_le
    suffices Tendsto
        (fun y : ℝ × ℝ => ‖y.2‖ ^ s - M ^ s * ‖x‖)
        (𝓟 Sᶜ ×ˢ cobounded ℝ) atTop by
      refine tendsto_atTop_mono' _ ?_ this
      filter_upwards [prod_mem_prod (mem_principal_self Sᶜ) univ_mem] with y hy
      rw [norm_sub_rev]
      refine le_trans ?_ (norm_sub_norm_le ..)
      have hy₁_le : ‖y.1‖ ≤ M := hM _ (Set.mem_prod.mp hy).1
      have hy₁_pow : ‖y.1‖ ^ s ≤ M ^ s :=
        Real.rpow_le_rpow (norm_nonneg _) hy₁_le hs.le
      calc
        ‖algebraMap ℝ F y.2‖ - ‖algebraMap ℝ F y.1 * x‖
            = ‖y.2‖ ^ s - ‖y.1‖ ^ s * ‖x‖ := by
              rw [hnorm y.2, norm_mul, hnorm y.1]
        _ ≥ ‖y.2‖ ^ s - M ^ s * ‖x‖ := by
              gcongr
    exact tendsto_atTop_add_const_right _ _
      (ostrowski_tendsto_norm_rpow_snd_atTop hs Sᶜ)
  · suffices Tendsto (fun y : ℝ × ℝ => ‖y.1‖ ^ s * c)
        (cobounded ℝ ×ˢ ⊤) atTop by
      refine tendsto_atTop_mono' _ ?_ this
      filter_upwards [prod_mem_prod (isBounded_singleton (x := 0)) univ_mem] with y hy
      have hy₁_ne : y.1 ≠ 0 := by
        simpa using (Set.mem_prod.mp hy).1
      calc
        ‖y.1‖ ^ s * c
            ≤ ‖y.1‖ ^ s * ‖x - algebraMap ℝ F (y.1⁻¹ * y.2)‖ := by
              gcongr
              exact hbd _
        _ = ‖algebraMap ℝ F y.1‖ *
              ‖x - algebraMap ℝ F (y.1⁻¹ * y.2)‖ := by
              rw [hnorm y.1]
        _ = ‖algebraMap ℝ F y.1 *
              (x - algebraMap ℝ F (y.1⁻¹ * y.2))‖ := by
              rw [norm_mul]
        _ = ‖algebraMap ℝ F y.1 * x - algebraMap ℝ F y.2‖ := by
              congr 1
              rw [mul_sub, ← map_mul]
              have hmul : y.1 * (y.1⁻¹ * y.2) = y.2 := by
                field_simp [hy₁_ne]
              rw [hmul]
    simpa [mul_comm] using
      Tendsto.const_mul_atTop hc₀
        (ostrowski_tendsto_norm_rpow_fst_atTop hs)

/-- The norm of the non-normalized quadratic test function attains a minimum. -/
private theorem ostrowski_exists_isMinOn_norm_realRpowPhi
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (x : F) :
    ∃ z : ℝ × ℝ,
      IsMinOn (‖ostrowski_realRpowPhi (F := F) x ·‖) univ z := by
  obtain ⟨u, hu⟩ :=
    ostrowski_exists_isMinOn_norm_sub_algebraMap_of_real_rpow
      (F := F) hs hnorm x
  rcases eq_or_lt_of_le (norm_nonneg (x - algebraMap ℝ F u)) with hc₀ | hc₀
  · rw [eq_comm, norm_eq_zero, sub_eq_zero] at hc₀
    exact ⟨(u, 0), fun y => by
      simp [ostrowski_realRpowPhi, hc₀, sq]⟩
  · simp only [isMinOn_univ_iff] at hu ⊢
    refine (ostrowski_continuous_realRpowPhi (F := F) hs hnorm x).norm
      |>.exists_forall_le_of_isBounded (0, 0) ?_
    simpa [isBounded_def, compl_ofPred, Ioi]
      using tendsto_norm_cobounded_atTop.comp
        (ostrowski_tendsto_realRpowPhi_cobounded
          (F := F) hs hnorm hc₀ hu)
        (Ioi_mem_atTop ‖ostrowski_realRpowPhi (F := F) x (0, 0)‖)

/-- Non-normalized real Gelfand-Mazur core: every element is quadratic over the
embedded real line when scalar norms are `‖r‖^s`. -/
private theorem ostrowski_exists_isMonicOfDegree_two_and_aeval_eq_zero_real_rpow
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (x : F) :
    ∃ p : ℝ[X], IsMonicOfDegree p 2 ∧ aeval x p = 0 := by
  obtain ⟨z, h⟩ :=
    ostrowski_exists_isMinOn_norm_realRpowPhi (F := F) hs hnorm x
  suffices ostrowski_realRpowPhi (F := F) x z = 0 from
    ⟨_, isMonicOfDegree_sub_add_two z.1 z.2, by
      rwa [ostrowski_aeval_eq_realRpowPhi]⟩
  by_contra! H
  set M := ‖ostrowski_realRpowPhi (F := F) x z‖
  have h' (r : ℝ) : √M ≤ ‖x - algebraMap ℝ F r‖ := by
    rw [← sq_le_sq₀ M.sqrt_nonneg (norm_nonneg _),
      Real.sq_sqrt (norm_nonneg _), ← norm_pow,
      Commute.sub_sq <| (Algebra.commutes r x).symm]
    have hcomm : x * algebraMap ℝ F r = algebraMap ℝ F r * x :=
      (Algebra.commutes r x).symm
    convert! isMinOn_univ_iff.mp h (2 * r, r ^ 2) using 4 <;>
      simp [two_mul, add_mul, sq, hcomm]
  have htend := tendsto_norm_atTop_iff_cobounded.mpr <|
    ostrowski_tendsto_realRpowPhi_cobounded
      (F := F) hs hnorm (by positivity) h'
  simp only [ostrowski_norm_realRpowPhi_eq_of_isMinOn
    (F := F) hs hnorm h (norm_ne_zero_iff.mpr H)] at htend
  exact Filter.not_tendsto_const_atTop _ _ htend

/-- Non-normalized real Gelfand-Mazur: scalar norm `‖r‖^s` is enough for the
usual algebraic classification by `ℝ` or `ℂ`. -/
private theorem ostrowski_gelfandMazur_of_real_rpow_scalar
    (F : Type*) [NormedField F] [Algebra ℝ F]
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s) :
    Nonempty (F ≃ₐ[ℝ] ℝ) ∨ Nonempty (F ≃ₐ[ℝ] ℂ) := by
  have : Algebra.IsAlgebraic ℝ F := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp, hpx⟩ :=
      ostrowski_exists_isMonicOfDegree_two_and_aeval_eq_zero_real_rpow
        (F := F) hs hnorm x
    exact ⟨p, hp.ne_zero, hpx⟩
  exact _root_.Real.nonempty_algEquiv_or F

end RealRpowGelfandMazur

private theorem ostrowski_gelfandMazur_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    letI : Algebra ℝ (WithAbs v) :=
      ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
    Nonempty (WithAbs v ≃ₐ[ℝ] ℝ) ∨
      Nonempty (WithAbs v ≃ₐ[ℝ] ℂ) := by
  let : Algebra ℝ (WithAbs v) :=
    ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
  exact ostrowski_gelfandMazur_of_real_rpow_scalar (WithAbs v) hs
    (ostrowski_realAlgebra_norm_algebraMap_of_real_rpow
      (K := K) v hcomplete s hs hnorm)

private theorem ostrowski_realAlgEquiv_norm_eq_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    letI : Algebra ℝ (WithAbs v) :=
      ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
    ∀ (e : WithAbs v ≃ₐ[ℝ] ℝ) (x : WithAbs v),
      ‖x‖ = ‖e x‖ ^ s := by
  let : Algebra ℝ (WithAbs v) :=
    ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
  intro e x
  have hx : x = algebraMap ℝ (WithAbs v) (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℝ (WithAbs v) (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx]
  simp only [AlgEquiv.commutes, Algebra.algebraMap_self_apply]
  exact ostrowski_realAlgebra_norm_algebraMap_of_real_rpow
    (K := K) v hcomplete s hs hnorm (e x)

private theorem ostrowski_realBranch_abs_eq_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    letI : Algebra ℝ (WithAbs v) :=
      ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
    ∀ (e : WithAbs v ≃ₐ[ℝ] ℝ) (x : K),
      v x = ‖e ((WithAbs.equiv v).symm x)‖ ^ s := by
  let : Algebra ℝ (WithAbs v) :=
    ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
  intro e x
  change ‖((WithAbs.equiv v).symm x : WithAbs v)‖ =
    ‖e ((WithAbs.equiv v).symm x)‖ ^ s
  exact ostrowski_realAlgEquiv_norm_eq_of_real_rpow
    (K := K) v hcomplete s hs hnorm e ((WithAbs.equiv v).symm x)

end AbsoluteValue

namespace AlgEquiv

private theorem norm_symm_I_eq_one
    {F : Type*} [NormedField F] [Algebra ℝ F]
    (e : F ≃ₐ[ℝ] ℂ) :
    ‖e.symm Complex.I‖ = 1 := by
  have hsq : (e.symm Complex.I : F) ^ 2 = -1 := by
    apply e.injective
    simp [Complex.I_sq]
  have hsqnorm : ‖e.symm Complex.I‖ ^ 2 = (1 : ℝ) := by
    calc
      ‖e.symm Complex.I‖ ^ 2 = ‖(e.symm Complex.I : F) ^ 2‖ := by simp
      _ = ‖(-1 : F)‖ := by rw [hsq]
      _ = 1 := by simp
  nlinarith [norm_nonneg (e.symm Complex.I),
    sq_nonneg (‖e.symm Complex.I‖ - 1), hsqnorm]

private theorem norm_symm_le_re_add_im_rpow
    {F : Type*} [NormedField F] [Algebra ℝ F]
    {s : ℝ}
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (e : F ≃ₐ[ℝ] ℂ) (z : ℂ) :
    ‖e.symm z‖ ≤ ‖z.re‖ ^ s + ‖z.im‖ ^ s := by
  let j : F := e.symm Complex.I
  have hj : ‖j‖ = 1 :=
    norm_symm_I_eq_one e
  have hzdecomp :
      e.symm z = algebraMap ℝ F z.re + algebraMap ℝ F z.im * j := by
    apply e.injective
    simp [j, Complex.re_add_im]
  calc
    ‖e.symm z‖ =
        ‖algebraMap ℝ F z.re + algebraMap ℝ F z.im * j‖ := by
          rw [hzdecomp]
    _ ≤ ‖algebraMap ℝ F z.re‖ + ‖algebraMap ℝ F z.im * j‖ :=
        norm_add_le _ _
    _ = ‖z.re‖ ^ s + ‖z.im‖ ^ s := by
        rw [norm_mul, hnorm z.re, hnorm z.im, hj, mul_one]

private theorem norm_symm_le_one_of_norm_eq_one
    {F : Type*} [NormedField F] [Algebra ℝ F]
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (e : F ≃ₐ[ℝ] ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖e.symm z‖ ≤ 1 := by
  by_contra hnot
  have hlt : 1 < ‖e.symm z‖ := lt_of_not_ge hnot
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 : ℝ) hlt
  have hbound : ‖e.symm z‖ ^ n ≤ (2 : ℝ) := by
    calc
      ‖e.symm z‖ ^ n = ‖(e.symm z : F) ^ n‖ := by simp
      _ = ‖e.symm (z ^ n)‖ := by
          congr 1
          exact (map_pow e.symm z n).symm
      _ ≤ ‖(z ^ n).re‖ ^ s + ‖(z ^ n).im‖ ^ s :=
          norm_symm_le_re_add_im_rpow hnorm e (z ^ n)
      _ ≤ 1 + 1 := by
          have hzpow : ‖z ^ n‖ = (1 : ℝ) := by
            rw [norm_pow, hz, one_pow]
          have hre : ‖(z ^ n).re‖ ≤ (1 : ℝ) := by
            rw [Real.norm_eq_abs]
            exact (Complex.abs_re_le_norm (z ^ n)).trans_eq hzpow
          have him : ‖(z ^ n).im‖ ≤ (1 : ℝ) := by
            rw [Real.norm_eq_abs]
            exact (Complex.abs_im_le_norm (z ^ n)).trans_eq hzpow
          have hre_pow : ‖(z ^ n).re‖ ^ s ≤ (1 : ℝ) :=
            by simpa using
              Real.rpow_le_rpow (norm_nonneg _) hre hs.le
          have him_pow : ‖(z ^ n).im‖ ^ s ≤ (1 : ℝ) :=
            by simpa using
              Real.rpow_le_rpow (norm_nonneg _) him hs.le
          linarith
      _ = 2 := by norm_num
  exact not_lt_of_ge hbound hn

private theorem norm_symm_eq_one_of_norm_eq_one
    {F : Type*} [NormedField F] [Algebra ℝ F]
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (e : F ≃ₐ[ℝ] ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖e.symm z‖ = 1 := by
  have hle : ‖e.symm z‖ ≤ 1 :=
    norm_symm_le_one_of_norm_eq_one
      hs hnorm e hz
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hle_inv : ‖e.symm z⁻¹‖ ≤ 1 := by
    exact norm_symm_le_one_of_norm_eq_one
      hs hnorm e (by simp [norm_inv, hz])
  have hprod : ‖e.symm z‖ * ‖e.symm z⁻¹‖ = 1 := by
    calc
      ‖e.symm z‖ * ‖e.symm z⁻¹‖ =
          ‖(e.symm z : F) * e.symm z⁻¹‖ := by
            rw [norm_mul]
      _ = ‖(1 : F)‖ := by
          congr 1
          rw [← map_mul]
          simp [hz0]
      _ = 1 := by simp
  have hpos_inv : 0 < ‖e.symm z⁻¹‖ := norm_pos_iff.mpr (by
    intro h
    apply hz0
    simpa using congrArg e h)
  have hge : 1 ≤ ‖e.symm z‖ := by
    nlinarith [hprod, hle_inv, hpos_inv]
  exact le_antisymm hle hge

/-- A real-algebra equivalence with ℂ determines the norm from its restriction to ℝ. -/
theorem norm_symm_apply_eq_norm_rpow
    {F : Type*} [NormedField F] [Algebra ℝ F]
    {s : ℝ} (hs : 0 < s)
    (hnorm : ∀ r : ℝ, ‖algebraMap ℝ F r‖ = ‖r‖ ^ s)
    (e : F ≃ₐ[ℝ] ℂ) (z : ℂ) :
    ‖e.symm z‖ = ‖z‖ ^ s := by
  by_cases hz0 : z = 0
  · simp [hz0, hs.ne']
  · let r : ℝ := ‖z‖
    have hr_pos : 0 < r := by
      simpa [r] using norm_pos_iff.mpr hz0
    let u : ℂ := (r⁻¹ : ℂ) * z
    have hu_norm : ‖u‖ = 1 := by
      simp [u, r, hr_pos.ne']
    have hz_decomp : z = (r : ℂ) * u := by
      simp [u, r, hr_pos.ne']
    calc
      ‖e.symm z‖ = ‖e.symm ((r : ℂ) * u)‖ := by rw [hz_decomp]
      _ = ‖algebraMap ℝ F r * e.symm u‖ := by
          congr 1
          rw [map_mul]
          congr 1
          exact AlgEquiv.commutes e.symm r
      _ = ‖z‖ ^ s := by
          rw [norm_mul, hnorm r,
            norm_symm_eq_one_of_norm_eq_one
              hs hnorm e hu_norm, mul_one]
          simp [r]

end AlgEquiv

namespace AbsoluteValue

private theorem ostrowski_complexAlgEquiv_norm_eq_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    letI : Algebra ℝ (WithAbs v) :=
      ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
    ∀ (e : WithAbs v ≃ₐ[ℝ] ℂ) (x : WithAbs v),
      ‖x‖ = ‖e x‖ ^ s := by
  let : Algebra ℝ (WithAbs v) :=
    ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
  intro e x
  calc
    ‖x‖ = ‖e.symm (e x)‖ := by simp
    _ = ‖e x‖ ^ s :=
        AlgEquiv.norm_symm_apply_eq_norm_rpow hs
          (ostrowski_realAlgebra_norm_algebraMap_of_real_rpow
            (K := K) v hcomplete s hs hnorm) e (e x)

private theorem ostrowski_complexBranch_abs_eq_of_real_rpow
    {K : Type*} [Field K] [CharZero K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (s : ℝ) (hs : 0 < s)
    (hnorm : ∀ q : ℚ,
      ostrowski_restrictRatAbsoluteValue (K := K) v q =
        Rat.AbsoluteValue.real q ^ s) :
    letI : Algebra ℝ (WithAbs v) :=
      ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
    ∀ (e : WithAbs v ≃ₐ[ℝ] ℂ) (x : K),
      v x = ‖e ((WithAbs.equiv v).symm x)‖ ^ s := by
  let : Algebra ℝ (WithAbs v) :=
    ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
  intro e x
  change ‖((WithAbs.equiv v).symm x : WithAbs v)‖ =
    ‖e ((WithAbs.equiv v).symm x)‖ ^ s
  exact ostrowski_complexAlgEquiv_norm_eq_of_real_rpow
    (K := K) v hcomplete s hs hnorm e ((WithAbs.equiv v).symm x)

/-- Ostrowski classification for complete archimedean absolute values.
A field complete for an archimedean absolute value is isomorphic to ℝ or
ℂ, and the original absolute value is the standard one transported through
that isomorphism and raised to a fixed exponent `s ∈ (0,1]`. -/
theorem ostrowski_of_complete
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    letI : CharZero K := charZero_of_not_isNonarchimedean v harch
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ((∃ σ : K ≃+* ℝ, ∀ a : K, v a = ‖σ a‖ ^ s) ∨
        (∃ σ : K ≃+* ℂ, ∀ a : K, v a = ‖σ a‖ ^ s)) := by
  let : CharZero K := charZero_of_not_isNonarchimedean v harch
  obtain ⟨s, hs, hs_le, hnorm⟩ :=
    ostrowski_restrictRat_exists_real_rpow_eq_of_not_isNonarchimedean
      (K := K) v harch
  refine ⟨s, hs, hs_le, ?_⟩
  let : Algebra ℝ (WithAbs v) :=
    ostrowski_realAlgebra_of_real_rpow (K := K) v hcomplete s hs hnorm
  rcases ostrowski_gelfandMazur_of_real_rpow
      (K := K) v hcomplete s hs hnorm with hreal | hcomplex
  · rcases hreal with ⟨e⟩
    left
    let σ : K ≃+* ℝ := (WithAbs.equiv v).symm.trans e.toRingEquiv
    refine ⟨σ, fun a => ?_⟩
    change v a = ‖e ((WithAbs.equiv v).symm a)‖ ^ s
    exact ostrowski_realBranch_abs_eq_of_real_rpow
      (K := K) v hcomplete s hs hnorm e a
  · rcases hcomplex with ⟨e⟩
    right
    let σ : K ≃+* ℂ := (WithAbs.equiv v).symm.trans e.toRingEquiv
    refine ⟨σ, fun a => ?_⟩
    change v a = ‖e ((WithAbs.equiv v).symm a)‖ ^ s
    exact ostrowski_complexBranch_abs_eq_of_real_rpow
      (K := K) v hcomplete s hs hnorm e a



end AbsoluteValue

end

end
