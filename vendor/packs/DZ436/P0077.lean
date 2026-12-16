-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0055
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.Trunc

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.Series
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Lubin--Tate power series

A Lubin--Tate power series over a chosen valuation ring has zero constant
coefficient, prescribed linear coefficient, and reduces to the residue-field
Frobenius power series. The chosen element is not required to be a uniformizer
in the structure itself, so the coefficient package can be reused independently.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- A Lubin--Tate series with prescribed linear coefficient π.

The first two fields specify the constant and linear terms. The final field
specifies coefficientwise reduction to the residue-field Frobenius series. -/
structure LubinTateSeries
    (F : LocalField.{u, v} K) (π : F.valuationSubring) where
  /-- The underlying one-variable formal power series over `O_K`. -/
  toPowerSeries : PowerSeries F.valuationSubring
  /-- The constant coefficient of a Lubin--Tate series vanishes. -/
  constantCoeff_eq_zero :
    PowerSeries.constantCoeff toPowerSeries = 0
  /-- The linear coefficient is the chosen element `π`. -/
  coeff_one_eq_uniformizer :
    PowerSeries.coeff 1 toPowerSeries = π
  /-- Reduction to the residue field is the `q`-power Frobenius series. -/
  map_residue_eq_frobenius :
    PowerSeries.map F.residueMap toPowerSeries =
      (PowerSeries.X : PowerSeries F.residueField) ^
        Nat.card F.residueField

attribute [simp] LubinTateSeries.constantCoeff_eq_zero
  LubinTateSeries.coeff_one_eq_uniformizer
  LubinTateSeries.map_residue_eq_frobenius

namespace LubinTateSeries

variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

/-- Two Lubin--Tate series are equal when their underlying power series
are equal. -/
@[ext]
theorem ext {e e' : LubinTateSeries F π}
    (h : e.toPowerSeries = e'.toPowerSeries) : e = e' := by
  cases e
  cases e'
  cases h
  rfl

end LubinTateSeries

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.CoefficientEquation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Coefficient equations for a fixed uniformizer

For a positive degree, the scalar factor 1 - π ^ r is a unit whenever π
is a uniformizer. Consequently the corresponding scalar coefficient equation
has a unique solution in the valuation ring.
-/

noncomputable section

universe u v

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

/-- A chosen uniformizer reduces to zero in the residue field. -/
theorem residueMap_uniformizer_eq_zero
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    F.residueMap π = 0 :=
  (F.toCompleteDVF.residue_eq_zero_iff π).2
    (F.toCompleteDVF.uniformizer_mem_maximalIdeal hπ)

/-- An element reducing to zero is divisible by the chosen uniformizer. -/
theorem uniformizer_dvd_of_residueMap_eq_zero
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {a : F.valuationSubring} (ha : F.residueMap a = 0) :
    π ∣ a := by
  have hmem : a ∈ F.maximalIdeal :=
    (F.toCompleteDVF.residue_eq_zero_iff a).1 ha
  have hspan :
      a ∈ Ideal.span ({π} : Set F.valuationSubring) := by
    simpa [F.toCompleteDVF.maximalIdeal_eq_span_uniformizer hπ] using hmem
  exact Ideal.mem_span_singleton.mp hspan

/-- Every positive power of a uniformizer reduces to zero. -/
theorem residueMap_uniformizer_pow_eq_zero
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {r : ℕ} (hr : r ≠ 0) :
    F.residueMap (π ^ r) = 0 := by
  simp [map_pow, residueMap_uniformizer_eq_zero hπ, hr]

/-- For positive `r`, the factor `1 - pi ^ r` is a unit of `O_K`. -/
theorem isUnit_one_sub_uniformizer_pow
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {r : ℕ} (hr : r ≠ 0) :
    IsUnit (1 - π ^ r) := by
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
  intro hunit
  have hresidue_ne : F.residueMap (π ^ r) ≠ 0 :=
    (F.toCompleteDVF.residue_ne_zero_iff_isUnit (π ^ r)).2 hunit
  exact hresidue_ne (residueMap_uniformizer_pow_eq_zero hπ hr)

/-- Left multiplication by a unit has a unique preimage for every
right-hand side. -/
theorem existsUnique_mul_eq_of_isUnit
    {R : Type*} [CommRing R] {a : R} (ha : IsUnit a) (b : R) :
    ∃! x : R, a * x = b := by
  rcases ha with ⟨u, rfl⟩
  refine ⟨(↑(u⁻¹) : R) * b, by simp, ?_⟩
  intro y hy
  calc
    y = ((↑(u⁻¹) : R) * (u : R)) * y := by simp
    _ = (↑(u⁻¹) : R) * ((u : R) * y) := by rw [mul_assoc]
    _ = (↑(u⁻¹) : R) * b := by rw [hy]

/-- The scalar coefficient equation in positive total degree has a
unique solution in the valuation ring. -/
theorem existsUnique_one_sub_uniformizer_pow_mul_eq
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {r : ℕ} (hr : r ≠ 0) (b : F.valuationSubring) :
    ∃! x : F.valuationSubring, (1 - π ^ r) * x = b :=
  existsUnique_mul_eq_of_isUnit
    (isUnit_one_sub_uniformizer_pow hπ hr) b

end SameUniformizer
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.StandardSeries
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The standard Lubin--Tate series

For a uniformizer `π`, the polynomial power series

`π X + X ^ q`,

where `q` is the cardinality of the residue field, is a Lubin--Tate
series.  This gives the general formal-module construction a canonical
polynomial input without making an equal-characteristic assumption.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}

/-- The polynomial power series `π X + X ^ q`, where `q` is the residue
field cardinality. -/
noncomputable def standardLubinTatePowerSeries
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    PowerSeries F.valuationSubring :=
  PowerSeries.C π * PowerSeries.X +
    PowerSeries.X ^ Nat.card F.residueField

/-- A uniformizer makes `π X + X ^ q` into a Lubin--Tate series. -/
noncomputable def standardLubinTateSeries
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    LubinTateSeries F π where
  toPowerSeries := standardLubinTatePowerSeries F π
  constantCoeff_eq_zero := by
    have hq0 : Nat.card F.residueField ≠ 0 :=
      Nat.ne_of_gt (lt_trans Nat.zero_lt_one
        (Finite.one_lt_card (α := F.residueField)))
    simp [standardLubinTatePowerSeries, hq0]
  coeff_one_eq_uniformizer := by
    have hq : 1 ≠ Nat.card F.residueField :=
      (Finite.one_lt_card (α := F.residueField)).ne
    simp [standardLubinTatePowerSeries, PowerSeries.coeff_X_pow, hq]
  map_residue_eq_frobenius := by
    simp [standardLubinTatePowerSeries,
      SameUniformizer.residueMap_uniformizer_eq_zero hπ]

namespace LubinTateSeries

/-- The underlying series of the standard Lubin--Tate input is literally
`π X + X ^ q`. -/
@[simp]
theorem standardLubinTateSeries_toPowerSeries
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    (standardLubinTateSeries hπ).toPowerSeries =
      standardLubinTatePowerSeries F π :=
  rfl

end LubinTateSeries
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.DivisionPolynomial
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Standard Lubin--Tate division polynomials

For a local field `F` and an element `π` of its valuation ring, this file
packages the polynomial

`f(X) = X ^ q + π * X`,

where `q` is the cardinality of the residue field.  Its compositional iterates
and the factors

`Qₙ(X) = (f^[n](X)) ^ (q - 1) + π`

are defined over the valuation ring itself.  These constructions do not use
an equal-characteristic model.  In particular, they apply unchanged to the
standard Lubin--Tate series over a mixed-characteristic local field.

The factorization

`f^[n+1](X) = f^[n](X) * Qₙ(X)`

is purely polynomial.  No assertion about roots, irreducibility, or finite
Lubin--Tate extensions is made here.
-/

noncomputable section

open scoped Polynomial PowerSeries

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The polynomial `X ^ q + π * X` underlying the standard Lubin--Tate
series. -/
noncomputable def standardLubinTatePolynomial
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    Polynomial F.valuationSubring :=
  Polynomial.X ^ Nat.card F.residueField +
    Polynomial.C π * Polynomial.X

/-- The defining formula for the standard Lubin--Tate polynomial. -/
theorem standardLubinTatePolynomial_formula
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    standardLubinTatePolynomial F π =
      Polynomial.X ^ Nat.card F.residueField +
        Polynomial.C π * Polynomial.X :=
  rfl

/-- Evaluation of the standard polynomial has the expected two-term
formula. -/
@[simp]
theorem standardLubinTatePolynomial_eval
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (x : F.valuationSubring) :
    (standardLubinTatePolynomial F π).eval x =
      x ^ Nat.card F.residueField + π * x := by
  simp [standardLubinTatePolynomial]

/-- Coercing the standard polynomial to a power series gives the standard
Lubin--Tate power series. -/
@[simp]
theorem standardLubinTatePolynomial_toPowerSeries
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    ((standardLubinTatePolynomial F π :
        Polynomial F.valuationSubring) :
      PowerSeries F.valuationSubring) =
        standardLubinTatePowerSeries F π := by
  simp [standardLubinTatePolynomial, standardLubinTatePowerSeries,
    add_comm]

/-- For a uniformizer, coercing the standard polynomial gives the underlying
series of the bundled standard Lubin--Tate input. -/
@[simp]
theorem standardLubinTatePolynomial_toPowerSeries_eq_series
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    ((standardLubinTatePolynomial F π :
        Polynomial F.valuationSubring) :
      PowerSeries F.valuationSubring) =
        (standardLubinTateSeries hπ).toPowerSeries := by
  rw [standardLubinTatePolynomial_toPowerSeries,
    LubinTateSeries.standardLubinTateSeries_toPowerSeries]

/-- The standard Lubin--Tate polynomial has degree `q`. -/
theorem standardLubinTatePolynomial_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    (standardLubinTatePolynomial F π).natDegree =
      Nat.card F.residueField := by
  rw [standardLubinTatePolynomial]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow _
  · rw [Polynomial.natDegree_X_pow]
    calc
      (Polynomial.C π * Polynomial.X).natDegree ≤ 1 := by
        simpa only [pow_one] using
          Polynomial.natDegree_C_mul_X_pow_le π 1
      _ < Nat.card F.residueField :=
        (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- The standard Lubin--Tate polynomial is monic. -/
theorem standardLubinTatePolynomial_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    (standardLubinTatePolynomial F π).Monic := by
  rw [standardLubinTatePolynomial]
  refine (Polynomial.monic_X_pow _).add_of_left ?_
  calc
    (Polynomial.C π * Polynomial.X).degree ≤ 1 :=
      Polynomial.degree_C_mul_X_le π
    _ < (Polynomial.X ^ Nat.card F.residueField :
        Polynomial F.valuationSubring).degree := by
      rw [Polynomial.degree_X_pow]
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- The `n`-fold compositional iterate of the standard polynomial, starting
from `X`. -/
noncomputable def standardLubinTatePolynomialIterate
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial F.valuationSubring :=
  (standardLubinTatePolynomial F π).comp^[n] Polynomial.X

/-- The zeroth compositional iterate is `X`. -/
@[simp]
theorem standardLubinTatePolynomialIterate_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    standardLubinTatePolynomialIterate F π 0 = Polynomial.X := by
  simp [standardLubinTatePolynomialIterate]

/-- A successor iterate is obtained by one further composition with the
standard polynomial. -/
theorem standardLubinTatePolynomialIterate_succ
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePolynomialIterate F π (n + 1) =
      (standardLubinTatePolynomial F π).comp
        (standardLubinTatePolynomialIterate F π n) := by
  rw [standardLubinTatePolynomialIterate,
    Function.iterate_succ_apply']
  rfl

/-- The `n`-fold standard compositional iterate has degree `q ^ n`. -/
theorem standardLubinTatePolynomialIterate_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).natDegree =
      Nat.card F.residueField ^ n := by
  rw [standardLubinTatePolynomialIterate,
    Polynomial.natDegree_iterate_comp,
    standardLubinTatePolynomial_natDegree,
    Polynomial.natDegree_X, mul_one]

/-- Every compositional iterate of the standard polynomial is monic. -/
theorem standardLubinTatePolynomialIterate_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).Monic := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ]
      exact (standardLubinTatePolynomial_monic F π).comp ih
        (by
          rw [standardLubinTatePolynomialIterate_natDegree]
          exact pow_ne_zero n
            (ne_of_gt
              (Nat.zero_lt_one.trans
                (Finite.one_lt_card : 1 < Nat.card F.residueField))))

/-- Every standard compositional iterate vanishes at zero. -/
@[simp]
theorem standardLubinTatePolynomialIterate_eval_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).eval 0 = 0 := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        Polynomial.eval_comp, ih]
      simp [standardLubinTatePolynomial,
        ne_of_gt
          (Nat.zero_lt_one.trans
            (Finite.one_lt_card : 1 < Nat.card F.residueField))]

/-- The primitive quotient polynomial at level `n + 1`. -/
noncomputable def standardLubinTatePrimitivePolynomial
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial F.valuationSubring :=
  standardLubinTatePolynomialIterate F π n ^
      (Nat.card F.residueField - 1) +
    Polynomial.C π

/-- The defining formula for the primitive quotient polynomial. -/
theorem standardLubinTatePrimitivePolynomial_formula
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePrimitivePolynomial F π n =
      standardLubinTatePolynomialIterate F π n ^
          (Nat.card F.residueField - 1) +
        Polynomial.C π :=
  rfl

/-- The primitive quotient polynomial has degree `(q - 1) * q ^ n`. -/
theorem standardLubinTatePrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).natDegree =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  rw [standardLubinTatePrimitivePolynomial]
  have hpos :
      0 < (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
    Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_pow,
      standardLubinTatePolynomialIterate_natDegree]
  · rw [Polynomial.natDegree_pow,
      standardLubinTatePolynomialIterate_natDegree,
      Polynomial.natDegree_C]
    exact hpos

/-- The primitive quotient polynomial is monic. -/
theorem standardLubinTatePrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).Monic := by
  rw [standardLubinTatePrimitivePolynomial]
  let A := standardLubinTatePolynomialIterate F π n
  have hA : A.Monic :=
    standardLubinTatePolynomialIterate_monic F π n
  have hmain :
      (A ^ (Nat.card F.residueField - 1)).Monic :=
    hA.pow _
  refine hmain.add_of_left ?_
  calc
    (Polynomial.C π).degree ≤ 0 :=
      Polynomial.degree_C_le
    _ < (A ^ (Nat.card F.residueField - 1)).degree := by
      rw [Polynomial.degree_eq_natDegree hmain.ne_zero,
        Polynomial.natDegree_pow,
        standardLubinTatePolynomialIterate_natDegree]
      exact_mod_cast Nat.mul_pos
        (Nat.sub_pos_of_lt
          (Finite.one_lt_card : 1 < Nat.card F.residueField))
        (Nat.pow_pos Nat.card_pos)

/-- The constant coefficient of the primitive quotient polynomial is `π`. -/
@[simp]
theorem standardLubinTatePrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).coeff 0 = π := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [standardLubinTatePrimitivePolynomial,
    standardLubinTatePolynomialIterate_eval_zero,
    ne_of_gt
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))]

/-- The next compositional iterate is the current iterate times its primitive
quotient polynomial. -/
theorem standardLubinTatePolynomialIterate_succ_factor
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePolynomialIterate F π (n + 1) =
      standardLubinTatePolynomialIterate F π n *
        standardLubinTatePrimitivePolynomial F π n := by
  have hq : Nat.card F.residueField ≠ 0 :=
    ne_of_gt
      (Nat.zero_lt_one.trans
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
  rw [standardLubinTatePolynomialIterate_succ,
    standardLubinTatePolynomial,
    standardLubinTatePrimitivePolynomial]
  simp only [Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp]
  rw [← pow_sub_one_mul hq]
  ring

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveEisenstein
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Eisenstein property of the standard primitive division polynomials

Let `F` be a local field, let `π` be a uniformizer, and put

`f(X) = X ^ q + π * X`,

where `q` is the cardinality of the residue field.  Reduction modulo the
maximal ideal sends the `n`-fold compositional iterate of `f` to
`X ^ (q ^ n)`.  Consequently, the primitive quotient polynomial

`Qₙ(X) = (f^[n](X)) ^ (q - 1) + π`

reduces to its leading monomial.  Its constant coefficient is the
uniformizer itself, so `Qₙ` is Eisenstein at the maximal ideal and hence
irreducible over the valuation ring.

The argument is independent of the characteristic of `F`.
-/

noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- Reduction modulo the maximal ideal sends the standard Lubin--Tate
polynomial to `X ^ q`. -/
theorem standardLubinTatePolynomial_map_residue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    (standardLubinTatePolynomial F π).map F.residueMap =
      Polynomial.X ^ Nat.card F.residueField := by
  simp [standardLubinTatePolynomial,
    SameUniformizer.residueMap_uniformizer_eq_zero hπ]

/-- Reduction modulo the maximal ideal sends the `n`-fold standard iterate
to `X ^ (q ^ n)`. -/
theorem standardLubinTatePolynomialIterate_map_residue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).map F.residueMap =
      Polynomial.X ^ (Nat.card F.residueField ^ n) := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        Polynomial.map_comp,
        standardLubinTatePolynomial_map_residue hπ,
        ih]
      simp [← pow_mul, pow_succ]

/-- Reduction modulo the maximal ideal sends the primitive quotient
polynomial to its leading monomial. -/
theorem standardLubinTatePrimitivePolynomial_map_residue
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).map F.residueMap =
      Polynomial.X ^
        ((Nat.card F.residueField - 1) *
          Nat.card F.residueField ^ n) := by
  simp [standardLubinTatePrimitivePolynomial,
    standardLubinTatePolynomialIterate_map_residue hπ,
    SameUniformizer.residueMap_uniformizer_eq_zero hπ,
    ← pow_mul, Nat.mul_comm]

/-- The standard primitive quotient polynomial is Eisenstein at the maximal
ideal of the valuation ring. -/
theorem standardLubinTatePrimitivePolynomial_isEisensteinAt
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).IsEisensteinAt
      F.maximalIdeal := by
  let Q := standardLubinTatePrimitivePolynomial F π n
  let d :=
    (Nat.card F.residueField - 1) *
      Nat.card F.residueField ^ n
  have hmonic : Q.Monic :=
    standardLubinTatePrimitivePolynomial_monic F π n
  have hprime : F.maximalIdeal.IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime
  refine hmonic.isEisensteinAt_of_mem_of_notMem hprime.ne_top ?_ ?_
  · intro i hi
    have hcoeff :
        F.residueMap (Q.coeff i) =
          (Polynomial.X ^ d : Polynomial F.residueField).coeff i := by
      simpa only [Q, d, Polynomial.coeff_map] using
        congrArg (fun p : Polynomial F.residueField ↦ p.coeff i)
          (standardLubinTatePrimitivePolynomial_map_residue hπ n)
    have hid : i < d := by
      simpa [Q, d,
        standardLubinTatePrimitivePolynomial_natDegree] using hi
    have hzero : F.residueMap (Q.coeff i) = 0 := by
      rw [hcoeff]
      simp [Polynomial.coeff_X_pow, ne_of_lt hid]
    exact (F.toCompleteDVF.residue_eq_zero_iff (Q.coeff i)).1 hzero
  · simpa [Q] using
      F.toCompleteDVF.uniformizer_not_mem_maximalIdeal_sq hπ

/-- Every standard primitive quotient polynomial is primitive. -/
theorem standardLubinTatePrimitivePolynomial_isPrimitive
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).IsPrimitive :=
  (standardLubinTatePrimitivePolynomial_monic F π n).isPrimitive

/-- The standard primitive quotient polynomial is irreducible by
Eisenstein's criterion. -/
theorem standardLubinTatePrimitivePolynomial_irreducible
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Irreducible (standardLubinTatePrimitivePolynomial F π n) := by
  apply (standardLubinTatePrimitivePolynomial_isEisensteinAt hπ n).irreducible
    (IsLocalRing.maximalIdeal.isMaximal F.valuationSubring).isPrime
    (standardLubinTatePrimitivePolynomial_isPrimitive F π n)
  rw [standardLubinTatePrimitivePolynomial_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.ParameterCongruence
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Parameter congruences for standard Lubin--Tate polynomials

The standard polynomial

`f_π(X) = X ^ q + π * X`

depends polynomially on its parameter.  Hence two parameters which become
equal after applying a ring homomorphism give the same polynomial, all the
same compositional iterates, and the same primitive quotient polynomial.

The final theorem records the corresponding ideal-congruence statement for
evaluations.  It is the algebraic input needed when comparing primitive
levels attached to two sufficiently close uniformizers; it is independent
of the characteristic and does not assume an equivalence between the two
levels.
-/

noncomputable section

open scoped Polynomial

universe u v w

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- Equal images of two parameters give equal images of their standard
Lubin--Tate polynomials. -/
theorem standardLubinTatePolynomial_map_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ) :
    (standardLubinTatePolynomial F π).map f =
      (standardLubinTatePolynomial F ϖ).map f := by
  simp [standardLubinTatePolynomial, h]

/-- Equal images of two parameters give equal images of every compositional
iterate of the corresponding standard polynomials. -/
theorem standardLubinTatePolynomialIterate_map_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).map f =
      (standardLubinTatePolynomialIterate F ϖ n).map f := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        standardLubinTatePolynomialIterate_succ,
        Polynomial.map_comp, Polynomial.map_comp,
        standardLubinTatePolynomial_map_eq_of_parameter_eq F f h, ih]

/-- Equal images of two parameters give equal images of their primitive
quotient polynomials at every finite level. -/
theorem standardLubinTatePrimitivePolynomial_map_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ) (n : ℕ) :
    (standardLubinTatePrimitivePolynomial F π n).map f =
      (standardLubinTatePrimitivePolynomial F ϖ n).map f := by
  simp only [standardLubinTatePrimitivePolynomial,
    Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    standardLubinTatePolynomialIterate_map_eq_of_parameter_eq F f h n, h]

/-- Equal parameter images make the two primitive polynomials have equal
evaluations at every point of the target ring. -/
theorem standardLubinTatePrimitivePolynomial_eval₂_eq_of_parameter_eq
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R)
    {π ϖ : F.valuationSubring} (h : f π = f ϖ)
    (n : ℕ) (x : R) :
    Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F π n) =
      Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F ϖ n) := by
  have hpoly :=
    standardLubinTatePrimitivePolynomial_map_eq_of_parameter_eq
      F f h n
  simpa only [Polynomial.eval_map] using
    congrArg (fun p : Polynomial R ↦ p.eval x) hpoly

/-- If two parameters are congruent modulo an ideal after mapping into a
commutative ring, then the evaluations of their primitive quotient
polynomials at the same point are congruent modulo that ideal. -/
theorem standardLubinTatePrimitivePolynomial_eval₂_sub_mem_of_parameter_sub_mem
    (F : LocalField.{u, v} K)
    {R : Type w} [CommRing R]
    (f : F.valuationSubring →+* R) (I : Ideal R)
    {π ϖ : F.valuationSubring} (h : f π - f ϖ ∈ I)
    (n : ℕ) (x : R) :
    Polynomial.eval₂ f x
          (standardLubinTatePrimitivePolynomial F π n) -
        Polynomial.eval₂ f x
          (standardLubinTatePrimitivePolynomial F ϖ n) ∈ I := by
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hparameter : q (f π) = q (f ϖ) := by
    exact
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem
        (I := I) (f π) (f ϖ)).2 h
  have heval :
      Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F π n) =
        Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F ϖ n) :=
    standardLubinTatePrimitivePolynomial_eval₂_eq_of_parameter_eq
      F (q.comp f) hparameter n (q x)
  apply
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem
      (I := I)
      (Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F π n))
      (Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F ϖ n))).1
  calc
    q (Polynomial.eval₂ f x
        (standardLubinTatePrimitivePolynomial F π n)) =
        Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F π n) := by
      exact Polynomial.hom_eval₂ _ _ _ _
    _ = Polynomial.eval₂ (q.comp f) (q x)
          (standardLubinTatePrimitivePolynomial F ϖ n) :=
      heval
    _ = q (Polynomial.eval₂ f x
          (standardLubinTatePrimitivePolynomial F ϖ n)) := by
      exact (Polynomial.hom_eval₂ _ _ _ _).symm

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveRoot
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Primitive roots and standard Lubin--Tate level fields

For a local field `F` with uniformizer `π`, this file maps the primitive
division polynomial from the valuation ring to the fraction field.  Gauss's
lemma transfers its Eisenstein irreducibility to the field.  We also prove
separability directly, choose a root in `SeparableClosure K`, and identify
the degree of the simple extension generated by that root.

The separability argument works in both mixed and equal characteristic.  It
uses the identity

`(f^[n])'(0) = π ^ n`

for `f(X) = X ^ q + π * X`, together with the fact that `q - 1` is nonzero
in the base field.
-/

noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The derivative of the standard polynomial at zero is its linear
coefficient. -/
@[simp]
theorem standardLubinTatePolynomial_derivative_eval_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) :
    (standardLubinTatePolynomial F π).derivative.eval 0 = π := by
  simp [standardLubinTatePolynomial, Polynomial.derivative_pow,
    Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)]

/-- The derivative at zero of the `n`-fold standard iterate is `π ^ n`. -/
@[simp]
theorem standardLubinTatePolynomialIterate_derivative_eval_zero
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePolynomialIterate F π n).derivative.eval 0 =
      π ^ n := by
  induction n with
  | zero =>
      simp [standardLubinTatePolynomialIterate]
  | succ n ih =>
      rw [standardLubinTatePolynomialIterate_succ,
        Polynomial.derivative_comp, Polynomial.eval_mul, ih,
        Polynomial.eval_comp,
        standardLubinTatePolynomialIterate_eval_zero,
        standardLubinTatePolynomial_derivative_eval_zero]
      simp [pow_succ]

/-- The primitive division polynomial after extending coefficients from the
valuation ring to the base field. -/
noncomputable def standardLubinTatePrimitivePolynomialOverField
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial K :=
  (standardLubinTatePrimitivePolynomial F π n).map
    (algebraMap F.valuationSubring K)

/-- The field-valued primitive polynomial has the expected formula. -/
theorem standardLubinTatePrimitivePolynomialOverField_formula
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    standardLubinTatePrimitivePolynomialOverField F π n =
      (standardLubinTatePolynomialIterate F π n).map
          (algebraMap F.valuationSubring K) ^
        (Nat.card F.residueField - 1) +
      Polynomial.C (π : K) := by
  simp [standardLubinTatePrimitivePolynomialOverField,
    standardLubinTatePrimitivePolynomial]

/-- The field-valued primitive polynomial is monic. -/
theorem standardLubinTatePrimitivePolynomialOverField_monic
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).Monic :=
  (standardLubinTatePrimitivePolynomial_monic F π n).map _

/-- The field-valued primitive polynomial has degree
`(q - 1) * q ^ n`. -/
theorem standardLubinTatePrimitivePolynomialOverField_natDegree
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).natDegree =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  rw [standardLubinTatePrimitivePolynomialOverField,
    (standardLubinTatePrimitivePolynomial_monic F π n).natDegree_map,
    standardLubinTatePrimitivePolynomial_natDegree]

/-- Gauss's lemma transfers Eisenstein irreducibility from the valuation
ring to the base field. -/
theorem standardLubinTatePrimitivePolynomialOverField_irreducible
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Irreducible (standardLubinTatePrimitivePolynomialOverField F π n) := by
  let : IsFractionRing F.valuationSubring K :=
    F.toCompleteDVF.toDVF.valuationSubring_isFractionRing
  let : IsIntegrallyClosed F.valuationSubring :=
    F.toCompleteDVF.toDVF.valuationSubring_isIntegrallyClosed
  exact
    (standardLubinTatePrimitivePolynomial_monic F π n).irreducible_iff_irreducible_map_fraction_map.mp
      (standardLubinTatePrimitivePolynomial_irreducible hπ n)

/-- The natural number `q - 1` is nonzero in the local field. -/
theorem residueFieldNatCard_sub_one_cast_ne_zero
    (F : LocalField.{u, v} K) :
    ((Nat.card F.residueField - 1 : ℕ) : K) ≠ 0 := by
  have hcard :
      (Nat.card F.residueField : F.residueField) = 0 := by
    let := Fintype.ofFinite F.residueField
    rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
  have hres :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) ≠ 0 := by
    rw [Nat.cast_sub
      (Nat.le_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField)), hcard]
    simp
  intro hfield
  have hvaluation :
      ((Nat.card F.residueField - 1 : ℕ) : F.valuationSubring) = 0 := by
    apply Subtype.ext
    simpa using hfield
  have hreszero :
      ((Nat.card F.residueField - 1 : ℕ) : F.residueField) = 0 := by
    simpa using congrArg F.residueMap hvaluation
  exact hres hreszero

/-- The field-valued primitive polynomial has nonzero derivative. -/
theorem standardLubinTatePrimitivePolynomialOverField_derivative_ne_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).derivative ≠ 0 := by
  let A :=
    (standardLubinTatePolynomialIterate F π n).map
      (algebraMap F.valuationSubring K)
  have hAmonic : A.Monic :=
    (standardLubinTatePolynomialIterate_monic F π n).map _
  have hAderivativeAtZero :
      A.derivative.eval 0 = (π : K) ^ n := by
    calc
      A.derivative.eval 0 =
          algebraMap F.valuationSubring K
            ((standardLubinTatePolynomialIterate F π n).derivative.eval 0) := by
        dsimp [A]
        rw [Polynomial.derivative_map, Polynomial.eval_zero_map,
          Algebra.algebraMap_ofSubsemiring_apply]
      _ = (π : K) ^ n := by
        rw [standardLubinTatePolynomialIterate_derivative_eval_zero,
          map_pow]
        rfl
  have hAderivative : A.derivative ≠ 0 := by
    intro hzero
    apply pow_ne_zero n hπ.ne_zero
    calc
      (π : K) ^ n = A.derivative.eval 0 :=
        hAderivativeAtZero.symm
      _ = 0 := by rw [hzero, Polynomial.eval_zero]
  rw [standardLubinTatePrimitivePolynomialOverField_formula]
  change
    (A ^ (Nat.card F.residueField - 1) +
      Polynomial.C (π : K)).derivative ≠ 0
  rw [Polynomial.derivative_add, Polynomial.derivative_pow,
    Polynomial.derivative_C, add_zero]
  exact mul_ne_zero
    (mul_ne_zero
      (Polynomial.C_ne_zero.mpr
        (residueFieldNatCard_sub_one_cast_ne_zero F))
      (pow_ne_zero _ hAmonic.ne_zero))
    hAderivative

/-- The field-valued primitive polynomial is separable. -/
theorem standardLubinTatePrimitivePolynomialOverField_separable
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePrimitivePolynomialOverField F π n).Separable :=
  (Polynomial.separable_iff_derivative_ne_zero
    (standardLubinTatePrimitivePolynomialOverField_irreducible hπ n)).2
      (standardLubinTatePrimitivePolynomialOverField_derivative_ne_zero hπ n)

/-- The primitive polynomial has a root in the chosen separable closure. -/
theorem exists_standardLubinTatePrimitivePolynomialOverField_root
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ∃ x : SeparableClosure K,
      ((standardLubinTatePrimitivePolynomialOverField F π n).map
        (algebraMap K (SeparableClosure K))).IsRoot x := by
  let ι := algebraMap K (SeparableClosure K)
  let Q := standardLubinTatePrimitivePolynomialOverField F π n
  have hnat : 0 < (Q.map ι).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective ι.injective,
      standardLubinTatePrimitivePolynomialOverField_natDegree]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt
        (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  have hdegree : (Q.map ι).degree ≠ 0 :=
    ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hnat)
  have hseparable : (Q.map ι).Separable :=
    (standardLubinTatePrimitivePolynomialOverField_separable hπ n).map
  exact IsSepClosed.exists_root (Q.map ι) hdegree hseparable

/-- A chosen primitive level-`n+1` root in `SeparableClosure K`. -/
noncomputable def chosenStandardLubinTatePrimitiveRoot
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    SeparableClosure K :=
  Classical.choose
    (exists_standardLubinTatePrimitivePolynomialOverField_root hπ n)

/-- The chosen primitive element is a root of the field-valued primitive
polynomial. -/
theorem chosenStandardLubinTatePrimitiveRoot_isRoot
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    ((standardLubinTatePrimitivePolynomialOverField F π n).map
      (algebraMap K (SeparableClosure K))).IsRoot
        (chosenStandardLubinTatePrimitiveRoot hπ n) :=
  Classical.choose_spec
    (exists_standardLubinTatePrimitivePolynomialOverField_root hπ n)

/-- The chosen primitive root is integral over the base field. -/
theorem chosenStandardLubinTatePrimitiveRoot_isIntegral
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IsIntegral K (chosenStandardLubinTatePrimitiveRoot hπ n) := by
  refine
    ⟨standardLubinTatePrimitivePolynomialOverField F π n,
      standardLubinTatePrimitivePolynomialOverField_monic F π n, ?_⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenStandardLubinTatePrimitiveRoot_isRoot hπ n)

/-- The field-valued primitive polynomial is the minimal polynomial of the
chosen root. -/
theorem standardLubinTatePrimitivePolynomialOverField_eq_minpoly
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    standardLubinTatePrimitivePolynomialOverField F π n =
      minpoly K (chosenStandardLubinTatePrimitiveRoot hπ n) := by
  apply minpoly.eq_of_irreducible_of_monic
    (standardLubinTatePrimitivePolynomialOverField_irreducible hπ n)
    _
    (standardLubinTatePrimitivePolynomialOverField_monic F π n)
  rw [Polynomial.aeval_def]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenStandardLubinTatePrimitiveRoot_isRoot hπ n)

/-- The simple extension generated by the chosen primitive root. -/
@[reducible]
noncomputable def standardLubinTateLevelField
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K
    {chosenStandardLubinTatePrimitiveRoot hπ n}

/-- Every standard Lubin--Tate level field is finite-dimensional over the
base field. -/
theorem standardLubinTateLevelField_finiteDimensional
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    FiniteDimensional K (standardLubinTateLevelField hπ n) :=
  IntermediateField.adjoin.finiteDimensional
    (chosenStandardLubinTatePrimitiveRoot_isIntegral hπ n)

/-- The standard primitive level-`n+1` extension has degree
`(q - 1) * q ^ n`. -/
theorem standardLubinTateLevelField_finrank
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    Module.finrank K (standardLubinTateLevelField hπ n) =
      (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
  change Module.finrank K
      (IntermediateField.adjoin K
        {chosenStandardLubinTatePrimitiveRoot hπ n}) = _
  rw [IntermediateField.adjoin.finrank
      (chosenStandardLubinTatePrimitiveRoot_isIntegral hπ n),
    ← standardLubinTatePrimitivePolynomialOverField_eq_minpoly hπ n,
    standardLubinTatePrimitivePolynomialOverField_natDegree]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveTorsion
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Primitive Lubin--Tate torsion points

This file records the exact torsion level of the primitive roots chosen in
`PrimitiveRoot`.  The standard division-polynomial iterates are first mapped
from the valuation ring to the base field and to its fixed separable closure.
Their evaluations satisfy the expected additivity under composition.

For a root of the primitive level-`n + 1` factor, the factorization of the
next iterate shows that the level-`n + 1` iterate vanishes.  The primitive
equation and nonvanishing of the uniformizer show that the level-`n` iterate
does not vanish.  All arguments are characteristic-independent.
-/

noncomputable section

open scoped Polynomial

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The `n`-fold standard iterate after extending coefficients from the
valuation ring to the base field. -/
noncomputable def standardLubinTatePolynomialIterateOverField
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial K :=
  (standardLubinTatePolynomialIterate F π n).map
    (algebraMap F.valuationSubring K)

/-- The `n`-fold standard iterate after extending coefficients to the fixed
separable closure of the base field. -/
noncomputable def standardLubinTatePolynomialIterateOverSeparableClosure
    (F : LocalField.{u, v} K) (π : F.valuationSubring) (n : ℕ) :
    Polynomial (SeparableClosure K) :=
  (standardLubinTatePolynomialIterate F π n).map
    ((algebraMap K (SeparableClosure K)).comp
      (algebraMap F.valuationSubring K))

/-- Evaluation of the field-valued iterate is evaluation over the valuation
ring with the coefficient embedding. -/
@[simp]
theorem standardLubinTatePolynomialIterateOverField_eval
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (n : ℕ) (x : K) :
    (standardLubinTatePolynomialIterateOverField F π n).eval x =
      Polynomial.eval₂ (algebraMap F.valuationSubring K) x
        (standardLubinTatePolynomialIterate F π n) := by
  rw [standardLubinTatePolynomialIterateOverField,
    Polynomial.eval_map]

/-- Evaluation of the separable-closure-valued iterate is evaluation over
the valuation ring with the composite coefficient embedding. -/
@[simp]
theorem standardLubinTatePolynomialIterateOverSeparableClosure_eval
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (n : ℕ) (x : SeparableClosure K) :
    (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval x =
      Polynomial.eval₂
        ((algebraMap K (SeparableClosure K)).comp
          (algebraMap F.valuationSubring K))
        x (standardLubinTatePolynomialIterate F π n) := by
  rw [standardLubinTatePolynomialIterateOverSeparableClosure,
    Polynomial.eval_map]

/-- Evaluating a compositional iterate is the corresponding iterate of the
evaluation function. -/
theorem standardLubinTatePolynomialIterate_eval₂_eq_iterate
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    {A : Type*} [CommSemiring A]
    (φ : F.valuationSubring →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (standardLubinTatePolynomialIterate F π n) =
      (fun y : A =>
        Polynomial.eval₂ φ y (standardLubinTatePolynomial F π))^[n] x := by
  simp [standardLubinTatePolynomialIterate]

/-- Standard iterate indices add under evaluated composition. -/
theorem standardLubinTatePolynomialIterate_eval₂_add
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    {A : Type*} [CommSemiring A]
    (φ : F.valuationSubring →+* A) (m n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (standardLubinTatePolynomialIterate F π (m + n)) =
      Polynomial.eval₂ φ
        (Polynomial.eval₂ φ x
          (standardLubinTatePolynomialIterate F π n))
        (standardLubinTatePolynomialIterate F π m) := by
  let g : A → A := fun y =>
    Polynomial.eval₂ φ y (standardLubinTatePolynomial F π)
  calc
    Polynomial.eval₂ φ x
        (standardLubinTatePolynomialIterate F π (m + n)) =
        g^[m + n] x := by
      exact
        standardLubinTatePolynomialIterate_eval₂_eq_iterate
          F π φ (m + n) x
    _ = g^[m] (g^[n] x) := by
      rw [Function.iterate_add_apply]
    _ = Polynomial.eval₂ φ
        (Polynomial.eval₂ φ x
          (standardLubinTatePolynomialIterate F π n))
        (standardLubinTatePolynomialIterate F π m) := by
      simp only [g,
        standardLubinTatePolynomialIterate_eval₂_eq_iterate]

/-- In the fixed separable closure, evaluation of standard iterates is
additive in the iterate index. -/
theorem standardLubinTatePolynomialIterateOverSeparableClosure_eval_add
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    (m n : ℕ) (x : SeparableClosure K) :
    (standardLubinTatePolynomialIterateOverSeparableClosure
        F π (m + n)).eval x =
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
        ((standardLubinTatePolynomialIterateOverSeparableClosure
          F π n).eval x) := by
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
      standardLubinTatePolynomialIterate_eval₂_add F π
        ((algebraMap K (SeparableClosure K)).comp
          (algebraMap F.valuationSubring K))
        m n x

/-- Evaluation of the primitive polynomial after a further coefficient map
is the primitive division equation for the mapped iterate. -/
theorem standardLubinTatePrimitivePolynomialOverField_eval₂
    (F : LocalField.{u, v} K) (π : F.valuationSubring)
    {A : Type*} [CommRing A] (φ : K →+* A)
    (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (standardLubinTatePrimitivePolynomialOverField F π n) =
      Polynomial.eval₂
          (φ.comp (algebraMap F.valuationSubring K)) x
          (standardLubinTatePolynomialIterate F π n) ^
          (Nat.card F.residueField - 1) +
        φ (π : K) := by
  rw [standardLubinTatePrimitivePolynomialOverField_formula,
    Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_map, Polynomial.eval₂_C]

/-- The chosen primitive root satisfies its primitive division equation in
the fixed separable closure. -/
theorem chosenStandardLubinTatePrimitiveRoot_equation
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) ^
        (Nat.card F.residueField - 1) +
      algebraMap K (SeparableClosure K) (π : K) = 0 := by
  have hroot :=
    chosenStandardLubinTatePrimitiveRoot_isRoot hπ n
  change Polynomial.eval
      (chosenStandardLubinTatePrimitiveRoot hπ n)
      ((standardLubinTatePrimitivePolynomialOverField F π n).map
        (algebraMap K (SeparableClosure K))) = 0 at hroot
  rw [Polynomial.eval_map,
    standardLubinTatePrimitivePolynomialOverField_eval₂] at hroot
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
      hroot

/-- The chosen primitive level-`n + 1` root is killed by the
level-`n + 1` standard iterate. -/
theorem chosenStandardLubinTatePrimitiveRoot_iterate_succ_eq_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterateOverSeparableClosure
        F π (n + 1)).eval
      (chosenStandardLubinTatePrimitiveRoot hπ n) = 0 := by
  let φ : F.valuationSubring →+* SeparableClosure K :=
    (algebraMap K (SeparableClosure K)).comp
      (algebraMap F.valuationSubring K)
  let x := chosenStandardLubinTatePrimitiveRoot hπ n
  have hfactor := congrArg
    (Polynomial.eval₂ φ x)
    (standardLubinTatePolynomialIterate_succ_factor F π n)
  rw [Polynomial.eval₂_mul] at hfactor
  have hQ :
      Polynomial.eval₂ φ x
          (standardLubinTatePrimitivePolynomial F π n) = 0 := by
    have hroot :=
      chosenStandardLubinTatePrimitiveRoot_isRoot hπ n
    simpa [Polynomial.IsRoot,
      standardLubinTatePrimitivePolynomialOverField,
      Polynomial.eval_map, Polynomial.eval₂_map, φ, x] using hroot
  rw [hQ, mul_zero] at hfactor
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval,
    φ, x] using hfactor

/-- The chosen primitive level-`n + 1` root is not already killed by the
level-`n` standard iterate. -/
theorem chosenStandardLubinTatePrimitiveRoot_iterate_ne_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
        (chosenStandardLubinTatePrimitiveRoot hπ n) ≠ 0 := by
  intro hzero
  have hequation :=
    chosenStandardLubinTatePrimitiveRoot_equation hπ n
  rw [hzero, zero_pow, zero_add] at hequation
  · apply hπ.ne_zero
    apply (algebraMap K (SeparableClosure K)).injective
    simpa using hequation
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- In particular, the chosen primitive root is nonzero. -/
theorem chosenStandardLubinTatePrimitiveRoot_ne_zero
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) (n : ℕ) :
    chosenStandardLubinTatePrimitiveRoot hπ n ≠ 0 := by
  intro hzero
  apply chosenStandardLubinTatePrimitiveRoot_iterate_ne_zero hπ n
  rw [hzero,
    standardLubinTatePolynomialIterateOverSeparableClosure,
    Polynomial.eval_zero_map,
    standardLubinTatePolynomialIterate_eval_zero,
    map_zero]

/-- Applying the `(n - m)`-fold standard iterate to a primitive
level-`n + 1` point gives a root of the primitive level-`m + 1`
polynomial. -/
theorem chosenStandardLubinTatePrimitivePredecessor_isRoot
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    {m n : ℕ} (hmn : m ≤ n) :
    let y :=
      (standardLubinTatePolynomialIterateOverSeparableClosure
        F π (n - m)).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n)
    ((standardLubinTatePrimitivePolynomialOverField F π m).map
      (algebraMap K (SeparableClosure K))).IsRoot y := by
  let y :=
    (standardLubinTatePolynomialIterateOverSeparableClosure
      F π (n - m)).eval
        (chosenStandardLubinTatePrimitiveRoot hπ n)
  have hyIterate :
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
          y =
        (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
          (chosenStandardLubinTatePrimitiveRoot hπ n) := by
    calc
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
          y =
          (standardLubinTatePolynomialIterateOverSeparableClosure
            F π (m + (n - m))).eval
              (chosenStandardLubinTatePrimitiveRoot hπ n) :=
        (standardLubinTatePolynomialIterateOverSeparableClosure_eval_add
          F π m (n - m)
          (chosenStandardLubinTatePrimitiveRoot hπ n)).symm
      _ =
          (standardLubinTatePolynomialIterateOverSeparableClosure F π n).eval
            (chosenStandardLubinTatePrimitiveRoot hπ n) := by
        rw [Nat.add_sub_of_le hmn]
  have hyEquation :
      (standardLubinTatePolynomialIterateOverSeparableClosure F π m).eval
            y ^ (Nat.card F.residueField - 1) +
        algebraMap K (SeparableClosure K) (π : K) = 0 := by
    rw [hyIterate]
    exact chosenStandardLubinTatePrimitiveRoot_equation hπ n
  change Polynomial.eval y
      ((standardLubinTatePrimitivePolynomialOverField F π m).map
        (algebraMap K (SeparableClosure K))) = 0
  rw [Polynomial.eval_map,
    standardLubinTatePrimitivePolynomialOverField_eval₂]
  simpa only [
    standardLubinTatePolynomialIterateOverSeparableClosure_eval] using
      hyEquation

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.LinearTerm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Prescribed linear terms for multivariable power series

A multivariable power series has a prescribed linear term when its difference
from the corresponding linear form has total order at least two.
-/

noncomputable section

namespace LubinTate
namespace SameUniformizer

variable {R : Type*} [CommRing R]
variable {σ : Type*} [Fintype σ]

/-- The multivariable linear form `sum_i L_i X_i`. -/
noncomputable def linearForm (L : σ → R) : MvPowerSeries σ R :=
  ∑ i, MvPowerSeries.C (L i) * MvPowerSeries.X i

/-- States the theorem `constantCoeff_linearForm`. -/
@[simp]
theorem constantCoeff_linearForm (L : σ → R) :
    MvPowerSeries.constantCoeff (linearForm L) = 0 := by
  simp [linearForm]

/-- A series has prescribed linear term `L` when its difference from
`sum_i L_i X_i` has total order at least two. -/
def HasLinearTerm (H : MvPowerSeries σ R) (L : σ → R) : Prop :=
  (2 : ℕ∞) ≤ (H - linearForm L).order

namespace HasLinearTerm

variable {H : MvPowerSeries σ R} {L : σ → R}

/-- A series with a prescribed linear term has zero constant
coefficient. -/
theorem constantCoeff_eq_zero (h : HasLinearTerm H L) :
    MvPowerSeries.constantCoeff H = 0 := by
  have horder : (1 : ℕ∞) ≤ (H - linearForm L).order :=
    (by norm_num : (1 : ℕ∞) ≤ 2).trans h
  have hconstant :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mp horder
  simpa using hconstant

/-- Consequently the series can genuinely be substituted into a
one-variable power series. -/
theorem hasSubst (h : HasLinearTerm H L) :
    PowerSeries.HasSubst H :=
  PowerSeries.HasSubst.of_constantCoeff_zero h.constantCoeff_eq_zero

end HasLinearTerm

end SameUniformizer
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.Intertwiner
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Intertwining equations for Lubin--Tate series

For two Lubin--Tate series with the same prescribed linear coefficient, this
module defines the multivariable intertwining equation and its additive defect.
-/

noncomputable section

universe u v

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type*}

/-- Insert a one-variable Lubin--Tate series into the variable `X_i`. -/
noncomputable def inVariable (e : LubinTateSeries F π) (i : σ) :
    MvPowerSeries σ F.valuationSubring :=
  PowerSeries.subst (MvPowerSeries.X i) e.toPowerSeries

/-- States the theorem `constantCoeff_inVariable`. -/
@[simp]
theorem constantCoeff_inVariable (e : LubinTateSeries F π) (i : σ) :
    MvPowerSeries.constantCoeff (inVariable e i) = 0 := by
  exact PowerSeries.constantCoeff_subst_eq_zero
    (MvPowerSeries.constantCoeff_X (R := F.valuationSubring) i)
    e.toPowerSeries e.constantCoeff_eq_zero

/-- The family `i |-> e(X_i)` admits genuine multivariable
substitution. -/
theorem inVariable_hasSubst [Finite σ] (e : LubinTateSeries F π) :
    MvPowerSeries.HasSubst (fun i : σ ↦ inVariable e i) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero
    (fun i ↦ constantCoeff_inVariable e i)

/-- The literal same-uniformizer equation
`e(H(X_i)) = H(ebar(X_i))`. -/
def Intertwines (e ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring) : Prop :=
  PowerSeries.subst H e.toPowerSeries =
    MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H

/-- The coefficientwise defect whose vanishing is the intertwining
equation. -/
noncomputable def defect (e ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring) :
    MvPowerSeries σ F.valuationSubring :=
  PowerSeries.subst H e.toPowerSeries -
    MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H

/-- States the theorem `intertwines_iff_defect_eq_zero`. -/
theorem intertwines_iff_defect_eq_zero
    (e ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring) :
    Intertwines e ebar H ↔ defect e ebar H = 0 := by
  simp only [Intertwines, defect, sub_eq_zero]

/-- Each variable itself intertwines a Lubin--Tate series with itself. -/
theorem intertwines_X [Finite σ]
    (e : LubinTateSeries F π) (i : σ) :
    Intertwines e e (MvPowerSeries.X i) := by
  rw [Intertwines,
    MvPowerSeries.subst_X (inVariable_hasSubst e)]
  rfl

end SameUniformizer
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.Reduction
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Reduction of a Lubin--Tate intertwining defect

After reduction to the finite residue field, both series become the Frobenius
power series. The two sides of the intertwining equation then agree, so every
coefficient of the defect is divisible by the chosen uniformizer.
-/

noncomputable section

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

/-- Multivariable finite-field Frobenius: replacing each variable by its
`q`th power is the same as taking the `q`th power of the whole series. -/
theorem mvPowerSeries_expand_natCard
    {k : Type u} [Field k] [Finite k]
    {σ : Type w} [Finite σ] (f : MvPowerSeries σ k) :
    MvPowerSeries.expand (Nat.card k) (Nat.ne_of_gt Nat.card_pos) f =
      f ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases FiniteField.card k p with ⟨⟨n, npos⟩, ⟨hpprime, hn⟩⟩
  let : Fact p.Prime := ⟨hpprime⟩
  have hncard : Fintype.card k = p ^ n := by
    simpa using hn
  have hn' : Nat.card k = p ^ n := by
    simpa only [Nat.card_eq_fintype_card] using hncard
  have hpow :
      MvPowerSeries.expand (p ^ n) (pow_ne_zero n hpprime.ne_zero) f =
        f ^ (p ^ n) := by
    rw [← MvPowerSeries.map_iterateFrobenius_expand,
      iterateFrobenius_eq_pow, FiniteField.frobenius_pow hncard,
      RingHom.one_def, MvPowerSeries.map_id]
    · rfl
    · exact hpprime.ne_zero
  simpa only [hn'] using hpow

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type w} [Fintype σ]

omit [Fintype σ] in
/-- Reduction of `e(X_i)` is `X_i ^ q`. -/
theorem map_inVariable (e : LubinTateSeries F π) (i : σ) :
    MvPowerSeries.map F.residueMap (inVariable e i) =
      (MvPowerSeries.X i : MvPowerSeries σ F.residueField) ^
        Nat.card F.residueField := by
  have hX : PowerSeries.HasSubst
      (MvPowerSeries.X i : MvPowerSeries σ F.valuationSubring) :=
    PowerSeries.HasSubst.X i
  have hXbar : PowerSeries.HasSubst
      (MvPowerSeries.X i : MvPowerSeries σ F.residueField) :=
    PowerSeries.HasSubst.X i
  rw [inVariable, PowerSeries.map_subst hX e.toPowerSeries,
    e.map_residue_eq_frobenius, MvPowerSeries.map_X,
    PowerSeries.subst_pow hXbar, PowerSeries.subst_X hXbar]

/-- The reduced left side `e(H)` is `Hbar ^ q`. -/
theorem map_subst_lubinTateSeries
    (e : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L) :
    MvPowerSeries.map F.residueMap
        (PowerSeries.subst H e.toPowerSeries) =
      (MvPowerSeries.map F.residueMap H) ^
        Nat.card F.residueField := by
  have hmap : PowerSeries.HasSubst
      (MvPowerSeries.map F.residueMap H) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      simp [hH.constantCoeff_eq_zero])
  rw [PowerSeries.map_subst hH.hasSubst e.toPowerSeries,
    e.map_residue_eq_frobenius, PowerSeries.subst_pow hmap,
    PowerSeries.subst_X hmap]

/-- The reduced right side `H(ebar(X_i))` is the expansion
`Hbar(X_i ^ q)`. -/
theorem map_subst_inVariables
    (ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring) :
    MvPowerSeries.map F.residueMap
        (MvPowerSeries.subst
          (fun i : σ ↦ inVariable ebar i) H) =
      MvPowerSeries.expand (Nat.card F.residueField)
        (Nat.ne_of_gt Nat.card_pos)
        (MvPowerSeries.map F.residueMap H) := by
  rw [MvPowerSeries.map_subst (inVariable_hasSubst ebar) H]
  simp_rw [map_inVariable]
  rw [MvPowerSeries.expand, MvPowerSeries.substAlgHom_apply]

/-- The same-uniformizer intertwining defect vanishes after reduction. -/
theorem map_defect_eq_zero
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L) :
    MvPowerSeries.map F.residueMap (defect e ebar H) = 0 := by
  rw [defect, map_sub, map_subst_lubinTateSeries e hH,
    map_subst_inVariables ebar H,
    mvPowerSeries_expand_natCard]
  exact sub_self _

/-- Every coefficient of the defect is divisible by the chosen
uniformizer. -/
theorem uniformizer_dvd_coeff_defect
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) :
    π ∣ MvPowerSeries.coeff d (defect e ebar H) := by
  apply uniformizer_dvd_of_residueMap_eq_zero hπ
  have hcoeff := congrArg (MvPowerSeries.coeff d)
    (map_defect_eq_zero e ebar hH)
  simpa using hcoeff

end SameUniformizer
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.RecursiveCoefficient
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Recursive coefficients for Lubin--Tate intertwiners

This module connects the two coefficient-level inputs for the recursive
construction of a same-uniformizer Lubin--Tate intertwiner.  Reduction makes
every coefficient of the current defect divisible by the uniformizer.  In
total degree `m ≥ 2`, the remaining scalar equation has factor
`1 - π ^ (m - 1)`, which is a unit.
-/

noncomputable section

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type w} [Fintype σ]

/-- The coefficient of an intertwining defect after removing one factor of
the chosen uniformizer. -/
noncomputable def normalizedDefectCoefficient
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) :
    F.valuationSubring :=
  Classical.choose (uniformizer_dvd_coeff_defect hπ e ebar hH d)

/-- Multiplying the normalized defect coefficient by the uniformizer recovers
the original coefficient. -/
theorem uniformizer_mul_normalizedDefectCoefficient
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) :
    π * normalizedDefectCoefficient hπ e ebar hH d =
      MvPowerSeries.coeff d (defect e ebar H) := by
  exact
    (Classical.choose_spec
      (uniformizer_dvd_coeff_defect hπ e ebar hH d)).symm

/-- The coefficient added in total degree `d.degree` by the recursive
same-uniformizer intertwiner construction.

Its defining equation is the one which cancels the normalized defect in that
degree.  The hypothesis `2 ≤ d.degree` ensures that the exponent
`d.degree - 1` is positive. -/
noncomputable def correctionCoefficient
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    F.valuationSubring :=
  Classical.choose
    (existsUnique_one_sub_uniformizer_pow_mul_eq hπ
      (by omega : d.degree - 1 ≠ 0)
      (-normalizedDefectCoefficient hπ e ebar hH d))

/-- The recursive correction coefficient satisfies its defining scalar
equation. -/
theorem correctionCoefficient_spec
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    (1 - π ^ (d.degree - 1)) *
        correctionCoefficient hπ e ebar hH d hd =
      -normalizedDefectCoefficient hπ e ebar hH d := by
  exact
    (Classical.choose_spec
      (existsUnique_one_sub_uniformizer_pow_mul_eq hπ
        (by omega : d.degree - 1 ≠ 0)
        (-normalizedDefectCoefficient hπ e ebar hH d))).1

/-- The defining scalar equation determines the recursive correction
coefficient uniquely. -/
theorem correctionCoefficient_unique
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (d : σ →₀ ℕ) (hd : 2 ≤ d.degree)
    {c : F.valuationSubring}
    (hc :
      (1 - π ^ (d.degree - 1)) * c =
        -normalizedDefectCoefficient hπ e ebar hH d) :
    c = correctionCoefficient hπ e ebar hH d hd := by
  exact
    (Classical.choose_spec
      (existsUnique_one_sub_uniformizer_pow_mul_eq hπ
        (by omega : d.degree - 1 ≠ 0)
        (-normalizedDefectCoefficient hπ e ebar hH d))).2 c hc

end SameUniformizer
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FormalModule.DegreeStabilization
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite-degree stabilization for Lubin--Tate intertwining defects

The coefficient of an intertwining defect in total degree at most `m`
depends only on the coefficients of the proposed intertwiner in total degree
at most `m`.  This is the finite-degree continuity statement needed to pass
from recursively corrected finite approximations to one full multivariable
power series.

The proof uses total-degree truncation.  On the left side of the
intertwining equation, truncation commutes with substituting a series with
zero constant coefficient into the fixed Lubin--Tate series.  On the right
side, truncation of multivariable substitution depends only on the same
truncation of the outer series.
-/

noncomputable section

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w

namespace LubinTate
namespace SameUniformizer

open LocalFieldTheory.DiscreteValuationField

/-- Equality of total-degree truncations through degree `m` is equivalent to
coefficientwise equality in every total degree at most `m`. -/
theorem truncTotal_succ_eq_iff_coeff_eq_degree_le
    {R : Type*} [CommSemiring R]
    {τ : Type*} [Finite τ]
    {H H' : MvPowerSeries τ R} (m : ℕ) :
    H.truncTotal (m + 1) = H'.truncTotal (m + 1) ↔
      ∀ d : τ →₀ ℕ, d.degree ≤ m →
        MvPowerSeries.coeff d H = MvPowerSeries.coeff d H' := by
  constructor
  · intro h d hd
    have hd' : d.degree < m + 1 := Nat.lt_succ_iff.mpr hd
    calc
      MvPowerSeries.coeff d H =
          (H.truncTotal (m + 1)).coeff d :=
        (MvPowerSeries.coeff_truncTotal H hd').symm
      _ = (H'.truncTotal (m + 1)).coeff d := by rw [h]
      _ = MvPowerSeries.coeff d H' :=
        MvPowerSeries.coeff_truncTotal H' hd'
  · intro h
    ext d
    by_cases hd : d.degree < m + 1
    · rw [MvPowerSeries.coeff_truncTotal H hd,
        MvPowerSeries.coeff_truncTotal H' hd]
      exact h d (Nat.lt_succ_iff.mp hd)
    · rw [MvPowerSeries.coeff_truncTotal_eq_zero H (not_lt.mp hd),
        MvPowerSeries.coeff_truncTotal_eq_zero H' (not_lt.mp hd)]

variable {K : Type u} [Field K]
variable {F : LocalField.{u, v} K} {π : F.valuationSubring}
variable {σ : Type w} [Fintype σ]

private theorem truncTotal_powerSeries_subst_eq_of_truncTotal_eq
    (e : LubinTateSeries F π)
    {H H' : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (hH' : MvPowerSeries.constantCoeff H' = 0)
    {k : ℕ} (htrunc : H.truncTotal k = H'.truncTotal k) :
    (PowerSeries.subst H e.toPowerSeries).truncTotal k =
      (PowerSeries.subst H' e.toPowerSeries).truncTotal k := by
  have hHsubst : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero hH
  have hH'subst : PowerSeries.HasSubst H' :=
    PowerSeries.HasSubst.of_constantCoeff_zero hH'
  change
    (MvPowerSeries.subst (fun _ : Unit ↦ H) e.toPowerSeries).truncTotal k =
      (MvPowerSeries.subst (fun _ : Unit ↦ H') e.toPowerSeries).truncTotal k
  calc
    (MvPowerSeries.subst (fun _ : Unit ↦ H) e.toPowerSeries).truncTotal k =
        (MvPowerSeries.subst
          (fun _ : Unit ↦ (H.truncTotal k).toMvPowerSeries)
          e.toPowerSeries).truncTotal k := by
      exact
        MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
          (f := e.toPowerSeries) (a := fun _ : Unit ↦ H)
          (x := fun _ : Unit ↦ k) hHsubst.const (fun _ ↦ le_rfl)
    _ = (MvPowerSeries.subst
          (fun _ : Unit ↦ (H'.truncTotal k).toMvPowerSeries)
          e.toPowerSeries).truncTotal k := by
      rw [htrunc]
    _ = (MvPowerSeries.subst (fun _ : Unit ↦ H')
          e.toPowerSeries).truncTotal k := by
      exact
        (MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le
          (f := e.toPowerSeries) (a := fun _ : Unit ↦ H')
          (x := fun _ : Unit ↦ k) hH'subst.const
          (fun _ ↦ le_rfl)).symm

private theorem truncTotal_inVariables_subst_eq_of_truncTotal_eq
    (ebar : LubinTateSeries F π)
    {H H' : MvPowerSeries σ F.valuationSubring}
    {k : ℕ} (htrunc : H.truncTotal k = H'.truncTotal k) :
    (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H).truncTotal k =
      (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H').truncTotal k := by
  have hconstant :
      ∀ i : σ,
        MvPowerSeries.constantCoeff (inVariable ebar i) = 0 :=
    fun i ↦ constantCoeff_inVariable ebar i
  calc
    (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H).truncTotal k =
        (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i)
          (H.truncTotal k).toMvPowerSeries).truncTotal k := by
      exact
        MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
          (f := H) (a := fun i : σ ↦ inVariable ebar i) hconstant
    _ = (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i)
          (H'.truncTotal k).toMvPowerSeries).truncTotal k := by
      rw [htrunc]
    _ = (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H').truncTotal k := by
      exact
        (MvPowerSeries.truncTotal_subst_eq_truncTotal_truncTotal_subst
          (f := H') (a := fun i : σ ↦ inVariable ebar i) hconstant).symm

/-- The degree-`d` coefficient of the same-uniformizer intertwining defect
depends only on coefficients of the proposed intertwiner through total degree
`d.degree`.

The slightly more general bound `m` is convenient for a recursive tower of
finite approximations: agreement through degree `m` makes every defect
coefficient of degree at most `m` stable. -/
theorem coeff_defect_eq_of_coeff_eq_degree_le
    (e ebar : LubinTateSeries F π)
    {H H' : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (hH' : MvPowerSeries.constantCoeff H' = 0)
    {m : ℕ}
    (hcoeff : ∀ q : σ →₀ ℕ, q.degree ≤ m →
      MvPowerSeries.coeff q H = MvPowerSeries.coeff q H')
    {d : σ →₀ ℕ} (hd : d.degree ≤ m) :
    MvPowerSeries.coeff d (defect e ebar H) =
      MvPowerSeries.coeff d (defect e ebar H') := by
  let k := m + 1
  have htrunc : H.truncTotal k = H'.truncTotal k := by
    exact
      (truncTotal_succ_eq_iff_coeff_eq_degree_le
        (H := H) (H' := H') m).2 hcoeff
  have hleft :
      (PowerSeries.subst H e.toPowerSeries).truncTotal k =
        (PowerSeries.subst H' e.toPowerSeries).truncTotal k :=
    truncTotal_powerSeries_subst_eq_of_truncTotal_eq
      e hH hH' htrunc
  have hright :
      (MvPowerSeries.subst (fun i : σ ↦ inVariable ebar i) H).truncTotal k =
        (MvPowerSeries.subst
          (fun i : σ ↦ inVariable ebar i) H').truncTotal k :=
    truncTotal_inVariables_subst_eq_of_truncTotal_eq ebar htrunc
  have hdefect :
      (defect e ebar H).truncTotal k =
        (defect e ebar H').truncTotal k := by
    calc
      (defect e ebar H).truncTotal k =
          (PowerSeries.subst H e.toPowerSeries).truncTotal k -
            (MvPowerSeries.subst
              (fun i : σ ↦ inVariable ebar i) H).truncTotal k := by
        rw [defect, map_sub]
      _ = (PowerSeries.subst H' e.toPowerSeries).truncTotal k -
            (MvPowerSeries.subst
              (fun i : σ ↦ inVariable ebar i) H').truncTotal k := by
        rw [hleft, hright]
      _ = (defect e ebar H').truncTotal k := by
        rw [defect, map_sub]
  have hd' : d.degree < k := by
    dsimp only [k]
    exact Nat.lt_succ_iff.mpr hd
  calc
    MvPowerSeries.coeff d (defect e ebar H) =
        ((defect e ebar H).truncTotal k).coeff d :=
      (MvPowerSeries.coeff_truncTotal (defect e ebar H) hd').symm
    _ = ((defect e ebar H').truncTotal k).coeff d := by
      rw [hdefect]
    _ = MvPowerSeries.coeff d (defect e ebar H') :=
      MvPowerSeries.coeff_truncTotal (defect e ebar H') hd'

private theorem degree_le_order_monomial_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    (d : τ →₀ ℕ) (c : R) :
    (d.degree : ℕ∞) ≤ (MvPowerSeries.monomial d c).order := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [MvPowerSeries.order_monomial_of_ne_zero hc]

private theorem natCast_le_order_pow_of_one_le_order_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    (f : MvPowerSeries τ R) (n : ℕ)
    (hf : (1 : ℕ∞) ≤ f.order) :
    (n : ℕ∞) ≤ (f ^ n).order := by
  calc
    (n : ℕ∞) = n • (1 : ℕ∞) := by simp
    _ ≤ n • f.order := nsmul_le_nsmul_right hf n
    _ ≤ (f ^ n).order := MvPowerSeries.le_order_pow n

private theorem le_order_finset_sum_stabilization
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι} {f : ι → MvPowerSeries τ R} {m : ℕ∞}
    (h : ∀ i ∈ s, m ≤ (f i).order) :
    m ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact
        (le_min
          (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
        MvPowerSeries.min_order_le_add

private theorem natCast_sum_le_order_finset_prod_pow_stabilization
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι} (f : ι → MvPowerSeries τ R) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (1 : ℕ∞) ≤ (f i).order) :
    ((∑ i ∈ s, n i : ℕ) : ℕ∞) ≤
      (∏ i ∈ s, (f i) ^ n i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      calc
        ((n i + ∑ j ∈ s, n j : ℕ) : ℕ∞) =
            (n i : ℕ∞) + ((∑ j ∈ s, n j : ℕ) : ℕ∞) := by
          norm_cast
        _ ≤ ((f i) ^ n i).order +
            (∏ j ∈ s, (f j) ^ n j).order :=
          add_le_add
            (natCast_le_order_pow_of_one_le_order_stabilization
              (f i) (n i) (hf i (Finset.mem_insert_self i s)))
            (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
        _ ≤ ((f i) ^ n i * ∏ j ∈ s, (f j) ^ n j).order :=
          MvPowerSeries.le_order_mul

private theorem order_sub_add_pred_le_order_pow_sub_pow_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    (f g : MvPowerSeries τ R)
    (hf : (1 : ℕ∞) ≤ f.order)
    (hg : (1 : ℕ∞) ≤ g.order)
    (n : ℕ) :
    (f - g).order + ((n - 1 : ℕ) : ℕ∞) ≤
      (f ^ n - g ^ n).order := by
  let q :=
    ∑ i ∈ Finset.range n, f ^ i * g ^ (n - 1 - i)
  have hq : ((n - 1 : ℕ) : ℕ∞) ≤ q.order := by
    apply le_order_finset_sum_stabilization
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    calc
      ((n - 1 : ℕ) : ℕ∞) =
          (i : ℕ∞) + ((n - 1 - i : ℕ) : ℕ∞) := by
        norm_cast
        omega
      _ ≤ (f ^ i).order + (g ^ (n - 1 - i)).order :=
        add_le_add
          (natCast_le_order_pow_of_one_le_order_stabilization f i hf)
          (natCast_le_order_pow_of_one_le_order_stabilization
            g (n - 1 - i) hg)
      _ ≤ (f ^ i * g ^ (n - 1 - i)).order :=
        MvPowerSeries.le_order_mul
  have hfactor :
      (f - g) * q = f ^ n - g ^ n := by
    exact (Commute.all f g).mul_geom_sum₂ n
  calc
    (f - g).order + ((n - 1 : ℕ) : ℕ∞) ≤
        (f - g).order + q.order :=
      add_le_add_right hq _
    _ ≤ ((f - g) * q).order :=
      MvPowerSeries.le_order_mul
    _ = (f ^ n - g ^ n).order :=
      congrArg (fun h : MvPowerSeries τ R => h.order) hfactor

private theorem natCast_sum_add_one_le_order_prod_pow_sub_prod_pow_stabilization
    {R : Type*} [CommRing R] {τ ι : Type*}
    {s : Finset ι}
    (f g : ι → MvPowerSeries τ R) (n : ι → ℕ)
    (hn : ∀ i ∈ s, n i ≠ 0)
    (hf : ∀ i ∈ s, (1 : ℕ∞) ≤ (f i).order)
    (hg : ∀ i ∈ s, (1 : ℕ∞) ≤ (g i).order)
    (hfg : ∀ i ∈ s, (2 : ℕ∞) ≤ (f i - g i).order) :
    (((∑ i ∈ s, n i) + 1 : ℕ) : ℕ∞) ≤
      ((∏ i ∈ s, (f i) ^ n i) -
        ∏ i ∈ s, (g i) ^ n i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hni : n i ≠ 0 :=
        hn i (Finset.mem_insert_self i s)
      have hpowDifference :
          ((n i + 1 : ℕ) : ℕ∞) ≤
            ((f i) ^ n i - (g i) ^ n i).order := by
        calc
          ((n i + 1 : ℕ) : ℕ∞) =
              (2 : ℕ∞) + ((n i - 1 : ℕ) : ℕ∞) := by
            norm_cast
            omega
          _ ≤ (f i - g i).order +
              ((n i - 1 : ℕ) : ℕ∞) :=
            add_le_add_left
              (hfg i (Finset.mem_insert_self i s)) _
          _ ≤ ((f i) ^ n i - (g i) ^ n i).order :=
            order_sub_add_pred_le_order_pow_sub_pow_stabilization
              (f i) (g i)
              (hf i (Finset.mem_insert_self i s))
              (hg i (Finset.mem_insert_self i s))
              (n i)
      have hprodF :
          ((∑ j ∈ s, n j : ℕ) : ℕ∞) ≤
            (∏ j ∈ s, (f j) ^ n j).order :=
        natCast_sum_le_order_finset_prod_pow_stabilization f n
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      have hpowG :
          (n i : ℕ∞) ≤ ((g i) ^ n i).order :=
        natCast_le_order_pow_of_one_le_order_stabilization
          (g i) (n i) (hg i (Finset.mem_insert_self i s))
      have hprodDifference :
          (((∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            ((∏ j ∈ s, (f j) ^ n j) -
              ∏ j ∈ s, (g j) ^ n j).order :=
        ih
          (fun j hj => hn j (Finset.mem_insert_of_mem hj))
          (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hg j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
      have hleft :
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            (((f i) ^ n i - (g i) ^ n i) *
              ∏ j ∈ s, (f j) ^ n j).order := by
        calc
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) =
              ((n i + 1 : ℕ) : ℕ∞) +
                ((∑ j ∈ s, n j : ℕ) : ℕ∞) := by
            norm_cast
            omega
          _ ≤ ((f i) ^ n i - (g i) ^ n i).order +
              (∏ j ∈ s, (f j) ^ n j).order :=
            add_le_add hpowDifference hprodF
          _ ≤ (((f i) ^ n i - (g i) ^ n i) *
              ∏ j ∈ s, (f j) ^ n j).order :=
            MvPowerSeries.le_order_mul
      have hright :
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) ≤
            ((g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j)).order := by
        calc
          (((n i + ∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) =
              (n i : ℕ∞) +
                (((∑ j ∈ s, n j) + 1 : ℕ) : ℕ∞) := by
            norm_cast
          _ ≤ ((g i) ^ n i).order +
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j).order :=
            add_le_add hpowG hprodDifference
          _ ≤ ((g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j)).order :=
            MvPowerSeries.le_order_mul
      rw [Finset.sum_insert hi, Finset.prod_insert hi,
        Finset.prod_insert hi]
      rw [show
        (f i) ^ n i * (∏ j ∈ s, (f j) ^ n j) -
            (g i) ^ n i * (∏ j ∈ s, (g j) ^ n j) =
          ((f i) ^ n i - (g i) ^ n i) *
              (∏ j ∈ s, (f j) ^ n j) +
            (g i) ^ n i *
              ((∏ j ∈ s, (f j) ^ n j) -
                ∏ j ∈ s, (g j) ^ n j) by ring]
      exact
        (le_min hleft hright).trans
          MvPowerSeries.min_order_le_add

 noncomputable def linearInVariableStabilization
    (π : F.valuationSubring) (i : σ) :
    MvPowerSeries σ F.valuationSubring :=
  MvPowerSeries.C π * MvPowerSeries.X i

omit [Fintype σ] in
private theorem linearInVariableStabilization_constantCoeff
    (π : F.valuationSubring) (i : σ) :
    MvPowerSeries.constantCoeff
        (linearInVariableStabilization π i) = 0 := by
  rw [linearInVariableStabilization, map_mul,
    MvPowerSeries.constantCoeff_C,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_zero_X, mul_zero]

private theorem linearInVariableStabilization_hasSubst
    (π : F.valuationSubring) :
    MvPowerSeries.HasSubst
      (linearInVariableStabilization (σ := σ) π) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero
    (linearInVariableStabilization_constantCoeff π)

omit [Fintype σ] in
private theorem one_le_order_inVariable_stabilization
    (ebar : LubinTateSeries F π) (i : σ) :
    (1 : ℕ∞) ≤ (inVariable ebar i).order :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    (constantCoeff_inVariable ebar i)

omit [Fintype σ] in
private theorem one_le_order_linearInVariableStabilization
    (π : F.valuationSubring) (i : σ) :
    (1 : ℕ∞) ≤ (linearInVariableStabilization π i).order :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr
    (linearInVariableStabilization_constantCoeff π i)

omit [Fintype σ] in
private theorem two_le_order_inVariable_sub_linearInVariableStabilization
    (ebar : LubinTateSeries F π) (i : σ) :
    (2 : ℕ∞) ≤
      (inVariable ebar i -
        linearInVariableStabilization π i).order := by
  classical
  apply MvPowerSeries.nat_le_order
  intro d hd
  rw [map_sub]
  by_cases hdi : d = Finsupp.single i (d i)
  · by_cases hzero : d i = 0
    · have hd0 : d = 0 := by
        rw [hdi, hzero]
        simp
      subst d
      simp [inVariable, linearInVariableStabilization,
        PowerSeries.coeff_subst_single,
        LubinTateSeries.constantCoeff_eq_zero]
    · have hone : d i = 1 := by
        have hdegree : d.degree = d i := by
          simpa only [Finsupp.degree_single] using
            congrArg Finsupp.degree hdi
        have hlt : d i < 2 := by
          rw [← hdegree]
          exact hd
        omega
      have hd1 : d = Finsupp.single i 1 := by
        rw [hdi, hone]
      subst d
      simp [inVariable, linearInVariableStabilization,
        PowerSeries.coeff_subst_single,
        LubinTateSeries.coeff_one_eq_uniformizer]
  · have hsingle : d ≠ Finsupp.single i 1 := by
      intro h
      apply hdi
      rw [h]
      simp
    have hX :
        MvPowerSeries.coeff d
          (MvPowerSeries.X i :
            MvPowerSeries σ F.valuationSubring) = 0 := by
      rw [MvPowerSeries.coeff_X, ite_eq_right hsingle]
    simp [inVariable, linearInVariableStabilization,
      PowerSeries.coeff_subst_single, hdi, hX]

private theorem degree_add_one_le_order_subst_monomial_sub_linear_stabilization
    (ebar : LubinTateSeries F π)
    (d : σ →₀ ℕ) (c : F.valuationSubring) :
    ((d.degree + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (MvPowerSeries.monomial d c) -
        MvPowerSeries.subst
          (linearInVariableStabilization (σ := σ) π)
          (MvPowerSeries.monomial d c)).order := by
  have hprod :
      ((d.degree + 1 : ℕ) : ℕ∞) ≤
        (d.prod (fun i n => (inVariable ebar i) ^ n) -
          d.prod (fun i n =>
            (linearInVariableStabilization π i) ^ n)).order := by
    simpa only [Finsupp.prod, Finsupp.degree_apply] using
      natCast_sum_add_one_le_order_prod_pow_sub_prod_pow_stabilization
        (s := d.support)
        (fun i : σ => inVariable ebar i)
        (linearInVariableStabilization (σ := σ) π)
        (fun i => d i)
        (fun i hi => Finsupp.mem_support_iff.mp hi)
        (fun i _ => one_le_order_inVariable_stabilization ebar i)
        (fun i _ =>
          one_le_order_linearInVariableStabilization π i)
        (fun i _ =>
          two_le_order_inVariable_sub_linearInVariableStabilization
            ebar i)
  rw [
    MvPowerSeries.subst_monomial
      (inVariable_hasSubst ebar) d c,
    MvPowerSeries.subst_monomial
      (linearInVariableStabilization_hasSubst (σ := σ) π) d c,
    ← MvPowerSeries.c_eq_algebraMap]
  rw [show
    MvPowerSeries.C c *
          d.prod (fun i n => (inVariable ebar i) ^ n) -
        MvPowerSeries.C c *
          d.prod (fun i n =>
            (linearInVariableStabilization π i) ^ n) =
      c •
        (d.prod (fun i n => (inVariable ebar i) ^ n) -
          d.prod (fun i n =>
            (linearInVariableStabilization π i) ^ n)) by
    rw [MvPowerSeries.smul_eq_C_mul]
    ring]
  exact hprod.trans MvPowerSeries.le_order_smul

omit [Fintype σ] in
private theorem coeff_subst_linearInVariableStabilization_monomial
    (q d : σ →₀ ℕ) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (MvPowerSeries.subst
          (linearInVariableStabilization (σ := σ) π)
          (MvPowerSeries.monomial d c)) =
      if q = d then π ^ d.degree * c else 0 := by
  have hlinear :
      (Function.const σ π •
          (MvPowerSeries.X :
            σ → MvPowerSeries σ F.valuationSubring)) =
        linearInVariableStabilization (σ := σ) π := by
    funext i
    simp [linearInVariableStabilization, Pi.smul_apply',
      MvPowerSeries.smul_eq_C_mul]
  rw [← hlinear, ← MvPowerSeries.rescale_eq_subst,
    MvPowerSeries.coeff_rescale]
  by_cases hqd : q = d
  · subst q
    rw [MvPowerSeries.coeff_monomial_same, ite_eq_left rfl]
    simp only [Finsupp.prod, Function.const_apply,
      Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  · rw [MvPowerSeries.coeff_monomial_ne hqd, mul_zero,
      ite_eq_right hqd]

private theorem coeff_subst_inVariables_monomial_of_degree_le
    (ebar : LubinTateSeries F π)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (MvPowerSeries.monomial d c)) =
      if q = d then π ^ d.degree * c else 0 := by
  have horder :=
    degree_add_one_le_order_subst_monomial_sub_linear_stabilization
      ebar d c
  have hlt :
      (q.degree : ℕ∞) <
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
            (MvPowerSeries.monomial d c) -
          MvPowerSeries.subst
            (linearInVariableStabilization (σ := σ) π)
            (MvPowerSeries.monomial d c)).order :=
    by
      have hqNat : q.degree < d.degree + 1 :=
        Nat.lt_succ_of_le hq
      have hqCast :
          (q.degree : ℕ∞) < ((d.degree + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast hqNat
      exact hqCast.trans_le horder
  have hcoeff :=
    MvPowerSeries.coeff_of_lt_order hlt
  rw [map_sub, sub_eq_zero] at hcoeff
  rw [hcoeff,
    coeff_subst_linearInVariableStabilization_monomial]

private theorem coeff_subst_inVariables_add_monomial_of_degree_le
    (ebar : LubinTateSeries F π)
    (H : MvPowerSeries σ F.valuationSubring)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (MvPowerSeries.subst (fun i : σ => inVariable ebar i)
          (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff q
          (MvPowerSeries.subst (fun i : σ => inVariable ebar i) H) +
        if q = d then π ^ d.degree * c else 0 := by
  rw [
    MvPowerSeries.subst_add (inVariable_hasSubst ebar),
    map_add,
    coeff_subst_inVariables_monomial_of_degree_le ebar q d hq c]

private theorem constantCoeff_monomial_eq_zero_stabilization
    {R : Type*} [CommRing R] {τ : Type*}
    {d : τ →₀ ℕ} (hd : d ≠ 0) (c : R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.monomial d c) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_monomial_ne]
  exact Ne.symm hd

private theorem coeff_pow_add_monomial_sub_pow_of_degree_le
    {R : Type*} [CommRing R] {τ : Type*}
    {H : MvPowerSeries τ R}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : τ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : R) (n : ℕ) :
    MvPowerSeries.coeff q
        ((H + MvPowerSeries.monomial d c) ^ n - H ^ n) =
      if n = 1 then (if q = d then c else 0) else 0 := by
  classical
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  by_cases hn : n = 1
  · subst n
    simp [MvPowerSeries.coeff_monomial]
  · rcases n with _ | n
    · simp
    · have hn0 : n ≠ 0 := by
        intro h
        apply hn
        omega
      let M := MvPowerSeries.monomial d c
      let A := H + M
      have hMconstant :
          MvPowerSeries.constantCoeff M = 0 :=
        constantCoeff_monomial_eq_zero_stabilization hd0 c
      have hAconstant :
          MvPowerSeries.constantCoeff A = 0 := by
        simp [A, hH, hMconstant]
      have hHorder : (1 : ℕ∞) ≤ H.order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hH
      have hAorder : (1 : ℕ∞) ≤ A.order :=
        MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hAconstant
      have hpow :
          M.order + (n : ℕ∞) ≤
            (A ^ (n + 1) - H ^ (n + 1)).order := by
        simpa [A, M, add_sub_cancel_left] using
          order_sub_add_pred_le_order_pow_sub_pow_stabilization
            A H hAorder hHorder (n + 1)
      have hdegree : (d.degree : ℕ∞) ≤ M.order :=
        degree_le_order_monomial_stabilization d c
      have hn' : (1 : ℕ∞) ≤ (n : ℕ∞) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have horder :
          ((d.degree + 1 : ℕ) : ℕ∞) ≤
            (A ^ (n + 1) - H ^ (n + 1)).order := by
        calc
          ((d.degree + 1 : ℕ) : ℕ∞) =
              (d.degree : ℕ∞) + 1 := by norm_cast
          _ ≤ M.order + (n : ℕ∞) :=
            add_le_add hdegree hn'
          _ ≤ (A ^ (n + 1) - H ^ (n + 1)).order :=
            hpow
      have hlt :
          (q.degree : ℕ∞) <
            (A ^ (n + 1) - H ^ (n + 1)).order :=
        by
          have hqNat : q.degree < d.degree + 1 :=
            Nat.lt_succ_of_le hq
          have hqCast :
              (q.degree : ℕ∞) <
                ((d.degree + 1 : ℕ) : ℕ∞) := by
            exact_mod_cast hqNat
          exact hqCast.trans_le horder
      have hzero := MvPowerSeries.coeff_of_lt_order hlt
      simpa [A, M, hn, hn0] using hzero

private theorem coeff_pow_add_monomial_of_degree_le
    {R : Type*} [CommRing R] {τ : Type*}
    {H : MvPowerSeries τ R}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : τ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : R) (n : ℕ) :
    MvPowerSeries.coeff q
        ((H + MvPowerSeries.monomial d c) ^ n) =
      MvPowerSeries.coeff q (H ^ n) +
        if n = 1 then (if q = d then c else 0) else 0 := by
  have h :=
    coeff_pow_add_monomial_sub_pow_of_degree_le
      hH q d hq hd c n
  rw [map_sub, sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

omit [Fintype σ] in
private theorem coeff_subst_lubinTateSeries_add_monomial_of_degree_le
    (e : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (PowerSeries.subst
          (H + MvPowerSeries.monomial d c)
          e.toPowerSeries) =
      MvPowerSeries.coeff q
          (PowerSeries.subst H e.toPowerSeries) +
        π * (if q = d then c else 0) := by
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  have hMconstant :
      MvPowerSeries.constantCoeff
          (MvPowerSeries.monomial d c) = 0 :=
    constantCoeff_monomial_eq_zero_stabilization hd0 c
  have hnewSubst :
      PowerSeries.HasSubst
        (H + MvPowerSeries.monomial d c) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      simp [hH, hMconstant])
  have hHsubst : PowerSeries.HasSubst H :=
    PowerSeries.HasSubst.of_constantCoeff_zero hH
  let oldTerm : ℕ → F.valuationSubring := fun n =>
    PowerSeries.coeff n e.toPowerSeries •
      MvPowerSeries.coeff q (H ^ n)
  let deltaTerm : ℕ → F.valuationSubring := fun n =>
    PowerSeries.coeff n e.toPowerSeries •
      if n = 1 then (if q = d then c else 0) else 0
  have hold : Function.HasFiniteSupport oldTerm := by
    simpa only [oldTerm] using
      PowerSeries.coeff_subst_finite hHsubst e.toPowerSeries q
  have hdelta : Function.HasFiniteSupport deltaTerm := by
    rw [Function.HasFiniteSupport]
    refine (Set.finite_singleton 1).subset ?_
    intro n hn
    simp only [Function.mem_support] at hn
    simp only [Set.mem_singleton_iff]
    by_contra hne
    apply hn
    simp [deltaTerm, hne]
  rw [
    PowerSeries.coeff_subst hnewSubst e.toPowerSeries q,
    PowerSeries.coeff_subst hHsubst e.toPowerSeries q]
  calc
    ∑ᶠ n : ℕ,
        PowerSeries.coeff n e.toPowerSeries •
          MvPowerSeries.coeff q
            ((H + MvPowerSeries.monomial d c) ^ n) =
        (∑ᶠ n : ℕ, (oldTerm n + deltaTerm n)) := by
      apply finsum_congr
      intro n
      rw [coeff_pow_add_monomial_of_degree_le
        hH q d hq hd c n, smul_add]
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        ∑ᶠ n : ℕ, deltaTerm n :=
      finsum_add_distrib hold hdelta
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        PowerSeries.coeff 1 e.toPowerSeries *
          (if q = d then c else 0) := by
      congr 1
      rw [finsum_eq_single _ 1]
      · simp [deltaTerm, smul_eq_mul]
      · intro n hn
        simp [deltaTerm, hn]
    _ = (∑ᶠ n : ℕ, oldTerm n) +
        π * (if q = d then c else 0) := by
      rw [LubinTateSeries.coeff_one_eq_uniformizer]

private theorem coeff_defect_add_monomial_eq_of_degree_le_constantCoeff
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    (hH : MvPowerSeries.constantCoeff H = 0)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 1 ≤ d.degree) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (defect e ebar (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff q (defect e ebar H) +
        if q = d then
          π * ((1 - π ^ (d.degree - 1)) * c)
        else 0 := by
  simp only [
    defect,
    map_sub,
    coeff_subst_lubinTateSeries_add_monomial_of_degree_le
      e hH q d hq hd c,
    coeff_subst_inVariables_add_monomial_of_degree_le
      ebar H q d hq c]
  by_cases hqd : q = d
  · subst q
    simp only [ite_eq_left]
    have hdegree : d.degree = (d.degree - 1) + 1 := by
      omega
    have hpow :
        π ^ d.degree = π * π ^ (d.degree - 1) := by
      calc
        π ^ d.degree =
            π ^ ((d.degree - 1) + 1) :=
          congrArg (fun n : ℕ => π ^ n) hdegree
        _ = π * π ^ (d.degree - 1) := by
          rw [pow_succ, mul_comm]
    rw [hpow]
    ring
  · simp [hqd]

/-- Adding a monomial of degree `d.degree` changes no defect coefficient in
lower total degree and changes the same-degree block only in the `d`
coordinate. -/
theorem coeff_defect_add_monomial_eq_of_degree_le
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L)
    (q d : σ →₀ ℕ) (hq : q.degree ≤ d.degree)
    (hd : 2 ≤ d.degree) (c : F.valuationSubring) :
    MvPowerSeries.coeff q
        (defect e ebar (H + MvPowerSeries.monomial d c)) =
      MvPowerSeries.coeff q (defect e ebar H) +
        if q = d then
          π * ((1 - π ^ (d.degree - 1)) * c)
        else 0 :=
  coeff_defect_add_monomial_eq_of_degree_le_constantCoeff
    e ebar hH.constantCoeff_eq_zero q d hq (by omega) c

private theorem linearForm_eq_sum_monomial_stabilization
    (L : σ → F.valuationSubring) :
    linearForm L =
      ∑ i, MvPowerSeries.monomial
        (Finsupp.single i 1) (L i) := by
  rw [linearForm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.X_def,
    MvPowerSeries.monomial_mul_monomial]
  simp

private theorem coeff_defect_sum_linear_monomials_eq_zero
    (e ebar : LubinTateSeries F π)
    (L : σ → F.valuationSubring)
    (s : Finset σ) (q : σ →₀ ℕ) (hq : q.degree ≤ 1) :
    MvPowerSeries.coeff q
        (defect e ebar
          (∑ i ∈ s, MvPowerSeries.monomial
            (Finsupp.single i 1) (L i))) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hleft :
          PowerSeries.subst
            (0 : MvPowerSeries σ F.valuationSubring)
            e.toPowerSeries = 0 :=
        PowerSeries.subst_zero_of_constantCoeff_zero
          e.constantCoeff_eq_zero
      have hright :
          MvPowerSeries.subst
            (fun i : σ => inVariable ebar i)
            (0 : MvPowerSeries σ F.valuationSubring) = 0 := by
        rw [← MvPowerSeries.substAlgHom_apply
          (inVariable_hasSubst ebar), map_zero]
      simp [defect, hleft, hright]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      have hconstant :
          MvPowerSeries.constantCoeff
            (∑ j ∈ s, MvPowerSeries.monomial
              (Finsupp.single j 1) (L j)) = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro j _
        exact
          constantCoeff_monomial_eq_zero_stabilization
            (Finsupp.single_ne_zero.mpr one_ne_zero) (L j)
      have hq' :
          q.degree ≤ (Finsupp.single i 1).degree := by
        simpa only [Finsupp.degree_single] using hq
      rw [
        coeff_defect_add_monomial_eq_of_degree_le_constantCoeff
          e ebar hconstant q (Finsupp.single i 1) hq'
          (by simp) (L i),
        ih]
      simp

private theorem coeff_defect_linearForm_eq_zero_of_degree_le_one
    (e ebar : LubinTateSeries F π)
    (L : σ → F.valuationSubring)
    (q : σ →₀ ℕ) (hq : q.degree ≤ 1) :
    MvPowerSeries.coeff q (defect e ebar (linearForm L)) = 0 := by
  rw [linearForm_eq_sum_monomial_stabilization]
  simpa using
    coeff_defect_sum_linear_monomials_eq_zero
      e ebar L Finset.univ q hq

/-- The same-uniformizer defect of a series with prescribed linear term has
no constant or linear coefficient. -/
theorem two_le_order_defect
    (e ebar : LubinTateSeries F π)
    {H : MvPowerSeries σ F.valuationSubring}
    {L : σ → F.valuationSubring} (hH : HasLinearTerm H L) :
    (2 : ℕ∞) ≤ (defect e ebar H).order := by
  classical
  apply MvPowerSeries.nat_le_order
  intro q hq
  have hqle : q.degree ≤ 1 :=
    Nat.le_of_lt_succ (by simpa using hq)
  have hcoeff :
      ∀ r : σ →₀ ℕ, r.degree ≤ 1 →
        MvPowerSeries.coeff r H =
          MvPowerSeries.coeff r (linearForm L) := by
    intro r hr
    have hlt :
        (r.degree : ℕ∞) < (H - linearForm L).order :=
      by
        have hrNat : r.degree < 2 := Nat.lt_succ_of_le hr
        have hrCast : (r.degree : ℕ∞) < (2 : ℕ∞) := by
          exact_mod_cast hrNat
        exact hrCast.trans_le hH
    have hzero := MvPowerSeries.coeff_of_lt_order hlt
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero
  have hdefect :
      MvPowerSeries.coeff q (defect e ebar H) =
        MvPowerSeries.coeff q
          (defect e ebar (linearForm L)) :=
    coeff_defect_eq_of_coeff_eq_degree_le
      e ebar hH.constantCoeff_eq_zero
      (constantCoeff_linearForm L)
      (m := 1) hcoeff hqle
  rw [hdefect]
  exact
    coeff_defect_linearForm_eq_zero_of_degree_le_one
      e ebar L q hqle

end SameUniformizer
end LubinTate

end

end
