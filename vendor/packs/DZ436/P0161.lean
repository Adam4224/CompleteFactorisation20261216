-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0143
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.IsSepClosed
public import DZ436.P0036
public import DZ436.P0154

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.FiniteLevel.NormUniformizer
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The uniformizer norm identity: the uniformizer norm in the equal-characteristic level field

For a primitive level-`n+1` division point `λ`, its Eisenstein minimal
polynomial has constant coefficient `T`.  The power-basis norm formula
therefore gives the norm identity `N(-λ) = T`.
-/

noncomputable section


open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The constant coefficient of the primitive division polynomial is the
Laurent-series uniformizer `T`. -/
theorem equalCharacteristicLubinTatePrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicLubinTatePrimitivePolynomial F n).coeff 0 =
      equalCharacteristicLaurentUniformizer F := by
  rw [← equalCharacteristicLubinTateIntegralPrimitivePolynomial_map]
  rw [Polynomial.coeff_map,
    equalCharacteristicLubinTateIntegralPrimitivePolynomial_coeff_zero]
  rfl

/-- The chosen primitive point, regarded as the generator of its level
field. -/
noncomputable def equalCharacteristicLubinTateLevelGenerator
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) : equalCharacteristicLubinTateLevelField F n :=
  IntermediateField.AdjoinSimple.gen F.residueField⸨X⸩
    (chosenEqualCharacteristicLubinTatePrimitiveRoot F n)

/-- States the theorem `equalCharacteristicLubinTateLevelGenerator_eq_powerBasis_gen`. -/
theorem equalCharacteristicLubinTateLevelGenerator_eq_powerBasis_gen
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    equalCharacteristicLubinTateLevelGenerator F n =
      (IntermediateField.adjoin.powerBasis
        (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)).gen := by
  apply Subtype.ext
  simp [equalCharacteristicLubinTateLevelGenerator,
    equalCharacteristicLubinTateLevelField,
    IntermediateField.adjoin.powerBasis_gen]

/-- The norm of a negative element, isolated from the large concrete
Lubin--Tate level-field expression. -/
private theorem algebraNorm_neg
    {R S : Type*} [Field R] [Field S] [Algebra R S] (x : S) :
    Algebra.norm R (-x) = (-1) ^ Module.finrank R S * Algebra.norm R x := by
  rw [show -x = algebraMap R S (-1) * x by simp]
  rw [map_mul, Algebra.norm_algebraMap]

/-- The uniformizer norm identity, uniformizer part: the norm of the negative primitive
division point is exactly `T`. -/
theorem equalCharacteristicLubinTate_norm_neg_levelGenerator
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Algebra.norm F.residueField⸨X⸩
        (-equalCharacteristicLubinTateLevelGenerator F n) =
      equalCharacteristicLaurentUniformizer F := by
  let pb := IntermediateField.adjoin.powerBasis
    (chosenEqualCharacteristicLubinTatePrimitiveRoot_isIntegral F n)
  have hmin : minpoly F.residueField⸨X⸩ pb.gen =
      equalCharacteristicLubinTatePrimitivePolynomial F n := by
    simpa [pb, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen] using
      (equalCharacteristicLubinTatePrimitivePolynomial_eq_minpoly F n).symm
  have hfinrank : Module.finrank F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) = pb.dim := by
    simpa [equalCharacteristicLubinTateLevelField, pb] using pb.finrank
  rw [algebraNorm_neg,
    equalCharacteristicLubinTateLevelGenerator_eq_powerBasis_gen,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    hmin, equalCharacteristicLubinTatePrimitivePolynomial_coeff_zero]
  rw [hfinrank]
  simp only [pb, IntermediateField.adjoin.powerBasis_dim]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.ChangedUniformizer
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: changing the equal-characteristic uniformizer

If `u` is a unit of `κ[[T]]`, then `uT` is again a uniformizer.  This file
repeats the mechanical part of the Lubin--Tate construction with

`P_{uT}(Y) = Y^q + uT Y`.

The primitive level polynomial is monic and Eisenstein at `(T)`, hence
irreducible over `κ((T))`; its simple root extension has degree
`(q - 1)q^n`, and the norm of the negative generator is exactly `uT`.
This is the changed-uniformizer algebra used in the proof of the completed theta-intertwining theorem.
-/

noncomputable section


open scoped PowerSeries LaurentSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The changed integral uniformizer `uT`, for `u ∈ κ[[T]]ˣ`. -/
noncomputable def equalCharacteristicChangedIntegralUniformizer
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    F.residueField⟦X⟧ :=
  (a : F.residueField⟦X⟧) * PowerSeries.X

/-- The changed uniformizer `uT` in `κ((T))`. -/
noncomputable def equalCharacteristicChangedLaurentUniformizer
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    F.residueField⸨X⸩ :=
  algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
    (equalCharacteristicChangedIntegralUniformizer F a)

/-- The Laurent-series unit corresponding to the integral unit `a`. -/
noncomputable def equalCharacteristicChangedLaurentUnit
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    F.residueField⸨X⸩ˣ :=
  Units.map (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) a

/-- The changed parameter really is the changed parameter `uT`. -/
theorem equalCharacteristicChangedLaurentUniformizer_eq_unit_mul
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedLaurentUniformizer F a =
      (equalCharacteristicChangedLaurentUnit F a : F.residueField⸨X⸩) *
        equalCharacteristicLaurentUniformizer F := by
  simp [equalCharacteristicChangedLaurentUniformizer,
    equalCharacteristicChangedIntegralUniformizer,
    equalCharacteristicChangedLaurentUnit,
    equalCharacteristicLaurentUniformizer]

/-- Changing the Laurent uniformizer by the unit one leaves it unchanged. -/
@[simp]
theorem equalCharacteristicChangedLaurentUniformizer_one
    (F : LocalField.{u, v} K) :
    equalCharacteristicChangedLaurentUniformizer F 1 =
      equalCharacteristicLaurentUniformizer F := by
  simp [equalCharacteristicChangedLaurentUniformizer_eq_unit_mul,
    equalCharacteristicChangedLaurentUnit]

/-- A unit multiple of the integral uniformizer is nonzero. -/
theorem equalCharacteristicChangedIntegralUniformizer_ne_zero
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedIntegralUniformizer F a ≠ 0 := by
  exact mul_ne_zero a.ne_zero PowerSeries.X_ne_zero

/-- The changed Laurent uniformizer is nonzero. -/
theorem equalCharacteristicChangedLaurentUniformizer_ne_zero
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedLaurentUniformizer F a ≠ 0 := by
  rw [equalCharacteristicChangedLaurentUniformizer]
  intro h
  apply equalCharacteristicChangedIntegralUniformizer_ne_zero F a
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := F.residueField)
  rw [map_zero]
  change (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩)
      (equalCharacteristicChangedIntegralUniformizer F a) = 0
  exact h

/-- The integral Lubin--Tate polynomial attached to `uT`. -/
noncomputable def equalCharacteristicChangedIntegralPiPolynomial
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    Polynomial F.residueField⟦X⟧ :=
  Polynomial.X ^ Nat.card F.residueField +
    Polynomial.C (equalCharacteristicChangedIntegralUniformizer F a) *
      Polynomial.X

/-- The changed integral `π`-polynomial is monic. -/
theorem equalCharacteristicChangedIntegralPiPolynomial_monic
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedIntegralPiPolynomial F a).Monic := by
  rw [equalCharacteristicChangedIntegralPiPolynomial]
  refine (Polynomial.monic_X_pow _).add_of_left ?_
  rw [Polynomial.degree_C_mul_X
      (equalCharacteristicChangedIntegralUniformizer_ne_zero F a),
    Polynomial.degree_X_pow]
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- The changed integral `π`-polynomial has degree equal to the residue-field cardinality. -/
theorem equalCharacteristicChangedIntegralPiPolynomial_natDegree
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedIntegralPiPolynomial F a).natDegree =
      Nat.card F.residueField := by
  rw [equalCharacteristicChangedIntegralPiPolynomial,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow _
  · rw [Polynomial.natDegree_X_pow,
      Polynomial.natDegree_C_mul_X _
        (equalCharacteristicChangedIntegralUniformizer_ne_zero F a)]
    exact (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- The compositional iterate of `P_{uT}` over `κ[[T]]`. -/
noncomputable def equalCharacteristicChangedIntegralPiPolynomialIterate
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Polynomial F.residueField⟦X⟧ :=
  (equalCharacteristicChangedIntegralPiPolynomial F a).comp^[n] Polynomial.X

/-- The `n`-fold changed integral `π`-polynomial has degree `q ^ n`. -/
theorem equalCharacteristicChangedIntegralPiPolynomialIterate_natDegree
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPiPolynomialIterate F a n).natDegree =
      Nat.card F.residueField ^ n := by
  rw [equalCharacteristicChangedIntegralPiPolynomialIterate,
    Polynomial.natDegree_iterate_comp,
    equalCharacteristicChangedIntegralPiPolynomial_natDegree,
    Polynomial.natDegree_X, mul_one]

/-- The successor iterate is obtained by one more composition with the changed `π`-polynomial. -/
theorem equalCharacteristicChangedIntegralPiPolynomialIterate_succ
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedIntegralPiPolynomialIterate F a (n + 1) =
      (equalCharacteristicChangedIntegralPiPolynomial F a).comp
        (equalCharacteristicChangedIntegralPiPolynomialIterate F a n) := by
  rw [equalCharacteristicChangedIntegralPiPolynomialIterate,
    Function.iterate_succ_apply']
  rfl

/-- Every iterate of the changed integral `π`-polynomial is monic. -/
theorem equalCharacteristicChangedIntegralPiPolynomialIterate_monic
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPiPolynomialIterate F a n).Monic := by
  induction n with
  | zero => simp [equalCharacteristicChangedIntegralPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicChangedIntegralPiPolynomialIterate_succ]
      exact (equalCharacteristicChangedIntegralPiPolynomial_monic F a).comp ih
        (by
          rw [equalCharacteristicChangedIntegralPiPolynomialIterate_natDegree]
          exact pow_ne_zero n (ne_of_gt
            (Nat.zero_lt_one.trans
              (Finite.one_lt_card : 1 < Nat.card F.residueField))))

/-- Reducing coefficients sends the changed integral `π`-polynomial to `X ^ q`. -/
theorem equalCharacteristicChangedIntegralPiPolynomial_map_constantCoeff
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedIntegralPiPolynomial F a).map
        (PowerSeries.constantCoeff (R := F.residueField)) =
      Polynomial.X ^ Nat.card F.residueField := by
  simp [equalCharacteristicChangedIntegralPiPolynomial,
    equalCharacteristicChangedIntegralUniformizer]

/-- Reducing coefficients sends the `n`-fold changed `π`-iterate to `X ^ (q ^ n)`. -/
theorem equalCharacteristicChangedIntegralPiPolynomialIterate_map_constantCoeff
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPiPolynomialIterate F a n).map
        (PowerSeries.constantCoeff (R := F.residueField)) =
      Polynomial.X ^ (Nat.card F.residueField ^ n) := by
  induction n with
  | zero =>
      simp [equalCharacteristicChangedIntegralPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicChangedIntegralPiPolynomialIterate_succ,
        Polynomial.map_comp,
        equalCharacteristicChangedIntegralPiPolynomial_map_constantCoeff,
        ih]
      simp [← pow_mul, pow_succ]

/-- Every changed integral `π`-iterate vanishes at zero. -/
theorem equalCharacteristicChangedIntegralPiPolynomialIterate_eval_zero
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPiPolynomialIterate F a n).eval 0 = 0 := by
  induction n with
  | zero =>
      simp [equalCharacteristicChangedIntegralPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicChangedIntegralPiPolynomialIterate_succ,
        Polynomial.eval_comp, ih]
      simp [equalCharacteristicChangedIntegralPiPolynomial,
        ne_of_gt (Nat.zero_lt_one.trans
          (Finite.one_lt_card : 1 < Nat.card F.residueField))]

/-- The integral primitive level-`n+1` polynomial for `uT`. -/
noncomputable def equalCharacteristicChangedIntegralPrimitivePolynomial
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Polynomial F.residueField⟦X⟧ :=
  equalCharacteristicChangedIntegralPiPolynomialIterate F a n ^
      (Nat.card F.residueField - 1) +
    Polynomial.C (equalCharacteristicChangedIntegralUniformizer F a)

/-- The changed integral primitive polynomial has degree `(q - 1) * q ^ n`. -/
theorem equalCharacteristicChangedIntegralPrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).natDegree =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [equalCharacteristicChangedIntegralPrimitivePolynomial]
  have hpos :
      0 < (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n :=
    Nat.mul_pos (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
      (Nat.pow_pos Nat.card_pos)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_pow,
      equalCharacteristicChangedIntegralPiPolynomialIterate_natDegree]
  · rw [Polynomial.natDegree_pow,
      equalCharacteristicChangedIntegralPiPolynomialIterate_natDegree,
      Polynomial.natDegree_C]
    exact hpos

/-- The changed integral primitive polynomial is monic. -/
theorem equalCharacteristicChangedIntegralPrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).Monic := by
  rw [equalCharacteristicChangedIntegralPrimitivePolynomial]
  let A := equalCharacteristicChangedIntegralPiPolynomialIterate F a n
  have hA : A.Monic :=
    equalCharacteristicChangedIntegralPiPolynomialIterate_monic F a n
  have hmain : (A ^ (Nat.card F.residueField - 1)).Monic := hA.pow _
  refine hmain.add_of_left ?_
  rw [Polynomial.degree_C
      (equalCharacteristicChangedIntegralUniformizer_ne_zero F a),
    Polynomial.degree_eq_natDegree hmain.ne_zero,
    Polynomial.natDegree_pow,
    equalCharacteristicChangedIntegralPiPolynomialIterate_natDegree]
  exact_mod_cast Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

/-- Reducing the changed integral primitive polynomial yields the expected monomial. -/
theorem equalCharacteristicChangedIntegralPrimitivePolynomial_map_constantCoeff
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).map
        (PowerSeries.constantCoeff (R := F.residueField)) =
      Polynomial.X ^
        ((Nat.card F.residueField - 1) * Nat.card F.residueField ^ n) := by
  simp [equalCharacteristicChangedIntegralPrimitivePolynomial,
    equalCharacteristicChangedIntegralPiPolynomialIterate_map_constantCoeff,
    equalCharacteristicChangedIntegralUniformizer, ← pow_mul, Nat.mul_comm]

/-- The constant coefficient of the changed integral primitive polynomial is the changed uniformizer. -/
theorem equalCharacteristicChangedIntegralPrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).coeff 0 =
      equalCharacteristicChangedIntegralUniformizer F a := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [equalCharacteristicChangedIntegralPrimitivePolynomial,
    equalCharacteristicChangedIntegralPiPolynomialIterate_eval_zero,
    ne_of_gt (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))]

/-- The changed integral uniformizer does not lie in the square of the `X`-adic ideal. -/
theorem equalCharacteristicChangedIntegralUniformizer_notMem_span_X_sq
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedIntegralUniformizer F a ∉
      (Ideal.span ({PowerSeries.X} : Set F.residueField⟦X⟧)) ^ 2 := by
  intro h
  have hmul :=
    (Ideal.span ({PowerSeries.X} : Set F.residueField⟦X⟧) ^ 2).mul_mem_left
      (↑a⁻¹ : F.residueField⟦X⟧) h
  apply powerSeries_X_notMem_span_X_sq F.residueField
  simpa [equalCharacteristicChangedIntegralUniformizer, mul_assoc] using hmul

/-- The changed primitive polynomial is Eisenstein at `(T)`. -/
theorem equalCharacteristicChangedIntegralPrimitivePolynomial_isEisensteinAt
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).IsEisensteinAt
      (Ideal.span ({PowerSeries.X} : Set F.residueField⟦X⟧)) := by
  let Q := equalCharacteristicChangedIntegralPrimitivePolynomial F a n
  let d := (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n
  have hmonic : Q.Monic :=
    equalCharacteristicChangedIntegralPrimitivePolynomial_monic F a n
  refine hmonic.isEisensteinAt_of_mem_of_notMem
    PowerSeries.span_X_isPrime.ne_top ?_ ?_
  · intro i hi
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    have hcoeff :
        PowerSeries.constantCoeff
            ((equalCharacteristicChangedIntegralPrimitivePolynomial F a n).coeff i) =
          (Polynomial.X ^ d : Polynomial F.residueField).coeff i := by
      simpa only [Polynomial.coeff_map, d] using
        congrArg (fun p : Polynomial F.residueField ↦ p.coeff i)
          (equalCharacteristicChangedIntegralPrimitivePolynomial_map_constantCoeff
            F a n)
    have hid : i < d := by
      simpa [Q, d,
        equalCharacteristicChangedIntegralPrimitivePolynomial_natDegree] using hi
    simpa [d, Polynomial.coeff_X_pow, ne_of_lt hid] using hcoeff
  · rw [equalCharacteristicChangedIntegralPrimitivePolynomial_coeff_zero]
    exact equalCharacteristicChangedIntegralUniformizer_notMem_span_X_sq F a

/-- The changed integral primitive polynomial is irreducible by Eisenstein's criterion. -/
theorem equalCharacteristicChangedIntegralPrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Irreducible (equalCharacteristicChangedIntegralPrimitivePolynomial F a n) := by
  apply (equalCharacteristicChangedIntegralPrimitivePolynomial_isEisensteinAt
    F a n).irreducible
    PowerSeries.span_X_isPrime
    (equalCharacteristicChangedIntegralPrimitivePolynomial_monic F a n).isPrimitive
  rw [equalCharacteristicChangedIntegralPrimitivePolynomial_natDegree]
  exact Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)

/-- The Laurent-series Lubin--Tate polynomial for the changed uniformizer. -/
noncomputable def equalCharacteristicChangedPiPolynomial
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    Polynomial F.residueField⸨X⸩ :=
  (equalCharacteristicChangedIntegralPiPolynomial F a).map
    (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩)

/-- Expands the changed Laurent `π`-polynomial as `X ^ q + π * X`. -/
theorem equalCharacteristicChangedPiPolynomial_eq
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedPiPolynomial F a =
      Polynomial.X ^ Nat.card F.residueField +
        Polynomial.C (equalCharacteristicChangedLaurentUniformizer F a) *
          Polynomial.X := by
  simp [equalCharacteristicChangedPiPolynomial,
    equalCharacteristicChangedIntegralPiPolynomial,
    equalCharacteristicChangedLaurentUniformizer]

/-- The changed Laurent `π`-polynomial has degree equal to the residue-field cardinality. -/
theorem equalCharacteristicChangedPiPolynomial_natDegree
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedPiPolynomial F a).natDegree =
      Nat.card F.residueField := by
  rw [equalCharacteristicChangedPiPolynomial,
    (equalCharacteristicChangedIntegralPiPolynomial_monic F a).natDegree_map,
    equalCharacteristicChangedIntegralPiPolynomial_natDegree]

/-- The compositional iterate of `P_{uT}` over `κ((T))`. -/
noncomputable def equalCharacteristicChangedPiPolynomialIterate
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Polynomial F.residueField⸨X⸩ :=
  (equalCharacteristicChangedPiPolynomial F a).comp^[n] Polynomial.X

/-- The `n`-fold changed Laurent `π`-iterate has degree `q ^ n`. -/
theorem equalCharacteristicChangedPiPolynomialIterate_natDegree
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedPiPolynomialIterate F a n).natDegree =
      Nat.card F.residueField ^ n := by
  rw [equalCharacteristicChangedPiPolynomialIterate,
    Polynomial.natDegree_iterate_comp,
    equalCharacteristicChangedPiPolynomial_natDegree,
      Polynomial.natDegree_X, mul_one]

/-- A successor Laurent `π`-iterate is one further composition. -/
theorem equalCharacteristicChangedPiPolynomialIterate_succ
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedPiPolynomialIterate F a (n + 1) =
      (equalCharacteristicChangedPiPolynomial F a).comp
        (equalCharacteristicChangedPiPolynomialIterate F a n) := by
  rw [equalCharacteristicChangedPiPolynomialIterate,
    Function.iterate_succ_apply']
  rfl

/-- Base change carries the integral `π`-iterate to the Laurent `π`-iterate. -/
theorem equalCharacteristicChangedIntegralPiPolynomialIterate_map
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedIntegralPiPolynomialIterate F a n).map
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) =
      equalCharacteristicChangedPiPolynomialIterate F a n := by
  induction n with
  | zero =>
      simp [equalCharacteristicChangedIntegralPiPolynomialIterate,
        equalCharacteristicChangedPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicChangedIntegralPiPolynomialIterate_succ,
        equalCharacteristicChangedPiPolynomialIterate_succ,
        Polynomial.map_comp, equalCharacteristicChangedPiPolynomial, ih]

/-- The Laurent-series primitive polynomial for the changed uniformizer. -/
noncomputable def equalCharacteristicChangedPrimitivePolynomial
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Polynomial F.residueField⸨X⸩ :=
  (equalCharacteristicChangedIntegralPrimitivePolynomial F a n).map
    (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩)

/-- Expands the changed primitive polynomial using the changed `π`-iterate. -/
theorem equalCharacteristicChangedPrimitivePolynomial_eq
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedPrimitivePolynomial F a n =
      equalCharacteristicChangedPiPolynomialIterate F a n ^
          (Nat.card F.residueField - 1) +
        Polynomial.C (equalCharacteristicChangedLaurentUniformizer F a) := by
  simp [equalCharacteristicChangedPrimitivePolynomial,
    equalCharacteristicChangedIntegralPrimitivePolynomial,
    equalCharacteristicChangedIntegralPiPolynomialIterate_map,
    equalCharacteristicChangedLaurentUniformizer]

/-- The changed primitive polynomial has degree `(q - 1) * q ^ n`. -/
theorem equalCharacteristicChangedPrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedPrimitivePolynomial F a n).natDegree =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [equalCharacteristicChangedPrimitivePolynomial,
    (equalCharacteristicChangedIntegralPrimitivePolynomial_monic F a n).natDegree_map,
    equalCharacteristicChangedIntegralPrimitivePolynomial_natDegree]

/-- The changed primitive polynomial over the Laurent field is monic. -/
theorem equalCharacteristicChangedPrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedPrimitivePolynomial F a n).Monic := by
  exact (equalCharacteristicChangedIntegralPrimitivePolynomial_monic F a n).map _

/-- The changed primitive polynomial over the Laurent field is irreducible. -/
theorem equalCharacteristicChangedPrimitivePolynomial_irreducible
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Irreducible (equalCharacteristicChangedPrimitivePolynomial F a n) := by
  exact
    (equalCharacteristicChangedIntegralPrimitivePolynomial_monic F a n).irreducible_iff_irreducible_map_fraction_map.mp
      (equalCharacteristicChangedIntegralPrimitivePolynomial_irreducible F a n)

/-- The changed Laurent uniformizer is the primitive polynomial's constant coefficient. -/
theorem equalCharacteristicChangedPrimitivePolynomial_coeff_zero
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedPrimitivePolynomial F a n).coeff 0 =
      equalCharacteristicChangedLaurentUniformizer F a := by
  rw [equalCharacteristicChangedPrimitivePolynomial, Polynomial.coeff_map,
    equalCharacteristicChangedIntegralPrimitivePolynomial_coeff_zero]
  rfl

/-- The derivative of the changed `π`-polynomial is the constant changed uniformizer. -/
theorem equalCharacteristicChangedPiPolynomial_derivative
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedPiPolynomial F a).derivative =
      Polynomial.C (equalCharacteristicChangedLaurentUniformizer F a) := by
  simp [equalCharacteristicChangedPiPolynomial_eq,
    Polynomial.derivative_pow, residueField_natCard_cast_eq_zero F]

/-- The derivative of the `n`-fold changed `π`-iterate is the `n`th uniformizer power. -/
theorem equalCharacteristicChangedPiPolynomialIterate_derivative
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedPiPolynomialIterate F a n).derivative =
      Polynomial.C (equalCharacteristicChangedLaurentUniformizer F a ^ n) := by
  induction n with
  | zero => simp [equalCharacteristicChangedPiPolynomialIterate]
  | succ n ih =>
      rw [equalCharacteristicChangedPiPolynomialIterate_succ,
        Polynomial.derivative_comp, ih,
        equalCharacteristicChangedPiPolynomial_derivative]
      simp [pow_succ]

/-- Every iterate of the changed Laurent `π`-polynomial is separable. -/
theorem equalCharacteristicChangedPiPolynomialIterate_separable
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedPiPolynomialIterate F a n).Separable := by
  rw [Polynomial.separable_def']
  refine ⟨0,
    Polynomial.C ((equalCharacteristicChangedLaurentUniformizer F a ^ n)⁻¹), ?_⟩
  rw [equalCharacteristicChangedPiPolynomialIterate_derivative]
  simp only [zero_mul, zero_add]
  rw [← map_mul,
    inv_mul_cancel₀ (pow_ne_zero n
      (equalCharacteristicChangedLaurentUniformizer_ne_zero F a)), map_one]

/-- The successor `π`-iterate factors through the current iterate and primitive factor. -/
theorem equalCharacteristicChangedPiPolynomialIterate_succ_factor
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedPiPolynomialIterate F a (n + 1) =
      equalCharacteristicChangedPiPolynomialIterate F a n *
        equalCharacteristicChangedPrimitivePolynomial F a n := by
  have hq : Nat.card F.residueField ≠ 0 :=
    ne_of_gt (Nat.zero_lt_one.trans
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
  rw [equalCharacteristicChangedPiPolynomialIterate_succ,
    equalCharacteristicChangedPiPolynomial_eq,
    equalCharacteristicChangedPrimitivePolynomial_eq]
  simp only [Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp]
  rw [← pow_sub_one_mul hq]
  ring

/-- The changed primitive polynomial is separable. -/
theorem equalCharacteristicChangedPrimitivePolynomial_separable
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedPrimitivePolynomial F a n).Separable := by
  apply Polynomial.Separable.of_dvd
    (equalCharacteristicChangedPiPolynomialIterate_separable F a (n + 1))
  exact ⟨equalCharacteristicChangedPiPolynomialIterate F a n,
    by simpa [mul_comm] using
      (equalCharacteristicChangedPiPolynomialIterate_succ_factor F a n)⟩

/-- The changed primitive polynomial has a root in the separable closure. -/
theorem exists_equalCharacteristicChangedPrimitivePolynomial_root
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    ∃ x : SeparableClosure F.residueField⸨X⸩,
      ((equalCharacteristicChangedPrimitivePolynomial F a n).map
        (equalCharacteristicSeparableBaseHom F)).IsRoot x := by
  let φ := equalCharacteristicSeparableBaseHom F
  let Q := equalCharacteristicChangedPrimitivePolynomial F a n
  have hdeg : (Q.map φ).degree ≠ 0 := by
    have hnat : 0 < (Q.map φ).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective φ.injective,
        equalCharacteristicChangedPrimitivePolynomial_natDegree]
      exact Nat.mul_pos
        (Nat.sub_pos_of_lt
          (Finite.one_lt_card : 1 < Nat.card F.residueField))
        (Nat.pow_pos Nat.card_pos)
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hnat)
  have hsep : (Q.map φ).Separable :=
    (equalCharacteristicChangedPrimitivePolynomial_separable F a n).map
  exact IsSepClosed.exists_root (Q.map φ) hdeg hsep

/-- A chosen changed-uniformizer primitive level root. -/
noncomputable def chosenEqualCharacteristicChangedPrimitiveRoot
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    SeparableClosure F.residueField⸨X⸩ :=
  Classical.choose (exists_equalCharacteristicChangedPrimitivePolynomial_root F a n)

/-- The chosen changed primitive element is a root of the base-changed polynomial. -/
theorem chosenEqualCharacteristicChangedPrimitiveRoot_isRoot
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    ((equalCharacteristicChangedPrimitivePolynomial F a n).map
      (equalCharacteristicSeparableBaseHom F)).IsRoot
        (chosenEqualCharacteristicChangedPrimitiveRoot F a n) :=
  Classical.choose_spec
    (exists_equalCharacteristicChangedPrimitivePolynomial_root F a n)

/-- The chosen changed primitive root is integral over the Laurent base field. -/
theorem chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    IsIntegral F.residueField⸨X⸩
      (chosenEqualCharacteristicChangedPrimitiveRoot F a n) := by
  refine ⟨equalCharacteristicChangedPrimitivePolynomial F a n,
    equalCharacteristicChangedPrimitivePolynomial_monic F a n, ?_⟩
  rw [← equalCharacteristicSeparableBaseHom_eq_algebraMap]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenEqualCharacteristicChangedPrimitiveRoot_isRoot F a n)

/-- The changed primitive polynomial is the minimal polynomial of the chosen root. -/
theorem equalCharacteristicChangedPrimitivePolynomial_eq_minpoly
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    equalCharacteristicChangedPrimitivePolynomial F a n =
      minpoly F.residueField⸨X⸩
        (chosenEqualCharacteristicChangedPrimitiveRoot F a n) := by
  apply minpoly.eq_of_irreducible_of_monic
    (equalCharacteristicChangedPrimitivePolynomial_irreducible F a n)
    _ (equalCharacteristicChangedPrimitivePolynomial_monic F a n)
  rw [Polynomial.aeval_def, ← equalCharacteristicSeparableBaseHom_eq_algebraMap]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using
    (chosenEqualCharacteristicChangedPrimitiveRoot_isRoot F a n)

/-- The simple level field for the changed uniformizer. -/
@[reducible]
noncomputable def equalCharacteristicChangedLevelField
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    IntermediateField F.residueField⸨X⸩
      (SeparableClosure F.residueField⸨X⸩) :=
  IntermediateField.adjoin F.residueField⸨X⸩
    {chosenEqualCharacteristicChangedPrimitiveRoot F a n}

/-- The changed Lubin–Tate level field is finite-dimensional over the Laurent field. -/
theorem equalCharacteristicChangedLevelField_finiteDimensional
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicChangedLevelField F a n) :=
  IntermediateField.adjoin.finiteDimensional
    (chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral F a n)

/-- The changed level field has degree `(q - 1) * q ^ n`. -/
theorem equalCharacteristicChangedLevelField_finrank
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    Module.finrank F.residueField⸨X⸩
      (equalCharacteristicChangedLevelField F a n) =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  calc
    Module.finrank F.residueField⸨X⸩
        (equalCharacteristicChangedLevelField F a n) =
        (minpoly F.residueField⸨X⸩
          (chosenEqualCharacteristicChangedPrimitiveRoot F a n)).natDegree := by
      unfold equalCharacteristicChangedLevelField
      exact IntermediateField.adjoin.finrank
        (chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral F a n)
    _ = (Nat.card F.residueField - 1) *
        Nat.card F.residueField ^ n := by
      rw [← equalCharacteristicChangedPrimitivePolynomial_eq_minpoly,
        equalCharacteristicChangedPrimitivePolynomial_natDegree]

/-- The chosen root as a generator of its changed-uniformizer level field. -/
noncomputable def equalCharacteristicChangedLevelGenerator
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    equalCharacteristicChangedLevelField F a n :=
  IntermediateField.AdjoinSimple.gen F.residueField⸨X⸩
    (chosenEqualCharacteristicChangedPrimitiveRoot F a n)

/-- The chosen changed level generator agrees with the generator of its power basis. -/
theorem equalCharacteristicChangedLevelGenerator_eq_powerBasis_gen
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    equalCharacteristicChangedLevelGenerator F a n =
      (IntermediateField.adjoin.powerBasis
        (chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral F a n)).gen := by
  apply Subtype.ext
  simp [equalCharacteristicChangedLevelGenerator,
    equalCharacteristicChangedLevelField,
    IntermediateField.adjoin.powerBasis_gen]

/-- The norm of a negative element, separated from the changed level field's
large concrete type. -/
private theorem changedAlgebraNorm_neg
    {R S : Type*} [Field R] [Field S] [Algebra R S] (x : S) :
    Algebra.norm R (-x) = (-1) ^ Module.finrank R S * Algebra.norm R x := by
  rw [show -x = algebraMap R S (-1) * x by simp]
  rw [map_mul, Algebra.norm_algebraMap]

/-- The completed theta-intertwining theorem, changed-uniformizer norm identity:
`N(-λ_{uT,n+1}) = uT`. -/
theorem equalCharacteristicChanged_norm_neg_levelGenerator
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    Algebra.norm F.residueField⸨X⸩
        (-equalCharacteristicChangedLevelGenerator F a n) =
      equalCharacteristicChangedLaurentUniformizer F a := by
  let pb := IntermediateField.adjoin.powerBasis
    (chosenEqualCharacteristicChangedPrimitiveRoot_isIntegral F a n)
  have hmin : minpoly F.residueField⸨X⸩ pb.gen =
      equalCharacteristicChangedPrimitivePolynomial F a n := by
    simpa [pb, IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen] using
      (equalCharacteristicChangedPrimitivePolynomial_eq_minpoly F a n).symm
  have hfinrank : Module.finrank F.residueField⸨X⸩
      (equalCharacteristicChangedLevelField F a n) = pb.dim := by
    unfold equalCharacteristicChangedLevelField
    exact pb.finrank
  rw [changedAlgebraNorm_neg,
    equalCharacteristicChangedLevelGenerator_eq_powerBasis_gen,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  change (-1) ^ Module.finrank F.residueField⸨X⸩
      (equalCharacteristicChangedLevelField F a n) *
      ((-1) ^ pb.dim *
        (minpoly F.residueField⸨X⸩ pb.gen).coeff 0) =
    equalCharacteristicChangedLaurentUniformizer F a
  rw [hmin, equalCharacteristicChangedPrimitivePolynomial_coeff_zero]
  rw [hfinrank]
  simp only [pb, IntermediateField.adjoin.powerBasis_dim]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.LevelAlgebra
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: canonical algebra and norm subgroup at a finite level

This light leaf names the canonical base algebra and its norm subgroup once,
so the later inclusion and index arguments do not repeat expensive fallback
typeclass searches.
-/

noncomputable section


open scoped LaurentSeries

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

noncomputable local instance equalCharacteristicLaurentSeriesField
    (F : LocalField K) : Field F.residueField⸨X⸩ :=
  @HahnSeries.instField ℤ F.residueField Int.instAddCommGroup
    Int.instLinearOrder Int.instIsOrderedAddMonoid inferInstance

noncomputable local instance equalCharacteristicLaurentSeriesMonoid
    (F : LocalField K) : Monoid F.residueField⸨X⸩ :=
  @CommMonoid.toMonoid F.residueField⸨X⸩
    (@CommRing.toCommMonoid F.residueField⸨X⸩
      (@Field.toCommRing F.residueField⸨X⸩
        (equalCharacteristicLaurentSeriesField F)))

attribute [local instance]
  equalCharacteristicLubinTateLevelFieldAlgebra
  equalCharacteristicLubinTateLevelFieldSMul
  equalCharacteristicLubinTateLevelFieldModule

/-- The canonical base algebra on the explicit Lubin--Tate level field. -/
@[reducible] noncomputable def equalCharacteristicLubinTateLevelAlgebra
    (F : LocalField K) [CharP K F.residueCharacteristic] (n : ℕ) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
  equalCharacteristicLubinTateLevelFieldAlgebra F n

/-- The norm subgroup of the explicit Lubin--Tate level, with the canonical
base algebra fixed once for downstream statements. -/
noncomputable def equalCharacteristicLubinTateNormSubgroup
    (F : LocalField K) [CharP K F.residueCharacteristic] (n : ℕ) :
    Subgroup F.residueField⸨X⸩ˣ := by
  letI : Algebra F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelAlgebra F n
  exact LocalFieldTheory.localNormSubgroup F.residueField⸨X⸩
    (equalCharacteristicLubinTateLevelField F n)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.ChangedPolynomialEvaluation
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: evaluation of changed Lubin--Tate polynomials

This small interface identifies the changed polynomials over `k((T))`
with their ambient Lubin--Tate endomorphisms.  Keeping the evaluation layer
separate avoids rebuilding the larger algebraic changed-uniformizer
construction when it is used at completed points.
-/

noncomputable section

open scoped LaurentSeries PowerSeries Polynomial

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- Evaluation of the changed Lubin--Tate polynomial in any compatible
ambient field is the corresponding distinguished endomorphism. -/
theorem equalCharacteristicChangedPiPolynomial_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (x : A) :
    Polynomial.eval₂ φ x (equalCharacteristicChangedPiPolynomial F a) =
      equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicChangedLaurentUniformizer F a)) x := by
  rw [equalCharacteristicChangedPiPolynomial_eq]
  simp [equalCharacteristicLubinTateAmbientPiEnd_apply]

/-- Evaluation commutes with every compositional iterate of the changed
Lubin--Tate polynomial. -/
theorem equalCharacteristicChangedPiPolynomialIterate_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicChangedPiPolynomialIterate F a n) =
      equalCharacteristicLubinTateAmbientPiIterate F
        (φ (equalCharacteristicChangedLaurentUniformizer F a)) n x := by
  have hfun :
      (fun y : A ↦ Polynomial.eval₂ φ y
        (equalCharacteristicChangedPiPolynomial F a)) =
      (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicChangedLaurentUniformizer F a)) y) := by
    funext y
    exact equalCharacteristicChangedPiPolynomial_eval₂ F a φ y
  calc
    Polynomial.eval₂ φ x
        (equalCharacteristicChangedPiPolynomialIterate F a n) =
        (fun y : A ↦ Polynomial.eval₂ φ y
          (equalCharacteristicChangedPiPolynomial F a))^[n] x := by
      rw [equalCharacteristicChangedPiPolynomialIterate,
        Polynomial.iterate_comp_eval₂, Polynomial.eval₂_X]
    _ = (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicChangedLaurentUniformizer F a)) y)^[n] x := by
      exact congrArg (fun f : A → A ↦ f^[n] x) hfun
    _ = equalCharacteristicLubinTateAmbientPiIterate F
        (φ (equalCharacteristicChangedLaurentUniformizer F a)) n x :=
      (equalCharacteristicLubinTateAmbientPiIterate_eq_function_iterate F
        (φ (equalCharacteristicChangedLaurentUniformizer F a)) n x).symm

/-- The changed primitive polynomial evaluates to the defining primitive
Lubin--Tate equation in every compatible ambient field. -/
theorem equalCharacteristicChangedPrimitivePolynomial_eval₂
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicChangedPrimitivePolynomial F a n) =
      equalCharacteristicLubinTateAmbientPiIterate F
          (φ (equalCharacteristicChangedLaurentUniformizer F a)) n x ^
          (Nat.card F.residueField - 1) +
        φ (equalCharacteristicChangedLaurentUniformizer F a) := by
  rw [equalCharacteristicChangedPrimitivePolynomial_eq,
    Polynomial.eval₂_add, Polynomial.eval₂_pow,
    equalCharacteristicChangedPiPolynomialIterate_eval₂,
    Polynomial.eval₂_C]

/-- A point killed exactly at division level `n + 1` is a root of the changed
primitive polynomial indexed by `n`. -/
theorem equalCharacteristicChangedPrimitivePolynomial_isRoot_of_primitive
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (a : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A)
    (htors : IsEqualCharacteristicLubinTateAmbientTorsion F
      (φ (equalCharacteristicChangedLaurentUniformizer F a)) (n + 1) x)
    (hprimitive : ¬ IsEqualCharacteristicLubinTateAmbientTorsion F
      (φ (equalCharacteristicChangedLaurentUniformizer F a)) n x) :
    ((equalCharacteristicChangedPrimitivePolynomial F a n).map φ).IsRoot x := by
  let t := φ (equalCharacteristicChangedLaurentUniformizer F a)
  let z := equalCharacteristicLubinTateAmbientPiIterate F t n x
  have hz : z ≠ 0 := hprimitive
  have hend : equalCharacteristicLubinTateAmbientPiEnd F t z = 0 := by
    rw [show equalCharacteristicLubinTateAmbientPiEnd F t z =
        equalCharacteristicLubinTateAmbientPiIterate F t (1 + n) x by
      rw [equalCharacteristicLubinTateAmbientPiIterate_add,
        equalCharacteristicLubinTateAmbientPiIterate_one]]
    rw [Nat.add_comm 1 n]
    exact htors
  have hfactor : z * (z ^ (Nat.card F.residueField - 1) + t) = 0 := by
    rw [equalCharacteristicLubinTateAmbientPiEnd_apply] at hend
    rw [mul_add, mul_comm z t, ← pow_succ']
    rw [Nat.sub_add_cancel
      (Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne')]
    exact hend
  have hequation : z ^ (Nat.card F.residueField - 1) + t = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hz
  change Polynomial.eval x
      ((equalCharacteristicChangedPrimitivePolynomial F a n).map φ) = 0
  rw [Polynomial.eval_map,
    equalCharacteristicChangedPrimitivePolynomial_eval₂]
  exact hequation

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.ChangedCompletedLevel
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the completed changed-uniformizer level

For `u ∈ κ⟦T⟧ˣ`, the theta construction used in the completed theta-intertwining theorem intertwines the
target parameter `T` with the source parameter `u⁻¹T`.  This file therefore
base-changes the primitive polynomial for `u⁻¹T` to the completed maximal-
unramified field, forms its genuine splitting field, and constructs the
primitive analytic evaluation point there.

The repository's primitive polynomial indexed by `n` cuts out division level
`n + 1`; this shift is kept explicit throughout.
-/

noncomputable section

open Filter
open scoped LaurentSeries NNReal Polynomial PowerSeries Topology WithZero


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicChangedCompletedBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

 instance equalCharacteristicChangedCompletedBaseCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] :
    CharP (equalCharacteristicCompletedUnramifiedField F.residueField)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap F.residueField
      (equalCharacteristicCompletedUnramifiedField F.residueField)).injective
    F.residueCharacteristic

noncomputable local instance equalCharacteristicChangedCompletedBaseValuationIsNontrivial
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).IsNontrivial :=
  equalCharacteristicCompletedBaseValuationIsNontrivial k

noncomputable local instance equalCharacteristicChangedCompletedBaseValuationRankOne
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).RankOne :=
  equalCharacteristicCompletedBaseValuationRankOne k

noncomputable local instance equalCharacteristicChangedCompletedBaseNormedField
    (k : Type v) [Field k] :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField k) :=
  equalCharacteristicCompletedBaseNormedField k

/-- The source unit is `u⁻¹`; hence its parameter is `u⁻¹T`, in the
orientation of the theta intertwining relation. -/
noncomputable def equalCharacteristicThetaSourceUnit
    {k : Type*} [Field k] (u : k⟦X⟧ˣ) : k⟦X⟧ˣ :=
  u⁻¹

/-- The primitive polynomial for source parameter `u⁻¹T`, after base change
to `(AlgebraicClosure κ)((T))`. -/
noncomputable def equalCharacteristicChangedCompletedPrimitivePolynomial
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Polynomial (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  (equalCharacteristicChangedPrimitivePolynomial F
      (equalCharacteristicThetaSourceUnit u) n).map
    (algebraMap F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField))

/-- The changed primitive polynomial remains monic after completion. -/
theorem equalCharacteristicChangedCompletedPrimitivePolynomial_monic
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).Monic :=
  (equalCharacteristicChangedPrimitivePolynomial_monic F
    (equalCharacteristicThetaSourceUnit u) n).map _

/-- The completed changed primitive polynomial has degree `(q - 1) * q ^ n`. -/
theorem equalCharacteristicChangedCompletedPrimitivePolynomial_natDegree
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).natDegree =
      (Nat.card F.residueField - 1) * Nat.card F.residueField ^ n := by
  rw [equalCharacteristicChangedCompletedPrimitivePolynomial,
    (equalCharacteristicChangedPrimitivePolynomial_monic F
      (equalCharacteristicThetaSourceUnit u) n).natDegree_map,
    equalCharacteristicChangedPrimitivePolynomial_natDegree]

/-- The genuine splitting field of the source primitive polynomial. -/
def equalCharacteristicChangedCompletedLevelField
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :=
  (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).SplittingField

/-- The splitting field of the completed changed primitive polynomial is a field. -/
instance equalCharacteristicChangedCompletedLevelField_field
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Field (equalCharacteristicChangedCompletedLevelField F u n) := by
  change Field
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).SplittingField
  infer_instance

/-- The changed completed level field is an algebra over the completed unramified field. -/
noncomputable instance equalCharacteristicChangedCompletedLevelField_algebra
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n) := by
  change Algebra (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).SplittingField
  infer_instance

section

local instance equalCharacteristicChangedCompletedLevelField_module
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    @Module (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n)
      (inferInstance : DivisionRing
        (equalCharacteristicCompletedUnramifiedField F.residueField)).toRing.toSemiring
      (inferInstance : AddCommGroup
        (equalCharacteristicChangedCompletedLevelField F u n)).toAddCommMonoid :=
  @Algebra.toModule
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedCompletedLevelField F u n) _ _
    (equalCharacteristicChangedCompletedLevelField_algebra F u n)

/-- The changed completed level field is finite-dimensional over its completed base. -/
instance equalCharacteristicChangedCompletedLevelField_finiteDimensionalInstance
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    FiniteDimensional
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n) := by
  change FiniteDimensional
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).SplittingField
  infer_instance

local instance equalCharacteristicChangedCompletedLevelField_isAlgebraic
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra.IsAlgebraic
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n) :=
  @Algebra.IsAlgebraic.of_finite
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedCompletedLevelField F u n) _ _ _
    (equalCharacteristicChangedCompletedLevelField_algebra F u n)
    (equalCharacteristicChangedCompletedLevelField_finiteDimensionalInstance F u n)

/-- The changed completed level field has the residue characteristic. -/
instance equalCharacteristicChangedCompletedLevelField_charP
    (F : LocalField.{u, v} K) [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    CharP (equalCharacteristicChangedCompletedLevelField F u n)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n)).injective
    F.residueCharacteristic

/-- Comparison with the library splitting-field model. -/
noncomputable def
    equalCharacteristicChangedCompletedLevelFieldEquivSplittingField
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedLevelField F u n ≃ₐ[
      equalCharacteristicCompletedUnramifiedField F.residueField]
      (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).SplittingField :=
  AlgEquiv.refl

/-- Construct a named changed-level element from the splitting-field
model. -/
noncomputable def
    equalCharacteristicChangedCompletedLevelFieldOfSplittingField
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n).SplittingField
      →ₐ[equalCharacteristicCompletedUnramifiedField F.residueField]
        equalCharacteristicChangedCompletedLevelField F u n :=
  (equalCharacteristicChangedCompletedLevelFieldEquivSplittingField
    F u n).symm.toAlgHom

/-- The changed primitive polynomial splits over the named completed level
field. -/
theorem equalCharacteristicChangedCompletedPrimitivePolynomial_splits
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n))).Splits := by
  exact Polynomial.SplittingField.splits
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n)

/-- The roots of the changed primitive polynomial generate the named
completed level field. -/
theorem
    equalCharacteristicChangedCompletedPrimitivePolynomial_adjoin_rootSet
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Algebra.adjoin
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).rootSet
          (equalCharacteristicChangedCompletedLevelField F u n) :
          Set (equalCharacteristicChangedCompletedLevelField F u n)) = ⊤ := by
  exact Polynomial.SplittingField.adjoin_rootSet
    (equalCharacteristicChangedCompletedPrimitivePolynomial F u n)

/-- Supplies finite-dimensionality of the changed completed level field explicitly. -/
theorem equalCharacteristicChangedCompletedLevelField_finiteDimensional
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    FiniteDimensional
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n) := by
  infer_instance

 theorem equalCharacteristicChangedCompletedPrimitivePolynomial_map_degree_ne_zero
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n))).degree ≠ 0 := by
  have hmonic :=
    (equalCharacteristicChangedCompletedPrimitivePolynomial_monic F u n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n))
  rw [Polynomial.degree_eq_natDegree hmonic.ne_zero,
    (equalCharacteristicChangedCompletedPrimitivePolynomial_monic F u n).natDegree_map,
    equalCharacteristicChangedCompletedPrimitivePolynomial_natDegree]
  exact_mod_cast (Nat.mul_pos
    (Nat.sub_pos_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField))
    (Nat.pow_pos Nat.card_pos)).ne'

/-- A chosen primitive division-level `n + 1` point for source parameter
`u⁻¹T`. -/
noncomputable def equalCharacteristicChangedCompletedPrimitiveRoot
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedLevelField F u n :=
  equalCharacteristicChangedCompletedLevelFieldOfSplittingField F u n
    (Polynomial.rootOfSplits
      (Polynomial.SplittingField.splits
        (equalCharacteristicChangedCompletedPrimitivePolynomial F u n))
      (equalCharacteristicChangedCompletedPrimitivePolynomial_map_degree_ne_zero F u n))

/-- The distinguished completed primitive element is a root of the changed polynomial. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_isRoot
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicChangedCompletedPrimitivePolynomial F u n).map
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n))).IsRoot
          (equalCharacteristicChangedCompletedPrimitiveRoot F u n) := by
  exact Polynomial.eval_rootOfSplits
    (Polynomial.SplittingField.splits
      (equalCharacteristicChangedCompletedPrimitivePolynomial F u n))
    (equalCharacteristicChangedCompletedPrimitivePolynomial_map_degree_ne_zero F u n)

/-- The spectral norm on the changed completed level field. -/
@[reducible]
noncomputable def equalCharacteristicChangedCompletedLevelNormedField
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    NontriviallyNormedField
      (equalCharacteristicChangedCompletedLevelField F u n) :=
  spectralNorm.nontriviallyNormedField
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedCompletedLevelField F u n)

noncomputable local instance equalCharacteristicChangedCompletedLevelNormedFieldInstance
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    NontriviallyNormedField
      (equalCharacteristicChangedCompletedLevelField F u n) :=
  equalCharacteristicChangedCompletedLevelNormedField F u n

/-- The spectral norm on the changed completed level field is ultrametric. -/
theorem equalCharacteristicChangedCompletedLevelIsUltrametric
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicChangedCompletedLevelField F u n) :=
  ⟨fun x y z ↦ by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    rw [← sub_add_sub_cancel x y z]
    exact isNonarchimedean_spectralNorm
      (K := equalCharacteristicCompletedUnramifiedField F.residueField)
      (L := equalCharacteristicChangedCompletedLevelField F u n)
      (x - y) (y - z)⟩

noncomputable local instance equalCharacteristicChangedCompletedLevelIsUltrametricInstance
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicChangedCompletedLevelField F u n) :=
  equalCharacteristicChangedCompletedLevelIsUltrametric F u n

/-- The changed completed level field is complete for its spectral norm. -/
theorem equalCharacteristicChangedCompletedLevelCompleteSpace
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    CompleteSpace (equalCharacteristicChangedCompletedLevelField F u n) :=
  spectralNorm.completeSpace
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedCompletedLevelField F u n)

noncomputable local instance equalCharacteristicChangedCompletedLevelCompleteSpaceInstance
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    CompleteSpace (equalCharacteristicChangedCompletedLevelField F u n) :=
  equalCharacteristicChangedCompletedLevelCompleteSpace F u n

/-- Defines `equalCharacteristicChangedCompletedLevelValued`. -/
@[reducible]
noncomputable def equalCharacteristicChangedCompletedLevelValued
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued (equalCharacteristicChangedCompletedLevelField F u n) ℝ≥0 :=
  NormedField.toValued (K := equalCharacteristicChangedCompletedLevelField F u n)

noncomputable local instance equalCharacteristicChangedCompletedLevelValuedInstance
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued (equalCharacteristicChangedCompletedLevelField F u n) ℝ≥0 :=
  equalCharacteristicChangedCompletedLevelValued F u n

/-- The source parameter `u⁻¹T` in the completed maximal-unramified base. -/
noncomputable def equalCharacteristicChangedCompletedBaseUniformizer
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedUnramifiedField F.residueField :=
  algebraMap F.residueField⸨X⸩
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedLaurentUniformizer F
      (equalCharacteristicThetaSourceUnit u))

/-- The changed base uniformizer remains nonzero after completion. -/
theorem equalCharacteristicChangedCompletedBaseUniformizer_ne_zero
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) :
    equalCharacteristicChangedCompletedBaseUniformizer F u ≠ 0 := by
  exact (map_ne_zero
    (algebraMap F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField))).2
    (equalCharacteristicChangedLaurentUniformizer_ne_zero F
      (equalCharacteristicThetaSourceUnit u))

private theorem equalCharacteristicChangedLaurentUniformizer_valuation_le_exp_neg_one
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) :
    (Valued.v : Valuation F.residueField⸨X⸩ ℤᵐ⁰)
        (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u)) ≤
      WithZero.exp (-1 : ℤ) := by
  change (Valued.v : Valuation F.residueField⸨X⸩ ℤᵐ⁰)
      ((equalCharacteristicChangedIntegralUniformizer F
        (equalCharacteristicThetaSourceUnit u) : F.residueField⟦X⟧) :
          F.residueField⸨X⸩) ≤ WithZero.exp (-1 : ℤ)
  apply (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero
    F.residueField _).2
  intro m hm
  have hm0 : m = 0 := Nat.lt_one_iff.mp hm
  subst m
  simp [equalCharacteristicChangedIntegralUniformizer]

/-- The completed source parameter `u⁻¹T` is topologically nilpotent. -/
theorem equalCharacteristicChangedCompletedBaseUniformizer_norm_lt_one
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) :
    ‖equalCharacteristicChangedCompletedBaseUniformizer F u‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  have hval :
      (Valued.v : Valuation
        (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰)
          (equalCharacteristicChangedCompletedBaseUniformizer F u) ≤
        WithZero.exp (-1 : ℤ) := by
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero
      (AlgebraicClosure F.residueField)).2
    intro m hm
    change equalCharacteristicCompletedUnramifiedFieldCoeff F.residueField
      (equalCharacteristicChangedCompletedBaseUniformizer F u) m = 0
    rw [equalCharacteristicChangedCompletedBaseUniformizer,
      equalCharacteristicCompletedUnramifiedFieldCoeff_algebraMap_laurentSeries]
    have hcoeff :
        (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u)).coeff m = 0 :=
      (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F.residueField).1
        (equalCharacteristicChangedLaurentUniformizer_valuation_le_exp_neg_one F u)
        m hm
    rw [hcoeff, map_zero]
  exact lt_of_le_of_lt hval (by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega)

/-- The image of the source parameter in its completed splitting field. -/
noncomputable def equalCharacteristicChangedCompletedLevelUniformizer
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedLevelField F u n :=
  algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicChangedCompletedLevelField F u n)
    (equalCharacteristicChangedCompletedBaseUniformizer F u)

/-- The image of the changed uniformizer in the level field is nonzero. -/
theorem equalCharacteristicChangedCompletedLevelUniformizer_ne_zero
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedLevelUniformizer F u n ≠ 0 := by
  exact (map_ne_zero
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n))).2
    (equalCharacteristicChangedCompletedBaseUniformizer_ne_zero F u)

/-- The changed spectral norm extends the completed-base norm. -/
theorem equalCharacteristicChangedCompletedLevelUniformizer_norm
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ‖equalCharacteristicChangedCompletedLevelUniformizer F u n‖ =
      ‖equalCharacteristicChangedCompletedBaseUniformizer F u‖ := by
  change spectralNorm
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicChangedCompletedLevelField F u n)
      (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n)
        (equalCharacteristicChangedCompletedBaseUniformizer F u)) = _
  exact spectralNorm_extends _

/-- The changed level uniformizer has norm strictly below one. -/
theorem equalCharacteristicChangedCompletedLevelUniformizer_norm_lt_one
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ‖equalCharacteristicChangedCompletedLevelUniformizer F u n‖ < 1 := by
  rw [equalCharacteristicChangedCompletedLevelUniformizer_norm]
  exact equalCharacteristicChangedCompletedBaseUniformizer_norm_lt_one F u

private theorem equalCharacteristicChangedPiPolynomial_eval₂_local0161
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicChangedPiPolynomial F
          (equalCharacteristicThetaSourceUnit u)) =
      equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) x := by
  rw [equalCharacteristicChangedPiPolynomial_eq]
  simp [equalCharacteristicLubinTateAmbientPiEnd_apply]

private theorem equalCharacteristicChangedPiPolynomialIterate_eval₂_local0161
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicChangedPiPolynomialIterate F
          (equalCharacteristicThetaSourceUnit u) n) =
      equalCharacteristicLubinTateAmbientPiIterate F
        (φ (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) n x := by
  have hfun :
      (fun y : A ↦ Polynomial.eval₂ φ y
        (equalCharacteristicChangedPiPolynomial F
          (equalCharacteristicThetaSourceUnit u))) =
      (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) y) := by
    funext y
    exact equalCharacteristicChangedPiPolynomial_eval₂_local0161 F u φ y
  calc
    Polynomial.eval₂ φ x
        (equalCharacteristicChangedPiPolynomialIterate F
          (equalCharacteristicThetaSourceUnit u) n) =
        (fun y : A ↦ Polynomial.eval₂ φ y
          (equalCharacteristicChangedPiPolynomial F
            (equalCharacteristicThetaSourceUnit u)))^[n] x := by
      rw [equalCharacteristicChangedPiPolynomialIterate,
        Polynomial.iterate_comp_eval₂, Polynomial.eval₂_X]
    _ = (fun y : A ↦ equalCharacteristicLubinTateAmbientPiEnd F
        (φ (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) y)^[n] x := by
      exact congrArg (fun f : A → A ↦ f^[n] x) hfun
    _ = equalCharacteristicLubinTateAmbientPiIterate F
        (φ (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) n x :=
      (equalCharacteristicLubinTateAmbientPiIterate_eq_function_iterate F
        (φ (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u))) n x).symm

private theorem equalCharacteristicChangedPrimitivePolynomial_eval₂_local0161
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ)
    {A : Type*} [Field A] [CharP A F.residueCharacteristic]
    (φ : F.residueField⸨X⸩ →+* A) (n : ℕ) (x : A) :
    Polynomial.eval₂ φ x
        (equalCharacteristicChangedPrimitivePolynomial F
          (equalCharacteristicThetaSourceUnit u) n) =
      equalCharacteristicLubinTateAmbientPiIterate F
          (φ (equalCharacteristicChangedLaurentUniformizer F
            (equalCharacteristicThetaSourceUnit u))) n x ^
          (Nat.card F.residueField - 1) +
        φ (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u)) := by
  rw [equalCharacteristicChangedPrimitivePolynomial_eq,
    Polynomial.eval₂_add, Polynomial.eval₂_pow,
    equalCharacteristicChangedPiPolynomialIterate_eval₂_local0161,
    Polynomial.eval₂_C]

/-- The chosen source point satisfies the primitive `u⁻¹T` equation. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_equation
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicChangedCompletedLevelUniformizer F u n) n
        (equalCharacteristicChangedCompletedPrimitiveRoot F u n) ^
          (Nat.card F.residueField - 1) +
      equalCharacteristicChangedCompletedLevelUniformizer F u n = 0 := by
  have hroot := equalCharacteristicChangedCompletedPrimitiveRoot_isRoot F u n
  change Polynomial.eval
      (equalCharacteristicChangedCompletedPrimitiveRoot F u n)
      (((equalCharacteristicChangedPrimitivePolynomial F
        (equalCharacteristicThetaSourceUnit u) n).map
        (algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField))).map
        (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicChangedCompletedLevelField F u n))) = 0 at hroot
  rw [Polynomial.map_map, Polynomial.eval_map,
    equalCharacteristicChangedPrimitivePolynomial_eval₂_local0161] at hroot
  have ht :
      ((algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicChangedCompletedLevelField F u n)).comp
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicCompletedUnramifiedField F.residueField)))
        (equalCharacteristicChangedLaurentUniformizer F
          (equalCharacteristicThetaSourceUnit u)) =
      equalCharacteristicChangedCompletedLevelUniformizer F u n := by
    rfl
  rwa [ht] at hroot

/-- The root is killed at division level `n + 1`. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicChangedCompletedLevelUniformizer F u n) (n + 1)
      (equalCharacteristicChangedCompletedPrimitiveRoot F u n) := by
  let z := equalCharacteristicLubinTateAmbientPiIterate F
    (equalCharacteristicChangedCompletedLevelUniformizer F u n) n
    (equalCharacteristicChangedCompletedPrimitiveRoot F u n)
  have hz := equalCharacteristicChangedCompletedPrimitiveRoot_equation F u n
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicChangedCompletedLevelUniformizer F u n) (n + 1)
      (equalCharacteristicChangedCompletedPrimitiveRoot F u n) = 0
  rw [show n + 1 = 1 + n by omega,
    equalCharacteristicLubinTateAmbientPiIterate_add,
    equalCharacteristicLubinTateAmbientPiIterate_one,
    equalCharacteristicLubinTateAmbientPiEnd_apply]
  change z ^ Nat.card F.residueField +
      equalCharacteristicChangedCompletedLevelUniformizer F u n * z = 0
  have hq : Nat.card F.residueField ≠ 0 := Nat.card_pos.ne'
  rw [← pow_sub_one_mul hq, ← add_mul, hz, zero_mul]

/-- The chosen root is not already a division-level `n` point. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_not_torsion_pred
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ¬ IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicChangedCompletedLevelUniformizer F u n) n
      (equalCharacteristicChangedCompletedPrimitiveRoot F u n) := by
  intro hpred
  have heq := equalCharacteristicChangedCompletedPrimitiveRoot_equation F u n
  rw [hpred, zero_pow, zero_add] at heq
  · exact equalCharacteristicChangedCompletedLevelUniformizer_ne_zero F u n heq
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- If `x` is on or outside the unit sphere, the changed Lubin--Tate
endomorphism has the norm of its leading term. -/
private theorem equalCharacteristicChangedCompletedAmbientPiEnd_norm_of_one_le
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : equalCharacteristicChangedCompletedLevelField F u n)
    (hx : 1 ≤ ‖x‖) :
    ‖equalCharacteristicLubinTateAmbientPiEnd F
        (equalCharacteristicChangedCompletedLevelUniformizer F u n) x‖ =
      ‖x‖ ^ Nat.card F.residueField := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx
  have hqpos : 0 < Nat.card F.residueField := Nat.card_pos
  have hself : ‖x‖ ≤ ‖x‖ ^ Nat.card F.residueField := by
    calc
      ‖x‖ = 1 * ‖x‖ := (one_mul _).symm
      _ ≤ ‖x‖ ^ (Nat.card F.residueField - 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hx) (norm_nonneg x)
      _ = ‖x‖ ^ Nat.card F.residueField := by
        rw [← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hqpos.ne')]
  have hterms :
      ‖equalCharacteristicChangedCompletedLevelUniformizer F u n * x‖ <
        ‖x ^ Nat.card F.residueField‖ := by
    rw [norm_mul, norm_pow]
    calc
      ‖equalCharacteristicChangedCompletedLevelUniformizer F u n‖ * ‖x‖ <
          1 * ‖x‖ :=
        mul_lt_mul_of_pos_right
          (equalCharacteristicChangedCompletedLevelUniformizer_norm_lt_one F u n)
          hxpos
      _ = ‖x‖ := one_mul _
      _ ≤ ‖x‖ ^ Nat.card F.residueField := hself
  rw [equalCharacteristicLubinTateAmbientPiEnd_apply,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hterms),
    max_eq_left hterms.le, norm_pow]

/-- On or outside the unit sphere, every iterate has the norm of its
leading `q`-power term. -/
private theorem equalCharacteristicChangedCompletedAmbientPiIterate_norm_of_one_le
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (level i : ℕ)
    (x : equalCharacteristicChangedCompletedLevelField F u level)
    (hx : 1 ≤ ‖x‖) :
    ‖equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicChangedCompletedLevelUniformizer F u level) i x‖ =
      ‖x‖ ^ (Nat.card F.residueField ^ i) := by
  induction i generalizing x with
  | zero =>
      simp [equalCharacteristicLubinTateAmbientPiIterate_zero]
  | succ i ih =>
      have hend := equalCharacteristicChangedCompletedAmbientPiEnd_norm_of_one_le
        F u level x hx
      have hnext : 1 ≤
          ‖equalCharacteristicLubinTateAmbientPiEnd F
            (equalCharacteristicChangedCompletedLevelUniformizer F u level) x‖ := by
        rw [hend]
        exact one_le_pow₀ hx
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        ih _ hnext, hend, ← pow_mul]
      congr 1
      rw [pow_succ, Nat.mul_comm]

/-- The primitive `u⁻¹T`-point lies strictly inside the spectral unit
ball. -/
theorem equalCharacteristicChangedCompletedPrimitiveRoot_norm_lt_one
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ‖equalCharacteristicChangedCompletedPrimitiveRoot F u n‖ < 1 := by
  by_contra hnot
  have hrootge : 1 ≤
      ‖equalCharacteristicChangedCompletedPrimitiveRoot F u n‖ :=
    le_of_not_gt hnot
  let z : equalCharacteristicChangedCompletedLevelField F u n :=
    equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicChangedCompletedLevelUniformizer F u n) n
      (equalCharacteristicChangedCompletedPrimitiveRoot F u n)
  have hznorm : ‖z‖ =
      ‖equalCharacteristicChangedCompletedPrimitiveRoot F u n‖ ^
        (Nat.card F.residueField ^ n) :=
    equalCharacteristicChangedCompletedAmbientPiIterate_norm_of_one_le
      F u n n (equalCharacteristicChangedCompletedPrimitiveRoot F u n) hrootge
  have hzge : 1 ≤ ‖z‖ := by
    rw [hznorm]
    exact one_le_pow₀ hrootge
  have hzpowge : 1 ≤ ‖z ^ (Nat.card F.residueField - 1)‖ := by
    rw [norm_pow]
    exact one_le_pow₀ hzge
  have heq := equalCharacteristicChangedCompletedPrimitiveRoot_equation F u n
  change z ^ (Nat.card F.residueField - 1) +
      equalCharacteristicChangedCompletedLevelUniformizer F u n = 0 at heq
  have hnormeq : ‖z ^ (Nat.card F.residueField - 1)‖ =
      ‖equalCharacteristicChangedCompletedLevelUniformizer F u n‖ := by
    rw [eq_neg_of_add_eq_zero_left heq, norm_neg]
  rw [hnormeq] at hzpowge
  exact (not_le_of_gt
    (equalCharacteristicChangedCompletedLevelUniformizer_norm_lt_one F u n)) hzpowge

/-- The changed primitive root as an element of the spectral valuation
ring. -/
noncomputable def equalCharacteristicChangedCompletedPrimitiveRootInteger
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicChangedCompletedLevelField F u n) :=
  ⟨equalCharacteristicChangedCompletedPrimitiveRoot F u n, by
    change ‖equalCharacteristicChangedCompletedPrimitiveRoot F u n‖₊ ≤ 1
    exact_mod_cast
      (equalCharacteristicChangedCompletedPrimitiveRoot_norm_lt_one F u n).le⟩

/-- Coercing the integral primitive root returns the underlying completed root. -/
@[simp]
theorem equalCharacteristicChangedCompletedPrimitiveRootInteger_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicChangedCompletedPrimitiveRootInteger F u n :
      Valued.integer
        (equalCharacteristicChangedCompletedLevelField F u n)) :
          equalCharacteristicChangedCompletedLevelField F u n) =
      equalCharacteristicChangedCompletedPrimitiveRoot F u n :=
  rfl

/-- The integral primitive point lies in the maximal ideal. -/
theorem equalCharacteristicChangedCompletedPrimitiveRootInteger_mem_maximalIdeal
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicChangedCompletedPrimitiveRootInteger F u n ∈
      Valued.maximalIdeal
        (equalCharacteristicChangedCompletedLevelField F u n) := by
  change equalCharacteristicChangedCompletedPrimitiveRootInteger F u n ∈
    IsLocalRing.maximalIdeal
      (Valued.integer
        (equalCharacteristicChangedCompletedLevelField F u n))
  apply (Valuation.mem_maximalIdeal_iff
    (equalCharacteristicChangedCompletedLevelField F u n)
    (Valued.v : Valuation
      (equalCharacteristicChangedCompletedLevelField F u n) ℝ≥0)).2
  change ‖equalCharacteristicChangedCompletedPrimitiveRoot F u n‖₊ < 1
  exact_mod_cast
    equalCharacteristicChangedCompletedPrimitiveRoot_norm_lt_one F u n

/-- The maximal-ideal primitive point supports convergent power-series
evaluation. -/
theorem equalCharacteristicChangedCompletedPrimitiveRootInteger_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    PowerSeries.HasEval
      (equalCharacteristicChangedCompletedPrimitiveRootInteger F u n) := by
  change Tendsto
    (fun i : ℕ ↦ equalCharacteristicChangedCompletedPrimitiveRootInteger F u n ^ i)
    atTop (nhds 0)
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  change ‖equalCharacteristicChangedCompletedPrimitiveRoot F u n‖ < 1
  exact equalCharacteristicChangedCompletedPrimitiveRoot_norm_lt_one F u n

end

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.ChangedUniformizerNormalization
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: normalization of a changed Laurent uniformizer

The parameter `aT`, with `a` a power-series unit, is a prime element of the
canonical Laurent integer ring.  Consequently its inverse has normalized
additive value one.  This is the concrete prime certificate used in the
changed-level norm argument.
-/

noncomputable section

open scoped PowerSeries LaurentSeries ValuativeRel WithZero

universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

/-- The changed Laurent parameter in the canonical integer ring. -/
noncomputable def equalCharacteristicChangedLaurentUniformizerInteger
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    letI := equalCharacteristicLaurentValuativeRel F
    (ValuativeRel.valuation F.residueField⸨X⸩).integer := by
  letI : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  exact powerSeriesEquivLaurentValuativeInteger F.residueField
    (equalCharacteristicChangedIntegralUniformizer F a)

/-- States the theorem `equalCharacteristicChangedLaurentUniformizerInteger_coe`. -/
@[simp]
theorem equalCharacteristicChangedLaurentUniformizerInteger_coe
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    letI := equalCharacteristicLaurentValuativeRel F
    (equalCharacteristicChangedLaurentUniformizerInteger F a).1 =
      equalCharacteristicChangedLaurentUniformizer F a := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  rfl

/-- Multiplying `T` by a power-series unit preserves primality in the
canonical Laurent integer ring. -/
theorem equalCharacteristicChangedLaurentUniformizerInteger_irreducible
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    letI := equalCharacteristicLaurentValuativeRel F
    Irreducible (equalCharacteristicChangedLaurentUniformizerInteger F a) := by
  let : ValuativeRel F.residueField⸨X⸩ :=
    equalCharacteristicLaurentValuativeRel F
  change Irreducible
    (powerSeriesEquivLaurentValuativeInteger F.residueField
      ((a : F.residueField⟦X⟧) * PowerSeries.X))
  have hprime : Irreducible
      ((a : F.residueField⟦X⟧) * PowerSeries.X) :=
    (irreducible_isUnit_mul a.isUnit).2 PowerSeries.X_irreducible
  exact hprime.map
    (powerSeriesEquivLaurentValuativeInteger F.residueField)

/-- The changed Laurent parameter as a nonzero field unit. -/
noncomputable def equalCharacteristicChangedLaurentUniformizerUnit
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    F.residueField⸨X⸩ˣ :=
  Units.mk0 (equalCharacteristicChangedLaurentUniformizer F a)
    (equalCharacteristicChangedLaurentUniformizer_ne_zero F a)

/-- States the theorem `equalCharacteristicChangedLaurentUniformizerUnit_coe`. -/
@[simp]
theorem equalCharacteristicChangedLaurentUniformizerUnit_coe
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    (equalCharacteristicChangedLaurentUniformizerUnit F a).1 =
      equalCharacteristicChangedLaurentUniformizer F a :=
  rfl

/-- In the normalized additive convention, `(aT)⁻¹` has value one. -/
theorem equalCharacteristicChangedLaurentUniformizerUnit_inv_valuationMap
    (F : LocalField.{u, v} K) (a : F.residueField⟦X⟧ˣ) :
    letI := equalCharacteristicLaurentValuativeRel F
    letI := equalCharacteristicLaurentIsNonarchimedeanLocalField F
    LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap F.residueField⸨X⸩
      (Additive.ofMul
        (equalCharacteristicChangedLaurentUniformizerUnit F a)⁻¹) = 1 := by
  let L := F.residueField⸨X⸩
  let : ValuativeRel L := equalCharacteristicLaurentValuativeRel F
  let : IsNonarchimedeanLocalField L :=
    equalCharacteristicLaurentIsNonarchimedeanLocalField F
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply]
  exact LocalFieldTheory.v_integerRingIrreducibleFieldUnit_inv L
    (equalCharacteristicChangedLaurentUniformizerInteger F a)
    (equalCharacteristicChangedLaurentUniformizerInteger_irreducible F a)
    (equalCharacteristicChangedLaurentUniformizerUnit F a) (by
      change equalCharacteristicChangedLaurentUniformizer F a =
        equalCharacteristicChangedLaurentUniformizer F a
      rfl)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.NormSubgroup.UniformizerNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# LubinTate the explicit norm-subgroup computation: the uniformizer factor is a norm

The normalized Laurent uniformizer `T⁻¹` is the inverse of the norm of the
negative primitive Lubin--Tate division point.  This light leaf isolates the
valuation factor of the norm-subgroup calculation from the later openness
and index arguments.
-/

noncomputable section


open scoped LaurentSeries ValuativeRel

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type} [Field K]

universe u

private theorem inverse_mem_normSubgroup_of_normUnits_eq
    {B E : Type u} [Field B] [Field E] [Algebra B E]
    [FiniteDimensional B E] (y : Eˣ) (pi : Bˣ)
    (hyNorm : LocalFieldTheory.normUnits B E y = pi) :
    pi⁻¹ ∈ LocalFieldTheory.localNormSubgroup B E := by
  have hyMem :
      LocalFieldTheory.normUnits B E y ∈
        LocalFieldTheory.localNormSubgroup B E :=
    ⟨y, rfl⟩
  rw [hyNorm] at hyMem
  exact (LocalFieldTheory.localNormSubgroup B E).inv_mem hyMem

/-- The normalized Laurent uniformizer `T⁻¹` is an actual norm from every
explicit Lubin--Tate level field. -/
theorem equalCharacteristicLubinTate_normalizedUniformizer_mem_normSubgroup
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    (equalCharacteristicLaurentUniformizerUnit F)⁻¹ ∈
      equalCharacteristicLubinTateNormSubgroup F n := by
  let : FiniteDimensional F.residueField⸨X⸩
      (equalCharacteristicLubinTateLevelField F n) :=
    equalCharacteristicLubinTateLevelField_finiteDimensional F n
  let y : (equalCharacteristicLubinTateLevelField F n)ˣ :=
    Units.mk0 (-equalCharacteristicLubinTateLevelGenerator F n)
      (neg_ne_zero.mpr (by
        intro hzero
        apply chosenEqualCharacteristicLubinTatePrimitiveRoot_ne_zero F n
        simpa [equalCharacteristicLubinTateLevelGenerator] using
          congrArg Subtype.val hzero))
  apply inverse_mem_normSubgroup_of_normUnits_eq
    y (equalCharacteristicLaurentUniformizerUnit F)
  apply Units.ext
  exact equalCharacteristicLubinTate_norm_neg_levelGenerator F n

/-- Every integral power of the normalized Laurent uniformizer is a norm. -/
theorem equalCharacteristicLubinTate_normalizedUniformizer_zpowers_le_normSubgroup
    (F : LocalField K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) :
    Subgroup.zpowers ((equalCharacteristicLaurentUniformizerUnit F)⁻¹) ≤
      equalCharacteristicLubinTateNormSubgroup F n := by
  rw [Subgroup.zpowers_le]
  exact equalCharacteristicLubinTate_normalizedUniformizer_mem_normSubgroup F n

end EqualCharacteristic
end LubinTate

end

end
