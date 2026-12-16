-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.FinitePrimeFractionalIdeal
public import ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.NumberFieldFractionalIdealGroup
public import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassGroup
public import DZ436.P0119
public import DZ436.P0080
public import DZ436.P0073
public import DZ436.P0116
public import DZ436.P0101
public import DZ436.P0032
public import DZ436.P0155
public import DZ436.P0134
public import DZ436.P0152
public import Mathlib.Algebra.Field.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.FractionalIdealNormExponentMap
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Norm of a fractional-ideal exponent vector

A finite prime of an extension contracts to a finite prime of the base.
The norm sends its exponent to the prime below, multiplied by the inertia
degree. The resulting map on finitely supported exponent vectors is additive.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The finite prime below a finite prime in an extension of number fields. -/
def fractionalIdealNormPrimeBelow
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (W : HeightOneSpectrum (𝓞 L)) :
    HeightOneSpectrum (𝓞 K) where
  asIdeal := W.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (M := W.asIdeal.under (𝓞 K)) inferInstance
      (RingOfIntegers.not_isField K)

/-- The relative ideal norm on formal finite-prime exponent vectors. The
coefficient at an upstairs prime is transferred to its contracted prime and
multiplied by the inertia degree. -/
def fractionalIdealNormExponentMap
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] :
    (HeightOneSpectrum (𝓞 L) →₀ ℤ) →+
      (HeightOneSpectrum (𝓞 K) →₀ ℤ) :=
  Finsupp.liftAddHom fun W =>
    (Finsupp.singleAddHom (fractionalIdealNormPrimeBelow K L W)).comp
      (AddMonoidHom.mulLeft (W.asIdeal.inertiaDeg (𝓞 K) : ℤ))

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.NumberFieldFractionalIdealFactorization
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Prime factorization of nonzero fractional ideals

Mathlib's `FractionalIdeal.count` and unique-factorization theorems identify
the multiplicative group of nonzero fractional ideals with the finitely
supported integer exponents of finite primes. This equivalence is formulated
entirely in Mathlib and public Definitions vocabulary.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u

namespace NumberFieldFractionalIdealGroup

variable {K : Type u} [Field K] [NumberField K]

/-- The integer exponent of one finite prime, viewed multiplicatively. -/
def primePowerHom (v : HeightOneSpectrum (𝓞 K)) :
    Multiplicative ℤ →* NumberFieldFractionalIdealGroup K :=
  MonoidHom.mk'
    (fun n => finitePrimeFractionalIdeal v ^ n.toAdd)
    (fun m n => by simp only [toAdd_mul, zpow_add])

/-- Reconstruct a nonzero fractional ideal from finitely many prime
exponents. -/
def factorization :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) →*
      NumberFieldFractionalIdealGroup K :=
  MonoidHom.mk'
    (fun exps =>
      exps.toAdd.prod fun v n => primePowerHom v (Multiplicative.ofAdd n))
    (fun a b => by
      exact Finsupp.prod_hom_add_index (fun v => primePowerHom v))

@[simp]
theorem factorization_val
    (exps : Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ)) :
    ((factorization exps : NumberFieldFractionalIdealGroup K) :
      FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      exps.toAdd.prod fun v n =>
        (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ n := by
  classical
  simp [factorization, primePowerHom, finitePrimeFractionalIdeal, Finsupp.prod]

/-- Only finitely many finite primes occur with nonzero exponent in a
nonzero fractional ideal. -/
theorem finite_count_support (I : NumberFieldFractionalIdealGroup K) :
    {v : HeightOneSpectrum (𝓞 K) |
      FractionalIdeal.count K v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0}.Finite :=
  Filter.eventually_cofinite.mp
    (FractionalIdeal.finite_factors
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))

/-- The finitely supported prime-exponent vector of a nonzero fractional
ideal. -/
def countVector (I : NumberFieldFractionalIdealGroup K) :
    HeightOneSpectrum (𝓞 K) →₀ ℤ :=
  Finsupp.onFinset (finite_count_support I).toFinset
    (fun v => FractionalIdeal.count K v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K))
    (fun v hv => by
      rw [Set.Finite.mem_toFinset]
      exact hv)

@[simp]
theorem countVector_apply (I : NumberFieldFractionalIdealGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    countVector I v =
      FractionalIdeal.count K v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
  rfl

@[simp]
theorem count_factorization
    (exps : Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ))
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
      ((factorization exps : NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      exps.toAdd v := by
  rw [factorization_val]
  exact FractionalIdeal.count_finsuppProd K v exps.toAdd

theorem ext_count {I J : NumberFieldFractionalIdealGroup K}
    (h : ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v
        (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      FractionalIdeal.count K v
        (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) :
    I = J := by
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization'
      K (Units.ne_zero I),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization'
      K (Units.ne_zero J)]
  exact finprod_congr fun v => congrArg
    (fun n : ℤ =>
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ n) (h v)

theorem factorization_injective :
    Function.Injective (factorization (K := K)) := by
  intro a b hab
  apply Multiplicative.ext
  ext v
  rw [← count_factorization a v, ← count_factorization b v, hab]

theorem factorization_surjective :
    Function.Surjective (factorization (K := K)) := by
  intro I
  refine ⟨Multiplicative.ofAdd (countVector I), ?_⟩
  apply ext_count
  intro v
  rw [count_factorization]
  change countVector I v =
    FractionalIdeal.count K v
      (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  exact countVector_apply I v

/-- Multiplicative prime factorization of nonzero fractional ideals. -/
def factorizationEquiv :
    Multiplicative (HeightOneSpectrum (𝓞 K) →₀ ℤ) ≃*
      NumberFieldFractionalIdealGroup K :=
  MulEquiv.ofBijective (factorization (K := K))
    ⟨factorization_injective, factorization_surjective⟩

end NumberFieldFractionalIdealGroup

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.FractionalIdealNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Relative norm of nonzero fractional ideals

The norm sends a finite-prime factor upstairs to the prime below it, with
exponent multiplied by the inertia degree. Prime factorization extends this
rule to a multiplicative map on all nonzero fractional ideals.
-/

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The relative norm of nonzero fractional ideals of number fields,
defined by its inertia-degree-weighted action on prime exponents. -/
def fractionalIdealNorm
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] :
    NumberFieldFractionalIdealGroup L →*
      NumberFieldFractionalIdealGroup K :=
  (NumberFieldFractionalIdealGroup.factorizationEquiv
      (K := K)).toMonoidHom.comp
    ((fractionalIdealNormExponentMap K L).toMultiplicative.comp
      (NumberFieldFractionalIdealGroup.factorizationEquiv
        (K := L)).symm.toMonoidHom)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassIdealNorm
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ideal norms in an ideal-theoretic ray class group

The domain consists of fractional ideals of `L` with zero valuation at every
prime lying above the finite support of `m`.  The relative ideal norm maps
this group into the fractional ideals of `K` prime to `m`; composing with the
ray quotient gives its genuine ideal-norm image.  This construction does not
identify ideal norms with idèle-class norms.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- Fractional ideals upstairs prime to the primes above a base ray modulus. -/
def rayClassPrimeToIdealNormDomain
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (m : RayClassModulus K) :
    Subgroup (NumberFieldFractionalIdealGroup L) where
  carrier := {I | ∀ W, fractionalIdealNormPrimeBelow K L W ∈
    m.finitePart.support →
      FractionalIdeal.count L W
        (I : FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 0}
  one_mem' W _ := FractionalIdeal.count_one L W
  mul_mem' {I J} hI hJ W hW := by
    rw [Units.val_mul,
      FractionalIdeal.count_mul L W (Units.ne_zero I) (Units.ne_zero J),
      hI W hW, hJ W hW, add_zero]
  inv_mem' {I} hI W hW := by
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv L W,
      hI W hW, neg_zero]

/-- The exponent of a relative fractional-ideal norm at a finite prime is
the inertia-degree-weighted sum of the exponents at the primes above it. -/
theorem fractionalIdealNorm_count
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (I : NumberFieldFractionalIdealGroup L)
    (w : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K w
        ((fractionalIdealNorm K L I : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      (NumberFieldFractionalIdealGroup.countVector I).sum fun W n =>
        if fractionalIdealNormPrimeBelow K L W = w then
          (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * n else 0 := by
  let e := (NumberFieldFractionalIdealGroup.factorizationEquiv
    (K := L)).symm I
  have he : e.toAdd = NumberFieldFractionalIdealGroup.countVector I := by
    ext W
    have h := NumberFieldFractionalIdealGroup.count_factorization
      (K := L) e W
    have hI : NumberFieldFractionalIdealGroup.factorization
        (K := L) e = I := by
      change NumberFieldFractionalIdealGroup.factorizationEquiv
        (K := L) e = I
      exact MulEquiv.apply_symm_apply _ I
    rw [hI] at h
    exact h.symm.trans
      (NumberFieldFractionalIdealGroup.countVector_apply I W).symm
  change FractionalIdeal.count K w
      ((NumberFieldFractionalIdealGroup.factorization (K := K)
        (Multiplicative.ofAdd
          (fractionalIdealNormExponentMap K L e.toAdd)) :
        NumberFieldFractionalIdealGroup K) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = _
  rw [NumberFieldFractionalIdealGroup.count_factorization]
  change fractionalIdealNormExponentMap K L e.toAdd w = _
  rw [he]
  simp [fractionalIdealNormExponentMap, Finsupp.single_apply, eq_comm]

/-- The genuine fractional-ideal norm, restricted to ideals prime to the
finite support of a base ray modulus. -/
def rayClassPrimeToIdealNorm
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (m : RayClassModulus K) :
    rayClassPrimeToIdealNormDomain K L m →*
      rayClassPrimeToIdeals m where
  toFun I := ⟨fractionalIdealNorm K L I, by
    intro w hw
    rw [fractionalIdealNorm_count K L I w]
    apply Finset.sum_eq_zero
    intro W _
    by_cases hbelow : fractionalIdealNormPrimeBelow K L W = w
    · dsimp only
      rw [ite_eq_left hbelow,
        NumberFieldFractionalIdealGroup.countVector_apply,
        I.property W (hbelow ▸ hw)]
      simp only [mul_zero]
    · dsimp only
      rw [ite_eq_right hbelow]⟩
  map_one' := by
    apply Subtype.ext
    change fractionalIdealNorm K L 1 = 1
    exact map_one (fractionalIdealNorm K L)
  map_mul' I J := by
    apply Subtype.ext
    change fractionalIdealNorm K L
        ((I : NumberFieldFractionalIdealGroup L) * J) =
      fractionalIdealNorm K L I * fractionalIdealNorm K L J
    exact map_mul (fractionalIdealNorm K L)
      (I : NumberFieldFractionalIdealGroup L)
      (J : NumberFieldFractionalIdealGroup L)

/-- The relative ideal norm followed by the ideal-theoretic ray quotient. -/
def rayClassIdealNorm
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (m : RayClassModulus K) :
    rayClassPrimeToIdealNormDomain K L m →* RayClassGroup m :=
  (QuotientGroup.mk' (rayPrincipalIdealSubgroupInPrimeTo m)).comp
    (rayClassPrimeToIdealNorm K L m)

/-- The actual ideal-norm subgroup of the ray class group.  Its equality
with an Artin kernel is a separate reciprocity theorem. -/
def rayClassIdealNormImage
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (m : RayClassModulus K) : Subgroup (RayClassGroup m) :=
  (rayClassIdealNorm K L m).range

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.RayClass.IdealNorm
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# Norms of ideals prime to a modulus

For a finite extension `L / K`, the norm of a prime of `L`
above `v` is `v` raised to the inertia degree.  Extending this rule
multiplicatively gives the genuine norm on nonzero fractional ideals.

If `m` is a modulus of `K`, a modulus upstairs is chosen deeply enough
at every prime above `m` that local norms preserve the prescribed
higher-unit conditions.  The norm therefore restricts to the groups of
fractional ideals prime to these moduli.  Its image, together with the
principal ray ideals, is the norm-defined ideal group
`N_{L/K} J_L^m P_K^m`.
-/

open scoped BigOperators Classical NumberField Topology
open NumberField IsDedekindDomain

noncomputable section

namespace RayClass

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- At a prime `W` above `v`, a sufficiently deep higher-unit group
has norm contained in the higher-unit group prescribed by `m` at `v`.
This is the source of the lifted modulus used for ideal norms. -/
theorem exists_localHigherUnitGroup_le_norm_preimage
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L)) :
    let v := _root_.finitePlaceBelow (K := K) W
    letI : Algebra (v.adicCompletion K) (W.adicCompletion L) :=
      (_root_.finitePlaceAdicCompletionMap K L v ⟨W, rfl⟩).toAlgebra
    ∃ n : ℕ,
      localHigherUnitGroup W n ≤
        (localHigherUnitGroup v (m.finitePart v)).comap
          (LocalFieldTheory.normUnits
            (v.adicCompletion K) (W.adicCompletion L)) := by
  classical
  let v := _root_.finitePlaceBelow (K := K) W
  let : Algebra (v.adicCompletion K) (W.adicCompletion L) :=
    (_root_.finitePlaceAdicCompletionMap K L v ⟨W, rfl⟩).toAlgebra
  let : IsScalarTower
      K (v.adicCompletion K) (W.adicCompletion L) :=
    _root_.finitePlaceAdicCompletionMap_isScalarTower K L v ⟨W, rfl⟩
  let : ContinuousSMul
      (v.adicCompletion K) (W.adicCompletion L) :=
    continuousSMul_of_algebraMap _ _ (by
      change Continuous
        (_root_.finitePlaceAdicCompletionMap K L v ⟨W, rfl⟩)
      exact
        _root_.finitePlaceAdicCompletionMap_continuous
          K L v ⟨W, rfl⟩)
  let : FiniteDimensional
      (v.adicCompletion K) (W.adicCompletion L) :=
    inferInstance
  let : NontriviallyNormedField (v.adicCompletion K) :=
    NontriviallyNormedField.ofNormNeOne (by
      obtain ⟨ϖ, hϖ⟩ :=
        IsDiscreteValuationRing.exists_irreducible
          (v.adicCompletionIntegers K)
      refine ⟨(ϖ : v.adicCompletion K), ?_, ?_⟩
      · intro h
        exact hϖ.ne_zero (Subtype.ext h)
      · exact ne_of_lt (local_irreducible_norm_lt_one v hϖ))
  let U : Set (W.adicCompletion L)ˣ :=
    (LocalFieldTheory.normUnits
      (v.adicCompletion K) (W.adicCompletion L)) ⁻¹'
        (localHigherUnitGroup v (m.finitePart v) :
          Set (v.adicCompletion K)ˣ)
  have hTarget :
      (localHigherUnitGroup v (m.finitePart v) :
          Set (v.adicCompletion K)ˣ) ∈
        𝓝 (1 : (v.adicCompletion K)ˣ) :=
    (isOpen_localHigherUnitGroup v (m.finitePart v)).mem_nhds
      (localHigherUnitGroup v (m.finitePart v)).one_mem
  have hU : U ∈ 𝓝 (1 : (W.adicCompletion L)ˣ) := by
    have hcont :=
      LocalFieldTheory.normUnits_continuous_of_finiteDimensional
        (v.adicCompletion K) (W.adicCompletion L)
    have hTarget' :
        (localHigherUnitGroup v (m.finitePart v) :
          Set (v.adicCompletion K)ˣ) ∈
          𝓝 (LocalFieldTheory.normUnits
            (v.adicCompletion K) (W.adicCompletion L) 1) := by
      simpa using hTarget
    simpa [U] using hcont.continuousAt hTarget'
  obtain ⟨n, hn⟩ :=
    exists_localHigherUnitGroup_subset W hU
  refine ⟨n, ?_⟩
  intro x hx
  exact hn hx

omit [FiniteDimensional K L] in
/-- The positive local depth used at `W` in the lifted modulus.  It is
zero precisely away from the inverse image of the support of `m`. -/
noncomputable def idealNormLiftedModulusExponent
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L)) : ℕ :=
  if _ :
      _root_.finitePlaceBelow (K := K) W ∈ m.finitePart.support then
    Nat.find
        (exists_localHigherUnitGroup_le_norm_preimage
          (K := K) (L := L) m W) + 1
  else
    0

omit [FiniteDimensional K L] in
theorem idealNormLiftedModulusExponent_pos
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L))
    (hW :
      _root_.finitePlaceBelow (K := K) W ∈ m.finitePart.support) :
    0 < idealNormLiftedModulusExponent
      (K := K) (L := L) m W := by
  rw [idealNormLiftedModulusExponent, dite_eq_left hW]
  exact Nat.zero_lt_succ _

omit [FiniteDimensional K L] in
/-- The chosen positive depth still has the required local norm
property. -/
theorem localHigherUnitGroup_idealNormLiftedModulusExponent_le
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L))
    (hW :
      _root_.finitePlaceBelow (K := K) W ∈ m.finitePart.support) :
    let v := _root_.finitePlaceBelow (K := K) W
    letI : Algebra (v.adicCompletion K) (W.adicCompletion L) :=
      (_root_.finitePlaceAdicCompletionMap K L v ⟨W, rfl⟩).toAlgebra
    localHigherUnitGroup W
        (idealNormLiftedModulusExponent
          (K := K) (L := L) m W) ≤
      (localHigherUnitGroup v (m.finitePart v)).comap
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.adicCompletion L)) := by
  classical
  let v := _root_.finitePlaceBelow (K := K) W
  let : Algebra (v.adicCompletion K) (W.adicCompletion L) :=
    (_root_.finitePlaceAdicCompletionMap K L v ⟨W, rfl⟩).toAlgebra
  rw [idealNormLiftedModulusExponent, dite_eq_left hW]
  exact
    (localHigherUnitGroup_antitone W (Nat.le_succ _)).trans
      (Nat.find_spec
        (exists_localHigherUnitGroup_le_norm_preimage
          (K := K) (L := L) m W))

omit [FiniteDimensional K L] in
/-- At a prime above the support, the selected positive depth is at most the
successor of every depth having the required local norm property. -/
theorem idealNormLiftedModulusExponent_min
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L))
    (hW :
      _root_.finitePlaceBelow (K := K) W ∈ m.finitePart.support)
    (r : ℕ)
    (hr :
      let v := _root_.finitePlaceBelow (K := K) W
      letI : Algebra (v.adicCompletion K) (W.adicCompletion L) :=
        (_root_.finitePlaceAdicCompletionMap K L v ⟨W, rfl⟩).toAlgebra
      localHigherUnitGroup W r ≤
        (localHigherUnitGroup v (m.finitePart v)).comap
          (LocalFieldTheory.normUnits
            (v.adicCompletion K) (W.adicCompletion L))) :
    idealNormLiftedModulusExponent (K := K) (L := L) m W ≤ r + 1 := by
  classical
  let v := _root_.finitePlaceBelow (K := K) W
  let : Algebra (v.adicCompletion K) (W.adicCompletion L) :=
    (_root_.finitePlaceAdicCompletionMap K L v ⟨W, rfl⟩).toAlgebra
  rw [idealNormLiftedModulusExponent, dite_eq_left hW]
  exact Nat.add_le_add_right
    (Nat.find_min'
      (exists_localHigherUnitGroup_le_norm_preimage
        (K := K) (L := L) m W) hr) 1

omit [FiniteDimensional K L] in
/-- Away from the pulled-back support, the lifted exponent is zero. -/
@[simp]
theorem idealNormLiftedModulusExponent_eq_zero_of_not_mem
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L))
    (hW :
      _root_.finitePlaceBelow (K := K) W ∉ m.finitePart.support) :
    idealNormLiftedModulusExponent (K := K) (L := L) m W = 0 := by
  rw [idealNormLiftedModulusExponent, dite_eq_right hW]

omit [FiniteDimensional K L] in
/-- The finite set of primes upstairs lying over the support of `m`. -/
def idealNormLiftedSupport (m : Modulus K) :
    Set (HeightOneSpectrum (𝓞 L)) :=
  {W |
    _root_.finitePlaceBelow (K := K) W ∈ m.finitePart.support}

omit [FiniteDimensional K L] in
/-- The inverse image of the finite support of a modulus is finite. -/
theorem idealNormLiftedSupport_finite (m : Modulus K) :
    (idealNormLiftedSupport (K := K) (L := L) m).Finite := by
  exact
    _root_.Set.Finite.preimage_finitePlaceBelow
      (K := K) (L := L) m.finitePart.support.finite_toSet

/-- A modulus upstairs whose local higher-unit conditions are carried
by the field norm into the conditions of `m`. -/
noncomputable def idealNormLiftedModulus
    (m : Modulus K) : Modulus L :=
  Modulus.ofFinite <|
    Finsupp.onFinset
      (idealNormLiftedSupport_finite
        (K := K) (L := L) m).toFinset
      (idealNormLiftedModulusExponent
        (K := K) (L := L) m)
      (by
        intro W hW
        rw [Set.Finite.mem_toFinset]
        by_contra hbelow
        apply hW
        rw [idealNormLiftedModulusExponent, dite_eq_right]
        exact hbelow)

omit [FiniteDimensional K L] in
@[simp]
theorem idealNormLiftedModulus_apply
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L)) :
    (idealNormLiftedModulus (K := K) (L := L) m).finitePart W =
      idealNormLiftedModulusExponent
        (K := K) (L := L) m W :=
  rfl

omit [FiniteDimensional K L] in
@[simp]
theorem mem_idealNormLiftedModulus_support_iff
    (m : Modulus K)
    (W : HeightOneSpectrum (𝓞 L)) :
    W ∈ (idealNormLiftedModulus
        (K := K) (L := L) m).finitePart.support ↔
      _root_.finitePlaceBelow (K := K) W ∈ m.finitePart.support := by
  rw [Finsupp.mem_support_iff, idealNormLiftedModulus_apply]
  by_cases hW :
      _root_.finitePlaceBelow (K := K) W ∈ m.finitePart.support
  · rw [idealNormLiftedModulusExponent, dite_eq_left hW]
    exact ⟨fun _ => hW, fun _ => Nat.succ_ne_zero _⟩
  · simp [idealNormLiftedModulusExponent, hW]

/-- Pushforward of the prime-exponent vector under ideal norm.  A
prime `W` contributes its exponent multiplied by the inertia degree
to the prime below it. -/
noncomputable def idealNormExponentMap :
    (HeightOneSpectrum (𝓞 L) →₀ ℤ) →+
      (HeightOneSpectrum (𝓞 K) →₀ ℤ) :=
  Finsupp.liftAddHom fun W =>
    (Finsupp.singleAddHom
      (_root_.finitePlaceBelow (K := K) W)).comp
        (AddMonoidHom.mulLeft
          (W.asIdeal.inertiaDeg (𝓞 K) : ℤ))

omit [FiniteDimensional K L] in
@[simp]
theorem idealNormExponentMap_apply
    (e : HeightOneSpectrum (𝓞 L) →₀ ℤ)
    (v : HeightOneSpectrum (𝓞 K)) :
    idealNormExponentMap (K := K) (L := L) e v =
      e.sum fun W n =>
        if _root_.finitePlaceBelow (K := K) W = v then
          (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * n
        else
          0 := by
  classical
  simp [idealNormExponentMap, Finsupp.single_apply, eq_comm]

omit [FiniteDimensional K L] in
/-- The exponent pushforward can equivalently be written as the finite
sum over the primes above one fixed base prime. -/
theorem idealNormExponentMap_apply_eq_sum_above
    (e : HeightOneSpectrum (𝓞 L) →₀ ℤ)
    (v : HeightOneSpectrum (𝓞 K))
    [Fintype {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v}] :
    idealNormExponentMap (K := K) (L := L) e v =
      ∑ W : {W : HeightOneSpectrum (𝓞 L) //
          _root_.finitePlaceBelow (K := K) W = v},
        (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) * e W.1 := by
  classical
  let p : HeightOneSpectrum (𝓞 L) → Prop :=
    fun W => _root_.finitePlaceBelow (K := K) W = v
  let eAbove : {W : HeightOneSpectrum (𝓞 L) // p W} →₀ ℤ :=
    e.subtypeDomain p
  rw [idealNormExponentMap_apply]
  calc
    e.sum
          (fun W n =>
            if _root_.finitePlaceBelow (K := K) W = v then
              (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * n
            else 0) =
    eAbove.sum
          (fun W n =>
            (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) * n) := by
      simp only [eAbove, p, Finsupp.sum, Finsupp.support_subtypeDomain,
        Finsupp.subtypeDomain_apply]
      calc
        (∑ W ∈ e.support,
            if _root_.finitePlaceBelow (K := K) W = v then
              (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * e W
            else 0) =
            ∑ W ∈ e.support.filter
              (fun W => _root_.finitePlaceBelow (K := K) W = v),
              (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * e W :=
          (Finset.sum_filter _ _).symm
        _ =
            ∑ W ∈ Finset.subtype
              (fun W => _root_.finitePlaceBelow (K := K) W = v)
              e.support,
              (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) * e W.1 :=
          (Finset.sum_subtype_eq_sum_filter
            (fun W => (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * e W)).symm
    _ =
        ∑ W : {W : HeightOneSpectrum (𝓞 L) //
            _root_.finitePlaceBelow (K := K) W = v},
          (W.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) * e W.1 := by
      rw [Finsupp.sum_fintype]
      · rfl
      · intro W
        simp

private theorem factorizationEquiv_symm_toAdd
    (I : FractionalIdealGroup L) :
    ((FractionalIdealGroup.factorizationEquiv
      (K := L)).symm I).toAdd =
        FractionalIdealGroup.countVector I := by
  ext W
  have h := FractionalIdealGroup.count_factorization
    ((FractionalIdealGroup.factorizationEquiv
      (K := L)).symm I) W
  have hfac :=
    (FractionalIdealGroup.factorizationEquiv
      (K := L)).apply_symm_apply I
  change
    FractionalIdealGroup.factorization
      ((FractionalIdealGroup.factorizationEquiv
        (K := L)).symm I) = I at hfac
  rw [hfac] at h
  exact h.symm.trans (FractionalIdealGroup.countVector_apply I W).symm

/-- The genuine relative norm on nonzero fractional ideals. -/
noncomputable def fractionalIdealNorm :
    FractionalIdealGroup L →* FractionalIdealGroup K :=
  (FractionalIdealGroup.factorizationEquiv
      (K := K)).toMonoidHom.comp
    ((idealNormExponentMap
        (K := K) (L := L)).toMultiplicative.comp
      (FractionalIdealGroup.factorizationEquiv
        (K := L)).symm.toMonoidHom)

omit [FiniteDimensional K L] in
/-- The exponent of the norm at `v` is the inertia-degree weighted
pushforward of the upstairs prime exponents. -/
theorem count_fractionalIdealNorm
    (I : FractionalIdealGroup L)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
        (fractionalIdealNorm (K := K) (L := L) I :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      idealNormExponentMap (K := K) (L := L)
        (FractionalIdealGroup.countVector I) v := by
  change
    FractionalIdeal.count K v
        ((FractionalIdealGroup.factorization
          ((idealNormExponentMap
            (K := K) (L := L)).toMultiplicative
            ((FractionalIdealGroup.factorizationEquiv
              (K := L)).symm I)) : FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      _
  rw [FractionalIdealGroup.count_factorization]
  change
    idealNormExponentMap (K := K) (L := L)
        ((FractionalIdealGroup.factorizationEquiv
          (K := L)).symm I).toAdd v =
      _
  rw [factorizationEquiv_symm_toAdd]

omit [FiniteDimensional K L] in
private theorem fractionalIdealNormPrimeBelow_eq_finitePlaceBelow
    (W : HeightOneSpectrum (𝓞 L)) :
    ClassFieldTheory.fractionalIdealNormPrimeBelow K L W =
      _root_.finitePlaceBelow (K := K) W := by
  ext
  rfl

private theorem idealNormExponentMap_eq_public :
    idealNormExponentMap (K := K) (L := L) =
      ClassFieldTheory.fractionalIdealNormExponentMap K L := by
  unfold idealNormExponentMap ClassFieldTheory.fractionalIdealNormExponentMap
  simp only [fractionalIdealNormPrimeBelow_eq_finitePlaceBelow]

private theorem factorizationEquiv_eq_public
    (F : Type) [Field F] [NumberField F] :
    FractionalIdealGroup.factorizationEquiv (K := F) =
      ClassFieldTheory.NumberFieldFractionalIdealGroup.factorizationEquiv
        (K := F) := by
  apply MulEquiv.ext
  intro exps
  apply FractionalIdealGroup.ext_count
  intro v
  change FractionalIdeal.count F v
      ((FractionalIdealGroup.factorization exps : FractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F) =
    FractionalIdeal.count F v
      ((ClassFieldTheory.NumberFieldFractionalIdealGroup.factorization exps :
        FractionalIdealGroup F) :
        FractionalIdeal (nonZeroDivisors (𝓞 F)) F)
  rw [FractionalIdealGroup.count_factorization,
    ClassFieldTheory.NumberFieldFractionalIdealGroup.count_factorization]

/-- The Mathlib-level public fractional-ideal norm agrees with the norm used
by the idelic and ray-class constructions. -/
theorem fractionalIdealNorm_eq_public :
    fractionalIdealNorm (K := K) (L := L) =
      ClassFieldTheory.fractionalIdealNorm K L := by
  unfold fractionalIdealNorm ClassFieldTheory.fractionalIdealNorm
  rw [factorizationEquiv_eq_public K,
    factorizationEquiv_eq_public L,
    idealNormExponentMap_eq_public]

/-- The exponent of the fractional ideal attached to an idèle is its
finite local order. -/
@[simp]
theorem _root_.IdeleGroup.count_fractionalIdeal
    (a : IdeleGroup K)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
        (IdeleGroup.fractionalIdeal a :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      (FiniteIdeleGroup.localOrder v
        (IdeleGroup.finiteComponent v a)).toAdd := by
  change
    FractionalIdeal.count K v
        (((FractionalIdealGroup.factorization (K := K))
          (FiniteIdeleGroup.valuationVector a.2) :
            FractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      _
  rw [FractionalIdealGroup.count_factorization]
  rfl

/-- The genuine ideal norm is the fractional-ideal image of the
ordinary idèle norm. -/
theorem _root_.IdeleGroup.fractionalIdeal_ideleNorm
    (a : IdeleGroup L) :
    IdeleGroup.fractionalIdeal (IdeleGroup.norm K L a) =
      fractionalIdealNorm (K := K) (L := L)
        (IdeleGroup.fractionalIdeal a) := by
  classical
  apply FractionalIdealGroup.ext_count
  intro v
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    adicAbv_isNontrivial v
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v
  let :=
    AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv
      (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v},
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (_root_.finitePlaceAdicCompletionMap K L v W).toAlgebra
  rw [IdeleGroup.count_fractionalIdeal,
    count_fractionalIdealNorm]
  rw [IdeleGroup.finiteComponent_norm_eq_prod]
  rw [map_prod, toAdd_prod]
  change
    (∑ W : {W : HeightOneSpectrum (𝓞 L) //
        _root_.finitePlaceBelow (K := K) W = v},
      (FiniteIdeleGroup.localOrder v
        (LocalFieldTheory.normUnits
          (v.adicCompletion K) (W.1.adicCompletion L)
          (IdeleGroup.finiteComponent W.1 a))).toAdd) =
      _
  rw [idealNormExponentMap_apply_eq_sum_above]
  apply Finset.sum_congr rfl
  intro W _hW
  rw [FiniteIdeleGroup.localOrder_normUnits K L v W]
  rw [FractionalIdealGroup.countVector_apply,
    IdeleGroup.count_fractionalIdeal]

omit [FiniteDimensional K L] in
/-- The fractional ideal norm preserves coprimality with a modulus
after passing to the lifted modulus upstairs. -/
theorem fractionalIdealNorm_mem_primeToModulusIdeals
    (m : Modulus K)
    (I : primeToModulusIdeals
      (idealNormLiftedModulus (K := K) (L := L) m)) :
    fractionalIdealNorm (K := K) (L := L)
        (I : FractionalIdealGroup L) ∈
      primeToModulusIdeals m := by
  intro v hv
  rw [count_fractionalIdealNorm,
    idealNormExponentMap_apply]
  classical
  simp only [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro W hW
  by_cases hbelow :
      _root_.finitePlaceBelow (K := K) W = v
  · rw [ite_eq_left hbelow]
    have hLifted :
        W ∈ (idealNormLiftedModulus
          (K := K) (L := L) m).finitePart.support := by
      rw [mem_idealNormLiftedModulus_support_iff, hbelow]
      exact hv
    rw [FractionalIdealGroup.countVector_apply, I.property W hLifted]
    simp
  · rw [ite_eq_right hbelow]

/-- The ideal norm restricted to fractional ideals prime to the
corresponding moduli. -/
noncomputable def primeToModulusIdealNorm
    (m : Modulus K) :
    primeToModulusIdeals
        (idealNormLiftedModulus (K := K) (L := L) m) →*
      primeToModulusIdeals m where
  toFun I :=
    ⟨fractionalIdealNorm (K := K) (L := L)
        (I : FractionalIdealGroup L),
      fractionalIdealNorm_mem_primeToModulusIdeals
        (K := K) (L := L) m I⟩
  map_one' := by
    apply Subtype.ext
    exact map_one _
  map_mul' I J := by
    apply Subtype.ext
    exact map_mul _ _ _

omit [FiniteDimensional K L] in
@[simp]
theorem primeToModulusIdealNorm_coe
    (m : Modulus K)
    (I : primeToModulusIdeals
      (idealNormLiftedModulus (K := K) (L := L) m)) :
    (primeToModulusIdealNorm
        (K := K) (L := L) m I :
      FractionalIdealGroup K) =
        fractionalIdealNorm (K := K) (L := L)
          (I : FractionalIdealGroup L) :=
  rfl

/-- The finite component of an idèle prime to the lifted modulus has
norm satisfying the finite prime-to conditions of the base modulus. -/
theorem finite_norm_mem_finitePrimeToModulusSubgroup
    (m : Modulus K)
    (a : idelePrimeToModulusSubgroup
      (idealNormLiftedModulus (K := K) (L := L) m)) :
    (IdeleGroup.norm K L (a : IdeleGroup L)).2 ∈
      finitePrimeToModulusSubgroup m := by
  classical
  intro v hv
  let vK := HeightOneSpectrum.adicAbv K v
  let hvK : vK.IsNontrivial :=
    adicAbv_isNontrivial v
  let eAbove :=
    finitePlaceExtensionEquivAbove
      (K := K) (L := L) v
  let :=
    AlgebraicNumberTheory.Valuations.completionTensorDecomposition_extensionFintype
      (K := K) (L := L) vK hvK
  let : Fintype {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v} :=
    Fintype.ofEquiv
      (AlgebraicNumberTheory.Valuations.AbsoluteValueExtension vK L) eAbove
  let : ∀ W : {W : HeightOneSpectrum (𝓞 L) //
      _root_.finitePlaceBelow (K := K) W = v},
      Algebra (v.adicCompletion K) (W.1.adicCompletion L) :=
    fun W =>
      (_root_.finitePlaceAdicCompletionMap K L v W).toAlgebra
  change IdeleGroup.finiteComponent v
      (IdeleGroup.norm K L (a : IdeleGroup L)) ∈
        localHigherUnitGroup v (m.finitePart v)
  rw [IdeleGroup.finiteComponent_norm_eq_prod]
  apply Subgroup.prod_mem
  rintro ⟨W, rfl⟩ _
  have hnorm :=
    localHigherUnitGroup_idealNormLiftedModulusExponent_le
      (K := K) (L := L) m W hv
  have hmem := hnorm
    (a.property.2 W
      ((mem_idealNormLiftedModulus_support_iff
        (K := K) (L := L) m W).2 hv))
  let : Algebra
      ((_root_.finitePlaceBelow (K := K) W).adicCompletion K)
      (W.adicCompletion L) :=
    (_root_.finitePlaceAdicCompletionMap K L
      (_root_.finitePlaceBelow (K := K) W) ⟨W, rfl⟩).toAlgebra
  change
    LocalFieldTheory.normUnits
      ((_root_.finitePlaceBelow (K := K) W).adicCompletion K)
      (W.adicCompletion L)
      (IdeleGroup.finiteComponent W (a : IdeleGroup L)) ∈
        localHigherUnitGroup
          (_root_.finitePlaceBelow (K := K) W)
          (m.finitePart (_root_.finitePlaceBelow (K := K) W)) at hmem
  exact hmem

/-- The genuine norm-defined subgroup
`N_{L/K} J_L^m P_K^m` of ideals prime to `m`. -/
noncomputable def idealNormSubgroup
    (m : Modulus K) :
    Subgroup (primeToModulusIdeals m) :=
  (primeToModulusIdealNorm
    (K := K) (L := L) m).range ⊔
      principalRayIdealSubgroup m

end RayClass

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.IdealArtinMap
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000

/-!
# The ideal-theoretic Artin map

Let `N ≤ C_K` be a class-field norm subgroup and let `m` be a defining
modulus, so `C_K^m ≤ N`.  The idelic quotient map then factors through the
ideal ray class group.  Composing with the projection from ideals prime to
`m` gives the ideal-theoretic Artin map.  This file proves its surjectivity,
identifies its kernel, and records the exact sequence.

The target is kept as the concrete reciprocity quotient `C_K / N`; global
reciprocity identifies this quotient with the corresponding abelian Galois
group.
-/

open scoped NumberField BigOperators NumberField.LiesOver

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField

variable {K : Type} [Field K] [NumberField K]

local instance
    idealArtinMap_ideleClassGroupIsMulCommutative :
    IsMulCommutative (IdeleClassGroup K) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

local instance ideleClassSubgroupNormal
    (N : Subgroup (IdeleClassGroup K)) : N.Normal :=
  N.normal_of_isMulCommutative

/-- The quotient map from the ray class group modulo a defining modulus
to the class-field reciprocity quotient. -/
def rayClassToNormQuotient
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    RayClass.RayClassGroup m →*
      IdeleClassGroup K ⧸ N :=
  QuotientGroup.map
    (RayClass.Modulus.congruenceSubgroup m) N
    (MonoidHom.id (IdeleClassGroup K)) hm

/-- The ray-class quotient map sends the class of an idele class to its
class modulo the norm subgroup. -/
@[simp]
theorem rayClassToNormQuotient_mk
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (c : IdeleClassGroup K) :
    rayClassToNormQuotient m N hm
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m) c) =
      QuotientGroup.mk' N c :=
  rfl

/-- The quotient map attached to a defining modulus is surjective. -/
theorem rayClassToNormQuotient_surjective
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    Function.Surjective
      (rayClassToNormQuotient m N hm) := by
  intro q
  refine QuotientGroup.induction_on q ?_
  intro c
  exact
    ⟨QuotientGroup.mk'
        (RayClass.Modulus.congruenceSubgroup m) c, rfl⟩

/-- The Artin map on the ideal ray class group, obtained from the
idele-theoretic reciprocity quotient. -/
def idealRayClassArtinMap
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    RayClass.IdealRayClassGroup m →*
      IdeleClassGroup K ⧸ N :=
  (rayClassToNormQuotient m N hm).comp
    (RayClass.rayClassGroupEquivIdealRayClassGroup m).symm.toMonoidHom

/-- The ideal-ray-class Artin map is surjective. -/
theorem idealRayClassArtinMap_surjective
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    Function.Surjective
      (idealRayClassArtinMap m N hm) := by
  exact
    (rayClassToNormQuotient_surjective m N hm).comp
      (RayClass.rayClassGroupEquivIdealRayClassGroup m).symm.surjective

/-- The Artin map on fractional ideals prime to `m`. -/
def idealArtinMap
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    RayClass.primeToModulusIdeals m →*
      IdeleClassGroup K ⧸ N :=
  (idealRayClassArtinMap m N hm).comp
    (QuotientGroup.mk'
      (RayClass.principalRayIdealSubgroup m))

private theorem
    quotientRaySubgroupEquivIdealRayClassGroup_mk
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    RayClass.quotientRaySubgroupEquivIdealRayClassGroup m
        (QuotientGroup.mk'
          (RayClass.raySubgroupInPrimeTo m) a) =
      RayClass.idealRayProjection m a := by
  exact RayClass.quotientRaySubgroupEquivIdealRayClassGroup_mk m a

private theorem
    quotientRaySubgroupEquivIdeleRayQuotient_mk
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    RayClass.quotientRaySubgroupEquivIdeleRayQuotient m
        (QuotientGroup.mk'
          (RayClass.raySubgroupInPrimeTo m) a) =
      RayClass.primeToRayClassProjection m a := by
  exact RayClass.quotientRaySubgroupEquivIdeleRayQuotient_mk m a

private theorem rayClassGroupEquivIdeleQuotient_mk_mk
    (m : RayClass.Modulus K)
    (a : IdeleGroup K) :
    RayClass.rayClassGroupEquivIdeleQuotient m
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K) a)) =
      QuotientGroup.mk'
        (RayClass.Modulus.ideleCongruenceSubgroup m ⊔
          IdeleGroup.principalSubgroup K) a := by
  exact
    QuotientGroup.quotientQuotientEquivQuotientAux_mk_mk
      (IdeleGroup.principalSubgroup K)
      (RayClass.Modulus.ideleCongruenceSubgroup m ⊔
        IdeleGroup.principalSubgroup K)
      le_sup_right a

private theorem
    rayClassGroupEquivIdealRayClassGroup_mk_primeTo
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    RayClass.rayClassGroupEquivIdealRayClassGroup m
        (QuotientGroup.mk'
          (RayClass.Modulus.congruenceSubgroup m)
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K))) =
      RayClass.idealRayProjection m a := by
  change
    RayClass.quotientRaySubgroupEquivIdealRayClassGroup m
        ((RayClass.quotientRaySubgroupEquivIdeleRayQuotient m).symm
          (RayClass.rayClassGroupEquivIdeleQuotient m
            (QuotientGroup.mk'
              (RayClass.Modulus.congruenceSubgroup m)
              (QuotientGroup.mk'
                (IdeleGroup.principalSubgroup K)
                (a : IdeleGroup K))))) =
      RayClass.idealRayProjection m a
  rw [rayClassGroupEquivIdeleQuotient_mk_mk]
  change
    RayClass.quotientRaySubgroupEquivIdealRayClassGroup m
        ((RayClass.quotientRaySubgroupEquivIdeleRayQuotient m).symm
          (RayClass.primeToRayClassProjection m a)) =
      RayClass.idealRayProjection m a
  rw [← quotientRaySubgroupEquivIdeleRayQuotient_mk m a,
    MulEquiv.symm_apply_apply,
    quotientRaySubgroupEquivIdealRayClassGroup_mk]

/-- The ideal Artin map of the fractional ideal attached to a
prime-to-modulus idèle is its class in the idèle-class quotient. -/
@[simp]
theorem idealArtinMap_primeToIdealMap
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    idealArtinMap m N hm
        (RayClass.primeToIdealMap m a) =
      QuotientGroup.mk' N
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K)) := by
  let e :=
    RayClass.rayClassGroupEquivIdealRayClassGroup m
  let c : RayClass.RayClassGroup m :=
    QuotientGroup.mk'
      (RayClass.Modulus.congruenceSubgroup m)
      (QuotientGroup.mk'
        (IdeleGroup.principalSubgroup K)
        (a : IdeleGroup K))
  have he :
      e c = RayClass.idealRayProjection m a := by
    exact
      rayClassGroupEquivIdealRayClassGroup_mk_primeTo m a
  have he' :
      e.symm (RayClass.idealRayProjection m a) = c := by
    rw [← he, e.symm_apply_apply]
  change
    rayClassToNormQuotient m N hm
        (e.symm (RayClass.idealRayProjection m a)) =
      QuotientGroup.mk' N
        (QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K))
  rw [he', rayClassToNormQuotient_mk]

/-- The ideal group `H_m` attached to `N`: precisely the ideals whose
Artin class is trivial. -/
def idealArtinKernel
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    Subgroup (RayClass.primeToModulusIdeals m) :=
  (idealArtinMap m N hm).ker

/-- Principal ray ideals lie in the Artin kernel. -/
theorem principalRayIdealSubgroup_le_idealArtinKernel
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    RayClass.principalRayIdealSubgroup m ≤
      idealArtinKernel m N hm := by
  intro a ha
  change
    idealRayClassArtinMap m N hm
        (QuotientGroup.mk'
          (RayClass.principalRayIdealSubgroup m) a) =
      1
  have hqa :
      QuotientGroup.mk' (RayClass.principalRayIdealSubgroup m) a = 1 :=
    (QuotientGroup.eq_one_iff a).2 ha
  rw [hqa, map_one]

section NormDefinedFiniteKernel

variable
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]

omit [FiniteDimensional K L] in
/-- For choosing idèle representatives of ideal norms, retain the finite
part of the ideal-norm lifted modulus and impose positivity at every real
place upstairs.  Its prime-to ideal group is definitionally the same as the
one for `idealNormLiftedModulus`, while positivity makes its idèle norm
prime to the selected infinite part downstairs. -/
noncomputable def normIdeleLiftedModulus
    (m : RayClass.Modulus K) : RayClass.Modulus L :=
  RayClass.Modulus.narrowOfFinite
    (RayClass.idealNormLiftedModulus
      (K := K) (L := L) m).finitePart

private theorem ideleNorm_mem_finitePrimeToModulusSubgroup_aux
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup
      (normIdeleLiftedModulus (K := K) (L := L) m)) :
    (IdeleGroup.norm K L (a : IdeleGroup L)).2 ∈
      RayClass.finitePrimeToModulusSubgroup m := by
  let aFinite :
      RayClass.idelePrimeToModulusSubgroup
        (RayClass.idealNormLiftedModulus (K := K) (L := L) m) :=
    ⟨(a : IdeleGroup L), by
      constructor
      · apply
          (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff
            (RayClass.idealNormLiftedModulus
              (K := K) (L := L) m) _).2
        intro v hv
        have hNoInfinite :
            (RayClass.idealNormLiftedModulus
              (K := K) (L := L) m).infinitePart = ∅ :=
          rfl
        rw [hNoInfinite] at hv
        exact (Finset.notMem_empty _ hv).elim
      · exact a.property.2⟩
  exact
    RayClass.finite_norm_mem_finitePrimeToModulusSubgroup
      (K := K) (L := L) m aFinite

/-- The idèle norm carries idèles prime to the lifted modulus to
idèles prime to the base modulus.  At real places this uses positivity
of both real-real and complex-real local norms. -/
theorem ideleNorm_mem_idelePrimeToModulusSubgroup
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup
      (normIdeleLiftedModulus
        (K := K) (L := L) m)) :
    IdeleGroup.norm K L (a : IdeleGroup L) ∈
      RayClass.idelePrimeToModulusSubgroup m := by
  classical
  constructor
  · apply
      (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff m
        (IdeleGroup.norm K L (a : IdeleGroup L)).1).2
    intro v _hv
    let : ∀ W : {W : InfinitePlace L //
        _root_.infinitePlaceBelow (K := K) W = v.1},
        W.1.1.LiesOver v.1.1 :=
      fun W =>
        ⟨congrArg (fun q : InfinitePlace K => q.1) W.2⟩
    have hNormComponent :
        IdeleGroup.infiniteComponent v.1
            (IdeleGroup.norm K L (a : IdeleGroup L)) ∈
          RayClass.infinitePositiveSubgroup v.1 := by
      rw [IdeleGroup.infiniteComponent_norm_eq_prod]
      apply Subgroup.prod_mem
      intro W _hW
      apply
        (RayClass.mem_infinitePositiveSubgroup_iff v.1
          (LocalFieldTheory.normUnits
            v.1.Completion W.1.Completion
            (IdeleGroup.infiniteComponent W.1
              (a : IdeleGroup L)))).2
      intro hvReal
      have hbelow :
          W.1.comap (algebraMap K L) = v.1 := by
        simpa only [_root_.infinitePlaceBelow] using W.2
      rcases W.1.isReal_or_isComplex with hWReal | hWComplex
      · have hUpstairs :
            0 <
              InfinitePlace.Completion.ringEquivRealOfIsReal
                hWReal
              (IdeleGroup.infiniteComponent W.1
                  (a : IdeleGroup L) :
                  W.1.Completion) := by
          have hPositive :=
            (RayClass.Modulus.mem_infiniteCongruenceSubgroup_iff
              (normIdeleLiftedModulus
                (K := K) (L := L) m)
              (a : IdeleGroup L).1).1 a.property.1
                ⟨W.1, hWReal⟩ (by exact Finset.mem_univ _)
          exact
            (RayClass.mem_infinitePositiveSubgroup_iff W.1
              (IdeleGroup.infiniteComponent W.1
                (a : IdeleGroup L))).1 hPositive hWReal
        have hNorm :=
          Reciprocity.infinitePlace_normUnits_real_real
            (K := K) (K' := L) v.1 W.1 hbelow
              hvReal hWReal
              (IdeleGroup.infiniteComponent W.1
                (a : IdeleGroup L))
        have hNormVal := congrArg Units.val hNorm
        change
          0 <
            ((Units.mapEquiv
              (InfinitePlace.Completion.ringEquivRealOfIsReal
                hvReal).toMulEquiv)
              (LocalFieldTheory.normUnits
                v.1.Completion W.1.Completion
                (IdeleGroup.infiniteComponent W.1
                  (a : IdeleGroup L))) : ℝ)
        rw [hNormVal]
        change
          0 <
            InfinitePlace.Completion.ringEquivRealOfIsReal
              hWReal
              (IdeleGroup.infiniteComponent W.1
                (a : IdeleGroup L) : W.1.Completion)
        exact hUpstairs
      · simpa only [
            InfinitePlace.Completion.ringEquivRealOfIsReal_apply] using
          Reciprocity.infinitePlace_normUnits_real_complex_pos
            (K := K) (K' := L) v.1 W.1 hbelow
              hvReal hWComplex
              (IdeleGroup.infiniteComponent W.1
                (a : IdeleGroup L))
    simpa only [IdeleGroup.infiniteComponent_apply] using hNormComponent
  · exact ideleNorm_mem_finitePrimeToModulusSubgroup_aux m a

/-- The ordinary idèle norm restricted to the prime-to-modulus
subgroups selected by the lifted modulus. -/
noncomputable def primeToModulusIdeleNorm
    (m : RayClass.Modulus K) :
    RayClass.idelePrimeToModulusSubgroup
        (normIdeleLiftedModulus
          (K := K) (L := L) m) →*
      RayClass.idelePrimeToModulusSubgroup m where
  toFun a :=
    ⟨IdeleGroup.norm K L (a : IdeleGroup L),
      ideleNorm_mem_idelePrimeToModulusSubgroup
        (K := K) (L := L) m a⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (IdeleGroup.norm K L)
  map_mul' a b := by
    apply Subtype.ext
    exact
      (IdeleGroup.norm K L).map_mul
        (a : IdeleGroup L) (b : IdeleGroup L)

/-- The restricted idèle norm and the genuine ideal norm commute with
the prime-to-modulus fractional-ideal maps. -/
@[simp]
theorem primeToIdealMap_primeToModulusIdeleNorm
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup
      (normIdeleLiftedModulus
        (K := K) (L := L) m)) :
    RayClass.primeToIdealMap m
        (primeToModulusIdeleNorm
          (K := K) (L := L) m a) =
      RayClass.primeToModulusIdealNorm
        (K := K) (L := L) m
        (RayClass.primeToIdealMap
          (normIdeleLiftedModulus
            (K := K) (L := L) m) a) := by
  apply Subtype.ext
  exact
    IdeleGroup.fractionalIdeal_ideleNorm
      (K := K) (L := L) (a : IdeleGroup L)

omit [FiniteDimensional K L] in
private theorem
    exists_primeToModulusIdele_norm_class_eq_of_mem_idealArtinKernel
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    {I : RayClass.primeToModulusIdeals m}
    (hI : I ∈ idealArtinKernel m
      (_root_.ideleClassNorm K L).range hm) :
    ∃ a : RayClass.idelePrimeToModulusSubgroup m,
      RayClass.primeToIdealMap m a = I ∧
        ∃ b : RayClass.idelePrimeToModulusSubgroup
            (normIdeleLiftedModulus
              (K := K) (L := L) m),
          QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (IdeleGroup.norm K L (b : IdeleGroup L)) =
            QuotientGroup.mk'
              (IdeleGroup.principalSubgroup K)
              (a : IdeleGroup K) := by
  change
    idealArtinMap m
        (_root_.ideleClassNorm K L).range hm I = 1 at hI
  obtain ⟨a, ha⟩ :=
    RayClass.primeToIdealMap_surjective m I
  have haKernel :
      QuotientGroup.mk'
          (_root_.ideleClassNorm K L).range
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K)) = 1 := by
    rw [← idealArtinMap_primeToIdealMap m
      (_root_.ideleClassNorm K L).range hm a, ha]
    exact hI
  have haNormRange :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K) ∈
        (_root_.ideleClassNorm K L).range :=
    (QuotientGroup.eq_one_iff _).1 haKernel
  obtain ⟨c, hc⟩ := haNormRange
  obtain ⟨b, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (IdeleGroup.principalSubgroup L) c
  obtain ⟨x, hbx⟩ :=
    RayClass.exists_principal_quotient_mem_primeTo
      (normIdeleLiftedModulus
        (K := K) (L := L) m) b
  let b' :
      RayClass.idelePrimeToModulusSubgroup
        (normIdeleLiftedModulus
          (K := K) (L := L) m) :=
    ⟨b * (IdeleGroup.principalIdele L x)⁻¹, hbx⟩
  have hb'class :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L)
          (b' : IdeleGroup L) =
        QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L) b := by
    change
      QuotientGroup.mk'
            (IdeleGroup.principalSubgroup L)
            (b * (IdeleGroup.principalIdele L x)⁻¹) =
          QuotientGroup.mk'
            (IdeleGroup.principalSubgroup L) b
    apply
      (QuotientGroup.eq_iff_div_mem
        (N := IdeleGroup.principalSubgroup L)
        (x := b * (IdeleGroup.principalIdele L x)⁻¹)
        (y := b)).2
    have hp :
        IdeleGroup.principalIdele L x ∈
          IdeleGroup.principalSubgroup L :=
      ⟨x, rfl⟩
    have hdiv :
        (b * (IdeleGroup.principalIdele L x)⁻¹) / b =
          (IdeleGroup.principalIdele L x)⁻¹ := by
      rw [div_eq_mul_inv]
      calc
        b * (IdeleGroup.principalIdele L x)⁻¹ * b⁻¹ =
            (IdeleGroup.principalIdele L x)⁻¹ * (b * b⁻¹) := by
          ac_rfl
        _ = (IdeleGroup.principalIdele L x)⁻¹ := by
          simp only [mul_inv_cancel, mul_one]
    rw [hdiv]
    exact (IdeleGroup.principalSubgroup L).inv_mem hp
  refine ⟨a, ha, b', ?_⟩
  rw [← _root_.ideleClassNorm_mk, hb'class]
  exact hc

private theorem
    primeToIdealMap_mem_idealNormSubgroup_of_norm_class_eq
    (m : RayClass.Modulus K)
    (a : RayClass.idelePrimeToModulusSubgroup m)
    (b : RayClass.idelePrimeToModulusSubgroup
      (normIdeleLiftedModulus
        (K := K) (L := L) m))
    (hNormClass :
      QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (IdeleGroup.norm K L (b : IdeleGroup L)) =
        QuotientGroup.mk'
          (IdeleGroup.principalSubgroup K)
          (a : IdeleGroup K)) :
    RayClass.primeToIdealMap m a ∈
      RayClass.idealNormSubgroup
        (K := K) (L := L) m := by
  let nb : RayClass.idelePrimeToModulusSubgroup m :=
    primeToModulusIdeleNorm
      (K := K) (L := L) m b
  let d : RayClass.idelePrimeToModulusSubgroup m :=
    a * nb⁻¹
  have hdPrincipal :
      (d : IdeleGroup K) ∈
        IdeleGroup.principalSubgroup K := by
    rw [← QuotientGroup.eq_one_iff]
    change
      QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            ((a : IdeleGroup K) *
              (IdeleGroup.norm K L
                (b : IdeleGroup L))⁻¹) = 1
    rw [map_mul, map_inv, hNormClass]
    exact mul_inv_cancel _
  have hdRay :
      RayClass.primeToIdealMap m d ∈
        RayClass.principalRayIdealSubgroup m :=
    ⟨d, hdPrincipal, rfl⟩
  let J :=
    RayClass.primeToIdealMap
      (normIdeleLiftedModulus
        (K := K) (L := L) m) b
  let n :=
    RayClass.primeToModulusIdealNorm
      (K := K) (L := L) m J
  have hnRange :
      n ∈
        (RayClass.primeToModulusIdealNorm
          (K := K) (L := L) m).range :=
    ⟨J, rfl⟩
  have hnbIdeal :
      RayClass.primeToIdealMap m nb = n :=
    primeToIdealMap_primeToModulusIdeleNorm
      (K := K) (L := L) m b
  have hdIdeal :
      RayClass.primeToIdealMap m d =
        RayClass.primeToIdealMap m a * n⁻¹ := by
    change
      RayClass.primeToIdealMap m (a * nb⁻¹) =
        RayClass.primeToIdealMap m a * n⁻¹
    rw [map_mul, map_inv, hnbIdeal]
  rw [RayClass.idealNormSubgroup, Subgroup.mem_sup]
  refine
    ⟨n, hnRange, RayClass.primeToIdealMap m d,
      hdRay, ?_⟩
  calc
    n * RayClass.primeToIdealMap m d =
        n * (RayClass.primeToIdealMap m a * n⁻¹) := by
      rw [hdIdeal]
    _ = RayClass.primeToIdealMap m a * (n * n⁻¹) := by
      ac_rfl
    _ = RayClass.primeToIdealMap m a := by
      rw [mul_inv_cancel, mul_one]

private theorem idealArtinKernel_le_idealNormSubgroup
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    idealArtinKernel m
        (_root_.ideleClassNorm K L).range hm ≤
      RayClass.idealNormSubgroup
        (K := K) (L := L) m := by
  intro I hI
  obtain ⟨a, ha, b, hab⟩ :=
    exists_primeToModulusIdele_norm_class_eq_of_mem_idealArtinKernel
      (K := K) (L := L) m hm hI
  rw [← ha]
  exact
    primeToIdealMap_mem_idealNormSubgroup_of_norm_class_eq
      (K := K) (L := L) m a b hab

private theorem idealNormSubgroup_le_idealArtinKernel
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    RayClass.idealNormSubgroup
        (K := K) (L := L) m ≤
      idealArtinKernel m
        (_root_.ideleClassNorm K L).range hm := by
  rw [RayClass.idealNormSubgroup]
  apply sup_le
  · rintro n ⟨J, rfl⟩
    obtain ⟨b, hb⟩ :=
      RayClass.primeToIdealMap_surjective
        (normIdeleLiftedModulus
          (K := K) (L := L) m) J
    change
      idealArtinMap m
          (_root_.ideleClassNorm K L).range hm
          (RayClass.primeToModulusIdealNorm
            (K := K) (L := L) m J) = 1
    rw [← hb,
      ← primeToIdealMap_primeToModulusIdeleNorm
        (K := K) (L := L) m b,
      idealArtinMap_primeToIdealMap]
    apply (QuotientGroup.eq_one_iff _).2
    exact
      ⟨QuotientGroup.mk'
          (IdeleGroup.principalSubgroup L)
          (b : IdeleGroup L),
        _root_.ideleClassNorm_mk
          K L (b : IdeleGroup L)⟩
  · exact
      principalRayIdealSubgroup_le_idealArtinKernel
        m (_root_.ideleClassNorm K L).range hm

/-- For a finite extension and a defining modulus, the kernel of the ideal
Artin map is exactly the genuine norm-defined ideal group
`N_{L/K} J_L^m P_K^m`. -/
theorem idealArtinKernel_eq_idealNormSubgroup_of_finiteExtension
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    idealArtinKernel m
        (_root_.ideleClassNorm K L).range hm =
      RayClass.idealNormSubgroup
        (K := K) (L := L) m :=
  le_antisymm
    (idealArtinKernel_le_idealNormSubgroup
      (K := K) (L := L) m hm)
    (idealNormSubgroup_le_idealArtinKernel
      (K := K) (L := L) m hm)

end NormDefinedFiniteKernel

section NormDefinedKernel

variable
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]

omit [IsGalois K L] in
/-- For a defining modulus, the kernel of the ideal Artin map is exactly the
genuine norm-defined ideal group `N_{L/K} J_L^m P_K^m` for a finite Galois
extension.  This preserves the original Galois-facing API while delegating to
the finite-extension theorem. -/
theorem idealArtinKernel_eq_idealNormSubgroup
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    idealArtinKernel m
        (_root_.ideleClassNorm K L).range hm =
      RayClass.idealNormSubgroup
        (K := K) (L := L) m :=
  idealArtinKernel_eq_idealNormSubgroup_of_finiteExtension
    (K := K) (L := L) m hm

end NormDefinedKernel

/-- The Artin map on ideals is surjective. -/
theorem idealArtinMap_surjective
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    Function.Surjective (idealArtinMap m N hm) := by
  exact
    (idealRayClassArtinMap_surjective m N hm).comp
      (QuotientGroup.mk'_surjective
        (RayClass.principalRayIdealSubgroup m))

/-- Exactness of
`1 → H_m → J_K^m → C_K/N → 1`. -/
theorem idealArtin_exact
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    (∀ a : RayClass.primeToModulusIdeals m,
      idealArtinMap m N hm a = 1 ↔
        a ∈ idealArtinKernel m N hm) ∧
      Function.Surjective (idealArtinMap m N hm) := by
  exact ⟨fun _ => Iff.rfl, idealArtinMap_surjective m N hm⟩

section ActualGaloisArtin

variable
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The ideal-theoretic Artin map with its actual Galois-group target.

For a defining modulus of the genuine norm subgroup
`N_{L/K} C_L`, this is the quotient-valued ideal Artin map followed by
the global norm-residue equivalence
`C_K / N_{L/K} C_L ≃ Gal(L/K)`. -/
noncomputable def idealArtinGaloisMap
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    RayClass.primeToModulusIdeals m →*
      (L ≃ₐ[K] L) :=
  (AddEquiv.toMultiplicative
      (Reciprocity.globalNormResidueEquiv K L)).toMonoidHom.comp
    (idealArtinMap m
      ((_root_.ideleClassNorm K L).range) hm)

/-- Evaluation of the actual ideal Artin map is the global
norm-residue equivalence applied to the quotient-valued ideal Artin
class. -/
@[simp]
theorem idealArtinGaloisMap_apply
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    idealArtinGaloisMap (K := K) (L := L) m hm a =
      Additive.toMul
        (Reciprocity.globalNormResidueEquiv K L
          (Additive.ofMul
            (idealArtinMap m
              ((_root_.ideleClassNorm K L).range) hm a))) :=
  rfl

/-- The actual Galois-valued ideal Artin map is surjective. -/
theorem idealArtinGaloisMap_surjective
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    Function.Surjective
      (idealArtinGaloisMap (K := K) (L := L) m hm) := by
  exact
    (AddEquiv.toMultiplicative
      (Reciprocity.globalNormResidueEquiv K L)).surjective.comp
      (idealArtinMap_surjective m
        ((_root_.ideleClassNorm K L).range) hm)

/-- Passing from the genuine norm quotient to the actual Galois group
does not change the ideal Artin kernel. -/
@[simp]
theorem idealArtinGaloisMap_ker
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    (idealArtinGaloisMap
        (K := K) (L := L) m hm).ker =
      idealArtinKernel m
        ((_root_.ideleClassNorm K L).range) hm := by
  ext a
  let e :=
    AddEquiv.toMultiplicative
      (Reciprocity.globalNormResidueEquiv K L)
  change
    e
          (idealArtinMap m
            ((_root_.ideleClassNorm K L).range) hm a) =
        1 ↔
      idealArtinMap m
          ((_root_.ideleClassNorm K L).range) hm a =
        1
  exact e.map_eq_one_iff

/-- Exactness of the actual ideal Artin sequence
`1 → H_m → J_K^m → Gal(L/K) → 1`. -/
theorem idealArtinGalois_exact
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    (∀ a : RayClass.primeToModulusIdeals m,
      idealArtinGaloisMap (K := K) (L := L) m hm a = 1 ↔
        a ∈ idealArtinKernel m
          ((_root_.ideleClassNorm K L).range) hm) ∧
      Function.Surjective
        (idealArtinGaloisMap (K := K) (L := L) m hm) := by
  constructor
  · intro a
    change
      a ∈
          (idealArtinGaloisMap
            (K := K) (L := L) m hm).ker ↔
        a ∈ idealArtinKernel m
          ((_root_.ideleClassNorm K L).range) hm
    rw [idealArtinGaloisMap_ker]
  · exact idealArtinGaloisMap_surjective m hm

end ActualGaloisArtin

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.IdealArtinQuotient
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The ideal Artin quotient

For a defining modulus `m`, the ideal-theoretic Artin map is surjective and
has kernel `H_m`.  The first isomorphism theorem therefore identifies
`J_K^m / H_m` with the corresponding idelic norm quotient `C_K / N`.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField

variable {K : Type} [Field K] [NumberField K]

-- Reuse the normality witness embedded in the imported ideal-Artin definitions.
-- Choosing a different generic witness here makes quotient equivalences compare
-- enormous, propositionally equal but non-definitional terms.
attribute [local instance] ideleClassSubgroupNormal

local instance idealArtinKernelNormal
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    (idealArtinKernel m N hm).Normal := by
  change (idealArtinMap m N hm).ker.Normal
  infer_instance

/-- The ideal class-field isomorphism
`J_K^m / H_m ≃ C_K / N`. -/
noncomputable def idealClassQuotientEquivNormQuotient
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N) :
    RayClass.primeToModulusIdeals m ⧸
        idealArtinKernel m N hm ≃*
      IdeleClassGroup K ⧸ N := by
  have hker :
      idealArtinKernel m N hm =
        (idealArtinMap m N hm).ker :=
    rfl
  exact
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (idealArtinMap m N hm)
        (idealArtinMap_surjective m N hm))

/-- The ideal class-field equivalence sends a quotient representative to
its ideal Artin image. -/
@[simp]
theorem idealClassQuotientEquivNormQuotient_mk
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (a : RayClass.primeToModulusIdeals m) :
    idealClassQuotientEquivNormQuotient m N hm
        (QuotientGroup.mk' (idealArtinKernel m N hm) a) =
      idealArtinMap m N hm a :=
  rfl

/-- The Artin kernel is exactly the equivalence relation defining the
ideal class-field quotient. -/
theorem idealClassQuotient_mk_eq_one_iff
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (a : RayClass.primeToModulusIdeals m) :
    QuotientGroup.mk' (idealArtinKernel m N hm) a = 1 ↔
      idealArtinMap m N hm a = 1 := by
  exact
    (QuotientGroup.eq_one_iff a).trans
      (((idealArtin_exact m N hm).1 a).symm)

section ActualGaloisQuotient

variable
    {L : Type} [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The ideal class-field isomorphism with the actual Galois group:
`J_K^m / H_m ≃ Gal(L/K)`.

Its first factor is the ideal/idèle norm-quotient comparison, and its
second factor is the genuine global norm-residue equivalence. -/
noncomputable def idealClassQuotientEquivGaloisGroup
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    RayClass.primeToModulusIdeals m ⧸
        idealArtinKernel m
          ((_root_.ideleClassNorm K L).range) hm ≃*
      (L ≃ₐ[K] L) :=
  (idealClassQuotientEquivNormQuotient m
      ((_root_.ideleClassNorm K L).range) hm).trans
    (AddEquiv.toMultiplicative
      (Reciprocity.globalNormResidueEquiv K L))

/-- On a representative ideal, the actual ideal class-field
isomorphism evaluates to the genuine Galois-valued ideal Artin map. -/
@[simp]
theorem idealClassQuotientEquivGaloisGroup_mk
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    idealClassQuotientEquivGaloisGroup
        (K := K) (L := L) m hm
        (QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm) a) =
      idealArtinGaloisMap (K := K) (L := L) m hm a :=
  rfl

/-- An ideal class is trivial in the class-field quotient exactly when
its actual Galois-valued Artin symbol is trivial. -/
theorem idealClassQuotient_mk_eq_one_iff_galoisArtin_eq_one
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm) a =
        1 ↔
      idealArtinGaloisMap
          (K := K) (L := L) m hm a =
        1 := by
  exact
    (QuotientGroup.eq_one_iff a).trans
      (((idealArtinGalois_exact
        (K := K) (L := L) m hm).1 a).symm)

end ActualGaloisQuotient

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.IdealFrobenius
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ideal Frobenius classes and the decomposition law

This file records the ideal-class-field ingredient of the decomposition
law.  A prime outside a defining modulus gives an element of the ideal
Artin quotient, and the first isomorphism theorem preserves its order.
The general unramified Galois identity `r * f = n` belongs to
`RamificationTheory.HilbertRamification.Dedekind.Basic`.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

attribute [local instance]
  ideleClassSubgroupNormal idealArtinKernelNormal

/-- The ideal-theoretic Frobenius class attached to a prime outside the
defining modulus.  Under global reciprocity this is the usual Frobenius
automorphism. -/
def idealFrobeniusClass
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    IdeleClassGroup K ⧸ N :=
  idealArtinMap m N hm
    (RayClass.primeToModulusIdeal m v hv)

/-- The order of the Artin image of `v` is the order of `v` modulo the
ideal group `H_m`. -/
theorem orderOf_idealFrobeniusClass
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    orderOf (idealFrobeniusClass m N hm v hv) =
      orderOf
        (QuotientGroup.mk' (idealArtinKernel m N hm)
          (RayClass.primeToModulusIdeal m v hv)) := by
  exact
    (idealClassQuotientEquivNormQuotient m N hm).orderOf_eq
      (QuotientGroup.mk' (idealArtinKernel m N hm)
        (RayClass.primeToModulusIdeal m v hv))

/-- A power of a prime ideal lies in the defining ideal group exactly
when the order of its class in `J_K^m / H_m` divides the exponent.

This is the precise group-theoretic form of the "smallest positive
`f` with `p^f ∈ H_m`" clause in the unramified decomposition law. -/
theorem primeIdeal_pow_mem_idealArtinKernel_iff_orderOf_dvd
    (m : RayClass.Modulus K)
    (N : Subgroup (IdeleClassGroup K))
    (hm : RayClass.Modulus.congruenceSubgroup m ≤ N)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (n : ℕ) :
    (RayClass.primeToModulusIdeal m v hv) ^ n ∈
        idealArtinKernel m N hm ↔
      orderOf
        (QuotientGroup.mk' (idealArtinKernel m N hm)
            (RayClass.primeToModulusIdeal m v hv)) ∣
        n := by
  constructor
  · intro hmem
    have hq :
        QuotientGroup.mk' (idealArtinKernel m N hm)
            ((RayClass.primeToModulusIdeal m v hv) ^ n) = 1 :=
      (QuotientGroup.eq_one_iff
        ((RayClass.primeToModulusIdeal m v hv) ^ n)).2 hmem
    apply orderOf_dvd_iff_pow_eq_one.2
    simpa only [map_pow] using hq
  · intro hdvd
    have hq :
        (QuotientGroup.mk' (idealArtinKernel m N hm)
            (RayClass.primeToModulusIdeal m v hv)) ^ n = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 hdvd
    apply
      (QuotientGroup.eq_one_iff
        ((RayClass.primeToModulusIdeal m v hv) ^ n)).1
    calc
      QuotientGroup.mk' (idealArtinKernel m N hm)
            ((RayClass.primeToModulusIdeal m v hv) ^ n) =
          (QuotientGroup.mk' (idealArtinKernel m N hm)
            (RayClass.primeToModulusIdeal m v hv)) ^ n :=
        map_pow _ _ n
      _ = 1 := hq

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.SmallHilbertSplitting
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Splitting in the small Hilbert class field

The small Hilbert class field has reciprocity quotient the ordinary ideal
class group.  Thus the Frobenius class of a finite prime is its ordinary
ideal class, and it is trivial precisely when the prime ideal is principal.
-/

open scoped NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField IsDedekindDomain

/-- Canonical class-group commutativity supplies normality for the quotient. -/
theorem smallHilbertSplittingClassGroupIsMulCommutative
    (F : Type*) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] smallHilbertSplittingClassGroupIsMulCommutative

variable {K : Type*} [Field K] [NumberField K]

/-- The Frobenius class of a finite prime in the reciprocity quotient of
the small Hilbert class field. -/
noncomputable def smallHilbertFrobeniusClass
    (v : HeightOneSpectrum (𝓞 K)) :
    IdeleClassGroup K ⧸
      GlobalClassFields.smallHilbertClassFieldNormSubgroup :=
  (GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm
    (ClassGroup.mk K (FractionalIdealGroup.prime v))

/-- Reciprocity formulation of complete splitting in the small Hilbert
class field: the prime Frobenius class is trivial. -/
def SplitsCompletelyInSmallHilbertClassField
    (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  smallHilbertFrobeniusClass v = 1

/-- A finite prime splits completely in the small Hilbert class
field if and only if its prime ideal is principal. -/
theorem splitsCompletelyInSmallHilbertClassField_iff_principal
    (v : HeightOneSpectrum (𝓞 K)) :
    SplitsCompletelyInSmallHilbertClassField v ↔
      FractionalIdealGroup.prime v ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
  change
    (GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
        (K := K)).symm
          (ClassGroup.mk K (FractionalIdealGroup.prime v)) =
        1 ↔
      FractionalIdealGroup.prime v ∈
        (toPrincipalIdeal (𝓞 K) K).range
  rw [←
    (GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm.map_one,
    (GlobalClassFields.smallHilbertClassFieldQuotientEquivClassGroup
      (K := K)).symm.injective.eq_iff]
  exact
    IdeleGroup.classGroup_mk_eq_one_iff
      (FractionalIdealGroup.prime v)

/-- Existential generator form of the small Hilbert splitting criterion. -/
theorem splitsCompletelyInSmallHilbertClassField_iff_exists_generator
    (v : HeightOneSpectrum (𝓞 K)) :
    SplitsCompletelyInSmallHilbertClassField v ↔
      ∃ x : Kˣ,
        toPrincipalIdeal (𝓞 K) K x =
          FractionalIdealGroup.prime v := by
  rw [splitsCompletelyInSmallHilbertClassField_iff_principal]
  rfl

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.FractionalIdealNormPrimeExponent
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Prime exponents of a fractional-ideal norm

At a finite prime of the base, the exponent of the norm is the sum of the
upstairs exponents, each weighted by its inertia degree.  This is the
calculation needed when passing from ideals to norm-defined ray subgroups.
-/

open scoped Classical NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

universe u v

/-- The exponent at `v` of an ideal norm is the inertia-degree-weighted sum
of the exponents at the primes lying above `v`. -/
theorem fractionalIdealNorm_primeExponent
    (K : Type u) (L : Type v)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (I : NumberFieldFractionalIdealGroup L)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v
        ((fractionalIdealNorm K L I : NumberFieldFractionalIdealGroup K) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) =
      (NumberFieldFractionalIdealGroup.countVector I).sum fun W n =>
        if fractionalIdealNormPrimeBelow K L W = v then
          (W.asIdeal.inertiaDeg (𝓞 K) : ℤ) * n
        else 0 := by
  exact fractionalIdealNorm_count K L I v

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.PowerClassGroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Multiplicative power-class groups
-/

namespace ClassFieldTheory

universe u

/-- The multiplicative group of a field modulo its `n`-th powers. -/
def PowerClassGroup (K : Type u) [Field K] (n : ℕ+) : Type u :=
  Kˣ ⧸ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range

instance instCommGroupPowerClassGroup
    (K : Type u) [Field K] (n : ℕ+) : CommGroup (PowerClassGroup K n) := by
  unfold PowerClassGroup
  infer_instance

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.HilbertPairing
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Pairings on power classes
-/

namespace ClassFieldTheory

universe u

/-- Multiplicative pairings on `n`-th power classes with values in the
`n`-th roots of unity. -/
abbrev HilbertPairing (K : Type u) [Field K] (n : ℕ+) :=
  PowerClassGroup K n →*
    (PowerClassGroup K n →* rootsOfUnity (n : ℕ) K)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.PowerClass
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Canonical power classes
-/

namespace ClassFieldTheory

universe u

/-- The canonical class of a nonzero field element modulo `n`-th powers. -/
def powerClass (K : Type u) [Field K] (n : ℕ+) : Kˣ →* PowerClassGroup K n := by
  unfold PowerClassGroup
  exact QuotientGroup.mk' (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.HilbertPairingSymbol
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Evaluation of a Hilbert pairing on representatives
-/

namespace ClassFieldTheory.HilbertPairing

universe u

/-- Evaluate a power-class pairing on representatives in `Kˣ`. -/
def symbol
    {K : Type u} [Field K] {n : ℕ+}
    (B : HilbertPairing K n) (a b : Kˣ) :
    rootsOfUnity (n : ℕ) K :=
  B (powerClass K n a) (powerClass K n b)

end ClassFieldTheory.HilbertPairing

end
