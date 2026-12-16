-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.SplittingField.Construction
public import DZ436.P0047
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Data.Fintype.EquivFin
public import DZ436.P0171

@[expose] public section

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.KummerAlgebra
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Canonical Kummer algebras
-/

namespace ClassFieldTheory

universe u

/-- The Kummer algebra `K[X] / (X^n - a)`.  It remains canonical when the
polynomial is reducible, so no root in a chosen closure is required. -/
abbrev KummerAlgebra
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ) :=
  AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K))

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.IsKummerNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norms from Kummer algebras
-/

namespace ClassFieldTheory

universe u

/-- A nonzero element `b` is a norm from the Kummer algebra
`K[X] / (X^n - a)`. -/
def IsKummerNorm
    (K : Type u) [Field K] (n : ℕ+) (a b : Kˣ) : Prop :=
  ∃ y : (KummerAlgebra K n a)ˣ,
    Algebra.norm K (y : KummerAlgebra K n a) = (b : K)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.KummerAlgebraNormSubgroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norm subgroup of a Kummer algebra

This is the image of the determinant norm on units of `K[X] / (X^n - a)`.
The algebra need not be a field, so this subgroup is defined without any
irreducibility assumption on the polynomial.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- The unit-norm image of the possibly reducible Kummer algebra. -/
def kummerAlgebraNormSubgroup
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ) : Subgroup Kˣ :=
  (Units.map (Algebra.norm K : KummerAlgebra K n a →* K)).range

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraFiniteFree
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Finite freeness of a Kummer algebra

The polynomial `X ^ n - a` is monic for positive `n`. Its quotient algebra is
finite free even when that polynomial is reducible, so no field assumption is
placed on the Kummer algebra.
-/

namespace ClassFieldTheory

universe u

/-- A Kummer algebra is finite free over its base field, including reducible
and degree-one cases. -/
theorem kummerAlgebra_finiteFree
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ) :
    Module.Finite K (KummerAlgebra K n a) ∧
      Module.Free K (KummerAlgebra K n a) := by
  let p : Polynomial K :=
    Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  have hp : p.Monic :=
    Polynomial.monic_X_pow_sub_C (a : K) (Nat.ne_of_gt n.pos)
  change Module.Finite K (AdjoinRoot p) ∧ Module.Free K (AdjoinRoot p)
  exact ⟨hp.finite_adjoinRoot, hp.free_adjoinRoot⟩

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraFiniteEtale
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Finite étaleness of a Kummer algebra

The quotient by `X ^ n - a` is finite étale when the exponent is invertible in
the base field.  This includes reducible polynomials: the algebra need not be
a field.
-/

namespace ClassFieldTheory

open Polynomial

universe u

/-- The canonical Kummer algebra is finite étale when its exponent is a unit
in the base field. -/
theorem kummerAlgebra_finiteEtale
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ)
    (hn : IsUnit ((n : ℕ) : K)) :
    Module.Finite K (KummerAlgebra K n a) ∧
      Algebra.Etale K (KummerAlgebra K n a) := by
  have hFinite : Module.Finite K (KummerAlgebra K n a) :=
    (kummerAlgebra_finiteFree K n a).1
  have hFormal : Algebra.FormallyEtale K (KummerAlgebra K n a) := by
    let f : K[X] := X ^ (n : ℕ) - C (a : K)
    change Algebra.FormallyEtale K (AdjoinRoot f)
    have hf : f.Monic :=
      Polynomial.monic_X_pow_sub_C (a : K) (Nat.ne_of_gt n.pos)
    have hrootPow : (AdjoinRoot.root f) ^ (n : ℕ) =
        AdjoinRoot.of f (a : K) := by
      change (AdjoinRoot.root (X ^ (n : ℕ) - C (a : K))) ^ (n : ℕ) =
        AdjoinRoot.of (X ^ (n : ℕ) - C (a : K)) (a : K)
      rw [← sub_eq_zero, ← AdjoinRoot.eval₂_root, eval₂_sub,
        eval₂_C, eval₂_pow, eval₂_X]
    have hrootUnit : IsUnit (AdjoinRoot.root f) := by
      refine (isUnit_pow_iff n.ne_zero).mp ?_
      rw [hrootPow]
      exact a.isUnit.map (AdjoinRoot.of f)
    have hDerivativeFormula :
        aeval (AdjoinRoot.root f) f.derivative =
          algebraMap K (AdjoinRoot f) (n : K) *
            AdjoinRoot.root f ^ ((n : ℕ) - 1) := by
      dsimp [f]
      simp [Polynomial.derivative_X_pow]
    have hDerivative : IsUnit (aeval (AdjoinRoot.root f) f.derivative) := by
      rw [hDerivativeFormula]
      exact (hn.map (algebraMap K (AdjoinRoot f))).mul
        (hrootUnit.pow ((n : ℕ) - 1))
    have hmk : IsUnit (AdjoinRoot.mk f f.derivative) := by
      simpa only [AdjoinRoot.aeval_eq] using hDerivative
    let P : StandardEtalePair K :=
      { f := f
        monic_f := hf
        g := f.derivative
        cond := ⟨1, 0, 1, by
          simp only [mul_one, mul_zero, add_zero, pow_one]⟩ }
    have hP : IsUnit (AdjoinRoot.mk P.f P.g) := by
      change IsUnit (AdjoinRoot.mk f f.derivative)
      exact hmk
    let eUnit :
        AdjoinRoot P.f ≃ₐ[AdjoinRoot P.f]
          Localization.Away (AdjoinRoot.mk P.f P.g) :=
      IsLocalization.atUnit
        (AdjoinRoot P.f)
        (Localization.Away (AdjoinRoot.mk P.f P.g))
        (AdjoinRoot.mk P.f P.g) hP
    let e : P.Ring ≃ₐ[K] AdjoinRoot P.f :=
      P.equivAwayAdjoinRoot.trans (eUnit.symm.restrictScalars K)
    change Algebra.FormallyEtale K (AdjoinRoot P.f)
    exact Algebra.FormallyEtale.of_equiv e
  have hPresentation : Algebra.FinitePresentation K (KummerAlgebra K n a) := by
    change Algebra.FinitePresentation K
      (AdjoinRoot (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)))
    infer_instance
  exact ⟨hFinite, ⟨hFormal, hPresentation⟩⟩

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraProductDecomposition
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Product decomposition of a Kummer algebra

When the exponent is invertible, the possibly reducible algebra
`K[X] / (X ^ n - a)` is a finite product of finite separable simple field
extensions. This applies in particular when `a = 1`.
-/

namespace ClassFieldTheory

universe u

/-- A Kummer algebra with invertible exponent is a finite product of simple
finite separable field extensions. In each factor, the image of the canonical
root generates the field and has `n`-th power `a`. -/
theorem kummerAlgebra_exists_algEquiv_pi_simpleFields
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ)
    (hn : IsUnit ((n : ℕ) : K)) :
    ∃ (I : Type u) (_ : Finite I) (E : I → Type u)
      (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra K (E i))
      (e : KummerAlgebra K n a ≃ₐ[K] ∀ i, E i),
      ∀ i, Module.Finite K (E i) ∧ Algebra.IsSeparable K (E i) ∧
        ∃ β : E i,
          β = (e (AdjoinRoot.root
            (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)))) i ∧
          β ^ (n : ℕ) = algebraMap K (E i) (a : K) ∧
          IntermediateField.adjoin K {β} = ⊤ := by
  let : Algebra.Etale K (KummerAlgebra K n a) :=
    (kummerAlgebra_finiteEtale K n a hn).2
  obtain ⟨I, hI, E, hField, hAlgebra, e, hFactors⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K (KummerAlgebra K n a)).mp inferInstance
  let : Finite I := hI
  let (i : I) : Field (E i) := hField i
  let (i : I) : Algebra K (E i) := hAlgebra i
  refine ⟨I, hI, E, hField, hAlgebra, e, ?_⟩
  intro i
  have hFinite : Module.Finite K (E i) := (hFactors i).1
  have hSeparable : Algebra.IsSeparable K (E i) := (hFactors i).2
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  let A := KummerAlgebra K n a
  let φ : A →ₐ[K] E i := (Pi.evalAlgHom K E i).comp e.toAlgHom
  have hSurj : Function.Surjective φ :=
    (Function.surjective_eval i).comp e.surjective
  let β : E i := φ (AdjoinRoot.root p)
  have hPow : (AdjoinRoot.root p) ^ (n : ℕ) =
      algebraMap K A (a : K) := by
    change (AdjoinRoot.root
      (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K))) ^ (n : ℕ) =
        AdjoinRoot.of (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)) (a : K)
    rw [← sub_eq_zero, ← AdjoinRoot.eval₂_root, Polynomial.eval₂_sub,
      Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hβPow : β ^ (n : ℕ) = algebraMap K (E i) (a : K) := by
    calc
      β ^ (n : ℕ) = φ ((AdjoinRoot.root p) ^ (n : ℕ)) := by
        rw [map_pow]
      _ = φ (algebraMap K A (a : K)) := by rw [hPow]
      _ = algebraMap K (E i) (a : K) := φ.commutes (a : K)
  have hAlgGen : Algebra.adjoin K ({β} : Set (E i)) = ⊤ := by
    change Algebra.adjoin K ({φ (AdjoinRoot.root p)} : Set (E i)) = ⊤
    calc
      Algebra.adjoin K ({φ (AdjoinRoot.root p)} : Set (E i)) =
          (Algebra.adjoin K ({AdjoinRoot.root p} : Set A)).map φ :=
        (φ.map_adjoin_singleton (AdjoinRoot.root p)).symm
      _ = (⊤ : Subalgebra K A).map φ := by
        rw [AdjoinRoot.adjoinRoot_eq_top]
      _ = φ.range := Algebra.map_top φ
      _ = ⊤ := (AlgHom.range_eq_top φ).mpr hSurj
  exact ⟨hFinite, hSeparable, β, rfl, hβPow,
    IntermediateField.adjoin_eq_top_of_algebra K {β} hAlgGen⟩

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraUniformFieldFactors
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Uniform field factors of a Kummer algebra

If the base field contains the `n`-th roots of unity, every field factor of
`K[X] / (X ^ n - a)` is a splitting field of the same polynomial. Thus all
factors in the finite product decomposition are isomorphic over the base.
-/

noncomputable section

namespace ClassFieldTheory

open Polynomial

universe u

private theorem isSplittingField_of_root_generated
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (n : ℕ+) (a : Kˣ)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty)
    (β : L)
    (hpow : β ^ (n : ℕ) = algebraMap K L (a : K))
    (hgen : IntermediateField.adjoin K {β} = ⊤) :
    Polynomial.IsSplittingField K L
      (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)) := by
  apply isSplittingField_iff_intermediateField.mpr
  constructor
  · obtain ⟨ζ, hζ⟩ := hmu
    have hprimitive : IsPrimitiveRoot ζ (n : ℕ) :=
      (mem_primitiveRoots n.pos).mp hζ
    rw [Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (hprimitive.map_of_injective (algebraMap K L).injective) hpow
  · have hroot : β ∈
        (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)).rootSet L := by
      rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero n.pos (a : K)),
        aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, hpow, sub_self]
    apply top_unique
    rw [← hgen]
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact IntermediateField.subset_adjoin K _ hroot

/-- When `K` contains the `n`-th roots of unity, the root-generated field
factors of its Kummer algebra are pairwise isomorphic over `K`. -/
theorem kummerAlgebra_exists_algEquiv_pi_isomorphicFields
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ)
    (hn : IsUnit ((n : ℕ) : K))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    ∃ (I : Type u) (_ : Finite I) (E : I → Type u)
      (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra K (E i))
      (e : KummerAlgebra K n a ≃ₐ[K] ∀ i, E i),
      (∀ i, Module.Finite K (E i) ∧ Algebra.IsSeparable K (E i) ∧
        ∃ β : E i,
          β = (e (AdjoinRoot.root
            (Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)))) i ∧
          β ^ (n : ℕ) = algebraMap K (E i) (a : K) ∧
          IntermediateField.adjoin K {β} = ⊤) ∧
      ∀ i j, Nonempty (E i ≃ₐ[K] E j) := by
  obtain ⟨I, hI, E, hField, hAlgebra, e, hFactors⟩ :=
    kummerAlgebra_exists_algEquiv_pi_simpleFields K n a hn
  let : Finite I := hI
  let (i : I) : Field (E i) := hField i
  let (i : I) : Algebra K (E i) := hAlgebra i
  refine ⟨I, hI, E, hField, hAlgebra, e, hFactors, ?_⟩
  intro i j
  obtain ⟨_, _, βi, _, hPowi, hGeni⟩ := hFactors i
  obtain ⟨_, _, βj, _, hPowj, hGenj⟩ := hFactors j
  let p : Polynomial K := Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  have hSplitsi : Polynomial.IsSplittingField K (E i) p :=
    isSplittingField_of_root_generated K (E i) n a hmu βi hPowi hGeni
  have hSplitsj : Polynomial.IsSplittingField K (E j) p :=
    isSplittingField_of_root_generated K (E j) n a hmu βj hPowj hGenj
  let ei : E i ≃ₐ[K] p.SplittingField := by
    letI := hSplitsi
    exact Polynomial.IsSplittingField.algEquiv (E i) p
  let ej : E j ≃ₐ[K] p.SplittingField := by
    letI := hSplitsj
    exact Polynomial.IsSplittingField.algEquiv (E j) p
  exact ⟨ei.trans ej.symm⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraNormProduct
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Norm across the finite product of Kummer field factors

The algebra norm of a possibly reducible Kummer algebra is the product of
the norms of its finite separable field factors. The factors may have
different degrees; no factorwise norm-image assertion is made.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- For an invertible exponent, the canonical Kummer algebra has a finite
separable field-product decomposition whose algebra norm is the product of
the norms of its coordinates. -/
theorem kummerAlgebra_exists_normProductDecomposition
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ)
    (hn : IsUnit ((n : ℕ) : K)) :
    ∃ (I : Type u) (_ : Fintype I) (E : I → Type u)
      (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra K (E i))
      (e : KummerAlgebra K n a ≃ₐ[K] ∀ i, E i),
      (∀ i, Module.Finite K (E i) ∧ Algebra.IsSeparable K (E i)) ∧
      ∀ z : KummerAlgebra K n a,
        Algebra.norm K z = ∏ i, Algebra.norm K (e z i) := by
  classical
  obtain ⟨I, hI, E, hField, hAlgebra, e, hFactors⟩ :=
    kummerAlgebra_exists_algEquiv_pi_simpleFields K n a hn
  let : Finite I := hI
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Field (E i) := hField i
  let (i : I) : Algebra K (E i) := hAlgebra i
  let (i : I) : Module.Finite K (E i) := (hFactors i).1
  refine ⟨I, Fintype.ofFinite I, E, hField, hAlgebra, e, ?_, ?_⟩
  · intro i
    exact ⟨(hFactors i).1, (hFactors i).2.1⟩
  · intro z
    calc
      Algebra.norm K z = Algebra.norm K (e z) :=
        (Algebra.norm_eq_of_algEquiv e z).symm
      _ = ∏ i, Algebra.norm K (e z i) :=
        ValuationTheory.Completion.algebra_norm_pi_apply E (e z)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraFinrank
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Rank of a Kummer algebra

The rank of `K[X] / (X ^ n - a)` is `n` regardless of whether the polynomial
is irreducible. This is distinct from the index of its norm subgroup.
-/

namespace ClassFieldTheory

universe u

/-- The Kummer algebra has the polynomial's degree as its dimension. -/
theorem kummerAlgebra_finrank
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ) :
    Module.finrank K (KummerAlgebra K n a) = (n : ℕ) := by
  let p : Polynomial K :=
    Polynomial.X ^ (n : ℕ) - Polynomial.C (a : K)
  change Module.finrank K (Polynomial K ⧸ Ideal.span {p}) = (n : ℕ)
  rw [finrank_quotient_span_eq_natDegree]
  exact Polynomial.natDegree_X_pow_sub_C (n := (n : ℕ)) (a : K)

end ClassFieldTheory

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraUniformFactorDegree
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Degree and number of uniform Kummer factors

When the `n`-th roots of unity lie in the base field, every field factor of
the Kummer algebra has the same positive degree `d`. The total rank `n` is
the number of factors times `d`.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- The uniform finite separable factors have common positive degree `d`,
and their number is `n / d`. This includes degree-one and reducible cases. -/
theorem kummerAlgebra_exists_uniformFactorDegree
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ)
    (hn : IsUnit ((n : ℕ) : K))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    ∃ (I : Type u) (_ : Finite I) (E : I → Type u)
      (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra K (E i))
      (_ : KummerAlgebra K n a ≃ₐ[K] ∀ i, E i) (d : ℕ),
      0 < d ∧
      (∀ i, Module.Finite K (E i) ∧ Algebra.IsSeparable K (E i) ∧
        Module.finrank K (E i) = d) ∧
      (∀ i j, Nonempty (E i ≃ₐ[K] E j)) ∧
      Nat.card I * d = (n : ℕ) ∧ Nat.card I = (n : ℕ) / d := by
  classical
  obtain ⟨I, hI, E, hField, hAlgebra, e, hFactors, hIso⟩ :=
    kummerAlgebra_exists_algEquiv_pi_isomorphicFields K n a hn hmu
  let : Finite I := hI
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Field (E i) := hField i
  let (i : I) : Algebra K (E i) := hAlgebra i
  let (i : I) : Module.Finite K (E i) := (hFactors i).1
  let : Module.Finite K (KummerAlgebra K n a) :=
    (kummerAlgebra_finiteEtale K n a hn).1
  have hSum : (∑ i : I, Module.finrank K (E i)) = (n : ℕ) := by
    calc
      _ = Module.finrank K (∀ i, E i) := (Module.finrank_pi_fintype K).symm
      _ = Module.finrank K (KummerAlgebra K n a) :=
        e.toLinearEquiv.finrank_eq.symm
      _ = (n : ℕ) := kummerAlgebra_finrank K n a
  have hSumNe : (∑ i : I, Module.finrank K (E i)) ≠ 0 := by
    rw [hSum]
    exact n.pos.ne'
  obtain ⟨i₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumNe
  let d : ℕ := Module.finrank K (E i₀)
  have hDPos : 0 < d := Module.finrank_pos (R := K) (M := E i₀)
  have hCommon (i : I) : Module.finrank K (E i) = d := by
    obtain ⟨f⟩ := hIso i i₀
    exact f.toLinearEquiv.finrank_eq
  have hMul : Nat.card I * d = (n : ℕ) := by
    calc
      Nat.card I * d = ∑ _i : I, d := by
        simp only [Nat.card_eq_fintype_card, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
      _ = ∑ i : I, Module.finrank K (E i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (hCommon i).symm
      _ = (n : ℕ) := hSum
  have hCard : Nat.card I = (n : ℕ) / d := by
    calc
      Nat.card I = (d * Nat.card I) / d :=
        (Nat.mul_div_cancel_left (Nat.card I) hDPos).symm
      _ = (n : ℕ) / d := by rw [mul_comm d (Nat.card I), hMul]
  refine ⟨I, hI, E, hField, hAlgebra, e, d, hDPos, ?_, hIso, hMul, hCard⟩
  intro i
  exact ⟨(hFactors i).1, (hFactors i).2.1, hCommon i⟩

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraCopiesOfSimpleFactor
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Exact number of copies of one Kummer field factor

When the `n`-th roots of unity lie in the base field, the finite field
factors of the Kummer algebra are all isomorphic. We choose one factor and
reindex the product by `Fin (n / d)`, where `d` is that factor's degree.
-/

noncomputable section

namespace ClassFieldTheory

universe u

/-- A Kummer algebra of exponent `n` is a product of exactly `n / d` copies
of one finite separable field factor of degree `d`. The norm is the product
of the coordinate field norms under this algebra equivalence. -/
theorem kummerAlgebra_exists_pi_copies_simpleFactor
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ)
    (hn : IsUnit ((n : ℕ) : K))
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F)
      (_ : Module.Finite K F) (_ : Algebra.IsSeparable K F) (d : ℕ),
      0 < d ∧ Module.finrank K F = d ∧
      ((n : ℕ) / d) * d = (n : ℕ) ∧
      ∃ e : KummerAlgebra K n a ≃ₐ[K] (Fin ((n : ℕ) / d) → F),
        ∀ z : KummerAlgebra K n a,
          Algebra.norm K z = ∏ j : Fin ((n : ℕ) / d), Algebra.norm K (e z j) := by
  classical
  obtain ⟨I, hI, E, hField, hAlgebra, e, d, hDPos, hFactors, hIso,
      hMul, hCard⟩ :=
    kummerAlgebra_exists_uniformFactorDegree K n a hn hmu
  let : Finite I := hI
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Field (E i) := hField i
  let (i : I) : Algebra K (E i) := hAlgebra i
  have hCardNe : Nat.card I ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hMul
    exact n.pos.ne' hMul.symm
  have hFCardPos : 0 < Fintype.card I := by
    simpa only [Nat.card_eq_fintype_card, Nat.cast_id] using
      (Nat.pos_of_ne_zero hCardNe)
  let i₀ : I := Classical.choice (Fintype.card_pos_iff.mp hFCardPos)
  let F := E i₀
  let : Module.Finite K F := (hFactors i₀).1
  have hFCard : Fintype.card I = (n : ℕ) / d := by
    simpa only [Nat.card_eq_fintype_card, Nat.cast_id] using hCard
  let σ : I ≃ Fin ((n : ℕ) / d) := Fintype.equivFinOfCardEq hFCard
  let f (i : I) : E i ≃ₐ[K] F := Classical.choice (hIso i i₀)
  let eFactors : (∀ i : I, E i) ≃ₐ[K] (I → F) :=
    AlgEquiv.piCongrRight f
  let eIndex : (I → F) ≃ₐ[K] (Fin ((n : ℕ) / d) → F) :=
    AlgEquiv.piCongrLeft' K (fun _ : I => F) σ
  let eTotal : KummerAlgebra K n a ≃ₐ[K] (Fin ((n : ℕ) / d) → F) :=
    (e.trans eFactors).trans eIndex
  have hCount : ((n : ℕ) / d) * d = (n : ℕ) := by
    rw [← hCard]
    exact hMul
  refine ⟨F, hField i₀, hAlgebra i₀, (hFactors i₀).1,
    (hFactors i₀).2.1, d, hDPos, (hFactors i₀).2.2, hCount, eTotal, ?_⟩
  intro z
  calc
    Algebra.norm K z = Algebra.norm K (eTotal z) :=
      (Algebra.norm_eq_of_algEquiv eTotal z).symm
    _ = ∏ j : Fin ((n : ℕ) / d), Algebra.norm K (eTotal z j) :=
      ValuationTheory.Completion.algebra_norm_pi_apply
        (fun _ : Fin ((n : ℕ) / d) => F) (eTotal z)

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.HilbertPairingNormResidueCriterion
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The norm-residue criterion
-/

namespace ClassFieldTheory.HilbertPairing

universe u

/-- The symbol of `a` and `b` is one exactly when `b` is a norm from the
Kummer algebra of `a`. -/
def SatisfiesNormResidueCriterion
    {K : Type u} [Field K] {n : ℕ+}
    (B : HilbertPairing K n) : Prop :=
  ∀ a b : Kˣ, B.symbol a b = 1 ↔ IsKummerNorm K n a b

end ClassFieldTheory.HilbertPairing

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.HilbertPairingLaws
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Algebraic laws for Hilbert pairings
-/

namespace ClassFieldTheory.HilbertPairing

universe u

/-- The Steinberg relation for a pairing on power classes. -/
def IsSteinberg
    {K : Type u} [Field K] {n : ℕ+}
    (B : HilbertPairing K n) : Prop :=
  ∀ (a : Kˣ) (ha : 1 - (a : K) ≠ 0),
    B.symbol a (Units.mk0 (1 - (a : K)) ha) = 1

/-- Skew-symmetry of a pairing on power classes. -/
def IsSkewSymmetric
    {K : Type u} [Field K] {n : ℕ+}
    (B : HilbertPairing K n) : Prop :=
  ∀ a b : PowerClassGroup K n, B a b = (B b a)⁻¹

/-- Nondegeneracy in both variables of a pairing on power classes. -/
def IsNondegenerate
    {K : Type u} [Field K] {n : ℕ+}
    (B : HilbertPairing K n) : Prop :=
  (∀ a : PowerClassGroup K n,
      (∀ b : PowerClassGroup K n, B a b = 1) → a = 1) ∧
    (∀ b : PowerClassGroup K n,
      (∀ a : PowerClassGroup K n, B a b = 1) → b = 1)

end ClassFieldTheory.HilbertPairing

end

-- Begin source: ClassFieldTheory.Definitions.HilbertSymbols.IsLocalHilbertPairing
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Local Hilbert pairings
-/

namespace ClassFieldTheory.HilbertPairing

universe u

/-- The algebraic laws and Kummer norm-residue criterion required of a local
Hilbert pairing.  These properties do not fix the value normalization of the
symbol; that requires a comparison with a normalized Artin map. -/
def IsLocalHilbertPairing
    {K : Type u} [Field K] {n : ℕ+}
    (B : HilbertPairing K n) : Prop :=
  B.IsSteinberg ∧ B.IsSkewSymmetric ∧ B.IsNondegenerate ∧
    B.SatisfiesNormResidueCriterion

end ClassFieldTheory.HilbertPairing

end
