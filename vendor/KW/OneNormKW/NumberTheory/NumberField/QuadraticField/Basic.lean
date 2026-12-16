-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.QuadraticAlgebra

/-! Quadratic-field prerequisites for the cyclic quartic Kronecker–Weber proof. -/

public section

open NumberField

open scoped QuadraticAlgebra

namespace NumberField.QuadraticField

/-- If the ring of integers of `K` is `QuadraticAlgebra ℤ a b`, then the discriminant
of `K` is the discriminant of that quadratic algebra. -/
theorem discr_eq_quadraticAlgebra_discr {K : Type*} [Field K] [NumberField K] {a b : ℤ}
    (f : 𝓞 K ≃+* QuadraticAlgebra ℤ a b) :
    discr K = QuadraticAlgebra.discr a b := by
  rw [← discr_eq_discr K ((QuadraticAlgebra.basis a b).map f.toIntAlgEquiv.symm),
    Module.Basis.coe_map, RingEquiv.symm_toIntAlgEquiv, AlgEquiv.coe_toLinearEquiv,
    ← Algebra.discr_eq_discr_of_algEquiv, ← Algebra.discr_quadraticAlgebra]

variable (K : Type*) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

local instance integers_quadratic : Algebra.IsQuadraticExtension ℤ (𝓞 K) where
  finrank_eq_two' :=
    (RingOfIntegers.rank K).trans (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)

/-- The discriminant of a quadratic field is a fundamental discriminant. -/
theorem isFundamentalDiscr_discr : Int.IsFundamentalDiscr (discr K) := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv]
  exact QuadraticAlgebra.Int.isIntegrallyClosed_iff.mp <| IsIntegrallyClosed.of_equiv f.toRingEquiv

/-- The ring of integers of a quadratic field `K` is the quadratic algebra of discriminant
`discr K`, see `QuadraticAlgebra.algEquivEdivEmod`.
Writing `d = discr K`, it is `ℤ[√d / 2]` if `d ≡ 0 mod 4` and `ℤ[(1 + √d) / 2]` if
`d ≡ 1 mod 4`. -/
theorem nonempty_algEquiv_quadraticAlgebra_int :
    Nonempty (𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)) := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv]
  exact ⟨f.trans (QuadraticAlgebra.algEquivEdivEmod a b)⟩

/-- The discriminant of a quadratic field is not a square. -/
theorem not_isSquare_discr : ¬ IsSquare (discr K) := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv]
  exact QuadraticAlgebra.Int.isDomain_iff.mp (f.symm.toMulEquiv.isDomain _)

variable (F : Type*) [Field F] [NumberField F] [Algebra.IsQuadraticExtension ℚ F]

/-- The discriminant is a complete invariant of quadratic fields. -/
theorem nonempty_algEquiv_iff_discr_eq :
    Nonempty (K ≃ₐ[ℚ] F) ↔ discr K = discr F := by
  refine ⟨fun ⟨e⟩ ↦ discr_eq_discr_of_algEquiv K e, fun h ↦ ?_⟩
  obtain ⟨e₁⟩ := h ▸ nonempty_algEquiv_quadraticAlgebra_int K
  obtain ⟨e₂⟩ := nonempty_algEquiv_quadraticAlgebra_int F
  exact ⟨(IsFractionRing.ringEquivOfRingEquiv (L := F)
    (e₁.trans e₂.symm).toRingEquiv).toRatAlgEquiv⟩

/-- The discriminant of a totally real quadratic field is positive. -/
theorem discr_pos [IsTotallyReal K] : 0 < discr K := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  let x := f.symm (QuadraticAlgebra.omega : QuadraticAlgebra ℤ a b)
  have relation : x^2 = (a : 𝓞 K) + (b : 𝓞 K)*x := by
    apply f.injective
    simp [x, QuadraticAlgebra.omega_pow_two_eq_add, mul_comm]
  let g : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have gr : ComplexEmbedding.IsReal g :=
    IsTotallyReal.complexEmbedding_isReal g
  let y := g (algebraMap (𝓞 K) K x)
  have hy : y^2 = (a : ℂ) + (b : ℂ)*y := by
    simpa [y] using congrArg (g.comp (algebraMap (𝓞 K) K)) relation
  have yreal : y.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp gr) _
  have ycast : ((y.re : ℝ) : ℂ) = y := by
    apply Complex.ext <;> simp [yreal]
  rw [← ycast] at hy
  have hyR : y.re^2 = (a : ℝ) + (b : ℝ)*y.re := by exact_mod_cast hy
  have discNonneg : 0 ≤ discr K := by
    rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv, QuadraticAlgebra.discr_def]
    exact_mod_cast (show (0 : ℝ) ≤ (b : ℝ)^2 + 4*a from
      by nlinarith only [hyR, sq_nonneg (2*y.re - b)])
  exact lt_of_le_of_ne discNonneg (discr_ne_zero K).symm

end NumberField.QuadraticField

#print axioms NumberField.QuadraticField.isFundamentalDiscr_discr
#print axioms NumberField.QuadraticField.not_isSquare_discr
#print axioms NumberField.QuadraticField.nonempty_algEquiv_iff_discr_eq
#print axioms NumberField.QuadraticField.discr_pos
