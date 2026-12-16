module

public import NativeSampledPolynomial
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-! Astra 6.2. The scaled monic polynomial and its concrete number field. -/
noncomputable section
namespace NativeAdjoinedField

open Polynomial
open scoped NumberField

abbrev scaled (f : ℤ[X]) := f.integralNormalization

theorem scaling (f : ℤ[X]) (hf : f ≠ 0) :
    f.scaleRoots f.leadingCoeff = C f.leadingCoeff * scaled f := by
  ext i
  rw [coeff_scaleRoots, coeff_C_mul]
  by_cases h : i = f.natDegree
  · subst i
    simp only [tsub_self, pow_zero, mul_one, integralNormalization_coeff_natDegree hf]
    rfl
  rw [integralNormalization_coeff_ne_natDegree h]
  by_cases smaller : i < f.natDegree
  · rw [show f.natDegree-i = (f.natDegree-1-i)+1 by omega, pow_succ]
    ring
  · have hi := coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by omega)
    rw [hi, zero_mul, zero_mul, mul_zero]

theorem sameDegree (f : ℤ[X]) : (scaled f).natDegree = f.natDegree := by
  simp only [natDegree, degree, support_integralNormalization]

structure Input where
  f : ℤ[X]
  base : ℤ[X]
  G : ℤ[X]
  c : ℤ[X]
  odd : (f.leadingCoeff : ZMod 2) = 1
  binary : Irreducible (BinaryFieldTargets.bin base)
  perturb : f = base + 2 * G * c

namespace Input

variable (P : Input)

theorem nonzero : P.f ≠ 0 := by
  intro h
  have e := P.odd
  rw [h, leadingCoeff_zero, Int.cast_zero] at e
  exact zero_ne_one e

abbrev A := P.f.leadingCoeff
abbrev g := scaled P.f

theorem monic : P.g.Monic := monic_integralNormalization P.nonzero

theorem scale : P.f.scaleRoots P.A = C P.A * P.g := scaling _ P.nonzero

theorem binaryScaled : BinaryFieldTargets.bin P.g = BinaryFieldTargets.bin P.base :=
  BinaryFieldTargets.fieldReduction _ _ _ _ _ _ P.perturb rfl P.odd P.scale

theorem irreducibleInt : Irreducible P.g := by
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) P.g P.monic ?_
  change Irreducible (BinaryFieldTargets.bin P.g)
  rw [P.binaryScaled]
  exact P.binary

abbrev gQ := P.g.map (Int.castRingHom ℚ)

theorem irreducibleRat : Irreducible P.gQ :=
  P.monic.irreducible_iff_irreducible_map_fraction_map.mp P.irreducibleInt

instance irreducibleFact : Fact (Irreducible P.gQ) := ⟨P.irreducibleRat⟩

abbrev K := AdjoinRoot P.gQ

instance fieldK : Field P.K := inferInstanceAs (Field (AdjoinRoot P.gQ))
instance numberFieldK : NumberField P.K := inferInstanceAs (NumberField (AdjoinRoot P.gQ))

theorem root : aeval (AdjoinRoot.root P.gQ) P.g = 0 := by
  rw [← aeval_map_algebraMap ℚ]
  change aeval (AdjoinRoot.root P.gQ) P.gQ = 0
  exact (AdjoinRoot.aeval_eq (f:=P.gQ) P.gQ).trans AdjoinRoot.mk_self

def beta : 𝓞 P.K := ⟨AdjoinRoot.root P.gQ, ⟨P.g, P.monic, P.root⟩⟩

theorem generator : Algebra.adjoin ℚ {algebraMap (𝓞 P.K) P.K P.beta} = ⊤ :=
  AdjoinRoot.adjoinRoot_eq_top

theorem minpoly_beta : minpoly ℤ P.beta = P.g := by
  have atBeta : aeval P.beta P.g = 0 := by
    apply IsFractionRing.injective (𝓞 P.K) P.K
    rw [map_zero, ← aeval_algebraMap_apply]
    exact P.root
  let ⟨_, divided⟩ := minpoly.isIntegrallyClosed_dvd P.beta.isIntegral atBeta
  exact (eq_of_monic_of_associated P.monic (minpoly.monic P.beta.isIntegral)
    (mul_one (minpoly ℤ P.beta) ▸ divided.symm ▸ Associated.mul_left _
      (associated_one_iff_isUnit.2
        ((P.irreducibleInt.isUnit_or_isUnit divided).resolve_left (minpoly.not_isUnit ℤ P.beta))))).symm

end Input
end NativeAdjoinedField
