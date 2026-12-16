-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0101
public import DZ436.P0122
public import DZ436.P0130
public import DZ436.P0134
public import DZ436.P0096
public import DZ436.P0187
public import DZ436.P0106
public import DZ436.P0135
public import DZ436.P0200
public import DZ436.P0186
public import DZ436.P0090
public import DZ436.P0171
public import DZ436.P0195
public import DZ436.P0152
public import DZ436.P0204
public import DZ436.P0129
public import DZ436.P0188

@[expose] public section

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.UnramifiedPrimeArtin
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Prime Artin elements at unramified finite places

For a finite abelian extension of number fields, the global Artin image
of the normalized one-place prime idèle is the chosen local Artin image
of an element of normalized order one.

At a chosen unramified finite place, integral units lie in the local norm
group.  Consequently the local Artin symbol depends only on normalized
order, the prime Artin element generates the full decomposition group,
and its order is the local degree.  This gives the genuine
decomposition law: the prime Artin element is trivial exactly when the
place splits completely.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The actual global Artin element of the normalized one-place prime
idèle at a finite place. -/
def finitePlacePrimeArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    L ≃ₐ[K] L :=
  Reciprocity.globalArtinMonoidHom
    (K := K) (L := L) (finitePrimeIdele v)

/-- The global prime Artin element is the chosen local Artin image of
the normalized order-one local element. -/
@[simp]
theorem finitePlacePrimeArtin_eq_chosenFinitePlaceArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    finitePlacePrimeArtin (K := K) (L := L) v =
      Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) := by
  rw [finitePlacePrimeArtin, finitePrimeIdele,
    Reciprocity.globalArtinMonoidHom_finitePlaceIdele]

/-- At a chosen unramified finite place, two local elements of equal
normalized order have the same local Artin symbol. -/
theorem
    chosenFinitePlaceArtin_eq_of_localOrder_eq_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v)
    {x y : (v.adicCompletion K)ˣ}
    (hxy :
      FiniteIdeleGroup.localOrder v x =
        FiniteIdeleGroup.localOrder v y) :
    Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x =
      Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v y := by
  have hunit :
      x * y⁻¹ ∈
        (v.adicCompletionIntegers K).units := by
    apply
      (FiniteIdeleGroup.localOrder_eq_zero_iff
        v (x * y⁻¹)).1
    rw [map_mul, map_inv, hxy]
    simp
  have hker :
      x * y⁻¹ ∈
        (Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v).ker := by
    rw [
      Reciprocity.chosenFinitePlaceArtinMonoidHom_ker
        (K := K) (L := L) v]
    exact
      _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
        (K := K) (L := L) v hunram hunit
  exact
    mul_inv_eq_one.mp
      (by
        simpa only [map_mul, map_inv] using
          MonoidHom.mem_ker.mp hker)

/-- At a chosen unramified finite place, every local Artin symbol is a
power of the normalized prime Artin element, with exponent its
normalized local order. -/
theorem
    chosenFinitePlaceArtin_eq_primeArtin_zpow_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v)
    (x : (v.adicCompletion K)ˣ) :
    Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x =
      finitePlacePrimeArtin (K := K) (L := L) v ^
        (FiniteIdeleGroup.localOrder v x).toAdd := by
  rw [finitePlacePrimeArtin_eq_chosenFinitePlaceArtin]
  let n := (FiniteIdeleGroup.localOrder v x).toAdd
  calc
    Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v x =
        Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v
          ((FiniteIdeleGroup.chosenLocalOrderSection v 1) ^ n) := by
      apply
        chosenFinitePlaceArtin_eq_of_localOrder_eq_of_chosenUnramified
          (K := K) (L := L) v hunram
      apply Multiplicative.ext
      rw [map_zpow, Int.toAdd_zpow,
        FiniteIdeleGroup.localOrder_chosenLocalOrderSection]
      simp only [n, one_mul]
    _ =
        Reciprocity.chosenFinitePlaceArtinMonoidHom
            (K := K) (L := L) v
            (FiniteIdeleGroup.chosenLocalOrderSection v 1) ^ n := by
      exact map_zpow
        (Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v)
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) n

/-- At a chosen unramified finite place, the prime Artin element
generates the actual decomposition group. -/
theorem
    finitePlaceDecompositionGroup_eq_zpowers_finitePlacePrimeArtin_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    _root_.finitePlaceDecompositionGroup
        (K := K) (L := L) v =
      Subgroup.zpowers
        (finitePlacePrimeArtin
          (K := K) (L := L) v) := by
  rw [
    ← Reciprocity.chosenFinitePlaceArtinMonoidHom_range
      (K := K) (L := L) v]
  apply le_antisymm
  · rintro σ ⟨x, rfl⟩
    rw [
      chosenFinitePlaceArtin_eq_primeArtin_zpow_of_chosenUnramified
        (K := K) (L := L) v hunram x]
    exact
      Subgroup.zpow_mem_zpowers
        (finitePlacePrimeArtin
          (K := K) (L := L) v)
        (FiniteIdeleGroup.localOrder v x).toAdd
  · intro σ hσ
    obtain ⟨n, rfl⟩ :=
      (Subgroup.mem_zpowers_iff.mp hσ)
    refine
      ⟨(FiniteIdeleGroup.chosenLocalOrderSection v 1) ^ n, ?_⟩
    rw [map_zpow,
      ← finitePlacePrimeArtin_eq_chosenFinitePlaceArtin
        (K := K) (L := L) v]

/-- At a chosen unramified finite place, the order of the actual prime
Artin element is the local extension degree. -/
theorem
    orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (finitePlacePrimeArtin
          (K := K) (L := L) v) =
      _root_.finitePlaceLocalDegree
        (K := K) (L := L) v := by
  calc
    orderOf
        (finitePlacePrimeArtin
          (K := K) (L := L) v) =
        Nat.card
          (Subgroup.zpowers
            (finitePlacePrimeArtin
              (K := K) (L := L) v)) :=
      (Nat.card_zpowers
        (finitePlacePrimeArtin
          (K := K) (L := L) v)).symm
    _ =
        Nat.card
          (_root_.finitePlaceDecompositionGroup
            (K := K) (L := L) v) := by
      rw [
        finitePlaceDecompositionGroup_eq_zpowers_finitePlacePrimeArtin_of_chosenUnramified
          (K := K) (L := L) v hunram]
    _ =
        _root_.finitePlaceLocalDegree
          (K := K) (L := L) v :=
      _root_.finitePlaceDecompositionGroup_card_eq_localDegree
        (K := K) (L := L) v

/-- At a chosen unramified finite place, the actual prime Artin element
is trivial exactly when the place splits completely. -/
theorem
    finitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    finitePlacePrimeArtin
          (K := K) (L := L) v =
        1 ↔
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  rw [
    _root_.finitePlaceSplitsCompletely_iff_localDegree_eq_one,
    ←
      orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
        (K := K) (L := L) v hunram]
  exact orderOf_eq_one_iff.symm

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.ArithmeticUnramifiedPrimeArtin
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Arithmetic Frobenius at an unramified finite place

The pre-existing local class-formation coordinate has geometric
Frobenius normalization.  This file supplies the canonical prime Artin
element used in the ideal-theoretic formulation: the ordinary normalized
prime idèle maps to arithmetic Frobenius.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The arithmetic global Artin element of the ordinary normalized
one-place prime idèle. -/
noncomputable def arithmeticFinitePlacePrimeArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    L ≃ₐ[K] L :=
  Reciprocity.arithmeticGlobalArtinMonoidHom K L
    (finitePrimeIdele v)

/-- The arithmetic prime Artin element is the arithmetic chosen local
Artin value of the normalized order-one element. -/
@[simp]
theorem arithmeticFinitePlacePrimeArtin_eq_arithmeticChosenFinitePlaceArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    arithmeticFinitePlacePrimeArtin (K := K) (L := L) v =
      Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
        K L v (FiniteIdeleGroup.chosenLocalOrderSection v 1) := by
  rw [arithmeticFinitePlacePrimeArtin, finitePrimeIdele,
    Reciprocity.arithmeticGlobalArtinMonoidHom_finitePlaceIdele]

/-- Arithmetic and geometric prime Artin elements are inverse
automorphisms. -/
@[simp]
theorem arithmeticFinitePlacePrimeArtin_eq_inv
    (v : HeightOneSpectrum (𝓞 K)) :
    arithmeticFinitePlacePrimeArtin (K := K) (L := L) v =
      (finitePlacePrimeArtin (K := K) (L := L) v)⁻¹ := by
  rw [arithmeticFinitePlacePrimeArtin,
    Reciprocity.arithmeticGlobalArtinMonoidHom_apply,
    finitePlacePrimeArtin]

/-- The arithmetic Frobenius of the actual chosen completed extension,
transported through its decomposition group into the global Galois group.
The unramifiedness hypothesis concerns this chosen extension, not an
unrelated abstract local field. -/
noncomputable def chosenFinitePlaceArithmeticFrobenius
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    L ≃ₐ[K] L := by
  let w := chosenFinitePlaceExtension (L := L) v
  exact Reciprocity.finitePlaceLocalToGlobalMonoidHom
    (K := K) (L := L) v w
    (Reciprocity.chosenFinitePlaceLocalArithmeticFrobenius
      (K := K) (L := L) v hunram)

/-- At an unramified chosen finite place, the arithmetic prime Artin
element really is the global decomposition-group transport of local
arithmetic Frobenius. The local input has valuation `-1` in the
construction's convention, and arithmetic global reciprocity inverts
that geometric local Artin value. -/
theorem arithmeticFinitePlacePrimeArtin_eq_chosenFinitePlaceArithmeticFrobenius
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    arithmeticFinitePlacePrimeArtin (K := K) (L := L) v =
      chosenFinitePlaceArithmeticFrobenius
        (K := K) (L := L) v hunram := by
  let w := chosenFinitePlaceExtension (L := L) v
  let x : (v.adicCompletion K)ˣ :=
    FiniteIdeleGroup.chosenLocalOrderSection v 1
  have hgeometric :
      Reciprocity.chosenFinitePlaceArtinMonoidHom
          (K := K) (L := L) v x =
        (chosenFinitePlaceArithmeticFrobenius
          (K := K) (L := L) v hunram)⁻¹ := by
    change Reciprocity.finitePlaceArtinMonoidHomOfExtension
        (K := K) (L := L) v w x = _
    rw [Reciprocity.finitePlaceArtinMonoidHomOfExtension_factor]
    change Reciprocity.finitePlaceLocalToGlobalMonoidHom
        (K := K) (L := L) v w
        (Reciprocity.finitePlaceLocalArtinMonoidHom
          (K := K) (L := L) v w x) = _
    rw [Reciprocity.chosenFinitePlaceLocalArtin_eq_arithmeticFrobenius_inv_of_unramified
      (K := K) (L := L) v hunram, map_inv]
    rfl
  rw [arithmeticFinitePlacePrimeArtin_eq_arithmeticChosenFinitePlaceArtin,
    Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom_apply]
  rw [hgeometric, inv_inv]

/-- At an unramified chosen place, the arithmetic prime Artin element
has order equal to the local extension degree. -/
theorem
    orderOf_arithmeticFinitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v) =
      _root_.finitePlaceLocalDegree
        (K := K) (L := L) v := by
  rw [arithmeticFinitePlacePrimeArtin_eq_inv,
    orderOf_inv]
  exact
    orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
      (K := K) (L := L) v hunram

/-- An unramified finite place splits completely exactly when its
arithmetic Frobenius is trivial. -/
theorem
    arithmeticFinitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    arithmeticFinitePlacePrimeArtin
          (K := K) (L := L) v =
        1 ↔
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  rw [arithmeticFinitePlacePrimeArtin_eq_inv, inv_eq_one]
  exact
    finitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
      (K := K) (L := L) v hunram

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.IdealDecompositionLaw
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The ideal-theoretic unramified decomposition law

This file identifies the ideal Artin symbol of a prime with the genuine
global and local Frobenius automorphism.  For an unramified prime it then
combines this identification with the Dedekind-domain fundamental identity
to give the complete decomposition law:

* the order of the prime class modulo the defining ideal group;
* the order of the actual Frobenius automorphism;
* the common inertia degree of the primes above it; and
* the number of primes above it

are related by the global ideal decomposition law.
-/

open scoped NumberField Classical BigOperators

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField IsDedekindDomain
open HilbertRamification

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

attribute [local instance] idealArtinKernelNormal

/-- The actual idèlic and ideal-theoretic Artin maps form the
commutative square of the ideal formulation of global reciprocity.

For every idèle prime to the defining modulus, applying the ideal
Artin map to its fractional ideal gives its genuine global Artin
automorphism. -/
theorem idealArtinGaloisMap_primeToIdealMap_eq_globalArtin
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    idealArtinGaloisMap (K := K) (L := L) m hm
        (RayClass.primeToIdealMap m a) =
      Reciprocity.globalArtinMonoidHom
        (K := K) (L := L) (a : IdeleGroup K) := by
  rw [idealArtinGaloisMap_apply]
  rw [GlobalClassFields.idealArtinMap_primeToIdealMap]
  change
    Reciprocity.globalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K)) =
      Reciprocity.globalArtinMonoidHom
        (K := K) (L := L) (a : IdeleGroup K)
  exact
    DFunLike.congr_fun
      (Reciprocity.globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
          (K := K) (L := L))
      (a : IdeleGroup K)

/-- The Galois-valued ideal Artin map sends a prime ideal outside a
defining modulus to the actual global prime Artin element.  The latter
is, by finite-place local-global compatibility, the genuine chosen
local Frobenius value of a normalized order-one element. -/
theorem idealArtinGaloisMap_primeIdeal_eq_finitePlacePrimeArtin
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    idealArtinGaloisMap (K := K) (L := L) m hm
        (RayClass.primeToModulusIdeal m v hv) =
      GlobalClassFields.finitePlacePrimeArtin
        (K := K) (L := L) v := by
  rw [← GlobalClassFields.primeToIdealMap_finitePrimeIdele m v hv]
  exact
    idealArtinGaloisMap_primeToIdealMap_eq_globalArtin
      (K := K) (L := L) m hm
      ⟨IdeleGroup.finitePrimeIdele v,
        GlobalClassFields.finitePrimeIdele_mem_idelePrimeToModulusSubgroup
            m v hv⟩

/-- Direct local form of the prime-ideal Artin identification: the
ideal Artin symbol is the chosen finite-place Artin value of the
normalized order-one local element. -/
theorem idealArtinGaloisMap_primeIdeal_eq_chosenFinitePlaceArtin
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    idealArtinGaloisMap (K := K) (L := L) m hm
        (RayClass.primeToModulusIdeal m v hv) =
      Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) := by
  rw [
    idealArtinGaloisMap_primeIdeal_eq_finitePlacePrimeArtin,
    GlobalClassFields.finitePlacePrimeArtin_eq_chosenFinitePlaceArtin]

/-- The actual ideal class-field equivalence sends the class of a prime
ideal to the genuine finite-place Frobenius automorphism. -/
theorem idealClassQuotientEquivGaloisGroup_primeIdeal
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    idealClassQuotientEquivGaloisGroup
        (K := K) (L := L) m hm
        (QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm)
          (RayClass.primeToModulusIdeal m v hv)) =
      GlobalClassFields.finitePlacePrimeArtin
        (K := K) (L := L) v := by
  rw [
    idealClassQuotientEquivGaloisGroup_mk,
    idealArtinGaloisMap_primeIdeal_eq_finitePlacePrimeArtin]

/-- Completed unramifiedness at the chosen place gives ramification
index one in the integral Dedekind extension. -/
theorem ramificationIndex_eq_one_of_chosenFinitePlaceUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    Ideal.ramificationIdxIn v.asIdeal (𝓞 L) = 1 := by
  let w :=
    _root_.chosenFinitePlaceExtension (L := L) v
  let W :=
    _root_.finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup
        (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let : W.asIdeal.LiesOver v.asIdeal :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  have hUnramifiedAt :
      Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal :=
    _root_.isUnramifiedAt_of_chosenFinitePlaceIsUnramified
      (K := K) (L := L) v hunram
  let : Algebra.IsUnramifiedAt (𝓞 K) W.asIdeal :=
    hUnramifiedAt
  rw [
    Ideal.ramificationIdxIn_eq_ramificationIdx
      v.asIdeal W.asIdeal (L ≃ₐ[K] L)]
  exact Ideal.ramificationIdx_eq_one W.asIdeal (𝓞 K)

/-- At an unramified finite place, the chosen completion degree equals
the common ideal-theoretic inertia degree of the primes above it. -/
theorem finitePlaceLocalDegree_eq_inertiaDegree_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    _root_.finitePlaceLocalDegree
        (K := K) (L := L) v =
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  let w :=
    _root_.chosenFinitePlaceExtension (L := L) v
  let W :=
    _root_.finitePlaceExtensionCentre
      (K := K) (L := L) v w
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup
        (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let : W.asIdeal.LiesOver v.asIdeal :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  let := _root_.finitePlaceMulAction K L
  have hGroup :
      _root_.finitePlaceDecompositionGroup
          (K := K) (L := L) v =
        MulAction.stabilizer (L ≃ₐ[K] L) W := by
    unfold _root_.finitePlaceDecompositionGroup
    exact
      _root_.absoluteValueDecompositionGroup_eq_finitePlaceStabilizer
        (K := K) (L := L) v w
  have hUnder :
      W.asIdeal.under (𝓞 K) = v.asIdeal := by
    have hBelow :=
      _root_.finitePlaceBelow_finitePlaceExtensionCentre
        (K := K) (L := L) v w
    have h :=
      congrArg HeightOneSpectrum.asIdeal hBelow
    simpa only [_root_.finitePlaceBelow_asIdeal] using h
  have hRamification :
      Ideal.ramificationIdxIn v.asIdeal (𝓞 L) = 1 :=
    ramificationIndex_eq_one_of_chosenFinitePlaceUnramified
      (K := K) (L := L) v hunram
  calc
    _root_.finitePlaceLocalDegree
        (K := K) (L := L) v =
        Nat.card
          (_root_.finitePlaceDecompositionGroup
            (K := K) (L := L) v) :=
      (_root_.finitePlaceDecompositionGroup_card_eq_localDegree
        (K := K) (L := L) v).symm
    _ =
        Nat.card
          (MulAction.stabilizer (L ≃ₐ[K] L) W) := by
      rw [hGroup]
    _ = finiteLogPlaceLocalDegree K L W :=
      finitePlace_stabilizer_card_eq_localDegree K L W
    _ =
        Ideal.ramificationIdxIn v.asIdeal (𝓞 L) *
          Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
      simp only [finiteLogPlaceLocalDegree, hUnder]
    _ = Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
      rw [hRamification, one_mul]

/-- For an unramified prime, the order of its class modulo the ideal
Artin kernel is the common inertia degree.  Equivalently, it is the
order of the genuine global/local Frobenius automorphism. -/
theorem orderOf_idealPrimeClass_eq_inertiaDegree_of_chosenUnramified
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm)
          (RayClass.primeToModulusIdeal m v hv)) =
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  calc
    orderOf
        (QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm)
          (RayClass.primeToModulusIdeal m v hv)) =
        orderOf
          (idealClassQuotientEquivGaloisGroup
            (K := K) (L := L) m hm
            (QuotientGroup.mk'
              (idealArtinKernel m
                ((_root_.ideleClassNorm K L).range) hm)
              (RayClass.primeToModulusIdeal m v hv))) :=
      ((idealClassQuotientEquivGaloisGroup
        (K := K) (L := L) m hm).orderOf_eq _).symm
    _ =
        orderOf
          (GlobalClassFields.finitePlacePrimeArtin
            (K := K) (L := L) v) := by
      rw [idealClassQuotientEquivGaloisGroup_primeIdeal]
    _ =
        _root_.finitePlaceLocalDegree
          (K := K) (L := L) v :=
      GlobalClassFields.orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
          (K := K) (L := L) v hunram
    _ =
        Ideal.inertiaDegIn v.asIdeal (𝓞 L) :=
      finitePlaceLocalDegree_eq_inertiaDegree_of_chosenUnramified
        (K := K) (L := L) v hunram

/-- The ideal Artin kernel detects precisely the multiples of the
unramified inertia degree among powers of the prime ideal. -/
theorem unramifiedPrime_pow_mem_idealArtinKernel_iff_inertiaDegree_dvd
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v)
    (n : ℕ) :
    (RayClass.primeToModulusIdeal m v hv) ^ n ∈
        idealArtinKernel m
          ((_root_.ideleClassNorm K L).range) hm ↔
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) ∣ n := by
  rw [
    primeIdeal_pow_mem_idealArtinKernel_iff_orderOf_dvd,
    orderOf_idealPrimeClass_eq_inertiaDegree_of_chosenUnramified
      (K := K) (L := L) m hm v hv hunram]

/-- In an unramified Galois extension, the number of primes above `v`
is the extension degree divided by their common inertia degree. -/
theorem unramifiedPrime_numberOfPrimes_eq_extensionDegree_div_inertiaDegree
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    (v.asIdeal.primesOver (𝓞 L)).ncard =
      Module.finrank K L /
        Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup
        (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  have hRamification :
      Ideal.ramificationIdxIn v.asIdeal (𝓞 L) = 1 :=
    ramificationIndex_eq_one_of_chosenFinitePlaceUnramified
      (K := K) (L := L) v hunram
  simpa only [IsGalois.card_aut_eq_finrank] using
    (Dedekind.dedekindRamification_unramified_numberOfPrimes_eq_degree_div_inertiaDegree
        (A := 𝓞 K) (B := 𝓞 L)
        v.asIdeal v.ne_bot (L ≃ₐ[K] L) hRamification)

/-- In an unramified Galois extension, the extended base prime is the
product of the distinct primes above it: every exponent is one. -/
theorem unramifiedPrime_idealMap_eq_product_primesOver
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal =
      ∏ P ∈ v.asIdeal.primesOver (𝓞 L), P := by
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup
        (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  have hRamification :
      Ideal.ramificationIdxIn v.asIdeal (𝓞 L) = 1 :=
    ramificationIndex_eq_one_of_chosenFinitePlaceUnramified
      (K := K) (L := L) v hunram
  simpa only [hRamification, pow_one] using
    (Dedekind.dedekindRamification_galois_prime_decomposition
      (A := 𝓞 K) (B := 𝓞 L)
      v.asIdeal v.ne_bot (L ≃ₐ[K] L))

/-- Every prime above an unramified base prime has the common inertia
degree `inertiaDegIn v (𝓞 L)`. -/
theorem primeAbove_inertiaDegree_eq_common
    (v : HeightOneSpectrum (𝓞 K))
    (P : Ideal (𝓞 L))
    (hP : P ∈ v.asIdeal.primesOver (𝓞 L)) :
    P.inertiaDeg (𝓞 K) =
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  let : Finite (L ≃ₐ[K] L) :=
    IsGaloisGroup.finite (L ≃ₐ[K] L) K L
  let :
      IsGaloisGroup
        (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing
      (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
  let : P.IsPrime := hP.1
  let : P.LiesOver v.asIdeal := hP.2
  exact
    (Ideal.inertiaDegIn_eq_inertiaDeg
      v.asIdeal P (L ≃ₐ[K] L)).symm

/-- The number of prime factors above an unramified prime is the
extension degree divided by the order of its ideal class modulo the
defining ideal group. -/
theorem unramifiedPrime_numberOfPrimes_eq_extensionDegree_div_idealClassOrder
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    (v.asIdeal.primesOver (𝓞 L)).ncard =
      Module.finrank K L /
        orderOf
          (QuotientGroup.mk'
            (idealArtinKernel m
              ((_root_.ideleClassNorm K L).range) hm)
            (RayClass.primeToModulusIdeal m v hv)) := by
  rw [
    orderOf_idealPrimeClass_eq_inertiaDegree_of_chosenUnramified
      (K := K) (L := L) m hm v hv hunram]
  exact
    unramifiedPrime_numberOfPrimes_eq_extensionDegree_div_inertiaDegree
      (K := K) (L := L) v hunram

/-- Full ideal-theoretic decomposition law for an unramified prime.

The prime factors are distinct, all have inertia degree equal to the
order of the prime class modulo the defining ideal group, and their
number is the global degree divided by that order. -/
theorem unramifiedPrime_idealDecompositionLaw
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    let f :=
      orderOf
        (QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm)
          (RayClass.primeToModulusIdeal m v hv))
    Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal =
        ∏ P ∈ v.asIdeal.primesOver (𝓞 L), P ∧
      (∀ P : Ideal (𝓞 L),
        P ∈ v.asIdeal.primesOver (𝓞 L) →
          P.inertiaDeg (𝓞 K) = f) ∧
      (v.asIdeal.primesOver (𝓞 L)).ncard =
        Module.finrank K L / f := by
  dsimp only
  refine
    ⟨unramifiedPrime_idealMap_eq_product_primesOver
        (K := K) (L := L) v hunram, ?_, ?_⟩
  · intro P hP
    rw [
      orderOf_idealPrimeClass_eq_inertiaDegree_of_chosenUnramified
        (K := K) (L := L) m hm v hv hunram]
    exact
      primeAbove_inertiaDegree_eq_common
        (K := K) (L := L) v P hP
  · exact
      unramifiedPrime_numberOfPrimes_eq_extensionDegree_div_idealClassOrder
        (K := K) (L := L) m hm v hv hunram

section SmallHilbertPrimeSplitting

variable {K : Type} [Field K] [NumberField K]

/-- Under actual reciprocity for the selected small Hilbert class
field, its genuine prime Frobenius automorphism is the ordinary ideal
class of the corresponding prime. -/
theorem
    smallHilbertClassFieldGaloisEquivClassGroup_finitePlacePrimeArtin
    (v : HeightOneSpectrum (𝓞 K)) :
    GlobalClassFields.smallHilbertClassFieldGaloisEquivClassGroupOverOriginal
          (K := K)
          (GlobalClassFields.finitePlacePrimeArtin
            (K := K)
            (L := GlobalClassFields.smallHilbertClassField K) v) =
      ClassGroup.mk K (FractionalIdealGroup.prime v) := by
  rw [GlobalClassFields.finitePlacePrimeArtin]
  rw [
    ← DFunLike.congr_fun
      (Reciprocity.globalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
          (K := K)
          (L := GlobalClassFields.smallHilbertClassField K))
      (IdeleGroup.finitePrimeIdele v)]
  rw [MonoidHom.comp_apply]
  rw [
    GlobalClassFields.smallHilbertClassFieldGaloisEquivClassGroupOverOriginal_idele,
    IdeleGroup.idealClass_finitePrimeIdele]

/-- Every finite place is unramified in the selected small Hilbert
class field, in the completed chosen-place formulation used by the
local Artin map. -/
theorem smallHilbertClassField_chosenFinitePlaceIsUnramified
    (v : HeightOneSpectrum (𝓞 K)) :
    _root_.ChosenFinitePlaceIsUnramified
      (K := K)
      (L := GlobalClassFields.smallHilbertClassField K) v := by
  let w :=
    _root_.chosenFinitePlaceExtension
      (L := GlobalClassFields.smallHilbertClassField K) v
  let W :=
    _root_.finitePlaceExtensionCentre
      (K := K)
      (L := GlobalClassFields.smallHilbertClassField K) v w
  apply
    _root_.chosenFinitePlaceIsUnramified_of_isUnramifiedAt
      (K := K)
      (L := GlobalClassFields.smallHilbertClassField K) v
  exact
    GlobalClassFields.smallHilbertClassField_isUnramifiedAtFinitePlaces
      K W

/-- A prime of the original number field actually splits completely
in the selected small Hilbert class field exactly when its prime ideal
is principal. -/
theorem finitePlaceSplitsCompletelyInSmallHilbertClassField_iff_principal
    (v : HeightOneSpectrum (𝓞 K)) :
    _root_.FinitePlaceSplitsCompletely
          (K := K)
          (L := GlobalClassFields.smallHilbertClassField K) v ↔
      FractionalIdealGroup.prime v ∈
        (toPrincipalIdeal (𝓞 K) K).range := by
  let e :=
    GlobalClassFields.smallHilbertClassFieldGaloisEquivClassGroupOverOriginal
        (K := K)
  have hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K)
        (L := GlobalClassFields.smallHilbertClassField K) v :=
    smallHilbertClassField_chosenFinitePlaceIsUnramified
      (K := K) v
  have hFrobenius :
      GlobalClassFields.finitePlacePrimeArtin
            (K := K)
            (L := GlobalClassFields.smallHilbertClassField K) v =
          1 ↔
        ClassGroup.mk K (FractionalIdealGroup.prime v) =
          1 := by
    constructor
    · intro h
      calc
        ClassGroup.mk K (FractionalIdealGroup.prime v) =
            e
              (GlobalClassFields.finitePlacePrimeArtin
                (K := K)
                (L := GlobalClassFields.smallHilbertClassField K) v) := by
          rw [
            smallHilbertClassFieldGaloisEquivClassGroup_finitePlacePrimeArtin]
        _ = e 1 := congrArg e h
        _ = 1 := e.map_one
    · intro h
      apply e.injective
      rw [
        smallHilbertClassFieldGaloisEquivClassGroup_finitePlacePrimeArtin,
        h, e.map_one]
  rw [
    ← GlobalClassFields.finitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
        (K := K)
        (L := GlobalClassFields.smallHilbertClassField K) v hunram,
    hFrobenius]
  exact
    IdeleGroup.classGroup_mk_eq_one_iff
      (FractionalIdealGroup.prime v)

end SmallHilbertPrimeSplitting

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.ArithmeticIdealArtin
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The ideal Artin map in arithmetic Frobenius normalization

For a defining modulus of a genuine finite abelian class field, this
module composes the ideal ray-class quotient with the topological
arithmetic global norm-residue equivalence.  The resulting map sends an
ordinary prime ideal to arithmetic Frobenius, has the genuine idèle
norm kernel, and induces the canonical ideal class-field isomorphism.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

attribute [local instance]
  ideleClassSubgroupNormal idealArtinKernelNormal

/-- The genuine Galois-valued ideal Artin map in arithmetic Frobenius
normalization. -/
noncomputable def arithmeticIdealArtinGaloisMap
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    RayClass.primeToModulusIdeals m →*
      (L ≃ₐ[K] L) :=
  (Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
      K L).toMulEquiv.toMonoidHom.comp
    (idealArtinMap m
      ((_root_.ideleClassNorm K L).range) hm)

/-- Evaluating the arithmetic ideal Artin map is evaluation of the ideal
class map followed by arithmetic global reciprocity. -/
@[simp]
theorem arithmeticIdealArtinGaloisMap_apply
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm a =
      Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
        K L
        (idealArtinMap m
          ((_root_.ideleClassNorm K L).range) hm a) :=
  rfl

/-- The arithmetic ideal Artin map is exactly the inverse of the
geometrically normalized map on every ideal. -/
@[simp]
theorem arithmeticIdealArtinGaloisMap_eq_inv_idealArtinGaloisMap
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm a =
      (idealArtinGaloisMap
        (K := K) (L := L) m hm a)⁻¹ := by
  rw [arithmeticIdealArtinGaloisMap_apply,
    Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv_apply,
    Reciprocity.globalNormResidueContinuousMulEquiv_apply,
    idealArtinGaloisMap_apply]

/-- The arithmetic ideal Artin map is surjective. -/
theorem arithmeticIdealArtinGaloisMap_surjective
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    Function.Surjective
      (arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm) :=
  (Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
      K L).surjective.comp
    (idealArtinMap_surjective m
      ((_root_.ideleClassNorm K L).range) hm)

/-- Arithmetic normalization leaves the defining ideal group
unchanged. -/
@[simp]
theorem arithmeticIdealArtinGaloisMap_ker
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    (arithmeticIdealArtinGaloisMap
      (K := K) (L := L) m hm).ker =
      idealArtinKernel m
        ((_root_.ideleClassNorm K L).range) hm := by
  ext a
  let e :=
    Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv K L
  let x :=
    idealArtinMap m
      ((_root_.ideleClassNorm K L).range) hm a
  change
    e x = 1 ↔ x = 1
  have hOne : e (1 : IdeleClassGroup K) = 1 :=
    e.map_one
  constructor
  · intro h
    exact e.injective (h.trans hOne.symm)
  · intro h
    exact (congrArg e h).trans hOne

/-- The canonical ideal class-field isomorphism in arithmetic
Frobenius normalization. -/
noncomputable def arithmeticIdealClassQuotientEquivGaloisGroup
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
    (Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
      K L).toMulEquiv

/-- The arithmetic ideal class-field equivalence sends a quotient
representative to its arithmetic ideal Artin symbol. -/
@[simp]
theorem arithmeticIdealClassQuotientEquivGaloisGroup_mk
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    arithmeticIdealClassQuotientEquivGaloisGroup
        (K := K) (L := L) m hm
        (QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm) a) =
      arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm a :=
  rfl

/-- The arithmetic ideal Artin map and the arithmetic idèlic Artin
map form the genuine ideal/idèle compatibility square. -/
theorem
    arithmeticIdealArtinGaloisMap_primeToIdealMap_eq_globalArtin
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.idelePrimeToModulusSubgroup m) :
    arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm
        (RayClass.primeToIdealMap m a) =
      Reciprocity.arithmeticGlobalArtinMonoidHom
        K L (a : IdeleGroup K) := by
  rw [arithmeticIdealArtinGaloisMap_apply]
  rw [GlobalClassFields.idealArtinMap_primeToIdealMap]
  change
    Reciprocity.arithmeticGlobalNormResidueMonoidHom K L
          (QuotientGroup.mk'
            (IdeleGroup.principalSubgroup K)
            (a : IdeleGroup K)) =
      Reciprocity.arithmeticGlobalArtinMonoidHom
        K L (a : IdeleGroup K)
  exact
    DFunLike.congr_fun
      (Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
          (K := K) (L := L))
      (a : IdeleGroup K)

/-- A prime ideal outside the defining modulus maps to its genuine
arithmetic prime Artin element. -/
theorem
    arithmeticIdealArtinGaloisMap_primeIdeal_eq_arithmeticFinitePlacePrimeArtin
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm
        (RayClass.primeToModulusIdeal m v hv) =
      GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v := by
  rw [← GlobalClassFields.primeToIdealMap_finitePrimeIdele m v hv]
  exact
    arithmeticIdealArtinGaloisMap_primeToIdealMap_eq_globalArtin
      (K := K) (L := L) m hm
      ⟨IdeleGroup.finitePrimeIdele v,
        GlobalClassFields.finitePrimeIdele_mem_idelePrimeToModulusSubgroup
            m v hv⟩

/-- Direct local form: a prime ideal outside the modulus maps to the
arithmetic chosen local Artin value of normalized order one. -/
theorem
    arithmeticIdealArtinGaloisMap_primeIdeal_eq_arithmeticChosenFinitePlaceArtin
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm
        (RayClass.primeToModulusIdeal m v hv) =
      Reciprocity.arithmeticChosenFinitePlaceArtinMonoidHom
        K L v (FiniteIdeleGroup.chosenLocalOrderSection v 1) := by
  rw [
    arithmeticIdealArtinGaloisMap_primeIdeal_eq_arithmeticFinitePlacePrimeArtin,
    GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_arithmeticChosenFinitePlaceArtin]

/-- The arithmetic ideal class-field equivalence sends the class of a
prime ideal to its arithmetic Frobenius automorphism. -/
theorem
    arithmeticIdealClassQuotientEquivGaloisGroup_primeIdeal
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support) :
    arithmeticIdealClassQuotientEquivGaloisGroup
        (K := K) (L := L) m hm
        (QuotientGroup.mk'
          (idealArtinKernel m
            ((_root_.ideleClassNorm K L).range) hm)
          (RayClass.primeToModulusIdeal m v hv)) =
      GlobalClassFields.arithmeticFinitePlacePrimeArtin
        (K := K) (L := L) v := by
  rw [
    arithmeticIdealClassQuotientEquivGaloisGroup_mk,
    arithmeticIdealArtinGaloisMap_primeIdeal_eq_arithmeticFinitePlacePrimeArtin]

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.ArithmeticIdealDecompositionLaw
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Arithmetic ideal Artin symbols and unramified decomposition

This module states the order calculation in the unramified
decomposition law with arithmetic Frobenius normalization.
The underlying ideal-class quotient is unchanged by inversion of the
reciprocity map, while the image of an ordinary prime ideal is the
genuine arithmetic Frobenius automorphism.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- At an unramified prime outside a defining modulus, the arithmetic
ideal Artin symbol has order equal to the common inertia degree of the
primes above it. -/
theorem
    orderOf_arithmeticIdealArtin_prime_eq_inertiaDegree_of_chosenUnramified
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm
          (RayClass.primeToModulusIdeal m v hv)) =
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  rw [
    arithmeticIdealArtinGaloisMap_primeIdeal_eq_arithmeticFinitePlacePrimeArtin,
    GlobalClassFields.orderOf_arithmeticFinitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
        (K := K) (L := L) v hunram]
  exact
    finitePlaceLocalDegree_eq_inertiaDegree_of_chosenUnramified
      (K := K) (L := L) v hunram

/-- The arithmetic Artin symbol of a power of an unramified prime is
trivial exactly when the common inertia degree divides the exponent. -/
theorem
    arithmeticIdealArtin_prime_pow_eq_one_iff_inertiaDegree_dvd
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v)
    (n : ℕ) :
    arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm
          ((RayClass.primeToModulusIdeal m v hv) ^ n) =
        1 ↔
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) ∣ n := by
  rw [
    map_pow,
    ← orderOf_dvd_iff_pow_eq_one,
    orderOf_arithmeticIdealArtin_prime_eq_inertiaDegree_of_chosenUnramified
      (K := K) (L := L) m hm v hv hunram]

/-- Full unramified decomposition law expressed through the genuine
arithmetic ideal Artin symbol.  The prime factors are distinct, every
factor has degree equal to the order of arithmetic Frobenius, and the
number of factors is the global degree divided by that order. -/
theorem unramifiedPrime_arithmeticIdealDecompositionLaw
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    let f :=
      orderOf
        (arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm
          (RayClass.primeToModulusIdeal m v hv))
    Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal =
        ∏ P ∈ v.asIdeal.primesOver (𝓞 L), P ∧
      (∀ P : Ideal (𝓞 L),
        P ∈ v.asIdeal.primesOver (𝓞 L) →
          P.inertiaDeg (𝓞 K) = f) ∧
      (v.asIdeal.primesOver (𝓞 L)).ncard =
        Module.finrank K L / f := by
  dsimp only
  refine
    ⟨unramifiedPrime_idealMap_eq_product_primesOver
        (K := K) (L := L) v hunram, ?_, ?_⟩
  · intro P hP
    rw [
      orderOf_arithmeticIdealArtin_prime_eq_inertiaDegree_of_chosenUnramified
        (K := K) (L := L) m hm v hv hunram]
    exact
      primeAbove_inertiaDegree_eq_common
        (K := K) (L := L) v P hP
  · rw [
      orderOf_arithmeticIdealArtin_prime_eq_inertiaDegree_of_chosenUnramified
        (K := K) (L := L) m hm v hv hunram]
    exact
      unramifiedPrime_numberOfPrimes_eq_extensionDegree_div_inertiaDegree
        (K := K) (L := L) v hunram

end IdealClassFieldTheory
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassSubgroupPrimeArtin
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Arithmetic prime Artin symbols on ray-class fixed fields

Arithmetic reciprocity on a ray-class fixed field agrees, at each ordinary
prime idèle, with the arithmetic global Artin symbol of that field.
-/

open scoped Classical NumberField

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain IdeleGroup Reciprocity

private theorem arithmeticFinitePlacePrimeArtin_restrict_tower
    (K L E : Type) [Field K] [Field L] [Field E]
    [NumberField K] [NumberField L] [NumberField E]
    [Algebra K L] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [IsAbelianGalois K L] [IsAbelianGalois K E]
    (v : HeightOneSpectrum (𝓞 K)) :
    AlgEquiv.restrictNormalHom E
        (arithmeticFinitePlacePrimeArtin (K := K) (L := L) v) =
      arithmeticFinitePlacePrimeArtin (K := K) (L := E) v := by
  rw [arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := L) v,
    arithmeticFinitePlacePrimeArtin_eq_inv (K := K) (L := E) v, map_inv]
  simpa only [finitePlacePrimeArtin, MonoidHom.comp_apply] using
    congrArg Inv.inv
      (DFunLike.congr_fun
        (Reciprocity.globalArtinMonoidHom_restrict_tower
          (K := K) (L := L) (E := E))
        (IdeleGroup.finitePrimeIdele v))

private theorem rayClassFieldGaloisEquivRayClassGroup_symm_mk
    {K : Type} [Field K] [NumberField K]
    (m : RayClass.Modulus K) (c : IdeleClassGroup K) :
    (rayClassFieldGaloisEquivRayClassGroup (K := K) m).symm
        (QuotientGroup.mk' m.congruenceSubgroup c) =
      globalNormResidueMonoidHom K (rayClassField K m) c := by
  apply (rayClassFieldGaloisEquivRayClassGroup (K := K) m).symm_apply_eq.mpr
  exact (rayClassFieldGaloisEquivRayClassGroup_globalNormResidue
    (K := K) m c).symm

private theorem rayClassField_arithmeticFinitePlacePrimeArtin
    {K : Type} [Field K] [NumberField K]
    (m : RayClass.Modulus K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (rayClassFieldGaloisEquivRayClassGroup (K := K) m).symm
        ((QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele v)))⁻¹) =
      arithmeticFinitePlacePrimeArtin (K := K) (L := rayClassField K m) v := by
  let c : IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
      (IdeleGroup.finitePrimeIdele v)
  have hgeo := rayClassFieldGaloisEquivRayClassGroup_symm_mk m c
  have hnormprime :
      Reciprocity.arithmeticGlobalNormResidueMonoidHom K (rayClassField K m) c =
        arithmeticFinitePlacePrimeArtin (K := K) (L := rayClassField K m) v := by
    simpa only [c, arithmeticFinitePlacePrimeArtin, MonoidHom.comp_apply] using
      DFunLike.congr_fun
        (Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
          (K := K) (L := rayClassField K m))
        (IdeleGroup.finitePrimeIdele v)
  change (rayClassFieldGaloisEquivRayClassGroup (K := K) m).symm
      ((QuotientGroup.mk' m.congruenceSubgroup c)⁻¹) = _
  rw [map_inv, hgeo]
  exact (Reciprocity.arithmeticGlobalNormResidueMonoidHom_apply
    K (rayClassField K m) c).symm.trans hnormprime

private theorem rayClassSubgroup_restrict_transport
    {K : Type} [Field K] [NumberField K]
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m))
    (σ : rayClassField K m ≃ₐ[K] rayClassField K m) :
    let F := rayClassSubgroupFixedField (K := K) m H
    let E := rayClassSubgroupSubextension (K := K) m H
    let α : F ≃ₐ[K] E :=
      IntermediateField.equivMap F (rayClassFieldEmbedding K m)
    let f : E →ₐ[K] rayClassField K m :=
      (IntermediateField.val F).comp α.symm.toAlgHom
    let _ : Algebra E (rayClassField K m) := f.toRingHom.toAlgebra
    let _ : IsScalarTower K E (rayClassField K m) :=
      IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    (AlgEquiv.autCongr α) (AlgEquiv.restrictNormalHom F σ) =
      AlgEquiv.restrictNormalHom E σ := by
  let F := rayClassSubgroupFixedField (K := K) m H
  let L := rayClassField K m
  let E := rayClassSubgroupSubextension (K := K) m H
  let α : F ≃ₐ[K] E :=
    IntermediateField.equivMap F (rayClassFieldEmbedding K m)
  let f : E →ₐ[K] L :=
    (IntermediateField.val F).comp α.symm.toAlgHom
  let : Algebra E L := f.toRingHom.toAlgebra
  let : IsScalarTower K E L :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  change (AlgEquiv.autCongr α) (AlgEquiv.restrictNormalHom F σ) =
    AlgEquiv.restrictNormalHom E σ
  apply AlgEquiv.ext
  intro x
  apply f.injective
  change f (α ((AlgEquiv.restrictNormalHom F σ) (α.symm x))) =
    f ((AlgEquiv.restrictNormalHom E σ) x)
  calc
    f (α ((AlgEquiv.restrictNormalHom F σ) (α.symm x))) =
        F.val ((AlgEquiv.restrictNormalHom F σ) (α.symm x)) := by
          simp [f]
    _ = σ (F.val (α.symm x)) :=
      AlgEquiv.restrictNormalHom_apply F σ (α.symm x)
    _ = f ((AlgEquiv.restrictNormalHom E σ) x) := by
      exact (AlgEquiv.restrictNormal_commutes σ E x).symm

/-- The fixed-field ray-class Artin map sends the ray class of an ordinary
prime idèle to the arithmetic global Artin element of the fixed field. -/
theorem rayClassSubgroupArtin_finitePrimeIdele
    {K : Type} [Field K] [NumberField K]
    (m : RayClass.Modulus K)
    (H : Subgroup (RayClass.RayClassGroup m))
    (v : HeightOneSpectrum (𝓞 K)) :
    rayClassSubgroupArtin (K := K) m H
        (QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele v))) =
      arithmeticFinitePlacePrimeArtin (K := K)
        (L := rayClassSubgroupSubextension (K := K) m H) v := by
  let F := rayClassSubgroupFixedField (K := K) m H
  let L := rayClassField K m
  let E := rayClassSubgroupSubextension (K := K) m H
  let α : F ≃ₐ[K] E :=
    IntermediateField.equivMap F (rayClassFieldEmbedding K m)
  let e := rayClassFieldGaloisEquivRayClassGroup (K := K) m
  let c : IdeleClassGroup K :=
    QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
      (IdeleGroup.finitePrimeIdele v)
  let q : RayClass.RayClassGroup m :=
    QuotientGroup.mk' m.congruenceSubgroup c
  let f : E →ₐ[K] L :=
    (IntermediateField.val F).comp α.symm.toAlgHom
  let : Algebra E L := f.toRingHom.toAlgebra
  let : IsScalarTower K E L :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hprime :
      e.symm q⁻¹ = arithmeticFinitePlacePrimeArtin (K := K) (L := L) v := by
    simpa only [e, q, c, L] using
      rayClassField_arithmeticFinitePlacePrimeArtin m v
  change (AlgEquiv.autCongr α)
      (AlgEquiv.restrictNormalHom F (e.symm q⁻¹)) =
    arithmeticFinitePlacePrimeArtin (K := K) (L := E) v
  calc
    (AlgEquiv.autCongr α)
        (AlgEquiv.restrictNormalHom F (e.symm q⁻¹)) =
        (AlgEquiv.autCongr α)
          (AlgEquiv.restrictNormalHom F
            (arithmeticFinitePlacePrimeArtin (K := K) (L := L) v)) :=
      congrArg (fun σ : L ≃ₐ[K] L =>
        (AlgEquiv.autCongr α) (AlgEquiv.restrictNormalHom F σ)) hprime
    _ = AlgEquiv.restrictNormalHom E
          (arithmeticFinitePlacePrimeArtin (K := K) (L := L) v) :=
      rayClassSubgroup_restrict_transport m H
        (arithmeticFinitePlacePrimeArtin (K := K) (L := L) v)
    _ = arithmeticFinitePlacePrimeArtin (K := K) (L := E) v :=
      arithmeticFinitePlacePrimeArtin_restrict_tower K L E v

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayFrobeniusRigidity
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Rigidity of Frobenius-normalized ray reciprocity

An isomorphism from a ray class group to the Galois group of a finite abelian
extension which sends every prime class to its genuine arithmetic Artin
symbol forces the ray modulus to be defining for that extension.  The proof
compares the given map and genuine global reciprocity at a common multiple
of the given modulus and the extension's full conductor.
-/

open scoped Classical NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory.GlobalClassFields

theorem rayRigidity_ideleClassGroupIsMulCommutative
    {F : Type} [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  ⟨⟨fun a b => mul_comm a b⟩⟩

attribute [local instance] rayRigidity_ideleClassGroupIsMulCommutative

/-- Frobenius normalization on all primes away from a modulus forces that
modulus to define the genuine norm subgroup of a finite abelian extension. -/
theorem rayModulus_isDefining_of_arithmeticPrimeArtinEquiv
    {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (m : RayClass.Modulus K)
    (e : RayClass.RayClassGroup m ≃* (L ≃ₐ[K] L))
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (_ : v ∉ m.finitePart.support),
        e (QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele v))) =
          arithmeticFinitePlacePrimeArtin (K := K) (L := L) v) :
    m.congruenceSubgroup ≤ (_root_.ideleClassNorm K L).range := by
  let H := ideleClassNormConductorialSubgroup (K := K) (L := L)
  let c := H.fullConductor
  let n := c ⊔ m
  have hcn : c ≤ n := le_sup_left
  have hmn : m ≤ n := le_sup_right
  have hnNorm : n.congruenceSubgroup ≤
      (_root_.ideleClassNorm K L).range :=
    (RayClass.Modulus.congruenceSubgroup_antitone hcn).trans
      H.fullConductor_isDefiningModulus
  have hnm : n.congruenceSubgroup ≤ m.congruenceSubgroup :=
    RayClass.Modulus.congruenceSubgroup_antitone hmn
  let qNorm : RayClass.RayClassGroup n →*
      IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range :=
    QuotientGroup.map n.congruenceSubgroup
      ((_root_.ideleClassNorm K L).range)
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx => hnNorm hx)
  let qRay : RayClass.RayClassGroup n →* RayClass.RayClassGroup m :=
    QuotientGroup.map n.congruenceSubgroup m.congruenceSubgroup
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx => hnm hx)
  let genuine : RayClass.RayClassGroup n →* (L ≃ₐ[K] L) :=
    (Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv K L).toMulEquiv.toMonoidHom.comp
      qNorm
  let proposed : RayClass.RayClassGroup n →* (L ≃ₐ[K] L) :=
    e.toMonoidHom.comp qRay
  have hEq : genuine = proposed := by
    apply rayClassGroup_hom_ext_finitePrime n
    intro v hvn
    have hvm : v ∉ m.finitePart.support := by
      intro hv
      exact hvn ((Finsupp.support_mono hmn.1) hv)
    change Reciprocity.arithmeticGlobalNormResidueMonoidHom K L
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v)) =
      e (QuotientGroup.mk' m.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v)))
    rw [hprime v hvm]
    exact DFunLike.congr_fun
      (Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
        (K := K) (L := L)) (IdeleGroup.finitePrimeIdele v)
  intro x hx
  have hRay : qRay (QuotientGroup.mk' n.congruenceSubgroup x) = 1 := by
    change QuotientGroup.mk' m.congruenceSubgroup x = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hx
  have hArtin : Reciprocity.arithmeticGlobalNormResidueMonoidHom K L x = 1 := by
    have h := DFunLike.congr_fun hEq
      (QuotientGroup.mk' n.congruenceSubgroup x)
    change Reciprocity.arithmeticGlobalNormResidueMonoidHom K L x =
      e (qRay (QuotientGroup.mk' n.congruenceSubgroup x)) at h
    rw [hRay, map_one] at h
    exact h
  rw [← MonoidHom.mem_ker,
    Reciprocity.arithmeticGlobalNormResidueMonoidHom_ker] at hArtin
  exact hArtin

/-- A Frobenius-normalized ray-class *isomorphism* also identifies the
extension's genuine norm subgroup exactly with the ray congruence subgroup.
The reverse inclusion follows because the induced quotient map is a
surjection between finite groups of the same order. -/
theorem rayModulus_normSubgroup_eq_of_arithmeticPrimeArtinEquiv
    {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (m : RayClass.Modulus K)
    (e : RayClass.RayClassGroup m ≃* (L ≃ₐ[K] L))
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (_ : v ∉ m.finitePart.support),
        e (QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele v))) =
          arithmeticFinitePlacePrimeArtin (K := K) (L := L) v) :
    (_root_.ideleClassNorm K L).range = m.congruenceSubgroup := by
  have hle : m.congruenceSubgroup ≤
      (_root_.ideleClassNorm K L).range :=
    rayModulus_isDefining_of_arithmeticPrimeArtinEquiv m e hprime
  let q : RayClass.RayClassGroup m →*
      IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range :=
    QuotientGroup.map m.congruenceSubgroup
      ((_root_.ideleClassNorm K L).range)
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx => hle hx)
  have hqSurj : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ :=
      QuotientGroup.mk'_surjective ((_root_.ideleClassNorm K L).range) y
    exact ⟨QuotientGroup.mk' m.congruenceSubgroup x, rfl⟩
  have hcard : Nat.card (RayClass.RayClassGroup m) =
      Nat.card (IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range) :=
    (Nat.card_congr e.toEquiv).trans
      (Nat.card_congr
        (Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv K L).toEquiv.symm)
  have hqInj : Function.Injective q :=
    (hqSurj.bijective_of_nat_card_le hcard.le).1
  apply le_antisymm
  · intro x hx
    have hqx : q (QuotientGroup.mk' m.congruenceSubgroup x) = 1 := by
      change QuotientGroup.mk' ((_root_.ideleClassNorm K L).range) x = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hx
    have hx' : QuotientGroup.mk' m.congruenceSubgroup x = 1 :=
      hqInj (hqx.trans (map_one q).symm)
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx'
    exact hx'
  · exact hle

/-- Frobenius normalization away from the modulus determines the value of
the ray Artin map on every idèle class, including classes supported at a
ramified place.  The normalization here is arithmetic Frobenius. -/
theorem rayArtin_comp_ideleClass_eq_arithmeticGlobalNormResidue
    {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (m : RayClass.Modulus K)
    (artin : RayClass.RayClassGroup m →* (L ≃ₐ[K] L))
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (_ : v ∉ m.finitePart.support),
        artin (QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele v))) =
          arithmeticFinitePlacePrimeArtin (K := K) (L := L) v)
    (x : IdeleClassGroup K) :
    artin (QuotientGroup.mk' m.congruenceSubgroup x) =
      Reciprocity.arithmeticGlobalNormResidueMonoidHom K L x := by
  let H := ideleClassNormConductorialSubgroup (K := K) (L := L)
  let c := H.fullConductor
  let n := c ⊔ m
  have hcn : c ≤ n := le_sup_left
  have hmn : m ≤ n := le_sup_right
  have hnNorm : n.congruenceSubgroup ≤
      (_root_.ideleClassNorm K L).range :=
    (RayClass.Modulus.congruenceSubgroup_antitone hcn).trans
      H.fullConductor_isDefiningModulus
  have hnm : n.congruenceSubgroup ≤ m.congruenceSubgroup :=
    RayClass.Modulus.congruenceSubgroup_antitone hmn
  let qNorm : RayClass.RayClassGroup n →*
      IdeleClassGroup K ⧸ (_root_.ideleClassNorm K L).range :=
    QuotientGroup.map n.congruenceSubgroup
      ((_root_.ideleClassNorm K L).range)
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx => hnNorm hx)
  let qRay : RayClass.RayClassGroup n →* RayClass.RayClassGroup m :=
    QuotientGroup.map n.congruenceSubgroup m.congruenceSubgroup
      (MonoidHom.id (IdeleClassGroup K))
      (fun _ hx => hnm hx)
  let genuine : RayClass.RayClassGroup n →* (L ≃ₐ[K] L) :=
    (Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv K L).toMulEquiv.toMonoidHom.comp
      qNorm
  let proposed : RayClass.RayClassGroup n →* (L ≃ₐ[K] L) :=
    artin.comp qRay
  have hEq : genuine = proposed := by
    apply rayClassGroup_hom_ext_finitePrime n
    intro v hvn
    have hvm : v ∉ m.finitePart.support := by
      intro hv
      exact hvn ((Finsupp.support_mono hmn.1) hv)
    change Reciprocity.arithmeticGlobalNormResidueMonoidHom K L
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v)) =
      artin (QuotientGroup.mk' m.congruenceSubgroup
        (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
          (IdeleGroup.finitePrimeIdele v)))
    rw [hprime v hvm]
    exact DFunLike.congr_fun
      (Reciprocity.arithmeticGlobalNormResidueMonoidHom_comp_ideleClassQuotient_eq_globalArtin
        (K := K) (L := L)) (IdeleGroup.finitePrimeIdele v)
  have hx := DFunLike.congr_fun hEq
    (QuotientGroup.mk' n.congruenceSubgroup x)
  change Reciprocity.arithmeticGlobalNormResidueMonoidHom K L x =
    artin (QuotientGroup.mk' m.congruenceSubgroup x) at hx
  exact hx.symm

/-- A Frobenius-normalized ray Artin homomorphism has kernel precisely the
image of the genuine idèle-class norm subgroup in the ray quotient.  Unlike
the ray-class-field case, the homomorphism need not be injective. -/
theorem rayModulus_normSubgroup_eq_artinKer_preimage
    {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (m : RayClass.Modulus K)
    (artin : RayClass.RayClassGroup m →* (L ≃ₐ[K] L))
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K))
      (_ : v ∉ m.finitePart.support),
        artin (QuotientGroup.mk' m.congruenceSubgroup
          (QuotientGroup.mk' (IdeleGroup.principalSubgroup K)
            (IdeleGroup.finitePrimeIdele v))) =
          arithmeticFinitePlacePrimeArtin (K := K) (L := L) v) :
    (_root_.ideleClassNorm K L).range =
      artin.ker.comap (QuotientGroup.mk' m.congruenceSubgroup) := by
  ext x
  rw [← Reciprocity.arithmeticGlobalNormResidueMonoidHom_ker]
  change Reciprocity.arithmeticGlobalNormResidueMonoidHom K L x = 1 ↔
    artin (QuotientGroup.mk' m.congruenceSubgroup x) = 1
  rw [rayArtin_comp_ideleClass_eq_arithmeticGlobalNormResidue
    m artin hprime x]

end GlobalClassFieldTheory.GlobalClassFields

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.UnramifiedPrimeNormClass
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Prime norm classes at unramified finite places

For a finite abelian extension of number fields, the normalized
order-one element at a finite place defines a class in the chosen
local norm quotient.  Under local reciprocity this class is the actual
prime Artin element in the chosen decomposition group.

At a chosen unramified place, its order is therefore the local degree,
and its triviality is equivalent to complete splitting.  The
one-place local-to-global norm map sends this local class to the
corresponding prime class in the global idèle-class norm quotient, so
the order of the global class divides the local degree.
-/

open scoped NumberField Classical

noncomputable section

namespace GlobalClassFieldTheory
namespace GlobalClassFields

open NumberField IsDedekindDomain

theorem unramifiedPrimeNormClassGroupIsMulCommutative
    (F : Type) [Field F] [NumberField F] :
    IsMulCommutative (IdeleClassGroup F) :=
  IsMulCommutative.of_comm (fun a b => mul_comm a b)

attribute [local instance] unramifiedPrimeNormClassGroupIsMulCommutative

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

section FiniteGalois

variable [IsGalois K L]

/-- The class of the normalized order-one local element in the chosen
finite-place norm quotient. -/
def finitePlacePrimeNormClass
    (v : HeightOneSpectrum (𝓞 K)) :
    _root_.ChosenFinitePlaceNormQuotient
      (K := K) (L := L) v :=
  _root_.finitePlaceTensorNormClass
    (K := K) (L := L) v
    (FiniteIdeleGroup.chosenLocalOrderSection v 1)

/-- The one-place local-to-global norm map sends the local prime norm
class to the corresponding prime class in the global idèle-class norm
quotient. -/
@[simp]
theorem finitePlaceNormQuotientToGlobalClass_finitePlacePrimeNormClass
    (v : HeightOneSpectrum (𝓞 K)) :
    Reciprocity.finitePlaceNormQuotientToGlobalClass
        (K := K) (L := L) v
        (finitePlacePrimeNormClass
          (K := K) (L := L) v) =
      ideleClassNormFrobeniusClass
        (K := K) (L := L) v := by
  change
    Reciprocity.finitePlaceNormQuotientToGlobalClass
        (K := K) (L := L) v
        (_root_.finitePlaceTensorNormClass
          (K := K) (L := L) v
          (FiniteIdeleGroup.chosenLocalOrderSection v 1)) =
      ideleClassNormFrobeniusClass
        (K := K) (L := L) v
  rw [
    Reciprocity.finitePlaceNormQuotientToGlobalClass_localClass
      (K := K) (L := L) v]
  rfl

end FiniteGalois

variable [IsAbelianGalois K L]

/-- The local prime norm class corresponds to the actual prime Artin
element under the finite-place reciprocity equivalence. -/
@[simp]
theorem
    coe_chosenFinitePlaceNormQuotientEquivDecompositionGroup_finitePlacePrimeNormClass
    (v : HeightOneSpectrum (𝓞 K)) :
    ((chosenFinitePlaceNormQuotientEquivDecompositionGroup
          (K := K) (L := L) v
          (finitePlacePrimeNormClass
            (K := K) (L := L) v) :
        _root_.finitePlaceDecompositionGroup
          (K := K) (L := L) v) :
      L ≃ₐ[K] L) =
      finitePlacePrimeArtin (K := K) (L := L) v := by
  change
    ((chosenFinitePlaceNormQuotientEquivDecompositionGroup
          (K := K) (L := L) v
          (QuotientGroup.mk
            (FiniteIdeleGroup.chosenLocalOrderSection v 1)) :
        _root_.finitePlaceDecompositionGroup
          (K := K) (L := L) v) :
      L ≃ₐ[K] L) =
      finitePlacePrimeArtin (K := K) (L := L) v
  rw [
    chosenFinitePlaceNormQuotientEquivDecompositionGroup_mk
      (K := K) (L := L) v]
  change
    Reciprocity.chosenFinitePlaceArtinMonoidHom
        (K := K) (L := L) v
        (FiniteIdeleGroup.chosenLocalOrderSection v 1) =
      finitePlacePrimeArtin (K := K) (L := L) v
  exact
    (finitePlacePrimeArtin_eq_chosenFinitePlaceArtin
      (K := K) (L := L) v).symm

/-- The order of the local prime norm class always divides the local
extension degree. -/
theorem orderOf_finitePlacePrimeNormClass_dvd_finitePlaceLocalDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (finitePlacePrimeNormClass
          (K := K) (L := L) v) ∣
      _root_.finitePlaceLocalDegree
        (K := K) (L := L) v := by
  rw [
    ←
      chosenFinitePlaceNormQuotient_card_eq_finitePlaceLocalDegree
        (K := K) (L := L) v]
  exact
    orderOf_dvd_natCard
      (finitePlacePrimeNormClass
        (K := K) (L := L) v)

/-- At a chosen unramified finite place, the order of the local prime
norm class is the local extension degree. -/
theorem
    orderOf_finitePlacePrimeNormClass_eq_finitePlaceLocalDegree_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (finitePlacePrimeNormClass
          (K := K) (L := L) v) =
      _root_.finitePlaceLocalDegree
        (K := K) (L := L) v := by
  let e :
      _root_.ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v ≃*
        _root_.finitePlaceDecompositionGroup
          (K := K) (L := L) v :=
    chosenFinitePlaceNormQuotientEquivDecompositionGroup
      (K := K) (L := L) v
  let f :
      _root_.ChosenFinitePlaceNormQuotient
          (K := K) (L := L) v →*
        (L ≃ₐ[K] L) :=
    (_root_.finitePlaceDecompositionGroup
        (K := K) (L := L) v).subtype.comp
      e.toMonoidHom
  have hf : Function.Injective f := by
    intro x y hxy
    apply e.injective
    apply Subtype.ext
    change
      (e x : L ≃ₐ[K] L) =
        (e y : L ≃ₐ[K] L) at hxy
    exact hxy
  have hprime :
      f
          (finitePlacePrimeNormClass
            (K := K) (L := L) v) =
        finitePlacePrimeArtin
          (K := K) (L := L) v := by
    change
      (e (finitePlacePrimeNormClass
          (K := K) (L := L) v) : L ≃ₐ[K] L) =
        finitePlacePrimeArtin
          (K := K) (L := L) v
    exact
      coe_chosenFinitePlaceNormQuotientEquivDecompositionGroup_finitePlacePrimeNormClass
        (K := K) (L := L) v
  have horder :=
    orderOf_injective f hf
      (finitePlacePrimeNormClass
        (K := K) (L := L) v)
  rw [hprime] at horder
  exact
    horder.symm.trans
      (orderOf_finitePlacePrimeArtin_eq_finitePlaceLocalDegree_of_chosenUnramified
        (K := K) (L := L) v hunram)

/-- At a chosen unramified finite place, the local prime norm class is
trivial exactly when the place splits completely. -/
theorem
    finitePlacePrimeNormClass_eq_one_iff_splitsCompletely_of_chosenUnramified
    (v : HeightOneSpectrum (𝓞 K))
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    finitePlacePrimeNormClass
          (K := K) (L := L) v =
        1 ↔
      _root_.FinitePlaceSplitsCompletely
        (K := K) (L := L) v := by
  rw [
    _root_.finitePlaceSplitsCompletely_iff_localDegree_eq_one,
    ←
      orderOf_finitePlacePrimeNormClass_eq_finitePlaceLocalDegree_of_chosenUnramified
        (K := K) (L := L) v hunram]
  exact orderOf_eq_one_iff.symm

/-- The order of the global idèle-class norm prime class always
divides the local extension degree. -/
theorem orderOf_ideleClassNormFrobeniusClass_dvd_finitePlaceLocalDegree
    (v : HeightOneSpectrum (𝓞 K)) :
    orderOf
        (ideleClassNormFrobeniusClass
          (K := K) (L := L) v) ∣
      _root_.finitePlaceLocalDegree
        (K := K) (L := L) v := by
  rw [
    ←
      finitePlaceNormQuotientToGlobalClass_finitePlacePrimeNormClass
        (K := K) (L := L) v]
  exact
    (orderOf_map_dvd
        (Reciprocity.finitePlaceNormQuotientToGlobalClass
          (K := K) (L := L) v)
        (finitePlacePrimeNormClass
          (K := K) (L := L) v)).trans
      (orderOf_finitePlacePrimeNormClass_dvd_finitePlaceLocalDegree
        (K := K) (L := L) v)

end GlobalClassFields
end GlobalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.GlobalClassFieldTheory.IdealClassFieldTheory.IdealNormArtinExactness
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ideal norms and arithmetic Artin exactness

For a finite abelian extension `L / K` and a defining modulus `m`, the
genuine ideal group

`N_{L/K} J_L^m P_K^m`

is `RayClass.idealNormSubgroup`.  This module identifies it with the
kernel of the arithmetic ideal Artin map, descends that map to the
corresponding quotient, and states the unramified decomposition law
entirely in terms of this norm-defined ideal group.
-/

open scoped NumberField Classical IsMulCommutative

noncomputable section

namespace GlobalClassFieldTheory
namespace IdealClassFieldTheory

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

attribute [local instance]
  ideleClassSubgroupNormal idealArtinKernelNormal

/-- The kernel of the arithmetic, Galois-valued ideal Artin map is the
genuine norm-defined ideal group `N_{L/K} J_L^m P_K^m`. -/
theorem arithmeticIdealArtinGaloisMap_ker_eq_idealNormSubgroup
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    (arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm).ker =
      RayClass.idealNormSubgroup
        (K := K) (L := L) m := by
  rw [arithmeticIdealArtinGaloisMap_ker,
    idealArtinKernel_eq_idealNormSubgroup]

/-- An ideal prime to `m` has trivial arithmetic Artin symbol exactly
when it belongs to `N_{L/K} J_L^m P_K^m`. -/
theorem arithmeticIdealArtinGaloisMap_eq_one_iff_mem_idealNormSubgroup
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm a =
        1 ↔
      a ∈ RayClass.idealNormSubgroup
        (K := K) (L := L) m := by
  change
    a ∈
        (arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm).ker ↔
      a ∈ RayClass.idealNormSubgroup
        (K := K) (L := L) m
  rw [arithmeticIdealArtinGaloisMap_ker_eq_idealNormSubgroup]

/-- Exactness of the arithmetic ideal Artin sequence with its kernel
written as the actual norm-defined ideal group. -/
theorem arithmeticIdealArtin_norm_exact
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    (arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm).ker =
        RayClass.idealNormSubgroup
          (K := K) (L := L) m ∧
      Function.Surjective
        (arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm) :=
  ⟨arithmeticIdealArtinGaloisMap_ker_eq_idealNormSubgroup m hm,
    arithmeticIdealArtinGaloisMap_surjective m hm⟩

/-- The vertical isomorphism in the ideal/idèle Artin diagram:

`J_K^m / (N_{L/K} J_L^{m_L} P_K^m) ≃ C_K / N_{L/K} C_L`.

It is the first-isomorphism-theorem comparison for the ideal Artin
map, transported across the equality between its kernel and the
genuine norm-defined ideal group. -/
noncomputable def idealNormQuotientEquivIdeleClassNormQuotient
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    RayClass.primeToModulusIdeals m ⧸
        RayClass.idealNormSubgroup
          (K := K) (L := L) m ≃*
      IdeleClassGroup K ⧸
        (_root_.ideleClassNorm K L).range :=
  (QuotientGroup.quotientMulEquivOfEq
      (idealArtinKernel_eq_idealNormSubgroup
        (K := K) (L := L) m hm).symm).trans
    (idealClassQuotientEquivNormQuotient m
      ((_root_.ideleClassNorm K L).range) hm)

omit [IsAbelianGalois K L] in
/-- The ideal-norm quotient comparison sends an ideal representative to its
class in the idèle-class norm quotient. -/
@[simp]
theorem idealNormQuotientEquivIdeleClassNormQuotient_mk
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    idealNormQuotientEquivIdeleClassNormQuotient
        (K := K) (L := L) m hm
        (QuotientGroup.mk'
          (RayClass.idealNormSubgroup
            (K := K) (L := L) m) a) =
      idealArtinMap m
        ((_root_.ideleClassNorm K L).range) hm a := by
  let h :=
    (idealArtinKernel_eq_idealNormSubgroup
      (K := K) (L := L) m hm).symm
  change
    idealClassQuotientEquivNormQuotient m
        ((_root_.ideleClassNorm K L).range) hm
        (QuotientGroup.quotientMulEquivOfEq h
          (QuotientGroup.mk'
            (RayClass.idealNormSubgroup
              (K := K) (L := L) m) a)) =
      idealArtinMap m
        ((_root_.ideleClassNorm K L).range) hm a
  calc
    _ = idealClassQuotientEquivNormQuotient m
          ((_root_.ideleClassNorm K L).range) hm
          (QuotientGroup.mk'
            (idealArtinKernel m
              ((_root_.ideleClassNorm K L).range) hm) a) :=
      congrArg
        (idealClassQuotientEquivNormQuotient m
          ((_root_.ideleClassNorm K L).range) hm)
        (QuotientGroup.quotientMulEquivOfEq_mk h a)
    _ = idealArtinMap m
          ((_root_.ideleClassNorm K L).range) hm a :=
      idealClassQuotientEquivNormQuotient_mk m
        ((_root_.ideleClassNorm K L).range) hm a

/-- The arithmetic ideal Artin map descended through the concrete
norm-defined ideal group. -/
noncomputable def arithmeticIdealNormQuotientArtinMap
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    RayClass.primeToModulusIdeals m ⧸
        RayClass.idealNormSubgroup
          (K := K) (L := L) m →*
      (L ≃ₐ[K] L) :=
  QuotientGroup.lift
    (RayClass.idealNormSubgroup
      (K := K) (L := L) m)
    (arithmeticIdealArtinGaloisMap
      (K := K) (L := L) m hm)
    (by
      intro a ha
      rw [arithmeticIdealArtinGaloisMap_ker_eq_idealNormSubgroup]
      exact ha)

/-- The descended arithmetic ideal Artin map evaluates on quotient
representatives as the original arithmetic ideal Artin map. -/
@[simp]
theorem arithmeticIdealNormQuotientArtinMap_mk
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    arithmeticIdealNormQuotientArtinMap
        (K := K) (L := L) m hm
        (QuotientGroup.mk'
          (RayClass.idealNormSubgroup
            (K := K) (L := L) m) a) =
      arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm a :=
  QuotientGroup.lift_mk _ _ _

/-- The arithmetic ideal Artin map on the concrete norm quotient is
injective. -/
theorem arithmeticIdealNormQuotientArtinMap_injective
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    Function.Injective
      (arithmeticIdealNormQuotientArtinMap
        (K := K) (L := L) m hm) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (RayClass.idealNormSubgroup
        (K := K) (L := L) m) x
  obtain ⟨b, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (RayClass.idealNormSubgroup
        (K := K) (L := L) m) y
  rw [arithmeticIdealNormQuotientArtinMap_mk,
    arithmeticIdealNormQuotientArtinMap_mk] at hxy
  apply
    (QuotientGroup.eq_iff_div_mem
      (N := RayClass.idealNormSubgroup
        (K := K) (L := L) m)
      (x := a) (y := b)).2
  rw [← arithmeticIdealArtinGaloisMap_ker_eq_idealNormSubgroup]
  change
    arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm (a / b) =
      1
  rw [map_div, hxy]
  exact div_self' _

/-- The arithmetic ideal Artin map on the concrete norm quotient is
surjective. -/
theorem arithmeticIdealNormQuotientArtinMap_surjective
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    Function.Surjective
      (arithmeticIdealNormQuotientArtinMap
        (K := K) (L := L) m hm) := by
  intro σ
  obtain ⟨a, ha⟩ :=
    arithmeticIdealArtinGaloisMap_surjective
      (K := K) (L := L) m hm σ
  refine
    ⟨QuotientGroup.mk'
        (RayClass.idealNormSubgroup
          (K := K) (L := L) m) a, ?_⟩
  rw [arithmeticIdealNormQuotientArtinMap_mk]
  exact ha

/-- The descended ideal Artin map is the arithmetic global
norm-residue map after the vertical ideal/idèle quotient
isomorphism.  This is the commutative square in the ideal-theoretic
Artin reciprocity theorem. -/
theorem arithmeticIdealNormQuotientArtinMap_eq_normResidue
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (q :
      RayClass.primeToModulusIdeals m ⧸
        RayClass.idealNormSubgroup
          (K := K) (L := L) m) :
    arithmeticIdealNormQuotientArtinMap
        (K := K) (L := L) m hm q =
      Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
        K L
        (idealNormQuotientEquivIdeleClassNormQuotient
          (K := K) (L := L) m hm q) := by
  obtain ⟨a, rfl⟩ :=
    QuotientGroup.mk'_surjective
      (RayClass.idealNormSubgroup
        (K := K) (L := L) m) q
  rw [arithmeticIdealNormQuotientArtinMap_mk,
    idealNormQuotientEquivIdeleClassNormQuotient_mk]
  rfl

/-- The canonical arithmetic ideal class-field isomorphism

`J_K^m / (N_{L/K} J_L^m P_K^m) ≃ Gal(L/K)`.

Both the source subgroup and the target Galois group are the concrete
objects occurring in the extension `L / K`. -/
noncomputable def arithmeticIdealNormQuotientEquivGaloisGroup
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    RayClass.primeToModulusIdeals m ⧸
        RayClass.idealNormSubgroup
          (K := K) (L := L) m ≃*
      (L ≃ₐ[K] L) :=
  MulEquiv.ofBijective
    (arithmeticIdealNormQuotientArtinMap
      (K := K) (L := L) m hm)
    ⟨arithmeticIdealNormQuotientArtinMap_injective m hm,
      arithmeticIdealNormQuotientArtinMap_surjective m hm⟩

/-- The arithmetic ideal norm-quotient equivalence sends a quotient
representative to its arithmetic ideal Artin symbol. -/
@[simp]
theorem arithmeticIdealNormQuotientEquivGaloisGroup_mk
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    arithmeticIdealNormQuotientEquivGaloisGroup
        (K := K) (L := L) m hm
        (QuotientGroup.mk'
          (RayClass.idealNormSubgroup
            (K := K) (L := L) m) a) =
      arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm a :=
  arithmeticIdealNormQuotientArtinMap_mk m hm a

/-- The canonical quotient equivalence makes the full arithmetic
ideal/idèle reciprocity diagram commute. -/
theorem arithmeticIdealNormQuotientEquivGaloisGroup_eq_normResidue
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (q :
      RayClass.primeToModulusIdeals m ⧸
        RayClass.idealNormSubgroup
          (K := K) (L := L) m) :
    arithmeticIdealNormQuotientEquivGaloisGroup
        (K := K) (L := L) m hm q =
      Reciprocity.arithmeticGlobalNormResidueContinuousMulEquiv
        K L
        (idealNormQuotientEquivIdeleClassNormQuotient
          (K := K) (L := L) m hm q) :=
  arithmeticIdealNormQuotientArtinMap_eq_normResidue
    (K := K) (L := L) m hm q

/-- For an unramified prime outside `m`, the order of its class modulo
the norm-defined ideal group is the common residue degree upstairs. -/
theorem
    orderOf_arithmeticIdealNormPrimeClass_eq_inertiaDegree_of_chosenUnramified
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    orderOf
        (QuotientGroup.mk'
          (RayClass.idealNormSubgroup
            (K := K) (L := L) m)
          (RayClass.primeToModulusIdeal m v hv)) =
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) := by
  rw [← idealArtinKernel_eq_idealNormSubgroup
    (K := K) (L := L) m hm]
  exact
    orderOf_idealPrimeClass_eq_inertiaDegree_of_chosenUnramified
      (K := K) (L := L) m hm v hv hunram

/-- A power of an unramified prime lies in the norm-defined ideal
group exactly when its common residue degree divides the exponent. -/
theorem
    unramifiedPrime_pow_mem_idealNormSubgroup_iff_inertiaDegree_dvd
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v)
    (n : ℕ) :
    (RayClass.primeToModulusIdeal m v hv) ^ n ∈
        RayClass.idealNormSubgroup
          (K := K) (L := L) m ↔
      Ideal.inertiaDegIn v.asIdeal (𝓞 L) ∣ n := by
  rw [← idealArtinKernel_eq_idealNormSubgroup
    (K := K) (L := L) m hm]
  exact
    unramifiedPrime_pow_mem_idealArtinKernel_iff_inertiaDegree_dvd
      (K := K) (L := L) m hm v hv hunram n

/-- The full unramified decomposition law, with `f` defined as the
order of the prime class modulo the genuine norm-defined ideal group. -/
theorem unramifiedPrime_idealNormDecompositionLaw
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    let f :=
      orderOf
        (QuotientGroup.mk'
          (RayClass.idealNormSubgroup
            (K := K) (L := L) m)
          (RayClass.primeToModulusIdeal m v hv))
    Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal =
        ∏ P ∈ v.asIdeal.primesOver (𝓞 L), P ∧
      (∀ P : Ideal (𝓞 L),
        P ∈ v.asIdeal.primesOver (𝓞 L) →
          P.inertiaDeg (𝓞 K) = f) ∧
      (v.asIdeal.primesOver (𝓞 L)).ncard =
        Module.finrank K L / f := by
  rw [← idealArtinKernel_eq_idealNormSubgroup
    (K := K) (L := L) m hm]
  exact
    unramifiedPrime_idealDecompositionLaw
      (K := K) (L := L) m hm v hv hunram

/-- An unramified prime outside `m` splits completely exactly when its
ideal class belongs to `N_{L/K} J_L^m P_K^m`. -/
theorem
    finitePlaceSplitsCompletely_iff_primeIdeal_mem_idealNormSubgroup
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ m.finitePart.support)
    (hunram :
      _root_.ChosenFinitePlaceIsUnramified
        (K := K) (L := L) v) :
    _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v ↔
      RayClass.primeToModulusIdeal m v hv ∈
        RayClass.idealNormSubgroup
          (K := K) (L := L) m := by
  calc
    _root_.FinitePlaceSplitsCompletely
          (K := K) (L := L) v ↔
        GlobalClassFields.arithmeticFinitePlacePrimeArtin
            (K := K) (L := L) v =
          1 :=
      (GlobalClassFields.arithmeticFinitePlacePrimeArtin_eq_one_iff_splitsCompletely_of_chosenUnramified
          (K := K) (L := L) v hunram).symm
    _ ↔
        arithmeticIdealArtinGaloisMap
            (K := K) (L := L) m hm
            (RayClass.primeToModulusIdeal m v hv) =
          1 := by
      rw [
        arithmeticIdealArtinGaloisMap_primeIdeal_eq_arithmeticFinitePlacePrimeArtin]
    _ ↔
        RayClass.primeToModulusIdeal m v hv ∈
          RayClass.idealNormSubgroup
            (K := K) (L := L) m :=
      arithmeticIdealArtinGaloisMap_eq_one_iff_mem_idealNormSubgroup
        m hm (RayClass.primeToModulusIdeal m v hv)

end IdealClassFieldTheory
end GlobalClassFieldTheory

namespace ClassFieldTheory

open NumberField IsDedekindDomain

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L]

/-- The arithmetic ideal Artin kernel is the join of the genuine ideal-norm
image with the ray-principal ideal subgroup. -/
theorem arithmeticIdealArtin_ker_eq_norm_range_sup_ray_principal
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range) :
    (GlobalClassFieldTheory.IdealClassFieldTheory.arithmeticIdealArtinGaloisMap
        (K := K) (L := L) m hm).ker =
      (RayClass.primeToModulusIdealNorm
        (K := K) (L := L) m).range ⊔
        RayClass.principalRayIdealSubgroup m := by
  simpa only [RayClass.idealNormSubgroup] using
    (GlobalClassFieldTheory.IdealClassFieldTheory.arithmeticIdealArtinGaloisMap_ker_eq_idealNormSubgroup
      (K := K) (L := L) m hm)

/-- An ideal has trivial arithmetic Artin symbol precisely when it lies in
the group generated by ideal norms and ray-principal ideals. -/
theorem arithmeticIdealArtin_eq_one_iff_norm_range_sup_ray_principal
    (m : RayClass.Modulus K)
    (hm :
      RayClass.Modulus.congruenceSubgroup m ≤
        (_root_.ideleClassNorm K L).range)
    (a : RayClass.primeToModulusIdeals m) :
    GlobalClassFieldTheory.IdealClassFieldTheory.arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm a = 1 ↔
      a ∈ (RayClass.primeToModulusIdealNorm
        (K := K) (L := L) m).range ⊔
          RayClass.principalRayIdealSubgroup m := by
  change
    a ∈
        (GlobalClassFieldTheory.IdealClassFieldTheory.arithmeticIdealArtinGaloisMap
          (K := K) (L := L) m hm).ker ↔
      a ∈ (RayClass.primeToModulusIdealNorm
        (K := K) (L := L) m).range ⊔
          RayClass.principalRayIdealSubgroup m
  rw [arithmeticIdealArtin_ker_eq_norm_range_sup_ray_principal]

end ClassFieldTheory

end

end
